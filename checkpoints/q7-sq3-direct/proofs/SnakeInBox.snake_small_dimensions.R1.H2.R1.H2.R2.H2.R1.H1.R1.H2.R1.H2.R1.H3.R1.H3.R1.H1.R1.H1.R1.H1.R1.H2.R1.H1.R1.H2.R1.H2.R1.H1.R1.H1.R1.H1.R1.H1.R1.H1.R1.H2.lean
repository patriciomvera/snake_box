import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 4496334851) (.fork (leaf 738254851) (leaf 1275125763))) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 9329221763))) (.fork (leaf 13087318147) (.fork (leaf 9329238147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 13087334531) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 10939949187) (leaf 13087432835)))) (.fork (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (.fork (leaf 39033266823171) (leaf 12645390409731))) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 83022322917507) (leaf 83022725570691)))) (.fork (.fork (leaf 91818818592899) (.fork (leaf 91819355463811) (leaf 109411541508227))) (.fork (leaf 109412615250051) (.fork (leaf 117877573070759544562450567) (leaf 1122313)))))) (.fork (.fork (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 79790579942186610048679940)))) (.fork (.fork (leaf 84122371432583) (.fork (leaf 92918464454791) (leaf 92919001325703))) (.fork (leaf 110511187370119) (.fork (leaf 110512261111943) (leaf 84122371432581))))) (.fork (.fork (.fork (leaf 92918464454789) (.fork (leaf 92919001325701) (leaf 110511187370117))) (.fork (leaf 110512261111941) (.fork (leaf 92919001391241) (leaf 110512261177481)))) (.fork (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051))) (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 85221748859011) (leaf 94018647187587)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 80999653353768227677749252)))) (.fork (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525))) (.fork (leaf 95118293082253) (.fork (leaf 112710479126669) (leaf 112711552868493))))) (.fork (.fork (.fork (leaf 95118293049477) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 25840603750407)))) (.fork (.fork (leaf 81604190059559036492267526) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886))) (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 113809185431687)))))) (.fork (.fork (.fork (.fork (leaf 96217938927759) (leaf 113810124972175)) (.fork (leaf 113811198713999) (.fork (leaf 96217938911367) (leaf 113811198697607)))) (.fork (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 79724190736521))) (.fork (leaf 97316511015049) (.fork (leaf 97316510998665) (leaf 114910844559497))))) (.fork (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267))) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98416693764227) (leaf 1220629)) (.fork (leaf 15944596496389) (.fork (leaf 29139004497941) (leaf 46731190542357)))) (.fork (.fork (leaf 29138736029701) (.fork (leaf 46730922074117) (leaf 46732801155093))) (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))))) (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)) (.fork (leaf 117108525703317) (.fork (leaf 117108257235077) (leaf 122109330011298504329281668)))) (.fork (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))) (.fork (leaf 47830836387863) (.fork (leaf 30238247673863) (leaf 47830433718279)))))) (.fork (.fork (.fork (.fork (leaf 47832447000599) (leaf 47830836371463)) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))) (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))))) (.fork (.fork (.fork (leaf 118209782161559) (.fork (leaf 118209782210711) (leaf 122713866717090412655427718))) (.fork (leaf 1253401) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (leaf 119307280507017) (.fork (leaf 119309428007063) (leaf 119307280490633))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119309428007061) (leaf 123317222723171364021371016)) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))) (.fork (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 3959660571) (leaf 2080595987))))) (.fork (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))) (.fork (.fork (leaf 10671595675) (.fork (leaf 10537361547) (leaf 12550660251))) (.fork (leaf 10403078283) (.fork (leaf 12550627475) (leaf 14698111123)))))) (.fork (.fork (.fork (.fork (leaf 12550627467) (leaf 14698111115)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 51129505521691)))) (.fork (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))) (.fork (leaf 51129237069837) (.fork (leaf 51131384569883) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))) (.fork (leaf 18144022454295) (.fork (leaf 18144022454287) (leaf 52229017165851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34636696870935) (leaf 52228882915351)) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 52231030431771)))) (.fork (.fork (leaf 86441664369572614550765582) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303))))) (.fork (.fork (.fork (leaf 122608365592731) (leaf 125132013540254747425161358)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 87046200935750735069642768)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677910161) (leaf 123708011454623))) (.fork (leaf 106113677893785) (.fork (leaf 106113677893777) (leaf 123708011454621)))))) (.fork (.fork (.fork (.fork (leaf 106113677861009) (leaf 123708011454617)) (.fork (leaf 123708011454609) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528894275589)))) (.fork (.fork (leaf 88253503491431971867082756) (.fork (leaf 88255274378863047984037892) (leaf 95119098552453))) (.fork (leaf 125905692598437) (.fork (leaf 125905424130181) (leaf 125905692565637)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 126945623585576176900653188) (leaf 1368103)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 56628540203047)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 56628540137479) (leaf 88858040197222780681601030))) (.fork (leaf 88859811084653856798556166) (.fork (leaf 88859811120682653817520134) (leaf 100617059377319))))) (.fork (.fork (.fork (leaf 96218610196615) (leaf 127005338443943)) (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343)))) (.fork (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))))) (.fork (.fork (.fork (.fork (leaf 128104447402149) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696961127348041973896) (leaf 128154696997156145060937864)))) (.fork (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234))) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 103915460059301))))) (.fork (.fork (.fork (leaf 95119232770189) (.fork (leaf 130303739125925) (leaf 103915460059277))) (.fork (leaf 103915460010125) (.fork (leaf 130303739076749) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 91276186993368266130636814))))))) (.fork (.fork (.fork (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904807)))) (.fork (.fork (leaf 96218744414351) (.fork (leaf 131403384971431) (leaf 105015105904783))) (.fork (leaf 131404458746027) (.fork (leaf 105015105872015) (leaf 131404458746023))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 129968307114531869905174670) (.fork (leaf 1450033) (leaf 62126769446959))) (.fork (leaf 62126769446953) (.fork (leaf 106114751783085) (leaf 106114751783081)))))) (.fork (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766697)) (.fork (leaf 106114751766673) (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 93089501971846011145191444))) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025196665124454420) (.fork (leaf 93091568025198314593222676) (leaf 1499191))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))) (.fork (.fork (leaf 93696104703966975552176150) (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126))) (.fork (leaf 105015642742935) (.fork (leaf 135802505322647) (leaf 135801968320663)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558553) (leaf 66524816023607))) (.fork (leaf 35737953542169) (.fork (leaf 66524816023605) (leaf 66524816023593))))) (.fork (.fork (.fork (leaf 66524816023577) (leaf 106115288719513)) (.fork (leaf 106115288604825) (.fork (leaf 136902151184553) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011))) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243)))))) (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260044443)) (.fork (leaf 1548349) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 4362592317) (leaf 4362592313)))) (.fork (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 8657575999))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 8657575997) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736))) (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601)))))) (.fork (.fork (.fork (.fork (leaf 12953575585) (leaf 17248559295)) (.fork (leaf 12953559225) (.fork (leaf 12953559217) (leaf 12953559201)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856))))) (.fork (.fork (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123))) (.fork (leaf 54430859288579) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 55531042086981)))) (.fork (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 117111747289221))) (.fork (leaf 136616439954784637960077444) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124))))) (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175))) (.fork (leaf 98531217821735768159698950) (.fork (leaf 127007486189767) (leaf 127007083520135)))))) (.fork (.fork (.fork (.fork (leaf 118211393151111) (leaf 127007486173319)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 1646665) (leaf 44535120453701)))) (.fork (.fork (leaf 40136939708425) (.fork (leaf 44535120453641) (leaf 44535120437257))) (.fork (leaf 99135754527527676485877828) (.fork (leaf 99135164195684672269221896) (leaf 99135754527523827993837576))))) (.fork (.fork (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137825513366366805143617672))) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437))) (.fork (leaf 59928551710789) (.fork (leaf 51132727140421) (leaf 59929625501773))))))) (.fork (.fork (.fork (.fork (.fork (leaf 59929625468997) (leaf 59928551661581)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)))) (.fork (.fork (leaf 100344827939109294114947084) (.fork (leaf 112713566560397) (leaf 114912724033677))) (.fork (leaf 130306155323533) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))))) (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109791426989293708) (.fork (leaf 1695823) (leaf 61028197556295)))) (.fork (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))) (.fork (leaf 100949364644900102929465358) (.fork (leaf 100949364644900102929432590) (leaf 114912858267791)))))) (.fork (.fork (.fork (.fork (leaf 131406606508239) (leaf 122609573945487)) (.fork (leaf 131405532717255) (.fork (leaf 131406606491851) (leaf 122609439694991)))) (.fork (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))) (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))))) (.fork (.fork (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843418185))) (.fork (leaf 123709085573325) (.fork (leaf 114912858316945) (leaf 123709085573321)))) (.fork (.fork (leaf 123709085573265) (.fork (leaf 123709085556937) (leaf 123709085556881))) (.fork (leaf 123709085524113) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140848787191138354948751506) (leaf 1744981)) (.fork (leaf 64327672045651) (.fork (leaf 64327135158341) (leaf 46734814781461)))) (.fork (.fork (leaf 64327135158293) (.fork (leaf 64327672045589) (leaf 102762974726248130400632900))) (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924))))) (.fork (.fork (.fork (leaf 102762974726248130400518164) (leaf 119311307415701)) (.fork (leaf 134704738771093) (.fork (leaf 121510330671253) (leaf 134705007206549)))) (.fork (.fork (leaf 141453323896930263275028676) (.fork (leaf 141452438435198677238186132) (leaf 141453323896930263275028628))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 1761367) (leaf 65426781003847)))))) (.fork (.fork (.fork (.fork (leaf 65426780905495) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))) (.fork (.fork (leaf 103367511432038939215052822) (.fork (leaf 122610110881943) (leaf 135804250415303))) (.fork (leaf 119311441649815) (.fork (leaf 122609976533143) (leaf 135804653068439))))) (.fork (.fork (.fork (leaf 135804116066455) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414)))) (.fork (.fork (leaf 142057860602721072089448598) (.fork (leaf 1777753) (leaf 48934106603593))) (.fork (leaf 66526426882133) (.fork (leaf 66526426882121) (leaf 66526426865737))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48933972287513) (leaf 66526426767385)) (.fork (leaf 119311441764505) (.fork (leaf 136904298930391) (leaf 123709622509721)))) (.fork (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 136903762026649) (.fork (leaf 136904298930377) (leaf 123709622395033))))) (.fork (.fork (.fork (leaf 136904298930329) (leaf 142662397308512430458568904)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (.fork (leaf 1810525) (leaf 68725718556749))) (.fork (leaf 51132995575837) (.fork (leaf 68725718556701) (leaf 68725718491165)))))) (.fork (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (.fork (leaf 139103322218653) (leaf 139103053652125))) (.fork (leaf 143871470702081848601378972) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364418591))) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186958) (leaf 105784551419033653416149022)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 105785658228184424664121374) (leaf 123710025162959))) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862863)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123710025097375) (leaf 140202833862815)) (.fork (leaf 122609976598687) (.fork (leaf 140202699579551) (leaf 140202699514015)))) (.fork (.fork (leaf 144476007398866557538582686) (.fork (leaf 123710025212121) (leaf 141302345490653))) (.fork (leaf 141302345490649) (.fork (leaf 141302345490641) (leaf 123709890961617))))) (.fork (.fork (.fork (leaf 141302345474265) (leaf 141302345441489)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (.fork (leaf 145080544100152117189804192) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 6778806339)))))) (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7181459523)) (.fork (leaf 7181459491) (.fork (leaf 7718330435) (leaf 7718330403)))) (.fork (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603))))) (.fork (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363))) (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819)))) (.fork (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))))) (.fork (.fork (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))) (.fork (leaf 134705812644067) (.fork (leaf 128108474425541) (leaf 128108474425509))))) (.fork (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165)))) (.fork (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)))) (.fork (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239))) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))))) (.fork (.fork (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 66528037642313))) (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835915945))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 128108608430249) (leaf 136904835899593)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 147498100659037338362216648)))) (.fork (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))) (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68727060930661) (leaf 62129722662989)))) (.fork (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 139104127590605))) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))))) (.fork (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (.fork (leaf 62129856897071) (leaf 69826572574799))) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670))))) (.fork (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385)))) (.fork (.fork (leaf 70926084202605) (.fork (leaf 62129856946257) (leaf 62129856946225))) (.fork (leaf 62129856716849) (.fork (leaf 70926084186217) (leaf 62129722499121))))))) (.fork (.fork (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))) (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 68727329169461)))))) (.fork (.fork (.fork (.fork (leaf 64328208916533) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 136905641205973) (leaf 151125025727869210456785076)))) (.fork (.fork (leaf 151124878140404171691163828) (.fork (leaf 151125025714356761367576756) (leaf 2023543))) (.fork (leaf 69827109511271) (.fork (leaf 69827109511255) (leaf 69827109511223))))) (.fork (.fork (.fork (leaf 66528440279127) (.fork (leaf 66528440279095) (leaf 66528440148023))) (.fork (leaf 69826975162455) (.fork (leaf 69826975162423) (leaf 69826975031351)))) (.fork (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))) (.fork (leaf 113039213249465437307715638) (.fork (leaf 140204444672231) (leaf 140204444672215)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204444672183) (leaf 136905775440087)) (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 140204310323383)))) (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393785))))) (.fork (.fork (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 141303956185305) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))))) (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8523833403) (.fork (leaf 8255332411) (leaf 8255266875)))) (.fork (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599027))) (.fork (leaf 16980599003) (.fork (leaf 17114816755) (leaf 16846315739))))) (.fork (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 16846250171))) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701)))) (.fork (.fork (leaf 68727732084845) (.fork (leaf 68727732084829) (leaf 68727732084797))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 141304224768237)) (.fork (leaf 141304224768221) (.fork (leaf 139105067245805) (leaf 139105067245789)))) (.fork (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))) (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 141304358985951) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824383) (leaf 140204578693311)))))) (.fork (.fork (.fork (.fork (leaf 154147487882384119948886206) (leaf 2105473)) (.fork (leaf 70927023743041) (.fork (leaf 70926889525313) (leaf 70926621089857)))) (.fork (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))) (.fork (leaf 141304224555201) (.fork (leaf 141303956119745) (leaf 154751987681179281534091488))))) (.fork (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867))) (.fork (leaf 4243717) (.fork (leaf 4210951) (leaf 4227337))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260105) (leaf 4276489)) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725)))) (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4227353))))) (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (.fork (leaf 4292891) (leaf 4342043))) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))))) (.fork (.fork (.fork (.fork (leaf 4292895) (leaf 4227361)) (.fork (leaf 4292897) (.fork (leaf 4325665) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4276519) (.fork (leaf 4227369) (leaf 4276521))))) (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4325685) (leaf 4358453)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4358455) (.fork (leaf 4243773) (leaf 4227393))))) (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939)))))) (.fork (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4211027) (.fork (leaf 4276563) (leaf 4227413))) (.fork (leaf 4243797) (.fork (leaf 4342101) (leaf 4211031))))) (.fork (.fork (.fork (leaf 4260183) (.fork (leaf 4342103) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4211039)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4309347) (.fork (leaf 4358499) (leaf 4227429)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243813) (leaf 4309349)) (.fork (leaf 4211047) (.fork (leaf 4260199) (leaf 4276583)))) (.fork (.fork (leaf 4227437) (.fork (leaf 4243821) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4227441) (leaf 4260209))))) (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4211063) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835)))))) (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4325755)) (.fork (leaf 4358523) (.fork (leaf 4227453) (leaf 4243837)))) (.fork (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4292991))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755)))) (.fork (.fork (leaf 4563499) (.fork (leaf 4440453) (leaf 4407687))) (.fork (leaf 4473223) (.fork (leaf 4407695) (leaf 4424081))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857))))) (.fork (.fork (.fork (leaf 4473241) (leaf 4522393)) (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475)))) (.fork (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779))) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4473257))))) (.fork (.fork (.fork (leaf 4506025) (.fork (leaf 4407723) (leaf 4489643))) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879))) (.fork (leaf 4489647) (.fork (leaf 4407731) (leaf 4473267)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522419) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4489663) (.fork (leaf 4522431) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (.fork (leaf 4473285) (leaf 4407751))) (.fork (leaf 4456903) (.fork (leaf 4473287) (leaf 4424137)))))) (.fork (.fork (.fork (.fork (leaf 4473289) (leaf 4506057)) (.fork (leaf 4407755) (.fork (leaf 4489675) (leaf 4424141)))) (.fork (.fork (leaf 4440525) (.fork (leaf 4407759) (leaf 4456911))) (.fork (leaf 4489679) (.fork (leaf 4407763) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4424153) (.fork (leaf 4473305) (leaf 4424157))) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4522461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4424169))))) (.fork (.fork (.fork (leaf 4473321) (leaf 4424173)) (.fork (leaf 4440557) (.fork (leaf 4407791) (leaf 4424181)))) (.fork (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4473335) (leaf 4424185)))))) (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803)))) (.fork (.fork (leaf 4440571) (.fork (leaf 4489723) (leaf 4522491))) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573))))) (.fork (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4456959))) (.fork (leaf 4489727) (.fork (leaf 4522497) (leaf 9663807499)))) (.fork (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707))) (.fork (leaf 286731) (.fork (leaf 1335307) (leaf 1138723)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335435) (leaf 11543085067)) (.fork (leaf 11543863340) (.fork (leaf 11677319179) (leaf 11678081070)))) (.fork (.fork (leaf 12080021515) (.fork (leaf 12080734260) (leaf 12214255627))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))))) (.fork (.fork (.fork (leaf 1532043) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 1597579)))) (.fork (.fork (leaf 13690830859) (.fork (leaf 13691347020) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))))) (.fork (.fork (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795)))) (.fork (.fork (leaf 1925259) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323))))) (.fork (.fork (.fork (leaf 16644137080) (.fork (leaf 9663832080) (leaf 9866182672))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 94567664025616)))) (.fork (.fork (leaf 95667175669776) (.fork (leaf 98965710602256) (leaf 100065222246416))) (.fork (leaf 9664159760) (.fork (leaf 12550537232) (leaf 9664225296))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13087408144) (leaf 112159850332176)) (.fork (leaf 117657408552976) (.fork (leaf 14698020880) (leaf 123154966773776)))) (.fork (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512))) (.fork (leaf 16308633616) (.fork (leaf 136349106503696) (leaf 286739))))) (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 483347)))))) (.fork (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 1532051) (.fork (leaf 548883) (leaf 1597459)))) (.fork (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13690830867))) (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206))))) (.fork (.fork (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (.fork (leaf 12080021539) (leaf 12080930868))) (.fork (leaf 12214255651) (.fork (leaf 12215148598) (leaf 483363))))) (.fork (.fork (.fork (leaf 1531939) (leaf 1335355)) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211)))))) (.fork (.fork (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403)))) (.fork (.fork (leaf 1925283) (.fork (leaf 942115) (leaf 1990691))) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 16643981347))))) (.fork (.fork (.fork (leaf 16644333688) (leaf 95669054717996)) (.fork (leaf 98967589650476) (.fork (leaf 11543207980) (leaf 12550766636)))) (.fork (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 112161729380396))) (.fork (leaf 14698250284) (.fork (leaf 123156845821996) (leaf 11543601196))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15771992108) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 112161863598126))))) (.fork (.fork (.fork (leaf 117659421818926) (leaf 14698266670)) (.fork (leaf 123156980039726) (.fork (leaf 11677818926) (leaf 15772008494)))) (.fork (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646))) (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180)))))) (.fork (.fork (.fork (.fork (leaf 12080144436) (leaf 13087703092)) (.fork (leaf 112162266251316) (.fork (leaf 117659824472116) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))))) (.fork (.fork (.fork (leaf 12214296630) (.fork (leaf 12550848566) (leaf 12214362166))) (.fork (leaf 13087719478) (.fork (leaf 112162400469046) (leaf 117659958689846)))) (.fork (.fork (leaf 14698332214) (.fork (leaf 123157516910646) (leaf 12214689846))) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13690830907) (.fork (leaf 13691740236) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 15033172027))))) (.fork (.fork (.fork (leaf 15033917536) (leaf 876603)) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296)))))) (.fork (.fork (.fork (.fork (leaf 13690830915) (leaf 13691805772)) (.fork (leaf 14362001475) (.fork (leaf 14362894422) (leaf 1794115)))) (.fork (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547))))) (.fork (.fork (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))) (.fork (.fork (leaf 16644595832) (.fork (leaf 117661435084876) (leaf 14698512460))) (.fork (leaf 123158993305676) (.fork (leaf 13691084876) (leaf 15772254284))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691150412) (leaf 16309125196)) (.fork (leaf 136353133035596) (.fork (leaf 14698594390) (leaf 123159664394326)))) (.fork (.fork (leaf 14362173526) (.fork (leaf 15772336214) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16644792440)))) (.fork (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 15033327712))) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))))) (.fork (.fork (.fork (.fork (leaf 1925235) (leaf 16643981419)) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048)))) (.fork (.fork (leaf 38656098346) (.fork (leaf 38790381618) (leaf 38924746820))) (.fork (leaf 39193231434) (.fork (leaf 39327498320) (leaf 39998783592))))) (.fork (.fork (.fork (leaf 5538369) (.fork (leaf 46176444995) (leaf 46981849669))) (.fork (leaf 5817021) (.fork (leaf 48458424905) (leaf 49263829579)))) (.fork (.fork (leaf 6095583) (.fork (leaf 6177513) (leaf 6259443))) (.fork (leaf 6341373) (.fork (leaf 6349397) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x800e3cc0200224291ffe6554440b022dc09140e7b03b401dc01dce07780779a3bdc0efc63e444ed0276c09dc64b00ed90fff32a3214301d1e077103e083e381f1e87ca07cd17b841f3c8cee02d46145b24ba2ce8c8fc0fff329fa3a58c4241d461ffe653943ba01de9bdc205a80f030fff3299a3e9c1f9edee102d40fd787ff994c1c4383eae17368fff32511948d174c062407cd83f6dc7c889da04ed813b8c9601eb21ffe64d403f601fb80ea007c807d501338bdc2612b450b194501ffe651202d20fc787ff82798763c3ffcc00807aa44ed98df117f40bf723b923b1d0d788d7a46bda12c010ec0cf2033d033dc1a9e0da60685034ac1a740daa068d034d80da015773274a291c6fce89ab064f23ffc8acae4d543da21410b0be065449f395e9cccd43ffc1e7c89ab07ff91595c9aa87b4448523279b0be065449f381470333484e24a4202639c88ee1ca049f089a87ffdde5820022e6dc95c8f8607d981010173e63e444ed0276c09dc052c0527014a40f4c879c475fa12c8154c64be02d411d79d05d92e81f6e8cee050b5dc685fd821d8bd1c07d043d822bcc11960c5e2d3724d36c76c2a98bdc37a6ac94e8f9603e7016a0169e0f9f45fde23282d402d3cbdc20fe730cf63e482e723ffc176c060407d701fc01fb48b4f3119216a017f61fca193e8fff31ff1922519640cb303aa03be81f5c0fda425883b29bdc2050ac3030fff323fa3bc81e3e0fa707e7b8fb113b404b1028561e9b23e23c5c0f2d85a208028fff3235a209c091c091e03ba01de91dfc0eff025897b840f02850a067718f9d13b585221ffe644303f701d440f900faa07d583b1d0960612b450b821d813cc6130322a214c40a6861362d4aa1211120e8db3174361d08200ad2216b6033a306d981211120e86e12ecd98731129408ea2ef33ff9864f2296d203e5882c3836438039e03afc0ecc63e444ed0276c1d960760075f012c7215c1005096464294209021fc08800e96075717b840eb0e14f0285033ba03bc2a980a159006099c09e63210a14e01f0e07da07db17b87133c2a98c8308f8607d903ecc0a145e902ff6a323b0b7c327dc8228a1f028801f38c38a5ee1c6d1050a02e72327dc80a86240627818a01fbe5ee130e8a33b8c4eb67c2c7c889db3200b7ba83d657b84c33c8ceec1fd040047ff8102408780e7a073f03a380e940e9e03a823a981d5663e444ed0276c1d0c8aa62ff4dfea87ff83a7c1de40fcf47eb63e48258816a0c27e3ace193ee3ce42d502d581f4e07d42f7083f5d19dc0a160258816a0172c87214723236b81b6606d60725037bc0e6259ff1d8d040071e5a205f120c2e6dc7808ba607cd81f68bdc20fe64677012c40b500a17c281040071dba10241d1c5ee10757a33b89ae4616f1cef0b9b71d6217441f2c04b12f7081fc519dc05a8050b9631b059c327dc7428a1f028803e181f0e04b12f7083e7d19dc05a8b4830aa631c598e44bdc2050a31cba1f7119dc05a830b78760b1c7233b8c4d604b102d405763094d8e0d17f6637f1f6f61d1425882ceb0db43b9cbfce07804677028589ae204b11e08e129b1c003eddb38d8d8a191c0cee02d4185bc75fd88ccc6c20eb3312083b281ffe6238476318d9c1cee5ee131b4233b80ecc0ebe03b0012c4142e61c96d2bd99787cfe1c4859d02a98bdc2623242d40fe78673e2588200a3ffcc63e86710673855dd0da08cf706bd98d31104e076903bd23be81dfe0781425918d391675615613cc0a16c2910aa62eec1615516746329425918d04c67a0eaf07cf83f5f0e24327d19640cb307536190b19c23a380e940e9e0755e139864fb8cccc6628caf032c619087c381f530c2c327dc658618542d502d5b16d4327d143e0510c38b0fff07ed01fb80f900fab07e783f79096061f2050be1f18200a3ffcc5ea8827045f81180123c091f03b481de91df40eff025902a98bdc2535743c0a2ce819dc6141450b837390dd086ea46d7036cc0db80701072d839181ccc62f92d0982e690b98c9f1064fb61e11eccd978587c8c86059d8eef864fa3ffcc5d48cb2065983f6909645ee130c0a281c0af98a82193e8fff3168216a816ac0f1e03ea03f3d1fac04b2055317b84a6ae8fd7459d033b8172c87214723236b81b6606d60725037bc0e620a16b3ff62bb312098af1096462c945531489e71e42a98bdc2623c459d187e8193ee2bf450f814400f9d871ac3888cee313b613987ffe2b487ff815e0b35c62a1450398904c56407ee03e462598259015f815f65ee1311e22ce8c3f462a943e76209b0e2233b8c54888af313ae121b15101f870adc279b0f55896314b4327d1ffe6258314b232cc1fb487f2425902798142d3bc6c4c66262064fa3ffcc50a8a1f028801e201f0c0f8703e421f381f3ee2404259033b816753b1e1ffe625c4259189f50a700f1607db189983ee589cd1e560fb307f3b890119dc0b3a2d5fa2858c46870e60800e26e420401024c4cc3abec4d48fb74677016a30b7c2a98bbb0622630f9e1c4b120233b8167585bec4c28966c4850fff312f215f03e4415f01ffe07ee03c803ea81f5784b2191c0fff2f70a14e00ee80f8607d383ea91f5c0fb3075fa12c8154c057c312322ce8761e9c5db8e13b0c457981f4113cd69d61e2f85a2154d7cfe1ffe0aa6311e3720c3bd43ffcc2d0623507ed01fb80f900fabc3ab59b0c46561379dbd0754c4375ee129ab96404b3620eb6073b966c81d8c588031131660d14d78722167462226f70816a07cf57b84b2344d7126b9016a01f3f86de0b517e8608028fff02088104810fe044003a8a3ab8c420dee102d40758af7081d610e788cee02590285cc29f01de193ee202450f814401f3e8ebe467761cbb0e8a33b809620a1730b79665db4ae1c5db4010e97077503e1c0fa80fb62fd0a1d8119dd85be0b415f4210ec09e619d18d210c26056022d4e0a6fb0f337b841fae8cee80290aa62f7091519c3b2e1de30e8a33b8b577818a0f9c0f9f46771695c16761f1ac3a88f9f475f233ba755c3f3f09658745b57e0ceec2530758c3890db2037b037bc0e4d6732bbda124a09653b1e18ef67420a1461a64677615787cfa33ba763c3f9c0fb807f2c34d090a464f2407c144c065449f38245d1356066c44a304e2825883b39afa095a944f301af11af68d7e4679033dc19f60d0f068d033e810ec057c2f3c23a0825883b397b9e09e61c8e18668b306d994b31d09da04ed813b8bd343d6e1d9c89e60819a36cc1b640def30c90142afe1c14d8449a3d1a0ce215774368233dc1af6618503f903f9c0962050a2c62dfedb0bfa28581d9484b204f3021d978a41739193ee17045dd0313c0c50076642590285c9dbc8e5f46d701b587b6609e6b3e115a9c2dd0a16c2b704b12cc1a1428c2b6076030a1615587ff81d000ed4078a078f81e450f280f2e2ff0a323819dc0a1602d4615a8259613a82589841d13cc3ada096243b3c29504b130a53853c9570075a075fe14e84f3073c84f301cf0c242e1392bb161216917073c8200a22f8117f020a142e04b12299dff5ad2bb6fbad010401ac3661298200b84e513cc08be045fd2d084f36121850b0279b02ccf3a036b437390dd08dae06d98399c0e13555e1bb6bd08436e01cda3a856a5c1ffe5ee11fbd0b9b6ff6a3238c2428ba605d383b2d099d80ea08008b9b70851841d0a700a720539814e814ec0749077303c5c0f8207d630872276c0f4c879c707f8ebf875fb76300fa08af38e610966078b11afaeec582cd13b660e4307f21e240ebc8f4a479b36176213c2a98c1ea60f83079b83d9c1e983321cfc5f241d0d0784bb850f27bfef60f1075b17dec3ae415f0b0e88db306d9037bc0e4c07310200a1739b3fe84b604b718170269410050b9c8a77029e029ec0bbc074a077381f081f5e040e020802ecc1e9c8760705ca2bccc198857c2c3a236cc0dec0def0398e0cb843b5fa082d0164050bf415a9464da19390d788d7b46bf2315819e40cf7067d8343c1aae0d6b068d033eb03d41f45226e0afb08878467c10ec22da080285ce6ffa9818914ee053c053d817780e940ee707d78103808200bb33051215e015e781f2c126598343b0221d88d3c857c06d9893252a9c8b3b037201c641c6e23102f550fa682fd16adcb0e8962906d981bd80e620c9b4327231582b5286bc46bda35f919e40cf7067d8343c1aae0d6b068d033e8c0f407d169190760853f01d81c0d80fa6464301ee9c0de5eba443b17ae4133613520b4012000908de25820022cecbd749200055722a68081888ca0ad2a16b82c4410050b9ce05944b7181690af83ada0bf405a0b30710e61d6d0400448523279154c5ff62ffd180e510fc59ae42ff02fe82b52e004035e235e91af68e864679019e819ee06b1069d01b401ceedd8c03a6229f88d6a065449f3814710aad8012ee141338c00860342cc1b5eb2f11417e82b5286bc46bda33c819ee0da60368055dc7b44ddc206d981bb00e0c0709071f039181cd4587470088d6c0674604844483b766c1d74bd09464f22aecb0be2c14032a2dc09199e08eab4690c9f4dce221ac0dac8daf46dbb60441b5c06d8036e037b81cbe0debc00709bebceb0e4e064da1939aac80a6f433701489196c8cc75ebf5ff744df177083b257fa87ab415e2f2a41d180f1207c203af37fbdb4b2dbf6b30685fa7b295fe36ff2821d87674133af4d4100108137b8608008816bdc35ee1443b0ebfaff023c5cbdc21e62bf08040045cda2a98bf425fc34539029cc1f640ebf47dba339c17f659b7428401684bf8e89db03d337a380fa087b04579815592d64356eb53e879c457995f583e857b841d5e078003f883f981f3c0ece6fdd17bb2cdbd7e890bf415a9435e235ed1afc8cf2067b833ec1a1e0d1a067d048442400057c2c3a236cc1b640def0393166200f808a0a2cc75ec0acc75983829c5f3085cdb7e590ba205d2079383ebc1fbe5f972f7087f186475f2482e72327dbe8c5f8c45dd02eec189e0628075583caef7143ad80ec05f7f1f5da17e8bf085f8142bc5a6882002205cbdc23cbe8e1259d3be630c8e2fa397760beed7dea09dd79ae0b025f7742bd3b77ace4598d820021005173685ce464f21230727885fa2ce097d20be4004ce2ed48f4206b603f172ecf92a9909088907464da19390a30046c16362b2c918d60631021102168196e04d446f7236b81c940bbe45ed179c514e40a73053b03dcd7adc3d74032a2431da15c11aaf90c2bde353c1001be7c881704b303c581e5647072f70ddd8af7497cdd0a700f172bec01f4115e71c6abe6a857c936b5f232f9797cc08e0e04cebdd55ee10fb90c8e2f9221f4515f6218910bb8558895481121045b2223d0cd4133af38c2aecbe217bb6b37c1212145c04990242237391b9e86e84375236b80db00db3036e0399c0e580e4607330e07dbedc10050b9c853c053d029ec081c041005d710ba4099c5ee12f7037c05bdbc857c5f1f5eee424617bcc1f4c8b3b2c2aa17e88d3e06e60374037bc120e84d444c788f3af6d236b80e345ea8423c231d9e7ddea8ac77217e80af969a2bdc37a660b9c8c9f45dd02eec189e0628075583ececf842a9aec041f708e0f7a6ab31a8db3037201ba2135c327d1b7e0dce06f3037b81bec0e0f03908395c1cbe048463dd212680932049805cb229bd08b08b2f04e5827381934b7db4268a3318137613020800890a6d08211f111b608de7fc10876469b0b3a2c3a236cc0dc806e6038c838dc10ec24c94aa728c40bd5408f34df521142c304ff9008ecf5020ec084b20229015f010ec045a60a7236fd0b800b7f06d703758092485a87ab1050a07ff979d40f000eaf07f301fc41fbc8ece42595e8d88043292acc3c2beebd6d7a1010ec59872d4f217e8aad48db303708114aecc41680b0aa95a9435e235ed1afc8cf2067b833ec1a1e0d1a067d0484424005e101edf5e7142980299cbc416a56bc3a5e214677039dc0ec80ecb020022429bca688ba045d8202cbcac4d712cc1a17e82b52dd9f2ed4835e919368ede433d031ac1a560d4a0b0fab5f859d16965b7cd1ac2c3a410011214de2302d4016047b44da592cc1a36cc0ec485fa05fb856a50dd80e460735161d1bb3e0d7a46bda326d0cf40cf70635834ac1a9406b8068d176a41d76dda12d4aa14600a400a3f02493190d124c0b6f075d2245d0a08047204fd216510852131a14145d5795450b3a2d2cb6fb87ff8ec786d9836c83739671e1ffe5dc046d981b840dd80709073511d40bbc807ec07ed81d401de7783e0a0d0002193c8c9f47ff821d8ab2c0a6f428c028ec0a400a3f07bd232d909248cb70493177b5167405a42c2aa3f1d2b528d7a46bda19e819ee0d0a068f834ac1a9406b806d5034680da05de32103040159d196964090889075636212619edc20e9b8142bd83ef416a234f419512aee0472063b82dcc0cd88594454d0587c7af0852a13f50fff04b301cf81cfe076903c403c581e3c079043c903c981e540f2b0797a33b8bb2e85fa050b5dc5843b3eb98add01d69096576fa0b505d8cbb7b0db20e1cd9c782d43d948200a327d7b44887606d98fc5c7a1034841ad801c181c7c0e4602422241d58285d9b020a2b2c911d40caab4690a3b02d41767cb0220c9b4dce019007b12f3ca703e057ab31b0e5f46d701b58373961fe0802bcf244771b0782be045a8258828580b505d8b43ad22798bb18078c42d012b9510bef64615f72a6a2b743da26d2c836cc1e36d874459d9760910bf76060af4ff9e95ca569a08008b9b47ff8323819ce0bfb2eb1a259812ce04b404b5025ac0e7c0e7f076781da41e1e0788078b03c780f208792079303ca81e56040602e8012c4167f69eebac08ecb5bcad855aeaea1d916f27615608f45d5a6ccd0ec687ff97554b3343b1e08f888ca2bd704b12ea922cfecd8c1739193edc8744ed0276c09dc05240527014a4b5725d3b45dd02eec189e0628075583ab81dfe07666cd8221d81674050ab3e15c6d2e8b97214ba605d312e9934d5db5620876b36f0e77ba5f043cba5f0e7e2e96a1d02ce2410050b9cd9c4443f811000882073c4743a1d090a140876022c236fd0dc086e146d701b601b660dfa0725037dc1bdf0c8616745a7929ab964781d6611b8475ba1cf00ebc0eb624e101428168e076143b1330b5b3f80d9743662366d19e4067a033e01a780d480d6f035e01b080d2806a106ad972e9187e061e2e76211f811fe3cf046d981bb01bbe58910dd68492ae4f173681d748c5e2e70b73881d769cf904c78c46827b431cee60c10011736dcc602ea2ebd50a985cc739f30dee46f7a36b81b660dfe038081c241d74840045cda317813d45cbe075da31ccb9825cc602ea21530730348ce080085410a04a2abd12ee56e60800d88120b1840c851d8ffdd14de8a2b79b1040045cda56b9b9508b9e031c015300aac85420206225e8108e58810593a73e41d748b07058304f8820022e6d0ba88541062d815591534040c420b020b9c12414c40a68100842e30399d0e688e6a439b236b80db00db3036e037b81bec06f106d90376cb3540eba462f14c24b32a8c1e09bd5c822e40a3acd0af967f6a6ae3aceb5701cf2b57c5ac02e3c171f1b8f61d7ab8f571bab8f34d5eb23c8b3ab5830e7e03a503a98b4f2ce3c459d11d341ceebdb32d58d992ae3622cfec80d70b0167e53572e1fa2efc0a140eca2cc1a2d2c168e0eb603b1327080ec2dc5c61ce98e19e7e81d711d6edaae4298840210b8c05c80733a1cd11cd4873646d701b601b6606dc06f70385c1c4e06f106d90f3c01bb659aa1342366550c14097b0547856a828503b28b874598345a38762ae192217c2b6cbdbe536c0355d49fe91b2b1d52684430509b951d748a0e14242bb285cda173915e40af32d60a2ce8168e59b229ab81d851d6c07626d8816f650a620534029b029b8201085c6075ba399d0e688e6a4735a1cd91b5c06d806d9836d80db80dee06fb01bc41bf60db203930376c1d748a0e062f0e9d51b2e8cf2035e16fd80ba8cb5105ed01d71177cd9aa2d42a2f2e551c10050b9c8bbf05df36655b7da097b2cf8b6a183ae4283874eacc1b1cc10365d0d98d7650679019e80d080d2a034d01a701b3c06d4035083628237cc9724513d309adae22aac15545b8d462d8142808008eba45070e9d5983639820df30365d0d9896490679019e80d080d2a034d01a700d3c06a406c5836780da806a1035b01ae81b140da72dcd83aed39f25baa64b928095182c0a2704170f39d823289ab09a182118084826fe0b9c8c9e43ae2f3f4b63e0a3b04c783add0ca88ccf0e1c236ccb4d8d56a42fa1c34864f231ccb7285b1f2d9201951b40d04660800851924b936204182c411944171409adc5b0e7660dc2e6d193cc39d2c350e608985a9be606cba1b311b348d9b4679019e819ee067c067f01ad01ade0d77035e036780d0c06b606c501aa01ab605d4431c16cb50ca0062c020022429b6c4040c420b016214e520b5e0310b6a0c48bc1001108e04241ddea4f3db50651be08008b9b6d3790e74983639822616a365d0d988d9b4679019e80cf80684069501a680d38069e06b781af00d840d8b06cf01b500d2806a1035b01ae81b140d5b2d8e96cb00ba8854c0557a15080818897a2d96a18b01d749a0f4513827c939f28b0704732b50860d130582002150418b60aaf454d01031b63e0eba47ff8233c12ee05886d4209f2864f21942d3f41001b6248541062d925c9155e8c16054d05025081889771d75040067330b9b842f811f811fe3cf046d981bb01bbe06f20723039a80e70100821ce8100112148b9b464f2327d1ffe4c1b2616a6f981b2e86cc46cd2366d19e4067a067b819f01a1c0d6f06bb81af00d840d9e035b01aa01ab65ad126ab81751172e863802a6016d016ce0aaf4249232d90a84093b27162333c08188917422a0195116f4075c428a0165111cc77920800890a42a08316c155e8eb7454d1624408188492449d81700122e8b97423302d682c456ae6ce2c2cfecd8566983b3415e0b4b65aba42be0766ad5b22cfecd942cfe9abc15f03b056715168e057c02bd166d43b0c4021b328bdb91cd528876c782217c168e07624adb2355d1ab4a4ff4679033dc0d780d9e0364163a8623c16863634ffb916754d5e1ffe5a992acc8ec787ff821d8763c3ffcb5203b1e0dd80709073511d40b39c29beb0aa8b3a050b012c06e4ada8763a8239a97b72deca10ed670e8f8567ca13bf4dea144c16c217368bdf05ef0737839ed69f217368b9e2c3b1ce00b29199b02851bd3acd7338f10af052e01cef5a72690eb26fded9c2bcc0fa0d1f6a43b0a0f9cbb040050de0b9b82e7237bcaad490207a6f04016c3a366141b6606e8037b037bc0e4c556a23dd2121109a8d988b39359ae45fd8eafad1731ac07355683d1b6606e1037601bc80dfc07060384839181cd45a3c472fa39991b5c06dc036b01ba8193eda40450f814400ee44ec71d7d5a004200a22f8117e241ab4265a334833a39390db80db702be03afad00567442494326d0c9c8c7f0643168aed16d67dad0043af8b424327e08028c9f44f31005cb3ec3e42465b270e41c94866403188331c1b5c0a6f57af837981bdc0522426a226a97cfe09ce0260220ec22c415f0759c32d9198e5626b41235fa1b6406e8039301cc40802da02b40f0cfb1ebf4aa28dce5a05851b588188338326d0c831dbe117c08bfa3d11b9cb3871c3904f3339a859fd355833c233e919e40cfb06cb835f9dc441b591b6e8dae036e3f43ab3685ceac8e85ceacf722bcecea56751157607666cd3215f8b3cc8bfb059fc54687f3b05f519dc0c9a63528397d0e6087314733236b80db00db3036e01b581bac071e038481ba9fff566b03f0c2bdc8ebb61de0a44f626185605b80cd904ac025704928200b671c595090449e2b0db304efca0b850707b085fd82cfecc1d67056e5c419e6f64372e1e96bdab86e721ba91b5c06dc07250399c1cccf6a60a1409e67d770ece45fd966be2a354d5c76554d5c75f54d5c3b345ff076741d481d54f9ca0ecc8afbb34d04014225011243168124a1e560fb32cce82798b3320fe745fd96155167d053619dc0fe745fd82cfec2ac33b8142d4a7a1cee36fbb30711be9cbd0cee2cc337d7acc7229a80af82ba56faf2b4b6faf06ec0384838f81c8c394309253d8113550a6e7b7f05367a4d0db26238d8bfac7b219c40a620534029b029b820108cee0675019d81cce8734473521cd91b5c06d806d981b701b9c0dee06fb037ec1b64072606ed964810af059012c8f16579154c5855075b03b392370bb236c870eb7ac7f86e70b24259265e8101d780ec8592502422241d6f642eff0230811b00ec48ebb475d2141038fa5727063986079b0b80c5e1cc10365d0d988d9a649d033c80cf40cf71d91a1a101a54069a034e01a900d7806d40350836280d500af31c06164ad14940a4f04fd227c90982c46ab250075c6c868eb7828c8407e4b952944767414207a04075e260dd65a9e810ecbac8db6154765d6154759425ec097cede2b232d8550ec9590344ed96404154c57d0075b03b390eb88eb764e101d85373805ce6ab4adec8901e8be705df2f495183c0bcf04e504dcac7b96401b0aa1d82b1fcd8551d6d1b9c1bd910394b0aa0ece475d2283a49ad61543af5615408f40ecb2c5281d801d6c58e943b258eb9ff3bebb834a01a84c6142a9ac40563885cdd62acb1bc885f03b21638095ca58df0ec326e3128485d4a39fbbafa3a69b9c8285163110f9258d6455d961e57b8245337b8107c45dd511e711b6606e8037a037bc0e620484423096324b1908ce7b18f4473b18f30f52c478f9e82788f3f82788f46855301d90b174d8b921ce8ece836b25a8528368dae025337aeac58327080ec2bbaa23ce236cc0dd006f406f781cc6c484faed79fa8ece4c108339e3df427682370850a2c3a361681b6762720af0586246d9836c80dd006f406f781c980e63626a373834887d770760075b06e70b1280ece450bd8908647014282bb0faee089562120908840142e72f3fd09e2106723b7a326d17540bf204d3a20f8260416d0145624ea18ee1952747810029384f4261cbe873246d7036d81c9406f8a6f5469d0f890cc78d5f587446d9836cac35c1c241c8c10f442e62327d8d509133466f9b60827887a1a35bc6b98687a345939680cf2067d81b38192e9cac393106ec07233daf90f1045a83060289d7a95292634f433d9218f4bd21b648db32354244cd0a406d9a17368c9e47ff82a98afa0862406250312c0c4c0ca6075501d581df60efe03cb03e6c0fb407ea03f803f6d096409e62bffa281c14ac5827442f96008b06a580442840f6447f342d1c0b500fcb47f3219211b2e86cc46cda33c80cf4067c033c01ad81ab75fa2b0328b4702d403f990c908a0b05070366d10ec067c06ad95fa40fc08afb2a9958022c02a142014140fe647bf360443872f6460dac8db246dba36b81b6606dc072f839a81c9c106703272ee1064dd15b0727857d276e30cee07f3228383db502a4afa20fe646738325d1b2e86cc46cda33c80cf4067c033c01ad81ab657ef028557df85a383f2dafd057e903f022bee90ec2bcdfa2410010af84dc903f022bcc14fc0b0f42ab21058adcd5f7110be13257d77456b2bec8f6cdf5dc70e6bea42bec8e9b1f3a15f6088f9d872b4b25848fcb82be5347850b57a585cda32791ffe57a143020302818160ea703be03c9c1f2c0faf03f403f7c0fd884b22bd5a276813b6052c029483d591e7ed7b0031021b2119ee0d9a028515e980fe2981f1ed5057805799482c7df486768a1c279abd2c3cfd09e42886450bd7a68a42098e8677011e80b5008762abac16187ff94d5c1fb407ee03a801d441de6077a03c883e3c0f900fab07e79555813cc0fff043b158501fbc8ce70285012c0ae548534029703ffc08f407b46b9d81f7915ec4afb284f127d11b7e86e04370a36b80db00db3036b036ec1bac06f006f5037f80e020e1b0715038b81c940e5b073901c100e280718039501ba01bde09eaaec91649ae3d04016ba62bbfdaea20492451581270145c04990240a23b808f0041442c0016a51516556742c72e46c8d24114411d604a945c381708c1cc10050b9cd73c024921144ae7004d1426a22f3c177c8be705f502bb9094c0481442f3d8287ffd73985799213dbf1c28ac79f43ffcae6a85161e7d040142e72327d196c8a2f45c388731302484a945f582068aa5559710a62047aae330d2e434c233c80cf80d9b064ba325918e40c6f393151ef434c272210cf80c5a2d61040142e723ffcad4c07de457b127d11b7e86e04370a1b891b5c06d806d9836d80dac0dd606f5037c81bf40dfe0380838a80e400e4a06dd0371c1bbc0de706fb81c500e3c06e806f7839d8ad4a567207bd21ea9135c0a0b03da271f4ad8cd6de25dc026a9177ccf1844cda2efc72360bce040d02168ad0451ec47e3a168ab42c10050b9c8fff04b901340439856d0440d0265c09808bbf02f515a08ad203f1e0b9c8c9e464fa30dc13369db205ed02fbc17e61044ad6b040142e723279193e8c370268a135112e40bcf0efc22f9c17d40bda2b4081301107c083b024221205ad540aee44a5012491274d517033101951199e33be193e8cda025302ca82e243ffeb2b4173913d452c842e72e46cad3c8bcf7b03040142e72327d135484d145e70132808289db20210a15a908d208d6033105b68200a1739179e097e02f6013510828cf18442d01688a3d888d74447012682b55427cc0f410050b9c8c9f461b903e4111e21cc420a226ed17ce0bea044f8307c15dc8cda19df05ce4229155a5acd60bbe430c82fac4ebc1739193e8c3705e582f3c179c46180268a1358099048864ed9018680ad4866219df565942844af0890049f087ff9594c0fbc8af324278df8c3da42bd8a13c49f446dfa1b810dc286e246d701b601b660db6036b036ec1bac0df2071501c801c940dde06f3837dc0e28072c073781ba01bde070a0537b5809ac58d6124df5089c10b44049244471557016d6260fac530fff04d71588879f41739aab80b6b05df224e9237c84690981040142e72327d111e21cc607c946d013769df8420a2307c17d4089f1a348cb6aacc8285ab00410050b9c84520df5089c10a40049244471557016d605c405df224e911f6046908f084148483ae4f2552c3ffc099c55f46a9da37590dd88dae06d9837b80e4c23a76ad52ca8aaf923ffd6cf42e6d1ffe07de6547a2bcc7e0c1200056b156a014fc55b4428c03cf9ab7207aa6ae98fbacab76855643060305c5e8a37c849f38decd20be8d8e4679035dc0d7827f90ba904004673055dd8e5e0d9e46cfa1b410da28cf2033d033dc0cf80d57069d035ec1a6e06b002ab226ac0ab8084a09c2b0465182e939a8764c2d4188f4a0b422901480a8100db3a75d0fff0537a383d0e128dae06d9839281bde4ad051d3a3cf9ab38173a0b9c8fff23a82399d1cd48dae06d9837b80e4c4ad051d3a3cf98aec84be04cb8bbe82990299c0a68052e07ff83cf908028a2b2ac2236cc1b6406e40374037bc0e4c348862bb2ba0c0b4c081a046bd1ec8200a1bb00de41c38424922e1c08a204a95e8eaf48411d404da020a21b597d4a36de0802b5b01e840ce8c727809074249223a8129404144445bff986d9037bc0e4d4dea145ea13d024e056a82e72327d1936864e43320ee10196cd55b8d6d0b6b958905ce45d502f5c1336134a8ea029be1ffe09da04ed813b814ae052c0292029380a5207aa479f21428aa72885f0e1cb2b940dac8db243ef236b81b66088f06df81bb0aa760452057b08b384af0256824941739aa3c853005338257812b4049246eb2375d0dd8be9006d701b601b660dee06fb037ec1b640726230c34de917961df845f582f9c237c89b209d354784447953e50a6205342a8722bda9b4c2e6d18b40c9746cba33c80d7805d4460b01504a04c30dc08a404585e8e836fd0dc086e150e6236b80db00db306fd039281bee0def0394146ed8c30b91b0603a26c88df5522ca97404520200a1739193e8fff022c2f4741b7e86e04370a1b8943988fde46d701b601b660db606eb01bc01be40dfa07250399c1b740df70374037bc1c74070a28dda29bd0a2c0a2b04d7847150f688cb64249246f8131e04c804e502ef91ef4841445df82f3838fa54404210a3168192e8d97446b0afec19e405a907e3a1a90120e8c7330e10c9f47ff814b8147e0a3b029003de9a75c8db306f781c981cb4537a43da2419c1fbc9c7d297a14bd4a91e045846dfa1b811b5c06d806eb037e81cce0dde06fb839bc0924d1bb465b22498672289c7060f82dac09a28cce449d212f906c41005113c09ce0d518414864fa1b591b648dae06d9836fc1bec0e0f0376039a808b084500249228ac14de852004e5832d9183e26ee1ffe07de6547a2bcc10be04520285024290b9c8c9e47ff950290a6205342a19a1b591b5e8db246dba36b80db00db3036e036fc1bdc0df60378837ec0dd80e6a0727011618ea0044607ef212491276543544c7813241ef48bbe45df812f8723604dc43da2272838fa544043280316886528c9745af858186cbc32790ca8a0d40637832591b2e8cf203520c94930e00b6f095304e8426c04d18200b4d95a8468db3037081bb00de406fe022c22228088c04144249213203166857013af0401436f037bca8240458444514e2508288dd646eba13201b5c06d80268a37d81bf609b68c310c9f46dfa1b811b5c06d806fd037dc0e554d66a810047aa7f306d646d7a36c91b5c06d806d9836fc1c1e0dfb037601161088c0492451f94e90e1c410051ffe53e707ef2f4847a3abe90020a2111809900492451f94fa11b6606fe0e1c218684ebc1b7a9c4c10051ffe41d229d5a28fc1476052007bd34eb91b6606de06f781ed18ac21c7d29e3a37591bae8dae036c036fc1bf60e0b022c22228082884c81e92a13456afc8619026c2fcd848523279193e849269c48249808b08dbf46d70399c196c8cb7032a2835018de0c9646cba33c81a2e0d2a03520c9492102d301025089fa837081bb01cd4f7eea7428db3037081bf80e121c38422c229bd0c3409b313ad040147ff81b781bde07b469c6a37591bae8dda46d701b601b6c0dbf0707837ec0df404584537a222882124716a712045846dfa50fe9c0c100511140446020a21249099008ea1abf3d2586dfa1b891b5c0db606f9037e80e154de209a8c14513550c9e464fa3ffc14de85160515832d909248ccf022804715131e0f7a4e3e924f832a436c92cbc8db302461a9e864fa6fb91b7e86e04370a36b80db00db306fd037dc0e540def230c2198607dc12c80af852e02971138f095b007d103f083bac1e340f8a07df83eec0f880e9a02855344823d016a07278edde099c09e6299f233b810ec05a87b2b07e24673821d8a6680f7643d9228387a041008297952f385058f4082010040142e72327d0f649c7d2979a276c149c0f4f479da8674a5e8530046d9836c80dd00def039306fb91b7e86e046d701b601bac0df720728e558192e86cc433d01a84a6124bb80268a2ef90990391b020a309a10a2c87de0800840144b9025ec13e484144467810882064130697ec1b84353c9125116d040146d9037bc7a4a84d145ed025ec316a131a2401274aa258327a9366b306193e89db07a7a3ced1476098f10d1a145814561c06065b26a7909248db302e0837bcf00c39e895b01dda08028abb290da281ca59e88260413822f8117e0efa077f82798a5a207814507076e8677016a1ff4d4b010e90078a07c3821d8a58a29f01f3f0bbe44cb104b826a433b813cc40174707b415838541739193ed2a945db81770181c0c0f0304018241964075405d58176010ec52af4647027991a0c1fc9141c0a0b04f314a4d0a633dbe0b9c8c9f6948a2ee817760caf0757032ac195c529a4677529c9200a8d08816416a09dba90061fce8a0e0505821d813cc509e29490595a741414c6849d4a2519dc04016945147e910fe0440955d2eea1faf0c9f693f216a816ac0e9f078f81f50172e872146d701b5a72fc100508f4525c4209021fc08800442040d8207813cc08760459a36fd0dc086e246d701b601b6c0e1b07150399c0e180714072386f51193e8b4705a5938a516ce0b8a065b346fc0aa5053a080285ce692323238141c0a0b03d8821d8a49e896e05d78176813cd339e77b096565ed9a11f811fe06d646d9236b81b6748eea47e524303ee521e82d411d34a4643db3a47b0401519105ce9deba299a76b41bb80e420e6a26c4a297c08ac08ae26bc953589d08aaf8200a17390a780a7a9d83040142088104810fe044003ac3479c459c10f01cf40e7e074701d281d3c0ea60755947e813cc4dc923a6ce838485347d108780916073d039f81d1c074a074f03a981d56520744ed0276c1d0c874142290223c955c4abca2c551f928ff91d347b6651f627412299814d53b5a9ae48ce704f3021d8a3ed396a10ed47da10be51f6277a4ef585371414880441005a3b851b2445f022fe8f6c830c9ac540be13cd47aa0a1408760903050a043b4c32850b890686dfa1b850dc48dae06d9836d81c940e6703988391c20ce57ea080284110209021fc088004410221012400922075407570279811668dbf4370236b80db00e2a07250399c1bee071403a121739193ed1bd065b346d0177c8b7f030c057685b38307c2b4c1739a3680bbe4264813a18efe8a5e863b0c1e025f09ba8200a1739a21a89da04ed8295c149c51a3453b814f014f40f8703ea01f601f6d2a36080285ce68cba12d812dc078a078f82ebc0bb40784443b13bf506bc1739193ed12328bda3038181e06080304832cc17560f57489381e8180088db306d903868387208b6437021b601bee071404dd215a50ad0897b02d88a8fa8b2021d80b9cd16528b121df81f3405d605d903d690f44a0d746d9836c81bde072828b3a323819dc4a4647410401461bd132a4a20c9f842f945868a3d3ae68a1c1739193e8c8e0677145250c50062a032c01df81eb4a3a049002835d142c067846d9833c81c0c0731068792b4894908f6e5dbf0f7fa530b27ec79bc327da0b0514024a2127f820104dc994ff040142e72327d186e065802eb02ec81eb487a250460835d1b660db203940301ca24884c8020a225ec0a1426aa0cf08cfa4679033ec1b2e0d7e064ba85889bb41429e9bc327d0b540b5602d601fa41fac07a943cf2223c0b9c84520459a36fd0dc08dae036c038a81c94071402bb215a50c328776193ed0c542d502d580b58065a078f83e380fa807e907eb01958a1f60b974390a36b80dac1c39982f06710298814d00a6c0a6e067703f5d10ec505802e522d2c168e0fc65cc1130b51b2e8cf22863a36fd0dc086e146d701b601b6606d606f9037e81c360e2a06fb81c300e28072a06f79433908a4414e42bb230980c32062142a92182809904618958d07a944d712d45177e503243cf303e4547c22d9111e1e7aa16a850c03c481f080f940f9a285da11e87b66ce5b8e9b09e6275c9414820101bd4423d4e5b864fb3c510ce20531029b029b819dc0cea033b1419d10be5097428881dc00f140f8707cb81f3812360f9f660d85926811c46ae5a8c399d0e6c945446d701b701b7e0ddb94c9505228261424d0f291e460b9c8c9f5046127d11b7e86e04370a36b80db00db3036b038a81cac0714039501ba00e504f750200a1739186e100842eb02ec8180e3d3744d5341d40908ce68120f0401461b817200b8c506c020a2227c0990042e8f1b0401461b8222c12f6042099270c9f682ca1da00ee00ee7077b81df8196c8e674735236b81b660dbf06d94a9b8267502e8390a391d1b5c0db6036b01b8a7fd4399d0e6c8dae036e036fc1bb64eda080285ce464fa29dc0a780a7a07c381f601f6c0bae065b2399d0e68873646d701b600db80e270394838ac1bb6503242da02e2c0924845115d50c370567b2a3856753ad064bc327d9f10851103c503e1c1f2e07ce048d83e7d9836087627da03d2da03686d646d7036fc116c888f1e6f05ce67fd236fd0dc2cff946d7036cc168e0e4a06f781f19985ab98206cba1b3119e4067a0342034a80d34069c06cf01b5096a28d8a05df925c9281e054105df230589770897228134c0b080304004200a36fd0dc28dae06d9837a80dd00def03940241d0908846c023093f140828903102110216811de0f724206213450f8c85190639825c8303c8d9743662366919e4067a067b81a101a54069a034e01a780d480d9e036a12d451b1406c804fbb25c9281e0a8604f3a289c182cc00208028c37040d020f81ebe84d144d532ee018bc0c0744cda325d177e047806cba1f1919e52d46080285ce42291221908b4861906dfa1b810dc28dae036c036cc0dac0dca06fd038b80e340e4a072d836e80e2806e806f7813a1177cc14502640263c723609aa420a23228179c088b0210a15a10ad488d60573015c80b900aff0483a1664479c327d9ef887d807db032d91cce873646d701b701b7e0ddb043b13b6a7bca1e5010ed1e4610ec05ce464fb3d79181c0c0f030401824175605d824fa322181b7e86e146d7036cc0dac0dd606f50386c1c5406e81e9bb3c610b8c0b47254e4ad782e7230dc94a2cc1b1e81040210bac0bb21046127d11b7e86e04370a36b80db00db3036b037581bd40e1b0715039580e180714039501ba00e503d37460381304135489720200a30dc81ca4f314264010513b64083e04bd810800908861102e4056a8200230dc186c4f1842e401718168e07e66616a365d0d988d9b4679019e80cf806bc036101b001ab64de042a482a6815dc840c64f94dde8200a241d5dfe085a13374ef3442f93bd09e18878a07c3827980a153a9e080285ce6772817399e0c85dc9deb040142e733bd5096c096e079702ebc0bb4479c46d9837bc0e500c3704f30565d134c8a16180f09e69d05047a9a974ebb27684ef0843b2341a774a16a00fb80fe703cc01fc813cd3726080285ce63c613b850a780a7a03ec03eda760d3b7d0f29399e13cd3a0e48023f9e1cbe873146d7036cc0dac0e461ed9c77da3a6924e42334bdb304470f4602494327d143e051003c503e1c1f2e07ce07cfa16a013cc0a160537a70ee553422d928bd29b29548493923c28124908a205c015d50c8e0673ceae8390a391d1b5c0db603714af69ec7818b818b420d4105b24d30310d3a7d0f140f879d4740176753a383d2046f6ce802e8e0f4384b0c683854100513cc087602854c3d8200a1739193ece8c45db81770181c0c0f030402eac0bb04e8e45a582d1c13cc087602854d1d84f3021da741427989cb44e7c47db12a90233e1bdc0249221d88a1cf6cc8e62c9f452e4a16d01b7e85c022834e67043b010050b9c8c370816236cc1b6406e806f781ca0566c85d605d90301c0a1447ba426a226a90908885a7b050f2e936b05d4484a818e00a980be64557a13109d0cf6ce60bc77e04d55306c9c5d30b60b512c7a9c704e3a271e12b940fa207e10775816a016960b4703f123ee998364c2d46cbb38b819e40684069501a680d380d9e036a021d80a14209110460f4089732cbef96a33e724579874c873f12b9478d410050b9c8abb2716a25b8175e05da02d4021d80a15339e9ae1358a099d389e193e8b8a05b391eb82e732aa0567c100108028b9b42e72327d186e4dd545dd03aac0efc05d605d9032ac0b500b47043b014281fce87e654b6327d141184c1b25a9ae6081b7e86e04370a365d0d988d9b46d701b601b660cf2033d019f00dac0e1b071501c500e5407281e9ba1a101a54069a034e01af00d840d9e036a01b001b140d5b0603813041354897226f021530154e0a9a02ea210312738882a060b0105192e404c81eb50aaf42a0cca585cda20a80a840a8f0557a15a90a98060a09ce05d48200a17399b928a77029e029e810ec4c564228844dc116ccaf12acf040142e72327d9b1249f450488f4081b7e86e04371236b80db00db6036b036ec1bac0df207050386c1c540e4a0739037781bee0704038a039bc0e144b1426cd02e5d984c0b7f02e002ef9196c84924517022389af288fb0240011a43c9a0a6f420a26a8829141739193e8b8a05b3816d0962c0cb64249226b80a42134a48f48604911fc0bbe444593560537cf6cd11fe047e036b236c91b5c0db306df81bb80e4206ec0735135dd08a208ab0249216d0957c24ea193e88b3444701249445654d60b503abe0b501e0208008541062d8325d1b2e8d9b4679019f00d78069806ad92a60133c95e2155f040046cba366d9aa60cf2033e010310d78069806adca9888e00a2f864fa2dfc0b804aab196d0b9b46cba366d19e4067c035e01a60957217520800890a442f934e9122c08060405016a0168e0eaf474da339c985a8d9b433e01a08099c219e0b504b1e26992339c0f020f9f07eb827991d0410050b9c8c9f6686133d1176e05dc06070303c0c100cb2065983be8175605d805a582d1c13cc49c2028503efd93e88dbf437021b851b5c06d806d981b581c360e2a03860f4dd95ae881a044f810b8151f315a0800890a45cda11701174045e048781e01168e0eee64ea930b51b2e86cc4679019e81ade0d77035e01ad8777a3bc242ea21550a3b410050b9ccce644b701da80f140f1f05d78176813cc49c2028503c69276ef4de080285ce464fa30dc99248bba0657819601dfe05d605d9032ac1fce8b47260d81f992c9239822616a365d0d9889e624e10142819e4067a1509a82300fc28684069501a680d3806bc0361036780da806c006c502aa8155649f446dfa1b810dc28dae036c036cc0dac0e1b071501c500e5407281e9ba301c098209aa44b91329527388c1624b901e89437a3d6a08028b9b461b817510c700be64613042541eb484520264076c80aa404144577225ec08400b8a0308856a820021005173685ce6622229dc0a780a7a077503e1c0fa807dc45a39306c1f4c964924ea8e608985a8d9743662366913cc49c20285033c80cf40cf71509a1f450d080d2a034d01a701ade0d77035e01b081b3c06d4034a01b001b1406a8055502aac98ac845207a73315c0ba89095031c02f9908480987208ca20b8404a1ec698a325ca08b4c14e6567a36fd0b80968608008c9e4328030580c42939c4613020b85290840c4923031cc108ebfd20802cc3a43b9027989384050a07c53005d1c1ecc0f0e1504016614222f8117e09e624e1014280eec84814374236cc0dc24a90116d0c9e464ba32597710862c74e14c1c07ebcc1e864fa2e5d16fe05c0065b21249111c4abe958909e602852327a60c4c1aa5e74c08a56c03eee604d302508028c9f42d502d58172e89e60390a391d1b5c0db6036b01b8808b49bef116d09e6980b0b9b467d24cb4ae642b584122208c1e8102d2c97528bbf25e70592497b20c5b064ba365d19e40684069501a680d380d9e036a12fbc95b12e66137c0541062d8325d0d988d9a4c10a19e819ee0af306c501b2092e48cb7060b0877128129125079da25c8116c8a2b249b05ce64fa236fd0dc08dae036c037581c94072c073792f085df42e6d0cf08cfa4679033ec1b1c0d9706bf03259192e9c6502f012d982a08316c192e8d974366233c80cf40d9e036012edc0a1446fa193c8c9f44b904e710c140c16032a2333c196c8b6705cba17000924863442190b4725cc12c9d1b2ecb9f46790608515e60fba42854b5186cba33c80cf0164925cca2bce1f34142a4b1d27d11b7e86e046d701b600dac0dd603780386c1c540e7206ef01c5096284b5825c3233c81b2f2c9e08008b9b464f219e01a540d6f06bb81af00d840d9e0b248175196e02fcf506a0195196ba8aaa031b028d817cc842413170c9e464fa3ffc0ca00cb7065b22dfc172e85b4258b012490f50893b0290812a50c70054c05bd011b02ca43279193ea0d4032a32d5592945930964e938196a10b6f0667a2298c0f0e9d4aa5c821c5cdc242917368c9e6593a365d0d988d9a4c10a33c80cf40cf705558345c1a54069a034e01af01b3c06d4035b01aa00d9005d4484a81885965e8a37028e01464122e86544aa5a2339394c2429272493e3427025210127c098725720a5b85cda3279192c8c97462f018b02a988c72063798cba22e23e79168e0cf2067383e2d0d781ebb77110c9f45c54a058200a1144113e49f20249210510b684abe049d220fc246a2e5e0800c9fa25800103111be0a9a0593a35bd95841ae2119405420587af5c527b235ae0e388e3a46d7036cc0dc2045a445b2222c111c21ce080316401b7f49f0490025ab80cf0932d0679049811b2e0c9745cda2e78978c2aee547c242917368c9e461d032f8135604e2432a26669128c066c42f8898e8579c5468200a10510aa4181945c5057484c7828ec280c2859654422cd1b7e86e046d701b601c540714057522e28567c37c81bf526da23ba0c1b0ad50cf2033d0343c0d1923720b68049929c11c39421c1298253ec13084cf42798142c3d974833a1c991c9c8db3036e040cd1b6e70e614dc1008605508b3865b81249124c846e151e85e90ad30a16690b094b0925088e221f04be09bd06bc46bda33c819ee0d0f068d13d5844f85768e1cc9f49dd50419decbc10011736947504cfa26790ba8883702f90aaf84478ed78579c6998447861187a721148226e08b346dfa1b811b5c06d806eb038a81cce071405752ef74567c2e6937b91e1a193e86d646d9236b81b660dbf0376037cc1cd408b35f198223809ac04925e9a217000c3488a6173493c94390a391d1b5c0db606eb01b8808b488b642271232850b4a0f8200a1c8594b68dae042b10a28390a391d1b5c0db606eb01b881166888e0249228fc9a54327d19dc0cea033b01e601fce1d32196d0e6a46d9bfc583f322d19200c100108028b9b450b1283d1eb487a2506ba36cc1b640def0398890051edc8b46046591dec0fcc88fa64fd0343d0d148cf2033e01b081ab615b6430f030fc943a040c44150150808288aaf42640153009a285d444b9018c18004100517368422054d01051155e897b02a0813450ba884c104c782f990c783dfe7bd20799506ba36cc1b640def039308e9d20ce414509a905b405b381249196c8a3f08f48472c9a54399d42bc0dae425f0a167bd30678467b233c819ee0d0f068d48dc845b21169113e76ca168c41f60800890a64ef8325d1b2e86ce49efa33c819f608ca0463819e01a2e0d1602062245d242256220800890a43160316c41a81260499684f5d241c124f263b0af223df22bc924743279937c477b064ba713018b40654505b21b410da48cf2067b833ec1a1e0cf6068dc000855d82bcc7ce5151a88e236ca1b2e86ce4e05a33c819f604aa033c0345909dc1358274410059282173a0b020c5e064ba365d0d988d9a4679019e819ee0684068b834a80d34069c0352036780da80d8a035401b20933a8af30fa10fff21d982bcc1dd60776078d03a680fbc87d103f081d301f760f8a07df812c810ec090a423d0142892801d321046082442010496344df125c9196e0a271056a87713c24097204930e4f11eecb93e0268a245d168e04c10e700ecc87dd432790ca8851c030b0188512148b9b44d583069417e9c144a4202e78248a89464171040142e723d3d08a4214f422d232dc1b7e86e046d701b600dac0dd60389038a81c940e6f108902ae8172e85c002492249842368a2e05df8868d177c8a3b118f859bc20a4287c0a2005118247096e2979047a05a7c850864f21940144e0b5b865343b390a10ddb4dee21b700e6c40227ce4492a5beb91ef9909e492d42be015ea422c3ffc0fbc8af61d8f0fff247183f680fdc0751077981de80f2207c807d583f3c1f8e859e1cc111afd57620f3e63df31ce0188cc12006cba366d30420c2603ef233c80cf807aa433c034a80d4806bc06ad8277891c80fff0763a17391ffe04520447812c008b4a0d746dfa36cc1b5c06e8070f037581bf40e2a23a381ed11ef4c8b31c75814280908890750e6211b08f528a3f04750459813ae8aee45f58552842f95b6a46da217c6fae47be46cba366977ca366e2422ee4a0802c8c92459222f8117e091e048f83be81dfe0eef42cf11afd82400776425891e7d1b6606e809050401443f811000882074e42cf0e6088d7e874263df231190c141821061303a1d13bc073c425901169910c86e04297181382853994a457a60846faf1efa080285ce644c229dc0a780a7a07c381f501e9c8fa642cf11afd1e74860a2090027780fa2876042590223c08a4137042e0414ea44921e390b3c46bf6090012c63dc457c009620c9f6442a14400a2207c647a5ae608188c8c26075f21148c0e4327d90a88caf03bf03d690fcc859e1cc111afd576207a263df31ce0188c860a20900365d184c07e14679034a80d48076650ce8114841ae845a46d9836fd0dc086e40374036b80db00dd606fb8133839e00f7f428511ee90908846c23d4a1230094c08d742e6214d2134520141d8c0eca241f4845828547a085cda32791b2e8d9a4679033dc0d780d9e03640fb846234df5c8f7c8d9a467b81b20188ec1200ec30400448531e718e9a0db3037411eec6fae47be46cba36691b368cf2067b819f00cf006bc03640356c188c8c2603ae3208108b808ba045d811781016048602853ccc83b1320409038050a8e0b0531029a014d80cec0cea080421cd10e6c86d8036e037ec1bb7203e240056ba080284844483abbfc346e2c6c420a224ec094c082a3161040142e72327d8fd647e046070303c0c10060907aba1e8180088db306d90114837dc8dbf46d7037e81c54248644eb22bad0a5c042e0c0b0414864fa16a816ac07a942e521c851c8e879e46d7036d80dac715e154c37d723df2365d1b348d9b4679033dc0cf80678035e01b201ab60c475e8104020566c41208f9547c1509b070558f54878a1dd60f4f47dd256b942bc1200080401429f16c229c20a470553940a310233f0c9743160316d7e7d1ebc2e7412c40a14241e0f140f1f03ca03cb81e34878463ce2142813be90b68f38c79b46d981800180c519a0b682e6a12148b9b42492b1b1124c0422048ba146830d827ea8ebaf7021c8c0e6a08041bd487354792a3ab31d3420108e674735236b81b660e1f0393474688044735864fa1e281e3e0f2e5a2b0c3615dd06d646d9236b81b6607210376107c883d05cc8715238ad1b5c06d8039081cd0dea413a914be13b2173485b447ff06bc46bda35f919e40cf7067d8343c1a340cfa80010fff03c803ea8ad4c10050b9c86e8037b037bc0e4c07311e7faaeb5120e8bbe43272277c17ae09a7442d027fc4cdc2fec7dbc29b820108e674735236b81b660e1f8d710afa1dd511cd58e9a0db303884746864fa33ac0ce832da1b64941b46d981bb01cd43bdd21e905095dff040142e722ad90ab4854405450ef405df436c928368db302e001bb08d5eacd109250d174e14233c8e0fc1bb01c8c0e6a1edb90f482be2760a358c728864f21ac50d648cf2033d036781b1e433a1d7ec7040267021d88e348b3a02d402d1c1f6e8ce705fd87d3876188a0b88e504016384af6897e2e34841e84036cc120e84844370838f81c8c2c141b81223a810ae2c4509250fb745fdc70582bf0f525cd04f701f16d1b9d19ce157747dba36791b3e86d24679019e819f60d57035881ae01a3605a0048521559155c85fa061f0217c158e8562424b02d68122e857c104891b29ecbc24290b4046c607dbb1b1110be1c39455721b591b648d574356236b81b660cf2033d01c840dd80d1706b78341c0d6406b623608f669122e8b5a02be0f6c1172e8b4605b791b083e94142017f6ec320af845650f39046e0b2508c702d705868c6c0c47857b91ab08d6e46ae46d981c407ba66fce8d66100618fc2efa0c180b5b0ac5086e021d04148278879c86d9bda28ac00c9f872305102354436c928368db305bf8f564899c12c42c22ef3e0e428e4646d7036cc1bac06e881cb0db30376404487ff83c3c0f8245461f1f040045cda3ffc8c6a85380539029cc0a740a76074b03b980ee80f1703e083e181f4e0faa47d703ecc0808080e05592355d0d588d5a46ada33c80cf40cf7033e034381ade0d9e068381ac80d90068a06cd855dc8ca689da04ed813b814ae052903d321e711d7e84b202851101012148c9e47dba3259192eba0b423e223e98cac06544637031bc08e8890b044382c28563432790c180cba0ac50c9e4a32a93fd0c180c2603ce2195120be0cd6033401e990b2209de03e922dec8c823afe09623d1a7b4504b20a6c815f07b6c8dae06df81c8411668886056322d68168e172a08008b9b47ff9182912cc0967025a025a812d60e7f076781da41e1e0788078b03c780f208f260795810180ba015ba03ad212c80a1443d1230a03cbd33366f4e080285ce613410c4820a421d88c2089db23058f07a30583c1d879e3cf643061574a213878287ff915181fb407ee03a883bcc0ef4079107c781f201f560fcf0763b1795182e0a7f05592355d0d588cf2033d035781b3c06b20abb9143d83a409da04ed83f790f548f3e4258028588ab210cf4229457987ff915b88b8a45b107ef212c0142c45c222d8221d88baa45745f75833c815648d8e62610fff04ed81ea91e7cbe9022e32355d19e40d1702290f475088c0492449d816b8840d0f3e2b8c19c819cc052c8aa745be46aba33c81abd156617368ab242ac2fc308ae2855e02ae233c81abe8d8e067b818811af656be83a4fd121ffe457744ed814b00a5207aa479f212c08b4c3fa11fbd0c9f450b116650ce80ceb065b2399d1cd48dae06d9837b81b6407267ff5040045cda32791ffe43ce4679019e00d7806c206cf017518ae286ac433d01ac808a4457902b222b190c180c3b02a0019518aae040c4667810888ab0457647bd236cc147670e2110c08767a3b43cf8ae90db20e1cbe9686cf055dc7dd60ab242ac215022abc3ffc09e43cfa7b6686d646d9236b81b66072103763db096448894108b484512cbd0400460b829fc0c5c05564a04a2128105d046615ac157218ece60208008b9b433c01af1fe84100117368c9e432a2fc181b3c86d04679033dc1aae0d7b05592ff442ac42429193c84ce21f3214301436050e050f03a3c1dbe077103c481f081f1c07ca07cd02438091006528a6504f11e6d075e42590279888b444b5228703e7919ce057c2287914740a1408761e81040207c5a8b470adbb146d141c0a0b2a9705081fa222e6d1aae8d5a46ada33c819ee067c035e01b201b3605d449830c46853f93f286770285889b89c39421c01b591b6486da46dbaff881b5c0db306db01b701c2e0df3071301c001c9c0a7e02a302ae820ce0ab247f5a3fbd1aae8ffe067901ff81abc0ffb07fd01ff015ac055c02be01fd91fdc8ff707fb01fe81fe644de03fa21fe11fe409ea1fd509ae61f404d6a0b0afd111aae8d5a46ada33c819ee067c033c01af00d90068a2245a295814b4047c626003d290800857c02290572808b4840c4370a237c1b6641511f17040046aba356d19e4067c033c01a700d14047c4a25857282064217c890a0f9e46770285882c292004219019e119e68cf6467d233c80cf40cf7067d834181aae06b106c7034e80d8c0d5f06bf1125914fc055649c2a305c0c448c2e81f90a7e05cda1559891a05d4460b81889185e8ad77f4f054c20a78f8b8623a3119182e1095079b2fae47a542e6d191c0ce7223a248010a100678467d233c819f60d8e06cb835f8188e8c46464b2305cc6a511c1141c3d7a0af855322b0440221736c45c467901a900d783afa433e01b24188e8c46460b83098272405d442be03d290bdc0bdf0e93827d83dc41a441a9e7402080089db052b814b00a520f4a479b310fc0a14087620b083d791f3cb0f5453f03178119e0c9746cba366d19e4067c033c0356c0818855644250ab2a212a217c24008432033c233d919f48cf2067b833ec1a0c0d570358836381b2e0d5f06bf0221c884e0f9e464b229f87d9ac14c0ab90cee050b3eb9a20a228581f3c8a7e05592355d0d588d5b4679019e80cf80d5e068381ac80d140d9b220088fa853f02ac91aae86ac46ada33c80cf4067c06af0341c0d64068a06cd823e988020f9e46770fae587d070e6192e8b0a062d8232887f60887214d040045cda3ffc7e188d5746ada33c80cf8067806b3035dc0d78068a02062175108f888df0425816f1d87415f008a502920800890a61dba22dc08b808ba045d811781cf6076803b803b9c0ef00ef703bf0201c10160486023d012c40a150f362aee8d9e46790355dfa242e6d1d6489e6043b1058479c6878045a38339c83a40eee453f02ac90aac886742a6033fd0d008cf2033d01af00d6d07b281ee885f20a190ebd13cc57620800855661a232ada1b983acc1d940766076301cf00ec00eb621c703b3919ce41d2218990e704d088c1703060bf3d141c3aea08008a4e029483ae914fc0c5e02ab2325d109406cc608ca19e8082c082e6df90cee050b10e280963058624008432033c233d919f4bf064679033dc19f6052c08dc234181aae06b106c70357c0da00d7e075bb0c347d20055c083c3fb78200a12c8869c88260413822f8117e091f077d03bfc0a14048146e721ba11b5c0db3073381b8420103f1703c0a339c83a4040042be0116908a40eda44ed8fc180edc8a0e053f015598244884a0417040ca195219c419ce052c1f83048000a144342474b81f51272c20ac1095046682b4433c478f81fa41fac41611faf040142e72a7bd0b502f14219910ccd12dc0f2e8305417d7dfb05ce6174a2eec4802c32702be08ffd474a22da0a150ca275f0327a0b030b8e1b7e86e146d7036cc1bac06e87b85431c05df2132409d48be709a904be1c8d89ba86d7036cc1b6c06d6037401b88465012120a1104220990089e1e92a135117ce275e17368c9e4900210c0086406784679a33d919f4bf064679019e819ee0cfb04ed834181aae06b106c7034281ace06d006bf1053114fe055402ea218500c40860c02b0815780ca8bf1642b6216e8226415f02a9ca3100e2d8116908a28002080285ce423d10a8d0a780a7b074b81f500fb00fb6020702eb817660a7e2168bcd986c72157119e4357a08008c8e20e901559109442a744ed81490149c052907a723ce985840fa65f6107b185a390afc0af88c5619d410084733a1cd11cd4873646d701b601b6606dc06df837381c6c072e1e9ba376c120e898f023b0322809248599422302e3845b4a491182e060c14552fcf82002100583168c8e20e9109a910fe04400221012440ea80eae040d8246808b08a7e06dfa1b810dc2855646d701b601b6605490425038a81cce0dc70374109c88506426c0e9d0c9e464fa153048f8057c20a722bad16de0b7f0613032d9188c8cb70c6c21951148e0c6e6f6705240527014a484d8074e5f610e8a85a38235c242506888401099a12f6088a09bd040042e72327d14fc055642a4821288232882a212490871181c0c0f030482eac0bb0425113422305c0c182f0c5f9f040144ed83d5d0f40c00446d9836c88212f4de0b9c8c9f4314018a41956423d1509b08f9163c0b4702be4229a11687e6a11a21724168e07e642a6108b44d088c1720e2abb282be108a5163c054c211689a11182eb78a0a480a4e02948fb087b741f9941220b7b02cca17290e348e3646d701b601b7e0e3b06d7863e85b741005837690084733a39a90e6c8dae06d981b701b7e0dc606e7036c81bb604146103a172409088907442b8b11446bc1005116c845a42270215c0924849809030400464fa16a816ac05ac053f015590a92084a208ca20a8105c41df60f5a1724168e414e422901ea5838b048a28ec17520802857c02e521c851c8c8dae06d981b581c5406e8020a2461c57550740172c872147232391d1b5c0db306db01b580dd006e202422ec78483cfbad0a52fe82168e0fc660e18fbac0aac854902be0ff35184c0c464c6c2283814165532080085240527014a47f40055644250fb087b3ca84d7c5a85240527014a4168e3fa0020022e6d14fc0556442510465082c082e1d2d105401ecc854c02ea21af119e40d970c0f015f0aa5c10050b9c84b604b7025bc1e3e0794079702ebc0bb43d3746d981bb00dfc0e6a08040a84d13b63d4803c221249147e045009d1040142e7305688302896e03ca03cb80f3085a802be10e6864fb05f482ca8cb25e290c9f465783f9d19dc05a81200a397d0e6087314733236b80db00db3036e037581b8e071e0384839180dd42c1402422d1850930235e82c20fd779b30416041709f28677016a07b44b4841e840d6c08028feea08028411043f811000ea80eae03ac233b80b50ffe6168cd222182e4eea168cad2e27f62baa56961f9a0aac8b9b454b01751182e3fa7456b86208200af5cc2e74327d143e0510028881d200ee4078a07c383e5c0f9c0ebe42590279882628cee050b029bd0b50d2121f3e8ce714f8412d82fa050182002fe8014fc055644250100108f4411944171048882343d2e13b6411f460bb9ee864f286c90ca02fcf462d9e4fa08b0f3782002219d2c1010320802857c0229011691b7e86e046d701b600dac0dfa06fb813a181f204c8082912004219019e119ecbf414679033dc14fe3f34068301ac41abe055c7f4f0c371c8d861084bd822284dbcff7d13b409db052b814b00a480a4e0294812c4814e85360675033b80cec40e75fd08f9f823d10391fd142d2dee141005193ec0d8445f022fc123e0efa077f832d910ec0e6755ac0481843b102ac819c40d35fd087589fa22fe801fce23a042e4c0cd9fd087f2864fa32d91cce8734473521cd91b5c06d806d981b701b7e0dce06f70372c1bb609074acb8fd111aae86ac5fd0033c80cf407dc07ada3d197a328d1703470dec85dfe3ff60479adf482494fe847ebc50fc6dfc40217f8e39aa0a140ad620464096836b236bd1b648dae036c036cc1b7e0e2b03760389811668aba022308439e8e500e014fc0ab25fd001d601fae0f9f076721e0410ec9396191c05a80200b0205104c0827045f022fc1df40eff1ff48eb38200b005080ec84110209021fc08800754075701cf110ecffe60b9c8c9f6033a2ee81776065803b3290050af80e5f4398a36b81b6606d60e1c902ca01e1018d1f0e404a0ec1404d03ae23add1d940ebe075b0fe4d6910b4841ad80f4200ab88db306af2357d1c7c0e460679033dc1aae0cf61f64bf51864fb01211966057c201c234da022a1e286909005e8086f6461c8cf6c2080285ce425b0565d7a90057c15d78defa01c900d910ec3ada10ec1d8214fc3f9f1565402803ae23add1d940ebe1fc9a15711abc8d5f4679033dc1aae0cf61f64bfc382e72327d387286d646d9236b81b660e0f039081bb0802e3db046070303c0c120f57600207a0864fa287c0a2029be193e85aa05ab03a7c1e3e07d403f483f581d8c8b964390a39191b5c0db3036b070e5a4441bf07a688a2b022309bb823e2ffb447d41005120e8484560a3da78e1cbeaf822c2444da444263de77c242912760450048ba1161119c05ae0443092f843b3ebb820022429118c04642619087619d189069ed12d6c07a10feee18fe05be0b330db24ac13f4b8979040c820022e6d7e0c3fce4abba36790da08cf2067b8355c1af60ab242ac229fc0a8005d4454d840c9f75bf44864fa16a816ac05ac05cbaff102ba436cc7a048db2387310c61c553da246d981bb00e120e3e07230fd457e8ad6c269080db3071f03919fa8c29f817368c9e42ab2fe9c0ba8854c05ef01d890c408b7b05a3018306910865446d9bdf584852305c207c90cf424b088787672fd117dbc2e6e0800890a46aba356d19e4067c033c0345c0d14047c447d25728986c100117368c9e423d016a07b448db3037601c241c7c0e4607350fd450dac8daf46dba36b80db006dc06f70397c0e5c0e4e053f0419c15648c9b43272355d0d588c6b10b8031587b4c0cf2033d03aed0ec48678035201af01b3c06b203600369c7eb0040c5fae0175117b406464667819511d74860c5ea50400460b8433d08322f2a173688e604fd21304131404d25e9785d48200a6e707e2e393c0483ab051de941b591b6e8dae036e0397c1c9cfbb610be0a7e15650e5f07273e4285cda19e119ec8cfa4679033dc19f60d8e06cb81b401afc0c965f6905d485cda3279173c3f2446790355c1b1c0d97064ba315c0bc00bc6031022ac918561c992401067809000fc6d1ab48d5b467b819f00d900d9b79a70400455921561150c55ae0b50ce8e173686784679a33e919e4067a067d81ac41ace0d7e7dfd040045cda2ac90ab08a7f02a03ebc930e21830193c8cf65b82a971d19ee0c2751513dc47b010401443b0a21d0b503da25e840d210674635b01c9e0241d1b660492471f0391811d4f9ce169410677b530b9b464f2355d1ab4a4ff4679033dc0d780d9e03640311d182e060c49210d5746ad2356d19e40cf7033e01af01b3c06c806cd832597d7a8b9b464f217b80c6c28d60c410b9b4559215590be0fa120800920005592156114fe054009cd840c82002e9d574b48d97446791c29e6985d4854bbeba9c9e3b71854b10489f50ab2247d200450051f811617d5c8db306f781c987d0afa5a0de406fe0384839a87cfe8a6f436b236dd09b40dae036e037b81c9c8e9e59123e900249228ac088c0458444f0fa591b663d7d42d435b08200a36c81bde0726020a225ed1d3c17391bac86ec46d7036cc1bdc0726083388e9d09a884be31631067316d0b9b49002155019f4b704158f04015efda148014de8a2b0249211400b8004a9422c2f48413664736582810520800890a47ff8203c08100409021e021e810fc0916073d039f81d1c074a074f01d411d4c0eab1efa2276813b6052c0292014a41d0c8741473ba12c87c6488770e1ca21a80dac8daf46d9236b80db00db306df81c840de2070e071581bb01c4c0e6a0804015f1f20c419ded5cf8cc157404521ed8222cd66880492451f81700095285764575216580c32154a111ef7167c020eaf42850f6fc0af8f8b27278ec46193c8c9f50ce82cfc08a4214f422d232a8196e051606dfa1b8143469bea06d701b6014760dd606fb81c501d16a112024922e5d66880b6f05bd83a6d303c8c7306cba1b3119e4067a06cf01b500d6406544336230ec41a890cf1158074c850b0b2240af81bee422d21140b2f4327d196c9c38428b028fc7afa124a199ef47e09623dc61ef28f7a116740aa60285016a053de90085e810e779644994e8553014287bb6f79209e21d061cee89e61eef83abd19dcf756191c3d0208040e4f1d8fc39dd13cc3dbf1eea83abd0b42a7be1cee89e67b2305ce5dffa30180bd82ada387286d646d9236b81b6607210376039a82010f6c210ec39de08a422ce0c280a9615b73d0109090a177777393c731f3d0220110b9b4623a51951b1c854c23670db306d93db39dee85cc8389038a8157415da080284340437841482be0173116fe05c01eac8492864daf6983274326d7b40193a08d4ef4a0b9c8c9f463f81905dc0436c83738d2220b9c8c9f4633018c8177c8c7e196d0400453f04134563457e03872103469113d914e1ca15f0afc4d2211b6640d61b1c86c84679033dc0d780d2f70190c9f5a42029bd145c0cb64733af418735420f820a4edf426a41751182e433e19f448020802844618032116112f66fae193c8c2b066b0226c252414103d8413200992ede6161e88fa4dea86b68200a241d0908846c02308b05c58d887d25b7d0216818ee0b27426a235bd0df08cf206db035ac0e640b0f462b064e8dc60c9f864fa558842ee0cb645b5028b817348a6f4390a391d1b5c0db6070501b882ac6148a4620553a13b6078447832565d1d6c8a2b02230c5546f7c327d092488d746eda1b700e6c0cb64319016c82c6430dc1bde07282ad106ec037f01249147e045013ad0c1704b90bca872fa39991b5c06dc036b037580dd4b1c66f6440220b9c8def0393082e4268cb2241114116279dc8a3f38712c8908b11c38451f849286d9bcee86770f6f82e001144290a906e0475012110802857c02e62506c1c8e841446db020e80dc422ca0af41d861bac86ec46d7036cc1bdc0e5f79fd057c3a6523c80235049286f781c999cd4277c13cc1d72147639530537a241d22c21c2608008b9b425a025a8e0a4ce8c79ca241e1b646e7214761402193e86ec0723039a8092494dc172d0dae1cbf0b9b5e6a09eb8475845fd5bfcf33113b409db03b623ac908f43cd61c9e0edc5191c057c464f0a3b1ca8b9538804215f10af42f1c4f742e6d193c8c96464ba1780393086680c41047a05cdaf2ed0ce20a6e067704021578487805bd902e781ddcaa391454aaec427a82a30192d3c891e5c0f25c3c04f2d4792a1577792d0a7e05cdaf0445784b93c19d1833982aee890746cf2367d0da08cf2033d033dc1ad60d7306a501ae01af62b2d42ea2315856d010760249223ac08ec0ede55a80eee86738f0455e142e6d1b3c8d9f4368233c80cf40cf706ab835281af6055655b405d485cda2e78177e3bdf1e1d2f16478bc3c7d42a08f1f854721e0208f4f1ea08f405411e07aa93d182e0c4746c72363d19e4067a06af01ac815ac055c02b122d681dac84f108620e4f0172c85c00249237590dd88dae06d9837381bdc0db203933699842f8ef510d908cf706ad3bd68673855dd0f008d9e4368a11e819e4067c0358835ac0d603c4c443b0eb282a08f11d1b6610f1462b0b0f837603918549e8c17056b015700ac48b5a076b22e5909e205c01c9e049282e72efc478188db306f781c980e620bbe5e12a339c14960a560abba1e011b3e9067064da19e818d6064206a52b699e0921504193cbc0e46b5a1ad919e4067a0355035bc0d780d9e03560363c0aac8c4648308919854444192782084f11dad339a151b8780951c8ee583c041bb01c8c0e6a087a2173116b43bdd0775a305c150e058646b5a561c35b410050b9c8db206f781c400e4c0bbe4b5b218000ab48a9f05f9810510840269e10be1b9c46d92506d1b6606ec0735043d177ba05410775aee749f9433c819ee067c035e01b201ab6cc1a0af0047a77b93ba0193f3bce057983bad1d6489e61c9e39f38559229fd527c311d182ea93e092488ea08290a9f08293baf77770401457983ac91dd6886f021a06f7008288db248b0036cc299e124a193c8fff0593a16490cd22dea0c70054c164f163f0b1a0eeb10908890746d981bb01c8c10f442e621268094c124a0802843604398414839301cc5dc8c327d1c94872646d7036cc0e4206ec0735043d10b9885b405b3844042494339c2aee878046cf2285c19e40d6b02c322c3d16b40c56222312012b9f05ce5dc48aff90c9c855a455b217e017ac2efa2bb8173a17368c96464ba18e090fc1739193e8642032002ef90c6232da119684fa080285ce44cb0132859982efa6ad02efa47fe113346d981ba00908a45c4769398f1d8fa15e022668db306d901b900dd00def02422241d08d83b2246738ecac76b6a3c80249237591b5c0e0f17f70a6f9da50ed5c14de97fb385521f015d28df5c0ec80ecb075f839dc1d64075a17f7012495dfe093b5fdf040144ed814900a5208d75d08220f876563b3150f801d711d6e8c5e059f8e54409a28c97475da13041b2eaba5067901d890d480c7313f50a6f4bfd855883860075c5d8d0eb782970252c09248dd648aa836b81b7e1a2205798761857981f8973e63b3a7622ec760af8688a0b020f465d5e8ece8249237591b5c0dce070781211120e8a6f5ca8b94e867381605d7a42cf83e941850152c2b7a08008b9b464f229c814e607c103eb0155949fe8d5746ad2356d19e40cf7033e036780d900d9b36bd0d2603549d00832a2183018b450fa732a100208008b9b464f2e6d075aa8ba605d3831281896062607550de540c908d9743662366d19e4067a033e019e00d6c0d5b0765ae7cc0fc08a7e0587a15591564884a020b040c820022e6d73ae3ac744b3812d012d4096b039f03c3c0f24040602e802cfcde9ce82913b604ee02920293874183aba5bca01d790af8e8d60af821f6428b22449d4122c786f640b3f0200aea641d74b9f31d1aae7791b5c0dbf06e7037b81bec0e3b039081211120eb955423b023bc092486ec46d9836c80828883a041f01e691e8e8516080384d1862f0325d1b2e86cc4679019e80d680694035081ad8746a8afe1cef236b81b8c0dce02422118411ae8b0f44f9220a80a8225ea6fae3a7e1d37a15e9d1ac2e6d193c8c0a0605818810d908f6a467b83178e08c3279192e8c9650b42316818dc4f92746ab8a144852317874b48c974230823381b2e8d9b4242233c80cf80dce468b81af00d040d5b06d70e8e81bac706218bc0c9746cba1b311b368cf2033d019f00cf0069e035201ad00d7806a1035b01a081ab609f244f7213d174743a4107dd22bf814fc2c3e080095ae4639820b808188847021209fa82002201810140e9b443395ae8899a36cc1b6406e403740121108c23a2a473ba1d05741a3a1a08008b9b446ba20a874208c5e064ba365d0d988d9b4679019e80cf80678035a01a500d4206b606ad8103113e4897a42f2051d90aac8a9a15fd079a475d23d1d42f887da167e1f4e0f61040045cda327973be39ed1beb8a84d14e40a7303eb01f490aac98d806aba356d188e8cf2033e036781b360c97464b21970deb42bec2266a4c94aa72467d65bc18317e7cae9508008b9b5cef236b81b9c048442308e78114e40a7603d822cfd8a4c2cfd660cde51cedc37580de039c90925075e42be0553908c2c3d60a520a0e05058666c1ebc07b01cdca36cc0dd806f20899a1249739237d7621b05ce423b02df8120eaf3646e7236b81c5c071a072d82bfc0b3485f8056f812a52158e5120dd0090754f7adf5d08f01eba0800890a42050205808b808ba022f012281dec0efb040582cfc734c85296fc52a37452703b6d18bc0c974d1ca0b382bf0affd2a9ca4c946d9836c80dd01a2250f8036fd2ff6450642da13da0b9c8def039306fcd6f2c82e615ee113346d9836c80dd00e1a038801c981cbc04844483ae5fc72eae5720b3c636218e4098a17cd0401446b08f2008288492442d8375915668dae058b21308200aae9437b80492577f81298129608ea0bfda1731082887214391220e8107e11a106d701b602e240ab3464581c500ad091b602b91c608200ab318080285ce420a2216dbeac31783d94327d16dc6cea11d60a3b26f508eb04c7870182494100509248dd646eba36b80db00dc606e58235d103423ce0a3c322a147e05c00537a2e595814327e1eec85191e9f048c04930dfd50ce40ce60673814a014ac052c1c020e0697230078007cf03f980fe20f2f075783edc0802a8825c8e0be3c5f4016040537abf0c0908890742348105111dedf5e0af83b3a0b9c8bcb02f509aa9c0dae1786c1439130a0eb8ee820021028102c0efb083223b6d1b3c86d04679033dc0d400d7b05cda17393928a0b3462b02f1c0ba88bda05df2e3e809088469024cb4ce86e72373d0dd086ea46d701b601b6606dc0733839bc1c8c0e6671d138821c6f8d0c824245924701891162b5d05ce464fad76819348bbe5c0f842d46e42210c196d090a42e72327908c20469024d01264093034ce05df22f68712838ca428703d7971988c561aed2d1843af427b90af8e08e08028c9e464fae2500ca88d9e46cfa1b4119e4067a067b81a801b1c06c6067b034f81af638a15c502315821e2b5da46d98397d0e0c0709039c0b29d1b5c0a6f4655033390dac370943050105115ac06224477030bd137c148a0af83aea08008b9b44f9227b912ce1cf944f98e0bc0ba88977020621089b8142e6d193c8fff062501898189c07b65b7f027b90d448d47467b833ec1aec0d6e058722c3d14fc16c20b9c8c9f5bd90df3470e88469024d01264699c0bbe43208bdf5195436ff6e130c9f4242237390dd086ea46d7036cc0db80dbe0389038a80e340e46073306cf414deb85f45b5032d96e3688ef6cdb35a4594f0401464fa39291c96872647272dcb81b5c06d806d981b701b9c0df6070781c841cbe0dfb070581cb81be60db702422241d08c20469024d012640930046c020a22e59594e8a6f44770215c16de0cdf02be08f6518ac0cc602b80bf3509ac84de44b90e09dc134100117368a72053981f046df407d25acd8f739b7f350f83b20e08c13e43aea0d408cf206cf01d78abbc327d09380a2e0aa90b9697c7b48f87ff83f7967488469024c010051ffe37025a1ba39291b5c0dbf06e70d0b0483c10011736a0c30b2481751133c899f426120c187ff815e06ff60fde59d2211a40932348419e60a6f97c78be80691e0a6f57e18c0282424327d6fb48499024e028ac145c048446e721ba11b5c0db30733839186fcc32da1ffe3cfa1ffe0f3e45bf8b96850731f282002242908b8045e040583b6d141ca8de4754173a6df0b7651be802cec167e3f3a0ab48ab345e70548844f0111822c4dec86f9a37c514df07095bc8236cc08d206e809090c9e432a24f9ce06cdef56f24846902422de895f86857c059f8ece864fa3ffc196cb7ad4234812110dd08db307230d691bb8cbff064f4399d57e88dae047783738483c327d6f42090746e721ba11b5c0db3073383918196cb5a407ffb7718200a3ffc11de0414436b236b81b9c07210242212682b12ddc6099240f2167e3f9a167e3e7a167e1fc6193e866e6f1b04014707a40ec384c1005193eb77f0483a37390dd08dae06d981b580e340709020a229bd19be4fb608028fff0477810510dacabcc06d70ddc11b9c072105970121109340b96059f8fde8200a327d6e728dae06e70383c120e8a6f44778337c6e9c1052080285ce464fadc506cdc371c1b92adcb86e8037474655031fc19368c9a42f302ef95e5a0bea0537a337c6e9c04144477ab5b86d7a1b69579806d806db038d81c5e562a0b9cb5aa5b990326d193485e616370bbe8200a397d1ccc8dae036e01b580dd440de080286d6071701c6808288aff04778b3782e72190468263723177d0e4a4393239391b5c0db3036e037380dd80db758e30fff059d8fc783188d2cc64d4327d0dd0ac3e46d9819b8891c12699d241739193e866e066f8b0f919368bea0b39348f5b370327d699c36550200ad6a916d437095aea815f1b7dc1739120eb59515d38dce8b0d8b9b867d8305cae5c10050828abe568ff35d508030b3b1f970b3b1f1706a113e50b3b0ec50b3b0fa50b3b1ddd05ce464face45690cb66f44ed813b814ae05240527014a4691eb66e1a670db6d1cbe87314733236b81b6606dc072501ba8177c848445ed01268594e8caa6d4d057c0200a24290b9c91b8475ba39dc1d64075e08620d1fc0828842202640daa06d520bbe59ed239291c96872645b5036b80db00db305cb237381bdc072e0376070e116de04844483a134514760461160b811b012e423d9475d2315815ac09f24350233c80d080d17068f367885ed36989a4ea31f96374da611cbe87324733236b81b6c06dc02be01b581c9406f8037503add5d06241e0802890a5b3b8d65508d8057c03ad039dc1d64075e086202ffc68fe3568464da10511b6c0c6b0321010880dd20ebb42422d0ad09340cf705cb22b581a160d1a034802dbc1136925608d2048446e721ba51b5c0db6072501be19cd4d96908d2ce920b9c8c9f46550d27518fc0cdf066f01480594e8c9b42da02fa81574057c04550aef82e72190819368beb140d0c9f5a47a15e0699c365246550d27518fcbdf66ab4b59542360d5f40800b631420481d481d54080a02670327d17fe356846db01ba41bb40e0e038501cc81cd604844537ad1fc19368cb6428c0b05c0c840cb70291226f80af4d3de17368c9e5b08a312c0c4c0c4e086202ffc6ad08db60374837680e1407320242229bd68fe0c9b424d01460582e064203db22e591f968f7e45b78141013ee8b264353233ec6b9410056c1c88ee6b6335aa465b82da86c12857c0ec92ae50485232796be48a1a050d814380f708f5e428202ffc6ad08db6037481cc80908b5da464da118418ac0c6b04f72d4604fbc100108028b9b5aeda29c814e60a7607b9ad68111de0414436b236b81b9c0e5f02ab212116bb486ac4230831580cf406b6161f04ce6bb310ed0b9d040142bd015f06ba088ef05bd81051172c90c60dad04015ad1a108810b40bff1ab42d71d1b6c05182ab310c405ff813516ad08b9646f7237bd1b6c0b6f06d7036cc0dd20dda070701c281c7e06d603708121114de852244df34e0820a21b591b6e8dae036e037b81cbed1ea193eb404465b211a81cceab5809090b6a2b130401420a24ef0479c100117368a72053981f49193c85565151a355d49fe8cd6282b0401464fa241d1b9c86e846d7036cc0dac0dbb07050399c0e120e46020a232d914de8b6a05cb215440ae2085e4a9b8133029141544d504100117368967025a025ac6aea846c19d1890785ff8d5a11b6c06e9038501cc8090889074537a326d08c209fe1ab187868200a1b680df0041444cb84d483990326d0c9c8c6b062b03c2956be85041a8206a4820021005173685ce464fa2ef967b48e4a4725a1c991c9c8cb705b5036b80db00db3036e036fc1b9c0df60707838ec0e420e5f06fd8382c0e5c06ec06f9836dc090889074537a2e59582e041442308126008d8085704770146016de23d942b80108808b00522462b033180af42fcd44df0135909bc84ce04b90d43c6a2e84b404b581e191e14850404f7a13e923521a8208008b9b43b20d40d14e40a7303a483b99a7242e6d193c8c4b0313031381efc87b647e5a2c990a080d6f4d0e89ef848522e6d69ee34e942450af091db68eeb476f23bb9173c050469b104004485221e810fc091603a623a2d0e888e9b4282029f869b0b2ad42a625b5820022e6d69c28a72053981f041ee6a2a30fa5075e075d21d8958a687614282029f869b0854c45470b9b464f291f00ca88c771a15a33dc0d900c47460ba48282e722ea8693a33da431882da869480a6f5a5983269587c2bad472fa241d1b660dae0376037cc0dfc0706072301ce0172ca10c42b80183809acbf26682610b50667256441cdc8e6f439c236b80db00db306eb0396c1b9e2eff1a0a8484838421c250db00db3073781cc4216a8432193e8caa17aba19b819b60a6f4384a38591b6606dc037401c900908849a172d2fa00537abf0c0908849a087a236cc1bde0726685134790537a383d0e128dae06d983929a14c1b591b6e8dae036e037b81c9cce6a0802b3a442348126808d404981a33239291c9c8dae036e036fc1b9c0db70483ad0b820a4327d19be0cde15dd0c9f5a02a32a8684eb44268ab0401472fa1cc51ccc8dae06d981b700dac06e1037501051230e116220ce0401464da397d0e648e6646d7036d80db806d606e5037580df006ea020a2241d11dc2c1717a504d48200a19080c823437020a21b591b5e8dae036c037381b96bf3a68528db303708d0b8120e86e94375236d80db8ce7208028fff042bb394834b0352d23ec37bc0e62ce6a0b9c8bbe43188d01d682610b50667256441cdc8e6f439c236b80db00db306eb0396c1b9e10310483ab05c323410051cbe8e6646d701b700dac0e5b037501051120e88ef0477064687ff8cf8c763ccfe80b9c8c9f465b2cf691cce8e6a45d5036b81b660e572ffd040142e72327d1ffe066e0763acf8d17542f7146d981b8408b0b3e60483a215c082886d646d70395c1cbe85fa0dd4b393436e0e668200aaeb5587c2c3706d98241d082886e1042b84588200a327d196c8e67439a239a91b5c06d806d9837380e5c0db208188cf055d6c1739193e857819df8c7b5677a86e14337036cc5ee28baa575b090755d70646864fa32a808028fff18f6a3b1d1b7e86e146d7036cc0dac0e0a071501c801cb606e8081881051120e8522444f823bc10b605c40577218640c8caeb609088dce4374a1ba91b5c0db6036e039280df00e6602e72419c569e0c9b426a22fc85df41160763c327d0cdc429e1ffe31e90242237391b9e86e84374a36b80db00db306db01b581be40e2e07250399c1bbc0df7038601c600e54072c073781b840e120e46037c029bd0a30336959b7228380f68afc342bc336d8797b2e5850701ed8333607b06233040045cda3ffc66b08967025a025a812d6073e076783c3c0f2087920795010180ba01bd31e5f32e559a98c7bc1ffe32230f692fc342bc0cc4513b6322d59328c9a41576331219a1024e96688333c43af2111879b41d05088c39de193e8b6a065b21480135c32dc0f3305ce461b824e9172caca7444302dbc196e3326064ba3158199cb32903cca3add0c24954842f501320268c1739136c060e28e10c9e46cba1b311b348cf2033d033dc1abc0d9e035901b200ca8b3140310230ac41a8855c05438ac7860b830ed9294cb443d8410011736b3084539029cc0a7407c103eb03ec995fcca7c660acc0a4da2311e3d760c97462f0f5e994802e6d193eb2fb45b5032d9199ec9de1736893a5653a2218196e2fcf45cf04f5051529c4446790357865d8057a0775acc1820022429182e32ad443f01571491c473e1ffe078007cf03f981fbc8fb717e1a15e065acb3060b9c8c3705b5024dc6532968e136f0c9f44ed83d6d1e8cb2611d9d040045cdac7bc6446afc35950a29c814e6053a03e081f581f6432bf44ed829380f38b24c42230ebf864facaa80fa0b2b545b5032d9199e21b243050ca643ce424e9594e88861956a1828199c8c560bad8c978623a2b1d27dc363e0b68093a5653a15590acc0cb71086293fd18ac92c264e8329350dca18280f42b299049d21118765c327d16d40937065b226ed0a4026ba193cb28f465383bd9660cc9f4594e8cb71944a31783d76325e63e82fcf464ba2efc1b348cf703640311d0c14210c431a22bdd23ac2e6d193e8b6a065b2333c64ea28a945cf30f68c7d075e864fa276c149c322d455d8c99464d2325f43af23cd964c23d2a193e87ac43d0ac984765c327d1e7e8f5643b221480088c55ea6482324c449b82e59594e8b6f065b8835064a48cf206c70365c422a188217368c9e435e036780da813100ba90c9f449d22d6816d40cb6466781480135c0799462f05cec4ddc1739193e8bbf03170305c177cb236049d22d6816d41c19287d09371653ac8c4421885810c690c37030921118136c46ee6450093a489281d8508943ade193e8b6a02da032d90a403d3e193e8fff03f603f6c1de60f8f07d50c84113b607aa479f23b1d0a400446022c232d9127489cb066509bb85cda327d1ffe31f246cba366919e40cf7035e01b20188e8c4658fd22e78182e28a943ef23cf9199e044a065b22dac49d4327d1ffe2fcf484a832dc22241eaa18b4062e5f9f0c97464b218b97a2c15e05f860fff057981f7941aa3b1e12148b9b47ff8118408d2049a02350126062a807ec07ed81d401de6079007c783ea81fbc87b4450703178192e8d974366236691b368cf2033d033dc0cf80678068b81a680d38069e035a035bc1aee06bc06cf01a500d4206b6035d01aa00d900d5b048bac5d10af0319602ea22f68080285ce47ff83b1d116c8dbf437021b850dc48dae036c036cc1b6c06d606f901c481c540e4a0733837dc0e280e6f037401c2808288bbe4483a29bd113e085b18168f3e85cda3ffc631489db052701ea91d8e89f251382179015e60cb72b710c9e47ff82bcc0a820af20587a16211d8e8afe42d821940196e0a270e77a89c013dc9cf60e70025dc0f5484f4486c124785cda3ffc62c48b9e18b58311d27a81061060b95b8820022e6d149c09f242f2025dc23b285564425040c820022e6d0ba8b15842770293813e4897a4417020dc5594311d188ca8484dc70db3600d040045cdac0216240312345070c4bc628c311c4539029d818bc0c9748d60b0f85cda32791ffe0c4a0313031380ca20c974366236690cf40cf7035081ad80d7406c804f722c3d161c8a4e02d822af80ac0311e17368c9e46050302c18bc0c9746cd233dc0d90062042bc08c403b241ed81ed407b06239040045cda259c12d66c9e61323007622b097209a30529050703d781db6b30615ac30d942bd0c4310a520a0e07af03b6c0e88a5b21736b0ef075d23ac80ec28c5e053f0325d1b2e86cc46cda33c80cf4067c035a01af00d6c0d5b02ea22c3d0aac854c15fd2bc25983090a464f228680a1c0f5e462f20af85cda2e7808008e77075d21d850c5c054108eca305c192e940944170365d0d988cf2033d035781a0e06b202ae0221c867c10050b9c8c9f57d005a84173490f455d2829bd082887214391236cc5f860dae036c01b981bde0e1a038801c981cb40e5e08188241d1be40dfa070501c481c540e6706fb81c501cde2f4a042b8216c602630a6185122efc177c8634085f01489196c8619027522bad09ac91a21575052905058a8e40f70a84e0ebc05ce582b8c08957840baa18168322c09acbfe6080084014485232790af02fa00b5082e6921e8a3100537a10510e428e4746d9814605f86042206d7036d81bde072608188241d1bac0e0a07150399c0dc4046c04778216810ae085b18350b12d0ec48a0b0639860791b2e8cf20352027dd0a1c08bb182bb04b85cda1739173c0bbf05df2b12d0ec48a0b0639860791b2e8cf2069501a9013f490be0291226f8099c131a193e8a4e0294846e11d7485200268a3178196c8972065b872404f9439dc12148b9b464f2b12d141607624639860791b2e8d9a4679033dc1a2e069e0352035bc0d780d9e03540245d13ee89fa42ea2279d0be40594449f82dcc203e19520b9c90ca464fa26b909cc05200575a32d9157491dd0307056a85cda1739193e8bbe431a02f68217c05d4465b21af1196e210c4679083500c14508e0b9c8c9f4559a15695fae8bce02a421359601226ba46203b3a0a4098421d9c857c462106e1037e01c2408b089b744e58a6f85e5227c90d82867c1a8d0c4657a4050546c74bf9022668db306f78565d7f9c73d82ca4bfc02ff62f8d59832f9a59832fd011af0c9f46eb2376d1b5c06dc039081cd80b988b9a45bf912882460be3c5f4016a10537abf0c0908849a087a236cc1bde159717ddacc182e722acd0ab48bce05df242f817cebf36105461ae49c0aeca11e6241e080288ee042d013a8291410050dac0dca020a223b85ea2148a193e8dce4374241b91b5c0db3066f8399cdc5c10050b9c8c9f42422241d08d2049a023501051173490f4447701c851b660dae0373039680e622bad46eb037e81c140c9b57ada2f9c5ea20caa0a450709470b236cc0db806e8039223a68200abe3c2266a3ff06d981b900dd02f6c42422206848b8235e0932049c2d170c9f4249244cd47fe0dd648aa836cc19348dae0374038ec0e42048445cd2331c162e2dba5ee28db31653a126816cc048446e7a1ba90db006dc0396039990bf41ba01cb4073102422bc6864d410050b9c8c9f46d901ba01cb4073115d6a105109088c9a45d501991636c1c241c8c0a6f42540b9682e72bd5d19348baa18d52bad561f036cc0908849a594f0c5f4181040142422241d582e2c6c57a50215c2754100510b423ce188c866c4aba8d8e82e72327d1ffe0c6b02850b0245e068bb602ee032c81d4c0fda578c81ef9599abc56120e8dce46d7037581c5c071a024922bfc16fc2cda08028e0f438421c251b5c06d806d981b581bac072c037401cc409088907464d2b1b4082888ea0249211a8635427cc5e162f13464703b290af88d060fe4acc142988bc350c702e991f952bb245070f6b85a3816a01f9487f254b62b5600b92154c1d952dec4298814d05bfebbf60908ae86120f0c9f47ff8b0945dd28b5605ab83f3d5aea0cee07ebab3340f78aeeb431c03f1908f0090755ac8b3695d9228387b3c10050b9c8fff176d225b8097007914677040210f308734566681b601e1c87020a030b9b464f2ba005d448cee0675040211cce8734473521cd91b5c06d806d981b701b9c0df6038101cb81b640dff06ed81211120e8461160b8ba185d4e0fce43e02b004583e063c032a21f890ba886bc467901a801b1c0c47430501970197c0f4647b7a141013e48972026f2223c7674b3345d4886381eef2bb245072e0787ff8ba4c1fbcaccd07bd2b39d1ffe063807e3a11e0120e8dce46d7037f80e025072193e8ceb033a032d91cce8e6a46d7036cc1b9c0dee06d901c985d0a241e584040c61ffe0f3e4200a8e9d20ce918217368c9f47ff8b8f85cb4075007ef233ac0ce8064c02d2032d91f8ead9a0733a39ad0ba8ac3046d7036d80d78ac1f06df837b81bec06fa067903b1d0fbc8d8e0623a18281e7c84d44447826ed08b084e4135d0b9b464f233b8201085c907578b9280ba8ac30435e2b00419e40ece432a2363849c8311e08008b9b42f7017c0594224ff02ab2103114fc04220767251503f142e6d191c2ccd1711217b80be00638031b0311949fe2e23467504021168e0734473523a6c1eee86d806d9815614d0887020397036c81bfe28485c0d0fff5aef0b9b464f23ffc0ba8abb2435e235e9141c0cf2033d036381b2c0c464334018f9163c07b44675040210e688e6a436c036cc0e04072e06d9037fc0f5c840144f501e6938689839026505abc20a41739193e8fff031501fb919dc0fe7566683dfd5be48b4703f32b5607b74b7890c7007e6423c0241d2964140a0b9c8c9f47ff8b6c917760caf075581fb9584a2d765bc12bb245070f6e8200aa5b1191c2401472fa1cc91ccc8dae06db01b700dac0dd6037c01ba80908890742308b05c0fccadca431e0b33c7bfc100517368c9e42ea2b0c10d78ac010679019511a4e06a006ab83638188e865c065f0b1e01edc850404f9225c812f484d14415245e87ff8b5b95aea2dab473f01e450b50a21e1ffe2c2516bb01d405afa0fde42d203f1d5b342c30560f83b1d0fbc8f3e44478b22415ec22da0800840145cda17391ffe0bda02f7017c0594224ff02ab2103114fc04220763a1f7915ec1db2045b236fd0dc28dae06d981b581c940def020a22ef912fc8e9e17368fff1674217b80c6c0c46567318c982d42cc187ff83f3d168e05a807e323f5d5ab03d9e193e8fff16aaa16a816ac0f1f07e7a2e591c8c8db3037401cc4120ead5703de211e01f8c8f6756ac03f5d58608bda575b0a0e57632ccd16390fd78200a1739193c8fff1684a25b809700791440f8b48c1e1caccd160081951196e2d410483a1ba51b6c06f82b2f0b9b464fab4b00ba8abd7435e22c7819e40d8e0623230982b2e8dee46d7037281cce0e720479a32d9129604a60ce10b9b42f7017c049fe0556475b2439915f60a7e1e350c9e464fa27cc5a16847803c72b4345860863a032a232dc5a260501451f032d942a2399e0e028e0646d7036cc1b9c2ccb09092bb145070f0b8483a52c850343ffc59802cc103a803f79584a2ccd07bd2b3f11ffe047807e3a18e1674410010802890746e72373d1b5c06d8036b037581bfc07010725036e859a4049256742b28459ca840c423498b587ff8aec9141c1ed20800840145cda17391ffe0bda02f7017c059420bbe527f815590818853e0763a10882a90041444bf0421828f141c85b502bdc87a423ac11dcb0561416af3612fc1052193e86ec0384839a8598a32da107c6fce11d60a3e024921264537c2a99509c3238193cac60560081951196e2c771637ab2d564d436cc1b64688a590aacb2163309078200a216811d40492424d01264594e8db306f781c9820ce1352193e87090723039a814de9106172d040045cda17b80be024ff02ab220bc2ac43ffc1d8eac9245ed018f0586e2c3e16380fc787ff8af5d583e07de479f2223c590aac89044f845886dfa87311b5c0e4a20cf040142e72af9419368c9a42f302ffc20ceac370725210511b5c0e5758db16492b6d0dd64376236b81b660e5f16372bad82422b05c483cb19824242ffc64dc235863541005092488f342348372d433610521b9c86ea46d701b701c940e66214f2c3045ed0aeb51b6606e1037601c241c7c0e46161b8b0f8090889074200a3ffc5896041442348b110092488eb1ef50401442b823a811dc0492475da126022c4b05108d204924899a23ac15f63aee0b9c8dce4375236b80db80e4a07332baa82e721b591b6e8dae036e0397c1c9caeaa17368c9e42ea21af11af48cf2033d036381b2c0c4643340c7b85cda33e94b8e8cfb02f715cb8475abe685cda32795802063c032a217510c1814d80d7904014477abe895f30414864fa1211120e88d6023481249129604a60537a2e590ccc2dba17368d9e4368233c819ee0d8e06bd86350623431dc18ecaf5e0afc40ce0e622bad45ff0c9b8290029bd09320492423b01140170c12a608028e67473521cd91b5c0db3036e037381b640ddb02422241d08288476023484928200a397d0e648e6646d7036d80db806d6072501be00dd4041451d3a20f824242e6d193c85d455e8a1af10cd07032173685d4463d250406bd431c95d941b591b648dae06d9837380dd804844483a11a808ec124a0800890a47ff81170117408bb022f012240ed007780779a3bdc0efc080704058243d5d24a92c64f418e018dca2a61b6644ce11de10520b9c8726039882ef9193685e619350bbe46d70e4a85bdab5785cda32795574078046770add80ba886bc46bd235ed19e4067a067b835ac1b1c06b803680311d188cab8715bb83279557a8c9e466b02c981ddc8b7b12e48eb2864f22d181ddcab80032a219a019ac2c9a5578327a0b9c8def039301cc4569e106705df2190864dc19a155ec2f68142c2b490623a36390d908cf2067b81a901ab405a815ab2ada15a5427dc76f42e6d0a9205f202f8015301ddc8b7b15ae83b7913f68a4709f90c86023c01671120e871a46d70dce8e352b55959c0eb285bd8521511de04760d648492831e0b2782e728e9d20ce0bd70c9d0b7b4b930a7e0aad0c9e55720ac34188c8d8e467901a680d380d6f06bb836780da8065446678aca81ddc8b4656690eeb457d885dc41226f521ffe2b2c076f228d818ec066c456b0b7787ff9c7f95940a93ca43c15300c742c9e1dac89ab158c896d50a92054c154803bb90cd88b7b0643011e00a30059c49d91c3885cda32790be2063a0335013801ddc876c423c028ec120e916138710b9b42e723279184c0c2a061382f7817be05ee03b6219511b3e867a06a501ae0164e0eee45bd82d1855d404fc076f228ec190c04780483a37390dd48dae036e0392838c08e6605df218c464d4291c13f60ede423c052150af83aca193c8cb70306019780cb80eeb556d83119542a363e184c0c2a03b6215e808028c9f423d016a0474024684246016d02c0810f44b45a2e691b6604690390a1ba008288dae0483a229c1bf40e2a0733868dd10b6110615dd0654432f01970587432795480aa4e153b2aad054329382148e050805058283c1dbcaaa346cba36691b368cf2067b819f01b3c06c803410311910ce9b8e193caa82432e0323c551c06544613893fc188c8d8e4364233c819ee0d77036a01a040cd8aa900433855887ff81530e3f42e6d1b3c8d9f4679019e81b1c06b8062322f784b6a0b27151c0eeb85cda32790c9085ee031b031191b1c8d8f4679019e81b3c06b654c10b9b464f217510d788d7a46bda33c80cf40cf706ab835ac1b1c0d97035c01b40188ca949450583b7954bc06484334019510cbc2c3a193c865c06478195118560cd6059303bb921600b7b05a3811e00aac9485453f015e8775c3279140e2a491454a19414fe4327949c09c1e032e0325d0d98867a0350827b876dc2e6d188e8d8e467901af00ba8aa1f45070edb93428eee864f2a87c5152865014fe24f50239e8c9e46cba36691b36a48e0679033dc0cf806aa06b781b201ab60c4642ab233580cd00b260a9d0b9b464f22e7849c0865010d9219700cbc0c974366219e80d6c2c3a17368c9f54f7a287c0a20051107cb03e7d14de8ce7038421b601bee29f01501a2e794fdc32795152865014fe251d10c140c1753e924df17370c9e54f8093810ca021b24305018301f148f3744dda223c75f428387afc100112148b9b54b6221ec10fc0e7e03a501d481d4c0eab0403020281d5e8ce714e1a2e7853ae0c474364233dc1b3429ba08d7a4e0864f239dd537424e04328032dc0c18065c0e0fa1d31192e8cf2057d836690d780d9e067b81b202142214f1d0d0b9b54db8a6e40ba886bc467903638188ca949450707449284815049f842e6d533e0c4746c721b2119e40cf70355035980d78068106ad036680ba8a988064f24f5051528c9642ab219a018dc066902b7054e8305039dd53208c1703a621d0515f6088f045b236fd0dc48dae06db0399c1c8ea61a173685d4435e233c819fe0d8e06232a5250a100a0f10cf0401464fa2efc182e074c43a0a6f51111e08b6437021b601bee070c038a0a5b851528ccf065b22d9c0a2c24f802b52137908402a3e14160a0e2cad040142e72a21d14ee0a7a07d781f601f6c07dc46738a430525829345492218280ec0857c14a2848002c922952460b81f45226e08b649b3856885cda17510d788cf206c703119184c294845058707d06a41ee93a4e207d1e9d040045cda19e119e68cf6467d2630519e4067a067b833ec10940d9706ab01b401afc24a60ba92932430526e585cda311d27e08d8e467901af08d6c2e6d173c2926149389871286c18293724a49150901ec64c380c4746c72363d0d908cf2033d033dc1a2e0d1e06af01ad01aee06bc0361036780da806b2035b01ae80d800da706ad036693344923851e28614054b093fc4b8e0c4642ac236391b1ea7b00679019e81a2e0d1e06af01ad01aee06bc0361036780da806b2035b01ae80d800da74cd128a754668630451ae0c4746c72363d0d908cf2033d033dc1a2e0d1e06af01ad01aee06bc0361036780da806b2035b01ae80d800da706ad2668945628d583060654927f83119510a855646c72157819e40d5e156f040045cda1550152e054a1456093fc4b8e0c464206236391b1e84160679019e81a2e0d1e06af01ad01aee06bc0361036780da806b2035b01ae80d800da7057f017514cd085e0161f0c2b1454a28383d8c934926e41b4032a4a251185628a142a50a275512e98721736946542ac29425260c1001152e054a02062a25c0a844fc2497ea6d80505a4dc820022e6d49fe25c7062322ac90ab08d8e454b833c8081886bc054305d4944127e447b5410010aac882f493b040045cda32790b022629467389a110c1426e5542aa36790da08cf2067b8355c1ad606c406c70365c19ec0d6a06bd8311950ba05d45269217840bc00a0b02ab219211094261d0334010314968841631cb0b9b464f22e7817bc05ee0324219704b6a306a1736a7a545cf0a14050903aea50902805141021e1108a4057c022d290b4370c100112148b9b464f2283849c09c1f4996870780ca0065c06790592431920c97468b81a780d480c4643662366d17bc0bdf02f7019e80cf8069403508356c0aac882f0206225e8108e1a0f4e77a13d1119c09fa428d0917820022e6d193ca80513f2a31c8141624e04e0fa4cb4192c865006790366d3192069e0352019f0188c89e706ad82f7817be04fc42ab2211c105e103218540c4646c72363d0d908cf2033d033dc0d34069c06c5036693f94242917368fff02f9015303b5c894616ef0b9b464f226ac4fd4865c060d270510be496d617368648464ba17c4148e1382193ca7dc461381951196e057c07b703dac429e3d1e49fe25c70623236391b1e8cf2033d01ad00d8406b602be01739193ea7ca13e0a303c1eae9cf00f7d040042aa021280a98040c457f010580b0c8b5a4ec30400464f21559105e040c421202f990c6c0638032a22bf80cb8065e07b702c392cac04612a9d0400454b0185049fe0c4642ab23639105e0cf2124ea3578852c10011736a78c127f8971c188c8d8e46c7a1b2119e4067a067b81ad00d7806b606cd017510bc205e002ab219211094261d020621058587c100112148b9b464f23ffc184c275f42a083058182e05e0032a292c00cd00cd7030b015590c90884a06cba1b311b348cf2033d033dc0cf006b6035d01aa00818841602c422d680b60892704970296d14160a0e03d9215e81d74a0f90b2b082445cd4100117368c9e42ea21af11af48d7b46bf233c80cf40cf7067d8355c0d620d6b03620365c1a3e0d3a06ab0359c0d7006c6068d034d81abe0cfa1393215501094040c4415810584e520654506a24f9c18348c2b03340335814160a0e02ae015390c908ac642c102c9908d80eba42be0932541f2595a193c865c032f05888200232790aac853e0417829f808188ab7021102118108e042413888195141a88668066b028380b280eba42be269a8485232790ca00cb7032e09a79383e864844d586078148e0a0e0635826fc185e87b2456d22dc816de0917449303ae915f60f6b137aa1e112b2e90db353d145407b70327d196ca6ee4290028f83d24100538c0867046d7039cd1b7e06d8045b236bca26494244db09b4217368c9e45ef017b8184e0558432a2356d0cb8067c06cd864886cf21b4119e40cf706ab836381af62493188d0b9b464f29b100ab08d5746ada93fd19e4067c035e0366c4cb2175208008b9b535e22a6c17bc24ff12e384e8455941001173685d4435e235e91af68d7e4679019e819ee0cfb06ab836381b2e0d1f068d033e8156495b60623214f814fc05420206210880850084e1346215f04d348c9e43280707d141692fe12148c9e506a219510a540a47050582838199e0cd602520245d124c1ced299d18d3450581d981d940762475da1d850af452221736a61c0623a36391b1e86c84679019e819ee0d17068f035780d680d77035e01b081b3c06d4035901ad80d7406c006d3835681b3426680559294348d6c100117368c9e53220155914fc054202a082adc081885d444230211c084826554613817b80ca8862c0c91090a464f23ffc17cca49d031b018e00ca8a1b245bb018b00a540a4702930198109480b5e122f0400448522e6d193c8fff02aa021280818882b020b020b8273805d445ef02a580a9805f002ae02bf8192c8ac702c3273b8148e05b0432a2242ce4041e600fe40fe712f522efc0a8225f70559298581d9ca61c090024e5858f8afe833c233d919e40cf706c7058a8623c1828182c0c1703f123d194c1c3b3a196c863423450c9e464fa2bec3c9c23a0445b248011b7e86e0467b236b80db00cf7073381cb01cde06d0032a2333c196c863405b3814586674355d1ab48cf2067b836780d9015770623a305c0fc4857a0767211e91d042e6d4ae2860a12e7817510d788d7e4679033ec1aae0cfa020029744156495b6053f015081f9c87e24206210880af40ece4a2a082452db4480049ca3b3a4b8a854c07e722dec1d9c8b4702be082442e6419e14a0633da193ca5b503f1296e00ab08d57527fa33c8184e0d9e032a232dc49c43b3a4b1c25b11d9d0b4737a9060c053f01559498e93fe15f6259f4615093891eb68cb705b38824408a424c745cba11690a7c05c006dfa4dc11b5c088e20df0400464f293fc188c855646c72150819e406780361036782400040c527201088084825220ca904004525855dd0c380d9f4368293fc0cf40cf702ab234e819ec053e053f015080fc4840c476722bec084408460212027181eb6a14f5048876c816ce13f526e1040045cda953119cc0a4b052b055dd1b3c8d9f4368233c80cf40cf706ab836381a940cf606bd818890ba88c2605ef017b827ce0bdf1263a15611eb68a7e02a101f8908188ece457d8211c3a4e09fa0f81040045cda3279188e8d8e46c7a1b2119e4067a067b819e01abc06bc0361036780d640d5a02ea294351d9ca51c02ab229f80a8407e2420622bec084404240a2a094880ca88cb7127102f9941221db20dea253f0168e07c0431e0fce86678309c29208be645a3818e87e7410010aa80a9b054b015300818855c07e7220ac158e057c0e9908244168e1bd40fc504004a32a4fc115364e8617368c1602f0817801564a4b049ff0cf2067b836380da093e61aae8d5a4679033dc1b3c06c80abb8c46845b236fd0dc086e246d701b601b6c0dd60733837780e280e4702b522e5d173485c002c485380249420ac563c15f11d041830493c8e82185424941eb712fb437505d4506a0703035e42e6d193c86544e0fa33c80d781c9802ea2325d2362418617368d9e4368233c819ee0d8e06cb835ec246e311e20589161120f0b9b464f22f78184e05564ac9865482ea246c86abc2e6d193ca4b402ea235e91af6867a067b836580da0063e494f0b9b460b0178028281922193c8d5746ada33c80cf80d9e06cd819510cd019222404192217368c9e45cf030580bc0054e432a231b832442bec3f141001188c8d8e4679019e01acc040c44230adb8252091782be214f85cda2ac92b6015620ba88c270ca90d9746cd233c819ee06bc06cf01b2048cc311a0b9c8c9f460781824275417511af4867a069583528098c27ea17368d9e4368233c819ee0d8e06bd91459239a56242c0410050b9c8b1b458d22f5848d4093a420f02b2c5474327d0cc8319e48ba85a81d9d0b9b464f230ac0c280654483085d4826a225ec10b4105248a43ade4790049246eb2376d1b5c06dc039081cd81734a4330b99040142e7290c90a780a7a07db010380fb88a1711ff844cd1b6606e403740241d0908a43c024921298129405cc4ab9872186eb2376d1b5c06dc039081cd8173485cc446ba8cb064fc142847fe242b4797044cd1b660def2b2f0ece4200a900422668db306d901ba01cbc0907424229051479008d602492105120620dd64477836b80e420b9a42e622c5d1ecc90440924a3fd2ff70c9f46eb236b81c1e0e3b039082e690b98a3fd08aa829bd16dc8cc7064d22cbc13fc8f660b9ca3be193f0e5f51de114182e72327d0a2c23d20b50812491bac8dd743762376d1b5c06d806d981b701b9c0e3b03908397c0e5c07360483a1211173485cc51f002db947c2a3be37a90fe737a90401446b02c5c08289031047783b390b9c8c9f4327232690be80628066d864682e72327d477823c251e4236cc22668c4f0314032687f3c10051b6406e80483a121111d441721d9c85ce464fa8ed1189e0628193507314733236cc0db80e46037501731094c241e0802913346d981b900dd00def03930121111ae883e474f0c9a464da17986354419c4d5440f424241260126e048445cd2441037448d350a6c0a5e029908e69142e1fca193e8a1603cc03d190fb80fe7028488d9046ea848c0223022d91b7e86e04371236b80db00db606f901c481c540e4a072d8399c1bbc0df7072388d6d168e048009b3024e915740b8a05b508d69234e322e46e088fe0a580894126e24d2a20588db306d901b900dd023530200a11692d180414446b8215c24142d2c20588db306d908d7838b68942088c046a05b3137e8abc8b9a82e72327d196c8b7f0e30218600c3443321b7e86e246d7036d81bac0e47383705ce464fa8d04464e8c4f031403f9d19dc05a80816232691b661cc60b9c8bb702ee01fc919dc05a80816236cc1b6406e80483a12113444a31006dfa1b891b5c0db606eb0391c2e02124a0b640b17065b2336c64d46888483c10050b9c8581111408c6d12dc079842d410e682a881864575c2d18190c2cde0802a30f420701f7119dc05a80819a55391b6606e4046ba126100148bec1e8c8cee02d4040cd2ac4154e46d9829bd1b6406e80483a688912960dbf4371236b81b6c0dd6072396998200a8bad20108e67473521cd91b5c0db3036e036fc1b640ddb022d222d92d180446201b0401464fa8a3109180926022305978116c8dbf437021b850dc48dae036c036cc1b6c0dbb06f9038280e240e2a07250399c1bbc0df7038a01ca81bde070a0723829bd45208caa065b82da8172e893a45cd22dbc11f6046902d402d1c0828878007cf03f980fe20eaf112683f39113e229744df028ec0f80a2b003f122bcd1554173915760c1f02b5283c50bd8137a0fc48aba053f08a8d0a92085e44e78aeb8485232790aac8d5746790345c1ade0d9e048ba195108e40c770b2905ce44d701489136e89bb4f26817a85df4327d44e00cb644d716988200a327d448885a81132089b408b488b64b460223c44f00cb6513e829bd439e383e193e894e066f812493c08375a1cce873646d701b701c1e0ddb0537a25382494327d42bc111243470c9f46dfa1b891b5c0db606eb0399c0e141c32092505ce464fa30dc195422450a58089411b7e8dae06eb01c481c540e56024922ae837d405c00228815d937e42baa0802845a4b4613a48200a17e81354a1cc026a225ec08b4842c08290abb447310334aa725fec1b6604924b2f01ba01bac890746d7036fcd114327d0fc49135045b244003a640dbf4371236b81b6c0dd603850124914de85c00290852345cbc14d00a5c21ec03cc01e001f3c0fe603f883abc1e5e0f4643ee014581456221642fd0873043f022da193ea1f8045b236fd0dc086e246d701b601b6c0dd6073381c781c8e0492465b224ec0b820b9745b7287e843f60f5b49ad2114411d418124415180a84df214f84ed8853c7adc223d0ee486c065b440cd2a9c912106d985a300dc8235e2a9c8907424c88788d11410050b5010334aa7236cc093206e410f1022d91074235e193e86e24890a36d80ccc466e183c2efa193e9d321048832d916fe0b9745b7238ed0e3c8dae036c037580dc0403e1b5c06d606eb100d8200a17391b7e86e146d7036cc0dac0e4a06f781351135484be04bd82ef9132e105209906dca14e40a730aad20d4188d0b9b464f2312818960fe643252339c9e84339c3192311e14561a9e46d9836c837dc8dbf4370236b80db00dd6038f0124916dc4d1237d40a6f4ae0a1c29113c0db6411b07214811a136836c0daf864fa32d90a400a6f50c6a1c891c8e86d806db01c100dc40a2f449b08b685cd21731093805c142fb0b6705cd21c851c8e8dae06db037580dc4045a445b21140919431a864d485ac249484d837dc8b9a46dfa41250894399d0e6c8dae036e036fc0e420ddb20530c9f451d81900e1ac27b9083425ea1bac8a2f46d70e0785cda858c192e8c96431711b090b00b9b85cda71310bf80bf60ba90e67473521cd91b5c0db3036e036fc1b640ddb346904004485221ec087c138a1b5c0dee2b2f040142e72327d08a4045a46dfa1b891b5c0db606fd01c481c540e67073901c281c8e1008425d047011ef088f04470a2f820024f7d08f89c0b423215718390a391d1b5c0db606eb01b88d1a41c845cd448d03ccc32d942568a7a421d0c9f465b22dfc0a40061a108722e5d38c08a6f44eba47a441f21d1f455d227fc09384d6a41a8210b4679036381b2e0621464ba182818ac8432193e8b6a033306fa824942dfc0c3415da145c711612148b9b464f2327d1a2e06bc06cf01b50122e85d4432a228e8199e06360336232d916de0b6a172f040142e7225b812de0784422901169303413aa193e9d32104884020196ca0e6022d222d908a4089f0ed90f4f86dfa1b811b5c06d806eb037780e580e6f024922da8224a0b9a4667253810b1418d20dc21a9e444708b685cda32794192065446cf21b4119e40cf706cb835ec31a8325a17368c9e4613819a00ba89dad192d1649025d099f84b9840c85ad8660864f21a701b3c0654430b01470271412f85df4263918de19b2193c86bc06cf1c6b82002242908b808bb13dd0c974d1c89ee84852327d196e0a27062d06935196c8c9745bf8365d0d988d9a45cba33c80cf40cf705ad01a781b4e06a80330213d1182c1377028c8407d2890893e27250e475042a36d8113e06e208b50def4eb2a36cc08a206e108b506bc08d81df68390a391d1b5c0db6037101169116c84512a9108761037a565d1bdc8def46d7036cc1bac06e1022d222d908a2049242230f068200a17393fbc8538029e029e80e940ee7078b01f081f5e07da020701ec53ff4200e03ee2283818bc0bfb059f810011214a025464ba25c81b2e86cc46cda33c80cf4067c033c0345c0d38069e035e036780da806a106ad813d0406c8a2704f721184119e08ce0aa721031122e8b47051b8225c1f4c95d742121647864f219510c2c051c0eaf218d80cd88b6f02ba238a91b5c0dbf06f70116909a2889602609dae82002327918bc0c9746cba1b3119e4067a033c01a680d38069e06cf01a8409e804f64d07827bd148c06544467826ac0c2c762619dc05a80aa7240cd1b6606e403740241d11d62000046ba553c0934192b116d046a0249237591b5c157043909c1683388339c0a500a560abba1f711b3c86d042d4033c819ee154e4819a1a801a7c046106d9813d013d689ee4374037bc0e620972062b0241d09a289ff19351d320e9ca4020167405a805a782d1c169616564ed207849196e1f3642fd07e443f928f0f03e081f301f3c8ce73e550400448522e6d193c9f8f45d302e9c18940c4b0313031381d540efb07f323f2d19ce0a0e0ed7a365d0d988d9b4679019e80cf80678068b834781ade06a103410356c3f3c04f644f7a293c148c0a26046787c3d122e840c425082a68593c100112e404d14265053f13e2e07e04579829f80aac8ab2454d020b8433c1fc5141c75de3ea48ce70525814a014ac0a5a075783cbc0f000fb707e7255dd1b3c8d9f436821b4919e4067a067b833ec0d400d1f069d01ae019ec0d3e06bd8346c09e81f6544b901345237c04c10265077e129f8950705df8116927ce0896138d0400448522e6d13d684f64467823383e1e8584031801031122e84a109f381751153408970593a17c44e34100117369f4e0f9f9f2a820022e6d14e40a730202020381f6e8a0e062f0325d1b36867c03410356c10ce2abe12ce04b404b5025ac0e7c0ecf02030174037263cbe080289aa426a2132829f895070f31220ec08b494b04228824d8b3ec2e6d193c9ebf463587b543bba1f0707e72796027ce1f154f8b81f8915e60c4646c7233c80d780d9e3acf1db2447713b1845b253f11b7e954146d7037f84f541001121488cf046701031122e8897023884a485cda3279141c1c9a0e4807bbc3dfc8638063718cb864f23a6c1ddc0c5e027a0325d13de84f646cba233c148c0cf20af2236780c6c195217368c9e43170325d1b2e86cc46cd233c80cf40cf7035a036780d6c06ba0364019510c2c0c6e082fa18851ddc0afe02f082c3d279488ce395d090a464f228681436050e050f01d1809100f9e47c5a283818bc0638064ba71551b2e89720679046f81354939245df9df88f5ba3e79141c0c9646cd233dc0d2406a83a010400464f277743d380fce474d83bb8141c1c9a064b2724018bc04f406cba13d913de8cf205230233c0cf0069a034e03678081889ab032a21858a42432793cb61e880efb233c80d400d970ed783abc0f001e464523029280a3806544368250d119ee08ce069f100b85cda2e78177e1e5342002100512148c9e4f2f232591b2e8d9a4679033dc0d080d2a034d01a701b3c06d40364019510c2c051c03362188516e614d00a58079893bf091be441d810510844098e0922a21eced741005135484d4441d90128f27018c00a82793e148e0a0e0f2322efc0c6005410f27a793829f89e4d0265077e026a4535c64f4305c89ac22d929f88dbf44770227c1b5c0dbb2a6f05ce49f3877d919e40d8e0310a31190c140af303f122d9c3c5a84c10268a1351179e1df845f5017d028ba8dae06ff027a82a821db229f90b9b464f278800ba8854c05f3236191b0e867a067b8367c1a760dab3c310c9e46bd235ed0cf40cf7069d036a80da009c6432a222580cd8845a45b79461864fa32d9147c0b7f0f00a132829f895070ed90116908a215c14aa4224d81b5c0e3b0390955082e72134509a88bcf0efc2321c22b09c3446d9873a82e7230dcef442e6d0b9c8c37035e01b080ba8909505ed0153017cc84c10268a1351179e0bbe4603a39291b5c393e173685d4484a815300b288be642621cf1864fa30dc12e404d148df026a9098204ca02fd053f12a0e045a444b011442a908dae06e7038ec0e420e4f0603a2efc3b641dbb465b832d93a8c8a3e05bf827fc2b828b974240a12645b7476b027ce1dae4679036381b2e0c464ed782bcc3f1410051116088e2a930a0e192d157d193d11ab0d791da703c003f393b408a473adf0a0e0eaa03bb8ed0437b93aca8dae02461493864f276210c2c066a0ecaa31b8303e8636074d8365d19e4757a17368eaf07e7218e83abc8cf203620363820be862145798178860d4521020642e6d193c865446cf2367d19e4067a0362036381b2e0d960c0f831ed173c05ee0310a70a462342e6d193c8c0a060581fc519ce0bfb062f135c85cda327927ce09c6469d219e81af40d9f02ea218e832a437b91bde8dae06d981b581bac06e13a75040045cda19e00d34069c035e0175112ee040c44d5948485cda32790c700c6e032a236790da08cf2067b8365c1af605d442fe02f1c64bc327d196c8a3e05bf819c138c08e7346d701b601b7e0daf06eb863e8249410052a9c903346d9840c51034083a29f90e67473521cd91b5c0db3036e036fc1b640ddb022d263e880741148131e0a3b04eba37e91b5c0dbf043b045a82290327d3a18845a45bd836fd0dc48dae06db038a81cce0e72072382bb920100cb642e622cac0a4019c2193e8452022d236fd1b5c0e5b0733839c819161008065b21480d2542429193c8fff050d82438091009572c8b090a464f2143827a424291ffe0b7a449f8251c52dc7380473c28ece75431684f9418b0587c10050b9c896e294b045204c78275d1bf48dfb46d701b601b7e0daf0e1c845a84852127898742429193c8a1a0527819510a280cbb0513832fc383c8744048ba72ec398c047c0e5f810011214840c4234010a9128c0594057f0b0e8200272fc08188471046d02bf808d02c3a397a05420b110400441b0aaf8200272d8396e920008d10aab0b1104160417858885cda345924368cfb02f701b3864b43ffc157e16c217368c9e4687a1a251a2c8cf2067b833ec0d7806c80367071a064b470550dc0919f436c016d0111c6d3638e8327a2b24195217368c9e435e03678e2b410011214845c045d89eb864f21a810d428cf2033d01af01b3c06cc38d70c9e469721a6119e4067c035e036781b3671ae16ee19b20b602c3a152c2dde17368d9e4368233c819ee0d9706bd8325d388e325a0d3c8d3e469fa33c819ee067c06cb81b400d7c1c4c0ca905cc48630dd68334018d8246c188617368c9e432e0315c31a81886193e8e6707391bdd8b2aa2df8a0dc1b8922428db602d9119b83711bee88f505d485cda365d0d988cf2033d01af00d4205d4431704f685cda325d192c862e031b05d48317031c82ea42da8667432791b1c0d97064ba325918ac0668066721828310c383d204610da08030c9f4384839a8379029be1bfe0e0638350cb642908a6f8707a38591b5c06dc06eb01c90a2144504707c2bcc60d432791a2e8d1b4679033ec1b1c0d97036904b4062346eac64f43279197c0cbb27a3107e0b9909ea0a030ccf196d0492449d891782d90b9a8e080401864f21a701b3c67361b34325e08b488b6444f144c86cf24f80623424291b2e93df467902318b02c17391bac8dd74376236b80db00db306f7037ec0e040dff03930134513d404be04d781405177c85f609d31bf10b9d0bee186d0def03931464844f944c8200a11692d18089e08290a3f0228029bd2f98116a193c8d17468da33c819f60d9703690325d2462325a0ce032da1bac8ddb46d701b700e42073637a90c6e0ca9067a0d111557193f1ba70dd886f34376685780dc89b9384ed0276c1e0e87824de39b39828b0cb686eb21bb11b5c0db306e3037381bdc0db207852693437761b30120f040145a383c6d30689b380d3281e19354810522b741a9f345f1b9c46d9236cc0dd86ce6147e04542a6b0d8e06cb8311d0cb8325e09181b92429a040211cce8e6a46d7036cc1b9c0db20dcca100510e4086b082904014d9381205360c04144b5687828d921a2f8add1b9084f3075a8dc503c1d13b61b5f345f0e6a0a6e10f48200a6da036be1b710da18241d1b9c8dcf4374236b80db00db3036b037dc0dc2078243ad228ac088c04584537a272c113c09b744bd841485a383c6d36541b270240a1ba11b6607090da60a6f8d8306d7cdad41b591b648dae06d98383c21e8849c14df08760eb50c47464ba32590cd0480a36968b47047d83c6d3654078243ad228ac088c0a6f4ae0a1c21171e597e1bbc24ea14561e0a3686078243ad228ac14de9b2a078da15f0d64c383d0e128dae06d981b580dd06c2e193e849c0517055605cb46c302494327918e6181e46cba33c80d480d9e0b1a89f68236063bc09248dd646d703738d3ec1460147618e80f0d0461078522838d1e46c15167e1a49057981d690f188452022d236fd0dc086e246d701b601b6c0dd60733837781c8e1b0c02492666c111c05b40d1f14e0849d98348200a241d09089b060234841484771a8f864fa6a7d09181af1459d0581035ec8dce4374236b81b660e670384843d120106b2e080289074242211a43504105234920c9f478522838349a1ae14d4806b78120e8dce4374236b81b660e67038486b2c87a46b2435781ad84d3da1c2518bc0db30d1da1ba082741005193e96040483a10511b9c86e84234836b81b66168b473381c2409380b6a22450401464fa2d1c2caa04144234812112d168dce483722da81b5c05be2b0304014d580581008288469024225a2d1b9c849c06d705a1c1b9423ce08029a7b4707a1c251b5c0db3036b037281bde04144479a1e09131e097b09a3055102660229c42f46a70d48c1b840dd855aa20108e67439b236b80db80dce06ed8124912761834459d18f28d4498f384779a8c83c3223bc14160f1b4236023b8c76424ec09248dd646d7037381c1e0b3f350308ef31e10f0a45070693434f6048442309a3c864f22d1c1e368c5e0c6c0325d188c8d974366233c80cf406a406cf01a840ca884f6466b819a00a2409f60537a28ec3c34100510341a5645a58235c18bc0481464ba11b011dc0d9743c3233c80a3406a409f509074818811b011de0786478da1468303c91aa09f50c5a0d07a68e464bc2dfc338440211cce8e6a439b236b81b6606dc06df836c81bb61a340eb50461078523178192e89ef4366219e8350c100510b4085713af0401422d222d9113c04502a8b0f074cd8215e0343890084733a36b81b7e0af303ad21e3108b4889f28a90401422d222d910ae083a08290cf20d4119fb449d828dc34021a0c467901a800eb4954e423083c29141c0c5e13df0a0e062d0289c27b432790d380d9e0ccd040550ca88896065b81d693240112108b5075a4c9b233c80d38192009ba901584852327933cc8b3a057901d69326c8cf203420345c0d380d9e048ba666827d8933e432a22918148e0c3a05af1565848523279339819d4048ba249822668db303740121108c219d7032a2666933ac1a721b3c8cf203501980864f21a311a36867a067d834e80da4199a0ca90c9e432803c2912148a0e062d0289c09ec86a04350a33c80cf40d17035201b280d980917464ba1925124c113346d981ba0120e846c0cd8a146427d4167831f42429193c98f40c830653433328d8e46c7a33c80cf40d17034e036780d4209174ccd019510a28199b07852316827b428387854185885942429193c8c47482f8659519e406a00ca7865d809248dd646eda36b80db80dce039081cd8090884610cbe819510da48cfb068d8245d1e148a0e051309eb864fa32dc0c180cb643c622dfc0af4173212148c9e44930245d1a368cfb036901951197c065c030601e310af405b40b45a118409f03c2a12148c9e464fa345c1b3c0917432a22498196e060c024921e311bac8ddb42bd036b80db80721039b032d916fe05cc459d1834844788b6851b81d69326a049246eb21bb11b5c0db306df837381b64040142be022d908b48896044f826fd0828869c441d033c809088d973253075a4c90233c81b2e057c0c94858102a9c98fa424d01b8928be2e6a16740b47078da60780f0c9921064ba3178a9d42838a9d43279193e869c06cf0405509c088960613018580ca8857c065b811691b7e86e246d7036d80e240e2a07338391c196c8b7f02bb22e5d0b682aea20108e67473521cd91b5c0db3036e036fc1b640ddb024921d690802857c022d222d9113e04440829093b059f98348483a11d80b3c3c6e08ec08eb078da1e19303c8c7308d504fc8c0f231cc2bf6365e17368b0f4324215048d846360188c8c47482f8634d1b2e8cf2035e03678850c1b2131928cf70637155182f705d485cda3279192c8c974334017b80c5805e0032a243202ea432791b1c86c84679033dc1b3c0d9a285b097a13e50b9b433c233e919e40cfb06ab836381afc05564623a17842ea4132026a4108820a4105111d408a6095304c9177d18890c4421739193e8c370292014a40ecc0762475ba32d912f60e67439a236b80db00dee06fb0393c0de20dfb04d521345237c0eba4603a263c18bc0bcb075da325d09b88c7306cba272809c80cf20254a1a90c3841cf8c1a43b2c193e8766065b2399d0e688e6a46d701b601b660dee038101cb81bfe09ea0c1c861c928f487e447bda1b21236e607a1d640e7730d7046c04a5027e90982275e17be131a0800890a47ff81d781d748762475da283818bc0c730c0f2365d0d988d9a46cda33c80cf40cf7033e019e01a2e06a406b7835dc0d780d9e034a01a840d900d5b02062245d11cc0a9a0467028980b2889f244b9060f915e40b7a451b027e90982134617368c474ae4217882c9225ea0b9c88eb02812140117e419120800890a45cda259c12d60ecf078783c29141c0c5e064ba365d0d988cf2033d0345c0d420917446709ef86cba47986cd4317864bc282c18e6325a08b489d648758dbf8445815a526ce22da2d18888a0370242904ddc100508b48dbf46d701b580de00414447504a98b9b85fc02fe217fd4299044cd1b6606e8037b037bc120e88eb2d1b0c6a21e3050a2ff70b3e0ec5113346d981ba0120e84a604a58173114de8724436e0e16829a170c82e722ce80b500b4b05a385f610a68053608042399d1cd48e6b46d7036cc1b6c0dee06fb01c980df409ae04bd846f81354970f09b917a30be12281c0a4c17ca45070282c0f5c851e0bc2229bd2d18870a46db06e287b7a3b390a08168c43e021b890a3c0db62ab317c00bdb8ece84852339c2f6e0eba4bc22289827e889174615120e8b46236fd0dc086e14371236b80db00db306db037c81bee06e80385026b82d6617a5452f023f89a541205129629be0a240532029701458193e97690bc225a311b7e86e04371236b80db00db606f5037c81c540e4a0733839c81bee071e0723826b8196c8ccf02e082e5d2eb28b6e447d935a8200224291d9c8762475d2339c141c0c5e064ba365d0d988cf2033d019e01a2e069e035201a84081889174467027b909e8851906398261811cc27ea0892088a03b0a3b390ec48eba4579829f819ce0a0e062f0507d192e8a9a06cda47682ab45d40090286e846d981b841c8c168c05cba2d68ba141739129408eb0b9d02e5d16b417424b4621b810db0071e05b72470023d22efa1d9c8eba44bd8339c141c0c5e04dd21828a1f439191b660def2d1b040045cda29c814e60a76040705c390a6405340297014580f609714459d016a0168e0fb743e92339c141c0c5e0b632325d15e60d97475fa1f4119e4088a0a7e04d691ade0f734236031cc593c44842d183afe0b9c8ab64b5b02f2c5df45bb82e003afe0a6c10084733a39ad1b5c0db606e7037d80df4048444d716b3825305cc864fa5a3111140dbf437021b891b5c06d806db037c81cce0df70723826b8201009bb45cd23328890c1739193e8b3a02d402d1c1f6e87d2467385b1915e60ebf43e825a311114045102e0043a928a80dbf437021b891b66100806d701b601b6c072606f9038a81ce40df70723826b8137691c005cba3328177c8cb6429091e987ff815591aae8d5a4679033dc1a1c0d6f06bb81b202460105f05bd016490b228c7311cf05ce4559a2fa855b45a24200c31780cf80d9b192f16ad2011132d23fb0e67439b236b80db80dce03770376c092484480234824e90b9012120dac8db246d7036cc1b9c07210376012112bf82e6a0b9c8c9f461b832a819be0b97449b816d0136e89bb42f5061084bd9671844508b682422458487a420e8107c26de193e84690242237390dd08dae06d98399c0e1214e321e90401420a21b591b5e960446d701b6016960dbf06e30598d2c14235e09a291be133704440234822d92a9c8dbf4370a2d1c1b5c0db306e501ba011e612061b9e07080240a13f8537c4dec49d41b591b648dae06d9836fc0dd808b64223049285a3954b864fa36c928368db302df01bb01cd410f44a6e04928433010c42ac8040044331609834d01a7086842429193c8a1a07cf2339c52dc16d08a0c37390dd086ea46d7036cc0db80e4a0733839181ccc5786146c19521c3e87104388a36b81b660db607250399c1c8c07322bc306d02aef0dee46f7a1be11b5c0db306db0399c1c8c10f4439915f985cda2f6c263430bc182c18860cf08cf6467d233c819ee0cfb06c701b401afc1577228b05ce46dba57e10db8060105ff039385df4126045b410c4206419e119e433fe19e40d17122f06d646d9236b81b660dce0376043d10908849a092511a913ed0b9a4aab05cc836b236c928368dae06d98397c1cd4155621e915ed075ba27783ae413c009e41e66080088de046d810312154867844ab15e38aed0400867914208214840c82e722d38173485cc4aab22ff80c022efa0cf01483081904f11d6f0b9b454d0225c155e854102ea242540988271a08f888fa4237156d867d835f82ea423280a8455be173695a90abb82ac90ab08c4742f095aa8537a383d0e148dae06db055200dc422da09e21e0a153410320b6016221f1684004559215612b5c8542054d104782f082f782ea42e6d1564855842a0815302ea42e6d17f40bf70ba9057a0f19090a435e235ed1afc8cf2067b833ec1a1e0d1a067d0245d24221200023708f68200a1739096c096e09a312fc1aaf10a80da10c9f436b236c91b5c0db30737039a8a1ac2bfc2ccc2dec5cb4236823e433c80cf40d9e06c7855dc623c36cc7354399c65b439a8196c8e462881069c06cf0405032a4537049d4173116d444e2193c8672212d0cf20da90a7e27e10dae07150aea846d040c88a00c9f85592476c47d4237c119442aa152e10320924845008b50c0709a908b649b38acf8316143e8996942c8229045a8707a1c291c2c8dae06db01b701bac06e20392102983850a6f82df0cb688b405cc864fa193919368cc7066d8cb686cd0c9685b70b9782230f3a824224584819c3d9c2a861eba2396266e29601052080286d606eb010510888124a0a120f6e2a7708ee044f8132808b48a064a588dbf87af8548d11dc089f2a65099a02a8885e837601bc8228c124a13cc04ca022d236fd1b5c0dbb06ff01c041cb6085e44f501401140c8551051f06448200a17391ed609e60a7e25420082886d646d9252c11b5c0db3024c01118126c0dce06f3037b81c1e0e6a0240a402014de84fe0268a1351179e130211141e6a08028dbf4370a36b81b6606d606eb01ba008288444041d14db8200a22d91b7e86e04371236b80db00db6036b037580de00e6706ef01c281c8e041448040539c0924851e04759347864fa11a429c0849c05b5029bd147c32da193e893a45cba28b889c42da865b4120511d6124a08a41e9a27c0311e17948d7f4360233c80cf40d9e06c791ed860b912582da10f482e723d9c29848bb703aa03be81f7e87be47e5252ed13cc0876279707b10745052651dfe07e14a5587e6828510e682e722edc0bb80fbf43df23f2908f009e6043b14a686e7236b8380c1b591b648dae06d9836fc80843dfd08f009e6043b04f2c27624dc2080285ce425b01da81e1c878e478f8279810ec050a05a384074268c1ec40edc09e60a4625245168e3d9a0a3c08eb26950876064fa4f2528a80b67196d0fba47bb221d80a140b4705bd811e020dc241e28f6100208008b9b464f21a700d7805d4484a818182726138a17368c9e46050302c310c316c587c25d84cfc311d0d908cf706cd11cf88df0bbe87ff832591b2e8cf2035a035bc1aee0afe45bd059483930bbe88a48c4784d5246f8180c2efa0dc48b9746db0e4782da119f86df8389c0e4208b6422d22e5d1116140505738ace8200a399d1cd48dae06d9836fc1b6408b64445841482002213c10964056193c93e346790365c192e865c27d305cc45bf049285bf85cc86d70e67864f2325d1b2e86cc4679019e81b3c0da70330065486670cb68485236790da48cf2067d8353c1a36508a2438325e08008b9b464f210310cf091fd46790302818160d8e0c430917451b8a5b868792018200242f0206415f073bc27a828141b591b648dae06d981c841cd441a225f81952193c8654431f2367d0cf4365a1b2e8d9a4679033dc1b3c06c824870c9745e521b310cf41b020802888e056504fe51b660db2020a2227c10d40aeb422d24dc471541bb00e2c049242288aeb82e00b978485248b848bc2bcc182e0ab248a40c47833d06b282a8059c84dfa1381185c226a27ce133a24830c9e430b04255219019520d3806bc084a84e286790d8e86cba1b3919e40cfb068b834589eac33c81a2e4846241c121b090888fa85cda2f180bc20c9748d88c47864b22f991b2e8cf20d85051e27470c5b27410401487a236cc1b6404144445822d91b7e86e246d7036d81cce0e4721e50daf436c0dcb89d9a19e80d98473e1b66412e08b488b6422892328360139c86d98e378200a22381116135a428f012491bac86ec46d7036cc1b7e0db2022d2227c20a4123011e44d6a0a841032192e86cc433d01ad8585c316c5e54100117368a9b02140175108f886bc46790d0f821304e085cda1a100d3806bc02ea2425409c484e04262017c411348c9648d8923085cda1751212a05f209c109ab46cba33c834d422d9127486e0436c0dde8249229bd220a375a0d3426ae18b419520924889606eb211691b5c36fe116c8dbf4370236b80db00dd6038a012490b6815aa220e1b8209e4088f045b236fd0dc08dae036c037581bbc13450925062148d88c978200a4d291b5c0dbf045b2116911160451044f81249082886ec46d98db2833d06ac867901b1060d437580de0049242e001144254c16d049d417045cbc2429146e0a46048ba24a83304242909c284e04251089a85cda3279192c8c9742f8818d809c2869c469d233c80cf4130a46cf9202864f219e119ec8cf2067b8365c261486d0240b0b9b464f231281df60c9749002365d19e419e21736931342f7032591b2e86ce4679033ec1a2e0d162623120e090d8484423e419510c6c19b20940296e118e040c446d091785cda36381b2e062142f70c9685cda327925f6062142f70309c192c865446cba33c86cf432791b1c86c84679033dc1b3c0d9a032a218d864b4118848bc100117368c9e462b81780178c0bc7031704b64240012cc49670103108500aaf46aba35691ab68cf2067b819f01b3c06c806cd92d1864f219e119ec8cf2067b836381b2e06d00310a32590cd019520800840225610c9e495e233c81a2e0d9e09088195108f88689468b233dc19f606c80367018850cd0325a193c8d0f06c70365c08f88621464b248450cd00d1b432a233ec36943279251412980951a33c81aae0d8e06cb82ac9155e8621464b22bc893b424291a2e06aa09088245d0940046e052da1aa119ee0d5a24450c9e44ab0118811f48d0f4344a33c819ee0d9e035401b200ca88a5b466b862184852293c250284940495823e908388688433d067e864f2498c0c428c474579049c119e40d5706cb82abd192c85900334015390ca88d56433d0d9f8485232791a2e06aa06c58245d185e846e033401538192c8aaf48ed0d9b86c7a19e81a9c28aa0800890a45cda17510d788d7b46bf233c819ee0cfb06878346819f412110900011f111f488c7090f091786dfa1b811b5c06d806f9037dc873c31cc2ca4289c25e448c011344452173691ef193d0b9b427121a711a748cf2033d036381b2e0d7a0310a325d0bc0175215ce2b3e111e0dbf116d088e09250c6e24390c2e05790c4685cda32791a2e8d1a468da33c819ee0cfb06c70365c1af606d223e30ab24557a2bc82a74316c2ea42368119410320c581952193c8d0f4344a345919e40cf7067d836780d9006ce240d090a44ab012a848bc32791a2e8d1b4679033ec1b1c0d97036901885192c8c97431b0197032a4231c47d410010860043208190b9b464f219e119ec8cfa4679033dc19f60d8e06cb81b401afc0c9742ea2178018ae0621430b065488558cb6862b865482e7242f90c3046ba19e40cf7035e036780d9042c60b9c8551042f22fbc577417390bd2473a0d14867c1ab70b9b459f82ac91aae8d5b4679019f00d780d9b02ea2316c64bc2f586674105110b413a20802861a0577219c110b605980aa504d14274226bc26b433c80cf01032183c097f137505ce44d522fac268c276c0eb884c909a309db0eb90cf71b350c9f45b38332c2b54175119e41af22284366a0c7017520c58325e0bf019c20a82175223501b3219e4365e1b2e8cf20d49067a0d6d05ce42fc017d82ba4327d186e4316183e333a15140a9e156706e24890a36d816ce0e471735040148c3216d021e88b9a46d981c891c8e8db2037401b601b6c0dde0371024e908d20414421a022c910ae241e0802917d421a021bc08288db248b0036cc0dd8124a22e2106e02e62241d0e428e4746d7036d81bac06e20249225284594327d22cc049246eb2376d1b5c06dc039081cd817348b672271094f0253022c9120e86e146d986e8864fa1b591b648dae06d981c841cd4110321e905ce42fa02f9c3384327d1bac8ddb46d701b701c1e0721039b029bd173485cc45b3910682ac21b2119ee356a0b8012a60ba88c17188f045108b50cf70d9110490925049246eb2376d1b5c06dc039081cd80b988b7f196d07d144478f3a83f12223c7a34327d0dd807090723039a821e8849242e6212a00b820a6f43330cb683d02223c7dfc1118111c3cee0e1229be222429be193e8dbf4371236b81b6c0dd607338391c09248cb642e085cc8357233ec34cc26ac271436cc370c148065b443c51b6643d2080285ce453b829e80fa285b405cd24334567c1b6038a4337c65b436b8707c36cc7234173116ce05c1196d07214723a1c911b5c0db6036e037580dc40e160249222cd129c29be1c8c0e6a08040b9a82e721c980e620bbe464d217d0327436b86fd41b840dd8100e116709ae136f040142e7212d80e80076a03c503c7c13cc08760819a13451b6637be10d40438082904004485222ec081884f44427010a40a3209ab202b0a7f158f105f0ca910a30e290bbe44d7026ed0bd426de1af68cf70da10dae0e430cc60c2304014390a416d1b5c086b043910a285bf8186057742e6d193c86784849233c818140c0b204305ce45e5817a0327414702704417c850c2e6d0ba8854e482e8d7a823b01484254c1001200a242a19ee33da20ce326e0ab82b1a0abc2ade0db037de0db01c8a0dac105217368c9e484da302c212a90610ca90b9b464f21889188c8c0a0673065485cda32791816420a17368c9e433c233d919f48cf2067b833ec1b1c06d006bf0417c0ca88ce60830831191854175212148fff07c7891782e0049285bd85cc82e622e690b8005b40925095b04af849286eb21bb11b5c0db3072f81c9820ce193a1bac124a1b9c86e846d7036cc1cce0e46080405cc82e72180817fe2efa12148c9e42450654867303058623c19c80c2c311a0cf4355a11ac10520b9c87214723236b81b6606d6072501ba01bde0bbe424222ffc2088135208c212060b0c8418110f06e1081108b686d70dd682ea210311afc8cfb19f5040142e72265c17d60414441f09aa860b8562824d0b9a830004d486d7036cc0dac06e8020a223bc483c15f0816436cc1cd410082059040146d901ba0082888ee120f06e1037603918116c845a42e622e69129e093709250dae0dad088e20230d8e0c450bcf09a30a2702820a5b86f721be11b5c0db606eb01ba4092488eb120f09db137f051c030b09c682650414837081bb008b484510925049242270414828c8291c09e827ae2008327e08b084e4136f100208190cea033b0cb6867b233dc1a34245e

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 21867 25962 == pos 8 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 8 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 21867 25962 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.sepC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 39, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.sepC 58 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), (sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 49 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), (sz.lift (by decide) (m.bitC 61 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), (sz.lift (by decide) (m.bitC 34 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 8 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.holeEC 7 (by decide)), ⟨(sz.holeEC 8 (by decide)), (sz.holeEC 9 (by decide))⟩⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 12 (by decide)), (sz.holeEC 17 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scStep1C 7 (by decide)), ⟨(sz.scIncC 8 1 (by decide)), (sz.scIncC 9 2 (by decide))⟩⟩, ⟨(sz.scPropC 10 2 (by decide)), ⟨(sz.scIncC 11 3 (by decide)), (sz.scIncC 12 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 13 4 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scPropC 15 4 (by decide))⟩⟩, ⟨(sz.scPropC 16 4 (by decide)), ⟨(sz.scCapC 17 (by decide)), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 8 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103)) (b8 : f 8 = false) (b22 : f 22 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [16, 44, 65, 73, 85, 90, 113, 153, 155, 169, 180, 193, 207] := by
    by_contra hno
    have : (pos 8 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 16/2=8 by decide, show 16%2=0 by decide] at ek; simp [b8] at ek
  · rw [show 44/2=22 by decide, show 44%2=0 by decide] at ek; simp [b22] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 153/2=76 by decide, show 153%2=1 by decide] at ek; simp [b76] at ek
  · rw [show 155/2=77 by decide, show 155%2=1 by decide] at ek; simp [b77] at ek
  · rw [show 169/2=84 by decide, show 169%2=1 by decide] at ek; simp [b84] at ek
  · rw [show 180/2=90 by decide, show 180%2=0 by decide] at ek; simp [b90] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, true, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b22 : CertH5.Sinz.extAssign p w 22 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (22 : Nat) = CertH5.slot 21 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (21, true, false) (by decide)).mp ⟨i, (coord (q i) 21 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b45 : CertH5.Sinz.extAssign p w 45 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (45 : Nat) = CertH5.slot 44 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (44, true, false) (by decide)).mp ⟨i, (coord (q i) 44 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b84 : CertH5.Sinz.extAssign p w 84 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b90 : CertH5.Sinz.extAssign p w 90 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (90 : Nat) = CertH5.slot 25 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (25, false, false) (by decide)).mp ⟨i, (coord (q i) 25 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b36 b42 b45 b56 b76 b77 b84 b90 b96 b103
