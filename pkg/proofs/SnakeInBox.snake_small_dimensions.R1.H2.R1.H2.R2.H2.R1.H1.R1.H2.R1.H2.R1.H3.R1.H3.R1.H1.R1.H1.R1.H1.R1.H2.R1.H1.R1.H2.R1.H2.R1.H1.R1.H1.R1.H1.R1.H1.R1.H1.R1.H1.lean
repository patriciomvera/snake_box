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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 10939834499) (leaf 13087318147)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)))) (.fork (.fork (leaf 81923079708803) (leaf 90719172731011)) (.fork (leaf 90719709601923) (.fork (leaf 108311895646339) (leaf 108312969388163))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (leaf 21441483431939)) (.fork (leaf 39033669476355) (.fork (leaf 39035280089091) (leaf 83022322917507))))) (.fork (.fork (.fork (leaf 83022725570691) (leaf 91818818592899)) (.fork (leaf 91819355463811) (.fork (leaf 109411541508227) (leaf 117877573070759544562450567)))) (.fork (.fork (leaf 1122313) (leaf 22541129293831)) (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 40134925950983)))))) (.fork (.fork (.fork (.fork (leaf 22541129293829) (leaf 40133315338245)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 40133852274697)))) (.fork (.fork (leaf 40134926016521) (leaf 92919001325703)) (.fork (leaf 110512261111943) (.fork (leaf 92919001325701) (leaf 110512261111941))))) (.fork (.fork (.fork (leaf 92919001391241) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627)))) (.fork (.fork (leaf 41233498071043) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 42332338626565) (.fork (leaf 42333143965709) (leaf 81000834017453136196747268)))) (.fork (.fork (leaf 86321394720901) (leaf 95117487743109)) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669))))) (.fork (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112710479093893) (.fork (leaf 112711552835717) (leaf 112711552966797)))) (.fork (.fork (leaf 119691183116071077963448452) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863553039) (.fork (leaf 25840603750407) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))) (.fork (.fork (.fork (leaf 113811198713999) (leaf 96217938911367)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687)))) (.fork (.fork (leaf 120294539230241169366663302) (leaf 1187857)) (.fork (leaf 9346855575561) (.fork (leaf 18143082831881) (leaf 18143082815497))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)))) (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771))))) (.fork (.fork (.fork (leaf 14844950634499) (leaf 28039358603267)) (.fork (leaf 45631544647683) (.fork (leaf 85222151577731) (leaf 85222285795459)))) (.fork (.fork (leaf 1220629) (leaf 46732801187861)) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)))))) (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 117108257235077)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 47832447049751)))) (.fork (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)) (.fork (leaf 84023517438318590189256710) (.fork (leaf 87421443301511) (leaf 100615985504407))))) (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210760))) (.fork (leaf 119307280507029) (.fork (leaf 119307280507017) (leaf 119309428007063))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 119307280490633) (leaf 119309428007061)) (.fork (leaf 119307817394313) (.fork (leaf 123317222723171364021371016) (leaf 123318403314792081432674440)))) (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 2080612379))))) (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 2080595987) (leaf 2080595979)))) (.fork (.fork (leaf 3959676955) (leaf 1812094987)) (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290)))))) (.fork (.fork (.fork (.fork (leaf 10671595675) (leaf 10671579275)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 12550627467)))) (.fork (.fork (leaf 14698111115) (leaf 14698373275)) (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))))) (.fork (.fork (.fork (leaf 33537051025421) (leaf 51129237069837)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 121506572230805)))) (.fork (.fork (leaf 103914386186381) (leaf 121506572230797)) (.fork (leaf 121508719730843) (.fork (leaf 124527476834463938610626700) (leaf 1302559))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52229017165851) (leaf 17044242358287)) (.fork (leaf 52228882915351) (.fork (leaf 34636696870927) (leaf 52228882915343)))) (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311))))) (.fork (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945)))) (.fork (.fork (leaf 35736342749201) (leaf 35736342732817)) (.fork (leaf 35736342700049) (.fork (leaf 106113677910169) (leaf 123708011454623)))))) (.fork (.fork (.fork (.fork (leaf 106113677893785) (leaf 123708011454621)) (.fork (leaf 123708011454617) (.fork (leaf 1335331) (leaf 54428308889603)))) (.fork (.fork (leaf 54428443107331) (leaf 54428711542787)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29139809902597) (leaf 55528894308389)))) (.fork (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412))) (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 125905424130181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 125905692565637) (leaf 126945623585576176900653188)) (.fork (leaf 1368103) (.fork (leaf 30239321546759) (leaf 56627600613383)))) (.fork (.fork (leaf 30239724199943) (leaf 56628540203047)) (.fork (leaf 56628540137479) (.fork (leaf 88858040197222780681601030) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120685952352403462) (leaf 100617059377319)) (.fork (leaf 96218610196615) (.fork (leaf 127005338443943) (leaf 100616656707719)))) (.fork (.fork (leaf 127005875314855) (leaf 127004935774343)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160291368085226799238)))))) (.fork (.fork (.fork (.fork (leaf 1384489) (leaf 22542605918217)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896)))) (.fork (.fork (leaf 92919941079177) (leaf 128152926073696271925018760)) (.fork (leaf 128154696997159993552978084) (.fork (leaf 128154696997156145060937864) (leaf 128154696997159993552978056))))) (.fork (.fork (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)) (.fork (leaf 128759233702948603344208010) (.fork (leaf 128759233702949702855835786) (leaf 103915460059301)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1433647) (leaf 61027123585039)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)) (.fork (leaf 105015105904783) (.fork (leaf 131404458746027) (leaf 131404458746023))))) (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878)))) (.fork (.fork (leaf 129968307114531869905174670) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446953) (leaf 62126769446929)))))) (.fork (.fork (.fork (.fork (leaf 106114751783085) (leaf 106114751783081)) (.fork (leaf 106114751766697) (.fork (leaf 106114751766673) (leaf 106114751733905)))) (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 33538661834789) (leaf 64325524299827))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 1499191) (leaf 65425170161715))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)) (.fork (leaf 93696104730988573316399126) (.fork (leaf 135802505322647) (leaf 135801968320663)))) (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))))) (.fork (.fork (.fork (leaf 1515577) (leaf 35737953558581)) (.fork (leaf 35737953558569) (.fork (leaf 66524816023607) (leaf 35737953542185)))) (.fork (.fork (leaf 66524816023605) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719513) (leaf 106115288604825)))))) (.fork (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (leaf 138001394393243)) (.fork (leaf 138001528610971) (.fork (leaf 1548349) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 68723839311901)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 35738356211743))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69823350956087) (leaf 35738356146207)) (.fork (leaf 69823350956079) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592289) (leaf 8657575999)))) (.fork (.fork (leaf 4362575929) (leaf 4362575921)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 8657575985) (.fork (leaf 8657575969) (leaf 792320313167227029817276104736)))) (.fork (.fork (leaf 12953575613) (leaf 12953575609)) (.fork (leaf 12953575601) (.fork (leaf 12953575585) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559201)) (.fork (leaf 17248559293) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 1613893)) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701))))) (.fork (.fork (.fork (leaf 55531042054213) (leaf 46734143692805)) (.fork (leaf 55530236715013) (.fork (leaf 55531042086981) (leaf 112713432342661)))) (.fork (.fork (leaf 125907840311429) (leaf 136617030286623793684693124)) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599)))))) (.fork (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 98531217821735768159698950) (leaf 127007486189767)) (.fork (leaf 127007083520135) (.fork (leaf 127007486173319) (leaf 137221566992414602499211398))))) (.fork (.fork (.fork (leaf 1646665) (leaf 57729259987013)) (.fork (leaf 40136939708425) (.fork (leaf 57729259986953) (leaf 57729259970569)))) (.fork (.fork (leaf 57730333745161) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))))))) (.fork (.fork (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498)) (.fork (leaf 1679437) (.fork (leaf 59928551710789) (leaf 51132727140421))))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 59928551661581)) (.fork (leaf 59929625468941) (.fork (leaf 100344827939109294114947140) (leaf 100344237589254090412032012)))) (.fork (.fork (leaf 100344827885064449117683724) (leaf 130306155323533)) (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)))))) (.fork (.fork (.fork (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)) (.fork (leaf 1695823) (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)))) (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 114912858267791) (.fork (leaf 131406606508239) (leaf 122609573945487))))) (.fork (.fork (.fork (leaf 131405666967695) (leaf 131405532717255)) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)))) (.fork (.fork (leaf 139639713815582235803861134) (.fork (leaf 139639713815582235803828366) (leaf 139639713815581685712470158))) (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843434513))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62127843418185) (leaf 62127843418129)) (.fork (leaf 62127843385361) (.fork (leaf 123709085573325) (leaf 123709085573321)))) (.fork (.fork (leaf 123709085573265) (leaf 123709085556937)) (.fork (leaf 123709085556881) (.fork (leaf 102158438020456222074355730) (leaf 140848787191137255437123730))))) (.fork (.fork (.fork (leaf 1744981) (leaf 64327672045651)) (.fork (leaf 46734814781461) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 102762974726248130400518164) (leaf 134705007206611)))))) (.fork (.fork (.fork (.fork (leaf 134704738771093) (leaf 121510330671253)) (.fork (leaf 134705007206549) (.fork (leaf 1761367) (leaf 65426781003847)))) (.fork (.fork (leaf 47834326425623) (leaf 103367511432038939215151174)) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638))))) (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)) (.fork (leaf 135804250415303) (.fork (leaf 135804653068439) (leaf 135804116066455)))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846)) (.fork (leaf 142057860602721072089546902) (.fork (leaf 142057860602721072089448598) (leaf 1777753))))))) (.fork (.fork (.fork (.fork (.fork (leaf 48934106603593) (leaf 66526426882133)) (.fork (leaf 66526426882121) (.fork (leaf 66526426865737) (leaf 48933972287513)))) (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136903762043033) (.fork (leaf 136904298930389) (leaf 123709622493337))))) (.fork (.fork (.fork (leaf 123709622395033) (leaf 136904298930329)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407855771)))) (.fork (.fork (leaf 138003407790235) (leaf 1810525)) (.fork (leaf 68725718556749) (.fork (leaf 51132995575837) (leaf 68725718556701)))))) (.fork (.fork (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))) (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053652125) (.fork (leaf 143871470688569400049107100) (leaf 1826911))))) (.fork (.fork (.fork (leaf 69825364418591) (leaf 105785658228184424664186958)) (.fork (leaf 105784551419033653416149022) (.fork (leaf 105785658228184424664186910) (leaf 105785658228184424664121374)))) (.fork (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911))) (.fork (leaf 140202833862863) (.fork (leaf 123710025097375) (leaf 140202833862815)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 144476007398866557538582686) (leaf 123710025212121)) (.fork (leaf 141302345490649) (.fork (leaf 141302345474265) (leaf 141302345441489)))) (.fork (.fork (leaf 145080544100153216969933008) (leaf 145079400388508748315492512)) (.fork (leaf 145080544100153216969932960) (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968))))) (.fork (.fork (.fork (leaf 145080544100152117189804192) (leaf 98)) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7181475939)))) (.fork (.fork (leaf 7718346851) (leaf 6778806339)) (.fork (leaf 7181492323) (.fork (leaf 7718363235) (leaf 6913024067)))))) (.fork (.fork (.fork (.fork (leaf 6913024035) (leaf 7718396003)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))) (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 16309379299) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1193447346517305449837751713954) (leaf 1876069)) (.fork (leaf 64328745918563) (.fork (leaf 59930162520133) (leaf 59930162520101)))) (.fork (.fork (leaf 64328209031237) (leaf 64328209031205)) (.fork (leaf 55531981545509) (.fork (leaf 107598678076773038304034852) (leaf 130307766132963))))) (.fork (.fork (.fork (leaf 134705812644067) (leaf 128108474425541)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 1892455)))))) (.fork (.fork (.fork (.fork (leaf 57731273482279) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743)))) (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227))))) (.fork (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 127008828350631) (leaf 1908841))) (.fork (leaf 66528037642343) (.fork (leaf 62129454243913) (leaf 62129454243881))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 62129453998121)))) (.fork (.fork (leaf 136904835915945) (leaf 128108608430249)) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 147498100659037338362216648))))) (.fork (.fork (.fork (leaf 1925227) (leaf 61030211084387)) (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755)))) (.fork (.fork (leaf 67627146567723) (leaf 138004616012003)) (.fork (leaf 138004750229731) (.fork (leaf 138004481728683) (leaf 1941613)))))) (.fork (.fork (.fork (.fork (leaf 68727060930661) (leaf 62129722662989)) (.fork (leaf 68727060930637) (.fork (leaf 110016824868412175078228012) (leaf 139104127590573)))) (.fork (.fork (leaf 139104127393965) (leaf 148707174052606756505026764)) (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))))) (.fork (.fork (.fork (leaf 62129856897071) (leaf 69826572574799)) (.fork (leaf 69826572574767) (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)))) (.fork (.fork (leaf 140203773452495) (leaf 131407143362735)) (.fork (leaf 140203773255855) (.fork (leaf 149311710749391465442230446) (leaf 1974385))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856946281) (leaf 62129856946257)) (.fork (leaf 70926084186217) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225344864161882050265136) (leaf 111225898279995991998988336)) (.fork (leaf 111225898279995991730552880) (.fork (leaf 111225898279994892218925104) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))))) (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 151124878140404171691163828)) (.fork (leaf 151125025714356761367576756) (.fork (leaf 2023543) (leaf 69827109511271)))) (.fork (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014)))) (.fork (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 140204310323415) (.fork (leaf 140204310323383) (leaf 140204310192311)))) (.fork (.fork (leaf 151729562424653919393988822) (leaf 151729562424653919393988790)) (.fork (leaf 151729341059218685667492022) (.fork (leaf 151729562420147570182111414) (leaf 2039929)))))) (.fork (.fork (.fork (.fork (leaf 66528440393785) (leaf 113643749955258445950943320)) (.fork (leaf 113643491687329514818043960) (.fork (leaf 113643749955258445145505848) (leaf 113643749955257345633878072)))) (.fork (.fork (leaf 136905775554793) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615731) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833403) (leaf 8255332459)) (.fork (leaf 8255332411) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818))))))) (.fork (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599019)) (.fork (leaf 17114816747) (.fork (leaf 16846315739) (leaf 16846315707)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 16846119099) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)) (.fork (leaf 139105067245805) (.fork (leaf 139105067245789) (leaf 139105067245757)))))) (.fork (.fork (.fork (.fork (leaf 139105067180253) (leaf 139105067180221)) (.fork (leaf 139105067049149) (.fork (leaf 153543024963568506460930236) (leaf 2089087)))) (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))))) (.fork (.fork (.fork (leaf 69827243532351) (leaf 115457138711701987074490430)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (.fork (leaf 140204578824383) (leaf 140204578693311))) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))) (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))) (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019)))) (.fork (.fork (leaf 4366867) (leaf 4227333)) (.fork (leaf 4243717) (.fork (leaf 4227341) (leaf 4243725)))))) (.fork (.fork (.fork (.fork (leaf 4210959) (leaf 4260111)) (.fork (leaf 4292879) (.fork (leaf 4227345) (leaf 4260113)))) (.fork (.fork (leaf 4292881) (leaf 4309265)) (.fork (leaf 4342033) (.fork (leaf 4243733) (leaf 4210967))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739)))) (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4210975) (leaf 4292895))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519)))) (.fork (.fork (leaf 4227369) (leaf 4276521)) (.fork (leaf 4358441) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4358453) (leaf 4210999)))))) (.fork (.fork (.fork (.fork (leaf 4260151) (leaf 4276535)) (.fork (leaf 4358455) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4211007) (leaf 4260159)) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4227401) (.fork (leaf 4260169) (leaf 4276553)))) (.fork (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243789) (leaf 4292941)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027)))) (.fork (.fork (leaf 4276563) (leaf 4227413)) (.fork (leaf 4243797) (.fork (leaf 4276565) (leaf 4342101))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4342103) (.fork (leaf 4227421) (leaf 4243805)))) (.fork (.fork (leaf 4292957) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))))) (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))))) (.fork (.fork (.fork (leaf 4227441) (leaf 4260209)) (.fork (leaf 4292977) (.fork (leaf 4309361) (leaf 4358513)))) (.fork (.fork (leaf 4243829) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4227453)) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499)))))) (.fork (.fork (.fork (.fork (leaf 4407687) (leaf 4424077)) (.fork (leaf 4489613) (.fork (leaf 4407695) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4473237))))) (.fork (.fork (.fork (leaf 4407703) (leaf 4456855)) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))) (.fork (.fork (leaf 4538781) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4473253))))) (.fork (.fork (.fork (leaf 4407719) (leaf 4456871)) (.fork (leaf 4473255) (.fork (leaf 4424105) (leaf 4456873)))) (.fork (.fork (leaf 4473257) (leaf 4506025)) (.fork (leaf 4407723) (.fork (leaf 4489643) (leaf 4506027)))))) (.fork (.fork (.fork (.fork (leaf 4424109) (leaf 4440493)) (.fork (leaf 4489645) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4407735))))) (.fork (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743)))) (.fork (.fork (leaf 4456895) (leaf 4489663)) (.fork (leaf 4522431) (.fork (leaf 4424129) (leaf 4456897))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4473285)))) (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4424137) (.fork (leaf 4473289) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4489675) (leaf 4506059)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4407759)))) (.fork (.fork (leaf 4456911) (leaf 4489679)) (.fork (leaf 4407763) (.fork (leaf 4522451) (leaf 4407767)))))) (.fork (.fork (.fork (.fork (leaf 4456919) (leaf 4473303)) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))) (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697))))) (.fork (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315)))) (.fork (.fork (leaf 4555235) (.fork (leaf 4424169) (leaf 4440557))) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4424181)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (leaf 4473337)) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (leaf 4489725)) (.fork (leaf 4555261) (.fork (leaf 4407807) (leaf 4456959)))))) (.fork (.fork (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (.fork (leaf 11677319179) (leaf 11678081070))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (leaf 548875)) (.fork (leaf 1597451) (.fork (leaf 1138755) (leaf 13690830859))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13691347020) (leaf 14362001419)) (.fork (leaf 14362435670) (.fork (leaf 1794059) (leaf 1794187)))) (.fork (.fork (leaf 15033171979) (leaf 15033524320)) (.fork (leaf 876555) (.fork (leaf 1925131) (leaf 1138795))))) (.fork (.fork (.fork (leaf 1925259) (leaf 942091)) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795)))) (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259)))))) (.fork (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11677319187) (.fork (leaf 12080021523) (leaf 12214255635)))) (.fork (.fork (leaf 483347) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 548883) (leaf 1597459))))) (.fork (.fork (.fork (leaf 1204291) (leaf 13690830867)) (.fork (leaf 13691412556) (.fork (leaf 14362001427) (leaf 14362501206)))) (.fork (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1204331) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 11543085091) (leaf 11544059948))))) (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (leaf 483363)) (.fork (leaf 1531939) (.fork (leaf 1335355) (leaf 1532067)))))) (.fork (.fork (.fork (.fork (leaf 1597475) (leaf 1335363)) (.fork (leaf 13690830883) (.fork (leaf 13691543628) (leaf 14362001443)))) (.fork (.fork (leaf 14362632278) (leaf 1794083)) (.fork (leaf 1794211) (.fork (leaf 15033172003) (leaf 15033720928))))) (.fork (.fork (.fork (leaf 876579) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 942115)))) (.fork (.fork (leaf 1990691) (leaf 1335411)) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688))))))) (.fork (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 98967589650476)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (leaf 112161729380396)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 12550783022)))) (.fork (.fork (leaf 11677491246) (leaf 13087653934)) (.fork (leaf 112161863598126) (.fork (leaf 117659421818926) (leaf 14698266670)))))) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 13087703092) (leaf 112162266251316)) (.fork (leaf 117659824472116) (.fork (leaf 14698315828) (leaf 123157382692916)))) (.fork (.fork (leaf 12080472116) (.fork (leaf 15772057652) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214362166) (leaf 13087719478)) (.fork (leaf 112162400469046) (.fork (leaf 117659958689846) (leaf 14698332214)))) (.fork (.fork (leaf 123157516910646) (leaf 12214689846)) (.fork (leaf 15772074038) (.fork (leaf 12214755382) (leaf 16308944950))))) (.fork (.fork (.fork (leaf 136351656640566) (leaf 548923)) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 14362001467) (.fork (leaf 14362828886) (leaf 1794107)))))) (.fork (.fork (.fork (.fork (leaf 15033172027) (leaf 15033917536)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011)))) (.fork (.fork (leaf 942139) (leaf 1990715)) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371))))) (.fork (.fork (.fork (leaf 16644530296) (leaf 13690830915)) (.fork (leaf 13691805772) (.fork (leaf 14362001475) (leaf 14362894422)))) (.fork (.fork (leaf 1794115) (leaf 1794243)) (.fork (leaf 15033172035) (.fork (leaf 15033983072) (leaf 876611))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1925187) (leaf 1597547)) (.fork (leaf 1925315) (.fork (leaf 942147) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 117661435084876))))) (.fork (.fork (.fork (leaf 14698512460) (leaf 123158993305676)) (.fork (leaf 13691084876) (.fork (leaf 15772254284) (leaf 13691150412)))) (.fork (.fork (leaf 16309125196) (leaf 136353133035596)) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))))) (.fork (.fork (.fork (.fork (leaf 15772336214) (leaf 14362239062)) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15034179680)))) (.fork (.fork (leaf 1794155) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x97b065d85aec17f616a705a4825b418e933c9845985acc2d193dc98b3c8224416621e7b04bd832ec2d760bfb0b038cd24169136c98f118e1c43ca53ac986008bd2419761e7b0598834c416221f5105a882d243c821ffb04dd87aea5e930bfb068382d24769317ed0fa885aa26693096d0be448d2619f20a8e9ea4c7d4c16160c8b0b8582a2c17b62e490b1d88a227c93170b05854b926193a08db05ed8788c54930c7d0b294c9262e160c3a9124c7d4c11b60adb0b8582a2c18761fdb0fe987b8c2ca53f8984b987f4a5f131fd304c5824ea4f1317c506bc82be257130a2505618327412720cab055585c2c111608db05ed87e6c3c462e898f298da26147a0b5c9344c5b0c2fea0b229544c298c16b93289843187f4a451316530f2987b8c691308b30fe949226100217a105308360261131fa30fe948226153a249104e1881c26e13170b054585e6c18760adb148848c26153a1ebd18044b426159635098b45827aa4a130b3f04db82ffc2f9e1f5f0aff8343c4ae2096e9304c32742c5a08350575827ac2e16168b0bcd820ec16ba280985318794a60130dbd0b3948026153a0be515f88370c2bea15fd0f5c4afc618020a9d0469820f45de217331cb887b14132a0ad90f2082a8411712ef1860082f0c2bea0bf30b5087b343ea922f186ac822e43db20ad89a78c580c4ae124f1859f826dc17fe17cf0faf857fc1a1e2e7104b749dc610320dc49db8c77f43fd208d899b8c262c16952371854e8236419fa0d589ab8c2a2c3fb5257185068b9c272e308d30f36831cc18e921718bcd82d727ce33b8106ac4b9c65f42366116b08e9c62c960b4b0b858262c2f360c3b0f6d8a44248e3170b0bcd4e1c672621fda9438c778c16b9307184318794a40e31efd05f94fec6112a0b5c97d8c2ea43cc20a0d0b184eec65b6217da95d8c5c2c17b533b185ed88ec62e161faa9ed8c336c5b63088b058d4d6c6153a1efd057e82bd2536309430b394c6c63d2a0d55061a4fac61a5616589758c239c113936b184dd87fec16913ab1844e879b4626132b184dd827ea45630a9d0fbe85df417e534b1846982fec180e0cbb0fdd85f1c16ce169705f2822743e3a1e6d15684ccc63faa2331856d8f4c615161eea9698c5fb42d51353185ae8310c2e453931854582b6a5263204105a44c4c617da17329098c36fc11220aae9718c234c3ff608270fb38325c66a20b490f8e82aa43fda0be5053985cca506317110f88834ba4063082705f24ff465da20be497e8c234c3cf60b7b065d82eec17f61f17047382d242e661fed0f8e4e7463faa165918e8c57ac13160b2a9f68c336412712ed18b9285cca6da32d5104dd8cd4275a30be51568c77cc2e6532d1865d85f1a45a309bb04134f34613761f669668c7fb42e6534d185b38239c19ce0cbb05dd87eec17f60b7b051382d24126208a905f24cd463ece0c971ea8cb00411392d51854e87b9c1a2e083d14a8c354c3efa175290a8c32ec2c8d3e51860082a742ed20d57043b87e3c169e1e7904708da041ab209bb04c34e1461002170906c087e24164209a90b184de4610021709057085b84186133918fa98d3044dc2172296c8c58443f113591841e85b64732317d904de827626323085b10c8c2a2c2c753e918ef28b0041a3a1f171d48c32ec16cd2a91860082d9c6a820cbb06b085d8447c1249185f68270c2be928918f9985cca61230c9d0fa982c2c662236609b88c32743ea616cb17d08cc462e160a830b418f4025a230a9d0f9e85af42ea539118512858e2522334c11ef04c446193a0b5d04aa89d043f353611847887c942d513a1184008d0042e113211857487b024423080105d08e10258232a2105a94d0462e6a1e349208c200419020cb71ef04c04618020b670fb3832ec137608bb1d4085d843c8133e1865d88f8611761e409ef0c32743ea631e10b418eb8479821fd298f0c32743ea60923059182a0c4dc3080b0fe94eb86193a1f530b418ba8245c30c9d0fa987c8c156e160f04e78357c3dfe2fa11b308b5842c960b4b0b858262c2f360c3b0f6d8e6825ac308010b848a1841b02179105d0858c46a420da90fc44d986193a1f5305858322c3d16170b05458262c11b6163b062d8e68250c3170906308e4846a421f8897d0c32743ea616cb04e582f2c2e160a8b04c58236c10b6093b1cd0cd3043fa6080b1e6082c8c5d4308c305ae4da862e12165f0fc44ea862e121fff042f87e22454316d90bec4f2862fda0b489650c27b43e3934a18f8e82274714317ed04b682d2261431fa9063482d227e430bfb0ffd832ec137609170f738cc86544217529190c2fec16913d218b848b7043ea5352184d4821442c61392186d4830443c6131218b7d827ec197609bb0f8b87d9c74432c010f8e4a886153a0b030481820f2784308010b84832743ea635c106c085e441742163104d4836a42cca172305918320c11860b5d16e0c2f4c3f1135c1840085c24193a0ae10b7082cdc196e0a3105ae8599411860b229560c5c243ea60b890fe94f306101608430b914d3063fe60ac305914e3061002083506ea82e841b0209550f8589d0611160cea9da0c342416120af111a0c31c43c813d4186368583411393541854e82d9c3ece0cbb04dd822ec15ce09fb04c3820f4161209031dc087d62448308350f1885c543c213441863082a5410693841863083602508309b10b044c10619b216389020c32ec17f53f8185ae8be061b023781862d8262c3d153b81860082a741b320cfd0f2082f0411b135818f64822724b030cbb04dd822ec13f621818f2082bc41a112e81862182d726d030c9716008820275030c0104fd8261c69020b0905e08356269030c010f5d827ec3c820cf10684482061af61ffb0fb38dc0616620d310f8e8227419520dc905a44f40611b609229680c2314190a1e649280c5a1c1b0e0cbb05dd82fec2bf60b490fb8834224c030bb9051c4e8063ff62a0186988c8063ea20b489100c2d2412a21e409600c900411a534019400836024803160b048585cca50030c8b05458272c3f11) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa9d0b1a8ed943e7a083c9e4aca794562a1ee5160087c5c152e0cbb05dd85bec108e1f87058485b6446c92b159a8a8311c2d761767120c4b4563e521f1c9a8ac300411a60a0d05f4880542db20b870fc3832ec177616fb05b382a5c3e3a089d0f9487fb43c12173304e0821cc3fb1201584ec83764102216910fc18337c136a1feb040d85c2c11160c3b066d8ce4273cb31d10f2c4a7963f9a0cad069682cfc2dbe0c0b05068eb963ffe0dd5057587bac2e160a8b0fa58226c1b360adb13448d3043dda0b4d06a685f8c1ae13b65854e830d411fa163491b2caa9418013d658fe6832b41baa0b3f04f5826143cc6168b041d8794a5ccb2c011b32c7c5c2d2e0cbb0fdd85bec140e0c0705a4832443f6217c90b0e82c2260cb08bb0f5d832ec137616fb05b387fec161233a5904282272474b0a9d046987f0c10661df30b8e8372412da09d90bec8ba96137a0d429b52c3444166126a585848cac466a12aa584e082f0413b122a5846987ec4161216fb04fd832ec13761f1704138a46466a12f25845d87aec197609bb0f3d87fec1662171105a44b49611a61ebb1dd4826ec2bda1ffb064b8cd4474320b489b12c20042cc232849d12c302c2fc6165305ed85c2c2d561fab04bc85fe2704b160317384a09610020da10430836027f8b08010b8482c2c2d963bc5921c83602578b223917384cf16193a31050f2c8e0e4164616591ce2c78f4538b167d05ae4c716104a1fd290e2c5b2c1396170b0545824ac10b631050f2c4cb162c7635589162c7eec13ce2a209662c5a1c130e0d87065d826ec17761f170fb38cd44162e2f0493a2c327410fa1f1895a2c592c1a96170b0b45830ec3ed635590f324e5162cfa0b2294a2c5d2416913145840083274608a1e31050883604748b0b0b064587a2c2e160a8b04c58236c2c760c5b1aac8d4c2608b0c9d0b258e0e42e160c4310b849e1610020c9d0fa9829741506168304918236c15b61edb0b8582a2c13160b0b069582d2c4d0b0d810f2c833043c6132858fd083602450b08bb0f5d832ec137616fb0ffd8cd44161220858f6482d227e0b23b10bfc4bc167f321f1c9b82c22ec3d763ba9065d826ec122e0c971fcc8cd426a0b172106c0494163d1a0d8d0659821b2620b0c9d0ffe8fd627c0b0c5b05ae4b8166f0222389b02c32743ea60a830b418348a640b0c9d111c8d564106a1fd50b91858f46471280585f285f1c184e0cbb05dd8d66416f60b309dfcc29e42e1d2bf98b2a8360267f308010fff82844158208c112fcc21b42f1939f9917c82e7a53f30b37061b8de442c96094b0b8582a2c2f361eeb111c8d8e245f30801041a87f546c720c950b2a8be0251f308010b8483274175234790b858592c11960aeb046d8bec43c6208350fea82c8415820d811d0887a2c18520c5104c5877c418b60c651b1c8225416460a7d18884d1e62e120c9d058585b2c2f360c3b0fc48d5644372094b05a58e0e41516098b0f7587b6c106a1fd505918a6e62c7a0a7d05ae486e61002170917d8878c417220c2906c082b04118208351684857c269730c9d0fa982a0c2d060923046d82b6c3db6170b05458262c161616cb0f7582d2c106a1fd5064a8e1427273371118488248c5d522d609f1ccb9c45c732dd9111c4d8e6193a08350fea8225464730a5505ae488e6193a0c030bfe82d726873160d0527490e617221f889c1cc592c1696170b04c5830ec3db62b589becc3004153a17690fb48356267b33249057548f662c1a0ade9eecc31442c612dd98bcd8216c18b6170b05458262c2c9609cb0f458b5826db33131058e49b662e16164b0f184ab66495216ca996cc234c11761ebb065d826ec3d2e0c971cb44a3663e1a09cc986cc27b4163920d98b068593a7eb30a0305ae4bd662e16088b061d8336c56b335590b914cd6613760c9691acc7c5c2e653d598f8e835b4626135598fa987fcc4dc139598b8585cea52b30cbb0f5385bd242b30c99045c4f96618aa0d80972cc5a1c2bce26598f8187d6274b317c706138289c19760bbb0fdd82fec16f60ce71b804a166184e0be4982cc57b42e6520599d5887c727f3308d30ba982d4c2f663b998b7985cca57331fdb0b294ce662eda171c91ccc2c246562368096cccc0643c8135998600822ec17f629998f2082444169121998bcc85d543d412e998ffd85c1c5a620b489d4cc300416621e7b04bd82dec197616bb05dd822ec17f60d070f8b8581c184e08e70f208b0045a320b49049287dc476912d19846987ec47c320bc9148cc35b417ca0d250b994f86611a617c90b8e8271462613a1986b685cca5433171b05458306a443324a90b914f0662e120da904d487e22483317ed0f8e4e0662df60cbb0fa34c06611761ebb065d826ec3cf63a0093f4cc48412113be984698bca46ed223e98f3685cca7bd30d2d16f4c27b42de225e998908342273d30c9d0fa982a0c2d061e229f74c298c1b192ee984dd8261c3dce34e89d74c796415160d2a9974c5c8c15b60a8b0fed8a02269d32371041e493a63dda08cc9c74c5c2c15d528e9999885c8a61d308d911b885c0c10792f6985dd8239a6ed30c010f8b8325c197609bb0f3d87aec16620b110f20495a617da1f1c9cb4c59cc2e65296999448794a62d308db0f11485a63f120c250f324b9a61002309106c0499a6193a1f53041a8eaa415d61eeb04f582a0c2e160a8b0b45830ec15b6083b1a608d2243ca527a985bc82c12775308bb0f5d832ec13760b67064b8e8826b5332490fe9496a63ea61fd30489828ec4353088b06ed4faa613161eda9754ccdc43db536a984068310c75530835119885c8a6553088b040d48aa63ea60ac31d708d2a663221fd29254c5c2c11b538a9864e824f42c7a20a98f298fca670e217229794c300466a209bb0f5d8790416220b310f3d82dec19760bbb0f8b8239c7aa13129855d85aec19f53e2984dd8319a5c530b510f204d8a6192a0d809314c298c2e793a299f38820f254530b310be4825ec2d7616069614c2d2417ca32d105fd4e0a619761e7a9414c2cc43cf6) (ReplayFast.packedGroup 6 0x2d611108825bc2c621e311c9082c9418f20d910408858441b020aaf06df820842fda2f430f2082fa411b216870f438261c197616bb04dd82e1c2c8e09270f5382b9c3e2e17970b538209c40122e9897a1c234c11760abb0f5d832ec2d7609bb0b438349c134e1f97064b8d90c5d321f590b9985a645de1364384698209c3ece0be5053985c72448717f3048587d9415ca1ee50af28582c143a209d0fdc89e0a5f071dfd0fac4de0e16960a3093c1c200418020c9d046982834710617e50ff282054142a17770627820fc3c7e1f01059f85b7c2e661603044b8325c75ca16bb04dd8e674135d388386008327411a627fd0efe8580c2ffa0c030b9f826dc17fe17cf0fe78343c3ebe15ff0eff85ffc16ba17330bcd8216c18b61f17064b85c2c1516098b065d826ec2c9609cb0f4585a1c3d762d610fac879041532096e93fec300411a631fd0b9f87f3c3bfe17ff127885ccc73fb08971ace8325a63fb0c0104698abf42cd2084f06678273c4e792afd84008234c577a0a010b008318468fa3f7d06e7824fc13fe27dc9fbec99f43e2e0897065d85aec2d0e0b071abe82b3c187e3a5c9abecc1745d3a16851bec881f474ba0d91060f87dc42d51267d846985ccc1106087f1fee8ba742d0a29dc9a3ec7c8c3dfe0a7f174e85a1456b9207d982e8ba7410ca163104a58f4c445f12bbd86008234c141a29bd0f2b82f5c2e6e0ab7139e4a6f610020c01064e87d4c11a628bd1d9e87c8c11460ca306e7824fc13fe0c530b99884f417b528bd86008234c2f6e1f770ffb8583c4e7b2a5d0b994ecf610020c0104698c8f411060acf061f87bfc73d21733046d884f6192e170b04dd82c2c3d760d81041087902647b305d174e85a1456ba33dd1dee8ff746fba178f1c128323a7fbb165f1c12829ba6fbb08d313eece9742e653bdd854f8e0941b5d33dd84698a7742e661f17065d85a1c6fb23cdc94eec2a7411a61fc305c185e0c3eba0add058f832641972265d0b234f376153a08d30fe185ccc3e2e3a5d065d833743dba0c1f0b438579c1932265895aec2a7411a61fc304d182e8c11ba16dd0f8f88b843ee21e6f0582832643e8e265d865d8b96274bb0c01152ec225c192e16bb04dd82c1c3d761e410bb882b442d51305d86008234c14fe087f0f6f82e7c129e17331c128225c192e17af1acec5aec1376399d858387aec3c821771066885aa25d3b0c9d1e1a8594c3ca61de3053188a7616ba3c9d8bcd8316c2e16098b057587a2c613b2211117c48276180217810fc082504423a08830b9b87fdc199e083f04ff877fc2c060a0d0fdc8bc342bdd211d9806820e45fda1dfd0b0182a7411a617ff0b9987c5c192e0cbb04dd85a1c3dce1f591db88ffb62d32083c97f6c2004193a1f5304698b4b4465a09b705ff85f3c1a1e1f5f0aff85ffc2cfe17330fdc828343e2e0897064b832ec2d7609bb04238231c2c2e0b4705bc85fbc711a089f06428c1b41ac60963173685c2c16161fab0bcd830ec1b020b5d0fe9825c416320a130412830125cdb1f5305b582bac45f20ba111088e84419161f4506d482a2c3cca163b18e24c1b6193a31ad0b85820ac13560aeb046d88be42e460ba104b08e8441b621f4504fc878f42bd131ad840085c24161616cb06c0888443f123c190b2a87f5451d20db10fa285bac3dd61f83044582a2c1b56094b04fc878c415d208110fec82aba465b252d0fdc8e4b25a5b0801117a832724a5b165716da4e4b610020c9d0fa98ff3411460ca3065b8283c18fe0c53050682f6c1076170b0b4582c2c13d60d811108859543fa93fcd8469888342e660897064b85aec13760b070f238231c2c2e0b4705bc8e234759a39e90fdf8347c15b63571191a4eb36100217091b2688a3415c216e1046b830dc19ae0985050685f8c646a0bdb0fed85c2c15161fab04a582b6c14620b230b5282d0c629a294d8f6885aa2629b167105948301414321eb89b26c20042e120c9d0f98822c419620b890580859dc2dee1e7704c28798c141a17e3191a82f6c2fb61fdb041d85c2c11160a8b0b45828ac3f56179b061d836ac15b609eb040285be416463205062c859f43e31228d85068bc3415de0d6f1e1a8c8d2711b0a9d0fb882c14120a09fd04c94bc36130a270c9b86c88446409270d84008798c3ca60bdb0fed820ec786a170b054585a2c173e310d858585b2c129609eb1b06c360444223c191506c7f54164216309106c2adc2c1e1eff053f82834786a3a3505f74c0363f722df50f9182adc2c1e09cf06af878fc3dfe17ff1a78879ba5beb08d30b9987c5c19761687137a877f411b20be90b0182aba4deb0801064e8942449ea22f58ff2820543ede0a0d1eb2493d62e1239750bc48235c2eae09850f31828343ca60bdb0fed85c2c1516179b061d82b6c698224109cbacb6d45cea17f705078e2d414ed2e758fa9889d47b6a17d304f78ccd418dd2275864e87d4c11460ca304ce859bc18a60a0d05ed87f6c2e160a8b058585b2c2f36094b056d8f0827b6b2335189a4b6d610021709064e879a416d20bb706c782a3c130a1e630f2982f6c2fb6170b044585b2c1b561f8906d885be2716b1709119a82e242cee09850f31828343ca63b3585ed8dc243fb5333584c288b52466b257105b782e7c130a1e6305068f0d43ca531358447829dc2f5e0a0d1e1a85abc746b09850f318794a646b16850bf18594a786b0bdb041d85c2c2d160b0b0bcd827ac442236389feac85443cf52fd58600834c43cf60cbb045d8341c3c8217710b544b7564aaa25709aeac2b8c5aa125d59718826ec13f60d090f9485ca43e3a0be5067387eec144d2ad5861382eec16f522d58b848798c3ca60bdb0bed87f6c2e16088b054585b2c2d560dab0bb587e2478321f4506d889e243cc92d55841d8d4241ba925558400832743fca0815060a828543e023c95047282b9453ca0c011718826ec13f60d09058487ca411e20bc104e087c742dbe0b670bb3832ec2d760b87062385b6417b21f830506820b41baa0aeb0f7585c2c15160c3b056d8ce42752b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd58953dcb1ec7775327b9718826ec13f63cba963dcb0043e2e1697065d87eec2df60c0705a487f245b6a1fcd1c654eeee737624ca95ddc2bc45b7533bb8f4782bc42d0a2dbb8f27859c419e23b4a9cddc7f2416920bfb065d85bec2f8e162d1d5d49aee15e230ca9d5dc2a3c130a3ddb1a5d8f2ee161209b1112d4d2ee3ea60d2d0f278798c76161e53059182f6c2fb6170b044587eac18760dab0fe9833e43ee609730ba285fe417ca1e250f474f8ee18020b81101d87cb414e21e630b048794c2ce20cf105ed87a3c2e161fc50fd582fe240770d091a40859c415e21e8f0f2787f14646a33b105fc4f76e18c62f1b1a2d8794a4bb70bed05f94e76e3ea61f9506ea82bac3dd6170b0545830ec15b61fd3066182c8a45b71f6505728b0043e2e0897064b85a5c197616bb04dd87eec2df61e470f5d8301c141a355b05a487f244195355b8600821244fd63b0b059182d0c2e1e36650f208e16c2c1209b105478896e3cc63c5b8f2985be468b717db0445836aa70b70c010550822843d71205b86008b66c2f921609054887a443c820ad905508228411712d9b860082a7415921fb1063a879041b2a17bd0b6887f6415b216b89d4dc30041a620b3106a885d4453312c9b8447828346235249b8600834c4166208a104e0879027e37170b04d54bc6e130a0c630462833e276371f530f6582f2c1116098b0555824ec4a373beb0fe94e46e12da0c0d05274c46e2e121f531a6588cac5d562beb046d8336c2e16088b0b65832ac18760dab0fc48efac3fa60cc513f582a3c18c60cf893f5c2614151d3beb85618e44257d717090fa985c8c69822c6b0b85826ac43563d6b05a482fec180e0cbb0fdd85bec16ce16970584826c45ed61fd3049d8262c17961f890547826143e8a08f897b5c234c3e660a430b998293c17da236b8b0687c727ad717090fa985d243f120bcb04c5824ec3fa61eb304598290c149e160d04b689a9413621ef905474b1ae2e121f53046985b2c18761f890fe985d243e660a4305a48293c17f60c070b06832ec3f760b670b4b85ccc17da1f1d10d5c7f345b693eab845988d225d5717090f848309475571f530428826a414720cab055585c2c1116178b0b258236c14760a310b918d3043fa63b2b85218784256570b7b17b4822724657170905728b0043e2e0a970b4b832ec17761fbb042387e1c180e16d905a485d244b961f890612880aa58570c010486834c416620b5104888790240573c190428828e41956170b0b258236c14621723040887e0c2fb2170e92e5c7d4c2d960bcb0b858262c11b6093b0b918d3043f061fd3052185c3c149e1e910bec4d32e3f9224cb8b168b6d271970d0904788c32e185a1e4e9065c34b4115a224297a5c23c43ee21e4f1da5c7a3c646a17e319d8820127a9708d30b9487c941a1216fb04fd832ec13761f170fb385ccc14da0b1c9d25cc8d42fc63f0505ed4892e3ea617d3059b85fdc73d20adb1ff982a2c18c20c950f75820d26f170c9d06c68314c112a287099c5cec2c164617231a608b82c17b6170b0bcd830ec7bc1218b843282a941462164b04a582d2c7072170b05458262c1956179b061d87f6c3db6093912088fc2e193a09e30ba18da2418a53b0b856d8e4cc151609e315cc4f42e193a1f531e4e8b94c3fa608631e608314c7c170c7d05ae4b82e193a1f530b298794c12e60c7d0431828f46f652c0b840082f6c3fb6083b0b8582a2c2d16310c9ff9c200411b60adb0f6d85c2c1516098b058585b2c3dd60b4b1b06497ce193a1f530fff82c8c2e463c73066985d0c3ee609730b2982f6c2fb61fdb041d85c2c11160a8b0b45828ac2d561fab0bcd85d2c1b560b1b0f4d8252c13d61f1905ae828c4112a0a3d0f1e8310c174a0dd5043685e342d1a17b104a6833e4180a0d789e39c32743ea63bb30b8582f6c2ca61e530ef18218c14c637b38fe98c64416b93bb3864e87d4c3ffe1f4b044d8366c2f360c3b0fe987acc10c63cc10f2982d742fb61fdb041d859f414fa1f43063e8222c1516168b0f76830ac1b56094b04f583534119a15e9051883754151a0d710b52827e47449353384c5821946f0539338fa98236c15b6170b0545830ec3fb629689319c5cfc136e0bff0be787f3c1a1e1f5f0aff877fc2ffe167f1278895c4793a359317298d5641646172305a18ed4c4ea636d30bb8833442d520d07065d85dec2df60a710b044db4e18020c9d0fa98234c3c820abb0f5d85aec13760d2704d38d90c6926173305ae879cc10861fd293a9ce7f418013b538600832743ea608d305c0825045126225305ae85d0c3fa61f331fc985cca5ca70c3b0b1d85c2c15160aeb06458c27244a70c3d1a2982aba58a70d210b184d14e153a08d305f48fe4c2e662ee91b214fe4e3e2e0897064b832ec2d7609bb0b438349c134e1ee71f494d64e11b60adb0b8582a2c16161eeb184e4fa4e193a0a9d059182d0c69260b5d061e820f4155e0be911b84d24e3f7a1f550f68857d251270801064e87d4c3ffe1e731271826ec3d7609fb04c387b9c402616090b3887dc4113e3ce306c082c2c3e160c8b0b858222c151608db064d82e6c2c760b230fe98f30416ba0a5505098f68a40270801060087d4c13620bc10bf78b38c10b20d59064c8227c190a3ce306c08e84416161f450b85820ac135608db173685c8c116622e38af4827e279c7097116d14b38e153a0c3d1d144938e2e0e08571ab18a53261c73c190b184838e193a0b0b0f4585c2c13160aeb046d8316c1baa17230b1e82d726ac70801064e87d4c3ffe16710fb88227c5b460d81058587c2c19161e8b0b858222c1516098b046d8326c1736163b062d82c8c3fa60b431e6082fcc16ba16e3052a8f68e3e8624e896d1c7ffc17421655117c82bac3dd6170b054585b2c11360d9b05ad8252c15b63c190b1882c8c3f221ec30f768284c119930a38400830042e120c9d0efe87e142c0617fd060185cfc136e0bff0be787f3c1a1e1f5f0aff877fc2ffe0b5d0bcd8216c18b6170b05458262c2c9609cb0f4587e247832) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x208914d78d63c1a6a1e0505e48eb226b5f0bed05e1827d2735f09c51b7b4a6be18020a9d0fb4823a4191e08d106988ff5415712aaf84698813c479e2c010b998fcbc1a620b31046882d446c9e0bae9f97c79ec12f60cbb0b5d82fec2c0e081704cb82d241ada2831044e859cc7c32084d0671484be193a1f531a1787f4c1876163b0b8582a2c17b6085b1f058594a685f0c9d0fa985d0c12e60b5d19278594a7f9f0bad06d94bf3e100217090f98832c415f12bcf8f298d16c15f123cf84738e73c17760b5112e7c2dec1a6139cf85b38239c19760bbb05bd834c416621f511acc4eb3e3d922b2b05984cb3e2bfe098511274f33e188621309667c2cc475321e7b067882d441976087b10cc4fd3e19760a6705b38ce624e9f0a9d06ac87d64157a394f0b4988ac47eee09bb042b4e53e153a1fc3041e87c0c15ce0cbb0af34d93e18020b110f888b662549f09850b294c93e5762179a9127c32743ea60a830b41857fc181616030f318db22409f1f17064b85a5c197609bb0fdd879ec3d760c0706988b0ac6401358f84688234c511e0d3104f6879ec16f60cbb05dd87a9c3e2e17970473857d4580217330f8e82b342e4a0bf29447c234c11a20d310f3d832ec142e1f170bcb82e4c580217330b928976a5a1f17090fa9825141af1390f8b8487ffc3dda08290494879925c1f0c6304fc4d83e10c60d8c9307c23342e1a098c9507c23042f19320f864e87d4c2f360c3b177b4d03e100217090f98832c411f1300f8b318f16a401f1fff05188308c3fea27f78576833ca77ef086d04c64afde10aa0aec99fbc7c7475220bfa9efbc234c3e2e17971cdb497de5a4a1ded1dd44a7de16f62fd105dd829b45d612ef7984482d726def0d6d0b3949bde3ea608db05ed8794c2ca617a304b9859cc3f061e229c7bc234c104e0c97107bc82dc17c93f7785a38331c4aed3777865d85f1c17c93b778b9987c9417c93377921b87d4a46ef1f530f5982acc415135779e5087c724aef0b7906824e5de3ea60cab061d8946a42ef24a905914f9de7e360c3a973bc2a7417f617fb0ffd832ec2d7609bb0b438791c118e0b470f738356416f217e90f6c83414107a0afd065c4eede676e0a9c95dbc5bf42f8533b784c387b9c61d13db7859285d4417ca2ad506984e6de17e6173294dbc2fec180e0cbb0fdd82d9c2d2e3ab6935bc278c3fa53ab7902c8234a556f09f1101b8c8dc696e0a0d1d1b4d2de1b720bb9044785c3c7e6e29c6905bc7b142e653f3785fd87fec197609bb0bbd85bec2d0e1ebb05478f76c726e32c706844e4de18020d2d0f278b6d4638e3e3b0f47899ec3c813a379dfc8a9ec5935323792eb87aec13761ffb14e34d0de3da22e98921bc236c17b6172304598794a406f08490ba48eb5c15ca2c010f8b8325c197609bb0b7d87aec63ae25d7860085d841ac21e4098ebc30044a8e16091c23879046cca170e9d6bcefe465ad2ad7846d85c8a65af0c01134b8223c17722c9b04d08f15c1a5a1e4f1d85828344cd21723068a82c543f060a4f0bb0835842c1a096d0f20822ec3d760cbb04dd8211c2f8e0aa70bc3831d42db209c918cb82f9278af0a0d122b4b15e192e34579d0c8cd4248af0c01046985d841ac21e41045d87aec197609bb042385f1c16ce1787064b85b64632e0be505e4827146db131978b8482f1412ca3aab12e587e224d2f3017178b8f25c7ace1fb91e534f25e1a5a1e4f19a38951c2c1209fb04dd8209c56ce0be4978bc7ee44a2e0a0d060085d841ac21e41045d832ec2f8e2b46928bc3004141a176106b08790411760abb0f5d836ec197616bb04dd82eec2f8e0b670f4b8231c192e174715934c05e2ce2384717b385fc43f720a0d15f34ef9e17920be495f3c300411a617610f20822ec15761ebb065d85aec137617c705b3833ec3c8e1787064b8f39c2e4a28911ad34f39e11a60be505e4827142d8a28669473c5c8c3ca6165304b98d2225ecf3367050687ee4718e314695b3c5b142e1d33679dd38b59c7acf0bf51f234b59e3f7208d305478f76c6b4e0be50b6482f24138a16c5058485bec13f60cbb04dd823ec170e16470f8b87d9c50cf0ad90b998b71c163a09f30f788326419713ba78be38209c197609bb045d827ec548d35a78fa982f143c4a1e8f1de382fe42e16086b046d82f6c11160b230b29828ec7f113ca7868485bec3df609fb065d85aec13760d470fa387c5c132e08270fb38ac9e11a60a8f05bc8f76c744e096505e4827145b8e0b1d0b998793c2de631c7058287a3a744f08d305f282f142e4a1e250b9987a3c1ada3bc70b858236c17b617230f2987e0c2f4616729de3c7d4c3f560c3b0bfc8578c3fa52dc7846982f24138a39c7982c82c72538f214705a44c71e3ea617e3191a82f6c2e161fab061d8c7142ff132c78b388bd2c16920bfb065d85bec797538c78696878744fd60a8f16da8f76c3f922c071c238d51a568f2d4705474cd1e178a1e251d2587a3a5a8f3ddb1a5d4d51e7bb6237a92a3c26c4151e0985112d4c51e141a3f8690a3c7f245b693e479b238b1ec688d3647842488a14508e2a47860083424161238471623c7ec43c81344785478261464f5384786788ceea508f09fb04dd8e46c66a13f8784698a9ec10923a870fe688a14430e16fb04fd832ec13761f1704138cd44580239fa90c3c30041a120b090fd889aec3c813a87860088c1c58021f17064b832ec137616fb0f5d8ec1c560e0b090fd887904151e098515dd4ec1e1a122b07869688b6c3c9d2307846982a3c130a3ddb19038aeec580e0d090b7d827ec197609bb0f8b8209c73f633509903cc7ec49f620071603cd2ec104e1e6304dd8f16c13f628409003c300411a622850684879042df609fb0fd8832ec137626a50f8b8209c73f70bc906b68ff4263f70c010469834b45a4a1e410fd882c244d4a16fb1890835b4197615ed11ac493ee1802237b1142879043f620b09135285bec17920cbb1152823ec3de1237b86008d2ec2f8e0827065d826ec117608fb04c3879043de2170f133dc326417d2) (ReplayFast.packedGroup 6 0x355905a182c8ac02342613bf082f3c5c626fe184dd8261c6fb177e1bbb082cfc2ffe2e310fdc8283413761ebb04fd83424161264e126f087f242e526f20a6f0c300411a60b4905fd85fec100e0cbb0b5d82eec18f608470be38299c16ce09a70fc38329c113a5c611a5882f941a6a176d043994b8413820990a970c30042fb21fd90b6c85ce417820b390f2085a843de964e184699328416920bfb0603832ec3f7617c705b385a5c113a1f1d2e30829b475a177618600949845c6209bb0f5d827ec3c2e0d0905849a58499420c7105a48790469020bfb0578832ec16ce089d0f8e82934bd416961a8b082d24b8c225d4a8b0c234c17f60cbb0be38299c16ce089d0f8e9718469620be50bb685ecc1aa616cd0b0297a82a4c30a9d3d908234a84c3091735908a4c2b8c30a9d0469825943d8a7aa1183282d2417f617fb0ffd8301c197616bb04dd87eec2df61687053382d9c122e1e470b0b85a5c1a120b09044e87c74bb42176d3ed09ec84756d7da18bff8eadabb430c010469831c4149a1e411a4082a8411420af12f5085ffc2e661fb904f987ae45f062508af50c2a7411a6175306a987df4134616f30bc95ea86153a08d30fe49ac84b1424ca104dd8b8c43d4609a306a985ffa99430c010f5d827ec1a120b090bb888d02b1435721059f85ffc5c621fb90506826ec13f60d093790c7ca411e230a3131955c86153a08d336909ec863d4609a306a95ac861a2e171704dd87eec3ece1dfb0f8e87ca41a116d2186008b8c413761f7b04fd8261c3dce0b09053882f04fc41712186a982d4c117a0ae2a090c967c3fa57e21951082362bc430c01054e8234c13ba0ddd05ee8360c2f060add0519877fc3e5e0c450685832b4ed8277c1065d822ec17f60b490bf687c742ece1f670b5d826ec188e09fb068482c242ee21e4104e082f0417b177c18600831ec2ef616fb042382d9c122e0d090584822743e3a1f29183282d242ff61ffb0b5d826ec2c2e7ec105ec82f0414e21e411a408293415e241c18bc98354afd830c0104e0829c418da0990bb60c5b14e58217d9062385aec3df617672560cd604161172c18564837241612089d1e68827eab98357810f728359411ca44c10622877fa898308d3042287f3c155e173f0bff85e14a4827141042485c4416621e7b04bd82dec197616bb05dd82e1c3e4e1ea705738285c3e2e160706238239cc8820d2d06048f7242f920d35060e835b4888235b105c95c506bc821ff1180c8a0fc70522f48af20c820413761ebb0fbd827ec80820c0106988da943c820a71045087822a4831f2d1040826ec3d764c4114fb8a0fa988317110438859b4545164419eac8227288830a9d046985ccc17da3df704e182f0c6b2160418be085ed280831e7b05bd832ec17760bfb04738d5daaf030a9d046997604d5021ea304d185ffc1a160cad10408354c13760d16aec0c2a741bba0bdd0eff8342c195a208104dd87aec13f60d0905848926ca1021e7b05bd832ec17760bfb04738b454169166818536829342e6616f306a95aa0618020a9d04468ad7cd9021f690fe7832b47ca16c818600982043f02173f0685832b46d02239904dd87dec14e2508185648eb3ac1036d0105578342c195a36811d2c88e6413760be50f5d827ec1a12249b0b94879ec16f60cbb05dd82fec11ce33a4b680c3004dc022c010f8b8325c2d2e0cbb04dd87eec3cf61ebb0603834c4166236a50b8888802dc030c0104698befc109217490b888bc9416621e7b04bd835ec16f60cbb0b5d826ec1776087b05c387b1c3e4e1ea7057387c5c2c0e0c470b538779c130e0c27047382f9450fe08330f99835b42e3a17c9044e87db417e21fb10656834b43c820d0f0faf82ffc2bfe09b71fef859fc16a2327f041c87894113e28ff06df820344efd28ff854e82cd412860c75155785ef43fb1277f86df834d4162a357f0bca87a843e721ef49abfc5c243ea60dd5057585c2c2d96089b061d87e243fa61e7106098233264ff0a9d0b6c8229413b217d91667826f41079287f84698a2fc2e6616d911d24befe180208d316ef832b45a7e3f3f069882cc46d4a0891155f85ccc7d7e0be51e8f85f1a7d7f08d30454877cc16923f4f05fd4aafe3e2e1697065d87eec2f8e0c0705f2822a4169128bf84698d3bc5da23bee9f9fc234c3cf60b7b065d82eec17f61f1706138eddc16912d3f854e8234c3f8608331eef8c064507e1e7b065d82fec3e4e1ea70bf382d241a6a3db70bf687d4413ea2bb70b7a4a0fe18020d311b528b8a27fbf0c010efe823644a3e1f5905f4834c419421e409eefc2cd475bd2ddf9b4088e644baa09bb05a48bc9413f60bfb0684832ec3cf6249a9d6fc234c1b7e213105988d344409e1e7b05bd832ec17760bfb061382d2417ca17ed0f9288fa42e392b5f857282594733e1fcf068787d7c17fe15ff04db85f3c155e173f0f6285b1444be1dfd128f8d67c1661225f84698d67c16621e7b065d82fec3e2e0b490b9987f243fda3d9f11cf825bc3ea22dd517ea48e7e10722b6e9ecfc2ee456de096e9acfc2244493d259f852185c8a733f0c0106568da04473209bb0b6487dec653e0b3104e0829c2653f08d305bd8bf4417760a7317584927e11a6204f11e785ccc17da171d0bb68299c2cce0cbb0b5d82fec12f62a009e8fc32ec11760bfb11004947e18020a9d0f3d835ec197609bb045d82b9c130e1f59046c85fa417d2083d06cc87902683f212f05914907e193a1f5304518328c17fe0a5306058fca26fdf0c0b1c9985c8a77df3db705f28a014184e0d5105dd8973a6bdf3e490575497be2d760aba9cf7c2b8c1aa529ef846985c9415e616f3065c87c74752216469d77c234c3c4a1713107b48bbe193a080305fe82d7269df1f17064b85a5c197609bb0fdd879ec3d760c071d4d49dbe197616871bec4adbe18020a9d0469823441a621e7b05bd832ec177616470f9387a9c3e2e179706138239c5802226e9937c2d9c1139226f8b998d1bc122a35ae9a37c234c2e660bed0b9282f0c6b5e171d1efb82f943d72)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17490f4885b1412da086d0bc6826c42f920a070f038241c197609bb0fdd87c5c182e0b973854c5ccc19c629b0b054c7d4c11a60b0d1e6797304166224890f3d825ec19160cbb0b5d82a2c3e2e081704cb858ec3fa61e730b998338c3cda1ec50b39554a6193a0aeb0b7587bac2e16088b054582c2c2d960c3b0fc582c6c3d36094b056d8d5642e463cc10621828f444226a299e0c878c4c452522999fc87842c4531709066487d242f195c29864e9d6243f0647c905ae85e6c10b60c5b0b8582a2c1316164b05758272c3d166e89040088844106a0c9506c082c8461c547c98400832749b920a7d0f2a90224bb920d8121e4c325444220834aee4c2c2c91120c8aa6e4c2004193a1f532d24836fca1921fd5057585bac3dd640890b858222c15161743063e87d0c161616cb0f0d8226c1b360c3b058d8252c3fa608b30b598f0642c621e313a6483254541d74c9840085c243ffe3fc506c087c243e9209210f768983aa1931709064e9f624a4920c6111088ffcc16161f0b064582c8c2e16088b0545831f42f16164b05758326c13960dd51e0c858341a2a0aaf3b1885d243d22096d0fc48784418ea0a31055385a9c18521e29065d85aec119a1f170bb3859fc1a5a3ab6ad24c290c162a0dd52f0490222a4930b0d20248230cf612096f0f99879b4479e08d12f0485c741a620d150bf6879ec50520cbb0f8888c82809308010fa99022416460dd5046d832542e160b0b0b2d830ec49120d813384820842c424a890fe95f6266ab2163b05458322c44217589864e93a246ab20c3b0b1d85c2c15160aeb046d8322c10b6092305ae829f4dd1322110fea53a26193a1723046d85c2c1616179b05ae88844b9114a898f3985d0c77d20b7d069687f8c2cfd5c8984008a3a475521e551b1455226193a08430b1e828f4106a78092044522262e160a8b046d858ecae114089857587bac2e160a8b061d82b6cae133559059159c2614866bf12e605ec2611864df104b75ac264492341ea584c2d74425e21770bcd58c26193a1f530fe98cddc2e16179b190782d743ca638711e605e426193a0c3b0b1d85c2c151608db05ed8216c5d121722af04c32743ea60a7d0ba18375467b21fd2a304c2d7448e20aeaad04c32743ea6740905ae87e6c10b6088b05458376c2c7609132ff85d026193a0843051e896a418a578098fa982bac13d6170b0b45830ec10761fd304b98314abfe3348906295bfc6193a1f530b4e8210c147a09550fe98278c18a56bf18586836fa97e3080105918236c2e160b0b050d8360418420974a6f8c243456dd75f1864e820d453721fd4a2f8c2004106a61f1056089b642f3571f185ae947c62e861fd2b0f8c2004193a08350fea8d10415820b5d0f18829f48de30b4b1f5482c8ab5e35d71063090bc42e1616cb1e0c933c285e30aeb046d8cddc6882341ea678c32743ea6179b27b8820d43dd609eb054585a2c15b6083b05918594c3ca60973063e8c83a9ee30801064e8e2a415820b5d0f188252c16960a8b04c587bac3db61fd5053e82c8abae30c9d0fa98b02c7fe61e530b9182c8c11660a3d10975a5c617b61fdb0b8582a2c2f360c3b056d979c6bda20b22b738c32743ea64c710fe98304cc4e27a7185ae87e6c1116162b0435949c63e320c04b138c310c2e2a17231d549b1c618c23ff2a638c32741876163b0b8582a2c11b6085b1a985a1c618020d090b5485bec15a233e0a038c342413f609bb1a1b5bec62fda0b1ca7d8c30042fe61f6517328b0043e2e0897064b82a5c197616bb04dd82eec2df60a0704238589c154e0cfb0f238269c3d761f8706538790483621f2d043882c2283636eb10b0e82874ad616eb186848d20415e24410ab58cfa441a5a167f1ac985c8c16461f8305a18816c1a6a16d104fa5f2c618020c9d3b1885fcc1a161ee50fe78343c3ebe0bff059f857fc136e17cf055785cfc2ffe2c010fdc828343e2e0c970b4b832ec13761fbb0bbd85bec2d0e1ebb0f738301c16921fc91065932841a120b0926a8823c414e225711284859fc12820bc11e4e8d64c40262ce33718c2d742e860b22bb18d0144195a0d2d0f9687f3c1a1e1f5f05ff82cfc2bfe09b70be782abc2e7e17ff0b3f87ee4141a1f85396883074d7a21dfd33e882d2417f61ffb065d826ec2df6168723e887aec9aa21608b3e8c7f24614547d1860085dec2d0e7150b5e8c32743ea608d31e4e8b94c6b2635590b9182c8c3f060bed0bf682d2417f60c07065d87eec3fce1e970b4b85ccc3e661ec5236857b46193a1f53066187d0c3fa63cc105ae51b462ce61fd30ba182d74187a0ce2b968c234c90a20b4905fd85fec3ff60c07065d85aec13761fbb0bbd85bec2d0e0b67067d8791c2c2e1f970f5d85a5c2e3a59510b0493544793a2e531ac9894246ab2172305919d144168617330b9282fcc88221e0513a75354618021dfd046c995463eb20be93ca8c2a843c8159518600985443bfa7151846c82f0414e16151864e87d4c11a63c9d17298d64c4a1235590b9182c8c168674510b99879cc2e4a1fd305f98f30416ba1fbd05c9832644e9d7451864e87d4c3e661e6d0fe9836fc2e862e80a428c7f24614625090592898ca80a30a9d046996c44195e170f055785cbc3c5e08af063b82d5c145e1fb90622909845c6209bb04fd8785c1a1256910f8e82d9c2ece0cbb0b5d82fec2d8e0b4912ea87dc411e20dc5041987ecc1aa617530fbe85e4aad2308d30f9482d2417f60c07065d87eec158e17c705b385a5c113a3f990efe895c4105e70910ef9878942e6617b306a985b34bd417091846982f9414e60dc4a048d328416920bfb0603832ec3f760b670b4b82274a8221f1cad88c3004153a64110f0a824541a7e1f810b9f8311484c22e3104dd87dec13f60d0905849c84416921f29059487c7452b20b66a088c26ac13f17e11864e8258418c22211058585c2c105609ab0575827e41baa0b3d0af45c84617f60c07065d87eec16ce1697044e87c7414e25411b3408234ac8231f853008510462cfe1ef117298d64c70b6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x98caea2c7d4c116608530fe98330c2ee6174d0b7b8c44413da0d2d0b78837544bd24145858a9f9162c1a0cf6af22c7d4c110a66453b22dab6419a65084b322c7d4cd612237704598794c2fb6088b06d582be42ced4245864e85c8c11b6170b0bcd82d74c30a644584c2859da888b1f530fff9de1410c608530fe987d342e860b7d067985c6415da0a5104ba5de166f165785b77485bdacf0b1f5330c29ab6419a650851c548a024a70b1f5305ed87f6c107669710b8582a2c2d1608eb044d82b6c13d60b2306ea926162ee609730ba682552c30b0c9d0fa985a74d6120cd31bf79da16116616b30f2985f6cf50b088b058d82632d50b0c9d3e8287b5c3cbe08df060590c14990a169d3042532163ea66ad906699421465d20c9d2a44828f43ca6697133dc5421696120c9cb042c7d4c860a3d4935848334c66ee170b0b658dfbc11661e53041d85a2c13d63c191108917c4bae1430584c285dbafa0b08010b8483274f8f20ae10b7087b8413c20b370b9b82adc14020d01064487a24136e0c0b36fc85a74d40a1723056d82a2c3fb649f918389ac22d40b6205260c9e8648de20c30b102c25843cc249f9064e87d4cd6120cd30521822cc66ee1fd70f2985c2c3fb61f4b0fd585e6c18760a8b04a582b6c2c1a0a3105918f7842d4a167d063e897cc186e0b7104f6834b4180a25e90b788335adbf30c9d30fc9c7e416ba179b0b858236c1646787924fcc261411ad71f9aa4482254755161f9864e913e470721723046d82b6c2e160a8b04758286c2f361eeb0fed82d74c5f20865051858be63ea638a9356c8594c1baa097304f1835cc1aea0954a27cc327412c21e6127bc82d742f36170b0b258236c14620b2304329e1e29ef30c9d0b1e8210c147a6e792cbc828c410ca6ad90f298ae2417b61fdb041d85c2c1516168b047582b6c13d60dd512f982552b2f3164b04a585c2c151608eb061d87bac3fb66ff106ea5b9e63ea669711ced8314c3ca608650b42828c4e812164b0661835cc2e160a1b06ba5f1e6e6b20c3f0b9f8302c8e7251b932dc99ee48571787999bb884bab0f30801064e82c2c3e160c8b0f458838c2e16088b05458262c3c420bdb36dc59ee6193a221105d0831843e160c8b0f458838c5816088b05458262cdb730ceb0b1d8316cdfe20b5cb2dcd9864193a17231d548236c2e16179b1fd8546e6193a169d375c91864f7525c88b75cd0ae4d73208eebb5cc32743ea60b0b0645977242e160a8b063e85d0c17b6163b2ff850ae6f7521723046d8336c15b6170b044582a2c2d9617cb0ef58786c1b36179b0b2d830ec2e76081b058d87a6c14b60b3b0f7587f6c81d14739b4b89b8e43e86085520449772416461fd5046d8336cd932170b044585b2c2f961deb0f0d8366c2f36165b061d85cec10360b1b0f4d8296c167640e8b71cdcb64cfb220e3381c85c8c11b60cdb056d85c2c11160a8b0b6585f2c3bd61e1b06cd85e6c2cb60c3b0b9d8206c16361e9b052d82cec3dd640e8b81cd1b64c0715039852187f4ac073408905919b5641baa08db0b9a85c2c3bd61e34b3ecc2004193a0ad5062a87e548db240892ee482c8c1b0208db066d82d042e16088b0b6585f2c3bd61e1b06cd85e6c2cb60c3b0b9d8206c16361e9b052d82cec2e1a0b5d2074828f41b1946d986619ab64130a08eeb56cde424c6114ad98b1d87f4ae5b340d906619b3643f2a64d9386c9eea2d9b30c9d147487f54a9124608b26cc200418aa1f9506c09c364192a3aa8b86cd68249832168531845036610020c9d204497724164608350fea8236c18aa170b06c085e6c152a0b5cb9acd5564659e09eeb1acc200478323ff30560878c2dab3080106ea87d0497e155598400832743ea6088d30348302c9dd266192fcc830ec2c76170b054582bac1a361e5b046d82f6c1916091b042d82c8cb0b20b5d3c84858f4147a168506ea8314c3c4247a904b983604e8120b411bc556166193a1f530b4e829f418fa0c530459969242c855f99a84c832743ea65b99063e85d0c3fa608b3288c56e66bb922210b5ccc20042e120c9d0fa982614d61233771ea488ddc19a608b30b858d89472661e530b6585aac3f560b230bed820ec14fa167d063e8222c2d160c2b06d5827ac1baa1f4106c0857a414422f1b1707835e41b620c050fe287e22d9330801042a87d0c81120b2306ea8236c3e82170b25f8877ac68215099840083274ca3240892ee482c8c11b60cdb056d85c2c11160a8b0f0d85e6c16361fdb05ae858f4147a0dd50629878848f520d8105a083632ca330c9d0fa99786410860a3d0fe9825cca2330c5305ed85c2c16162210af0cc327416ba0c5b04c587a2c44216619aa449186698324818bd0cc32743ea60a7d063e85d0c3faa1fd304f5822cc2d16083b0629530661876163b0b8582a2c15d608db042d9a066ebe20b22a40cc32743ea647e90fea82bac13d640890b8585a2c2f36083b31b482d728fd30801064e90fa43caa0a7d2044977246c520834a1f4c2004193a0b5d0bcd8316c2e16098b0b2582bac11b60bdb0f45820d416460c9506c082c845c1608650b185bba62c1a3de8a774c3274f7521723046d8336c15b6170b044582a2c2d9617cb0ef58786c1b36179b0b2d830ec2e76081b058d87a6c14b60b3b0f7587f6c81d208352e448fec281d30801064e87d4c9cd20dd5058a83254112a1e3506c082d7418420a210b109b5a4c6d31743063e87f4c10c60c52b6b4c5c243ea61fff05be92fc43dc61de30fe98dfbc19da0863043282a94134a0db3069487eb43f114e69840085c24193a1f530fff82b543c420d8106a082d042e82262905ae829f410aa0a550f3e824d42e1a165304da87a346c1e0aa5043687f4c3e1227f6b034c7f3c3bfe17ff2e14830f4112a5529041a936a4a75147a98f2685c32f7530b0b064585c2c151608db36d454ea644220c6106458ffcc15166da9996285c8a9b530c9d0fa98234c3ffe1f8304218310c147a0dbf0557982a444221e6105858322c2e160a8b068d85a6c2c761fd30f3985834f962) (ReplayFast.packedGroup 6 0x68f5227ac7ffcf1eb78552c7ac26143ddd68f5864e831f43cfa40893a9a583d63ee20cf1201a5fdd6190a17eeafbac5a14eaa96f758ff4879029eeb08d30ffd8209c192e7d750b995edd610025f55141287a143c620a590660877a286eb0bc11ddb5f5d63ee20d2505a485b2417c97575846a9aa12aaeb1f930fa9908d4e16a5ed5343a87f4a92eb0c01055085dc416921ec90b64999d4137609870f738a8843eb1667584698209c3ece0c9705f28ab441639727584008327418fa1e7d2044837543e821fd4a63ac32ec15ce2a20aa3acd89445f16475840085984106a16c10f2c5a1d6bf6a0bfb0ffd832ec137609173fdaddad4e0a95fb5840085c24193a1f533a5a82b842dc20a0138da82d742f36170b0b25820ac135608db1bc8828c42e46096105d282194116615e9275a9a6d6136209f9046b5c6d63f7a0a13289a994d4186e5eb58584940d41a114eb5a95a82c22ed6b090305a955ad61aa666b5863882b8a8d6b0c0105a487bc43f620cfb12f787902a56b16fb0efd832ec3f760ae70b8b8b042996b221122f85d2d6193a78b505ae8f274dea978b5864e831f43cfa408937445c2d618020c9d3b1a87ef418fa1e7d382a82c8c811209bb0ffd944d4ca6a0b09068490cd43c820cf1066b9ba22866b09410fd882d243ee20cd71ff95d4d63ffe09373744594d6153a16fb0efd832ec3f760ae70b8b90152a26b0a9d045d85eec19761fbb048b8279c80a97635864e87d4c16ba179b0fcd85c2c111608db06ed82c8c12e61e12a11ac32743d165dc904c5831f47c0974358fb89b352a86b0c9d0fa997b5414261fd305ae8290ce06b22190bcd540d618020af13e6a500d6d9aa1e40bfeac234c16120d09063887ec4169217290f9482f94163a6bd5853985db297ab0c9d061d858ec2e160a8b046d8216c7c160b22a6eac5c243ea608d30fe98f0643e661eb30b9987994178a1fc505f987e243fda2944af6ac304c10266f54a76ac5f141a7176d5860087c5c192e1697065d826ec3f7616fb0f5d8301c16120d093e6ac790411e26cd58fd882d2299ab0c01048b82c5c2e2e0cbb05dd87eec11760ae706c3877ec3c827e2105e082c22beab28250b2c5bd56193a1f5305ae9f5542f36097310bb5ed562e1208c516808258c3bf21fc5057c836c43f117d55864e82d742c2621a90fcd5d55617c67854aaaac7e442f221ec2a2aac22ec3d760cbb04dd85bec3ff60b090684821c411e20b48af2ac200418c21fd5041a859d415820c30a32ac20042e121fff0f98822c419620ab106c485edc13ee1df70ffb8583c2c020b01044485a24af297855bb2287d4ab0ab1de304f19ab6290ab0af10f205c156153a1ee7068b90156107a7f9585a9822f41aa56f95841e832ec15cd779584f696f92af2b0c9d0fa982354cc4a0d0f06859145416ba179b0fcd8216c2e16088b05458592c15d60d1b046d8312c10d60c9b05cd87cec2c761723059182114ce2a65150fa99b25410ca0aa5271287d4c2ee634c1066193c542e9a1e51067b8c4441baa0cb510075b2563ea67f15052187f4c45520c770f3987dcc2ee60a770ffc85d343cee58650b7b5fc563ea60cf7271293c563ea617730ba698f92ce2b1f53049685bdca62a1fd304b985dcc2e995315bb1287d4ac62b0a9d04c387b9c1a2e70e51510820f411260b52b28ac25cc9c4945158fde82114193a4f650b918236c19b60adb0b858222c15161fab0ef58286c11360d9b058d87a6c13b61eeb3a0a829f418fa0dd50fa685bdc125a09ed20a296f92e82b0cad35f29e054dec944158ffc879daf02b0c9d0bca835f43cfa0a550b7b827b49fca1e772ff2c2814154a0804a7f2c324c2de257e58be6834248fcb1fa73df2c32ec2df55be599fb96792d7cb0cf70f1a9779414aa63e58b7b85834536e59e4aef2c7ffcc3ca160d14db967942dee0b4d3f3287bb2b3cb09ed12f482bc411e231fb05a4587963ea61fff0f3a825d414a20d91053b9f3943cee42e50b768334c102608f328b287fe4190a0b62a172c284c3e997ce58f1283264750209bb0bc38251c104e08b905f282b642d8a250111785c396153a7e21151082ef42ea57f658f3082ea42be16f65858a837529ecb1f533e5294194164608db0b8585cac1956089b06cd830ec2e761fd30f399f9942dee092d32b25d5961b0e0bbb058b595963ffe61650f3b8209410260cf3053a82bb2a2cb1fff1dfb58596dcca7e4516f45f99614aa1fe30fa65b99618ee0cd92e32969242f2a0a5520e285bdc19e609ed064985bc4178a17cd1f148e3dab8cb0c9d0fa9825f43fc60b730b1c85bdc14ee58658b78878941a1232b11c7b54196193a0a9d0fa982d0c3e8608c30ba1829f42cfa0c7d2f04829dc3fa60c3b051d85c2c1116164b0625821ac19361e510fa685bdc13da092d2352820143cee1e25064985bc41a1216fb0efd832ec3f760ae71efb85c5c107a176306a951a9610ca0aa50502879dc2de225e90b06833dc196a0a30be52c7d4c3e660a430b59822cc19ee58a505919ea1419b558a585a18230c14ee160d06008234c13e20cad2e609d8c41092096d11428cd444d4a089d04dd87ec416ce09fb0f20832ec1a1216d10b2387a9c3e2e385b0b508ab442be945258fa982f6c2fb61fdb0b858222c15160c3b058d82b6c164617432712c7f4cec4b16b3045982632cc4b1f53212297914b18a72253b429ac22e44b1f53043282a942d0a0d850f3b95f1417b617db0fed9a5c42e16088b05458212c18761f8b04a582b6c164608c30ba1879443fa63b2b051855f163ea652c504598214cbd8a1fd30ba182c8c11b60cdb0b858222c14561deb050d8226c1b36179b0b2d85cec16360cf320e29692419ee1e352222507163ffe0a5515fb57b16193a0c3b051d85c2c111608db064d82c8c14fa5a490fa695e1419ed52c5864e87d4c18a60c7d0f7182c8c11b60cdb0b858222c18760b1b21a256316193a1f5305ae85e6c3f36085b0b858222c15160aeb068d8236c17b60c9b0b1d82c8cf0f216850f3b9751418a6097321a2c7f4c2d66))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x39af0b85884bc3f063168b41ec2a7411a60c35051a97b74197a0b95056c96f742db14fdd868787d7c17fe17cf059f82834d7b95bdd8b929c2a2d7bb1fb93aba52f76ebba2e3104dd8261c6fb24ddd12ea92974eae94dddb0ae9d5d2ebbb08492d2e9e57460ca0be52a6e82c243d92335104dd8261c6fb250dd3aba57b76153a0c35051a832f4107a24910bbe92b72f5bb6b093c2a56b763de20d08b56ecf06499694add8600833c415420ab9045250b76180208bb047d8790419e25c9d04525537611a616fb04fd8c484197609bb0ef987c5c68ad50dd860082a7411a60b09068487ec43d9208710f208227466a20cf105b3826ec19760afb060b8345ce0aa0bfb0b2387b1c16a6769d0bbe97274106608a4bcaec209c144e09bb0fdd827ec19ce4ac0b0aec3004b4ba2e312130826ec3ef609fb39ce82c24170240910538569762d920bc913525297611a60b4917189098417f634b104dd8354c197609fb053382d9c1612089d0bd9829342ed9485da3ce826ecccea1ec90b3682c243df61dfb0b5d87eec102e17171cf751e7613f60c17068b82c24b5da0d52b9cec3004153a08d30f5d827ec182e0d17382a8790416120d530bae87ecccd69599d8fc48f06418a20a30b8cec209c3ece0be5055482c72fd3b176d058e57a7611a60827064b8eddaed3b0a9d3d4e8354c2eba0ae2bd4edc154ca6a09bb058487b24cce9529d859190224bb9243c91ff95727618020b090684940d48d6a789d045082ae2f13b0c01055087bc2d13b0b2306798e56411b5509d854e87d4c11a61fff0b7187e1497aa7c6d04ee82f74126617370fae830cc11fe4235207682c7cbeea5ed50eff87f4c195a0d0b32f69f874abd9451d868485bec19760bfb05d387e9c16921f0d0ef682f32fc3b7fed04dd87fec3ece481d05a49c0741a1216fb0f7d877ec197616bb0fdd87e9c102e171706a982b8cf03a087f2a1a85afc18da6fb0bc0ec77b4179a1f8d058e520762d8a1f2eb80ec327411e2087f050988a72ffdb0c010f5d827ec182e0d170584834241aa666b50b6482b8c3c824ca1057882d2410fe0bfb2a1a832ec2d7e0b671ea0557b6d5da0be4b2f6c30042f8e1fc70413832ec2d7609bb045d82fec102e09fb068b82c241a120d53335a879042ee20b492d76c21c415c56aed864e82f14e9da0b5d0bcd8216c2e160a8b05b58272ca1d974ed864e831f4164608db0b6d85c2c2d1616cb0fb5943b62bde3c191680503b6193a15f939369d9b43f260d0b3b1a831f412fa0b23046d85c2c2d960cab20b6826ec3ff6082724b682f94178a09250f1282d2414de1749069c821446d41496d84b2964b42de23593043f505b613f60c17068b8d204ad6a0b08bb36c77fceaea1f6535368778cf25a087eb536de15494db09850af75c9b6195a1dff27748884490317c6da9a687d9415ca68cd32365d1b616124a2d0684591b611a61fff2dd685ab43d5a1e7f25868342c2efe5f750f0f91eb43bc60bbf0b78834248fca0bcca3d6de154130a16eeadd6c3004153a1fff3cd687da419d21f4f06858b0043f9e08972fba85aec131e08c706825e6b6193a1f532e1690cb41a16160b160087c5c112e0c970b4b832ec2d7609bb0fdd85bec118e16170f5d82d1c180e0b090684826c4a06a4a2d3596859fc113e09b72f6a8284c3fa60b5d0bcd8216c2e160a8b04d582dac11b609cb0b91822cc3d6617ef064282be43bf25b2d9e0c87992d65b5f7529968778c2c3d532dbc2a82614d999432d8fff984b42dfe5f75048f9e3d43ffe1de30bdf9e4b62de2592d868485bec19760d470fa389ea2c25b08d30f058282c2e661f17064b832ec137616fb0b4387aec3dce722d0684528b6e86a3480b916c7ffc165e622d86009f88454426550ae16c32743ffe482d3216824dc8119642d864e8342c1a5a09b73786859fa905b0c9d0fc997dd48b9a0c7d0f3e8778c3dc60b232044997342c162c0106968225c192e0c370b0f85aec13761fd527748231c2c2e1ebb05a39ae64999965cd8fff96c328b9b0c9d0fa987ffc16ba78550bcd87e6c130a170b04458236c1bb60b2304b98244c2c9a1eef0b058b004112e0c970b5d826ec118e16170f5d82d1cd99b0d6f2666c300416f20c2f1fbb8e2343d322e650f205a336153a08d30fff82e8c15fe0d0b0bff97dd43e3e474d0696829fcf41a0beea3a6d09343bc60a7f0b788342470320b04a9a6c3274153a1f53046987ffcf11a1fdd06d1858cc156e0aff211a9ac34d71a5c4d05ae85e6c2e1608db0b9182c8c12e61fd30521826fc1a1a424d0bff949841a2e426104dd825b43ece089ca126de154130a0beeae26d8134a4c217ff2fba8778c3e3e0a7f0b78834242df60cbb0fd3827b41799604d86008245c2e2e0cbb0fdd822ec17f61dfb058483424a06a618d053f5ae3618027c790fc994984122e0b170b8b832ec17761fbb045d82fec1b0e1dfb05848342413625035053f9fa34c31b0a13307a87c7afd1b0c01064e87d4c16ba76350bcd97b542e161fd30415826ac15d608db0b91822cc3d66547505f78321413f20ae90af48356412827950bc46db434961a0c9d0fff9ac34126e4f0d2046c5bfc165a17bf3786d37d445394f0d864e87ffc89ea0c7d0f7182c8cb61b58f51c995ac36195a7574a586c7ffc3cfe0d2d065682efc2efe7a0d0b775b43611a61fff250682ab42d5a0b4f0f3f82c743ece09bb04fd8345c1a125a0d0f0f85bc4177e16ef3d0685dfcec6a1fbd382a5e836130a5854ad06d7dd4ff6a177ea506c3004153a1f532e7a87da419d21e570420917d4131e5f752f6a87f4c3e66600d0684857ec17760d871bec58036193a08d326fa82d74deaa179b0b2685c2c11b60b2305a18df642d0e0cbb047d87c5c2f2e1ef10b9985ca43e520bf2a6fac327418fa72751ff982c8a8beb1f530469857e485ea16f104a794bd4ec6a1fe30fe987ccc8dea0d05069295bd62e66276f0f8b51bd63e8e0cc7065d826ec2df64f75058454bd6b0aa09850b4750bd61a1238190b82573d63ffe55753aba85bfc846a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6693bcae82f94a9ba0b090f648cd441376529384c387b9ccb4542938fff87dfc19fe09370efb85d3c10be0bdf0fdc9024cb1270be53449c5f1c104e0cbb04dd82b9cab45409385e299c4afe2708bb0bdd832ec3f7616872b89c279cb8456713860087ffc8c4609b10fd887b2410e21eef2b7182b9c2dce1ee704f3832ec2d7609bb0fdd85bec3fce09170f4b8791c138e09a704b38585c3ff61787045385eec1a121e410b3885a84a06a0821067885efc123e0c85050682a7411a678130bae9504c3de67f94aa09dac8c2f26176324515e04e153a08d32bf185b8c3de61793359182074114a1fbd057e87ccc10726662abf1c5c24193a1f53046987ffc1aa617a30571820cc3e6608a5041c82164793a529d172987f4c182617430bb990e8cdce20b5d054582254c3c709cb0fe58266c3f123c19043691e8c1a5156e3846982834b64608330f999268c3f7a7f6315108300416a60917058b85c5c19760bbb0fdd822ec11f60bfb06c3877ec3c820d090678940d4f13a1f58bfb1c3004153a1fff0b718224c3e261efd057e8247c2f7e0c8526b18790411760abb065d85aec2df60cfb2d6e5358e104255a304dd85e1c128e0dc704538369c1ace0d97045282074107266632f31c3424dcc715fb0efd82eec3f764222b331c30042ce208a1256e82b64c4c629b1069a9108ac4c717090fa987ffc2f46085921d182a2c13961fcb04cd8356c15b6163b0fc48f0642e461fd30476834a43bea0d35059a821b42c86089523d1c5e341a360b1b0b858222c16163fc50b759ab7287471e2b0635949c2bb47170904a58272cb33975a3a2d187d4aab47098732d1c345cb84545a386459772415160cc3256c5268e153a083d0bb19228c85462d110b398cb643d2e099706cb832ec2d7609bb05fd8285c3df634812951c3424a06a1792a151c3004122e1717065d87eec11760a170efd879041a120af1067885e4a91470c010fff9c154ca6a513504dd834243c820d970578859cc2f7e1f831ac985c8ab64775233591c2a7411a61733229187c5c192e175d065d826ec3fce35d4ba91c7ffc2e4a65239738821ba8a470c01046985ccc3e2e0897064b832ec2d7609bb0b7d8585c3d763481382a8342490aa1792a311c2c24f44716fb0afd877ec19760bbb0fdd82b9c84470d870b8b9708e153a2a21387282d4c3eb209fd041e5108e153a1f13057e820743be948238fff9e00c161216fb0f7d827ec197616bb04dd822ec170e1f170b038311c132e082705f282f14f3864dc304c287bbca9ba0bf53ae15370e2f9e5042bae1c26143bde27eb0fb79f1f2f3870801064e87ffcf5861e6904b4835a416d2165705db8363c2e9e08cf0f6787804556e17cebd61d410c99860a0d0fff9b30ae5870a9d046987f0c2fb209d904398ba92d98773030f775330ea9ba0bf50fdc82004193a40c30ff282054182a0c9f0fef858fc970540c3864e87d4cf28608a30b5182f4c196e0a0f05698907c3ca61f8305ed85f6c3fb6170b044582a2c161616cb0f358252c115e5a8305629b00af28769433f215650ed0321722b4a1c5b5c12ee0a5f28418794c3cc60b6ebf21dc20c193a08d32321835b42e661e7335815190e193a17c9333a820443e667add0b4e8e2a4d5b226f70b85877acc886160d067b9d5d2c88708010b848310ca30609e1049a9a5c4501150438fff8343c3ebe0bff0b7f82cfca9ba0bf535ee55e0e153a1fc306b683724c9062ea504ec52e0e11a67e83066f9560c1ada17330f398dfbc3f0664830f175560e2f92667504089460c3f0616730bd18b5543ca551838b91826d465520cdabf41c25b42f92667506ea836d43e6639af204485e8cf0115a83840083004c90617c90408832443c8208211e0c836043c620b410ba08f16ac90708d306b6837242e6617d90b9285b62e10717f73aba5420e17b61fdb041d85c2c1516168b058585e6c15b609eb0b9182c8cb60722113af85ac0ed5b2169d3fde5cc0e3ffe1f7f067f877dc10be0bdf0fdc8327411a61fff210182f6c3fb6170b054585e6c15b6172305919680c2d3a0c43356c832fc165e1e730f4885ccc16da17c8ad01c234c3ffe7add1d7087ccc5da2086ea101c794c2ca61663284e5b00e17b61fdb0b8582a2c2d96176b2d965e00e3ffe09b10fd887b2410e20ac9387e87dfc19fe09370efb85d3c10be0bdf0b7f87bbc130a1e630f2982f6c2fb61fdb041d85c2c11160a8b0b4582c2c2f360c3b0615836ac16361e9b056d827ac141a0c9d0fff90bf42d3a66fd0b918e2a479820c4312fc59bf610020c9d06d2827e4167a09e91304837543c420d80a17ec2004193a0b5d2c7e85ee41b4a09f90af485d042d820834ac7ec5c8c16466b993d0c5c3f610020c9d27ee9a9f48cfa09852f3e9adf4c4fa1fe5050a91df63cc61e531dd883632d6fb0c9d0fa987ffc11460aa30b5182b4c3ca617db0fed8222c15160dab058d87a6c15b60af906c6826341b4a086d0f9a822d42e455e7d8f318794c3fb60a8b056d87ee473d1467d8ef7827bc3ede627cb53ec2004193a1e6905b48951ac4fb0a0d3a3e509f615d20d58be3ec7e94130a0b6f0b3b9d5d2e8fb0a7530de87834a0fa1fa504c282dbc2cee707d846b9f1e2a0fb47bd2fde87ee4ff7b46553aba57ef62e121f530b228251416de1e6315e751ef6193a169d040085c243f7238a936de822c415620b89058099e12db7b17090fa99f414128a16d705b78c03c5d3a260904f48e3046bde2210b0dec3004153a08d33cae8c194113a33513bca82f943c820b670bb3826eca9ba0cbb0b5d82bec3c4e17270f738305c3c2e3481068482e1c2c8e1ec70f9387a9c3e2e0c470b538265cf13a08a10b509a0f4fa7a753d061e820f419c62491045285ccc1b860ab90f7a82b6453620d34be9ec7e942d0a64450ff79aa12ea7b793d0b6b825dc5d3a0b9ebc9ec2a743f724a3d232a85d74fc7a0b93056c92f72fc7b0a9d1cc88234c2db217390b9287bd42e660d3511848790c18e94a3d864e82a7411a6083d067187ef449220b5d0b9985e6c3e66) (ReplayFast.packedGroup 6 0x57e4b135c2aec1b7645550b5d82eec10ce17a7146c551ae153a737327d582d4c1aa608bd3b5a820f2e0d70c01048b85c5c19761fbb045d877ec43014fab854e87c4c85466dab041e51eae15ce1ee704f3832ec13761fbb0b7d87fec2f765eb4bed5c7ffcbb57082d0bdf5b6ae2ec66f9306a95d6ae11a609fb329a826ec3de62030acd5c7b248c4569ab854e8234c3de61df3329a82d4c11fa17ccaf55d9a4c17ea7ccb2d555daaea7967ecb3765900ac4ae24dcaad55c234c8ca65b4b06009cdcc1ada742b3d7987ee4f5964ecb29e59fb2cdd96402b3455820b43c9d68ab860082a74f05625710fde9372c107a63cb057385b9c3dce160d0410833c415420cbb0b5d826eccb9647cb0b7d85a1c16ce16170fcb87fec192e7bcb064282c24163a179304d885dd484fa080135158360444220a110f8a87b041b160b8b0b858222c2d961e4b37395a8ae16160c8b3dd4977242e160a8b0ba182dac1396163b26ea5d0ae153a0d0927399be542df5782b853a85834a7967ecb32e59bb2cff96402b8416830daff9725713be59372c104263cabbe5d9f2c442275cab3e5ce914193947cb84168587af797082d057756f2e18021e41266a9fc4ae7977af3060054f2e105a0c7eb1e5c30043c824d73045d878946eed4dcb841685ebaeb97080122e583602cb97082d0f9f5172e608a0a1118a2830c413523c190f2887b2c8397088b06255fb2e105a0b9eaf65cf6c42e456ecb841687efa9d97082d0b6f5db2e1002282506c085ba43cb17acb841685bdab5974823214987ee4859572cbbcc98344ced6962cbb116834228597774b3e65c7ec48c455ccb854e8234c106679930689877cc2be61725333a82d4c12da08fd069a8243413a21df4bfa5c2a74114a0ab904fe8b042ee9708d3334982fd48ca6734b2da5c20ccf3260d13242e5cd2ea3661fbd2739859c4d0e60801212582a04166e0cb7068082164b295794b8b0687f5ab29708d3048190ecc177615fb040382f1c184e0b17054b82c2417ca7f1305a985ccc178a5035044987ccc114a08390b06980ca84970c9d0fa990e2c19460aa30b518aa44120643b305dd857ec100e0c27058b82c2417ca7f1305a987b24178a50350449877bc163a0c7f0b8f87db4190a1ff90ba6829ac13160a9aa1c5c3004db160cf12bb95b62e18021709064e87d4ce6e61f3306b69dc2c14ba17d30bfb87a7473d20d1f04f78236c19b60adb0f6d832142e16088b05458262c161616cb0615834ac16961f890fe29fc2c120643b305dd82f1c184e0b1705f29fc4c16a608a50f2085b8c1072082121d15fc2e78327b751412858644f09770b840085c24a8161e810f98832c415620b890580919542cee1e7706429382c3dd2510b16a8826ec1b2e160d1cd7833dc3f06171504b08eaa2a21717a30b7c85eac112a098b0f8d836329c17090321d982eec2bf6080705e38309c162e0b0905f29fc4c178a08a5281a820e42dee160d28a9833daa81717090fa992fcc2c8a1e4504a287fbc16de0c85048190ecc177615fb058b82c249de60b5304d885e8c2dc60af9289987fe297e70801060083274dde61fe5040a82854103e657305788790411760cbb0b7d8245c1baa0b09277985bac136217a3044582c6c1b196ef3842c9dbca9de72951054e5dbce18020a750b0694bccf5e70af104f687904163a3a91045d54bce9ae60821048190ecce9e60bbb05e28a162e9e72a91048190ecc163a0bbb0fb6857ec178e0c27058b82c2417ca175304d8822942f4608393b6955dce3c826773845d85eec19761fbb0b438245cae25737384699ac8c2e6608710f8b9ef9416116d7386b68c3629ae70c010f208c4a43de165738400832743fca081538b985b7a92e7170b068d5c5ce3ea60dd51abf82bac811217731ad45b9ce78321e30a739c300411a60d090b7d827ec197609bb045d821ec3d8e1f17041387d9c3c82173305f2835b4163a17550fba87a8443320b9904525a1ce10020c9d0f34825a416d26fb30b389e88c1a116fb3848190ecc177615fb061382c5c16120d0905f282d4c136216053ad987a3a87670c0106dd8361c3c820d990fac5d6ce162e0b530ba985b8c2f460a8f2ff283214b8661faaa8d9c200418020c9d054e8234c107a4523057385b9c3dce09e70f99835b4197616bb04dd87eec2df608470be382d9c122e1e4704e38585c3ff617870bdd82c241a120be5058e940d43c8209b10564859c411420cf105e287db4bd4217750410822942f460bb3053a8583495ba0839056c87f6410b20ae93319984cc12d20b690f4782a3c190a16f905fc944ce476209aab099c2004193a73d3361987f94102a0dd70bbb9374acc670c9d0fa98328c154616a30b8f877bc18fe174d06428226cb8673f1b0b7c5b0ce2e120c9d301998f4c171246550b3b833dc3cee16f70b4e83214a2a56033840085c2415c209e10bc487f5c19ae08d7061b83214162a515328c182954b49173d3864e82974449563d3840083274cba61fe5040a9374e193e081f1abf85b7acba717090fa99db4c2c8a094505b787be413560dab0b858222c161616eb11088e7e2eda70c9d3d69833bc91a60aeebd69c3274a5a60c85050f9234c2c3d52d3864e9e34c3e7e6271294e82c54bc120b5d188885e6c71d20dd4bc69c3274c1a60a1f2469cf274a6a6627105ae5834e3ea67d5305099dd4c3fa61743344e5dd4e193a0c3b051d85c2c111608db064d82c8c14fa08cca9a9c7d4ca53a2e5328f85f54e2e120c9d0fa987ffca2a63c9d172982d743fa60895060990e8c151661e2a8a9c32743ea64c710fe98304c87460a8b056d85c8c18867a70a329c2a742eba7993229185d8c1ada5d9305f29be4c1aa66535382a8245c1a1209bb065d87fec2f0e094706e387d9c1b2e0b1d1cd785dd43c860ad9216e5be4e85462d110b398cb643d2e099706cb832ec2d7609bb05fd8285c3df6746d295182c22bb271fc7041385aec13760997068b8b444735d79938469820ccf53a1ef30b7982f94104e0a2704dd87eec13f60ce7058487b241639))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcbb0b7d9b31a858f2e3104dd827ecd98f74c705845331e5d3a501aba63c26c4bf7954c78fd2826142d0a27eb05b787dbc9a8e09bb0ffd85c1c5c620b4927a395face0f94f47854e823c43bda0d09228e85bec19760ba70fd38285c3e1a0dcd0f7e82dd42d5236112a435351e13f60d093e8295fac2de20d6ebca3c20042e1216810f4087cc411620ab105c485fdc141e0b010b169991c3f4a641ab323d9e141b4a16770f318794c68b62fceb923c5bdcd7d658550b295091e10025f551412858644d094c478f068b8c413761ebb04fd8789c2e4e1ee70f0b82c241a127f8735c393a1aff0f0c010638932843c820b490b5082fec186a0cbb06268c9bad70f0c013bca8a6dc1692746d0f9485ca42ee225d50f8e8790416ce176704e085f0463620cbb0b5d8ea54186a0b930b5387ed472e20cf51efb53a1e18024375060082a743c8216a123f556a1e11a6176d1ce352a1e3ee21e25161454a1e3ee20c99173b82d22f90f1f5f05cf8302c185a5fbcba43c7a4cb259548784928364ac90f0b250bf682f94163a6887b5ea8234a910f0c013961837641b820990a043c7d4c109217493b0d87fcc10160c0b0f5285e9418ca0a650b3282834f6364c7b068787d7c17fe15ff0be7826dc167e1fd3061d828ec2c76093b0b858222c1516098b04d582aac10d60ddb064587aac10b60bcb046a95564afd6164d23d594bac87d644070bf783274153a69fb0bd18358c16ba1fbd3403820f2880f16c905e482724d6b56807846982f94f7f61efb0afd85aec1776099706c391fec735e17330b92894228ff779fb054e5efee18020a9d0584834243f621ec905789b3ac3c8208bb0f5d832ec13761687333a8e6bcf3f71f3d04de82362d3f70c01247d826c43f6216c9367582f94b9f60d0905788790411760abb0f5d836ec197616bb04dd82eec2d0e0c87043385e9cfcf55cfb8b7d827ec2bf60cbb04dd82eec110e0ba70fd38361cfcf548fb84008327411a60b090b7d87bec13f615fb065d85aec13760bbb044382e9c3f4e09970fb38361c5b8e0be53f3d82ec41b026d730b99834943de666eb0b928227c2ce2096f048c83014ebd61613063e93b52fcf70a9d046982be413f20d790574857e41ab22371046c820f43e7a08bd1cd785ccc3de666eb0b9282bc43f314c7ba38d9656cd1b677bb2c3d832dcb575587b840085c243ea65abb057085b842f121fd32fddc30ec2e16164b05185deee100216810f408283c55821677061d858ec2e160a8b04d58216c193a0a9d1a078bf3c2f460d3d05ae87ef4107a51bb058487ec42d924652a8ddc5bec3df609fb0efd832ec2d7609bb0fdd87c5c132e1f670b8b9caeab57765db2a5d9b98c161172bb854e8234c9de60d53041e93c6c5a2275ab1cd785ccaa9771709064e82a743ea609b10fd887b242d924653041e87ef4efb64b3b04a28363c193e0b6f05cf9fb2cd6760d63114e5aceeb1360af8a59dc30043ea608d33bed87f4c18760a3b0b1d85c2c11160a8b04d58236c2eb60c8b0f558216ce876783b0bd18b5449de609bb048b8371c104e0d97333a832ec17ca08330b39822ece8561f830f20829d412460cf10f61820e41149743b854787dbc15de7bcb17295e0ee10020c9d04fc82be43cd22d0f0afc9166c16ba09e906c082084b79577db864e87d4c3ffe08a3055185a8c3bde53cb057c82eac2f560a8b04c58266c3e36098d06c682c5410d965db854e8234ca5d643eb3b6d87ec43d9216c92329820f43e26485d04199cf2ce85576db846982c242df609fb0efd832ec13761fbb0b3d87c9c3d4e1fa70fb385c5c5b8e0be52c6d835b42e6669ab05789732ab1b76d73333a5a36e193a1f53052e85974150616830be982cdc2fee0923046d87b6c2e16098b058582d2c9ab56b5b858487bec13f616bb04dd8581c3ece2dc70be45b56e44223dd8a6adc5834157e221132adc78c42c620a111fe25656e18020c9d046982b9c2dce1ee704f391eac197616bb04dd87eec2df608470be382d9c122e1e4704e38585c2f0e17bb05848342413621fb10f6485b24159216710f2082c74ccea0be50678822843eda1df32f5085e8c17661775256e82b643fb20ae93d4d9da6c8736539b052e82cdcb535539ba0cd9166cd935439b84008327412d20b69054787a3c17f25133047c5166e10020c9d0ff282054193e4ecb0b6f9c5cc103d419b8b8487d4c2f1269b51f3b87f4aed3717f70b3b8bf3c7cee2ac0bd4dd4f2ccc655a9b864e87d4cd9360a830b4185f4cdd96092336388d2e2d9371f532c4d827e416de0aef3de58b94c3fa5589b84d5836ac2e16088b0585830ec2dd6355905cf9fb2c61394f1b846982f24138a3b99058e51c6eb4ba6692bd8dc7ffc3efe0cff049b877dc2e9e085f05ef85bfc6ab246230fd887ffcb796791b23d59246af2375e630fff82bc4923717bf04168b94aa2370c9d3b6597d54504a1e190f2c87ba416b9761b84699bfac2d920bc90b6282714161216fb04fd832ec13761f170fb39306c2e656c1b844697faa98371fff05979506e17da0b1cb20dc20042e121f31055882c042cee098533c25406e3c9e0b9f063f85bdceae95febb89082a72dfd75acb22b59cfacafd7082d0b16859fa8fd70a35061a832f417296beb8687830b42ded73eba97590fac8bd60be4a1f5c209c9ad609bb0fd8827ec161175eb8b848b9a42ca21f88a2f5dc7ac2e4a72eb05dc858b44a1171eb846987ffc2e6658eb0fd882c2413f609bb0fb39b5cccad566eb8469820cc3be6667505e6859b43e1972eb8b16825baa5d71f173b6a832ec15e25ceb8b7d83422d9d70c010f4b8265c197616bb045d87bec430158eb846995dac1a1216fb04fd832ec13761f170fb385cccdae61fff32b555dae18021fff05788790411760cbb0b7d82d9c16121ec9186c995aafad7162d05ff575ae2c5a1f5eb6b5c58b42bfd4d6b860085f1c4b020826b2b5c58b42dfd456b860082a7411a65eab3e65966acfb5647ab3835951ac10660b1305a98354c117a083d32f6823f417ca1df331358790415e2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6818ab7bcd5641876170b0b258de42b5ef1fcd06968a7e295ef408726235cbde2e160c3b1aac58bde2c96094b05a585c2c1516098b0bcd834ac3db633c4a27bc3274a1ee17231d5482b6c167a3ae8a87bc32742c7a1e3d1cf2820d2beef0c9d2bbb829f42cfa39d0abbbc327416464089056d87f5415160d7d1f585cdde113a5377b4f387c72c6ef170b05458592c13966e72b6bbc20042f360c5b0b858262c12560aeb0f458596492ef1fd5323a8d412a2ef1f1d05f685fb4ba6e0b48af3bc27b43e3a0b670fb3832ec13761f17068b969de16a64c770ba9529de16a658770ba9549de13f60d17068482d4c2ce216e30ba6531de153a08d3058987c4cb6cd44778f5d8975ca5255877854e8234c11c61f63041e8344c2e654077858a85ad2ff6f17252fdbc5b1417c96fb784699a24c17ca09c50b9987c5cc46e0c96addbd2d9c3eb16bb7848b931d4a76d73b7864287dbaa76f0c01054e8234c122e0b17065d82eec3d8e0ae70f8b8361c2e661f59046c8271417ca08a530dbc2a642d324366bf5bc30041a120b090b38826c4a06a46b50b6f93b2c15420c130fa687d6411360d870b8582eec1a360b1706c685e8c2ea554b78b8487d4c12c217d5057585bac3dd615eb204485c2c11160a8b04c5825cc2d961fab0f358252c2ed60b2b0fc48f0642c621e650f2c830a4158a177926eb574de58ae08d2b69bc234c128e0c9732eb82ae42e661f7506b68cd42d26f0c43057485cf2e26f09170b8b832ec3f7608bb05fd877ecbd694e37a9758b002ec6f65d705928e3dacc6f0b2505a4518de2d967bd70b858310c55ad4a3784dd9975ae46f0bfb0ffd988de197609bb0b438245c886d6c37858585b2c44223c1932ad590de130e44378f739708af06f0b4b18228262c2e861edb0591540de10025f5514128b14c11315fd784008327412d20d691cbb55f5ef44671d7068451f5e2c1a29b6bdebc32742d9609cb0b8582a2c11b6085b371850f5e10021e310518830843ca14dd7841287fe2ebaf09bb2aebc7aec4bad65d7846987fec3ece0c9705a48e864163971d78fb88dac4c62961d78fdc9eb5a83af1e25294392a1abdaf0c9d0fa98594c3ca60a3d1907825cc2c457ad7864e9e35c2fe615e506858b0048caa0d0f297585a742dee6445356c96154715253850b295e35ed4ae48d738ab8343a91af60d730ab8d564a2ad60d7858a83274ac2e465520439e88c101635590684830ec1476163b0b858222c15160d1b0b4d821ac1936085b28b282d742f4678151f9082d243ee208f10f3b90b942ded715786059455eac2e4654b0abc327418760a3b0b1d85c2c11160a8b0575821ac10b60dd53c0a82d72d4af0c9d0b4e830f4141a709734cb9565c98ad5c578b61829441a714c57a22b82254b0ae644506875115e112a46172c2bdf91418861723046d8336c2e16088b0ef58206c14ea09350b5a836b418ee0a7915489021c163a17ed05a482fec3ff60cbb04dd85bec2d0e1ebb0f7398b2aab2f09a128f382b6c15161eeb24f35a65e181616651aac8343c18761e3b0b8585a2c2f16164b057587fac1a3617eb354b8268444816a97844a90a5c13762d510bd183632852f1ffb0fb39f91418860a75049a85ad41b5a0c77058e829e42fda408705a45c25e153a57e7350b826ec130e1ee7068b820f4ba2e0c0b0f52831946ab20d0f051d8a88416a6088b0b718224c10d64414ae8bdd85c112a1f533d0b8346c1636170b0445823ac1136179b061d85bac19b60dd505918f304bda2498515605d85ecc2e5617853c831dacc2f5c23230bd9e141a1d7a17b2229c39c1a1d6a178ffd87d9c192e33510f8e836b4d3ce0cf7062185a543d1a0d1b17ac82c6a882f0c01054e87aec130e17270f73820f476ca0d03051a82d542bfa1e410fe085d62afcf09a112eb87aec775209bb0ffd8325c66a269e7044a833dca9ce36a8aef3c232c19960acb3af3c5c2c1516168b0bcd82b6c13d65942b4f3db39c11a549e7841a85c54fc8951e78b918310cfc8941e785a485dc43c815ee78fa987ffc3e9a0b4d06b987bb2cdcf1de3052a87d32f5cf08d3057387b9c197609bb05b387fec192e33510f8e9b39e12da1e6d166882d22a9cf0c0b1aac8343c18760c450b858346ce1cf1e8d06c6836b42f4636d0bfb3c262c3e355f67864e8594c3ca61de3154455d9e153a08d3044985c4cb6cf083d0bb185cca96cf0c01054e826643d324367b7ba820f2facf42611718826ec13f60b0920489b482cacf4c4705069e59e180263a7068787d7c17fe17cf059f94e9ca5d65da72dd382d2417f61ffb065d826ec2df60847056385f1c14ce0b670f5d82c241a120af10f20827041782406704b287ee411a625090b9285ccc155e1fd904398c36280cf0be53bd38234c1b8a0a73186c5de9e11a61ec52d4385ccc2bda236aadd3c23c43bda0d092b63897a2a74f57eb35ee58e9e1816088d3a935f69e145a16deaed3c234c8f5652eb22aa9f29c2df61efb04fd857ec197616bb04dd82eec17f60d07044385b1c104e1f6717188361c169208f10ef68f52c163a0be50b54829b42e6674872e535f29e76820c00ae53c2a7480e26871047a82b447bee0a93041e87e644ee20d58a453c2004193a1f530ff282054193e1fdf06ea9022415d61eeb04f585c2c1516168b061d82b6c107628e6a993c35cc3fa563278fdc8b58458160b232f2a87b0a9a4f1ff90b8f5d49e193a1f533ca39e89c3cba095d04518328c17a60cb73eb58314c17b6083b0b8585a2c161609eb0fdc90f2458157a27840083274a98e54270f34825a41ad20b690b2b8363c119e1e010b168aadaa84f1fb922135909e13c634a8a213c2004193a1f5328e390f1cafd66a850ff2820543fbe16df06ea8ec2c15d609eb0b9185c2c2d160c3b041d8794c2ca608b3135b58f1e14867adca1e3dde5410020c9d2363832ec2df60b0904d89c71c3fca0a150fb7858b48ef971c78b169d5d2a38f16d7064f8297cbad64cc721639ab1c1a1256c78b7d832ec8d8f0bfb068393d1c16916ac7847882d2417f6) (ReplayFast.packedGroup 6 0x17090b18878c4142216111de25a8fe2e12352116c8878c2a47f1e590400832743c624247288d940dc1982169d0ef4590fe3ffe0d8f064f9087c10bd683f8400832743ffe765f0bf287f94102a0a1506ae85f5c2eee08f706278327c2d3e09df05ef820fc3c7e09010f80836743f3a0835057585bac3dd609eb0af585c2c11160a8b0b458262c109616cb051587eac11360c3b0ba5830ac1636094b056d820ec165635590fdc98b7a95bf1f530521832cc2d6962df8b8487d4c51d240890521878bc3fa61e73066187dcc6982177304b9826bc1a9a08790b6f827b4783216310f1887944156a16110fe4830a4c2be1f192aaf82214babe0b3f152782e142f621e8caeafc342c125a4d5f8534928dc88ed555fa45383014167e081f0685824b4108a0a69390f911dac2bf5e5f0b2c952dc11315e5f854287a141132621ebb2fc2004193a1fff3d0f859a43cd2096906b482da412ae0bb70fdb8363c171e084f06a785d3c199e09cf0f0085c0410ba3bf90fdc87e14ec3e0d0b354f9bc7c10ca0aa50b84829a4195a447704dd87fec104e1e670fb38325cbd9e08bb0bdd832ec3f76091704f382c54544208351d5482d4c2ea60aeb0f758290c2dc657670b8582a2cbfae0a750f478212c3f56094b0502858c418521e50b54fc5c243fe616651aac830ec1476093b0b858222c1316164b05758236c2eb60bcb0f18858c4106a1611065a87e2412460c511a9087b0ade3f1f530534832b488ee09bb0ffd8209c3cce1f67064b97b3c117617bb065d87eec122e09e7058a8a884106a3aa905a985d4c15d64089052185b8caece170b0f4787eac187617f90fb987f4aec3f17cf0605829a44fd62ab6bd0fc7ffc843e1df7042f940bae43f09bb0f128e3dac43f1de9052c5087e2e121f532a57829143c8a094504eb825dc16ee178f054f87e7c2cbe0d5f04c48274c3f726fef2ff7c29e4145d6fef864e907bc2d3a0c430b8a829a43f0a63ef04d088844f9de2219058558fbe10026caf041a8599415d61eeb0b8582a2c16160b5b04a582b6c3c621631049182844aaaa0d80a0f7c327414d21f853a778268444220b0b0f4585c2c13160aeb046d8316c16ba7cef0591829f4dec97cef8bf98302c3ebe0cad2d175d3be193a73af233785fcc181616650faf832b488ee09bb0ffd8209c3cce1f67064b97b3c117617bb065d87eec2d0e091704f382c545442083505a985d4c15d616eb0f7585b8c2f464c772bb385c2c11160a8b053a82e7c3fde084b0fd585e6c14b6094b0bfc82d74d39e1631068c879428cdf0c9d35d792ebc195a447704dd87fec104e1e670fb38325cbd9e08bb0bdd832ec3f76091704f382c545442083505a985d4c15d61eeb0b7195d9c2e160a8b0ff787eac2f360adb0bfc8e51416b96baf868592ebead5e1f5eb9d7d8ebc1a1676aeb1d7ddabc195a447704dd87fec104e1e670fb38325cbd9e08bb0bdd832ec3f76091704f38a88416a617532bb387fbc9d5f0c8505b75dabe995e1f5eab57d133c193a0aeb0f75827ac2e160a8b0b4585e6c15b6083b05ae8a92416456caf8b8a8daa2995f098505b75d2be66b22c00aa57c20042e12502f0b9887cc411620cb105588295c2f6e0d770fbb827dc3fee160f0b0082c0411120a690fc287ee4ba5e09a138178d5641876170b05759133aba5f0c9d30eb832b41a5a0d0f0b7b82c5418165e2f06ea82954825e0b5d2c629c0d2825f0c432f658fba2bc5f694f0fd29673a9c5f0c0130db82a72ac5f0c4331e3598be11a60d4505a282f92b45f447733b99c8dcab9d722f84699d8dc163a08330b9297edc2ed96c2f84698ebbc2f2617250b7982f94163a16c534435a0be3d76335923675c0bed29e44cea817c20043f72534f11089ef3cd29e62cf041a87f543e2a47cf859083602f79f16651aac830ec1276170b04c58592c15d60bcb0f1887f542c220a111c285573ed12609bb0f3387d9cbd9d59cfa32783272d39f0c9d04b88301414320b1905ac9a4dc16b95ecf86008975c969e408706849ff5483cd46cf845d85eec19761fbb048b8279cf29d52cf8b0682bdac59f68cf1e0c85b2c1396170b054582bac11b6085b2ca15133e162a0834bc67c245c13ce7e8eb467d27dc2c6148cfb0679c33eeb4608433dd45833e4912474ea067c2bac3dd640890b8582a2c2f360c3b056d97b428e9f0801041a87f54152a3e58a5a7c32b4f445734fa27b90d3aa69f7ba905219b53a869f0c9d2fbb9b5dc16b96d4f8fa98322ccf965dc9054585d0c95b1794f8b968a88494ed694f864e87d4c15d61eeb204485c2c1516179b061d82b6c2e460c4305219c7c28c9f0aeb0f75827ac2e160a8b0b4585e6c18760adb041d8594cf09e0c9d0fa9831f43dc650390b115e13ebdae0b5cac27d021ccacd684f842a8fe02909f085505ae5c13e2f5a1eb4a827c2a7417f61ffb065d826ec2d0e1ee715109f8843eb217e91ff65ee3e100217090fff8220419020a81067082b842dc21ee10bc48315c3cae1ed705eb858dc126e1737055b828041a020c890f4487ee4ad1d7e8f9510969dabd1f408731d35ba3e2bda1725058982fcaad1f085905349283c951e16652fdd8d562951f6d0f2c4787f34ec1e0d2d0656830dc136e448f3247927e44be5648f90c58ce2a891f1edb1a998ec2ab11f08d50fc29d83cfa1e2c01068587c5c192e16972975826dc197609bb0fdd830dc145a16fb06039d1b419ae168519c58ec2c4be57d0fa0439343cf2cd6d0f853c82d5a9a1f0c0133b99c8dcd12644773d119021c13760d0905a48799c3ece2e310bb8879042c1a7fd4a707d021cf2cd760f97d8879843c5a49f6a307c2a74882e17030bde858d2941f09a12d7b95bdcd3ee73f704db8342c108a37910b2582d2c2e16098b0bcd830ec3db629110bab831e44bae4477045d85eec13760cbb0fdd8325c122e09e7151085d4c16a64c7720155cfde3ea60a2d061b8975c4bee37910b258e0e42e160c3b0b0687f5cf3ef0a433c1b87f4ad3ef379124fbc592c12960b4b1c1c85c2c1516098b0bcd87bac3db6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbfc124679a13c3fa9f22184b6a7f042f91d2218656826db24430cad06877888610021709064e87cc411620ab10b448343c1a5a16f74de0ba08417b617db0b858222c11360d9b0bcd82c6ccdce5ee705ae82b547dd1e8218fa98794c2ca65f6704319909b604309b10bc674086193a169d1c548982340430b3547e070086101a421ec010c32643c4a0d04dfe0c5fd4819efbc0cfe0c25b42d923e18d7e0c2114b125cfc18b9482d231f83080d341f7df06113a29b746a075f063d7609870f739f88454424e2f0fac7ef062fea0c550fea76f06125a2ca0cde0c5fd5718217f534b872f06166a080d3dc79087b67830c0714db87eec2d2e2c00d1e0fb704134257eb5c6082f6c3fb675e7041d7b7061802c9c178e085ac43d620a490b248303c121e1ef70616ac604ac5e0af70534bcd04137609fb0f047270614aef8c1051b7c70723823b352bf5ae3032383c1c10fbbbe3043dbdc1c1f7608253c185ab1812b17829a56181eec18534a5b035d8308d30ffd87d9c61420aad0b56824732d83c6c106bbbe3042f3dc6c1dd608583df1820a7edd60fab0413eef8c105df7ab07898208010b8495fad71820bdb0fed820ec2e160a8b0b4582c2c2f360adb04f582c8c2e465b030f98822c419620ab10b0082c0411121f853d6b713063fee087f7c60c30b45d39b8c18f298218c14c67adcf460c29a43f0a0d08e460c7f143c222d0119fc6c3063f1e0b4f0b6782f3c2c9e0c8f49a087e1418f26fe0efa0c5e6c18765ed0f7a0c33041a420d80e7a0c5b2c13960bcb0b8582a2c1316092b046d8322c10b6093b1aac82c8c2e460c9d10e28e714bea98b4184ddbcd063ece0c9769a0cb004756d9341864b8b0054701a341846987e3c169e0bcf2b7a6f50611761ebb065d826ec16ce1ffb1a506350671421f1cfaa0c7a9c134e0cbb0b5d82d9c112e3ab6e2a0ce9c42c6217091a9085e450c8231051b88a990392830ab905b2826e3e28316470f23832ec2d760b670bfd8225ce6ed8141861d828ec2c76170b044582a2c1056092b0b158322c10b63105291f659062c9672f7317b699065cd239210fc46190610021709042d8316c1516098b04e587a2c3f12392106c06c9063ffe174f05ef888e3c483080178208327384830c01054e827ec150e09870f738345cc86e70550684820f42ea60c7905de85d6415421e050fcc611064bae160d5fc06e1062bca2c010f8b8325c197609bb0593a2a03e0831fe5040a83054142a1f010fcebde03808308d30f058282c2e65bf818f5d8eea413761ffb064b9a79c66a18f818bc29d1b3ef036c7f6bc06de0753020cdeebc0f2e057702ab8112eb87aec1376fb818b06a8e0377033c190b6585c2c15d617d4d5c0f460419bdcb818efeaf60419be1603059f8975c2c1a3704d1c0c7fec3ece0c9729bb8cd437b030b3554c08f0642d96170b057582f542c060b3f12eb911dc117617bb04dd832ec3f764ecb064b8245c13ce5a76d4c0db1fda301c981859f8580de3034af72f476c60676161722e8c0c29d5f5021fcd0fa9832b41a5a0b3f0b6f8302c2c06dd0124538375415d640890b859e02411360c3b042987f4c2ee60d4cfd40eca0575031e0d249fbca04ba7e09bb6540c5c9d1503460f1ddb7ca07c2020c00d940c2165850209a122bfbd40491fdc281fe40af404167dfc818fa99e88cd1267237294999dcc13760dc70f3387d9d7e021feb060d85c2c1516089b061d85c6c6ab2c1012f6783424161209d50b38940d413621f6f0b6f8363412c60b4d299387d337e030c010fa98234c3c5e5ecf068482c24ffaa1dfd0b3887dbc3c82cd010678925d42ee2081f041982d24fd6e0c851c7b9aedc3fa60bc5045282d4c2c7608390b7182a2c8745fd018689820f37a031603270777406175a086366808a8642d19cd01852182eb42d69f501853ab04046ab20c3b049d85c2c13160aeb0ff582f2c98fe0bd50bea8288c88fe16b505f6836b4163a7d3f0fb37840616c21f610f20704068afe17090fa998ffd6402164b0f258352c1696170b044585a2c131616cb05ad830ec10361f6b0f6d87f4c14860d2304da85ad43d86161104d9885a3640317090fa9858c43c6216117c0085c2c2d960b5b061d9a8fc3f121ec30fe9858a414860d23066d85b6c1116168b040d87dacfc7df8018b8482dac15d61feb046d82f54cffe6a3f0fc4931fc135e1629223f87994178617250ba282f942f8e0cbb0bcb9ba3c9d9567ff8fa987b2c1796088b04c585d6c12764d3f0fe958ffe3ce67cff0b18878c4102216110f1798bfc2e160b6b057587fac11b60bd5223f87f2498fe1ecb04458312c3ca20839051282b0c3cca0d230ba287e0c88ee09bb0bc38291c454162ffbe9f966fc71ed7cff8b258792c1296170b044582a2c2d96081b0f75931fc88fe0bd4a47fc2cfc18161603245385f54fb4e1e2f057587bac811209ed053c85c2c15165e8f042585b2c16b6094b12eb858c4d47e1ebb0f2887b0c13761fc90f399975a8aff0c6504d2945fc167e16030b169a0faa2ff1f533c3f8592c3c96094b0b858222c151616cb061d8206c16761eeb05ea931fcf8fe1fd3052192b7c7f9d7c7f8f39911fcd8ff0a790f17531fe2e121fc90fc4991fe2c22704ea23fde6fc9abd787f8b18878c4102216110f17829e411a6447704dd87fec2f0e0a47041387d9c192e46bf0f3985ccc71ee1ec52cdf85c2c15d608db05ea916fc135e16d9056185f643f060d22a2dfdd8dcf37f09ed2765566fe2e1216cb044d9a8fc3f1209af0614878a4ec6e1e2504f68207c2dbe0c13066651afe2e121f530469992fc2e1616cb061d9a8fc3f121fd304d787f243e660b493fdb85ccac97f17090fa987fac1a765b3f0fe9824ec13160bcb351f87e24135e1fc905a485b1417ca1e250fb783214103d5b3f846987ccc14864adf06d985ccc1b5a541abe9fc26ec88ed5d3f8fb3895a4827d4d3f8fa98334c148616b50691826cc3d860c390f32524fe3d763ba904dd82fb4827f5d3717185f8fe2d6a09b30f325b8fe14a216c304ba5d8fe1002) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x170b05458262c11b6163b062d87e159782ac511734977246ab25ed129d4b0945eb22ed90e128ddae4b0f182518b8482e243f0ad210ee28e8084fc8acc515628c5834133dcc51864e87d4c4ae2b59162d0927dcc59eff111e0caea455622170b0b7587bac811240cf0bcd82d6c1876088b054587e2c16361e9b056d87e142e468d9166c88975c11760abb0f5d85eec197616bb04dd87eec2f8e0a6705b38245c2c2e0c9704f3ab645db22682f151085d4c16a617a3263b85834175e0d2f361787ef43d860b5d0669858f4d451ed918b06836fb5b238691064e73647eb227574c6c8c58351941f5918b06bef836b2316651aac830ec2c76170b05458322d7521f9918fdcaa4441342991142488221410ca0c657c48b06436323164b05a585c2c13161edb795070646193aa02162d0aea442e16179b061da0c4493ee8b11558887bac81120a8b056d85c8d81228691bd0c9522416b9ba918b2582bad56219a918400832758a8262cf24fbaac4415d616eb0f75857ac8112170b044582a2c13160a2b0bcd830ac15b60b2b0b91a92442d3a1e3d052c834841131a491864e8a714f6e98491cc48be2464baebf81210f833db31238311798887e15162225d70f5d897dc13769ca1063ca8f044a11c09186dfafe044badff118400832742d961ecb04e582f2c2e16088b05458262c15d608db06758216c12761fd552d08c81416460a7d059082553562308355bd087f531623e32112eb7cc462cca1f8512eb87aed7f0209bb4650a7283062325d75fc0a0a837a2308010b8482a2505420b35470885c2c1616e3a15308834ac16560a8b04c58252c2bd61e310560820d332231f530be9b904352231f8571088297da2220b35415074446133e7ae749a0826ec13f61f0704c38345c161209b16508a28441816f210c708c5e2c2c96092b0575878c4c8ea1e10d308c2005c7420d81069582cac1516098b04a5857ac5419ca11a657bc84314235fbd7908f0f843ebdb211853c85cbba42308015ff085c23c42308010b84b90458022bfe153f09613c4ae20c7904b7826142d5d8c11845d8c19477520cbb0f94973abc8230c9d0fa982a0c2d0617f704918236c15b61edb1ff985c2c1516098b063085b2c3dd60b4b31ac820d3802308010b84b9f857fc31f310458832c41562d5a0d7f0cb9c412c2cf411e0c9cd3d2c8281411aac79f8767c2a7e1a8178b9c5b7c2fbe1ad17aef8618f20baeedf0deb9d268209bb04fd87c1c130e0d1751f06cf86b09ee3e1063c893c3c7c30c0b2d7868f861612c3e1860082a74c86e0a791510b090416a6175d04fe85d6417820c18daf0c32743ea608a3065182a8c2d460dd305e98283c1b9e093f04ce85e7415a61ed30fdcb7384110a0865063282835d5c2f6e10629bbb8417fddee18f2d8236d9b41eee1f9708975dfa42fce0c770c32143bddf6e185ed85f6c3fb6170b044582a2c161616cb04ad8252c15b6763f66d07ab861342f2e105ffa9285e301f2e1eeb087afc8fae160d49a0826ec13f68f817e70c77bc190a171eee70fe58413420a0d0b848258444220ba1063082c2c3e160c8b160587e142e16088b05458294c2c960d1b0b4d858ac10d6161b064d82e6c13960beb05ff8f065bac21ebf0f1ab6d85dac20a317bb0833243e92098cfbb0c7ffc10da168d056a94594dc7e09b10b3782c2418f24b4eedb0c5c243ffe47d70b06a4d04f5ce779504dd8a88418fe09fb293ba3e043dda0a2904949349bbac30b355250968bbdac30bd105289768c2cde1f190ba4831e4f44657d7068485c7c2ce25fe4fcb0c20043f0a0a0d5b308599478320da904d485b2c1396170b05458592c15d608db0645820d43faa17235fd087afc3e2a0cb51d0882c841861b6618400b418416161f0b064585c2c11160a8b0b2582bac3cb608db05ed833ac19360b9b0bad8272c3c621631041a87f5414a60b2105ffa61843d7e8c610b3a8590c12458c618b8487ffc12aa160d49a0b8c84f5ce09bb12eb8a884a4ee1e290f76661862e126a3f0b08832d43f120923062887b0ba0c3e7a1054587bac106a1fd55fd0b94843d7dbfa18400832541b021655063f858357a8225d73bca6de8610021e315f90858c3cf43080105258252c13960d5b0fad82b6c2c622d613b1f8590c124655550f6183604dab68f20f1d0c20043cb216594ed08252c15161eeb24bb6768610021e3177a0858c39b4316430b91636863ea67b55060987f4bab431601058082224c3ada5a1c310832738b430b0b0f4585c2c13160aeb046d8316cb285a9a18fa994d3dfd42170b0b258236cec7e172305e5918dc14862f88ff50c5b2c18768720ef50c7a2cbb9270cf53106ba86783216cb04e582f2c2e160a8b04c58236c10b6093b2f3861a8611a61e251d77a7c8471ee1eb90b62827cc2d520b48f950f7d041645b2a1848b82c5c19760bbb05738361dbc4182a1b21f8267bf9439ca104dd87aedfe419ca1841387d9c66a2b4a10f8e6328614f28b2165906d28611a6413f1718877cc77cda4a1853c822bb894308010b8482834c59e257124fb9779c51f21e310f848e4843e92ba213fb2824841b021e5120e587c2bfe43f28165406fc86158247ceef90cf064ec7d9f218f1287c1417ca32d10fa363c862e121f8906088e48410621ff50f2869c863dce0d17199061c863ea6763f3cfb8e0e3b6431ff505288e9c42c61ab21863c836bb96430c79499062c86612237111d389d8fc1a5d9321853c820bbc64317bb11628dc1386432cc505ac60c8618f2ae20fe90c22ec3d7617bb065d826ec3f760917064b8279c544217532bb382d4bca43080d2267694861a12408767e0614863d76f92184c387b9dbc41d921854e8234c16a617530fd995d9c2e66fd01054e85d74177a1f9905ac7048780820be4c090c25643db208b8df10c250c2fb1de218fac938bc11b1ee21a0439f59b5c431e2510ac7388618aec021057b7d8863cda29b0db10c31141211d6218484a2d0413f5e621855087e634c43098b0fa18f8130c431fd523a79213b74430801064e85fd4819e) (ReplayFast.packedGroup 6 0xc7976c8b4cc5e68209bb7c9063427c662e731063c9613baa1308d30fff87c8c2c661eff057fa52c4137e91090bff8302c2c06a0b10b1693ba4cc32c2511108644261a1652610b06afcc38213ee090f918583c3c7e1eff1f1c879bbdc130801064e87ffd2fe21fe5040a83054142a177704ef82f7c3fbe163f0f8087e74135e98090efe8580c167e0d0b75d8be0242e160aeb0ff593b2c17aa94096c0485a94783217d10f658372c1116168b0555822ac7da194098411b51c419beb7810fe8826d3f01316cb1e0cb6027a8e2b780cc04c7d4d9fe20d0b7d3893b2c1baa0aeb0b7587bac8112170b044582a2c15860c3b058d82b6c3fa633c919c873fc6167e8ff18605858b4914ed7f184c287dbb2fe38df176f8a6fc517e209f70687aefc62c06162d719866fc612de1faf0b019cbadc6618bf1864e87d4c5bb2fdf1062e82a0c2d0615ff0b018e4e3fbe32bc506bf82ffd5be2b4b0f6f8c342dcbe1adf1f398bf3c4fad58df18fff87dfc19fe1df71f1c821bbcbe308010b8487ffdf9e21f310458832c4156209f70efb85fdc141e160105808222583e261d77d389eb2b83e31dfd111cbaec42f361f9b042d9eb2c2e16088b05458346c2d36161b064d82e6c17d682f1058a836342f461753048b82c5c2e2e0cbb05dd87eec18ee08bb05738361c3bf60a79316560bc777628bb0fe78c2004193a1f536738877f5e4e2da7175d8a3ec566e20a830b4187a0c13066ecb063782c556ee222117fb885c2c2d96c8b10f258252c11160a8b040d87bac136a0bd505088afe3fee3164b057587fac6a420bd504da991fc2caa0a111d086ddc62e120b0b0f858322c2e16088b054587fac11b60aab04e5991fc6c0a1f890f52821441271b3718b84832743ea694b104518328c1546166f29e582c5592e20b0b0f858322c2e16088b05458592c1a360c9b04e585a34783217ad351f8f4842daa1f4d05148353392e3917116b085b2c2e160d1b60b8645c63c96088b058db05c61b1a09b1045782c2414f27a22cf38c7ffc3efe0cff4a58739c63ffe9671633887dfc19fe6522cb38c25fc1afe2e710fd7719c7c66276ab7d38faec48f562a20ed38c7ffc3bfa92710fbf833fc5c72086ef938c25fc1afe2e390fd7649c738e2ac710f458262c18b6223906bfb51c43d7d9c7184bfb51c4157dac71f838b51c4175e1ebf6c38888e3a8e3160d79a08b3157e627ae704dd827ec3e0ea3e0ec38c5e6c10b6170b05458592c13962d60f838c234c155a16ad04d6822fc163a160d05b387d9c197609bb0f538345d848235b105a963ec62f5e0c7f0fdf8b8e3af63179b042d85c2c1516164b04e58f0656161bbb1864e87d4c3d061e34f5d8d4bac8f5671372d3b62ec62dee0a7771d887e54dc7d93b196b0820bbc76308010b8487d4c3ffe1f31045882ac4111216890b7b9eb2cbdce0cd512826d6c610021709064082b842dc209e1059b85cdc196e0a010f44826dc44720d0b0bcd87e6c2e16088b0b25820ac13561feb064d82e6c18620a3104ea85b543daa0ba504329b43c88ee4b4f33b99c8dc13760d090584a72842ce209b1281a8235c186e794b0f5a857a414ea09f9064697b9bc5630b0b6b9868ac62df61dfb065d87eec15ce1f170b8b929dbd963d4b176c86b2c711622c00e658d3bcc83818cb1860087c843de1b4b18b01b8cc3a9630d0f4a58fdcc44472179b042d8316c2e160a8b04c58592c13961e8b6458c8845be4188b1baeb8325be16325d72f106c2c62c626d5b0fc8a1903c16309a17120682c7b1a222115868602c6166e0cb73dc76fcc61a2e17172130826ec3f761f670efd92b03ee63f55129a788843ae6309cb1e0cb9e83ce630d0b459895fab8e63160d771061cc63d8af620fd98c7fec104e1e670fb39921c1691ab31addb8236396630a5160a862cc63dca4e36f998d7d553b421e58e998c7aece95e8c10f198f97442fe60ae50f728579458020d0b0b058242c3e2e0897064b832ec2d7609bb0b7d85a1c134e1ebb0506832743ea6f63104518328c1ba60bd3050785e743da60bff062982f6c3fb6083b0b8582a2c2d160b0b0b6582d6c12960adb04f598c9bec6308010b84a28c43e6208b1065882ac4171217b70fbb85fdc2c020b0104448975cc3ad8a318fa9b23443f720dd1761885e3c153e1f5f12eb82c24a5d64caf04d89f21bd863f3d17aa8b80c5a06249f73167b1685fe223c195d48aac442e161eeb204485e6c18760a8b056d85c8d5b221fcf76c8b0243a0630c01401882a73c0630c01054ea7f4500631e15048a82b7c2c1abcd0cfe8e2f446fb208d512b8927dcc59ec5a17f888f0657522ab110b8587bac8112179b061d82a2c15b6172356c8a774317a30ba962507cf461342502f7ae88798411aa2571110894ea5b1a2c25151a0a774612de0aaf76c8b3746f962084927d87d7462e7e221129d491ce584a1e5d1860082a756bc20a0d4b68a63443ed208e90bdb85e3c159e1fb960e882684a05e164f12b8a87462c1ab0c0e0e8fd5442c9e160d78a0895c56b2249f73167b1684191e0d917f88bd345928196d1860082a742c2a1e15048a87ddc153e0c3f0fdc940bc15be160d7aa091f5def820b670bb3832ec2d761f170b53a534579a3b59124fb98b3d8b420d917f8887bd5e9a33c1905a190225562194d1910894ea4bb921f8305a182ed4d3ce0af4ec68f7a84193998d18fa9be645e1a2c8d18be987ee5c821f0d18fdcbb94361a3ab5158c8aba8410020c9d6d90858c43f220c514320aed442e1608db059197b443e860a3b049d82d741116098b38678312c17968d50dda8c20041616084b0b65a354356a308010405859946ab275a36d90830ec1476093b0b858222c1316164b062582f2c2c621f910628a35471e420d80faa8d4d3db2a216651aac830ec1276170b04c58592c1796763eeca8c7d4d53423c190b6582f2c8c6e170b04c58236c12764120f0a8c20ac135622e2e0a8c5b0c3c718151843282a153521be518632859957a22b590f728c2005b8a209a105d08318504a20d8105858322c3d16)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9bb0b858222c15161e07064b8592c16d60d1b0b4d8312c1396163b1e0cb43a532d20bc5059285c943cca0b490b9987acc2e920b6d0f48b7b8410da17c9051e858f56041d0e98b8487d4c3ffe17450b628799416921eef0fb987f243fa643d70fc48f30411661f4970a875da62e121f530fffb1684c59e49f77f888f06575221e31558882cb42e1616eb0f75902242f7e096b044582a2c6b261f8b058d87a6c12b6176b0b91a55a43cca16290fb9aed4479c61624cab4c5c24193a1f53046487acc3c221643051e8cfe332d3916912eb8282411761ebb065d826ec2f8efe68c8b4d413d4912d6c904dd8209dfcd30c9760906f9a7fe2262ceef34ed9a43bcac041064b826ec3d7625d748646d9a74cd209e56b649f4fc3ff5a6698fff831e5e0d20b250f1285c94123e1fff4864911dde35209a112eb826ec2f7e08bb055d87fec105a0cbb0b5d82d2445f2c5a13167927dc122e16170ba485bac3dd6ff1166588222c15163c190bd187bbc3f160b1b0f4d85dad10d38c490f187c1a63ffef1a90bdf820b4165e1fff4864911dc134225d704dd88be58b4262cf24fbbf4843ff608271c7b82badfe22091f05f2879cc2e163c190b6282d243f923ce35da872ea61a3a1de5048e7cea62c5a0a0d245374ea6141ae3e0c9d4c9fac3f0a2ab6d1d4c28350161c3a98600a7285a66209bb04fd82a1c130e1ee74290ba30416121f595598b43232b53bbf10fafa16a34b5380b10b01826db0b5315ff05ffbb2c37353d1a90b98835dd135209bb064ba82a313531ebb71947c6a741527d3f064b746a78e5209bb041387d9c192eb4a9048b85c5c19761fbb045d877ed0552d2a9062b82ddc11ee080f0f07888e42f36085b062d85c2c1516098b0b258272c3d16160d057b87ee59161d2a9f194829143daedca8d154c21cc910dc2a984d885f23055380b1765482915b953169f05afa02a3d953e329060085ac43d620908fa54c5834157db4a9d794b92a42d3ea0a8f254f12a43daea0a8e254fe2a4148aa0a8fc54fc2a4544209e70fdd85eed265280a97194622a758520b48f854c2d4c2ea60b13605482d7d4153b1297194702a7de5280a98f2f998bc3f720c791f1c87abbde53e72904696bca618ae0b77047b8203c3c1ed7298fdca52c4a59de7298b9985ecc61b1c7298f5d827ec3dce0d170600acca44bae2a2105a987c4d8481f3298522be9c3665316b10f58ad88326530b5f7194c975df4e1a3298b069972b865317d7047b8327c3fbe0a0d5658b82c3da530c0105f085f8413ae1f37056b82834704a94b10fab820dc18f2ae210b238791c197616bb05b38225da6818929f9a082bdbe253094305da6c4a6117617bb065d87eecf19da1298400833042bd181298400834844e89be29854e8247416ce17670fb3832ec2d7609bb0f5382b9c2d4e0d17151085d4c16a635b1041e8b4441b7a0bb4f514c7fed0451aa29d760a4d039453160d0b5f628a62c1a0baef914c342c1aa60917068b832ec13760bfb4114c7d9d5d8234a0de14c28343f72d508ce14c78357082fca0d614c2294df6dcc298fff823fc15fe0d370bef879fdcd921fcd111c8216c151609cb0b1d8f0646ab21fff5864820042e121fff5b64821bd0a4209bb0ffd8209c192ed6c90b0185bfd8082b241059685e6c3f36085b062d85efc2e16088b05458262d296217fd0bc58592c1356166b05b58346c2d36162b0435835ac19360b9b04e5858ec3d1622110b18878c5af620b2f4ce482f14194a16291c7ba19043ce61655049087bbc721e162546d082333339308010b848234c3ffe1e650ba28232417ca3aa10f08878942e4a0b91061482b04123e17330f8c87ccc17f20ac50fbc9a8a36d93083946f875b262f52086905a479b263ffe94c90f548779413ca17a9043482d2417f61ffb391b832ec137616ff0b4387aec3dce8521060588bbc1006086f0bcd87e6c10b6170b044582a2c16d60aab0f95b132329931fff78648580c2dfdc4c98fff87d6556620a19048f87bbc2f8a2d0111548c1031193162d71f07c326188a90c8d864c29e4165dd0c99dc0b988321938df1041cba525de92c041064bafd261376a488efa4ebf858b428150f7a4c200418020c9d0fa987ffc18f2a48934499e88ccee672372043826ec1a120b09529082d24afae167104d8940d43dde0be50fe485dc4123e17bf0ba287904190a094104168f2746b262e531aac85c8c165e38f70f3987f4c5b463cc104598360416bac5a1052a9f843d2931fff0efe8780c180617fd111c85e6c3f36085b062d831e54912170b044582a2c131609bb0b25820ac1356162b04358272c3d160c971e0c88845808216313d1199dcc1b220d090584aca84f9ca167104d887bbc16a61753048f85b8c2f460c8556248ea8417221fc529386b1263e8a392111716312791823aa0fa24c3004193a08d36cc4825fc173a088d62c48342dcb121dfd0f01831e4969e689333b9a9224e46e0d090584aca841376167104d8827bc16a617530bc38291c3cce1f674e5085b8c2f46160d055fbecc4ffaa08490ba485b243d920ac90f20abf04e5960b1d333a8208419e20aa105e285dd417660d1f369b8321415b243a30fec82a2c15d2094b056d9b0dc6c0a170b0bd290443cb13e3317d389bb2b8b1315ff36b58302c2c0673d2ecc4c32743ea6ba89045182a8c1afe088d70c482ffcfad6b4b0f0c4c342c18f24b4f33b9a9224e46e0d090584826ec136250354e5094f2c2c1a1ebf7d9882c5522e2174906c6925ccd86dba898469a52c589120aad0b56826b4117e0c010b068347416ce17670fb3832ec2d7609bb045d87a9c2d4e09fb068482c25a9121e4104e098103a9130c01045085a842de9a489863cb5f038913088d61848342dd1120c796398bef83d1131dfd111cbaec42f36085b062d85c2c1516098b0bc58592c1a36169b04e587a2c783222110f18831e5af824b4f34499c8dccee609bb068482c2565421e670fb385d4c2f46d47106009972cffaafb310f2085d2492ea1e110f998cfe386138d090efe8580c1b7e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fb947dc73ee6fa7e9ca0c7dcc28352962c7b90fe6bd1251622f1a9519471ee7577222110f458262c18b622390656b8cc35773a3b90b328f06413960a8b06458216c4472be68d1dcc32b4111af4494588911ddc66209bb0efe888e43ff608270fb38325d09b2179b05a985d4c2e1617a30bc58592c1a36169b0f18a26e545b20be4c4dcc234c2e4a0b250b9982d243e6617492914706e63ffe1f7f067f824dc3bee1fb90506a79c4197ed6b96020a5ae4192dd6b9e35ca5ae613761ebb12eba92238d731ffb0f038251c104e0c97669c85d1412caec390fffb62e5e1920b2d0bdfac4e43ffe1dfd111cb30a42f360c5b043285c2c1316164b0f45888442c620d9105978e3dc3dde0bc3064287ae41932091eec5cc5c243ea61fff04d08975d0c7208bb0efe8300c2ffa2239065d85e6c3f36085b062d85a1c2e16088b05458262c2c9608db0bad8272c2c761e8b1e0c8d565af6216310f1883644165e16c51c7ba04843dde0b490f3982d643f921fd30f618326475420d23048f8e4843e9208b30642b85439a7308d30fff82f943c4a172505928247c2e660b490ba482db54272e9390fe6bc323d27390c90fff82cb42f7e9139589ce9fa45ca63558c89cc77f57dd2cc28d09cc26844bae08bb0bdd832ec3f76091704f38a885d872fa39040485f2410228639111c85e6cc6ee085ac31ced6454fd1fa398fff85d4c2f461eef451c888e56b22de68c51cc5e6c10b6170b054585e2c2c960b6b068d85a6c1396163b1e0c8d56510d1ec398fff87f35e3525daac61cc32742e5e08af05ae750e610020c9d0fff859a43cd2096906b482da42cae095705db87edc171e084f06a785d3c119e0ccf0f678273c2f9e0d0b79cc877f4108a1fb91dfc828353bb21ea90b5282194783216cb0f658372c195a44770b858222c2d1609bb0ff582aac10d617eb4e50b0f64111ecb311d8d824d550b1c3d9c26c82d4c2dc617f9776c87a3b3bb3e8d90447829a563b29ed904d0832b509b24b4f0ba982d4ccee60b09068485e8c2dc609b10547859c5a2b216f956cc87a3b63b381d90656911dc1376e1e90f12afb6303b30965576cafb663d1e0c85054767b67cdb2eed98f12abb66195a84d97e9082d4c4bae171337db95f5bcdb31e8f0656911dc111a09bb0ffd8781c104e1f67064ba728509b2175305a985e8c2dc682d9516cd3c6c2c1afb30c16cc234c17ca0bc50b9282c942ff2173305a487eac1ada170b05478592c13561e314c6c85be309b30917065d822ec4baeb2a0cc6cc20458551e8d9841cbd5642e8a0a6965ac832b488ee09bb0ffd85e1c148e0be7064bb87a42db2170f73ac87ccc72ee3b1b0b858592df7026a3f052779d66ccea5e9d05a4825b4af05fb598469820cc114a084938ce879b54551cb5984d0832b488ee4b4f391b99dcd5f8209bb058483425a2b2172906e3859c4169288a90fd89beccf325f5598b87a856413420a690656911dc969e677304dd82c241a12c65904d8859c4151ed1590f47832148735d159860095f5c19e22c46d0acf716414d2aa590656911dc13761787052385b658cb22b456fcc878c4d47e1ec50408af884149dc65985e285f15c3d21e8f0b6295f5dfa4225d6d52cc7d4c2d963b1b0b858202c2c9609ab05b58236c3cca1631061c8faac1a45dc598552829a5e0b216cb0f658372c7636170b044585a2c3fd60aab0bf59715c126a0cad223b826ed3942a8598b068293c162acd00f82cf7e643e6639770b858592cd47e0a4f0b06832b51622d470efccc234c195a088d223b826ec3cce1f67064ba72842e66bb99065585c2c2c966a3f1a1c6ee662e122601042887e242c1a0bed0ba49fa73e7330a690422832b477f2447778d4826ec3c9e9ca10416bb6641342cd98f6ccc5834b45dad99a89997f939b33a0211a1c6366610020c9d0fff87e4c181616034f4c859a43cd2096906b482da42cae095705db87edc1b1e0b8f04278353c2e9e08cf066787b3c139e1e010534858b527519e99864e87d4db53208a306518374c17a60cb70507826742f3a0ad30f6987ee4141a9fe8ed4ceaa643f720a0d4bf46aa67be328099594c858ddc531b2998fffa3c64126ee2998fdc82834704a94b10b1687ffd5e3208850b42826143dde08d3478cb4864155a16ad0599878dc2bee0b4f06ef82dfc3c3e08bf0fd7831e419320a690b06b82641a5aa41905df78267b312cba906b08c04301331fff0fcfa3c6410bddf198fff827dd1e321df6d78cc28354b52e3e0c78cc29a50e320a450f6b835dc3f720a0d2182a23230e331fb90600ad465623217310b5887ac418ae0b7706078243c141acd196e8c828b43deed72904f687e144fd1dd19e710b4ea5ae5208856b10734663f9a0d2d520c87bdb6a330ce1052b8275c116e1eb70506a64643f9a0d2d520c828db3233162d7b98b4ea4106e16850b06bb4a36233821951d4ab86412ee165f0506af864bad6e330df0cc7f341a5a0b9f26578ba735c3308010b84b28643e620ab10ffb828342c5ae331069685bdcc88a72477110ac605a04245253c2a72866141a162d690ca90652431d219a536b4ea32433e3310696b4ea4130a0aeec10cc2a7411a617dd0fee8268c17460ab70b078357c141a98190fe6834b414fea4199e1a8d64c793a529d1e858fc2c2e459819e00c87e1445c21e6f12eb82aec2d7608c7401087c7c2d0a88c8e00cc7e15aa118019ca5885834137dbfe9ca58b28a3bfd394b111ec67fa6fad60c5305ed87f6c5816170b054583185c56197e9864e859758b11a7e98fff895c4141aa0b10437a79c4197e0845577482cbc10f2b1e9067282b9412ca16c50f7783214123e0c9942f48975c11760abb0f5dbf484197616bb04dd85fc42f8e08c7064b8ebbc3e0985e9d2449075ca09e09bb05a485c1c128e0827064b87b450d41b1e9df74a45a4ebaee1e98ffd8209c192ec0416b6482f937dd31fff0f128247c190a1eeed774c32743ea608d30fffb79a43f9aafe1063c82cbdaed209a129d48884418c2504f524482c2c3e160c8b2ee48ffcdad92) (ReplayFast.packedGroup 6 0x8b904fe85e4b624b0ae70f73832ec13760b670ffd945db024ba7e90fffa36642dfdde25864ebb1143f26f2250f2e82574196e0a0d6512beb1488eef1a96084826eca7960dc704138325dc6621dfd4f62728963c06de7971987c897d84aac250bf28375c2eee0c4f064f87f7c3f720a0d7058b7f15dc11ec2586c7abc13584b1fb96612c3004153a8f456412858543c2a091505eb87ddc187e0a0d7e828f8e5bfd20adf5e82836bb904b0c01054eb0f142ed21f6904748795c2f6e0acf4fe282fd5fa0a20d8efe2c20e587099fc5ce50826ec182e0d1705068f8e5fa0a0c8f0b27bdf0416ce17676190832ec2d761f1706238265c3e1ed3c5360d87b1412860dd8e9e2c234c12a629ef439885ccb878b08d567a2b4b15ab8a80b10f018300c4472179b0b858592d6b8bf4f91bc875717138af1a93d65b8cc43bfa1e037d62911dd2fe209bb06e38209c192e9ec4c4e2c2165f58ae1c57198bc6a4ed55e1c58efe911dc13760dc704138325df9e29ec584698975c1ac208bb055d85eedfa420cbb0b5d87eec2d0e09170643aeb13f58b08395d7c6eb1613ce0b530ba9b648417ca1ef3045285ccc2f66719ce962c3274166e17f70f4e82e7488eeaf4554bca7d14137608397198823844bae0d61053d87fec2f0e0a4706e38209c17ce0c970b6c877f411760abb0bddbf4845bb20cbb0b5d87eec2d0e091706438279db2420be5461cbed65ceb19f45d7a2820e5f9e1af45c422831bb9e8b0bf567dc63d162e121f530b2287914128a16d704bb85e3c153e0a5f054485b4dc48a814578d482e7cfd96e3310efe888e44bae179b0fcd8316c1176fd210b858222c13160cbb0ff78362c1a36169b043587a2c2df61687048b85d4c16a617a30b7193abc10021ff90bfc859c412e20a195b108360416b209b119fc8325464218145b3b99e88dc652e8c105849fb2c2ce20b6f04d8b4565c6621fef0efe888e4190a179b0fcd85c2c111609ab043582be411f20bf90bd182ba4143217533ab283563c48b09a17994888443d16098b3f658316c4472e330f622e5e141342e7856a228327d1b321f5eea22fc114167e17cf04db8343c2e7e15ff05ff87ee575020a0d1f1c825bd108b085964827c1161002904504c0a3663208b0c9d6022879751b31c045864eafe1414ba8d98dfc2e8e156f0a8f8546cc87ee4141ae240c7c2c200415028d98dbc2c20043d028d98cbc2f1e15cf0b0c4f53c2e36643f9dc785cb42a8e143f729385059f826dc1a1e15ff05ff87d7c141a3e397ac2825bb270b8d990506b2603470b17e54b8270e16193af585052e85974159e0c3f0f7fa36151b3215fec6c2c7e4dce09f585f2c282adc2c1e09cf418279617d30a16690f2b85edc189e0a0d7e82a87442c9de985860082a755d0a17e50b0a87854122a0bd70fbb8213c141afd05056f85835ea8247d77682bdf035d0bfa852c27877f52d0ac68505fab0ea32d0b080104c0a36642f9dc685e4c0a70a5ae09fa858fc9abc15150a088d654285834facdca85dfa4becc3150b0801060083274153a1f5304249021c3bfaebb14782b1c1410b2eed9391b99dcc969e84d957e082c241a120b530ba982f142ce246b524ba85b8c2ec60821055087ccc3eb21687065d82b9c107a1fbd557c87f94102a0a15040f9fadce76e1fd310c890e8b5e0b080104c0b50e31e0b087153827dc161302b705c6ccb50e3ae0b0859618265c171b32173ef382c216555f1a705d15882c238e0b09c50b6482c242df61efb04fd877ec197616bb04dd87eec3e2e08170fb385c5c9e365feae182e3665120983058f1faf0a3fa0b1fb94a586f417ef82b3c17aa0bb41616ce1767065d85aec3e2e16a704978234df20a0bc30b99879b5e251f9058f7a82bd43da269e705a487a442f69c9058fc2a24163ffebaf90687826dc17fe15ff0b7f837443f720a0d4a58836fc13e20a690446a681415ca2c01064b826ec3d7625d76184a14843f9a1e1d0efeb3744155d9a05e37ca1be41a5a167f51028f065e80a09a111088b814fa09a2058b658272c1796170b05458262c15d608db06458216c1276370cfa02e40143bfa22395dfc85e6c113e170b0f128592c2c62ed9106c882abd4df20d2d0b3fb9be4137608274cfc64017c6626a855ac8927dcd19e0d2d04049575ddb220aaf0f18836442cfe09bb040887fec3c0e08270fb38325de44266374cfc6efe63bfa22390bcd87e6c10b6170b044582a2c2f16164b0b3582dac1a36169b0f2d8236c10d609cb0b1d878c42c62355976c883644155ea6f90696859fdcdf209bb04138325d33f27f7558fc667e617ca38f70b6282fb4e5a217f1174c6c7e62e121f53046982f142e4a1e650b99823252ad21f330fc4878441a461fd30562879c467f209730fbc9375bcdf355d7429069be78122ba88e37cc7f350df3ba894ad4b024375f3aaf90bb2833952d72e1e8d57cc20042e12c1b90685ad3e415c216e1059b832dc3f720a0d40588300c4472179b0b858592c1862d2217a7cc26856b61b4f9864e87d4d12f20a830f4185fdc3d3a1fb90506aa5e5c8221dfd0656911dde352f449458882235ddb284d904dd87efc13420d1f05a985d4c3c0e08270f3387d9c192e16e30bd1a9de5f6f20c8504f769de62cca3c19156c8d813f6f3ad790b858592c105609ab0ff58236c3c623605040885e95e9520b35203bbecc542520dad278d85f24136209f904f76b5e62e1216cb0be5828ac3f56160d7d9885d242e5e1f893917879c43f8a1f6d0602a04a41a51a9798fe6bc6a4dd958979864e87d4d88f208a3055185a8c141e1fb90506a79e43f9ade79f8d494f2b3cf30cad223bbc6a56bc2f4490446826ec3bfa25d7458887d9c192e84d9776c822ec15760b530b8f832ec2d7616fb0b43833ec2c2ea2d970f4a3b842e4a0b250bc9a32c42d3209090ef7a110416b209b10f5f82ba4162a16f906c69fd9c2f55c479840085c255f7208b1065882c053f7292217198877f4447284d9776c87e6c16a61e77044585b8c2c56086b13a297f933f731fcd78d49eb2b5f73))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f7f057f824dc18be0bdf422a68d57a0aafd54e1aac23551b32c904feaae35543cbe175f0656822b411be16034ab263556195a08ad46cc85ffddb4ac994f2aac2a743ffe09dd0441820fc13fe08ff0456a5594195a16030eff62556153a08d30fffbae5554aa0ddd05ee8220c12660d33045b8303c107e09ff047f829a41ba21fb9770aa3664141a2e390effbf41594520a6f068585afd7a820c7978586a957e4aa0b4f0fdca3653e4ab9255592ac313c1b9ecd94c92ac7ffd98aa0a49047b82fdc101e1e0f0487a3664161e1fb962ca731563ffef0550fbf833fc15fe0d37062f82f7c2fbe84558fdcbb8543c0608d546cc828345c728df1063cb2413e0ab9795482ab41563c7ed794c82ac2a7411a6d7950f9187a8c13461e330f7fa3664141afd0553d2826fc108a160d791475e563f72c994cbcac30042c8217d70b5b87adc3f728d990506b96541b6deb95840087ffc15020ce1062b8795c3dae0bd70b1b824dc2e6e0ab764ca836e417721757046aa3e151089cd958567b96931b2b1fff0f1b857dc3cfe0b7f64ca79657252a1e494bd27165614d20cad6692827ec13760a0d4a58b2c951251c9958469b1a54155a16ad0b1b827dc1a9e09df06ef825fc1afeee1546cc85dfc1a1608450506829a4195a0b1d0fb3826ec88ee2e396dd271a561002f705064ea4a543cba0b5f049fa366417fe0d0b0534832b4188a8d24c94ac2005892a0a810f6b82f5c166eee1546cc8300c44721e0304db85e6c2e1608450b25b48857a2a0a695ae271256193ab095052e8797c14d28d990aff8342c195a0c455908b3093612bcf1506bb85a7c3d3e0a6946cc8237c3f0a0d0b0656828347c72bc650f5773c5611aa99157a8abb8551b3222390bcd8216c18b61f850b8582a2c1316164b04e587a2d862a173f0685832b414d2ac2505068f8e55641c315e5d28342d3a2abd1585fa832b50f499d158534832b5bc4a0c79053ca4ec3ea2b17e5488a829a42c060b3f0fc28342c195ade25619482835ba4999158fbbade141a1e0d0b0422a488414d256176f1264457822a0b3f6bf8a3393822b0d0b06568283414d20c454452b7893dc2b0c010fffbd3941ba2d2150b9885ac43d620a490b248315c3f6e0bf706078243d1b320a0d7b98b2c94161e0af70622bd593a42bb705054e8234c3ffef01504ee8377412660d330b9b87fdc11fe08d54ab287f351b320a0d12b8bdcc57fd2a7a5053785afc1a16ea290f97826ec14d208790f5dbc2c3e02b1fff75f282bfc126e1df7062f85f7c3cfea4e5041c82355024a8d99050687a942f4a0c650b328d564568a0c3b0b1d85c2c1516092b0645bd695ab4ac904f5f2c234debca0aad0b56826b42c6e09f706ef82dfdfbca1fcd046aa5593fbcb8d990506bdcc42efe08bf068585834188abe28faf2c5c2593ca0d8906bb87ddc2c1ef9e55bc28343bf3cb1f930685a4884141ae7a50534bf49393cb0a9d0469b7395475208d546ccaf3941a16aee50f518268c3c660a0d7b98a0065bac9aee5cab2a2b94141a3e397b9887abc2c5e0d9f043c85834188a0a6933178289c105a1fbb0bcf8339db7818ae585068f8e525ca1f85417264b96125e0daf043c831152b4982e5c3d2829a51649bce5846fa6e93b9cb1fcd046aa36652aca0cad0bff633961816e4e4fa72c30041882094904abb5593c9cbf3a946cc693963ffe086f6c728333c107e2570ec72c2005ee0a08010b84832743ea61fff76b2895c42fca1fe5040a8285411ee0c4f0b4f82f7c141a0a6951b2826842faa0aeb0b7587bac8112170b044582a2c158616cb061d82c6c12960adb0fe98f06467221e311a90822cc2d66bd650fc468d971fe225090656831158211bd658fa482e33bacb09bf0422bc8a3dacb0c010620825242faec864fab2c29a4195ad620eab2c22dd90c99565c6cc837443f720a0d4058bf4144ae2e5a54132b45943d3e0ddf051fb319414d2e330e8b2c234d9cca09330699877fd7fd20a6f0b5f8342c18f20a690656ad6939ccb08d37932b6994155a16ad04d6822fc2efe0d0b042285834195abe28ed32e2995db228a290422831e5f5898a65e632bb193e4cb0d49046f87abc1a1608456632829a578c9826584b0af945be91bc65863ca02a445a24476f632f8cc42dcafba4e632c7f35a8ca8d99065687d7ba8cb1fb946cca1194166e0a0d7208611972442d22172d2aa194195a08df65d26a196195aa384e432c30043ffe0a410b20833843c920a5704eb834dc2d6e1eb777d2b7e971b320cad06db7be963f72b7a505faa3665cf4a0db6dbd2e36641b6e97a5ce92b9e96108a87a4d3d2c36dc1a1e9ba4c3d2c7e4d7749fba5c9d2aee961a16fea4edd2c31e43f5d9ba58bff85cfc3bfe93a4e5d2c28347c72096f0557821e5108993a5853482355db4a0a0d1f1cbf41412deed910fc2a9be3db4b0db905dc85ee5920a096efad2ca095e661b5a5dea0bc2c3ab4b257165906569614d2f224f2d2c7ffc1aae08770fc782d3c3e9e16cf05e7a9e141a1608450656a9e143f261fb905068f8e4191e0c790534b3093fd4b0c015a52833841bc20be10bf087f8414ae095704eb85f5c3e6e0c49053482a74141a3e397e8287d5c106ef0a5063cbd505e68295251ad7826ec112e1ee70f0b8345c2d762a210f238271c16a65e77419085e4d524a0afd3fa56d29614d28b115f98b1295624a2a20e252cb315d14a09bb0fb38325c5e0a3350f452c27ec3e0e1ee751f062297c162dd24f852c7e15fe4aaf25052baec9414d20c794588b0423fe4b1f370534b789516220c7976f86bc97fa0a3e391f90a9c8413761f67064ba1c94106e0a691d5b61c975452bbe16a926ec9614ae3f216a9266c96188a0a692ff7a3d13964b080f6b9462c97fa4a0c45719287cddee62ad24f192f8cc57352c3c5063c9daabfa4b0a577a92b8cc3ba4b0c796084674963e6efd055692c5834106dcd25d994830031a4ba4a16f127d496188ab9a93d65754966142f224ca92c234dea823ab71ad785d9c2e6616bb0bd982ecc2d4e0874d492c2a746b5e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0x9d705bb8327c3f3e085f0b2f8257c1abe8d990faf8342c195a9b24ec6ae25543f9ac8d50f2bac95391ab1fff686a85f5dbf4a0d36e86ac7ffdfeaa08f705fba3664195a0b0effaac7ffd9eaa09df0f3fa3664195a177ee7aac7ffd6eaaa8650bef6dd56193a1fff72aab2d543cba1f2305af833fd932a0db905dc85ee586aa166ee5aac7ffd46aa) (ReplayFast.packedGroup 1 0x400a1b5413020d8f5b8261b56100217090fffa73543d02173105c48295c2f6e0d770fbb827dc3bee1ff70b07b26541b720bb90bdcb0d5414ed9cd58fffb6354148a))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 15] (by decide))), (sz.lift (by decide) (m.upC 7 0 [5, 3, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 19 (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [33, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 63] (by decide))), (sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 54, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 30 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), (sz.lift (by decide) (m.bitC 37 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), (sz.lift (by decide) (m.bitC 19 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 2 (by decide))), (sz.lift (by decide) (m.bitC 19 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 38 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 42 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103)) (b8 : f 8 = true) (b22 : f 22 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b42 : f 42 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b76 : f 76 = true) (b77 : f 77 = true) (b84 : f 84 = true) (b90 : f 90 = false) (b96 : f 96 = true) (b103 : f 103 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 44, 65, 73, 85, 90, 113, 153, 155, 169, 180, 193, 207] := by
    by_contra hno
    have : (neg 8 ||| pos 22 ||| neg 32 ||| neg 36 ||| neg 42 ||| pos 45 ||| neg 56 ||| neg 76 ||| neg 77 ||| neg 84 ||| pos 90 ||| neg 96 ||| neg 103).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 44 ||| 2 ^ 65 ||| 2 ^ 73 ||| 2 ^ 85 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 153 ||| 2 ^ 155 ||| 2 ^ 169 ||| 2 ^ 180 ||| 2 ^ 193 ||| 2 ^ 207).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h44 : (2 ^ 44 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h73 : (2 ^ 73 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h85 : (2 ^ 85 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h153 : (2 ^ 153 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h155 : (2 ^ 155 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h169 : (2 ^ 169 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h180 : (2 ^ 180 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h207 : (2 ^ 207 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h44, h65, h73, h85, h90, h113, h153, h155, h169, h180, h193, h207]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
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
  have b76 : CertH5.Sinz.extAssign p w 76 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (76 : Nat) = CertH5.slot 11 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (11, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 11 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b77 : CertH5.Sinz.extAssign p w 77 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (77 : Nat) = CertH5.slot 12 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (12, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 12 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b22 b32 b36 b42 b45 b56 b76 b77 b84 b90 b96 b103
