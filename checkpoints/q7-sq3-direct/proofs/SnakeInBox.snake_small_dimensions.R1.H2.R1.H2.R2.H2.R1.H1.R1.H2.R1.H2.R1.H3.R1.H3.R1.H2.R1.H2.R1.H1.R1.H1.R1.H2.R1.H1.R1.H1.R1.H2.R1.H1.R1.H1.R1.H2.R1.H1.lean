import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 4496334851)) (.fork (leaf 738254851) (.fork (leaf 1275125763) (leaf 2348867587))))) (.fork (.fork (.fork (leaf 4496351235) (leaf 1275158531)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891)))) (.fork (.fork (leaf 4496449539) (leaf 4496580611)) (.fork (leaf 638797008801739530532833755139) (.fork (leaf 9060786307) (leaf 10939834499)))))) (.fork (.fork (.fork (.fork (leaf 13087318147) (leaf 10939850883)) (.fork (leaf 13087334531) (.fork (leaf 13087432835) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203)))) (.fork (.fork (leaf 78582687194285503361908741) (leaf 81923079708803)) (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 90719709601923))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311895646339) (leaf 108312969388163)) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443)))) (.fork (.fork (leaf 12644987756547) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 109410601984131) (leaf 83022725570691)) (.fork (leaf 109411004637315) (.fork (leaf 91819355463811) (leaf 109411541508227)))))) (.fork (.fork (.fork (.fork (leaf 109412615250051) (leaf 117877573070759544562450567)) (.fork (leaf 1122313) (.fork (leaf 40133315338247) (leaf 22541666164743)))) (.fork (.fork (leaf 40133852209159) (leaf 40134925950983)) (.fork (leaf 40133315338245) (.fork (leaf 22541666164741) (leaf 40133852209157))))) (.fork (.fork (.fork (leaf 40134925950981) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 84122371432583) (leaf 110510650499207)))) (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187435657) (.fork (leaf 1138699) (leaf 14844279480323)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 1155085) (leaf 42332338626565)))) (.fork (.fork (leaf 42333143965709) (leaf 42334217707533)) (.fork (leaf 42333143932933) (.fork (leaf 42334217674757) (leaf 42334217805837))))) (.fork (.fork (.fork (leaf 80999653353768227677749252) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (leaf 119691183188135269071143044)) (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 43431850270727)))))) (.fork (.fork (.fork (.fork (leaf 43432789811215) (leaf 43432789794823)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 96217938927759) (.fork (leaf 120295719893927177397289094) (leaf 1187857))))) (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 114908697059469) (.fork (leaf 114908697059465) (leaf 114910844559503)))) (.fork (.fork (leaf 97316510998665) (leaf 114908697043081)) (.fork (leaf 114910844559501) (.fork (leaf 114910844559497) (leaf 120899075936032527735685256))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916)) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))) (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731))))) (.fork (.fork (.fork (leaf 85222285795459) (leaf 98416693764227)) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))) (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46731190509573) (leaf 46732801122309)))))) (.fork (.fork (.fork (.fork (leaf 83417800140907063963435012) (leaf 83418980840616371454885892)) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 99516071190661)))) (.fork (.fork (leaf 99516339626117) (leaf 122109329903209914249134212)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 47830433718279)) (.fork (leaf 47830836371463) (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)))) (.fork (.fork (leaf 100615985504407) (leaf 118208171548823)) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122712686017380005652349062) (.fork (leaf 122713866609000723063652486) (leaf 122713866717090412655427718)))) (.fork (.fork (leaf 1253401) (leaf 31337759301653)) (.fork (leaf 31337759301641) (.fork (leaf 31337759285257) (leaf 84626873552489231146975240))))) (.fork (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))) (.fork (.fork (leaf 84122774184073) (leaf 119307280507029)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 2080612379) (leaf 1946378259)))) (.fork (.fork (leaf 1946378251) (leaf 3959660571)) (.fork (leaf 2080595987) (.fork (leaf 2080595979) (leaf 3959676955))))) (.fork (.fork (.fork (leaf 1812094987) (leaf 3959644179)) (.fork (leaf 3959644171) (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)))) (.fork (.fork (leaf 10537361555) (leaf 12550643867)) (.fork (leaf 12550627475) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15944730714125) (leaf 33537051025429)) (.fork (leaf 51129237069845) (.fork (leaf 51129237069837) (leaf 51131384569883)))) (.fork (.fork (leaf 85837127663781805736230924) (leaf 86322065875085)) (.fork (leaf 103914386186389) (.fork (leaf 121506572230805) (leaf 103914386186381))))) (.fork (.fork (.fork (leaf 121506572230797) (leaf 121508719730843)) (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 18144022454287)))) (.fork (.fork (leaf 17044242358287) (leaf 52228882915351)) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))))) (.fork (.fork (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731)))) (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825))))) (.fork (.fork (.fork (leaf 35736342732817) (leaf 87046200935750735069642768)) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 123708011454609) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54429248413699) (leaf 124805644050563)) (.fork (leaf 124805778268291) (.fork (leaf 124806046703747) (leaf 124806583574659)))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528088969221)) (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044026257412) (leaf 125906229436549)))) (.fork (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)) (.fork (leaf 1368103) (.fork (leaf 25841275035655) (leaf 56628003282983)))))) (.fork (.fork (.fork (.fork (leaf 56627600613383) (leaf 56628003266567)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 127005875364007) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (leaf 31338833174565)) (.fork (leaf 22542605918217) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 33538124898341) (.fork (leaf 59927477723179) (leaf 59927477723173))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90673421238059478307651620) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059277) (leaf 130303739076749)))) (.fork (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)) (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))))) (.fork (.fork (.fork (leaf 1433647) (leaf 34637770743823)) (.fork (leaf 61027123585067) (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)))) (.fork (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)) (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)))))) (.fork (.fork (.fork (.fork (leaf 129966536164050399005032590) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (leaf 62126769446957)) (.fork (leaf 62126769446953) (.fork (leaf 62126769446929) (leaf 106114751783085))))) (.fork (.fork (.fork (leaf 106114751783057) (leaf 106114751766673)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 131177380490088539141456018)))) (.fork (.fork (leaf 1482805) (.fork (leaf 64325255864341) (leaf 64325524299797))) (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)) (.fork (leaf 103915996995733) (.fork (leaf 134702859460787) (leaf 134702322573477)))) (.fork (.fork (leaf 134702322573461) (leaf 134702859460757)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))) (.fork (.fork (.fork (leaf 131781917195878797998850196) (leaf 131781917195880447467618452)) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 135802505322663)))) (.fork (.fork (leaf 135802505322647) (leaf 132384387839312852956790934)) (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)))))) (.fork (.fork (.fork (.fork (leaf 132386453901671256282153110) (leaf 1515577)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (leaf 67624193450011)) (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138001528610971) (leaf 138001260109979)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))) (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 4362592317))))) (.fork (.fork (.fork (leaf 4362592313) (leaf 4362592289)) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))) (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 8657575985) (leaf 8657575969)) (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601)))) (.fork (.fork (leaf 17248559295) (leaf 12953559217)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 17248559289))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 1109271653573455062324326301856)) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))) (.fork (.fork (leaf 54430859288579) (leaf 54431396159491)) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))))) (.fork (.fork (.fork (.fork (leaf 124808731320451) (leaf 46734412161093)) (.fork (leaf 55530505183301) (.fork (leaf 42336097181701) (leaf 55531042054213)))) (.fork (.fork (leaf 46734143692805) (leaf 55530236715013)) (.fork (leaf 55531042086981) (.fork (leaf 112713432342661) (leaf 136617030286625992909299906))))) (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 56630687948871) (leaf 118210990497927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 127008023044231) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 48933166964805)))) (.fork (.fork (leaf 40136939708425) (leaf 99135754527527676485877828)) (.fork (leaf 99135164195684672269221896) (.fork (leaf 99135754491495030974873608) (leaf 99135754527527676485877768))))) (.fork (.fork (.fork (leaf 99135754527527676485861384) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 138430640403999518663131274)))) (.fork (.fork (leaf 1679437) (leaf 51132458688581)) (.fork (leaf 59928551710789) (.fork (leaf 42336231399437) (leaf 51132727140421)))))) (.fork (.fork (.fork (.fork (leaf 59928820162629) (leaf 59929625501773)) (.fork (leaf 59929625468997) (.fork (leaf 51132458639373) (leaf 100344827939109294114947140)))) (.fork (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724)) (.fork (leaf 100344827939109294114947084) (.fork (leaf 100344827939109294114897932) (leaf 130306155323533))))) (.fork (.fork (.fork (leaf 121509793800333) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 61028197556295) (leaf 61029271330891)))) (.fork (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929432590) (leaf 1712209)) (.fork (leaf 62127843434573) (.fork (leaf 62127843434569) (leaf 62127843418185)))) (.fork (.fork (leaf 62127843418129) (leaf 123709085556881)) (.fork (leaf 123709085524113) (.fork (leaf 140244250521373594172883144) (leaf 102158438020456222074355730))))) (.fork (.fork (.fork (leaf 140848787191137255437123730) (leaf 64327672078421)) (.fork (leaf 64327135043605) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)))) (.fork (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164)) (.fork (leaf 1761367) (.fork (leaf 65427317907539) (leaf 65426781003847)))))) (.fork (.fork (.fork (.fork (leaf 103367511405016791359471638) (leaf 103367511432038939215052822)) (.fork (leaf 103367511432038389123694614) (.fork (leaf 135804653068487) (leaf 122609976533143)))) (.fork (.fork (leaf 135804653068439) (leaf 142057860602721072089546950)) (.fork (leaf 142056975131983386175389846) (.fork (leaf 142057860602721072089546902) (leaf 142057860575698924233867414))))) (.fork (.fork (.fork (leaf 142057860602721072089448598) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 66526426882133) (leaf 48934106603545)))) (.fork (.fork (leaf 66526426882121) (leaf 48934106505241)) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426865689))))))) (.fork (.fork (.fork (.fork (.fork (leaf 66526426767385) (leaf 103972048137830297584173080)) (.fork (leaf 136904298930391) (.fork (leaf 123709622509721) (leaf 136903762043033)))) (.fork (.fork (leaf 136904298930377) (leaf 123709622395033)) (.fork (leaf 136904298930329) (.fork (leaf 142662397276985583665217688) (leaf 138003542139035))))) (.fork (.fork (.fork (leaf 138003676356763) (leaf 138003407855771)) (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 139103322218701) (leaf 123709890863261)) (.fork (leaf 139103322218653) (.fork (leaf 143871470688569400049107100) (leaf 1826911)))))) (.fork (.fork (.fork (.fork (leaf 69825364418639) (leaf 52232641437727)) (.fork (leaf 69825364353055) (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)))) (.fork (.fork (leaf 123710025162911) (leaf 140202833862815)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123710025212121) (leaf 123710025212113))))) (.fork (.fork (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)) (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216969867424)))) (.fork (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 7181475939) (leaf 7718346851)) (.fork (leaf 6778806339) (.fork (leaf 6778806307) (leaf 7181492323)))) (.fork (.fork (leaf 6913024067) (leaf 6913024035)) (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))))) (.fork (.fork (.fork (leaf 7718330403) (leaf 6644326435)) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235)))) (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205)))) (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))))))) (.fork (.fork (.fork (.fork (.fork (leaf 128108474425509) (leaf 134706081079523)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 146289027247455171178430628)))) (.fork (.fork (leaf 1892455) (leaf 65428391780451)) (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876743))))) (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 108203214782563847118569510) (.fork (leaf 131407277777123) (leaf 135805324288227)))) (.fork (.fork (leaf 128108608643271) (leaf 128108608643239)) (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567)))))) (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 62129454243881) (leaf 66528037642341)) (.fork (leaf 62129454227529) (.fork (leaf 62129454227497) (leaf 66528037642313))))) (.fork (.fork (.fork (leaf 66528037642281) (leaf 62129453998121)) (.fork (leaf 136904835915977) (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 147497805479605312215908520) (.fork (leaf 1925227) (leaf 67627280851043))) (.fork (leaf 67627415068771) (.fork (leaf 67627146567755) (leaf 67627146567723))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))) (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174052606756505026732)) (.fork (leaf 148706731317236538923385004) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))))) (.fork (.fork (.fork (.fork (leaf 149311710749391465442230478) (leaf 149311194236051052899713198)) (.fork (leaf 1974385) (.fork (leaf 70926084202605) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (leaf 111225344864161882050265136)) (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))))) (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109))))))) (.fork (.fork (.fork (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909)))) (.fork (.fork (leaf 68727329300565) (leaf 68727329300533)) (.fork (leaf 68727329169461) (.fork (leaf 64328208916533) (leaf 112434528969722038816768052))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028021) (.fork (leaf 136905641205941) (leaf 139104664461493)))) (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 66528440279127) (leaf 69826975162455)) (.fork (leaf 113039213253971786519593046) (.fork (leaf 113039213253971786519593014) (leaf 113039213253971786519461942)))) (.fork (.fork (leaf 113038991888536552793096246) (leaf 113039213249465437307715638)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 151729562424653919393988790) (leaf 151729562420147570182111414)) (.fork (leaf 2039929) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775456473) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122))))) (.fork (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8523833451) (.fork (leaf 8255332459) (leaf 8255332411)))) (.fork (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)) (.fork (leaf 17114833147) (.fork (leaf 16980599027) (leaf 16980599019)))))) (.fork (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816747) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846250203) (leaf 16846250171)) (.fork (leaf 1252872095844639916863203786938) (.fork (leaf 2072701) (leaf 68727732084845))))) (.fork (.fork (.fork (leaf 68727732084829) (leaf 68727732084797)) (.fork (leaf 68727732019261) (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)))) (.fork (.fork (leaf 139105067245789) (leaf 139105067245757)) (.fork (leaf 139105067180253) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2089087) (leaf 69827243729007)) (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455)))) (.fork (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)) (.fork (leaf 141304358985951) (.fork (leaf 140204578889967) (leaf 140204578889951))))) (.fork (.fork (.fork (leaf 140204578889919) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041)))) (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809)))))) (.fork (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4334095) (leaf 4342019))))) (.fork (.fork (.fork (leaf 4366867) (leaf 4243717)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4292881) (.fork (leaf 4342033) (leaf 4227349))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4243733) (leaf 4260119)) (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505)))) (.fork (.fork (leaf 4325657) (leaf 4342041)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))))) (.fork (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4243741) (.fork (leaf 4210975) (leaf 4260127)))) (.fork (.fork (leaf 4227361) (leaf 4325665)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983)))))) (.fork (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4309289)))) (.fork (.fork (leaf 4358441) (leaf 4210987)) (.fork (leaf 4292907) (.fork (leaf 4309291) (leaf 4227373))))) (.fork (.fork (.fork (leaf 4243757) (leaf 4292909)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4276531)))) (.fork (.fork (leaf 4227381) (leaf 4243765)) (.fork (leaf 4276533) (.fork (leaf 4358453) (leaf 4227389))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243773) (leaf 4211007)) (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929)))) (.fork (.fork (leaf 4325697) (leaf 4227401)) (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))))) (.fork (.fork (.fork (leaf 4342089) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4292941) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (leaf 4211027)) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4342101)))))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4243805)))) (.fork (.fork (leaf 4211039) (leaf 4260191)) (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))))) (.fork (.fork (.fork (leaf 4309347) (leaf 4358499)) (.fork (leaf 4227429) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4260199) (leaf 4227441)) (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4309361)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358513) (leaf 4227445)) (.fork (leaf 4243829) (.fork (leaf 4211063) (leaf 4260215)))) (.fork (.fork (leaf 4227449) (leaf 4260217)) (.fork (leaf 4276601) (.fork (leaf 4325753) (leaf 4358521))))) (.fork (.fork (.fork (leaf 4211067) (leaf 4243835)) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523)))) (.fork (.fork (leaf 4243837) (leaf 4211071)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))))) (.fork (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (leaf 4563499)) (.fork (leaf 4424069) (.fork (leaf 4440453) (leaf 4473221))))) (.fork (.fork (.fork (leaf 4505989) (leaf 4407687)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (leaf 4489615)) (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506001) (leaf 4424085)) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703)))) (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241))))) (.fork (.fork (.fork (leaf 4522393) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4489629)))))) (.fork (.fork (.fork (.fork (leaf 4407711) (leaf 4456863)) (.fork (leaf 4489631) (.fork (leaf 4424101) (leaf 4440485)))) (.fork (.fork (leaf 4473253) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723))))) (.fork (.fork (.fork (leaf 4489643) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4489647))) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424117) (leaf 4440501)) (.fork (leaf 4473269) (.fork (leaf 4522421) (leaf 4407735)))) (.fork (.fork (leaf 4456887) (leaf 4473271)) (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4555201) (leaf 4424133)))) (.fork (.fork (leaf 4440517) (leaf 4473285)) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))))) (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))) (.fork (.fork (leaf 4506059) (leaf 4424141)) (.fork (leaf 4440525) (.fork (leaf 4489681) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303)))) (.fork (.fork (leaf 4473305) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456927) (leaf 4489695)) (.fork (leaf 4424161) (.fork (leaf 4456929) (leaf 4489697)))) (.fork (.fork (leaf 4522465) (leaf 4538849)) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (leaf 4424165)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4506089)))) (.fork (.fork (leaf 4424173) (leaf 4440557)) (.fork (leaf 4489709) (.fork (leaf 4407791) (leaf 4456943)))))) (.fork (.fork (.fork (.fork (leaf 4489711) (leaf 4424181)) (.fork (leaf 4440565) (.fork (leaf 4473333) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (leaf 4473335)) (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))))) (.fork (.fork (.fork (leaf 4522489) (leaf 4555257)) (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723)))) (.fork (.fork (leaf 4555259) (leaf 4424189)) (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489727) (leaf 1204235)) (.fork (leaf 1138707) (.fork (leaf 10200743947) (leaf 286731)))) (.fork (.fork (leaf 1335307) (leaf 1138723)) (.fork (leaf 1335435) (.fork (leaf 11543085067) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 12080021515) (leaf 12214255627)) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 14227767307) (leaf 14228217940)))))) (.fork (.fork (.fork (.fork (leaf 14362001419) (leaf 14362435670)) (.fork (leaf 1794059) (.fork (leaf 15033171979) (leaf 876555)))) (.fork (.fork (leaf 1925131) (leaf 1138795)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803))))) (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739)))) (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11677319187))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678146606) (leaf 12080021523)) (.fork (leaf 12080799796) (.fork (leaf 12214255635) (leaf 12215017526)))) (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291))))) (.fork (.fork (.fork (leaf 14227767315) (leaf 14228283476)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067)))) (.fork (.fork (leaf 15033171987) (leaf 15033589856)) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331)))))) (.fork (.fork (.fork (.fork (leaf 1925267) (leaf 942099)) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))) (.fork (.fork (leaf 16643981331) (leaf 16644202616)) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 94568200896536))))) (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (leaf 13087473688)) (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 14698086424))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201423896) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11543085091) (leaf 11544059948)) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))) (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 14227767331)))))) (.fork (.fork (.fork (.fork (leaf 14228414548) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (leaf 15033720928)) (.fork (leaf 876579) (.fork (leaf 1925155) (leaf 1335403))))) (.fork (.fork (.fork (leaf 1925283) (leaf 942115)) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))) (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 116559775957036)))) (.fork (.fork (leaf 117659287601196) (leaf 14698250284)) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 11543666732) (leaf 16308863020)) (.fork (leaf 136350985551916) (.fork (leaf 100067235512366) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 116559910174766) (leaf 117659421818926)))))) (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 12080144436))))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 117659824472116)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550848566) (leaf 12214362166)) (.fork (leaf 13087719478) (.fork (leaf 116560447045686) (leaf 117659958689846)))) (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 12214755382))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971)))) (.fork (.fork (leaf 1597627) (leaf 14227767355)) (.fork (leaf 14228611156) (.fork (leaf 14362001467) (leaf 14362828886)))))) (.fork (.fork (.fork (.fork (leaf 1794107) (leaf 15033172027)) (.fork (leaf 15033917536) (.fork (leaf 876603) (leaf 1925179)))) (.fork (.fork (leaf 1532011) (leaf 942139)) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))) (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (leaf 1597555)) (.fork (leaf 1990851) (.fork (leaf 16643981379) (leaf 16644595832))))) (.fork (.fork (.fork (leaf 117661971955796) (leaf 14698578004)) (.fork (leaf 123159530176596) (.fork (leaf 14227955796) (leaf 15772319828)))) (.fork (.fork (leaf 14228021332) (leaf 16309190740)) (.fork (leaf 136353669906516) (.fork (leaf 14698594390) (leaf 123159664394326)))))) (.fork (.fork (.fork (.fork (leaf 14362173526) (leaf 15772336214)) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 136353804124246)))) (.fork (.fork (leaf 15034179680) (leaf 1794155)) (.fork (leaf 1794163) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xa6e47ff94ca1097a074503ae83c580f288f2e03cd52d98248a29b91ffe531d4463812640e84075c03b623b780ee54b661ffe52fa451b83a5c0eca078c03e503e580fa007d147d303e9c0faa07d6056312a200fb0867102fc812f0a5fa8a8e1e4421664a604373429808ef682c0ce4f96b2b12dd0da44a8b1eff3f7442cc8fe465e142df9a5c252f345d382fe80fc207fca59b0a6e6977a3c781e6d4b2ea5d68ecf076f83b9a966c3ffca5cc0fef03fc83efa966d4b911d5f4b62a5c48618a5b1117ca5790a6e47ff821f80e820744075321d501d5c04f6a5790a6e47ff94b290e9c0ecf078f01f741f7c87e103f2013da94cc29b909ed496e09ed4b2222f852c74797cea9a962a2fea92dd4b0d1fef496ea5828edfa4b70fff295f03fbe92dd4af10bf33f9ea57087dd03fa81fda92dc1001a56a840d9fd305be694ea2e3c1f5c07e5056312a200ffc8671294f81e0912ee05a6051b02c189b6e05f91fba2b5a5896e86d225458f8f82fc8dba1fba41001a53288160753d25b82df2323da4d485c605fd817f817fe076e03ea01f880b800b87293f01e0112ee0ac6254403fe90ce205a6051b02c180bf23f745680b2b6897b912de95100ffa4338812f0160c05f9021d018557ee886bd435f235f90b320ce6033a019d80d300d262014900b26a2d49a11f2f496ea4ba525b4200216f90a940a96054b81530080a040802fcd25a8200210300bf3492214dcd25729238fce831f019c414dc84bc292481df10a28043a284e267cd0d908ce6035282c18567428da4d354912921c145414dc866d9fdd07459fcf0a6e6901a33580cda0a7f02a0867cd0d9086ca4673019d80d0406910352819d41ade522f446381d040ebb4816158c4ad91fba21664a41084bc2911948880ee8075803ec83fba76741d529025290ca43c521d43b94eb787674eac820021245a40a8464023281d901dae520a4242028d8160c4d7f165a340f8896ec1f3036901c601c6f25860eb49da9121f0fff075301db0160d3a061dbd3ade08008fff28f32205c118e0764076703b5c0ed88ede03b9012f014dc8ac625440fdd10ee8d09c42cc819c40a224d274543814500a24075a476321d859410b2d20802849247ff94719104c0468023481d740eda87700773812f095103c8843baa16640ce251c7075b33969146c06e64374a36780daa0e07039c83b1d5906257d431d4df3859f076985bf219211ffe518442e902e980ca8065503aa03cb8172e0b9e032901fe109780ac625440f2211ff68599033893b7c14dcd1aa428a010e8a18a858180b1078168ca1431514dc8612028903e390f78d19646cf01b380dd437661dcfb07cc0dd08da7072b817f0a32a191a99ea863aa13d058107ebae1a870f6059a02a881fc5401a1ff442ac83e399e56863a021e133d51b3cb8ce0924864847ff9455d169e05a803a903c980fbc07f4425e12a2079108fee42cc819c416ec87224723a1c911b3c06d206d381b381b9e06e028b194560a2c48eff42c08dd989e2503660a301f12a2b00eff45830dd98123e84906789081d58a2404f90f4b0b3e0fd350fc2862a14449fd250fe425e0f09c158c4a8827f421664a2948b06a0130492453721921a26a8520029083ebc0fb28671028a014481dee87c047b7344d86ecc07ce42cd03e7d0c7499fa94153bde14dccece4338944b98968bca0687087368249229b916fccc7d428a014480a8a5112422e144457eb09167036901de50ef48718071b839bc97c685881f28af2c00c74361a42400d98c172c344b127d511002c150239fac2ee940da40dcf038c038dc1cde51065df58fd356bbc2df90ef2877a65f1b30ad6c34863a02f6c07d87ff83a9a6b9416048b5e50c6428893fa49fd484bc02c30161495104fe842cc94024a1da8fafa0474ece4338829b916fc8648686ea22f89ab6861d02e602e7c99ea8d9e028a01b386ecc3c1a14dcd0d9028a03c1a811c121016fc86485c35126c070f64f1f67cf22a1c09f0061d030f01730173e4cf546cf01f210dea0e0793594feea13950c327f4d0be8200210241d2c075425c65083a85ca3b380f980fc627f75083a827942d91dbd413a16fc864847ff93fb8a13886000300818080caa07f847fda12f00ce250a44219102080f02c56d6ecd508403c0a28d843e284f928430f4f87eba16683f8d40eca09c5097425e81d127f5c3ffca1068e96078b83e5c0f9807d243ecafdd10978067102cc94215146c3c90427c81e85160d144a1dee843a81050fff284003a9a80fc12f0a0e4854a03a681e380fcc0fcf5fba219c40b320b06228903d1909f33b4216fc8648682ea18741d5c079a03f201730173e0ffe5fba219c40b3244b4421913ce8a0bc8a361bb32408e67ad02087835290c080085be6828a2a58152e054c0202810201f9c86710583500f856312b6606d41665fba4100109228fff040b810300930075c03b203b380ed887721fba212f00b3241e25aec81d696ecca0ef5969040047ff816048b5e5030440b81d700ec8076c425e0161a804540b9097b3fae1ffe5022478b83e5c0f9807d247d78fdd10b0c058502cc8d0d67ebd4081097940761ffe079407df4d7282c312b64080085be606ca1528152c0a9702a601f90080a040807e7219c4772e8a3603be210e8759486068b5b34359e8f04004248a29b908180464023283b380ee407745fba219c478c4caee02cc935fd0d7c843a0487a19d097a0853c034e939550a340c3e109d0761a5442bb3c160ccf361e3d3aa670f73cd6158d2d1e791135ca10fc0742074b81d541d5e0a6e427b02c1870f64a880537280349e624c7f4537229da716c124914dc864867dba12740ca007d94338812f0401a4bc5077ba28d80f9c859a02a883e7d95b44eda5e482367809f00e2f038d01eb10b104bcc453f8e1a80f808ace42accaef853733b799d6e06711c35126c09f5c91c5028a40d6825e13e78401a3aae26a2a7c690efccbe342cd12b68896e86d2038c038dc1cde058898050a3626a2a2a1c9f2e200d25e610202755429b914fc0538053b13d98401a051227c62dd9941de4ae898a541f3027c813e09ef4859a02a88d8e90800bc625cf5a2adc0d7c8baf0302010390ce847624264c5b587a3a3e190f708f5e4607876202042c022436901af50d7c86dd06df8391c19cc067402de21a540d3406989dd50a6e45bf335e99c24cada201121af5117c0ce6035b0803498a4051216bbab5d518ac1021431501b4836b80dd7073b907ad9db806e652beb3b5d1b3c05ed07038d4842884100516fc8a9e02a8017340ba04b4d675b819c4401a4efc03bea28da698ceb090d9c8d9e039b10a4911e429b91ffe076c26b9229fc33e686c8467301a440d4b3a060924861207c7218e811fe2775448fa24dc0dd0a7c106d391734323412490c90cf0c45a7816a095100fee433882dd91c8e86d210069035914dc8514028903bfd0f7490210f890b7e432422b1895103a11677ab3bec9dbc86712693a18700c3a065122fa03c19238a1c8780b10faf03eca19c495b40f9f42cd07ce853733bb50fb286711e48080341dee851480b14ede625a019c66b8c10019dc804e2426a813182088eaca08008886044701181225928320a303e3a0eb207749d9d072666bb0728838e81c8816bc16f668660646439ca1b540dd20490672e091fa6a2a14603e143ff81f9e0ffb025e045f09d6e4ec04219017e47ee8c51e4537214509472898a14dc85f91fba307790a2205140289089896cb7169e14dc8a7f0cf9a1b210d948ce6033b01a440d4a067506b7877140b053a063e3939de08028b7e47ff813040984098604c381d180ebc078d079381e550f300f37040f810440b9c05d1274a216640bf2f2220bf20a6e6740216049510079d4338812f07f70200d263fa14440a284d5b477721e29117c4b43259b07909006cbd4a73eb2cd50a301e2a9cf68671966b4b35431f139d913ce04bc9ab70a6e4563017e49ccc85140777225dc30543f74673421b48896e079242cd0790838101c16644412f099c884f9027c01e151e1c8b06085687620401aef8a0802a5c40925040142492233c08d03cbc1d6d4e4d474b83c580f9404bc1fc892ed195e21f3695b245d00200229b90b7ccdbd4288829f814fe0a76271ba2a58152e054c03a701d981d9e07e007e381014081004bc772f0a6e66df938bd0e8404bc028a017e49afefdd29c2487550200229b91ffe051402fc8f381603a3fb8119d0f189401a06bd435f233980ce80d86033c81b309c28858e1b1d21685156c498e4563c9c483a8a166874fc16f9191ecdff45fd82ffc1dbe05c005c3874b9097806bd435f335c519cc0674027c87af10d303cf81e9d0a6e428a0144809784ada02fc8f51d8008386a2576080349be28ed642cd0769a6b8a22f809f04ae825708f18976aa06bd435f233980ce80695034d035dc1b0c068a036101b309ba4077865e8a307c7efc055a257887fd10aa40aa6269c24dfd08a489ca0b7ccd7a56bbab5d598a40c1f0810a1b481bae3b9f4374a1b540e72064563b1218b8175e05ca5cf5b3d48757812f26dbc16f99b688b8f0757812f07c944ada03f932bc43f64100114dc85be66d022a58152e054c03a701d981d9e07e002028102009783b97451b01df108743ac743363acb82df2323d9b0e8bfb05ff01d540edc0edf025e017e48b9886bd435f235f919cc0674033b019c80d540d2610068136980524d5b602e9ebc82fc935f10e843f74425e135fd087424b997a1075a451b12b6965a4e1ec401b31fe146c4c70656d013e16b3c36780daa06e6036a3b9fa5444a0b82df2323d9766863e26ada2e3c0b900619030d030d8186e0c9603ab01dc475580b0702fc8fd296dd00782661732b696b4c10010b7ccd4a26a321528152c0a9702a601d300ecc0f1e03e501f80080a04080537213da4d3412f41e2c078e1d564ad988be0100516fccbc22693a2a780aa005cd02e8017e47ee899c903bea2b1a698c10010b7c8552055301729081c84d19a514d2a6697218e83e1533d51b3c071a257787c283ee32bc47db41832618c100516fccc7d426081308130c098703a201d701e5e081f0208817380ba24ce442c0933d00f2485f90200216f90c90858625740e1ec0ab4233a100682b390aa40aa602e5210390c1804d02618a18b80f14ccf546cf0381c0e74050e66610f1b00a5a06564787232b808a484b20c25339a0f2085f91fba22cf81ddc8ac62659018480f14cb43447f8287d77649ba01c0f072a039b285e9fd821b481b8c06e506e781c080e0a0e6f264da121009248a6e428a1331533e686c84365233980cec0691033a835bc3b8a3f7f078721e290a624cc44286a12c412beeeee9941330e0a626c7a0b05330218de0a660a1d4cac42f9077150c8c86b646b7a1ae519cc0676033c01a081a1e0cef08f04cb1831d078a83c5218e80f24cbd2459b8790a63f102e41e1cc65c204012ba08050078543c421e29149e05313fdf34384677a19e00d721dc57f410492477733239087c091f424828758968204765fcd0241d408c895f7f2705f90c1502c1899104c8042194b468249229b90a24078a43c42ff3c127c88e67f9b40b925ecc51ca05cc9f1856302c1897c445d0263821da198e8075a459f4bb582fc92bc4985ccada0ed54bda26162121098d6cada976f04924537217e47ee8ca941c3d88ce895d04c521bb30cb1896682d6765e6214485aeead754810a1b481bae0709071f024f90a643c67677104004367236780e6c4c3d456382ad8931c855a055b82ebc0c0807e8420731d898ec004c9061f067cc4978aedd0bbb040042df22b390aa40aa602e5210390bc8060c0268095d90c5c05ea65a5af20035e4fec17034f35a98552ed60b0b17da97c685f902c712b687f6086d2038c038dc1cde05880537321480efccc031fdc1302c0800a33a180e8f1896c7486bd46bf22ad8156e498e4673019d8081c8d1f06933fdd8537229fc33e686c8467301de90d4a48a96c3510ad053732f3114fe0538053b126c08044b86a03bd2d8e90d7a86be431d0d86919cc06740323217908c048695034d01ad81b0c06c80366018d016be0c1f24c72fdf87420bd163c0302ee978685f91fba2b40595b43fb0436912a2c3e3417e6461c67cd0d908ce6034881a9409b2c84a09b53c2978bf49871dfd0a6e42ce9261c0ed5214a81b699f3436421b2919cc06760348bf8c853721452428417e632441e301f2c3aac03e6a2c18976a8b3e16b2a16681deccbb41077817e62ff417e5fba5261c7cf52da908644b6925d6a1f2895101f6214dccb9807e701e700eb0077407e783fe80ffc04f625d021604933516ea7f6086d203688dd980bf20b071c3d88cea4c541001972a840d951105be65c922e3e544416f9971e85c695114b4d25c312e290800881695114b8802fccb848537227ba5bbc100108192a22951084004537216f9152c0a9702a60101408100b071d28213d80b40edc60b083bb91ffea857d0d6c8d6f435ca33980cec0678033e8343c19defe8696d08f1e966b040065b22103495101e7214dccb4d25aca3f1c1f9c866d05f7813d896b4384b0ef90b07941b4a88053721d600ee80ffa03ff01f60160c04f622dd212100bf326460a944a881f9f060c02f5230b925b835de95112b660f20cb3643c5223fc0c7497220b0c2542529728a912d3686d2047f811f443ac0dc61fca0476a5788792a544079da04da1b480da20dcf06f701cd41cde0490448fb2c990b1c45d364c3817c9e6b52c25150c4b195384a11f008fc06ea46eb2a0191b3c06d00637916c196b52c5865c28a4f8125049243242115811ee04b114032cb591b3c06fc039d088200cac865d8b770401597212c0114ce0456047b8f37c104e841d117f04924324224f965c286ea4376a36780daa0e0f039e015250a68065662dda18a5b45417e40b34fdd211fe87620d04b829833506886013219e01b2e67ce0d6c8d6f4673019d80d7a06ca0cf9bc62836421b2919cc0676035e835bc38d8ff1a0b1d261e080085be47ff812f4097c097e04bf83a1c0e8a075d078b81e381e4c079443cb03cb80f32079a03ce219c40bf20a6e48be12af114fe19f34364233980d22ea4e09780a6e5d1d12ad179048a76058308321005c2c18953e3a934348a349919cc067606bf030bd9552843a8b95077642d303c7d7544860602cd083300f22878664de07898537214500a24077643c4a3c3d0b4c0f1f654901e450b34ea8a0b0a3c1d69d108ff031d1282193fc0a661bb30cb19b3741c601c6e0e6f8bff04004537216f90c7c066d05f7929e9097c097e078b01e580f320a6e576449a4a53c2bb1dfba529d95d5afdd28bfa4a652534129ad0ea43f7442ce01678160c0a6e427b4a3ea5310fdd10b3d077e1ffe07d0253107d187ff83b5c0ed884bc252fb28e83e7445f094b40e8603ad03bda52152954949e88c703a081d96529421f80e840e9705830f2210b3d16e2945e4a382521929251d9c0f9694854a4743c64a45a52121d7079108599947b0b068b5f3f7442ce01678160c45cf14dd4a201fba3283e4cec1679e445283e2d3c2df90ba805d5075701dc80fac0b06250e128aa25a41604933e4a2743b901f5a2ed410c814dc85158a3b4a20250fa16e07ee8859e07db01e42507d1405e445286d1f2c49a342ccbc888537328551d9c3f7442ce0167a2e7d268d0b320a6e5feda1da10a2af00e200cc5b181dd05a075a13ccb115d49e07ee9063a047fc9fe85bf218e811fe49fe1bb30247d8ba686e652bea17b5a6b42df90d9c8d9f52bb236780da00b96037301cd80e084762448f21411641c42a423c00a6e4647afe2c93500c2f4617241340c1a49e348280196880764f32191e864d5fe62f9e85838e1a870f649b007ff8b7ed0b1c3c62435ea1af919cc067406c3019e40d9849cf1d2bc0d68537229d8390e040047ff816850aa23a571b1d2e7ad156c0ab703020e8400c68040e5440a1324088d26960c7408ff0298926d06ecc32c6139329c85b244367d4aec86d003821e0382df2323d0d64bc0f1acd0401450f2143910bc269e0d44bf841a8f0582772f08de0839051541570bef1fba2bb1c5d5b26768b5e8bef0eb10bef1fba216822d3c12100bf245af1fba216808106077407fd01ff870f6233a08e2c98a82df2172973d69ff11adf2262232e1213606b4100109228a6e431f123e1081808c7024c012640ec8076e03b8813d80bf23f7464b8a1c891c8e8d9e0369038bc0e35258a92084966439d239dd0e788d9e036901b540dcc06d10376c8fba4aea1b480e300e37073781da1167c075a62ff8ec686eb8377c1c7c0e7e1aec812490c90875a43b4216140aa2233a248d125190ab21ff442190cb18127cb2e742da019386c5c3b1a092486486492a1b391b3e8da646cf01b401b4e0736070f038d80e3236c642c4124a50b680b6705b7824f90caca09219632b21408ba476242552db0c09182cbe0b2cc602023e91b69acb412497942b76603732cb181b3c093e471781c680b68047d5e650a6e45bf28029117c04f8060783afd183e0615435ea33980d9019f320ef214480ec28ec6431d0d4846a8c891f45cb257d83932393d0e508d9e036901b540dcc0dd7036a01da1167c3ca10eb546d443690375c1bbe06f806fb81c241c7c0e47073b839f80e804849439b21ce51b3c06d503670371c1c0e070e071781c680e4c06e902fc916bc91ac8a3707cb81f501f5c38ec44f3c7dd8537213d890bc48cf43e50fdd179431966080085be6464a2a58152e054c8d813f7464632f28635052311794319d29184bfb8401b049245bf219219154b6c302c28f284915806564657018a40cb8062a05d722dd90bc805b4049f224fc554446ff119d46ef83242193a452416164544179238641921912a0656463702d9c16ecbca1024922df965ce8588049b86c81165cc6da42b002f7809048a660cd50a6e46570f28490fe8a7f029c014500ef4a33a1e312c07450d2063a035ead8e919cc0559055b036180b10063420030595a05c81001092485be6436824f942a88c06232e0136509b4c0492437817292caa465d081d06b651a00d6f8324216d016ec8cbe032f1197009b284da42670131090c04656431d12de827c8e391f814100509248a6e4467811a00eca0ecf076f83b9879780eb6421d014508172465c119d1016109b284da4cf9b01263864124914dcc5d02415a12780eca0ecf076f83b98093804f602fc8161470f6233a1006920d80c8a863a1d8f0a6e5973a32b80c54076943b1215440a243ac7606b22ada38d4124514dc8b7e4647a19218fca8a37028e014780f940fa603ea813d80bf207cd5fba22cf81dec858502a891f9d187c47fe24068195918dc064645df11b798dc03dfe09248a6e4324219740cb8062a05bb21ed90b6805121b9e8c5f1127c87a04235296482df22df90864200d57141174d0ce48cef5b6182ef819cc0678236f21ae80d7205e405eb017298ed0860402eea18a809901eda0c8a863a1eff0a6e63e623e5c0fa80fae1c76213d80bf20a6e427c813e00f4287ac5c3d8307c46740c0f0ec40803477c48a7f053b01450603a44c26c7505f90537216f9191e84f623cb11db5171e061903f62fdd1167c078263de019150c743e3e09248a6e432431e700cac8629065b819740cb8062a05bb21ef50b680512049f31e888b8088970255211c809f246065963213356ecc90231bcd043219632b8a0150e0f8f5b61c76985bf231b80c8c8bbe236f31b807c7c16f9191e864842e302fec0bfc0bfe07eb317310d7a86be46bf233980ce8067603390355c0d540d26100691dbd8ef8065645b382dd90b54dafe08008a6e4324219700c540b7647bba2d7c0a2404da457fa15f5131ee30e0c8a863a0f8d040042df2eedc8ea2fdd211fe9c9a0c9086565973a2d9c0cd48a87658d0c8e55ffc6de82df21b210d948ce6033b01aa40d7406bd06b7817290c080615457b0e2d10b1240f60c90bfb8119d080348e6e86380637018e80cacc741206b267cd8e188f86455b01544ffa429b914fe2bd4428a0c0740c54363a5cf5a3239175f1b7a14dc8b7e4324219190c8a8c3e05df11b790bc846f8424211c648e1c8a7f053b0af51603a0f8643150d8e978c4b9eb432b21af90c080660033a0cb350d9884ee8e1867ce09248648637001959195c065c05bb216d0127c893f237f91c3033e7035a0d9086c94365233980ce80676034881a401ade04da426ca773c8bf8134a14dc8a7f15db2a2050d7a863446730d868537219218cb0c6e0032b218a88dde8512028a0779a32e0136909b2c6e6459f101610f7099f34858b053820021df90ef2855115d6a10a856742d9c14cc447616fc861205d7284c42fe4100518dc0b6702caa2cb910be15860da20dcf038281c601c6e0e6f08be017e48b5e46b04219010010b7cc6bf454b02a5c0a980ecf03e503e5c0fc118e68b9c46ba4773010e88c061e0a401a843a235a0fee11decc5ff1eff040142492233c09203ada08028492453731a79119e046803b283b3c1dbe0ee61e5e03ad90a280769459f0f0f9c4143f59167c1e028c8604924537219218d1a8a370290014841f2e07d407d703bdd0a28465c026ca133836421f02080085be632411a15152c0a9702a601f2a31cc100108028a6e5fba319d514fe051403bd23bd80f043fb81f28a120470d4301d1b48b63aa339adba03c1410010802c6585f28a1204104e8414232c902e4081cc65c026d213658cbc8ce6035281af48bf88d6f433b01b2a2dcc1ad8467517f20d228ce6036446559b9a0ef683bd22cf87c343dfe32a467cdc0ac3cfd818299f3436421b2919cc0676034881af41ade04da5d5304d982df217180f00bf74459f0fd6a320b17fc3e3410010b7cc638454b02a5c0a9807ca07cb83f1ddda410056ecc091f4248223fc11fc05880413af2c011ce041d15ea01f0014dcbf7460c2a95798c0a8cd70336014f40dd486ec46cf0369c0dbc06fa070781be41f1e4614427c829584060854954e908bf87bf8323d0c9a86c846cb312f519cc0cee027401ed51e7e8d2f0697013150bdc13e44e7c19215e6e195a8bfe3e3e16fc863802f60595847fbe519bb33cd685f7c4b88200216f9085404d00567217702e54fe9c7834ef0e160e0a6e427b012490ad845da07ff219c40c8a87364737239bd0e728d9e036801b480daa06ea038f01c241c8e06e9048fa955483cc89374f830a6e4336817e00a2a387b1e0990785d074bcdc5c50369b6d8d05f98b5f0515816f22c08b990e570bf905be5de30c8f8647a17e409b086914693233980cec06c806bf067cdc16c16f9191e8c3703deadcf43d44affd101c17e62d3c67cd9e84e1ec7826059c8b670d76061f05dd85372145605ace06873bc1c802db43a9c0eace126080085be454b02a5c0f9407e0758f08af1fba3146d08640a6e62c0a29fc0a700515113121f250f3a077407fd81f606ecc8d9f4368a36990da006d206d3838d81bae0e77038c82c184674301d1e3121af519cc2fc442c7023fc6c74855902c438fc8537315e90fb0b3bb4336833b80d7105d614dc8b7e432431591174e06000300818081dbc078147fdadd990cda06d1436902c1c8172451207a7a13e471d0409c0f6504004248a29b98a608464023301d70101c077443ad219b40b38376643b521b390da2a0ef46cf01b480b0208be022e822d80df406f81e3121af51afc8ce6033b0347c0d6c06c806930136509b484c41274114d909d036cb426e8263880100ebe5e23076182df23afd49c08cae1b78a2dfc269416f98a3c99f3436421b250d948ce6033a019d80d2206a50348019d41ade04d9426d27740160d032a160c3fb8119d40d68537314450eb8078c03cea19b40b38059e028ac0b89fecc4618537313c88a08c507476f03e9c1ff6866d02ce0167a05c429b983bc866d43f545020583450087fda16787ebc29b983bc866d03ba03c1d0fb0384b4cf9afee009f004f9100681ed133e01eaa08008a6e42df2144414fc0a7f053b0145444c4877407fd81f60709684f8027c82c187f70233a180e81ed10f5490a90ec4102f1401a0c1f035ea1af919cc067406ab835dc1b0c06c8034501b080d980c0f22610d8e9159c859a055301548081c85ca44cf0114913a42ad8156e3c8609bfa2238acac1b210d948ce6033b0fe387ab41681ea3c375c1c8e0e77785d0a6e45bf219210c30061c030e81878194c0eae03b901e680fac07e407fb81730173e0c9e032891180890a448a224ea279e239429b988f6102e47ff21b480cda0bef06e78fdd10b400f06448fa14440a3207be427b02c187f7036be67a1067107ff22fbc7ee8859e0fdb4475223d83ff917de3f7442d0016701e0c8fe6447f87c88309019c4205c86d2072b039bde2cc29b913ce05480547013e009f20f6743d4a17e488d00f06428a02c19dfc429b983e63ca0433681454160c10ad1006c0c1824930a241e0cc38861dc111050e20871246cf01b481b6e06ea06df8391c889c4314449f2152101b41005092489372222a10b4797c846042a4012a02dec5a6408c088c6427c08ae8249229b9878243ef449b90ff8885889e7054382a3809f00f67428a110c11b3c073621acbca086e381bd41c0e3c66090504014249229b90c24102e50eb01b480da206e50381039bc104e89064241211240fda88c6436f236f90dc08d9e03680369c1c4e0df6039681c900b7885bd618102c9c0952060802b4a1608084209cf028401ea50f7c84f5051310ffc794085181ffd0b3f7f3f0401440f10d0487ec102e436901b440e1b0b3214dc89e70547013e079408f67428b4359824921848873ec3de44af812c40b788e47439221b481b4e0e56073781b8008c48a8e03228bf78200a1249127c86ea46eb2375d1b3c06d0036901b680dbc071d039101b900da205bc42deb0f15103c085f02168f2f90ad28460427cc3628200a2419104e8b2785170a6e433883ff90a2c0a6e43f6a2cfc0b0404f67f3f05f221da219c40bf03ffa0802849261d1a24dc8744056a442f90ea91b3c073685230dc7048322c9c0b788e474369039be148d0e7d1c4c8da7039c42918200a124915ac856a442f90e451b3c072202de212c4164e093e448324acc6eb41005092486ce037501c38104e893e615c820f889dc124914dcc32844f381520151c04f8027c83d9d0f52851421b08fe490be44291439b239b91cde873846cf01b400da40da7037501c381b6c071e06df8391c1c4c093e42de216f515ac896602da01181851c0578089b0492449b90d611c4c8da7039c0f2818522434a0fdb040161a3a2078089207ed61a8b0d3e148d0d28794087364737a36780da40db72cdb0a6e433682cfd09e429b9866a43411e50219b4853a84f2080287364737239bd1b3c06d0036901b381c7e070c072390afc413c10050be4429142b521cd91cde8d9e036901b381c7e0e470413b0ae82de50c7d1b3e86d1436801b480e08102e42a202a3e11c429b985fe8cd6033883ff90a2c05f8053721fb5167e04f678e30492438821c450e248d9e036801b480dd4071e06df8391c127c846244632f1bd12cc089605af05ba82d682ab815ae630e080084914249229b9205c9869036901c080e1a0712072b039bc85383ab55e64819b40a2c4291214e90aad126e093f10eb01fb5859884140224823190dc08da70392016f10b7a8b5f025481525141e052d03df2fe40188e040e432121b11784c8ce602120211c0d0c0d1608f022648200a209d858a04624463210b80898a0560dbc86e046cf0369c1c7e072402de216f50b5a055802b4a2afc2db412490dbc8dbe4370236780da00da7037501c780e48093e42de216f50b690a3a0c24424c424921b790dc08d9e06d381ba80e48093e42de216d01fcc917c78c30b3f0fdb051102c1029b90fdac291027b10a4d14dc866d77f30ffe428c07c882f9017e0190e3ffa0802881e02b1015a5155c2d7a850e8a2f0f9104926122a15200ce2425861310124184d62075436f236f90dc08d9e03680369c0dd40e3f038f01c904abc426f449b825380b6c16ea0924893e4258887442dd412490d9c86d146cf01b480dbc0dd702312fff8463412490dcc8dcf46cf01b481b7e046244632f2f812be5a660c24091f43732373d0dd08d9e03690369c0d9c0dbf07130395c08c488c645fb8100515ac856a441f3bdf8537307cc0c8a3ca0433681608846e091f515221b99150e0d9e0703828783e44184883f042230248308550dd48dd76100a36780da406de039601fb540ea89e7027c8ff280c1205f81ded3c04830901b991b9e86e846cf01b481b4e0e3f0723838981cae05bc45fb907d82b5429b90920bb9f12af01ef91fcc8a2721042279c09f207a942fc0ef9c3f6c124940eaa1d60370224f91b4e04b1420b06ea46cf0385c0e20071d03910cbd50b7a847216bd06ce4857bbd48249212c4164e16da09248e6f439ca88e90da406d5072381ba5100c247d0920bb9f12af0b5d5fba41005092486ce0375348ba0ef3f7482cf0167205ac3ffc3f5410010922c1854232011980932076e03b88201c101c0927024b10704160c41c24ed4a10e8833e24e802df2d5d580a285e4165a2d18049a6a57d12bb25b78457c1bd8338903b80ee885a00eb50a6e4647a3ffc6bb2075a60cf893a08330860c061721af50d7c8d7e46bfa33980ce80676067701a840d6c06c8069301a340d4836cb1b78a136909720649094720bd9abda28d80a32077460040761834128964683c16f9191e85ca601d81ad91ade84da4673019d80d1c069c035e81b28185eb6f1465781968181c213a132d04914647b021482d6851c028e83e980faa04950497822bc82de8ce6035b105cd19dc0d7f05833fc6853723ffc0d1a06a42ce30a6e47ff81a300d4459c60b7c8c8f608821864186e0c9603c1303b882c20b0682b1200d4339233980d7a06c4176c01ff97b8491fc3d7b3f752088b00cc658c34e820a2a19c919cc069c035e830bd185c91fc0607830581ecc87a85ec021b49ec44b5a508028648579b81fb10aa2411e433b035f8185e8c2e48fe03018181e0c1607b321ea17b00c0c5036901b441b8c0dcf038c038dc1cde091f4248216204abc84765e5801ba9083a083f032b2367814ac06fa139f040046930353809b48ace455b81039098c098f03d421ef54f223fe8123f4033709705be4647b036917f605fe05ff01700170e165a43c0300ec0d7a86be46bf21b0119cc0674033b019e00ce40cf703430355c0d540d4e06b3033f8401a3d25026ca1369160c40dc2076219c4800abf1208008fff202e87af07096863e2070016856c748551055b8cc1d4b44100160f6055a1b1b0afe8b35bfc99fc5c022858308ce87f70200d204e016f978c486bd46bf233980cec0d1f035b0349809b284da6024813490b948ab702a90ace85278da716c900c6e6d0705be4647afe146db637ee6fd31d886db30efe42cd077ea02005be85830f0a07f70200d204e0323d78c4bb55204001af50d7c8d7e5b5f033980ce80676068f836180d900d1e03610349809b284da6024900790c9206356ae73f8b23f9049246eb81be01bf60709071f0391c0e6032d2127d06d103728373c123eb2e55035077dc1b3c0907436d01b7808aa044d117f36e8021d408182d007d8858340589b9a407e86078fe14617c160a039c10057ca2848002408209d112c3c924543815144004838a0b7c8c8f602c22fec0bfc0bfe02e002e1c2cb4c03b035ea1af91afc84da426ca33980ce80676068f8355c0d54405c601284008200213490854084e15fd3815026d213650b7cc0491e011013c0b94bf960d6d040042df217680bb804c90f033aca8200216f9179c05e9026808c8845b00ace441b840e833928c893fc88ce605e7164e82df21a451a4c8ce6033b01ad81afc165a0b951ebd427c847f10f508d7e433b03498cf5c13e43d78bcf41e9d05180f8d04da600504d99ff78c8f88c0a1064106e15d6185e904d0302018197cf41001191ea8690326b0050081c84d24264831780c5031fe080085be4647a1008109c042a04cb21601176e066218ff04005a2285be82df22dfdab6c2d7d7a2c2a3db4a419c919de8ce6033c01af40d72ff1a094a876a14dcb87b1ff92150433e686c846cba33980cf0067d03443abe8647aff152cd6868643442da3419cc0678035e8365d102412490dcc8dce46e7a36780da006d2037501c780e123dce127d04c9026904d89e548f39c537419c90cea8cef51a1233980cec0678035e81b280d72ef0608f805320a1b052834b906ca433b36dd90333bc58200211657790116242c416fa191eb87b1fdd233980cfa06bd1d5f230bd0d10b68d03031220834301b21fcec19c90cea8cef5191233980cec0678035ea33c83848391c218685bc424921921757e910f4334a0a38369039bc191c8646462b018a8dae459add5f41609c3dc29b90cdaf026191ebabe5c1e1c689a16885c42d36979545490ce6035ebc6282949f7f90e5046282c13bf8828c0f7f833aa42c1e6541a440cea0d6f3ba106bd46bf233980cec06b606931dd09b6db7378673019d80ce406b606930d0e0ee8416f9191e8c0f030301810136c064d42e52267d037428bc7c7c16f9191e8fff1ea3a18600c32061a061b030dc192c0c9703ab03abc0ee20ee6079b03eb80fca07f603fe01fe509783f4a44f3813e43d7a87a85fa9bf5782c2bbc385830307c181e3d5b0c2b200d4339233980d7a0b06060fbe5e88b3aef0d112cb2de14dcbeb74288814f814fe3f1042190fc487e62043a03c122c1c401a8512033923e3d0f7a8ce60810a1af40da40dd7037c037ec0e12fb7a14dcbf1e03c1247150a2c090e0243019c919ce87fe4673019d00b4406ae035881fb10fe4858c42b2059085a3016980fe487fe463f21b111b1c8ce60677019c80d600d4f7d250a6e4338bf0b9f7a2fc2814dc878242d3014543ff429b90a2c07fe42d101fb10fe48b0602ad3f01826e84e5820022b3d0d4a86a64673019d00ce406b006af01641090a04790e3c058c85372fb240a280a6e43c12fb596ecc86ce46cfa1b451b3c06d00369014481c1e0dfa06eb81be0160c0f8f43deaf56c185c91fc060b03d992cfe053102a4a8154279429b969d032c619fda2c1c0a240f8f43deaf53920428c0f03690f7603d4429b9200c8671039d239dd0e7887fe46cf01b480daa0516051381b980da206ed03c121ef5798eee7e22f83ea0466b02a3c200c867103ff219090d888d8e4673033b80ce406b006a78fa987d261fb20864125503c12fa480fe48b465e6f0a6e5f4581ff90cda064243622363919cc0cee03390349c1a9e200d7d1b0b0768bf04004583015680acaa3c00b21040045833e119ee10f8387c96be4a1f2901e096ecc86ce46cfa1b451b4c8d9e036801b481b4e06e6070781cd80de20dfa038201c801cbe0dd7037c037fc160c3e6e44772c2c82492f2f17cba054942530443d127c88b6025a289300b6a3d5b07b328398183e07a84607861587c7a12490a640a66049f2d6590b6c88e6031d027d8590695da160cf86e16fc863a1b0d219190bd80588165f3e49428c0f8f9f0583d99160e3e1b03c12cb187c8285311f1f04925f19a1b481bae06f2037c037ec0e60093e422b08930096888ee023ebdd9832421b441b9e0718071b839bc0920891f44770b0a40fe4a791179b895790b1007bd43752f2c06e7a0d9e032b21ea11c1e0a560a933e1908f03e0f820021a191a1e8ce6033b01a440d4a067512d58f1302074e3d43f6416980b443ded0f053deb03c12f49014dc8b06060f847f10c2a853a02a08303c7ad086724673a19d53e248ce6033a019d80d2206a50340834d80d2c10920567a26d80ab404ee445308f683f92f1fc3f6412100b4c32c61e6b2d3a00b023d5b060f81855181e07a847c7af7610da40dcf048fa23b811fe2c290fe5049246eb81c241c7c093e5ee7014c808f820e64637a72685278cee10a92a7d413f3214c80a6a3ce65b4701b9968568d9e1ccf04924537210c80874200d43c1219c919ce8675451b01698658c0ce6033a019d879acb4e8069781a700d7a0d36068781a580b023d9907b32307c23f88615429d014f4181e07a844db013b109ac09fe07c7a1ef5149e3a6c204304924274026dc7aee07a85ec421b481bae06f806fd81c241c7c0e470398024f914ce224c71c90dcf0248211a81f1e90211b2421ef50a4427fe09248dbf06eb81c246d44893e422b0299c677222fe0922849245372303c185e853d027021385098a088f03dea24d91f1e895608a4902182002f55119cc0686034a81a68136c1664027721039114c0aa60cb1905d820021af51afc8ce6033b019c81a9c8f4e0800868203528245d0ad0bc4c23dd04004617a4bb52ca886bd455302adc8c1c29b90b7c8c8f5e76a2fec0bfc0ea703b701700170e04f61e8a8f4d5401a8672467301af4160c185614dcbd1f453f859690d7a8d7e4673019d80ce40d1f069303538160c12ed5e260e23c200428bc3e341af51afc8ce6033b019c9e32c1001160c0615435ea35f919cc06760339034981a9cdb3a14dcbd08429d029fc160c0615435ea35f919cc06760f5d234981a9c96ae2cb486bd46bf233980cec0672069303538401a0a6e4583015a179f2853805531eba92d591818537214e014ec3c4b3d750a6e5e78046050a707aea14dc84c6088abc4b87ff8f2201d4c076c03e8845f1e71cf385e5dc1249123eb2c678c10a6e5e58a29fc160cf3620dbc86e046cf0369c0e74070a1dd40549919d0f2a1e6241249090805a6196308a912d3690355a1321b48096006d167d70846081d3cb9191f223c50f9102e85372dd990a2a1e76159e8ab611faa15f079503c41714904014216911a851b091e8537213d9e4fc19c919de8ce6033c01b100d72064250af12909e553c9f85bf22d9c18dc05954323217b1269c2c18467405be5006ae23019dea322433c01830ed94dd992d3c88f07ff416f9790e99f3436421b2919cc06760352819d41ade0b060567ae221181c23192ca0f16271d8bc8c4707a408dbb34e3b11c1e87095c81070a9e13bc6d858338828200216f9098c098e208304f8105d0786890f19f382002f12078ec040e423c815740b2086b05e3586b18237015500b18b6a6496686ae82c1085a5deec1005437a124a160ee8460a62143a19cc0674034103439e0dccb382a4c269c28741a181a0e0d267839058267a1058266eb04b0127d06b646b7a33980cec0682068792cb82fe0c878249216f5258287224392236781b4e06ea037001189118c8454240f0b064a2d04004270a1064270419c9788a19d6149e139219cc067603410343de0dc2b3d15ec0ab647eb04004248a29b90a8219f3436421b291b2e8ce6033b019e00d04067503440245d7856245a0924864842d121008237011b0924ce33848b42c1912dc2c19c24c29b90d888d8f5061233980cf004b6033901a150accee95bb344781d5c44781a23412490c908dd7072384181169e05a80b7305be4647a1b110d8c8ce6033b01ad80d900d7e1c300c2e9deea1b190cec0d7e1c7b0c2f97e20896ddeec16f90ce48cef4673019e00d2206bd035c87f5c26d42cfddfbc76f1df64ef7974503b9e03622363d19cc0678033901a1423c00b3f75711d8877c50401448fa459d11fc593665ee0b360617a30380c0aa19233e019f31b6db6cb82170827859f819090c40062250c904905de8a95790dd88da7038a0ad78249216f1096280be123e84904200a23f84abc8827437522ab8083ade9a0832084e081d0bfb3f8d051112e287c9873b84019dcdc323d2b5885be4617230bd182e771a0b78a16a09e1040042df22a58152e054c020281021dcbc10050c8c873646cf01c381c5e071a02c402cbd085815860c908cdf033706568368a4cb90da40dd7073b8d3a8861c1465b27c1a1941b88ce641a70dd70723839dc6fde430e0922bb735dc1a67cd0d9086c946cba33980ce80678035481ab00d1004f90f5da1e89181e36c442baa2519dbb4124509f21ebb43d12303c0bf20c2f54b421af5111e0ce603430355c126c8c1f04530afe84578eb440ef88a6e5db303f396858066d028a8eda0760ced9e0b32cf367056e0fe0b4c3acd42fc8ebfc760c32c61da68323d76aa3b431da721aa50d548ce6033a01b200d7c8812191e8d574356233980ce806bd0364b82d9da1bb3d824921c891c8e8d9e036901ba81b9e093e448fa11f565b419806c82860e02bea2d7c6c5c1f0609228c8f47ff8eca516be0b7642d502b9d6d8805744303019350d9086c94673019d00cf406b5022422499d75c323d0afa857e460f81138763a0c2f435ea33980d9007da5d60864d82492323d181e060603d1219350d928674033e0229d12ac093e4375236780dbc06e10373022fd123e8490565b211284f2211da08641ff446a7219d81afc0c2f43033ac785372335c33e686c84364a33980ce806a50354819f00d5806b50ffa210c80bf232c607ff8eb7516be3ae905b32163965b41245092489560257024f915fc86ea46130367815ce872202d50b768249215f50afc8c1f061301138114e857544ab02218127c9043117f3acc759b0a6e428b02fbd9e6c17e5d5142cf83ed41818087405f909761ff48647a17e43fe886a550a9a2d89a240401830302d58573cda8c887c100109228458422ca221c08888002687004d95d5584da87ff288f149c639be13bc89d74841a26384db43c1d0a301dea0b0ce06208008916448ba10a00834103a0b7c8c0f04c707ffc30ac100114dc85be5d28210c875228a7f02a0067cd0d908ce6034881a94752621a5742304005b2185be82002124914dc85be5d338e845097a04be04bf025fc0e8a075d078b81e381e4c0f2e03cd013d808740776425e0e9a50a220a76028a814484190079c43c4a3c3d0f08a00b03388169820428a4f196301b481bae07096c370c8f5d1709af8200229b90b7c8c8f454b02a5c0aca84f60352a353945b08ce6033b01b201afc2324185f0a6e47ff81db00f280fbe1006a13d9c3dc100114dc85be5d2022a58152e07ca02b421a9519cc06c80cf9813d8191e9654519222d88200216f9744c84be04bf03c59d1cc14603c4c29b9746485400cf9a1b2119cc069109b10a6e4647a13d809b086914693233980cec06c806bf382d853721455050c29b91ffe3a1103b601f447432855202b421a9519cc06c80cf9813d9a604e85414dc84f61c35388185372335c0cd805407333117c741d0b5603120cb682002124514dcb9e044638119008ca04660467012640e84075c03b203b381dae0ede03b90201c101c0927024b0d431090809771cf4a10c873dc8cd60336829fc0ee88a36718534c01c3502b3d0b7c8ab649870a6e5c88a1444146c051903ba21d850cda346b48fb04914647ae6f942ea39c94302015480acaa00d421c810e070e08672428e028f819cc067a069781aa40d7a06154fc402bd9c5d416f9737ea00d4677a19e00d7205ca455b015950aa21f3670f68036722a84004537216f919ae066c0336829fc0a82395b1cccadb580b94b9a14352a353d0d508ce60677019e00ce40684034a0136509b484d0020721068122ee632080085be42b422b3d154c055e02f487fc8207410010b7c8c8f4326ae1ec0d9086ca4673019d80d4a0d6f02b42e318567c16f9146e0e9703b281e301f2c07d007d381f580fb08ef65b6b012f00b4c0a3602e52e5d509f0200947aba303c6dce10830c2b22df42df21a951a9c86a84673019d80cf0067206bf01a5060a604d943db2773c179c0f57430aa3dfd181e07a04527840550da406d11bb310218200212450b7c8fff05bf818100aa4392202b421a950d4c8d4e46a7a1aa119cc0674033b033b80cf00672068f81ab40d6006b606c301b2019ec06800355035781ace0d7e034201a5033e68615424a8c14c09b284da4b2a8773c18cc04d244c702edc7174842802150112015ee091602c882bb908e00b0f02c60b578200229b96980856842a081a951a9c8ce6033b019c80cfc04594e42845882df2e2050d4aa1661a9d0a6e5a8ba1698168c076843ba21da90aa2066d1c7c815950ab8240043020b474b2b436780da40da703670373c0dc081de0d0c06c80366b8de85372e1a90a7ce2d60c08cdbe0aa205684352a353d19cc0cee033901a180d08e39609248648451f814802a4c37dc6d44852a6d4f38cb122d06485b49a2dd90c9c05341b5c0b5e8248a1249191e864842cb22cbd0b680b670317024f90cac893f0657024d90c9a860e4f6304004248a11e491741001092289174236073d0924c2a980b94855e081d084f081d04004248a1190119c080e04938125871601d6a09228604081ea42e1128c112270bc16fa08008604085c210642eece2a00ee885a61a7f0d3086ff4a382030336f18537219b4701e380549cd040042df2e230710a8ce6034881af4185c91fc0306017291adc86b9433a019e00d200cef1006815a1159e8ab7020721348106e13627114200d71112aa24603a3428200215a145ea2b3e0b7c8d57035b38309c07b8798200216f90ad08acf42a902a99c2648d090c0ce1da0b7cb8051b6b05ca8647a19d55af0a322433b0305d1fb416f90ad085655006ab5e10bcc8c8a0b7c8c8f4352a353945b08ce6033b01ad80d900d7e0617a1811c1f41a951a9c8d4f4673019d819dc06b60364035f81b1c06415c26a16f9191e85e5062f05274613cd4502e542addc254cb199fdc2ad8820c100109228a6e42050205810fe044002210126809ece0ea658ccf4e0b948c17293b06061b26864d9c15016f9704499f34364a1b290ce806760356035bc0b94860c055b0afe8617a8c906174cb1998341811c13c33980d9067ce702699f34364233980d5242e20b7cb81c4303030bd0d7aa4cb6d6728691b59abb6836901b45bb34d1283ffc3456205d0691512c8d268617a1af90ce806aa217105be5c04830bd25da8d7e42ee130b82df217640bb412790ad105be5c00a1798179c43d20b7c8c2e516c035f9159e867602f4916d82df230bd2ca886bd46bf233980cec06b60693017290bd2136669d416f2185e8c2e5b7783038198e81826fb637e4474b01d501d5cdf526f4637de1b9c218601f5c07fc6f7d0764076f01dc9bdbc16f9191e8752076b81f400fec37376f9b049142df2323d6f7c849a03ab0df24185e8c2e5b7783039171c16f90d7a8d7e4673019d81aae06b606930172909b28bce6d6f0fff1bd18dedc6f7207f96f6737b34757b77587ff81d080ed884bc6e6737370617a30b9181c37aa02df2323d1ffe07d16f4905be4647addd51d2ede921b3c07150af536ef45c704014249229b90b7c8c8f44638233c08d0046903b283b986e6e0c2f46172dbbc181c12e502e521d810d6c8d6f4673019d80d2206a2068781b2809b284da4326a1338098a09bf0763a19900ec48a2e0298815090a1a84b508f00381d1d6c8d9e0373091e82df2323d097837331b9c218640c340c36061b8325c6e7a3740026ca1369098cdd92080288766e7d04004248a29b9181e0c2f435ea1af91afc8ce6033a019d80ce40686034a81ac00d0006980683835381acc06c608c0810395db009b70214010a80b240acf5b1d24780121e8b3e0238a12800a4813861a4c86762fb5043c104f0a6e42628291809b4b2d413fd180042df21af56dce45ea167c1f3608008491424c81dc4101c0927024b0dc850d6c8d6e4ec4033980ce80691035e81a4009b2b6ef09a50a6e42df2323d6d9605ca5b77a1af50d7c8d7e46bfa33980ce80676067701a540d4206c8034c01b080d980d2606a701a340d4809b7026ca13690bd204c5076322b3d159c876145170dbc50c920c0e02928d1310a60054247ff8cb1c0aa20ae6025ca32d90b40313e20a686606c3305be4647a30bd185c8c0e05e70305cdc4c2cf83f6410010d7a8d7e4673019d80ce40d26026ca136909a0752e1a4c16552303060504c711148617a30b90c0a420e080086b6435ca33980cf006910352833bc09b28acf52d59e0682df2420c0b948c2e44cfb3d183232db0c6474303c573c2df90c908c6e031c342f82a88ae7835ea35f919cc0676035b03499829c14a82a4c10010922844002210aff82df21af50d7c8ce6033a0355c0d6c06aa057f22ad80b94860421710897139d058c448ba82ec6af48294324412491bae0dfb049f2299c08ac13ca4f229dd60e6c873946cf01b540d9c06ea0374a5a7979b90069acb2299d0734209d156e0414081d05296d0706865b1aa3399a8c419211bae86ed436901b542180873c60750b7e43242b8a05e6e2791032b2247d0c5406e646e721ba51b3c06d0036a81bf80e02073904fb8323957fe205e141d049243242d98c127ca7eb4369039dc67708656465f016b1431c19210dd486ed46cf01b540e6c073c181d06458338840191efc873a473ba1cf11b3c06d2036a81b980da206ed024829b5c249433f93f968678060b81b00617414c465c80549448fa4498384c12f812fc26be080085be454b815301f6e860e02d8251e87ff82b39159e85510b43084e114f05be43432343d19cc0676035e835bd122c192111fe2f370b32a247d0cac86e646e7a36780da406f003848391c6b2cb5f245bb214c8197c08b70a9310240a93063a49a704004248a16f9191e881702060119008ca08ce024c01d701d9c080704070249c092c35f04317033180cc2066206172cbe41afc8774433b03b194ade8d2602f2017a00c62257d03b52d7c46a1ab5d903ad223fc48fc5949acb410c826cc81f90b7c86bd435f235f919cc0674033b01ac00d6c06c20683834981a9c06c602e521790182e0ec65ae201d696bb0350d459f07688537210c80914890f429c8bd1516be35a403b52d7340b401dd20c7424d3436901bc86b2cb46a429901200116c12d2090835c11a3cb50d87632d6880ec2b5ad42190d6956b7007745ad30768831d0934d0da404da426ca267c098a0ebf475f214c413de839a6b4a88ff048fa1da16b4c0774431d257d86238c7f83b5216c0157c164a09f8357d03ba2d65c204286d206eb8d484123ea57d431d2cb49ac7acb48249219211bae0e47073b824f92d142dda08028492447f818e84afa25761269a24790da408e604738375c0de4093e4413a14c80b68085609690c7f42cf06288537216f916fe0baf027b0d5880ee8859e0ed106bd46bf233980cec20fd03630c7f82640d530188c348f4280233980d3a8d1f0364019d06aa0414e6a88354703b0a1320691e8ce6068f81b206a9810535aaa014010d3a86746aa105be42ec03138694e30be0d2406be1078a4134269429b920a08a47035f281e5a8d43b1916fcb5390c910a6e45bf219210a7a19f34364233980d38351a03b0a3b19204286d206eb839dc6a42091f437321ba51b3c06d5071781c680e4c073902c402eb957fe86390315019190cacacb442f602d9c2cb4124908f8047e049f2cb190a500a8738c305be5a8a84fe835e904a8537213d9a86c2edc4ffc16f9191e864143212176041fa8661184f350b0ed4b4fb9a840d3f8698493da200c873a473ba1cf11b3c06d2036a81b980dda27091d8d05be45bf82ebda73c29b90eb4b4f65a79a29fda2f429b909108a7e091506824683a1a1119cc0676067701ad81afc0d4f537f04925a2986489963337485830d30869b40ec643b422a9c68b286ae46af233980ce806c8035f349285372d3500ee8851548d90d9e07038510831f0894c0c0805520617a1af50d7c8d7e4673019d00cec0d8606af035380aca855a031a0d2fc3b4429b914fed2260aa44bbe191e8648430902a9c162c858c42d5030f8189c0658086021d8520a685850369019800e5c0e77073f019590a521c62543b213e4305429b90b7c86be46bf219d00cec0cf6034e81aa81ace0d260280213f909b485d805db01894148c22ba021c81120577430b920a0060e20a705be434e01af439081402127c88f7104f05be4cf9a1b210d9286ca4673019d00cec0691035281ab80d7a069006b78d1d44966172a0b7c8432026ca17a4567c16f916fe076842df215580c08058c430aa2edc183e8462099083d6092486485a300934d0da40dd70723839dc2186a0fe0b79063a1d8d05510ad10a6e42a0867cd0d9092b042b5165603ba21461a2841b481c9e0e6f688305ad02d60434049f42c590b1885aa061f10ef860704e182d69afc8200a7f1410ee043d104f19643b93098f02640103909a0172a16fcb43912a0a32390ad48ad642f802f185d7477e45bf4100110ce086e081d2aa24303234285bf219210c720c6f05d7218a432b41618c34c17e07e74192150c68b5e432701971a04c12494474110f436901b441b8c0dcf039a81241123eb3ef4200a12490c90a8225a03a11f440d4047c0258811d90b78841d072321b400e0c340843270197457fe18f6445814b209248648449f21ba91bac8d9e036801c880e4005bc42ca0333c2db4cc1867d285810887a1b480da20dcf02482247d67da049250e781525408c8376092484b0049f2874c3754124967a6077403ec01ff80f380fce19ebacf68127c86ea46cf01b98123e88ff0f93047d048face38373429b95f8804f6485f099f0bd50a6e4336b3b688b70d7e8617a30b90c0ca1a6080085be4647a2a58152e07ca03f00159545b086a546a72353d19cc0676067701b201afc0d8e412d068d0352212284e305499434214a53fcc10010b7c8c8f598d8ce65171e05c8030c81868186c075603f62bb1c18fc86c44362a363919cc06740677019c81abc0d4f02a8816310aca8568421281058207410010b7ca06619c8212f812fc0f1603cb0bb21055c29b909ecce361b3ccd4e080085be4647acd4866dc2fc41217a2a58152e07e003ed23edd0acaa0650352a353d185e8ce6067701b201b1c06424320a32bd05e49395273c1614221ea2a44b4da45b12d9c1819432410010802849242df2cd4d1b3c06e602482247d08d4047d047f823f8127c8dd7436901b44104e88e719aaa2a580a9a07da47b7a1679482490bd0b3c3e1a668e124a0924874a03e503e985d8a07cd599aacd10123e86e646cf01ba80de0332e127d04014249211f411fc093e43752375d1b3c06d2037301b440920882742350239d463cbf310ab4216902a8819050c6023a7231d040145bf211f40b68091f53baa1b991b3c070e071781c681cce058802cb217c0663a842e0ac304b4484eb2d382002124514dc8817020601190119c0498024c81db80ee2080704070249c092c076842cf0145414dc84f648d90419081d05860887a1b480da206e506e781c341c3e071202482247d65ec916c40eb0c2e496e2956859b206599788100516fc8827442fafbf8200a20780840203302b4a158908fa08ff12af283c90114192116bc823a4f28124a0924847c029892938200a1249127c86ea46eb236780da006e10372011d9103c241e0e3a0722659f20790d2505320c790a6711260152516eca54b0c910c8f4326a1b2144a68ce6035ea2548222aa098249229b9191e8937049f8c0e519ae066c0336814e80a7a0a7f02a0015040b043066594581dd00fb007fe07fd01e700eb00fce0326a1b210d948ce6033b01a440cea0d6f11e52bf115e6e2fa319478152560a60f7e4473012410dcc8dce46cf01b400dfc070110068136909b284c40ee7814195e1a1ed2092484a602548253d8494c19d60f230b9192b8c98c65023282194021d59914c3a1d914c1d31914c100109228c8f47ff8c8a510fe0440022101268125c064d436421b250d948ce6033a019d80d5206ac035a835bc64ce0aff457f215685b3416f90c180c26085c05ca82002205c081807710829a1d850d9086ca4673019d80d380d6f648708e6024821b991b9c8dcf591aa36780da006d206db837bc0dfc073a06f381c040e5a073206df81c241c8ec632092485be45bf283e542748c3e05db817290bc80bae591a8124108e404a656dd06e646e72373d0dd28d9e036801b480daa073a039f0391c0e72c5d20b7c8c8f588b0c5ac092086e646e72373d0dd28d9e036801b480daa0db706f781bf80e740dde06f3837d80e02072d039901cf81b7e0709072381ce462e88c3e18c60c7a5171e05c8030d030d8186e0c9703dea1fc9624687ec56b48237c63e28ce6034e027f9098804c503d4214a80a92a95b444b813a085d4100109228672034301039126c855d023d2c2898d8a1245191eb1b918c9ac71c33e6851e051f01f280f9a8f9e56b28237c63a88ce6033901ad8401a305348791c71834e01a9413fc9c8342620131409ac043503d027c640a54089714598f578200216f90d9086ca4673019d80d2206a5033a835bc60a68a96054b8b2d82b2c10010b7c8c8f425f013001e2c0f0f583689fe8200216f9191eb1a9425f03c581e1eb06d0a0331934200216f9191eb1a0454b02a5c0f942cb6453d04914647ac6710a3cc5f2191e864d436421b2919cc06760348819d41adec14e191e87b607b781ee50f70ad7510e2864d8200a19210c2405280315031580a92a5b1432b216b416de29de16482182009ba081e50bb09ff434e21a7519cc0674033901ad80d24c14e16fc864855ff81915175cb06c08510b87042a8195a0922849245bf2323d08d40472047302538094c04a515b702eb90bc8312318a1a14781e2c07ca03db21f351f3cad6518a9230f855d6affe0b7c89ff434e21a750d3c8ce6033a019d80ce406b6035301af81aac05ca51689c808647a19216246064d436421b2919cc0676034e034dc1ade31305894230f82180abff4369096c50c9c9f060b7c8f0f07b781ee50f70ad7502e522a9d0ecc10010b7c850144ffa12f908dc16f9191e8619061b030dc0f7a87ec56b4827fd1a7c867806af815442c64124916fc8648579b8be8c61b4846a023902398129c04a602528adb85c860bae431c0affd0c8ca814461f032dc0bd8064e1719ab5f11b3c08ee047f81b781bcc06fa0391022fd099a0b7642270273c16be30ee07c7b0e38248a323d0a3c0a3e03db21e8113fe8c0f026281a792ce6138209228c8f4326a1b251b2e8674033c0345c0d1089920c9084904373237391b9e86e946cf01b400da406d50367036dc0e340dde039f036fc1c8e0739104901525618285ae032b2b79d11fcb2420802864845bb296c50cd22c8516d3893856be412450b7c8c8f42e302e3817f605fe05ff019301d4e076e030aa1af50d7c86c04673019d00cf0067203430355c19ec069d0355033f8126cb07b03f82bcdc60f8309942a88fd682baa2b9d110c05aa18492239861143dde09208dce46e7a1b400da40dde0723882482554100109248b7e4235011c8094c2b6e172182eb957fe8c3e0280a1064098a11222132712a0b62055a0afb0492432421c991c9cae2806cf01b400dcc0e0f039101c804ab41242418a19360924864842548295c2f0e2dda5030b2ba1ffe0fef03fc83a980ed8079403e883ef81fec99f3436421b2919cc06760348819d41ade304b07bb210010b7ca13f10068172909b284da4268213d8473014a0092086e646e72373d0dd28d9e036801b480daa06fe039d01c040e12073915128549831506568249219215f8e85220253012a40a50052a052b8253c092086e646e72373d0dd28d9e036801b480daa073a0399036fc1c5c0e47039c819590cc00ac6603706b2512c8d66980b282480c2408c642b60b0e853723ffc600e0fef03fc81f441fbe87a6427a82c1c1ffe2dcd02ad03ffc43f21faa14dc8648540c22dd90b020ccf17e40bf1009ec04004248abfd85fcc84090205012680eac90be08008a6e42df22a580b9207ca03f003f1c1f9c8fb743d123dbd409221d94513830390ddcbf8d0f9aa1950f41040057ed886185fbc8807485f242f43b70bf543ba429b90ffc87ec43d421ef5144e866e08008491453721190119c080e024b01d85144e91b20f220f9e03f901da9217c882c5bf4b2c95ce22fbc17e083f9d0b3c1fa20b38059a0fdd056a42b4a2efc2ac43ffc5c502f3717c3223f811fe2fa302a4a14b40f8aafa84239012411b9c86d006ef019215f36ada70334065683242ba705e52865642d72f2c8384aba690da4047206e784908647a193525ca831e5f208534174e211c8092086e646e7a36780da40db706dfaf38832423ffc0cacaf294239012411b9c86d006ef0b69d79cc1921123e86e646e72373d1b3c06d0036901b380db20e0e071781c681cce0dde039901cf80e120e4702a4a14b45e74a84d42c08bda05ed206565794a16b97af4ba30324419210c5c0668032b232b80b5c0b7645af82c985eba847236bb04014413a323d5d8a2ead17638bd0911cc2f4d0316032fd180c117c17a2a30bd42a61af614dc8b7e45cb018f10a622f44427a0307c50d8323e1ebc859e0f690b7e42552bced172c063c450b81168218cbcc45bf43ffc5e1c3fda0892b22a0e74a53e46cf023f80dcc247e0b10165a175c8c7602f8814d908aa10c6080288fe02ca2bfe8200a19215de6091f4373237391b9e8d9e036801b480d9c0def037e01bf81c1c0e5e039d01c040e7c0dbf0413a19595e180fff07fb23ffc5e18059e0fd5053113ef040142d70bc1c5c66842e117f0401424922df90c2404a5044b813705c6685600217010c0175c86100278814d94b9089f6462b832fd0bc4142608028492432423ffc11fc08ff0413a94f80d9c86d1432b236780da40cae037301c880e62073d024822398129c2edc0f8b12f50d7d0b764861a2d7c0b02bb520b7c8c8f430c8186863fcbab45d8a2ec7176723f390b3c1f6a14dcaecb03ce2ec985372bb2009ecbb0e0b3c3c7e0ffc859e0fd907d842cf07cd9757018b042a88c060617a8d080d7a8d7e4673019d85d488d2610be0bac50b3c0768074f084fc3dc41dd00eb0213f1efd0baf5d570ffa42cf0fd682df2323d5d488ce6035e830b90c188b8e0b7c8c8f435b01b200b94864d460b8a5583e4c19210cd0ba5e08028e0f481d870983242ba2c123e86e646e7a36780da40e2f038d01c240a9286694d770401424923ffc11fc08ff0413a1b391b3c2e7c437301c88164e049044a702dd83e2c10050c90ae3346cf01b981c1e091f42a4a23f80cd22e50104f040145bf219211ffe063e16de83fbc0ff20ea603b601e500fa20fbe08be0b7805c2e2e1f57140b90c5c94864e0637019190c8a8bbe05d729d9c0bd8054943348b940104e88fe49610d9f46d321b401b4e0e36038c9b1f85bf2b2f15c5806464322a2ef85c782eba08028736439ca36780daa06ce0374903785bf23ffc0c8c85ec1719a36780dcc091f447f87c58200a1b381c5e071a0413a162011fc2cbe16fc863815458b8785d741c991c9e872846cf01b480daa06e606eb81b512d3c3ffd6fdc18a456cc19160c908dcf52bea1b480cd0440a0802849247ff82538095004904373237391b9e86e946cf01b400da406d5036701bf81c5e071a039301ce81bec0701038481ce4104e854944230b7e85b9c3f7e14dc8b7e432423ffc11fc2de7032b219700cbc2b97151003239175c8f7642f001448139e0b07166607a685bf219210cd0066912bea19190bd8166208e404904373237391b9e86e946cf01b400da406d5039301ce81b5c0dde039f01c240e722dcc0a930fff02cd07ea824922df90c90a9e0032b2b700175c86291642a3239095005e03485064855ffa1970daec10050c90acae42c08b699103c0472024821b991b9c8dcf46cf01b400da40db7039d037781b7e070902a4ab2400cac85ae36bb064855b70b6050c9c2b57431b09d9c502885494473014d00cd204904373237391b9e86e946cf01b400da406d506f781bf80e740de706fb01c040e5a07320723896c50e7204dd1510216b45308117050bb2cbc4657016b814dc84f65ae70b7e448faaea4499a1b9a3faa16fa1f0c859a1f0f07b942cd07b895c0a19210bc82ba9562c09f0457fe8c3e065b818a96b1c1fb10b341fca1ebe859a1ebd07cd42cd0f9e82002100509228a6e56a38b49508c80466024c81db80ee2076143b4214485968859a047f0a1a4104e8c2e4368a1af90da40674143b21a744a4884c80a0104004200a124914dc85be454b815301ede8512165b223f8104e86ce46cf01b780dcc0de6037d01c88092084cd05bb211a8094a0b5f04e7822fd0f44844e0262829180afc850150380d57969023a790b340750447f8749968e223fc1f1eb3fe22e430be0802849256818209d595284a5044b812410dcc8dce46e7a36780da006d206f781bf81c7e073a06f381c040e6407090723813700b6ca1760d9ca76b1b3f07f042cd0fd68200a12490b7c8c8f447f823f857a808274367236780dbc06e606f301be80e440490426682dd9094a0b5f04e7822fd089c2ce3166f217f817fc10492cb504914647a1470147c2c130f6d2ccd421a8b3581e8e8ab714348154445b02b3a0b7c8c0f0617a1af51afc8ce6033b01ad81a4c7aaa59868c0f0200230bd46840d7e5006810390cec04c626150f3e55510aeb450d2200d026d24448617419210cacaa7d473baaf490da440ce0fb4859a1f6f076842cd076a85372a879563084f65945282915a42152508e4284d09210401423f023f8085a2bd215e0216b953ec100558fe881e0239012410dcc8dce46e7a36780da006d206db81ce81bbc0dbf038481525591284924324219380a6825b14254022b845fc19210cac85ae0b4c84aa83148428865fc2df90c72064642f68a1f8249219215690858115b70b1750c9c2b57431b09d9c502885494473029980a6804904373237391b9e8d9e036801b481bde06fe06f3837d80e02072d12d8a137413ee04a802d68a760f9bcae050bc82ba944770b15d0f32ae52080084915619a110409340ea703ab0100509248a6e43242b0d911fc08ff129f0209d57a40656436721d211b3c06e606f301be80e6c049042668affd094a0cb704e783a39148cb0060ea0855a10fc8e9e82df2323d58428b8f030d030d80ee22c2903f9223fc7c7c15680b2086b04358a33980ce806a50673a32683242b065206688ff036901c841c8e0e7738772bd2153ea32b80f8c0ec607bfac008200a12490c9088fe0413a1b391b3c06e606f301be80e6c049042668affd094a0cb704e781e81098a83220f82afee21782dfa104e8b76485786ce95ea0afdd086a286947eb040142492192157ae8638047f0a051104e86ce46cf01b981bcc06fa039b01241099a06454252832dc139e2bdb55d68323d5544200d11faa13690c1c6e220f708f3e4e27aaa89006c10055772842d578b0a6e428907b5832422398092086e646e7236780da006fe039d01c0413ee065643150a0f82492aed40920894e0252822fd0dbc86e046cf0369c1c7e0724369b04014413a4ad0483ca1a4617419210dcc8dcf46cf01b481c7e073a07239c3b8200216f90990098f2083040143242247d0dcc8dcf46cf01b480d9c0e2f038d038fc0e740e470413a19590b5c0b7642db216200c700560165f040042df225f812fe0f1603cb01e250c909033436901c241cee0549432b214c4195c0786506623399065c2df9175caa6a4393239391c9e872842d7036780da006d2036a81b980e44072006eb81b500920a7b2123f0b7e45cb0ad5c54d4862902d70ad984f821916551610a2065fa6cac0e7a873e473f236780da006d203750399c1b9c2709154684908249219210c9c27c943340333c0a928709470b21b480daa0dcf039281241129c2dda0802849245bf2192144002829101781525104ea84d02482247d11cc094e0216811f811fc10c342dea1b480e448e46437a0393c1ccc073506cf01b401bde06fc0707037d856488b961269a19a031ec2df90c908bae486021334408e8cb704e78193809b8285142f7284587ff83fbc0ff20ea603b601e500fa20fbe08be0ac180a928e0f4384a36780da406ea06e789c243e2c100509248fff152d211a808e408e604a7012941eecaaf5439321ca11b3c06d5037301b51553c2df90c90aa7f43270aa7d172c2aa41575819190bd8ab7e080287364737a1ce51b3c06d2036a81b381b7e06e90413a455045fc29b916fc864847ff817b417ac05121561a36781bcc06fa039b013340c8a8c3e065b8273c0f4c8a460262814050d38869d4673019d00ce40692100684da8200a19210d9c06d906f781bf00dfc0e0e0413a27d855560431445faa1451b7c8dbf426e21b400da40de706fb04301099a0cb7139f0401422a810b44b9014da104e891f423f07c587ff818e43e2c323d0ceaa2e146450b7e45d7218a454e6aa8b0851032fd3656073d439f239f91b3c06d0036901ba81cce0dce08198247d4abc18f608028736439ca36780daa06ce073381ba4104e891f447f011f831ec3ffc53be0b7e43242195954d4873a473ba2e581b3c06d20398a0478200a934d4afa257603690247d104e8dbf021688bf8200a19210cac873a473b239dd1b3c06d0036901b980e6806d108198934d123ea4e10c7b04904373237390dd28d9e036801b541bde0726039d037781bec073905838192153c00656465703ffc544c8531026e81ec121002a37025523ffc401a08970b4ca1e99108c0c0f09bfa2a98976c124916fc864847ff812a00cb8065e04e701fa90c8a87a6431c8303c175c8baf0b3928035183c3ffc3e2c19211ffe2a2043150a77c32b4283d336827de525204904373237391b9e8d9e036801b481bde06fe039d037781bec0701039f036fc0e1205495503281980f38a636181e0c2f4ac984e18200216f953fa84be04bf03c580f2c07991055879c87ff8a63553a20fef03fc81f441f7c117c02c1019211ffe295007bb2a7800cac8cae143224b2853c4a9de032e01ec10fd48509431101810098884ca0954888653310fff053307c58324214d00a62065644fb81970507c2df90c90861204e7213910cbc809613be137614dca84d42c0813d8080085be54e2a2a580a9807ca03f003f1d4bbca70143228c0606078a5943d44a6f94d448dec617c1245191e851c051f03e98535804aa52d8a85a40c848c3e14ae032fd0f6c850942620271c41901e820c9085ae032b229987bfca6990edc90be0b7c864854cf216b80cac866011fba2dfd467c12a94b62888606570a19125940fff0302030bd0d7c8674112d81aa81ace06424577218885abc3ffc0ee807d803ff03fd91f9c284d42c08a5f5217c124916fc861202d7012a052c6a02509c90a6e4324213d009ea07b454ac07aa83242a5b50b5c065643ed2198043128c0606078a58c3d1412a9110c296846078225c3d1430bd0aea92ea0d7d2963044b84aa8249219210b5c04a8032b227390a681376188e1f360c908f6643d4214d0112e699e0b7c8c8f435b01b200d9a124b0b950a6e432423ffc1fde07f903b601f441f7c293c427a013d40f6087a6429a0225c117e865642552277c0cbc273a525886c44363233980cec06b606bf030bd185c8604032423ffc50c890830657043c03d8419090c828c464f1f0a6e47ff811a811cc291107f781fe40f2807d107df03fd91eec87ea45138311c0c8486c6433b035f80b04291348be104a88be081e14324100114dc85be54602a37851c28a2714760a40451b28a9602a681f69188e064248ba058c8537216f9191e8619061b030dc0fd886424362a1b190ce80676034e835781afc09ff42c622c5d14ee0adf02b90c2f82df2323d17f605fe07eb2311c0c8486c6433b035f8516c309e0f7a0f7707b7a8d98200216f9097c04c010468f1f85372160851a4853e051381ed80ec290be518e28cd08be093d84f1e939e14dc84f61464a3119208c1ee10c44904609228c8f428e014780f9a87b64623a13683ba01f600ffc0ffa03ce01d601f9c0f7e43f72a2d50b02875a14dc84f6515b0dbf06fb81c24117e84e444ef854982002124551128c4e030201558511ea3420617a1af50d7c8ce6033a01a181aae06ad06af035d8126c858d42c62177516ac0b0f458f02c7c0994286902c021144207429b90c0828814617a291c51049ec214dca78f1440a291c0c0c27b04617a411436641245191ea869061721af519cc0686036401b34126ca7c30c9b0c8f43848391c4b62854945bb232b80a5a0b5f1434830b94f3a13140d7b227e191f06484723839dc21a02dda457e939a0c90a7d413fca9f990cb819160bf8191a0924864845bb212a4129c05ae02a4a9ea00c5a8656426602999000c100508fc085e02788536832421b991b9e905b46cf01b480cd2073a41490401424922df90c908490448fa11c811cc094e0413a16f52186847e039121b481b3c06e50733039bc49a686ea037e038380c8ca7cd45eb09ebc0c9c14da09248709470b21b480daa0dcf0392a2018200aa060221e86d206e30373c500c849053cd0207823b41249094c04a9404905580ad30492540421b484b62894e0248237390dd286d0036a81cc80e7285ca1ccc0e6f42e5040145bf219210da20dcf0733039bc49a68827424821915172c065d4b49049253f821b481b9e091f4258012c40a92a03d16ed049243848391c0a92896716ed06d106e78247d40d4047c0f6b0492486e09f5d0da40dcf048fa12c00a928708470b21b400daa071e039282d785bb419210e120e7741bf04924737a1ce50da406d5038481ba510142df94f92864545cb062d82492934d4afa06d20248225392d8c29b914be9ec6092487364737a1ce51b3c06d2036a81b380dd40e3f072381ba40920891f44a709578da6c16c8332c189909dc10050920891f52af0968d4f3e042d09e3049246e72373d0da006d206fb0391c139c84a816ed0401442f090786172199533d21af6092484904282819150e6c8d9e036701ba840d424fa0802a77f09250b7e432423ffc0c5c251512a509c310ba40ba7032a01d50172e0c9f032901fe14ea43e3a08fa08fe049f21ba91bae8d9e036901b980da21df7104f0492448fa1b991b3c06ea071781c68127c858802da0b2e86cf01b400e440720369b040142492383d0e10870946cf01b400da406ce037501cc81b9e0e6f02482247d0c8aa5a40413a23dc127c88e60c5b049242df29c44485e863e0338895bd0bca05e8061721af519cc0686034d09cc50da40dd7038489cd80a92852d0299014c4127c87b2449f82779114c418a150c27211393223fc08f89cb21b9e0e660737840cd4b4a124209248dd703908391c127c84a9369b091f4373236780dfc0e07266504924810a14a00da40dd7049f211f0123e86e64374a36780daa0e07039c82879140c191614dc8b4602d301fc54b923fee4cf685441346a707824829b4c48fc12490c908fff12b209bd50b5005a903fa2986c0ce20fee43e2290010c600fde447f8247d495c2cba08028b7e47ff89ba50984098703caa40191cec86d003c521c1028749aa04da48671080321ce91cee873c46cf01b480daa06e6036881bb40920891f52af09b4c4daa1f2640d408e6127d240043180f8793548492853723ffc4d740ff643e2a8ffd191e864847ff818c018bc0fdf4326a23fc195c091f4373236781c5e071a039d019590ccc0588165d0492432423ffc19be066e032b21ce91cee873c46cf01b480daa06e6037681241123e87c552af903382df23ffc4d4026a307532638833881fb94c5e95be0b7ca40042f282f3c0c600c2e516c01af50d7c8ce6033a01ad81aec269045a301d4119343ffc1d4c261e0fd50a6e45bf219211ffe061e03fd219c41ffc87c85340a2d184b923f9a4800863007f3223fc123e9667143d05be45bf2323d0c908fff131fa17540c3c0ca7075701fe94c38266a02e521ad919cc06bd4a0f04914249216f90bca05e8061721af519cc0686034d0992c44780ffe431801f211fcc88ff048fa1b991b3c06ea0703828790a5a05320298824f91ece893f04ef2229849b4100509248736439ca36780daa06ce037501ba40920891f52e207c8930a216f91ffe2564130e03a984c580ff645a383f7d0fd4a62f02e521ad919cc06a5437f05be42f282f3d18e416f91ffe240042f282f3c185ca2d8035ea1af919cc067403f521ad81aec0acf51dba35682d3242f853723ffc0fe88b4602d303f794b923fba0924864847ff897f1169e05a8079381fd116ec8e4743690373c123e87c4447f840841fbc87ba52ff03fb94ade85e449a70a6e4513a4e58200a2df94b8c84c204c381d100f1484914537216f9191ea5c8447f81e494b94256f42f2817a00c620c2e4326a1af51afe8cae0673033b80d0c069a0352097400a1c852d0543014c42c249ae30787224fc0f1089de449b2291c12ae05120a850e074382a36780da406e612e10490853721455272c247d2cce287e4b7090be204285f208f8047e4ab7064846eb81c241cee06564249211f014cc093e42530549831f259c836901241123e8dd74abd06d20368a075832421c241c8e0e7702a4a43745bb4100108700568441b84da82482957848fc191511ce18b608028492449f2241d08e406e450b9882792b7a179049a686d206df8375c0e120e3e0723895d84afa0490448fa100509248fff12c30209d08e42580049f211f03e2c10050924842d047b824f9094a22fe4aaa847202c2910f85bf21b990dd28d9e036a81c980e72934216fc86ce436a236780daa0736039424d082df2323d0b9486b646b7233980ce806bd06c3830b90cc2319a0b7c8cef5191219e00bca76ca08f894be08028492447f25319297882784a70129816ec8549433485b68249219210920891f4239024f9096004b102a4a2dd9197c2d7a0b7c86c84365233980cec06bd06b7881846174161881ac39bc49a685fa0c8d0401424921ce91cee873c46cf01b480daa06e6036881bb40920891f4413a11f408e424fa0924864842c305a6d42e222a450eb0195908fa0b6741e905be4647a17294a3486b64330a0c6861721af519cc0d570afb05be42e5218c9260a35ba156e2b3e0b7c8c8f4288828d8145e05191282017290d6c8d6f4673019d80d7a06ca0617a30b90cc293260b7c85e5061721af51afc8ce6033b01b200d8c07c94647a31780c8492900f6b04004248a3ffc08ca08ce024c01d700ed88ede03b90201c101c0927024b24c885178ec6912d8641923c8c8f83180317d1fbc16180da440ba11fc209e0924864846eb81bc80e120e47073b819590a680b67084e81525412424fa16fc8e4f073782eb90c8c8bbe0c8b0bae46cf0726867301ad8fc3c5274647c16f948fa07744338892ec0b9486b646b7a33980cec06bd036508c9c617c1790497085181d8d24ac0617a35f90cec0d4e055b015950aa21da20b30891f438d236783734323d0c0c060c116c030b90d7a8ce606ab81ac01aee06c80326a92640ed485a2124d02ad83b522b3e492e3b1a0ab806310b210c8f455b015954922866202b7057d85bf217a90b2004ce03b5218e811fe091f437321ba51b3c06d5037f0381c0e4c0739050fa2eb90c8a8c5613ed24775200281980c0c8afe47ee8649486105be4617a1af51afc8ce6033b01ad81a4c05ca4537214552314323d4142246211fba19244860a25b0320a1909188c845e0b7c8c8f45bf88afd0c9220d350690339819ee0d57035a018180b7c8fff0617a1af91afc8d7f433a019d819dc0d1e034c035380d8c068d0352019050c848bcf02f2818c00bd0062102b2a595116cc08af053723ffc0b00857d4453a2b78087409af425c826590a8484e909c322be0b7d04004248a29b90b7ca3e8443f8110008840ea703ac219b448208b7f120a830bd0d7c8d7e433a019d80d5406c6028a8323d457e8642432c05768647a8198457e8caf112d8642853729004185e86bd46bf233980cec0d57036301454191ea3f74320a19840cc42bfe0c080a6e42df217290d6c8ce6035e830b90a2a20d342a122ad456f06ca0c9b040042df28b6046440c2e42b422b3d0d7a8ab70673010390d6c05550b9504004537216f9191ea3ca45fd817f817fc0ffa430aa19b40d7a86be46bf233980ce80676033901aa81a9c23d002b422b3d156e67d20800a3cd42b222cb820021595105e89f214dca349433688d61474ca3c14365219d80cea8036477c8eda0848082f081d05be4647a8ed50bca0c170326a32bd1d6c8b2020048ed0464480360b7c8c8f51d62301c0bb0064d433088aec63f416f90b9486b9433c033bd006c8151006c16f945e8238211bd08e580b9486b6467301a940d7a06c1036202b3d185ca2ee42ad235c82df2323d471a22d8061722b3d0d7c8d7e45e7a2de82df2323d0bcc05e5060b82b3d0c9a8d4f4657833b81b1c31fa0d9086ca4673019d80d4a06bd06b788978617416f9191ea36e0567a1a951a9ea2d84673033b80d6c0d8e11aa85ca8200216f946cc855e02f308b6046441c780ad105be42e521ad919cc06a5035e81b1039000c2e51ad2323d0c928a7214dc851542a123421006a30291a89711860b817940c9a862018fd040042df21590084a040e441708c0d0c4417760fdca332455388ce80ad086041006a19c90cea8ce6033b01af43fe030be0d9406b9448506a546a728b6119cc0676035b01b201afc890a0b7ca31b5191817290d6c8d6f4673019d80d7a06ca0cf988c9461748034567c323d0c0c8546156c8c820ce4a2e70ceb060602a88159545448b6245b05c460b7ca3114cf9a1b210d948ce6033b01af41ade1f870c2b05be4617a1af51afc8ce6033b01ad81a9c05ca455b171182002595125da855e38f10ab60b9504004537216f90cda0c2f4b2a24bb50d7a8ce6033901ad8156c05ca42aa98d182df2301c0bb205d802b428a3516c429b9191e864d50a821984144e062818fd0ce6033b01af40d948b4a0b948d6f433b01b290a8c2ad8567c19d00cec06c20363031f9425e8a0e0d4a8d4e4673019d80d900d7e0cf98c2e8200218100aa4061542b2a2bd8084a0575420a840e8306030b91afc867606a702ad80aca882f450521740d7b1238433905ca50a80831835b485d0362412451ffe094716af05be4647a193541a68ce6035b083f40b94864248bb905082df21b210d948ce6033b01af40d880d6f09070c2f88172449848fc16f9191e85e6060b81595389619360b7c8c8f5148817291adc8d6f433a019d81b0e06ca031aa28482df2301c0bb0130918fd0c8f4352a353d19cc0cee0364036380c9a866118fd11d818fd0caf0c510c8f4303015b844f8860c030722638200230b90d7a8ce603390355c081c884715fd060c02f521245191e8afe42c022b780ada06620326a32d9189e89fa0633a12900b6224da12bc24da44a6193614dc8514053721454783c16f90ad09c7a159f06c44363233980cec06b60364035f9121c1830617416f90d9086ca4673019d80d7a0d6f222d049245bf218480b6a0966107301371067c1729182e30ba185c85be4647a18380c18064d482805ca85bf288dc324412490e6ca2352221061c030e86458249239bd0e7286d2036a8391c0dd205bc4258891f8200a124916fc86484887a1b481b8c0dcf06f7039981cde2048048fa124111ee04b1023e0257c08ec85bc441f81c891c8c8d9e0368037bc0df8073a06fb0195909cc84dd5104019150c8c8bbe0c5b0648431b0333809a8279a40f019360c7a19164074247e20781242092484a50254012410b7a90d31b9f203b1e0f0a6e42a8887650aca866c06a7244450e841b48737c124916fc8ba605d383fed0f02867102d3040b90da406d106e78247d0920a07550eb01b790dc08d9e06d381ba80e482036127d095f127d055a43a905a2031d0b2f82492129509a486f9044436780dbc81d60ad82d7a40f082220924969b448fa129840ea86484370244011b4e0cbe22d106c84365233980cec06a5033a88034e40471302b2c1b380dd4405e08008a6e42df219b4185e86bd435f235f919cc0674033b019c80d2a06b6034c035380d8c217a432121905176e21a3454b02a5c2b2c16f90b948bcf0318059510ed40750401b2150185d055106078864443128c2f4b4f87f0853721f611f3c866d2d470a6e42df2323d0c32061a03ff219010cda4b1a14dc866d102e8c2f8200229b90b7c84be04bf81e710f088b06033682fbd064480e45374303c0800849142712138110fe26de0d4a924e401b06d01b3f062d0c8b073a439e236780daa06de039101bb4815c42bc37e416f90d8886c64673019d80d6c0d7e0617a30b90c087e1e42b816fa0b7ca0ec42fa82f982e5484103ad4100125b689165061211b4cdac295d073c33980d90060e0c9b05be4647a85140c9a86c84365233980cec06c406b788184320c16f9191e8c17033081729425a1906401a04c809b5098f081d200e2c990b56196d04004248a119008cc27fe0c84a07a13ff094e103608c68b3d0c8f839323678395429b9144e190622e61ada0b7c8c8f4972827791a6c867406b701b240b9486310c9b04914647a3ffc0a3a04950497812e500441245191e851e09f504d241e305be4647a198442128ce6035701af40d820c2e430a217600c50857102b80b1682df21ad80b9486220ed107240b7904004248a119008ca12260b7885bd42da1f0582df2323d0d6c06c841db04004248a119008cc13fa188c81f2127c85bc485786ea8537213d84d7c80610b684cba2340172a0b7c86424320a311818bc172a0b5c32fe0c908709073b882b02a4c37f80e0a09f60a1d0656429a854988880e0f8647a1a190d108ce6033c01af40d880d9709110c2e90550c8f8647a19680cb24b1e09e484f045ef861090650c8f835e91fc834d01b21037c303d06241b2125b830ba40e01b22185e959309c10491436224b6d19cc08d73e8105300a850c5f0c9b06741a0d0a6e4647a802d135e86914349233980ce8069a036401a6040dc064d42929ff3852b065688be20a6835e81b10185e8caf0c85058241450e770b4510c38254854984d7a323d0d228d264693a33980cec0cee0364035f81b1c0c2e4617a19090c82866123b104924324212a414ae184d16ed0a6e4235023981e1e8a2740fb0c8f42ad015950d4a8d4e4673019d80d900d7e0326a18386174311c0c8485004362a19d034ec1818617c247d09208401423122319085a041d104f0ce60d39064d45372307884fc1b812ca616f60802891f4248223dc80dc1454537435f940ba8676062f96e682f285ca8326a42c42e5417805d74323d0d7a8d7e4673019d80d9006c608bb064d852784dc82df219c919de8ce6033c01a940d7a06b902b2a30bd0bb2172a0ab480d62144062d218104924887a1b481b9e091f4258812c00b7885494392a1b5470b428bc3e4c12c02a4c145414dc85121efd04b10b79056549028d4e85bf215a50bd82b5a40341006092486ce4368a36780da406e603910375c09209f280b7b05e20c110490489310c38200a16940920891f42de21080120e8b270ad3041d041f84e48249219210da2932e436902d9c1bae0e770861a5a2849f462e42004100108707e1609f21e1209f23afa09f21e8209228a6e4647a14700fb0866d0a851e8d3f7d09f70a0d1c69081d0bce0b9507104389238991b3c06d206d381c980e740e47039c1dfe82fc8ace860704e08b278672833b01b28cf9c124913de05494a3f81c2134b886d00371037d808ea84a509c905be4339219d519de8ce6033b019e00d2206bd036501ae409b499f302e521768617c19c90cea8cef4673019d80cf006bd036501ae433e6445a0b7c867d4e34233980c0845ee0bfc185616fc86d44f93a1b5417ec05fa03940bae824927ebc0a92947f0707a1c291b3c0da7037501b80127c9ca5424926971094a231a14dc89e70fb2a7e190a28086e043381e241f1e0ec603a48100114dc87c607bf81f04081c84f8027c819c90cea8cef47ab23cfd19cc0676033c034bc0d7a06ca035c867cc3b8a0c0f030a27be921068a6f027502638270418302e547dfcfc2410d420741de93e6c85a60efba7aa4f4e4100509248b7e432421304130e0eee42d306b8c127c86ea46eb21bb51b3c06d0036a81b980e000722037201cf0123e8a0e42de2241d0c5461363e3e0a6e4fb0a1450f9b41005092487490f9b23b180f8c0f8f03c483dfc0f82078a0413a13e00d9c86d146d323d591b3c06d206d3837980e000dd706ff824f913ee1f3f449f816640b4405f907c3a770ceefc1a1849b4124916fc9f274861a25380a0c85e0027c84cc826605068200a1e280ef4882742d3012490d9c86d146cf01b480dcc0dd70861a1241129c24fa0d9c86d14997236780da40736073b85e2c861c1005103e04143e2d04f8027c879e827c07788200210393e18339e3d3e1e9c42d507c287c3419c90cea8ce6033b01a081a1e49320ce80d3625d30f7f0f7707c0c09f01f010ef1093e45b3968a827401de93bee86e646e7a36780da40db70b4c966d85372323d0ce486754673019d80d4406bd068781b2823c019f33bcb0a6e428a07ae517dc074907630100114dc87c607c781e240f821dc5427c013e40d6c8d6e46b7a1ae51eac8f3f4673019d00cec0678034481a440d440d36068781b2819de11e00cf981039133c09ae4f62015090a4a04de097296648248a29b914de052e049b211b0111e129209f03d9a09f01ec609f01eb63bc210020e920ec603c481f0409f004f907c781f181eac8f3f48c0a67c0181e06760cf993288ef104da824921b991b9e8d9e0369036dc0dd40dbf049f212a0effc16640b4c05a23cd104924861a16f50da407224723237f81b3c06d004fb81ba81bbc1693049f211d02554100509249dec049f21ba91bac8dd74376a36780da006d2036a81b980e000e0f038e81c880e520736037201bd80e08072003688393c0e78054944f3877d4104e84140efb878780b7a859902d1078840bf21e5f077b01e000f04077e427c83bbd160e713e14dc851405830100109228a6e42df276c5124c0927024a0125412de1e4c0f23a12f81e3e84da42361e058200216f9152c07da4f230568827c1e45823619618200278e50fd88f6642360245d0d0486844673033b80ce40d2722fd1e250f14a11b0122e86824683a1a1119cc0676067701ad80d900d7e06a787758399e3d7e0fd08f5e49bfa11e48cfc1fc10f629cc0423c937f8ed3876ac160e76ba0c90856c05af219380c54065e027c078543c0416f216fc85a20483078380c88851042f689a78200a2df90c720c8605d72265c0a128420178f042a081d09174cb00d27831c917d8e24864582ce82cf83f4413e0b3642df90b4805bd42de25e2d0bf40bf6175d05a6047384908200a2df90c9084c102610261c141c850e43151a78849f8718522f8059902d301688160c76c60a848614429291b184c705ca83390598c207412453bac1c8a43432343d19cc06760348819d4ee841a090d088ce60677019c81a4e04d94200216f9133e109202e52595420742459122e847832bf06050b9505be42fa1b0f8248a1ad91ade8ce6033b01a081a1e722a080085be4433821b8081c937f4677a17d017dc0678035c85ca8ed02769c3b56043a03c101dd8ed5410e83be476a108741d6a0bf2769a08743bda08740eee07430729509f017970ef104004248a72783afe1d71440b012680e880ea703ab03a790ea09ca5427c813e01d1c8e8f42fc8762038e286a546a7233980cec4652191e86b646b7a33980cec06bd0365041342b5842de0800849145372103008c8046503b701dc40eb4876a43b4217e40a281c7709151d62077701df91dfc8ef603c001df00f041ca5427c01de10bf21c804352a465c6a74752908008a6e43c601f281f4c07d50e52a13e409f007a047aba17e40a281c834352a1aa119cc0678033901a50212404da4263040e8200229b90b7c9d2042a0829f823c086864687a1a2119cc0676033c01a940d7a0d6f06cb874a83a5c1d34454b02a5c2b34733c38d8079208548729509f03d7e0b7c8c8f45fd817f830b416f9171e0f3603f62729509f00f6642fc846050aa815a209228a6e42df27439171e0f3603f621fc9394a84f807b3217e40a281cf408c0a19d81a1e196f126d04004248a29b939e4079203f803edc0fd09ca5427c813e00f488f5f42fc8145033e010ad0854867cc126c9cf40207223bc21249cb648bc8691823701550cb14100109228a6e42df27389152c0a9702b321a951a9e8ce60677014500d0c06840ccd09168248a16f9191e9cc8049b21a191a1e86884673019d80cf006a5035e835bc1b2e1ccf42ff019280bf2422a0b7c9c6c0cf9815a1159e8c2f42ec9c6d8537211e039801cc2467301a08e4341ad80d9072e214dc85be4647a2fec0bfc05f9028a0464030ac71b033e60a6e42df21450122c8d074342219d819dc0d7e06938353c185e84d9426d22b3d0bd205da0b9505494707a1c291b3c0da70b4c81b804634100109228a6e42df212f812fc0e87075b83c580eec879142fc8145009b086914693a339819dc06860342024d923c00478122d051414dd0514122d089f390305d8185f0f9e4e4007cd8443840e8200215a1159e9c7142aa01574820417640bcc172a0aa8103a0d0486844673033b80d6c0d4f02df215a1159e8aa702ae05ca82df217d817ce172a113c24da0cfa8cfe4673019e00d9006c0361b062a197f1b1942c0845f016fc9bf847cb01f880fca05cd02e8070c00efa9c4807a323ed9087405f9059f0154433d085684cf9a48e4352c114022c418e82db4192138728c6f031d013e40a928e0f470b236780daa0e3f039d01c940cac85ae369b1c374dd18e6f83232184809f205494384a1b481cac6eb211cc04904373237391b9e86e946cf01b400da406d5039d039fc1bbc072d039f01c240e720549427c819210c240f464e09231bc0cac862a02d7032fd09548aef0c1506484322a1919187c062a02f9019590cc01c08022f04aa85372323d0b540b6f03352303c182c0615435ea1af919cc0674036401b3033e610b90c9b049245bf2192136981bc442d6812a00b5c094e05b786f3036b81b0c4369039dc0e800656433526f71092086e64374a36780daa0726039c82eb9223a191a16fc9bd505d721c991b3c072a039b1bae85bf2447417bc0646439b236781c5e071a0d901a828200a2df9098409870d71a697109081b240e01040145bf21921375684c102610261c0ba21ae3424206c790da40e770d91a36780e00072a039b028390c5406564637819190c2405860bf904014dcf21cd91cdc8d9e036801b381bbc6e2a0da40709027c854986cf01ca82fe4100516fc86484daa218a836b806464dbaa1b481bbe0e47073b82dd90cac8b670dc302eb90e5086d5036a06dd8413c13650c9a92390d23040145bf217b436ec082743672367d1b3c06d0037301b900e08050e4288214100920241a08e86d7608028b7e432421b440dca0705038c038dc1c9e10210413a1620175c847402f6817b00a20890642caa2d9c0cac873a46cf01bb8089212aa16fc86484637818e40cac8bae473ba1b48727c43010c8a86d20637818e80e420e4702db0b7685bf22e580b9c0c560da20191518de1b0936770401439b239b91b3c06d0036701c04104e8474361d040145bf21921191c90a202f006cac104e84740284a1c010e048d9e036901ce81cfc50b20c9086ce4368a36780da4073d073b942c86cf0381c34c2863a0a1d0b6f02c40595837281c140a1a850e431d09068200a124916fc9af342610261c34709ae342c701210d3342fb82e54265c284c67cc617c2df91c9e1ac8175d0b7e4324216b80cac873a473ba36780da40700039b0393c175c8c5634ed06484861a16f50da407224860236780c54073a0cad04014d0f0696034a81a5e431c86ba835a01ade218708e6024825a6d0dcc84f806cf05a64b3843bb911cc04904d2e242446e741b480da20827423a01124095486ee46ef236780da00db70375036f80e106ad6092485ad0254016b8129c1ab30d6421b48d5cc100516fc86d106d781c140e1a0e6f08602209d0c8c85ed02fd01439155e0a07084506dd06df8375c0e1204604c5d88ae8200a16900b440b6e0d41236780dac06de070b81cd808c088c64557813e0354404220d3b882785bf2192135260656473b239dd0da006d2037201c10351a89060503814410bda191235140644450386a350da406dd115d06e503828241850f42df90bda111d43a021b480dca07050483051085bf219211b8e0e07039d039fc120c0510432b22f7c335431bc32b465986cfc100509248b7e4324216b8129c050944cb81780104e86444368a31bc0da40e770cad168a09551a6146cf01c000e44103c34b90dc7070382418286c2df934a82eba08028b7e42608261c2834393d345086d2027c10358200a2df918ac1a4146cf01b382d320827423a0265c0a128701470321b401b4e0e6e036c03239177e108a09248b7e438001c880e6c05bd4647225380bc014260802849245bf213040984098703c9218e80a1c8e074382a36780da407000861a2538283412490e4c8e4e4727a36780da006d2036f01b7033f6430e08028a6e45bf23ffc0a94054e054f02a7c0aa005d603a683b380f1c0f9603e603efd0fc40fc603f281f980820041202e6817403098077d4c63a19c433ca89e7027c813e01e8c87ae428a19fa8254166c821d017e433e019f30ce4867a07db42a98207429b9191e8cd7210906c84365233980cec069108c0a131826d43398366c2c1c181e055125db18e208be0672414dc85f9028a029b9191e9999466b819b00a82064d436421b250d948d974673019d00cec0678034101a940d7a06ac033a81a20238a6722167c3eda08008491448ba245908d4199f081aa61a40da407020737866c9150c19b44315058491f6c893f023712498477840e8322a2858507c1001092285494294014a4220004624227066840f5c99a244ab024d911ac0b06084b840e8cb40492822b0661cc5dc12450b440fb643ee211b008f024da092499100c92a113832d685310cc3824f92cfe870a4c34a369c0b3205a2037003ed90fb896a7118d0648430901ba91bac86ed46cf01b400daa0e0f039501cd80dc80704039e015250a5206564637865c0120c0a1e4503017f032241688c2c4156808f00acf48c90916824921eb932ba093e46eb21b400db822ba08d8245e11ac056848c9091786770684823c811b884dc124514dc8c8f449f814a0327c08c6444b83d19181e0b070617a42a4215a06bd46bf235fd23c0093648e2833980cec0cee029701b201a4c06a402a1214940c9a93e124070648436f236f90dc08d9e03680369c0e74073e038501c900a928a66032b216b80c5405bd465fa1664180c0fb6458381544215a11c525db04924324211890dbc86e046cf0369c0dd40e3f039d01c280e48093e42940152514cc065642d7016f516ee85a20b6d049243242184812ac05320c6801525149e05290c77011890dbc8d9e0378037bc0df80e5e039d039fc2e0e84dc032b212c418de066a460b01845160c04f04617213381afc8676021d116d82492115812cc095f03d7263850b32059d081aa1f710da40e370b2d05a4318304004248a2c1823f890a90856835f923c0093648e2819d81a0e0d4e048ba2b3d11ac0ab7081d070a4c34a369c0b3205a2037003ed90fb8971908c50a6e47e7a19b40a2c62fa118c928f0af3103542b4a1b48389429b909ec05f8316b04f80b3f846284370219c27f6925d081d049245630168008741859427c014c4313c8546080321ce90e788d9e036a81b780dda0462446321158127c84a5044b85f8c7a3461d931228456023121b791b7e8d9e036901bc00e74071c0b83a12005a74124930fe05494a3f8383d0e10870a46cf01b401b4e06ea06f381b80127c88c642528225c2fc23d1a092485280527824f90dd48d9e036d01b782f3a231a092498600c34815250a500a4f0294824f9220006ea4463236780db45e761c1e870a470b236781b4e06d5037501b800e4a40ae09248937022b011890dc0910046d397008b2607ae832421ba90dda8d9e036a8383c0e44073c02a4a16f10a520b670cad0a6e4bec2279c0a900a8702a2813e409f00f4643d7260780bf2183c07e7a19b40a2a604a092485a60c15060550c2406e646e7a1ba10dd2905b46cf01b481b4e06d5039d0430d1cae0739303f0612037521bb51b3c06d5039101ca80e6c073c02de216f50bf85e2e092485a502b4a1c411c4c8d9e06d381ba80dd00490448fa2398b44c5fac2ffe048e4373237391b3c06d0037a8381c1bce070104d3813300a2085094317030f8240c31fe181e30be11cc0fb642cf05fe5168c17e70fb90492448fa59950dcc8d9e037501bd41c0e0e67049f2269c0b6a05b4063b8510847f81f710b380fb64583815442d10843826fb0de60380013300a128c3e032121b190cec0b070607835f8617c124914dc96c00b6e222182ed288ee047f811f00fb8893e437521bb51b3c06d5036d01b780e000e0f039101cd80e7804624803011382f0c17a90b4da16640b4c0fcf45f7813d80a2a179f4543014c40a1407ae4507a30f80c8486c44363233980cec0b07232b0a6e424683ed90b34179507e7a2fbc09ec05150bce01525149e056c089b053103d722c1c0aa2137d421a810e09bfc5e400a9296124286018a8322c19210a520505032b231bc322c1921191c8646432e0333c32b4124514dc8c8f466b819b00cda053a029e815040c9a8fcf436421b251b2e85a60673019d00cf0169b42de216f50d120d170344011a816be05aa04af0129049b429b92ec6866d07e7a16982d34247e09248a6e4ba605a6d091c859902d302d180dcc8dcf47e7a3ed90fb88d9e036902fbc0dd40dbf049f2118908ac07ae427a17198249229b91f6c971046cf01b780dcc0e0f02312247d0b3205a605a303f3d0fb88bef027b014542e32093e46eb21bb50da006d5036e01c100e7810060647a1921160c08ae429881525149e0529028103d190cac8a1e4330018b80c8286c44363233980cec06c806bf01935181c30be08ac07ae45830156823f88d7e433b035380aa21596092486ea037801bd41c0e073a049f240180a645bfa0c908462425a21b810b6a0da7032b21c280a52152614dc84f602fc85b950e12870a43690369c1b9e06e0048fa11890b3205a6022b03f3d0f5c89a7028a847f10a208d7e4317019d80d8c19060c9085494294814080cac850d42da8269d2cfe12d2092486484309023190dbc8dbe4370236780da00da7037501ce80e2c071e039681c280e48093e4803014c80a928a4f0294819590c1205b502bd02d785bbc29b90c9088e6029405a6d0b3205a605a303f3d1f6c87dc433682fbc2d4e08c6436f236f90dc08d9e03680369c0e740dde038504018b46c29b9112e0f46427a8303c160e05510617a35f90cec0d4e02ad056582482449881ac1005092486ce03750209d089224fa08028d9f03808209d083c041d0a0d05494255229980b5c195a08f824fa181e0b0702a8830bd26fe8d7e42ae819d81a9c1596092484560298824f90a5015260bba86ba46bb233980ce806c8035f11b2833b06998ac105be825c85428810a1b480dba0dbf045704608248a29b90970096e126d06e646cf0e07882d891f8b2d84008200216f9191e869a035b0172921060bff095704ee82df2323d17f605fe0c2906220b1904c909b51119185f0da70e490532024004b482d6916c867301a4426cc2258413c100109228a6e42df2323d2c048539029e058282c448816043f8110008820ea70403058c52c6e8b7f02ec0301c98b4323d25c28ce6036201909195e4b9e2c4812e1467301a380d220d2f035e81b1009c20614432124b950c424fb20b7c8b7f25d111e0434321a2119cc0678035e81b101b2e064242df2323d264e8bfb0657819350b04413609248648429902998127c86564376a1b5439e410010b7c897e04bf83a1c23c08c1f08598d0e8200216f92bf68404040782e180b8a53560b7c8c8f4ae8057702bce15c942ff02ffc0b800b87030a254ed0d7a8d7e4673019d81a0e0916448ba2358a864100109228440022083a9c100c040609b6853550c1a117824d504004248a16f9191e8bfb0ae4a110008820806020304db424e05356080085be454b01014081005c202e214158200247b0122c89174ad42235826da153b430684974081c8428021481098258a8c5e0ad5a56d119cc069a0ad804ed8647a1b100c848caf27170c8f434a81b20136c8c0e0c9b061446bf219d88c0c100114dc8c8f4aada55f82b2414220956819352a088c3f0a0d2106008341511034a81ad8136c9083027121851208a1a620800849142df24a6c250e1242091584a88126c933104db211e0081c84de041b04c4c25ca05ca430a24b7035b4323d25e81572432d026f823da86954673034fc0d880a4e44fd86428248a29b90b7c8c8f4a110555119cc0686034a81a680d6c06cd049b226d90b9490830297012b0095a0c0e04ef219350bd019962a60954d0a110555119cc150c4603953a85372323d0d4406c402a12190914bc4762080085be4647a19682a748ce6036081b100c8489fb02ec018a125ca046e0a9da497424d48426081d14f827f7049142df2323d0d0c06c80a86224d90c9a8b7f0256121d8200212450b7c95194943824d911de04ac023c0480c2a3e8ce6033905431081c8b7f041b13268647a1b10248e0641432121964984c29b9191e94220956819352a088c3f0a86233980d44124702a1214b8978c124514dc8686034d01ad8126c90830297122f8537219090d8886c54363233980ce80676034301b301a8e12760a85040042df2323d101e04080a72a2fec0bfc064a030a21af51afc8ce6033b036181a0e06c6048b24ac4320c10010b7c85ca48f601ad91adc89164673019d008500479021301b101a6c0d87080d12b28200216f929388a960a6504fed12fc097f03cb051a928e452ce0800849142df2323d08140440022083a9c092805ca48f6048740d6c8d6f448ba33980cec0cff036201b280c84864d42c513fd8200229b90b7c8c8f49fda12f812fc097f03cb051a928ee8a5e0a40252840c848caf0326a48e49c5c323d0d888ce6036401818326c100114dc85be4a0aa12f812fc097f074381e5828d494720a3ba2978291a8ce6255f04914647a1b200c9a9482032121b1525b68674025101b309f04323d195e130c264f07004380a36780da006ea039d01c2020c049ea14dc85424351233980d344ba609228a6e4647a29bc09420526048ba510c3414124514dc945b032121b111b1e8ce6033c01a180d340685049b224590a5c04ac13af049145372323d2894091743412341d19cc0676034301a680d900d47049b214b809d8927d0a850a6e4647a506828568a6f04fd850fd19cc069a0364046c427641245191e8682069f81af4122c8a4e4a17019350d928d97433a019e01a6c068804eba12b049b43078181e1852197e195a14dc8c8f4a110193514bc0c1e02a1213b123fa1a8a09228a6e43642365d19cc0678035101a209f1c323d0c400659031084fac238c1001092285be4647a4ff1102c0440022083a9c092805ca48f6048740d6c8d6f448ba33980cec0cff036201b280c84864d431001884238c4fc4080085be4647a10390ce491c2467302fec0bfc06bd0c29040042df215300fc0058227bf099609b504914537233fd0d008ce6033a01a181a8c093642970542826f04da83030cb685372323d27960642436221b191b1c8ce6033b033b80d900d4706bf0349c185e8c2e4826819350cb4127b0a8504914647a4e18273813b9467301a080d7a06c4048b241340c82864d46cba19e00d100936423c13098248a29b9191e8686034d01b20126c864d429703078209a86be46bf235fd0ce80676067701a801a0e0d26035202459122e85424256027ec09dc84da426f0a4e8248a29b9191e938b467301b200c9a8a5e0826a35f91afe867606770341c0d48091742508542834101b04122e846c046b86288647a1960195e0c2f435f219d00d542b9e080090ad081d05be4647a15a125da86a546a72353d17f60ce6033b033b80d900d7e06c70413423b0190a0b7c8b7f02e0017040b840b86096a8475c23840916448ba4d29080084914203011e4266284a109a8019090d8886c54363233980ce80676036401b301a8e473a0b7c8c3f02ec04bf8255a13090c8304004248a103908800441024a0487426788c4603110483108e286c846730cff8647a19090d8886c64673019d80d900d7e0326a301c993c27d850f41001080c08ef25e306ce4368a36780da40722073b905586bf0307c30a41001092285be4647a475c122c8917446b0106825e284ac023c04c4d0bb00c07097a01909243a48ee2472193626088c3f097f0190526128c1e030a235f90cec0d2609b50c8f4326a18d50d9286741b0f0400432124be11b1e841a033c12eb836221b1919cc06760364035f890d419090bba86c5433a0d7682df217600c0a4a5e092291fa126d0b070302015a1223030be0d0a245e0ce81aaa183e13b2183e486225ca126a24310c8f460f0420d216219360d3406b6084184ee8240014c82884339835ec1b111b1e8ce6033c01a180d0a4b2e08008491440b8119008ca049903b701dc4926c33980d0c478223c0245e0b7c8bb602ec8190922ee30be0c8285ea4362233986bbc1005218686d203688209d112c08c6436f21b811b3c0da7039d01c90860c367d0da01b920c6a190608f218d619cc1a0a0d22136a109c13b214dc8a5e060f018510d7a8d7f4673033b80d0c06a408f005428647a1a551a5c8ce6067701af41b2c46ca14dc8c8f432c814940c8489b643622339834ac24f90a9290d50dd506210c9b10ed1b7d0a6e4647a34780d92064d42928291c4cb4323d0d0c86884673019e00d7a06c406cb818510c848c1e032c864d84eb04d9880305498354219e00d28136a09228a6e4297029bc126c84a2196d060d093521b1119cc069a04cf84ed82df2323d0c82864242f40317809da869a469b233980ce81247436491d88647a19c90cea8ce6033b01b10248e86ca23b705be4647a18640ee2064248e2a1b1119cc19ca23d8122a23c0245a0c9a8c5e0ccb040e4477893682df21af40d88061442f2864182df2323d2470061442f28305c0c82864d4362233983644323d0d7a8d7e4673019d80d9006c60326a3178320c12b02774103908f008d6126d0c8f4339219d519cc0676035e81b100d9406144320a1984326c19350cf0365e0ce81b2614dc8a5e060f121882df246d0647c16f909dc869a469b233980ce806bd0362035b80c28864242ec05ca82df2323d0bb00c3f0901864d8226093e8363219d81afc47f214dc8a5e060f0185109dc86bd4673069a860f82c18617416f9191e86864687a1a2119cc0676033c01af40d880d6f06cb91b6841b040e84df09b688eba1834191e86824683a1a1519cc0676033c01b201afc0d8f23b904914537225bc096c24da0c288641432123178195e19360b7c868248bd216f90d0a91b0433c017601b1e190a09228a6e4647a128409440542452f01935187e4406080084340437840e82df2323d0ce486754677a33980cec0678035e81b100d9406b90321217290bb00c3f030a23078326c16f9191e86824683a1a1519cc0676033c01ad80d900d7e06c7817290c288642460f030fc326c124514dc9074049b225bc122c86824683a33980cec06b60364035f884f41a1119dc353e122c91751afd05be42cf015a10d4a8d4f4673033b80d6c0d8e02e521888321433980ce4103a0800867506930424820742698288413d853741ad82e54172919cc1ada0c2891110d8d06200c8506761a0f11710d8b0ce60d8906be433a0d5e832421848857419d81a4c13660dc0910046d3816b00e4816f60802915342d68430d0b7a86d2072321c910da20dcf03680369c1bbc06e00255211c8104e88760230210b448fc1005092490ec427c0451d10ec043c0413a1b45224a06d206eb893e8249244e820b605bc448fa1c890e488d9e06d381ba80dc0093e44af84608200a12492258093e4375237591b3c06d0036f01b980db80460448fa10b44574124912cc04b102302247d1b7e86d21b9f0648436721b451b3c06d20391039dc21a4430e16fc8bd705eb066a842b84628567a35f90cec353a2094172a14ec136a09b48c2f4693219d86bf4410849f412490c908dd703848391c1cee10c3449f216f112ce05b502a4a32f832b41c242a4c301c65b412490c9086de4370236781b4e06ea039d01c90127c865642da85bc8567a13650d5086780d2905340cad10c0436910c38368071682492192121a805bd42de216b021b8093e437521bb51b3c06d5070781cf00a9286690cad04924324216d412ce065642a4a1ce91b3c383e219e124a0da4391e0b7885ac02da8656839121c910e4a8d9e06d381b540dd406e0070b024f908c284b20a930e47073b840182dec2df91c9e0e6f05d72191517ae323a09ba13920a4a32da0aa415d614dc8c8f482684210617c19d01a6c13b21ade86760d950d9e0e450cb70c1305be4647a19c9214a42020b7c8c8f4343241d119cc0bfb02ff102285bf217780bc2323a14bc13b2209a424208fa053509690400480284918200221988234307c156e06154567215b857f4267826cc1b40380c16f9191e908a42ff0420d20a0193614dc85be4647a1855185c8bfb0336064d82df2323d0bfc418e14dc85be4647a19c90cea8cef4673019d80cf006bd036501ae4834429b90b7c8c8f43432343d0d108ce6033b019e00d7a0d6f06cb841340c9a866c0828030b90c1a172a09228fa7126d0492425d025d849f4124520a8323e0dcc8dcf46cf01b480e740e47080305bc864b89368248a323d0932193614dc866c06038c2f85372335c183c30ba0c0830be15fe86bd46730d57821b040e833a06be8229040e836f2367837541729081c86b9433c0cef83020ae784a705bd86cf01b480d9c0dcf0413a23f848fc39dc200c40ba080286d106e78209d08fc247e1b7e0dd707238231908c4849242de216f512cc04a8127d0532127d0d9e0d9d06bd0c2b040143688373c123e8490423f0239c413c29b914bc0c1e13bd093e422a08278249219211bae0ddf0384839dc200c05494533814d0127c8656444b823980b5c12aa20021922081c8936433aa19d8687c33780ce0195a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17203 21298 == neg 20 ||| pos 27 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 27 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17203 21298 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [13, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [5, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 25 (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [27, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), (sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 2 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), (sz.lift (by decide) (m.bitC 46 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 3 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 1 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), (sz.lift (by decide) (m.bitC 6 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), (sz.lift (by decide) (m.bitC 33 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 37 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 39 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), (sz.lift (by decide) (m.bitC 46 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), (sz.lift (by decide) (m.bitC 53 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 2 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 2 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 27 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106)) (b20 : f 20 = true) (b27 : f 27 = false) (b36 : f 36 = true) (b38 : f 38 = true) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = false) (b106 : f 106 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 54, 73, 77, 79, 90, 113, 145, 168, 193, 206, 212] := by
    by_contra hno
    have : (neg 20 ||| pos 27 ||| neg 36 ||| neg 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 72 ||| pos 84 ||| neg 96 ||| pos 103 ||| pos 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 54/2=27 by decide, show 54%2=0 by decide] at ek; simp [b27] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b27 : CertH5.Sinz.extAssign p w 27 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (27 : Nat) = CertH5.slot 26 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (26, true, false) (by decide)).mp ⟨i, (coord (q i) 26 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b39 : CertH5.Sinz.extAssign p w 39 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (39 : Nat) = CertH5.slot 38 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (41, false, false) (by decide)).mp ⟨i, (coord (q i) 41 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b27 b36 b38 b39 b45 b56 b72 b84 b96 b103 b106
