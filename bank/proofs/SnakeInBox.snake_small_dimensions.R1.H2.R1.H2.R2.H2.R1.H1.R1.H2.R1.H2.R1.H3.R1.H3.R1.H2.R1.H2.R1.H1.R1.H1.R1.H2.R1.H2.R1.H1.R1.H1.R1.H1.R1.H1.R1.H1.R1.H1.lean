import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 4496351235))))) (.fork (.fork (.fork (leaf 1275158531) (leaf 2348900355)) (.fork (leaf 4496384003) (.fork (leaf 2348965891) (leaf 4496449539)))) (.fork (.fork (leaf 4496580611) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307))) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 10939850883)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (leaf 7147429601283)) (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))))) (.fork (.fork (.fork (leaf 11545744547843) (leaf 20341837570051)) (.fork (leaf 37934023614467) (.fork (leaf 20342374440963) (leaf 37934560485379)))) (.fork (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 81922811273347))) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108311358775427) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 21441080778755)))) (.fork (.fork (leaf 39033266823171) (leaf 12645390409731)) (.fork (leaf 21441483431939) (.fork (leaf 39033669476355) (leaf 21442020302851))))) (.fork (.fork (.fork (leaf 39034206347267) (leaf 39035280089091)) (.fork (leaf 79187223900077411688054791) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))) (.fork (leaf 109411004637315) (.fork (leaf 109411541508227) (leaf 109412615250051)))))) (.fork (.fork (.fork (.fork (leaf 117877573070759544562450567) (leaf 1122313)) (.fork (leaf 13745036271623) (.fork (leaf 22541129293831) (leaf 40133315338247)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 13745036271621) (leaf 22541129293829))))) (.fork (.fork (.fork (leaf 40133315338245) (leaf 22541666164741)) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281)))) (.fork (.fork (leaf 40134926016521) (.fork (leaf 40134926082057) (leaf 79791760533807327459983364))) (.fork (leaf 84122371432583) (.fork (leaf 110510650499207) (leaf 110511187370119)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 84122371432581) (leaf 110510650499205)) (.fork (leaf 110511187370117) (.fork (leaf 110511187435657) (leaf 118482109776551452418818180)))) (.fork (.fork (leaf 1138699) (leaf 14844279480323)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043))))) (.fork (.fork (.fork (leaf 85221614641283) (leaf 85221748859011)) (.fork (leaf 111610833232003) (.fork (leaf 1155085) (leaf 15944059559941)))) (.fork (.fork (leaf 24740152582149) (.fork (leaf 24740957921293) (leaf 81000833945388945089052676))) (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109)))))) (.fork (.fork (.fork (.fork (leaf 112709673787525) (leaf 95118293082253)) (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112710479093893)))) (.fork (.fork (leaf 112711552966797) (leaf 1171471)) (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))))) (.fork (.fork (.fork (leaf 25840603766799) (leaf 43432789811215)) (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)))) (.fork (.fork (leaf 87420906365063) (.fork (leaf 96216999387271) (leaf 96217938927759))) (.fork (leaf 120295719893927177397289094) (.fork (leaf 1187857) (leaf 82209907429028706310520840))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 79724190736521) (.fork (leaf 97316511015053) (leaf 114908697059465)))) (.fork (.fork (leaf 114908697043081) (leaf 114910844559497)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616))))) (.fork (.fork (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912)) (.fork (leaf 120900256599719085723451528) (.fork (leaf 1204243) (leaf 14844816416771)))) (.fork (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 45631544647683))) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 116008879808643)))))) (.fork (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 29139004465157) (leaf 83418980840616371454885892))) (.fork (leaf 86321931657349) (.fork (leaf 99516339658901) (leaf 117108525703317))))) (.fork (.fork (.fork (leaf 99516071190661) (leaf 117108257235077)) (.fork (leaf 117110136316053) (.fork (leaf 99516339626117) (leaf 117108525670533)))) (.fork (.fork (leaf 117110136348821) (.fork (leaf 117110136283269) (leaf 122108149311589196837830788))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 84023517438318590189256710)))) (.fork (.fork (leaf 84023517546408279781031942) (leaf 87421443301511)) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823))))) (.fork (.fork (.fork (leaf 118207768879239) (leaf 118209782161559)) (.fork (leaf 100615985488007) (.fork (leaf 118208171532423) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (.fork (leaf 122712686017380005652349062) (leaf 122713866609000723063652486))) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 13745439023113)))))) (.fork (.fork (.fork (.fork (leaf 48929945346069) (leaf 18143619768329)) (.fork (leaf 48930482233367) (.fork (leaf 18143619751945) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376))))) (.fork (.fork (.fork (leaf 84122774184073) (leaf 101715094462613)) (.fork (leaf 119307280507029) (.fork (leaf 119307280507017) (leaf 123317222723171364021371016)))) (.fork (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154))))))) (.fork (.fork (.fork (.fork (.fork (leaf 2080612379) (leaf 1946378259)) (.fork (leaf 1946378251) (.fork (leaf 3959660571) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 698225385127853240133640929290) (leaf 10671595675)) (.fork (leaf 12550643867) (.fork (leaf 12550660251) (leaf 12550627475)))) (.fork (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115))) (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)))))) (.fork (.fork (.fork (.fork (leaf 18143888236565) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))) (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186389))))) (.fork (.fork (.fork (leaf 121506572230805) (leaf 103914386186381)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)) (.fork (leaf 87421577519247) (.fork (leaf 105014032031895) (leaf 122606218076311)))) (.fork (.fork (leaf 105014032031887) (leaf 122606218076303)) (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))))) (.fork (.fork (.fork (leaf 35736342749209) (leaf 35736342749201)) (.fork (leaf 35736342732825) (.fork (leaf 35736342732817) (leaf 35736342700049)))) (.fork (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910161) (leaf 123708011454623))) (.fork (leaf 106113677893777) (.fork (leaf 123708011454621) (leaf 106113677861009)))))) (.fork (.fork (.fork (.fork (leaf 123708011454617) (leaf 123708011454609)) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))) (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747))))) (.fork (.fork (.fork (leaf 124806583574659) (leaf 1351717)) (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477)))) (.fork (.fork (leaf 29139809902597) (.fork (leaf 55528894308389) (leaf 55528088969221))) (.fork (leaf 29140078338053) (.fork (leaf 88255274414894044026257412) (leaf 125906229436549))))))) (.fork (.fork (.fork (.fork (.fork (leaf 126945623549545180858433668) (leaf 1368103)) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983)))) (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 56628540203047) (leaf 88859811120685952352403462))))) (.fork (.fork (.fork (leaf 100617059360903) (leaf 127005875364007)) (.fork (leaf 127005338427527) (.fork (leaf 127005875298439) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 22542605918217) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120))) (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 90068884532266470469812234)))))) (.fork (.fork (.fork (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)) (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341)))) (.fork (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59927477723173))) (.fork (leaf 59926403915789) (.fork (leaf 90671650296583557193433100) (leaf 90673421238059478307651620))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130303739076749)))) (.fork (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61027123585067)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61027123585063) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 105015105904783)) (.fork (leaf 131404458745999) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 62126769446959)))) (.fork (.fork (leaf 62126769446957) (.fork (leaf 62126769446953) (leaf 62126769446929))) (.fork (leaf 106114751783085) (.fork (leaf 106114751783057) (leaf 106114751766673)))))) (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805)))) (.fork (.fork (leaf 33538661834773) (leaf 33538661720085)) (.fork (leaf 64325524299813) (.fork (leaf 64325524299797) (leaf 64324987297813))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676)))) (.fork (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))) (.fork (leaf 131781917195878797998850196) (.fork (leaf 131781917195880447467618452) (leaf 1499191))))))) (.fork (.fork (.fork (.fork (.fork (leaf 34638307680279) (leaf 65425170161715)) (.fork (leaf 34638307581975) (.fork (leaf 65425170161703) (leaf 65425170161687)))) (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (leaf 93696104730988573316399126)) (.fork (leaf 135802505322675) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)))) (.fork (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110))) (.fork (leaf 132386453901670706190794902) (.fork (leaf 1515577) (leaf 35737953558581)))))) (.fork (.fork (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (leaf 66524816023593)) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513))))) (.fork (.fork (.fork (leaf 106115288703129) (leaf 136902151184537)) (.fork (leaf 132990990575935767857922200) (.fork (leaf 1531963) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483))) (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 68723839311901) (.fork (leaf 95509714816837451367415836) (leaf 106115557138605))))) (.fork (.fork (.fork (leaf 106115557138589) (leaf 139101174472885)) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))) (.fork (.fork (leaf 134200063987519584241811612) (.fork (leaf 1564735) (leaf 35738356211759))) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))))) (.fork (.fork (.fork (.fork (leaf 69823350956079) (leaf 69823350956063)) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703)))) (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270))))) (.fork (.fork (.fork (leaf 64) (leaf 4362592317)) (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921))) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8657575993) (leaf 4362477601)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217))))) (.fork (.fork (.fork (leaf 17248559293) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (.fork (leaf 17248559265) (leaf 1109271653573455062324326301856))) (.fork (leaf 1597507) (.fork (leaf 54430456635395) (leaf 54430590853123)))))) (.fork (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 97926090784102505085681668) (leaf 97926681079912863791333380))))) (.fork (.fork (.fork (leaf 97926681115943859833552900) (leaf 117111747322053)) (.fork (leaf 125907840344261) (.fork (leaf 112713432342661) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630151028807))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 43435608825863) (leaf 56630687899719)) (.fork (leaf 47833655336967) (.fork (leaf 56629748359175) (leaf 56630687948871)))) (.fork (.fork (leaf 98531217821732469624815622) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))))) (.fork (.fork (.fork (leaf 137220976660575446774595718) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 48933166964745)))) (.fork (.fork (leaf 48933166948361) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608))) (.fork (leaf 99135754527523827993837576) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 138430640403999518663131274) (leaf 130306155323589)) (.fork (leaf 114912724033677) (.fork (leaf 121510062301325) (leaf 121509793800333))))) (.fork (.fork (.fork (leaf 130305886822541) (leaf 139035177109791426989342916)) (.fork (leaf 139034586759936223286427788) (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)))) (.fork (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 52232238784583))) (.fork (leaf 61029271347279) (.fork (leaf 52232238784527) (leaf 61028197556295))))))) (.fork (.fork (.fork (.fork (.fork (leaf 61028197523471) (leaf 100949364644900102929465414)) (.fork (leaf 100948774286038799349235726) (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)))) (.fork (.fork (leaf 100949364644900102929432590) (leaf 100949364644899552838074382)) (.fork (leaf 1712209) (.fork (leaf 62127843434569) (leaf 62127843434513))))) (.fork (.fork (.fork (leaf 62127843385361) (leaf 123709085556937)) (.fork (leaf 114912724066449) (.fork (leaf 123709085556881) (leaf 123709085524113)))) (.fork (.fork (leaf 102158438020455122562727954) (.fork (leaf 140848787191138354948751506) (leaf 1744981))) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))))) (.fork (.fork (.fork (.fork (leaf 102762974726248130400632852) (leaf 102762974708232082422267924)) (.fork (leaf 102762974726246480931749908) (.fork (leaf 121510330671253) (leaf 141453323896930263275028676)))) (.fork (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700))) (.fork (leaf 141453323896928613806145684) (.fork (leaf 141453323896930263274913940) (leaf 1761367))))) (.fork (.fork (.fork (leaf 52232775720983) (leaf 103366625961301253300994070)) (.fork (leaf 103367511432038939215151126) (.fork (leaf 103367511405016791359471638) (leaf 103367511432038389123694614)))) (.fork (.fork (leaf 122609976631495) (.fork (leaf 118211661586583) (leaf 122609976533143))) (.fork (leaf 135804116066455) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882121)))) (.fork (.fork (leaf 66526426882073) (leaf 66526426865737)) (.fork (leaf 66526426865689) (.fork (leaf 66526426767385) (leaf 103971162662587912732344344))))) (.fork (.fork (.fork (leaf 123709622509781) (leaf 119311441764553)) (.fork (leaf 123709622509769) (.fork (leaf 123709622509721) (leaf 119311441666201)))) (.fork (.fork (leaf 123709622493385) (.fork (leaf 136904298930389) (leaf 123709622493337))) (.fork (leaf 119311307448473) (.fork (leaf 136904298930377) (leaf 123709622395033)))))) (.fork (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 68725718556701) (leaf 105181121531399715726983244)) (.fork (leaf 105180088500219139439820828) (.fork (leaf 105181121531399715726917660) (leaf 123709890928845))))) (.fork (.fork (.fork (leaf 139103322218709) (leaf 123709890928797)) (.fork (leaf 139103322218701) (.fork (leaf 123709890863261) (leaf 139103322218653)))) (.fork (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661))) (.fork (leaf 139103053652125) (.fork (leaf 1826911) (leaf 69825364418639))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69825364353055) (leaf 105785658228184424664186910)) (.fork (leaf 140202833862871) (.fork (leaf 123710025162911) (leaf 140202833862815)))) (.fork (.fork (leaf 140202699579551) (leaf 144476007398866557538517150)) (.fork (leaf 144476007394360208863641758) (.fork (leaf 123709890961617) (leaf 145080544100153216969933008))))) (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339)))))) (.fork (.fork (.fork (.fork (leaf 6778806307) (leaf 7181492323)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718396003) (.fork (leaf 7181459523) (leaf 7181459491))) (.fork (leaf 7718330435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))))) (.fork (.fork (.fork (leaf 16309330147) (leaf 15369789635)) (.fork (leaf 15369789603) (.fork (leaf 16309346531) (leaf 15504007363)))) (.fork (.fork (leaf 15504007331) (.fork (leaf 16309379299) (leaf 15772442819))) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15235309731) (leaf 1193447346517305449837751713954)) (.fork (leaf 1876069) (.fork (leaf 64328745918563) (leaf 59930162520133)))) (.fork (.fork (leaf 59930162520101) (leaf 64328209031237)) (.fork (leaf 64328209031205) (.fork (leaf 55531981545509) (leaf 107598678076773038304034852))))) (.fork (.fork (.fork (leaf 130307766132963) (leaf 134705812644067)) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))) (.fork (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 1892455))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365639) (leaf 61029808365607)))))) (.fork (.fork (.fork (.fork (leaf 65427854876743) (leaf 65427854876711)) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (leaf 131407143526567)) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642313) (leaf 66528037642281))) (.fork (leaf 62129453998121) (.fork (leaf 136904835915977) (leaf 136904835899593))))))) (.fork (.fork (.fork (.fork (.fork (leaf 147498100659037338362216616) (leaf 147498100659037338227769512)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 67627146567755) (leaf 67627146567723)) (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))))) (.fork (.fork (.fork (leaf 138004481728683) (leaf 1941613)) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 130307497500845) (leaf 139104127393965))) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823)))))) (.fork (.fork (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463)))) (.fork (.fork (leaf 140203773452463) (leaf 149311710749391465442230478)) (.fork (leaf 149311194236051052899713198) (.fork (leaf 1974385) (leaf 70926084202605))))) (.fork (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880)))) (.fork (.fork (leaf 111225898279994892218925104) (.fork (leaf 1990771) (leaf 67627817787491))) (.fork (leaf 67627952005219) (.fork (leaf 67627683438643) (leaf 138005152948451)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (leaf 68727597867061)) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 136905641074869) (leaf 139104664461525)))) (.fork (.fork (leaf 139104664330421) (.fork (leaf 134705544077493) (leaf 151125025727869210456785076))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))) (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 113039213249465437307715638)))) (.fork (.fork (leaf 136905775440087) (leaf 140204310323415)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562420147570182111414))))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393817)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445145505848)))) (.fork (.fork (leaf 113643749955257345633878072) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833451)))) (.fork (.fork (leaf 8255332459) (leaf 8255332411)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147))))) (.fork (.fork (.fork (leaf 16980598971) (leaf 17114816755)) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))) (.fork (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938))) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))))) (.fork (.fork (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 68727731888189) (leaf 114852675792886373586534460)))) (.fork (.fork (leaf 141304224768245) (.fork (leaf 139105067245805) (leaf 139105067245789))) (.fork (leaf 139105067245757) (.fork (leaf 139105067180253) (leaf 139105067180221))))) (.fork (.fork (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)) (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991)))) (.fork (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423))) (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 141304358985975))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358985967) (leaf 141304358985951)) (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919)))) (.fork (.fork (leaf 140204578824415) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 2105473) (leaf 70927023743041))))) (.fork (.fork (.fork (leaf 70926889525313) (leaf 70926621089857)) (.fork (leaf 141304358772929) (.fork (leaf 141304224555201) (leaf 141303956119745)))) (.fork (.fork (leaf 154751987681179281534091488) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4243717) (leaf 4210951)) (.fork (leaf 4276489) (.fork (leaf 4309257) (leaf 4227341))))) (.fork (.fork (.fork (leaf 4243725) (leaf 4210959)) (.fork (leaf 4227345) (.fork (leaf 4292881) (leaf 4309265)))) (.fork (.fork (leaf 4342033) (.fork (leaf 4227349) (leaf 4243733))) (.fork (leaf 4210967) (.fork (leaf 4260119) (leaf 4227353))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4260121) (leaf 4276505)) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971)))) (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357))))) (.fork (.fork (.fork (leaf 4243741) (leaf 4210975)) (.fork (leaf 4227361) (.fork (leaf 4325665) (leaf 4227365)))) (.fork (.fork (leaf 4243749) (.fork (leaf 4210983) (leaf 4260135))) (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521)))))) (.fork (.fork (.fork (.fork (leaf 4309289) (leaf 4358441)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (leaf 4243757)) (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))))) (.fork (.fork (.fork (leaf 4210995) (leaf 4276531)) (.fork (leaf 4325683) (.fork (leaf 4227381) (leaf 4243765)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535))) (.fork (leaf 4227389) (.fork (leaf 4243773) (leaf 4211007)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260159) (leaf 4227393)) (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4227401) (leaf 4260169))))) (.fork (.fork (.fork (leaf 4276553) (leaf 4309321)) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4211023) (leaf 4260175))) (.fork (leaf 4211027) (.fork (leaf 4227413) (leaf 4243797)))))) (.fork (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4227417) (.fork (leaf 4276569) (leaf 4325721)))) (.fork (.fork (leaf 4227421) (leaf 4243805)) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811))))) (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047)))) (.fork (.fork (leaf 4260199) (.fork (leaf 4276583) (leaf 4227437))) (.fork (leaf 4243821) (.fork (leaf 4227441) (leaf 4260209))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292977) (leaf 4309361)) (.fork (leaf 4358513) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4211063) (leaf 4260215)) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601))))) (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))))) (.fork (.fork (.fork (leaf 4407687) (leaf 4473223)) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4424081) (leaf 4456849))) (.fork (leaf 4489617) (.fork (leaf 4506001) (leaf 4424085)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473237) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4473239) (leaf 4424089)))) (.fork (.fork (leaf 4456857) (leaf 4473241)) (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))))) (.fork (.fork (.fork (leaf 4440475) (leaf 4489627)) (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))) (.fork (leaf 4538781) (.fork (leaf 4407711) (leaf 4456863)))))) (.fork (.fork (.fork (.fork (leaf 4424101) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723)))) (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4407731) (.fork (leaf 4473267) (leaf 4522419)))) (.fork (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269))) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424121) (leaf 4473273)) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4407751) (leaf 4456903)) (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905)))) (.fork (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755))) (.fork (leaf 4440523) (.fork (leaf 4489675) (leaf 4506059)))))) (.fork (.fork (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4407763)))) (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301))))) (.fork (.fork (.fork (leaf 4407767) (leaf 4456919)) (.fork (leaf 4473303) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929))) (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407779) (leaf 4440547)) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4456935) (leaf 4424169)) (.fork (leaf 4473321) (.fork (leaf 4506089) (leaf 4424173))))) (.fork (.fork (.fork (leaf 4440557) (leaf 4407791)) (.fork (leaf 4456943) (.fork (leaf 4440565) (leaf 4407799)))) (.fork (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4473337))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))) (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (leaf 4555261)) (.fork (leaf 4407807) (.fork (leaf 4456959) (leaf 4424193))))) (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435))) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))))) (.fork (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755))))) (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 1794059) (.fork (leaf 1794187) (leaf 15033171979))) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131)))))) (.fork (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 10200743955) (leaf 10201751576))) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 483347) (.fork (leaf 1531923) (leaf 1204283))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1532051) (leaf 548883)) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587)))) (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 14362001427) (.fork (leaf 14362501206) (leaf 1794067))))) (.fork (.fork (.fork (leaf 1794195) (leaf 15033171987)) (.fork (leaf 15033589856) (.fork (leaf 876563) (leaf 1925139)))) (.fork (.fork (leaf 1204331) (.fork (leaf 1925267) (leaf 942099))) (.fork (leaf 1990675) (.fork (leaf 1204339) (leaf 1990803)))))) (.fork (.fork (.fork (.fork (leaf 10200834072) (leaf 10939990040)) (.fork (leaf 94568200896536) (.fork (leaf 95667712540696) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 117657945423896))))) (.fork (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 11543085091) (leaf 11544059948))) (.fork (leaf 11677319203) (.fork (leaf 11678277678) (leaf 12080021539))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12080930868) (leaf 12214255651)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))) (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13422362659))))) (.fork (.fork (.fork (leaf 13423108168) (leaf 14362001443)) (.fork (leaf 14362632278) (.fork (leaf 1794083) (leaf 1794211)))) (.fork (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579))) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283)))))) (.fork (.fork (.fork (.fork (leaf 942115) (leaf 1990691)) (.fork (leaf 1335411) (.fork (leaf 1990819) (leaf 95669054717996)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 11543601196) (leaf 15771992108)) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 11677425710)))) (.fork (.fork (leaf 12550783022) (.fork (leaf 11677491246) (leaf 13087653934))) (.fork (leaf 109962840309806) (.fork (leaf 117659421818926) (leaf 14698266670)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123156980039726) (leaf 11677818926)) (.fork (leaf 15772008494) (.fork (leaf 11677884462) (leaf 16308879406)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 14698315828)) (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 12080537652)))) (.fork (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12214362166))) (.fork (leaf 109963377180726) (.fork (leaf 117659958689846) (leaf 14698332214)))))) (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))) (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1794107) (.fork (leaf 15033172027) (leaf 15033917536)))) (.fork (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 1532011))) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 13422362691) (.fork (leaf 13423370312) (leaf 14362001475)))) (.fork (.fork (leaf 14362894422) (leaf 1794115)) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))) (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 942147)))) (.fork (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 117661166649416) (.fork (leaf 14698479688) (leaf 123158724870216)))))) (.fork (.fork (.fork (.fork (leaf 13422649416) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 14698594390)))) (.fork (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214))) (.fork (leaf 14362239062) (.fork (leaf 16309207126) (leaf 15034179680))))) (.fork (.fork (.fork (leaf 1794155) (leaf 1925339)) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 15033262176)))) (.fork (.fork (leaf 15772418144) (.fork (leaf 15033327712) (leaf 16309289056))) (.fork (leaf 1990763) (.fork (leaf 1925235) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17c9185487ac4136215e105a44e2a63cc628a98b9687b8a615308010be4826f46a9229090ba487d247f921d8b0bad82aec2efa3a290b9d87cec1176178b04258292c1776161b064d88722745309bd0be98274c2c060d030f0985ccc2cc60ce3041d8c0a61096089b16444ff261002171b17648a6224f9309bd0be9878ac1a56172b0ec58212c3c9617db059d8236c2b76380890e4cee2411522ec98bf8856043d822c889d64c7814559315790fdc4cb2610020c710b388560411ea08a105c64e326594217669464c912418c63f489064c5cb418593f498be987f2c1856162b0ec58212c3c960abb041d832ec649135498be4823541532089904544c5262fa61e2b0b958762c3c9617db059d856ec64930ce31124c7b4c13a617931a24c5ecc2e65244984de87f2c5f6209bd0b158dfc43c961603065d8274a771317c9046a85f4c14d216690b1a821542e661e131b484a626137a1fcb060d8246c2e360b3b04e98d224109608db0bbe8340c5913172d0fc64d226100217c9046a85f4c1a561ebb045482a643e920a690638859c42c6a1581042a822842e660b8d0f09823d25213080106b082b842b013e0984de85f4c2b161f8b0b258762c10961e4b0bed82cec3d760adb1c04c274c2efa30098b018784c7fe30ce317f8c598c2e6537f184de85f4c3f960c2b0b158762c10961e4b0bad82aec10760cbb0bbe8338c13a616631b78c784c2e6526f18be482354137a1fcb059d85d2413a60a990589822a42efa0d2b1078c212c11b53f718ec58212c2eb60abb041d8968256e315bd0f41895c246e30801053085d842b01357192d8820ea4ae3158306794e5c610021f8b0fd5885c6794215809f38c561411a92e718ade85bd42c9a0c4d1ed88790c180522719de08e8846a42347185658272c3b161e4b0bad82aec147625a097d8c5df46f631d8b0bad49ec619c63bb197c887cea57630c530bbe4cec6122609d291d8c253415993db18ade859341106379092d8c212c185539b1842585b2a53632eb10b9d4c6c63b160b3a90d8c2cec7d631d8b04f54bac62f161f9a9b58c7f4c2ec63c609d58c212c55631fab05dc4cac62ff63a910ebd82b74696317e70f5e492c6180221310b6e8a3843d7a097b0ef385f9c3cf60d070b3d875ec130e17fb0f7482dc43c820be10b98876843b912131860087f2452221785121882f8410221e410f3d8a34412f60c870bd4490c63f923dd117a085af43b9215e70bf3831ec3af61f070bfd85ea447a30a190b984f74618021fc9196885ea43e0e0887063d859ec2bf61e0704fd85cc43b921da105e84cb463f920d190f0c85cc43b9224d185fd8e34612f60d069468c7f4c10f61e7b063d825ec2bce08571ef08a38256a31ea106584cd463fa61f070b43831ec2ef609270af38295c3b6a1ebd0b5e82b74702136518fe482c6450221db5056e87c9c3d7a177b0ff34d1462f1a2451841d8212c113528518aea85ee260a317b904f18fe463f562f918425820ea6f23094d0b6649e46508217a89dc8c594416dd2b918fe487f4c190e0b2705f38215c51c217a90b5e82c643c7a1db50479876ca6d230aa30f3949a4676221db49d48c7f243fa615fb0bfd831ec3af61f070bcb85f9c2f521db30f1e85af27e23178d05dc82a6c3c960c6a9d88c2d543b652b118600856f418ea16750b6e8d4463d7a316105664e4462cf60c669488c7f243fa62be10f5e85af415ba28110bd487c1c2d0e0c7b0bbd8249c14ae1db51c08c342c3b6528118fe487f4c3c7a0b190ed9876d42f2e0c7b04934af865dc21fc899f0c25ec17cd23e192f087f227bc316bd16f0c2b746bc31e3d0ed94978617f60c8705f3822c42f520d190b5e4bb862bce17e70ff3831ec3af6177b0f8385fec3e4e17a90458824643b6928e185f38215c41c332010f5e4fd8612f61dc697b0c5f2411aa163505f48792256c317c90f34825a43ce53d618af3831ec11cd3561846a85f4c6282332104f14c58659420c6690b0c5e2c2ed60a049730c236c10961eba9330c56d4640208bd1930c5e5c44c30c7b0af34f1862ae60ba29630c59ec2ecd346185d9876ca48c309bd0be98562c4f423a209030c26f42fa61e2b1de089e863b1616230f118a202674315bd044185a0c17a52da1842a8f5026b430855050249686628234a09cd0c5c24534317550b8c4c686100234010be44fa8610961f8a9750c20043cc22c409350c7ee412f217b89550c765414ca0d249150c59ec168d3ca18b1c82ee25943167b0ef34d286137a17d31f908788c464225410b994fc8611aa09bd0be982b8c3dc616231990c222c2e65232184de85f4c3c462ac09a90c20042f9208d51fe0856042ea21e6104188d3042d3208a89d10c2354137a17d30ac587e2c2c961d8b04258792c2fb61ebb056d8fb027f8317c904708a304698208a89de0c2354137a17d30f15834ac2e561d8b04258792c2fb608db0add8fb06628217330445895043dc62ac1863185df2658316dd0bd448b063f921d990bcc85ea2698308d5064c82344106128c1846a85a643d220c309fa0c798c3dc52f418f038341c18f6097b0bcb82f9c468332010b5e4f5062f9217d30b9485cca4a8308d5044582a8c13c53141846a87c2c2cc61ee29720c7724179208891d20c33c43c812a418bed8762c2b352241847082dd43f192c4184708560268831d8b042d491062f161fda9c20c2b442b012841863d87c1a6083177d1020c560415b62f818f258592a6f031d8b059d87b4a770308e90f5e4ae0618f6097b043d8341c3c8208890ee44960610ae32011b404a60618021e7b0683879043e121dc89b40c2fec190e0be71540c2ac419621fc90b5e87af41a320ae90bd44e20618f6087a9440c5f6c15c53081846a835943b8617b89780c30043cf60d070ee482f243e1208f10f204f40611aa1e8506024d40611aa08550b3182412520308d50f518345415f13e018bd4827443c813601846a8765415aa2a01862282312640330010fe948806100217c90b8f8d0062b0208a90fc58212c1a553001854585a2c3b65) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb67142088b02596b0b3b0f9d8762c10960abb041d883a2416b09d30f8185cec2f1616da939ac8e543e913b358fff832dc3d5a1db6919ac26f42c0616a31e8a4d4d62f9227c904544e4d63f1a245104f14c4d62c561f48909ac5cb4715224510fc64d8d614a208950f744e8d63cc60a04951ac798c7ad132358ae582cec66d209d2961ac23543ffe1d7105ae878543ce530359fea888947ad13fd58be98598c464227d5973085cca77ab0b6b0bad88c843c0923d58f2a85c627bab1d8b0bed4b75616760cbb0ec58792c3c56162b146a487562f9217d304f287794140926d5840085f242d021eb104d885ca42d1e1d8f1a224935662923f49146acd5243e9130d584de8340c3c062f5584e98dd56776209e293aac7b4c2c860b3b0ec587b6a46ab1f5d044e8b556180228e104bd879ec3c8208510558857ec2ff60c7b0ebd85e5c2fce20e0992ac29ec44ab167b05034f15618f6167b0ed38319c47613855947085db460ab097b0fb3481563cf61e409fcac762c17552f95860489e526f2b1e530f6949e5614121e529dcac274c160617b899cac762c3f9523958b6085ee27b2b09710f388224a6b2b0bab0bdc4965610021ec104e0875d4118a08929f4ac2c8414092e958fd4822a26d2b08d5042a8598c19c617db061d8762c14961e2b0f0d8d5242c6928958be9829ac3cd61d8b052585f6c13763ff09d8ac23542fa60873068a8f45613a61fb9059d8762c14d539158b3d8261a522b0d130b994c4562eba1fac908ac76cc15ba2e1584a6833326c2b1fd30f8385a1c18f6177b0b2b8295c64021db3056e833ca702b1fc90558857ec3bf60c7b0b3d87c1c18ce17a90b6e8573267cb39110efd48f9610560d3b0b9d835243da61ff104048794a63cb08d50be9826ac2d761733068a878542fb12ae58be9878ac2e561d8b0f2585f6c167615bb06718274c41cb1663043985cca5ecb097b0f3d4dd962bc20b8d044d82a6c10961e4b041d831ac19c62565840282ee272cb32010eda4a59615361e4b063585ee27ccb0801046a826f42fa63d250f2c82564179e1daf04378780410fa1e7d17d487b4c13a61e631ad488a9419c617db0fed820ec3b16178b042582dac12760d1b044d8281410aa1d950b9685ccc3ca609130bfa8ca9611ea158c9152c23542fa617b30b9982154140a26a905b54c29611f217149052c259c3ece15ad05b64dc962f9208d50fca83354115216690f394f496100217c918dc8ef14162217110feb829dc59d22e2586318889416761d8b05b5878e42c09222584de85f4c3da609d3062185e4c2c0a0b6b0bb58762c2f1632790b5d8d122778b17c912a289d14527224c51484878a42dee0c6317d4826f43ffe1ed3062985e4c10863aa90ec585a6c2b360b5b0f26830f4419124c58be98562c3f161d8b042582cec64f21ebb112449d16137a17d30ef18763c13a62909059d8d5163b16158a92a2c26f42fa63d8513228a4e43bc61d8f10228274a4c8b08010be4826f414fa24450f5885bdc688b28c905a449116137a2b8505c187b4c408b0b3b065d8762c3c961e2b0b1588e12570b31491fa488e166a9217489ec2c20042f9209bd04d88c014527237f90ede8fc143b161fcb048d85c6c16761ed304e982e0c1086314905c68d5243e921ec105d6823d27e0b17d30ac5878ac157617bb1aa48bde47e921f49112485f2411aa17d30b9d87cec1176178b04258292c1a36161b064d8cb2411520be90bf4858d414e638058b998a0162f2617f29802c26f42fa61de31fd48587a6ff317c9046a826f42fa629390ede891e464f21d8b0ac5878ac6a922f7906718fd243fb6083b061d87d242f16084b05258346c11361f3b0f0d8cb2413a608a904398fde617d2163497bcc20042f9209bd0bc182e0c3da6173b045d832ec2f160a4b0f258346c1936162b05c687d243d8232c91d3cc56042fe208a8993cc26f42fb60b3b06718d1e617061ed2923cc26f42fa62bb9067182e0c3f461ed31bdcc5ccc16763bb98ec582aea577317d30bed820ec3b16084b055d87cec2e6617930f694c6e62f9209bd0be98588c3c460d230bdb85a3c177a0c1f067185f6c3fb6083b0ec585e2c1096158b0f1582dac1a360c2b044d8a4246a9217490fa48cb2411520be91c9cc77a43c0929398be98b3a43fae16f7110c8bf6413a60b3b0f9d8762c10960abb041d8a2a414c617330b9689502607315810404831c411512fd98400826f42fa61e130b018340c16061713166c8a42476b23f990ac082284171a171b044d8326c3b16084b052582aec107608bb17ac4b3662fa6158b0fc58762c109617db059d87aec5eb30ce31bacc7b4c4eb316f30b994ed662fa63a590ec5878ac157635490b9985d241856162b04258792c10760cbb067185bcc3da53a598be987f2c2fb60b3b0ba48338c3da635490b7985cac2e661e4b0add4fe667132299915cc8762c2e362c8895ccc5f2411aa1e2b1aa4822a417d2163518148586a533308d50be982a6418e21f490fe5830ac3b16084b055d8586c107617330b1a877cc19c538998be48235417aa33190534879a43e9215c1041585e2c129533199e8c85cb413c53d19840085f6c3fb6083b0ec585e2c10960a6b06b585fac185608790b8a87d24118208f8910cc20042f9208d504de85f4c2efa175b046d82b6c3b16084b0f2587f2c1836091b0b8d858ec16760d2b0b258274c6a9229090ba487d24659208a905f485fc42c6a1581043985d1412e208929674c9f2451923e0917b44e3a611aa08550b318f5a241d309bd180485f4a5ed308010be48caa4162217111c344cda6162617130eb84f5a6137a1e0505b585dac3b16178b0bed82cec3eb60ce31b34c274c4cd316030bbe4e9a6137a17d30b018784c4b5217329634c59442bf60ab09234c29442f51386984de8daa42efa3ba91fd4c274c5f531f3b0425820ec71513ba984de85f4c2c061e1312d485ccc6b5326a9055d496a611aa08550b318338c3c0a17db1754c762c16d536a98bad89aa63b163aa98bed8e2a255531d7106a44caa61002) (ReplayFast.packedGroup 6 0xb3b04e985d142c0608931fea825c453c624c511128e78e1a42158094f1c9a8c533931e38be4826f42fa61e2b055d8a18c115217330ede877a471d13ce3840085f24137a3e631572822a42fe21de90ff8820244b5235630ec58562c50c615810ede87b0463e935638be982cec64f21ed304e9821cc72e93e63846a85f4c5c7a36950b998ae8c3c2628631e31c762c183632790b1a87e546a6928638be4823543c560b6b0bad822a446421f951c9c4ae8e11aa09d3059d85cec3e761d8b0bc58212c3c560bbb0b0d8dc942c692ea3840087a044da926a38400826f42fa617010f808cc8c2c461e230f198338c2fb6083b0ec58212c12760c2b0f9d85d245f2a1ed29991c2004137a177d146485d6c3eb617490ec585e2c3e420a090604834841676176b069d8d4046f2922238400826f43ffe33830bda8d70c533a1e5904ac8575c3eee1e2f0b57826bc3b5e0baf06378bbf45bfa2f429ae1c20042f9209bd0be983204162217110bdb828a42efa28c91c7485d6c11b61f490ec58212c2b960b3b0f5d8274c2e660bad116e4bd0e100208d504de85f4c3ffe299d0b2c8796412b21f770b57826bc3b5e0c6f177e8eff410aa24031e218274c2f6617331ddc8dd327887173b16ea85e2c2ce20d1b047a4a10e2fa609d3059d85cec3b16178b055d82eec3ce6173299c1c20042f9208d504de87ffc607a16590f2c825643dae15d70fbb878bc165e16af04d7876bc175e0c6f177e820a45bfa3bfd042a876545e063f038ec58d6525e0717d305e582aec2e662c0304e9832ec5baa1e4b0438858ac2e9209090fb687d7474062a4d0f97832b444053a0385968880c426a1f2e9101c267419ea3db49601c5f4c2f66240396ba8a7d2700709c70ae3831ec2cf61f070bcb8349c458239649dfec23542c6a0c1b0ec582dac74692dfd8be4823542fa60cd5053482c543e92347d0fe54bbf62f9208d51fbe8274c16760cbb0ec58792c3c560b6b0b15822a42e921f950ef4830127efb17c9046a85f4c2c26367d0fa487f2c18561d8b0425878ac16d60abb0b0d822a43f2a0a051072858d26cfb08d50be9821c4587a3d3d060a8335460fa347d8ec582dac15762ff105024c1f62f9217d30fe585f6c2e9229bd0b9985aec2b76178b0f2585dac2e560c050ef4822a2537b17c90fe487f4c15e616630671828141946176b0bc58d854125622c10454827a42f5216dd052887ba43d0e0b87063d85dec2f2e0d57190088cf619e61db29e9ec23542fa62e3d0b99821542cc6163505028baa418352e3d8be482354157615bb0ec58792c1836172b1bb64b0f62fa6091304398344c69da1d70981ec20042f9209bd0be98d53479ba0a81058885c442f6e0a290bbe8a32471d2175b046d87d243b16084b0ae582cec3d7609d30b998244c45bb0d130eb84f376100217c9046a826f42fa6299d0fda88a74171a171b0f8d8226c19360a9b0ec585e2c10960a4b0f25878ac127617eb0f1d8586c10760a2b045d831ac2e921f490f698274c773a08a90fca87fc4101216350f29821cc2e8a16630b8a8c6b419c53b9d8be4823542fa616710538829a4112616350bd98dd92533b080104de85f4c2b02158b1f048762c2c461e230bed8338a453b08010be482354137a17d30fff82ed410ea1f370b078357c1a7e173f045f832fc137e0a3f1c968584c6bda3bed1ba68762c15761733042a8c0742c6a0a690b0a824543e92082b051585e2c149609ab04358a0762fb217b8980ec286c2c36178b0425878ec18563b4c9df6c5f4c2f66099d11a687d244bea0c2a9af6c5f2411aa17d31db68244c10e60d131a76875c43e921fcb06158762c10961e2b0b0d8ddb269db17c9046a8572c3b961d8b0bc5878ac1436376d845487e542c693b6d8be485f4c5cda1733055d856ec3b161e4b0fe582cec2e561749106687b4a5cdb17c9046a821542cc627ad0fa487f2c18561d8b0425878ac14d60b6b0b0d820ec115216351a968338a4f5b08d510d68762c17560beb060d85f6c2c6a0ce30ba285c54635b1d790bdc486b62f921e2b053582dac115220ad1b4a8338c76b2083b0ef48212c3c0a1fab0fdc879e42f7120ad8be4823546a5a16350b0d8212c18561fab0ba4877a44d421e049a96cab244a5b16d10f024e4b62f9208d50be98274c1676173b0f9d832ec5baa1d8b0bc58212c3c96087105e5878ac14d60b6b055d8772c3f36161b041d858ac2e9226cd045487e543bd2163518e685ccc2cc63ac906714c73611aa17d30b39878542f5a1d709366c5f2411aa08290534858d4133a1d95048487db419ea1f5d1eda4c3364aca16349066c22a43fe208091cba4dd363f96163b1da6c7d242ce20a71044948d3610e23d4d867a87d745569354d8fff82cb4571a2a4d1f268d9342e7d3e4d8400891842b01364d8f56828fa4c9b1ee31520858b2549b09bd0be987e34726a171b044d8326c2c461d8b04258292c1576083b045d8c504689209d295c6c84d47669338d84de876f4177a17bd0fde821f44daa24491f0485d243e92350d040085f241a020a0906048dfd414d23b0d04e982cec2e761f3b0ec585e2c10960abb05dd8586c77113b0d84de8784c2c062cb51b4a8e5d43da5350d840085f242b020b110b88828a471d23c0d0b8982c4c74d21d71055d8762c2b953c0d8be98274c16761f3b0ec58212c1576083b0b9982a8c53e937f58400834042fe2353495fac21ec3cf60c7b04bd8579c10ae234092fac212c107629f58f318338a63eb08010be4826f42fa624490ba487d2418e216c11a9a877a43fe208091bba8580c15462335107ac274c71d237b897baceee42e6537759bda8784c596a1ed31cba8598c19c62d75841d8d5d6109625758fd585ee272eb17d30b998794c2d76178b069d4b9d6180215bd1470825ec3cf609a704b387d9c142e1e410f368300c2fc215ad0f86831327f6b0a4b043585ee26f6b080104e9882d4197616c10f258c4d27b6b31b511608a38412f609670fb38ead2636b1f070643831ec12f60b6704b38ead62b5a096c955ac5db470aa))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc090f518792418d20cf8913dc2004137a0939069c856042b16164b0ec58792c17560adb116d8f4ea4f7708011c5d88b6c5a7533bb8bc28593a477708010ac08caec171535bb84f5857ac3b16178b05d587d6c45b60bb8975dc2ee47f2a08eb04f5821141a4932bb8bc585dac74693cbb8bd4828f46f9534bb8bc28587a49771785060f4e2ee10021f5b066d82b6c2f160a4b0f25857ac15d6164b109d4ccee47b60800919dcbaa417553d3b99ed85ee25a770bb905d58762c2b1608eb04f5884ee2b0208450604834926c771fc9147087af412f615e70ef385b1c18f6167b0b2287c1c130e38ab0bd485bc43dd12fdb8650856026fb71f491df5821aa77b717c30fe18300a67b71ed90bbe48f6e2b1621cb0ac04b76e3c560d2b0ec58212c17561f8b10edc2ee4100209bd0f1c8f28475b7177d18658560265b716a30bbe48b6e137a16c31d8d4b36e3c9634db856d85df249b71e4b056d4e36e2bc21576946dc5f4c2eb608db0ec58212c2fb61ebb18a08934c6ac1335b9e5085ee47ab716d90ac04b56e137a17d30b118788c2dc5295b9bd882eaa62b709030bbe4856e3b6a09270b93831ec3af632ab0bfd82ac264b70965046a4896e10d63beb0ba44b16e2c0609e29a2dc20043f1a178d13cd875d4141a20409fcdc780c2f06177c9bcdc75d42b01279b84de87e342f1a1575060685df27b370b5104544b66e3cc61eee9acdc2b2c13961d8b0f2582aec1476231a9f4dc762c3c552e9b8668820c26d371db3134dc7b7449353a9b8fd58e6c41861329b9f5087aea45370bb90b998eee41755349b9eea878aa49370b3d065e4e26e3fa6087b0f3d831ec12f61657042b88cf24e3726eb14704ec6e1386177c958dc79043fb217c4918dcb86c13c53d1b8bcb876ca5a371f8b0ac04d46e180215bd05ac823641389311b8fe487f4c7c372de10bd44b86e11aa17d30f858cc8274370abb0f5d8762c10960bab160dce5c42db217b8920dc762c2f75381b8bf885602503715d305528771240371fc90bd48221c2cf609fb05e84efae14960a2a95f5c20342b0133eb86b187c1247d717a90ee8832c25bd7294b0bfd4d7ae156233e505664e7ae2fa617330f518244c50853eeb852882b325dd72581062689bae12f609a69d75c931453392aeb867082584533a24c50ac04b3ae2f2e0a57063d85dec2bf616871075c32c415621dd112344ddae14a20ab093b5c7d7419993b6b849385c9c3e4e0c7b0ebd85dec3e0e17fb0ff38aa0252d71fc9065487744196217fb1d48875ec7d553a6b8fe987c1c2d0e0c7b0bbd8249c2bce0a570eda85af4192a206b851e876ca7f571e4d06164beae15e21d9d1d5549eae3b16084b055d820ec2e661ea304f14b6ae3fa60cb10b8c85fec3c7a1d7b0ed98faae2e4e0c950eda4daae109626ab8f9d87b4a75570bc91c688960265570c010fe4821ec3e0e34ab8f2085e442f5138ab8600829ec2b8e1e410fe085f041389372b8f6e876d412aa1db29595c2c4c2ef9332b860087f243fa60ab10afd877ec17f617fb063d859ec12f61d7b043d87c1c2f2e0987068385c9c3c823201047887b24161217a9044a876d43dd209551be5c7b743b6527cb8fe4877442caa17a9044a876d27b9709990b1a4b72e2f9208d50b4c83264115129cb8f03831ec178d21cb8400826f42fa60b6b0bad85df446420d231f4a87812799709bd0be98588c3c460ce29c65c79341a5928cb8589831b261971dd90bdc4832e100217490fa48be545c95274b866e85ea276970cf50fae8f5342be22e749ea5cd14413c52d4b84ce827d41899254b9a2082cea7297169106184a52e3af617e698a5c5b746561214b8ec58f92e17560bb89725cf6542b01364b860085e5c10ae0c7b04bd857ec3cf60ab11a25c21443c81244b840085f2411aa09bd0be98aecc3e321ed505ea82a64113228731a8582a041a220b110b8885edc14022c8b1345876f42c060aa3107a49a2e2fa63bd50ec582cec13a617b3181a4b22e66163bd50ec587aac1756096b0bed82cec19f20ce304e98ff541a26281c9985c26f43b7a2a349e85c7af464c21db29a85c26f46a921e2b0495834ac2e561d8b0bc58212c3c961fcb05d585c6c2fb60b3b0be58236c2b761ed304e98584c5fe60bbd10744bfce10021fc904de85f4c3fa61fff14fa8588c2f661733057985e4c628208530fc985df4165a1d9f0f1f85ed43f6a1f370b078357c1a7e173f065f826fc12021f0105c682424147e0b49054e821c42f720cd90fa2888042eca3c730ed985e5c14ae0c7b0bbd8271c2bce16870be2822d4112a32738b5e889ce2c7a17a89e39c2b74192a28e11fb085f1270e70c7b0bcb4a1ce100209bd0f2c825643dae35490f318858412552bb38400826f473661e010b80821f43cfa22229cd9c26f42fa6223312998fccc60661e23069182ef418fa0ce314f185f6c10761d8b0425830ac2e921f4906388a18a7e6708010be482c442e2217b7050083404671a2223063189ec444492533840085f24137a17d30b118c0cc16221711050083404671a2e251111488ce100209bd0bda824043e021fbd0b3e8c0f260670801146485d243e9220d306388ce3453c60c631262856043e4208a1069089d542f2638d313698762c16d636d39169858124da717d3059d8274c2f66374c9169c5f4c14d60abb0fdc8934e3d4617329c69c338c1076084b1cb84834e100208d50be98a44c6b262a53171e8da542e662ba30f098b0f4118216c11e31829ac2eb61fb911908d94e15f20ce31d29c91041ad52a53840085f24137a3b151572891e459b2289504548dfd43f721ff10404856043cf21ec11bba8ff542efa0ce31eea85d6a6b2717d3119a8ca4c14e615791564829ac3b160beb059d85c542e8a09d29949c5f2411aa09bd0be98b8f474261d8b0f15829ac16d6175b0bdd822a43f72177d119087e543bd217e90f51824142e660c430bf94a44e79c62413171e8e84c3b16286305518c78a742708d50be98306c1676163504e982154689124138400826f42fa60a7318f18762c2c76) (ReplayFast.packedGroup 6 0x34b70fe4823543fa62ccf0fe7879944a5e2f770ece877243c0e0d07063d825ec2f2e0b271c178a3824a5f302f12e78767418021fc90fe989bec3b921e410f038341c16e20c7b04bd8989c2f2e0b271c17c5ba43dba26909817c30043fa6169d1fe38790416e20bc913138781c5e821edd063d828f47a3525cf860087f243b3a26fb0f2082dc4179226270f0385ba418f62a27060382e22799f33e704e94b33e2ee2089516f38c13c4a9e0bf115a7876d4164e097b06838767417912b4f8aca85954185e24c7069285a74736d254f8fe98c03c3d92097b0f038241c2b0e0b27042b831ec2cf61db5056382d542caa1db30b2287b7471561ee89827c7f4c5eee1ec90f038341c18f6097b0b7385e5c164e0be70eda82d543b661edd055e87af42d3a0b3c9f47c7f2411aa24f710bb8c7dc681e097b0f3d8581c1a0e250f1bbb857442d3a0cb10657857ec4fee0c7b053287c1c2f0e1797061785ea42caa1f0916d54943e180208d518078790411e20bc90b4e832bc1aca220f05c4821446655220f8584830bc67ce2c669a07c7f2417f60c8711f54a03e3ba217a89807c30043cf60d070f20823c43d9127f78fe48a5dc2ba20cb10afd831ec3e0e17870bcb85ea41aaa2daa98fbc23543f9e1e650ece8dbde18022b9104bd879ec1a0e1dc905e4833c45eee1e40927bc7f2464020a570bbd85a1c7a2e17a897bbc22244aed3777846a8ae4412f60d071780877247aef0c2f0444829944aef297706574e5de3e2a1db494bbc2fc43e12281690bbc3004143a2b9104bd879ec1a0e09a70ee482f2448ee3a40963bc5e2c2f5615b8923bc30043f920d090bd0822242f520caf0f838787418f61f2f0af3831342cda1ebc96dbc344c67ae333704e94e6de195e09eb18d88b19a436f17d30bfa856342e36089b0ec58212c1576083b0b998b2de14c61ee29a5bcc804496f1797042b8295c18f6097b0bbd857ec3cf616871e9b4ecde13a616c5199bc5cec466f178b0f754f4de18021fc9065882ac42ba21dd11a554c4de179e3c97059689f5c64021797042b831ec12f615fb0f03879ec53ae24378ee482f24506f0c01065882ac43b4217c10f204df5e3b1616ea93ebc235473ae1f951aeb4cf5e11aa1e65068987854198935d79b8b8975e3b1633169cebc875c53af1f9d18ebc5cb43e5d21d78be4823542fa62c57172b822a43f522b9104bd8341c3b920bc905f8821c466ae17331c4b82dac3ed61d8b042585bac3bd6295699abc2354157616bb0ec585e2c2dd615eb14abcf95c185e2f01184b4f95e554208d4972bc5f4c1256172b0bc58792c2ed615bb1e2bce25c2e652c579bcb87f3c60ae17710b6e8989a60af2b9104bd8341c15e20bc89bcbc5f2411aa1e65068987854198a16eb0ec5878ac13d608a90fd48ae4412f60d070ee482f2417e232970eca83492652f0c2f06788a602792f3f41041d8212c3f562b169c4bc23542cc635a0984bc7f3c3cca3f178b0a823125e2f165105584dc5e17562b16938bc5fec52961ebc958bcb79c2b71331785b585b447a013d1786008c8042f2e0857063d825ec3c0e1e7b0ece8b85e3b920bc906848e902742f08d50be9879942c2a09d30f69858d41a2609f30b994a05e185e2c670b29886c43e492fe78ed98df9e11ba0cbc93f3cb19c2ca628fb059d4cf9e11760a4b0435856e25bcf0d65046a4d79e10762767042587e4c4d5531e785c185df243cf0801059d87cec11761d8b04258292c62cd32e7840085f6c10760a3b0ec58212c3c96158b0f158226c1396366697b3c5ccc5cc2177c93b3c5f4c2fb6083b0ec58212c15761f3b19d885cca4acf0b2104184e59e2fb62ea90b024c59e2b161e2b0b658326c6ccf158117508b72c54cf178d0b90820c244cf0b3b1fb887cea58cf08d505328594c3da53867842887b3467ca0ab09033c3004196215fb063d821ec2f0e1e41068485c62474f094d0f664f69e189a20a705464d69e3f922b9104bd8341c3b921e190b0c8ba9e2d7a1db50ff385dec3e4d2aa78b93875ec2ff522a797c882b8a794f15bd0b268829c11060c029c53c829c180528a78f0c85af2614f3f950adc4829e2b7a0c4d0f21859326e4f0a4b1393c22ec13a53b2792628f822564f16390f1c8a672464f16630f024f49e3f92087b0f3d831ec12f61e070af38321c179238fb0f5e4d89e3f220ab09313c2f2471a228e09513c7f4c16e20bc90f038341c18f6097b0bcb82c9c6e5628e09013ce4543dd13fc78fe487f4c3cf62bf504bd828f4190e085714708df2c2f5135c79575820024b8f16e105b08ebac638f08010b7088fea7d8f08d506458594c758d26c78fc28573a758f1ed3059d8762c11d609eb042282c92698f1f8505eb4931e18021fc9137d8790411e2363b05e48781c18f61f0713a54ad1e11aa09bd0be98778c17c60a5f06458770c1aca1d95051c85b4c436221fa9b23c7e1419ed26478fc28293a748f35bb06924a91e3f0a096e9923c5f2411aa17d30f728322c2c6924478400859843ec215809823c936c45b52047840085f242b161e2b13c3cf66c2b013b8784de88b6c2f72359b0f7182ee46b0f090312c3c7e0c2ef939878bca85cca530f08d50ff882e541a493e878f15834ac3b16084b05d58236c45b617b89143c7a8c3ef13c878f5d8b86a590f0b8b0bc5876aa490f1f830f714e21e44f627ba9443c26f42b161f8b0b258762c10961e4b05d585f6c3d760adb0bdc8b86c6a0f177d04818278a720f1d710f244a41e100209bd0be9855f42c461e23057185f6c10760a3b0ec58212c3c96158b0fd58272c500f15810bdc8330418613ffb8f1182b8a5ff716d904c88ea6c2f713bfb8ffc87b643ef133fb843185df247f70b610ac04f7ee2f920bb9175d82eac3fe21d8b18fdc78ac115121fb84de85f4c17c617e3059249bee3f92087b0f3d831ec12f61e0706438a384179238fb847485ea251f73eb105924c3ee7ef60bb8907dc9e442d4d3f7b840085f242fa60bab0bd5821ac3b16178b05258562c3c560a6b055d835ac145615810454821e42e66)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2db7295085ccc142a7e20adb0c5f2411aa17d30fe9981842b0a15b905d587eac10d61d8b04258292c3c560abb26308586c107608bb1aa4822a42e6609d30f6982bcc18aa16f30b09858d419c60c150651876d4124e0d27063d859ec2f2e1e570ed987b7419e56c61842987b4a98c368813e8082f3aa8c317d30bed82cec13a61ed30b0985bcc19e60ca306715818611aa17d316db93e843baa7b40a7d0c5f2411aa15850adc82eac2f561fab04358762c2f16084b0525878ac3b96161b0515822ec6a9208a90b1a8274c17d2091315545a6862f921e2b04f58a61c115161a1846a856149d417ea18b6387f1c148a1ea4a750c2354a7827721315094a8419aa30a70be982aece6421732a950cc17c894162a196db87f3c2eca0c2f0adc821ac149608bb163398302894317d30b998817c3b161e2b1aa49fc8413e633e70f695fc8611aa16350b0d93c8610964a00bb90d088447be08d50be982cb4dc420cd5142f9cc8611aa17d3102f8762c75de0c2f0bb287f3c2b720a150bd587eac10d6178b04258292c17b6083b045d87b4cfc4316f32f10c268c19c56e21846a85f4c60be1733102f8762c3c56354931c087f3c2eca0c2f0bca8ebba844308d50be98b6dc3f9e17650617856e417561fab04358f77c3b16084b052582cb43c56161b0515822ec6a9209d30f698584c10e616350f12835242e5a08711ea687cbaa78317c9046a85f4ca1820bcf2e809530417662db70fe788f7cbd820cd5058a829cc10e62ae504e9822a44bae0b3aaf60c2cb467ce17d304e985eccfa821fc90fe98cd443eba17a90f5e8579c3fce0c7b0bbd85e5c3e4e1db30baa876d2a98330a73e80593063f9209270f93831ec2ef61f070ff38c9caa1835d012da058306113a0caea060c5f4c3c56172b0ec58792c2fb60b3b0add8dd643dc57b4184398f33ab683494116db87f3c8b027541338083054fa831f150ae787de458ee0d6abaa0c7a8c2b9e1f1533805150675fe17d2bca0c5f4c14e6087317aa52506fc820c1522c090502c283083b0f7150506614e7480bf20d19048b026700b720c5f4c13e61df32b20c7b4c77621ee2a320c7f242b7a17d30fe985d8c3c6a458132c08d52440be1d8b055d85ccc15e663810fe787c54192a1db30bcb87e5c18ae0a57063d859ec3af6177b0af38231c152e09470b4385af418f217a9068c832142e0a0d4306b158e062f921fc93cc0823743d7a15e7063d87c1ced0165819853878aa8b030b2d11ef5e6062f921fc90be987f4c3c560abb0b9982bcc3b660a570bbd85a1ced0317a904f4822a414e208c50f7585e2c1436173b1d0b54a062e6616bb0add85e2c3c9623e50b95822a2e90317d3055d85ccc15e650810eda9a2062b2a16551d77830baa1031fd3049387c9c18f6177b0bcb87f9c3b665701846e87af2ce031fc919a885ea41aaa3651175352c06aa020c00b980cd5242c921e2b1beb82312fa036d010be957406a40223deb680c2dac15763c56ba80c2aec2e655501865882ac42ba2344abc80c2aecb2033dd50f715a40613c63a530fbc5c4062f920b3b16ea8762c14e231faaf00c23542fa61733055d85aeccc031d8b0bc58306c10366a01852a858d294031fab0adc5c8063b461db2a900c267463ad62018600832c46c4e15d10f205b0061aaa1dd10eda8aa9c196164018bc296004179d78018585876cab00308d50be988ffc4d8d7001846a85f4c56fe36ff1f3888f7c165a3a7f136385e14179e23ff8adc82eac2f561d8b0bc582dac15760d6b1c4b85ccc1a2a22869b7fcf9c479fe23de9d7fc5f6c167609e30bd98274a79ff0c010fe482cb410220be10f20879ec12f60c87042b85ea4640229d714684adfe18021fc906548a9fc64021797042b831ec12f61e070f3d899fc5cff081105f0879024cff1d9d1b374e9fe5b5e3136953fccefc2d0a247f11ef82cb453ae3e6e923fc300447be0b2d040882f843c82087b063d8579c53ae2bbf8b6e87af2677f08d51a5f82f3c3d0a31370ece830043fa623df05968204417c21e410f3d8c4fc57ea097b06858f2fe10ae2cbf9be58a382697f08d5109f8fcfc3b3a355f0ac28bc7a7e7f3e71159f87e743e5e172d11ef4acfe47be0c0105968204417c21e411fe38c4fc5ade0cae989fc90fc3f91213f860087f2417e23baf116f85b247ce223df05968df7c10221e41121fc21ec3cf60c7b04bd8249c51c22fdf8b74876d26fbf15950b2a830bc1a4a30a704f548f7e2b723ddf8be982eac3f56086b0ec58212c14960abb041d822ec3dc626df84f18274c3da616f31a2448b7e7abe169d0564832bc5ade30df0b568b6ba61bf08d504c28573c152a0c510eda8856c1a4e173d101348d7e130e1ee89eafcfe7c4abe355f85968e5ba4abf08d50ac287f242fa61fd31d4f87f3c5b6e339f0eda87da43d2a0bc90f03831ec2f2e1db305798a17e2e66305f985382aea40bf0bab0adc4fe7e124e0b27063d825ec10f60d071b374ce7e2fa615950b2a830bc75de0d250ec5857ac2fb60b3b0bc587b8c3da616bb13ac4ea7e3fa61771044a82f243c0e09070683831ec2cf6097b0bcb8795c164e2e1e978fc7f4c3b921e0704838341c18f6167b04bd82b1c178e17970f2b82c9c17ce3a1f044a8b87e3b6a3bef05aa8d182743f1fc90fe987f3c148a2db71df7878d42dd21e951277832f43b660caf0b058fdbc134a0c2e9df7c7f4c3b6a159505aa859543b660c2f0f6e8ebbc3b1617db059d8278c13a60ca30b09833ca75df17d304f582aec164a3cef842985cca59df0d6b12208278a49df1fc90fe985ba43d2a206b065e4fdbe11aa17d30b298b19c16761d8b04f582aec730e0b2496b7c56542caa27e706174e5be62de24f711374c5be3f920ca91f37c9bec675e366f86008772417923baf05b88790244df0c01046a8ae4412f61e7b06838772417923baf0f20823c43f9e1e651b7b4eebe11aa1f091ebb4cebe1a0e097b0b6e8a3825b5f1fc90fe98fa3c19522caf050e8f2bc3c0e0d07063d825ec2f2e0b2714708c804705d3caf8fb882f22595f) (ReplayFast.packedGroup 6 0xa431262878e43dc61ed30ac087f5c165a0b3b0f9d82c443e2209d70b9b832dc3b16084b04ce8566c157617bb0b0d85ccca0520bf30696540a611aa16350bf9828542fba0bd724f885af2ef9308010be482354137a17d30bbe87d6c11b60adb0bc58212c3c961dab0f5d8592c3e7217330ac08ff5410aa0b110b888f5a2d39308d505ea85924118951c9a6d885f4ac3930939051c834e49d1266c9068985c4c9a127c88b364c20042f9208d538a487b5417aa0a99044c963243b160bab18408338463420d110b888275c2e6e6f490feb5632611d609eb20c48211410a61ed30b92822ec18923fb4b7a4c7f243fa60bab04b582cec610217791633831842bc20bd70b5b832dc766a0a9d3048857ec2ff60c7b0ebd87c1c2f2e17e70b5e87af42c7a3cbab8a4c20042f9208d504de85f4ccf120d110b888280414524c490f698249410a6162520c48762c3f960c1b06a4858d4646a087317b35312611aa09bd0be982cec2e761f3b0ec585e2c1096175b20c4835ac2fd6161b0bbe820cc2f2a16350b018c292cf13080121c487b4cb7130b3b045d8762c1496158b04359ca2287130801046a85f4c124a08530b12906243b161fcb060d85d242c6a0ce104398560465361732a0c4c26f42fa6175b055d90c429d1308010bdb8f32c2fb6083b0ec58212c2b161fab3944c560419c23080b144c2004d61217c8be44c20042f9208d504de85f4ce3e217330bca8214c3da60b3b0b9d87cec3b16178b0425878ac2eb60d6b05ed8586c2efa24793684858d4e6126b098f58856c411897309840085f246a920d110b8885de413456d09b0b8823529a1317d30b7587bac3b16178b0bad82aec2e7671b0a484c20042f9208d52bf887a04136215b10b47920242b0a7c093ff897cc4f41317d305d5821ac3b160a4b0bad82aec117671b0be04cb6dcc2a215b905d587eac3b16084b04f585d6c107654510f925202613a608bb0525821acbe6140098b898ecdaffe361510adc94f8417563bb91ea055fc6100208d50be9953c4150217b72b78856142b720bab0fd5821ac3b16084b052585d6c1576083b045d8274c3da654511e77527c65bd66090b8f8c26f415761ebb0ec58212c167608db04e99fb843da556f1846a85f4cc2a215850adc82eac10d61d8b0525823ac2eb60abb045d83114f7c22db70b99553c611aa68f10ac2856e47f223ccab478c5f2411aa09bd0be992cc4816241710fde856142b720bab0bd587eac10d61d8b0bc58212c14961e2b047582aec17b6161b041d822ec6a920c450f698e85c5b6e08a90b99831542de616350671985c6142a09a2a0b8c5f4ca4e235490f15834ac2e566a910ec58212c3c962db7059d8236c2b7671b0a938c20042f9208d50be998ec413a60b3b0b9d832ec3b16178b0f258562c3c560cab047582aec3dd6162b06228b6dc198a3b370b99833542c2a1e710454856042fe217490b10820f4183163b18be98344c2e2651b10622936c611d60ceb05758762c10960a4b059d87aec19b671b1bdf085ccaa36317c9046a826f42fa664b10f6982cec19761d8b0f25878ac2eb60abb0bdd858ac2efa17330fd19644419aa16150ba285fcc115217e906a4592c6137a48b10bc985df4e162175aa458dfcc42fa570b18ec582eacbe6160b1913087c1a81636f312f985fcc6b2a21732af98d454411a96f318be982eac10d61d8b052582aec117609d3224887b4a966308d50be99a144c2a2743105da85cbc2b0a15b905d587eac10d63ddf0ec58212c14960b2d0f1582aecd342161b0515822ec6a921fa904e987b4c58ce08530f1f85ccc10e616350eca87894113a15ef0ba49fc44e1220c6125805d0c611aa4ed104e982cec2e761f3b065d8762c2f16084b0f258562c3c5609eb0bad82aecd34208ab041d858ac6a9273d1066a82c5475dd73d184de85f4c9ba20a53042985df4bbc21732a6e8c200411aa09bd0be98eb1c3e4a16d50bca830242e6615812ef09e5442efa0c7304318338a9da30801046a85f4ca1a21ed31d6382cec2e760cbb066a87b542f2a1d8b0bc58792c2b1609eb055d9a6841156162b0f9285ccc18121fb33ca885602a1a317c9046a826f42fa60a53042991c446a9259510b99821cc3f661e130bbe85d6c3eb61d8b0bc587f2c3e560bab0af58a61c115279511c5d85b542b717951bb8882002b2a308d5055d8762c175651518ac2856e2c2a308d504de85f4cfd2215850adc82eac3f56086b0ec58212c1496175b055d820ec117609d30f69951442e666c518b7985e4c4cd20ce2aa28c26f42fa617b30f098c79c19c56851846a826f42fa608450475833ac15d61d8b04258292c183617db059d834ac3d760cdb04e987b4c6a9265910b998214c2de617933f4885df42c06158506715964611aa09bd0be9821cc2f661e1337489fa442efa1585193c5fa463b3e17650b8f5ba4611aa0c250ac2858d2ad231ff106a459a46fe226090a348c7f4c2f2e0b573c005aa462fa61e2b069585cac3b16084b0f2582cec19d615bb04e987b4c188a449186898f3baf12317fb3f88875ec19ba34b0b848cff1c2c7a2bf4b048cda045eca6200bf88c5fec75221d7b046e8d2c2ee230c7105b4835043e91471184de85f4c1a56172b04258792c11b615bb2188cdbc42ef97d1184de82cec2e761d8b0bc585d6c3dd6177d0b8983312b22308010be4826f43da60b3b0b9d832ec3b16178b0f258562c3c56175b0f6d87bac2c560cc5046285c4c14e21e710bbe822a42b021fa30bf88590c12421748aa08c20042f9208d504de85f4c13e61ef30bc9858d42efa16150b89822a4766e1e710ac085fc42e921621060c5ef86137a09d30f6985c4c2f26177ca9f0c23542f2a08531bc08ebbabbc308010be48784c154609d3105a8a10c2e76095d0b3485e2c5baa0d1b148487d042ee97ee18b898294c2ef96ee18400826f414b21e5904ac835643dae0b770ed78780410fa61a10fd496d8411aa17d30ac2856e4175617ab0fd5821ac3b16178b04258292c157669a105ed820ec11760c2f0f6985d943f9e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xabb0f5d8762c109617db046d8c56c19c566458be485f4c3ffe09e50b14834a413323246a922c5f242fa615e506225f1162f9208d50af48fde2988b09bd0b158fd243c960b83065d87b4ab08b09bd33c287b4c167608bb0ec58292c2b56175b043585df4596a1f392f9859e16137a17d30fc985bcc3de60b0f20429e214187251850ec58246c2f36095b0bed858ec19c61603044985784d30b71850fba87eb2e30b1fff0bae54616180209bd0ade82c6c2d36159b0bad85df42bc20a0304868243c113a1ead12c09c24412f60cfb04d38285c18060d0d16a5879041312086106a88e32af10b09bd102f8762c2eb60abb0bbe9b41441d1408584de92c143b160bab0bed8338c2c06177d0fad85e2c3b561f390adc52c16137a15ab0bad87ce42efa160306719b4169e42083aa682c26f42fa61fcb0615858ac3b16084b0f2585d6c10760cbb362887b4a820b17d30b998794c2f664541067682f3419c56605840082354137a17d3049a85cd492120c3927cc82ed42f6a1fb5043a82cdc181e172f045f824043e021fbd0b3e933e417aa0c35054c822646a921e2b0495834ac1656172b0ec585e2c10960a4b0f258572c3f96096b059d876ac19d61e6b0add8274c3da61613217c8214c58ce09250b99878fc1a26091322a085c7c3ae20b2d044e82d2418c215e1051c828fc2bde08791143875bcc1223d4d04f88cac285f37e910f9c83114e602350aa67cc23542fa678b90ecf9fa442eca158530dc8344cf8f24d7939bc85ccc157616bb0f5d8762c2f16084b0b75876ac19d61f391b00829c45c797379846a85f4c10aa09f30f9c87b4c636215aaa6bcc5f2411aa17d30b1a8306c1436161b0ec585e2c10961e2b0655856ac11d60abb0f7587eac3e761f39062285ccc118a30810f6987e2414e21ef3045485b4418317c798be4823542fa60cd50b0a828542e8a1d6f343c921e4a50168799bed85ee290f30c610af0828fc133a1ead12c0825ec2d8e1fc705229eee42bde47b9bc4898242f77317c90b31996e41a920bf105d282e4c3da60b3b0ec5878ac2f7608a90bf485fcacb7317c90fe58762c3c560a6b05b5822a43f72252cb0dcc5f2411aa17d304e982cec2e761d8b0bc5878ac2b560a6b05b5823ac15761eeb0f9c83114198a33d7066a85854142a1733045487ee42cc6252cbc5cc7f147ce24fd904e982cec2e761f3b045d832ec3b16178b04258292c3c961e2b0535827ac10b60abb0ee5835ac3f36161b0435858ac2f9208d50be9828e4610215ef043c831842bc20a3f0f569f0e42e6617950429858d4a4720d490ff88582411521e3f044e87ea4122a70913f88988043add52398fc485c94128a6850be1cc5f2411aa60390b1a88a1c172a16250512875bc115216ed0fd4878fc153a6690b01cc5f2411aa0b1504548c734ad214fd98be98584c147215ef3c2c9a14492b244d90f698b19c2c4a09250f1f9db642e660abb0ec587f2c2e920d4906308578410e20a3f054e87ab4e12261d9a580877ec6562167b0b6e8294446bd76d9846a85f4c2f6608730b1a822742c361e1b04258292c18560c3b0ba48352413c615e1043882cb47a9a0a3ea26cc5f2411aa17d3059d85cec3e7608bb0ec585e2c10960a4b0f15829ac15760d6b0b0d820ec10d608790b998c204176617b30439831842bc209e30b1a88a1c147e0b2d04ce82e543ade6091174a8ea4292b317c9046a85f4c10661795042987b4c1676173b0f9d822ec3b16178b04258292c3c5609eb0fcd878ec2c36086b0b928224c2c6a30810ff887e243f5a0d6904545e1663c8a6f3105728c204184e0c610af0825ec147e1ead04ce8da029f3308d527b48274c1676173b0f9d822ec19761d8b0bc58212c14961e4b0ac5878ac2b560b6b0475827ac2eb60abb0bdd835ac3dd617eb0b0d820ec10d6162b374c8561479956e99840085f2411aa17d33e8c91c649e320c451f389bc641622171104eb85cdc1a02632906628cf5c19aa173318408578418c20cb70f5682674464e09bd0feb87ce43f060c4328145bc66ae527ca8a78cc20042f921eb104d8835228e3308d505ea94c64c5121df70bb2827daa6330c451aa483314c6517d198fe297ba41a7208d504de85df414061585040085f2411aa17d31840824e4147215e10630833842b020d110b888275c2e6e0a290feb832dc766a49e927f4820cc2f2a50190b1a9c06417ae17150f2282b94104e0c27063d825ec10f60bfb31005c0662d4608f8a80cc235417aa1649062487b14108a1724a7f4c7f242fa6173305518a40419c620b505eb85e8c12ea16510558857ec3bf60c7b0b3d87c1c3e8e1da7063382a14129a1dd1196082b3293d315bd0be98594c10a616b7247485ccabdd308010be482354137a15bd0be987ac4136215b10bbb8283c16920d49063087b542e4a0d390af08594c10a6177d048782c3c2e660a030f56923a6153a0aa31b40882d412f6097504d38285c714d4f69840085f2411aa17d30b098f9c4c3521eb104d8856c416521777050785a3cfb5209f70bb2877dc14720d390b7b9aea416920d490630857843daa0bd5048787ab48f521d8b04b585f6c16761ed316338214c161e0a9d1b40825ec19f65fa90b9985ecca8a208db0425859ac10f21f79067b8ed2c2ca22355067a8568c702a15d10b4482c3410c15fa984de87aec109608db0bbe8280c769547a984f59062410a61724b5d4c7f2c2c561d8b0f259062419766c60bed4c23542fa60d1326848231417aa0d490fe5858ac3b161e4b0bad82aec197671b0b0d4c2004c39256a91e6593a2410761e211aba55aa610027d29319495ca4f952354906958fa1c10961e2106708b46af95308012a54878843e42225b0bdc552a6100260a90ec582eac61020ce11ae385604590e1f38b054c20042b1615ab0ac087ce419c239b2bb94d6e24100157298400826f4188624c5059c87b4c2b0208bb06708fed2c6530a370bb2830dafa5308010be4826f42fa60d130b899e8249a12308106308788419c215e128e483114d39277c90fc18310c5772) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc7b0ebd87c1c2f2e17271900876d4152a17a91d48827a4153a08a9052a85fbc14e2160906a454fd63d460cf90fbc82f6456c21d90b6fac3004137a15bd25ba8218c2efa0a0305518a10c3cba76f5063a859d42e6e08791af585a4419f23b90bb7ad559412f61e7b217a82ac4960216910b288275c3b9e0879067c50bd63f921fd30bb1857ec3bf617fb063d859ec3af61f070ed385e5c2c4e0c67044b85c9c2fce094d1900876cc157a0b550f1e876d42f526db5054a82e8c3d994b7584de856f43dc60ce30b968328c3d460aa30bbe8760ceb6a497505a78313c2e9e59b50527525d611aa35490b1a85654c4ea7475190085e5c10ae0a57063d825ec2ef615fb0f3d85a1c15623d370b288773ac4eb0c010ade831d414ea163f04ce8bbaae8eb15bd0bb195594ff6a097b057e822bc134e0b170411833d4133a164cbfdad559412f61e7b2580857ec3bf617fb063d859ec3af61da70b138319c2e4e094d0eda9b6d43eba1eccb6dac594414a20994badac56f413ae1737065b82f5cb36b55650b28825ec15620a170afd877ec18060c7b0b3d82bd43b4e0c671bc859ad62fa61fd328e493424aaaa5355190098f94d96a1db32dea82bcc5ee96cb58be997d542e5a5bd50ec58562c3c560cab0bad82aec2f7677450b9985cec3e760cbb0bc58212c3c9608ab06ad82f6c2c36083b0b158338cd06a693504eb85cdc196e5565056e825ec3cf64b010bfd875ec2fce099d0f5e5a4d62f9208d504de90f946a924a3504d185c4c12064fe50b1a858541152083d0bf99504410a60c44a51ac5f2411aa1fff050a858d42f2a4fe5062a831143e2608a906ae829c416d20b7904625a0d6100217c9046a826f43d6209b10ad8855dc9e320b4905ea9a7248e8a0b03056c8268ab7ab08d504b58306c3bb617db059d8338c13a61ed30b898268c142a79d528ea82b64c51179d5840085f241a221711056c85de2a3ab17c9046a826f42fa643e52c6a85ccc2d761ebb04dd856ece3e2178b04258292c3c961d9b046d8266c2e56177d0f268d524108616352f00820643fd20d2cac6ac23542fa67be104f98236c2c6a084b06958d522beab590131aa5bd5610022dd50ba49c4043ce2381aa3aac579c2fce0c7b0ebd87c1c2ff63d36a9aacb3ac3f9163558be982aecee8a17330f9d8298c10966140aaaac26f42c9e1fd70b7b877bc2f9e42550b458c804e72a1797062b85c4c18f61d7b3f328219c3f4e094d3b0a8338c3dc60ca30b9682fbcc4ab0cf513b550956bd2a73950b0985c4cfcca68550ec585f6c3dc6172d315282fbad0ab09bd0be987f4c2eb60abb0bbe85ccc57720af30f71876cc2e5a179705f7831ec133a6b958fae92e562bce1ebcb9cac23542fa61fd304e982cec3e761d8b0425878ac1576161b1aa485ccc15e64fe50ed9858d42f2e0a15063d8b1a43cdd5e95846a85f4ce22a15e70ef385f9c18f6167b0ebd8769c18ce1e570bfd825341562409504e982cec3e761d8b0425878ac1576161b1aa485ccc9fca1635050a859443cdd4095846a826f42fa617133f3282374aa2a177d0bad8236c3b16084b060d82cec1a561ebb0f698d5242e6609f32a30830542c69551595dc891e43dc60ca30b9682fbc19ea0cccb88ac26f4cc2a17133f32823743d7a099d34b282fbaec2b17db15dc8bec2cc2b17c9046a85f4c13a60b3b0f9d8762c10961e2b055d85eec2c36083b1aa485ccc14c64fe50f71858d42e5a161505f7822a415ba083d0f5e85fcc153a1f930bf753f962f9208d5066a85e5418aa51c4bdf2cfac42e495be58fe487f4c3dba08f3360085ea2c7cb65e50be950f962fa60b4f06278593c8aca174f28f299796fcca171304e982cec3b160abb38f2c298c2e6551e58be987f4cb1ca1d8b055d9dd1491ca17330f9d82bcc1096083b06718328c2d460a4f0b2882ac42bf61dfb063d859ec3b4e17970633825343b660add0f6656396167652a504e952396137a15bd0be987f4c2eb60abb0bbe85ccc3b06247905798328caaca097b0f3d8285c96020c030afd877ec15ea0c7b0b3d8769c2f2e0c67108a5559617f6376b1a0751596137a5c653f329a59682ca1d8b0bad85df4577228a8a0b2c5f6c51517e6584de85f4c94ca1733055d87aec3b16084b059d8236c63ce1ed2a532c26f42fa61fa30b7985df4a28a1ed2ae32c5f4c2e2609d3059d87cec3b16084b055d820ec2e660a6314545c196638e15d90bdc58196100228c91d9398494a3927a09268490c94b14a157705a78313c874a25c71e508c204c74b09d90ac050e962f9208d504de85f4c2e9e52a504e982cec3e761d8b0425878ac1576083b0b998598c10aa0ce33f62876f42bb223351eb497cc42da22b27051c822a42ae20c451f8b54a962c2662a584ce8960412f609670fb3833d43eba2eeb16aa879b4161a15acac52d8c94100217c9046a826f42b622ea3278c82f54d3924745058182b6413723fd5399296c963b160a6b0fdc9f402e64b1ddb0bed97882c64b35c7122550c96100217c904de85f4c162217113ee28762c167609d30b898ff54444a177d1c7489f52c24b08010be482354137a17d30419878541a2609d3059d85cec3e7608bb0ec585e2c10960a4b0f1582dac11d6175b0f758586c1076174b043591d14bf8a0b110b888798c19c616050551878e42ef95fc5a2e29df144b8e21dabbe2c26f43cc60ce3055188b4c2efa1e390b0282ee42b720ad104ec87782fb8b08d50be982dac157617330b31821543c0945c58be4823546a9216350eca87e54a38b0c450454829c415897ec58be482354137a17d3059d85cec3e761d8b0bc58212c3c560b6b0bad82aec2f760bdb0b0d820ec2efa17330f718338c10aa17930bf98268c2f9a083d050a8ef54120a08a90b1a825e42e72086915005dd162fa6175b055d9c6c28e8b08010be487ac42b620ac4a5a2c23a44e2e0ab0a9a2c7dc4fe22201b06585f516100209bd0b2c8796412b20d590f6b82ddc74fd79458bc985ccab28b0817063d8345a928b08d50f3287b4aa28b31b10bad58516137a) (ReplayFast.packedGroup 6 0x1ee324ce85fd48eb953dd84de85f4ccbba6f1d0f7185e343fb6083b04219c272cbbb09bd0be985e0c17061fa30bc685ccc193617b30525822ec15a55edd855d87aec3b16084b0b8d85f6c11b67adda37687b8ab5bb09bd0be9953742f1a171b064d9bc743b160a4b0bad822ecfaba177caa6ec2004137a50dd0b0685e0cde3a6a5d1bcd87e32a1bb09bd0bbe85d6c3b16171b0bed82cec68b61ee339ae91d7611aa17d304199150414ca57ecb9aec23541aca7e64b1aedd574638e7c5cbeaec7e8c17061733048982b4aeabb158b0fc58762c109617db30ae565765d4208e10fc58cb9c1096615d9e438278a82bb1ebb056d901b2bcbb171b044d9bc743b16084b0bad82aec1076406cad2ecc71c2f196a5d8ac59ba743f15725d8ed696c74c0ba7c5ca12ec7fd42ef97c5d840082354137a0c8b04f18f52c726a17db0ec58562c2eb61ff50bbe9417616ea2beab02ec2354137a17d3354e8322cd73a779d84de82a8c3c0616030fc69d7b4de396b9d8bbe85d6c11b61d8b042585c6c2fb6163b059d87aec2f1a1ee324ce820cc8a820a650bfa95fb2933b08d50be985cccfcca16f30f328224c15a56e9d8ec58212c2fb61ebb3d8e59a762efa469d846d9ea7610961ebb38f25aa76137a17d3344e87d8c3f460b830bc185e342e360c9b0ec58292c157608bb28f65e2763eba1651358e5a276de3a1ff50bc65c2762f16084b0f1d87cec15a6494530f65bc762e36089b0ec58212c1576083b3d8ecb86c3dc55b1d96f39a472d63b0ab10afd877eca63b0c7b0b3d8769c18ce23a6ae8ec76742d5a4d1d9b408eaac12f61f710f3d8341cfe224eacb48ec23541916411d12628c71ac23b2bb93f9650476137a17d33c0e9887410667a1d2b0ec5df4fcca59010bad5e876137a521d0b018274ce43b772d059d5487659b231c6b10ec26f42fa6173322a08762c2eb641890bbe8274c77622540bc0ec26f415761ebb0ec58212c2fb60b3b046d8d9a413c55fed9b408e3443b914fed8bbe8dec42e3557ed84de85f4cfbda177d0fad8236c2f16084b069d87aec3ca651ecbef6c26f4154616031cba82b4aebdb17d30b8d8326c3b160a4b055d822ec2e6616f30569547b668920ad2b0f6c5ecc112541ed840087b8c2fb61d8b0ac58566c2b0216210b1651bb6137a1f8d1fcd85e32d5db6d6d04709f3b43b161e2b16e59d3b2f9db171b0bed9150444827f2cba76c26f42fa6175b3bb687e3411360c9b04258292c107608bb0f7187b4c13a616f305c190622eedb080104de8c3541582177d061885b2c1396084b0f258226c1476178d0bc187b8adadb09bd0be98879c65ce09d304f187b8c2f6616033f32525b616761f3b28b6c762c1096175b055d979b61076606cb736c218c3dc54e6d853287b4aecdb15bd0fe987f8c1826156cbd36c30042b7a17630f208300c148a0c23363687d542d7215a4b636c2ae410c20b050461551b62b7a156d04b68560c90da0b4d0f74521b63fa60b73044a8764ac0db1ee32036c26f42fa60a63043185ccc4a82177cabd6c34e42ef967ad9470823743b657bad8fae877d412d96bad8fe48565cfb5a2790a9d6c30043cf60d07170b5f6b63f921d9705cb825ec2ef60be70b8385af43c321dc8acd6cee04179169ad8fe485da415d20bc90f5e8cf841a0d7ead862887dc4ed596ead866e87af29d5b28370ee45dab615621dfb0b3d8337446bd7aad850c85ea2b55b1fc90bb492d12955b1f070ee494ab618f615fb141b50ab63f923aab0ee487da4506e74ad8fe985fec75221d7b04798d2c2b15b087b0f838f802915b171d0f0e87d3aa15b17b50fda85632815b2fb10bed5fcb6fcca1ee2af96c23541916276704f15dcb66a8a31c6ab96c83c42ef9672d8af38e2048ea97b2d92c08edacac9a097b0f3d994b2a65b1fd30bb1878d411e61ebd0af3831ec3e8e0c9719f5594b63f921fd33816930b43b660b550eda9c8b48c5a1de70bf3859ec3af616270bfd8265419d20ab0a316c7f243d7a16bd0b74878f4b399722d8fe48a5ac112a17a90f83970b618f66b94b616c7d743d794c2d8fe482b743d7a15e70bf3831ec3af61f070bfd883aae05b0c010ade859e49f9a69cd05ac87d6496994fcd8fe9876cc16aa1db50f8a99634125e41cd041752f36180215bd0bb182cd4151632010fcb892dc9b9b167b0bac87d6413fa08c7054b8cfaab39b7a8d0bd45a7368eaa62010f5e857ec50825be4a0e6c300411aa15bd0bb19513416b21f590b9785ebc14de1f81057e827f4115e1dcf04ce8960412f60d0705538269c162e158533a68208c19161dc30b2682934961a0a8d1d55877242cda1ded13308edacac9a574da5a69e532ce9b1e8b1db595934969a794d392652d363f921695046e9b0043d7a15e70ef3831ec2cf61f0705a385ea418a209f8bca6c7f243fa61db305aa828f43b6a16bd054a8579c75220c7b065887c1c501d564d8bcb8295c18f6177b0afd8579c2d0e2a80b926c2a3419ea2eeab126c7f4c16aa0a0b0b0587c142d7a22610fa355136496e320132c687674113a6c8d344692a34bf1a08d504698322cdf195f8d84ce829fadf1b08d535c682cec3b16175b2e468561496195b8d84ce85d3ad71b17d339468236c10961ebb3ac685ccc14c61fdd0fc993232eb1b0d130ee18274acb1b1fc90fe98960476d6488d04bd876cc3cf60b5523aa876d43d7a16bd0b74878f4752217a931009ea363e0e0995063d8289a951b099d051f5ca36137a5c8d04e987b4c2e262bb0ae46dbc3413796c8d84ce821fa991b08d53f8687d6c2f161fbb0bf985b548119688d84ce82efa911b258104bd879ec8eaa5700a046c770c96197f0d84de9ef84de1b1ec3056185df2ee1b09d7065b82f5c496e099d190091ee2d61b4f190abb52c3611aa17d3303299ad410660bb30f0a8344c13a60b3b0b9d87cec19761d8b0bc58212c3c96158b0f15829ac3fd6175b0465835ac3dd60bbb0b0d820ec2c5647450be487f2411aa6df50b2787f5c10f2354937aa858d45212159505f794fd43cde16510558857ec2ff6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1759046c9084cbec60a2ea109dd04c19120aaf046a9304e1aca78c2ba09c7724539615a4b209c7f242fa61fd30fff85d8cc1c65f63042f9478c3b921e070683831ec12f61f070bc382b1c178e0c970bcb82c9c9afa1d83062985e4c12fe173305d9876cc12aa09a50eda82914112a17a9049e8e6844f960b6323485478e3f9208d50fff82c241912097f06299e30c3cca0a9f1780825ec190e0b27042b85ea411aa09bd0be987f4c3ffe177d226185d6c3cca1d8b054f85f6c112a1ee30eda85bcc12aa5da2b071d3d8c9af940e38fe987ccc4d355f63846a82994be454f638ec18294cd2065d62b3b1c200411aa7f2312238599418621db9041883304408e15910bec5758e2fa60c530bc985ccc1766416338b19258cf5461ead2e315258ea2c61dc8b8b1c2f24a2c70d0704bd9ea8a82c70c010fe982e7c177e0c890ee48781c18f60bc704538239c2f2e1db3051e82554183a1da50fd083232b8c75aad1d489318e12f61e7b141b5518e3fa60b2705f38215c3b6a3811065e5218e100216e10fc6827042f71406385e498e8c3b915fa38ade8781c2e0e0c7b0bbd8205c172e5942bdd1c26f42c966a5d0f2582e0c69b553a385849028ac7470c010fe482224a1455da39a3085ccadb47170722d185dec2f860b970ee95168e2b7a1e070b83831ec2ef6081705cb8300c3f861dd2bf51c26f415761ebb0ec58212c2fb608db18f387b8af5471ead12c056a8e155a2f16b551c765cca8617c30ee954a8e11aa1d95048250a8e127a1718be51c30043f921797042b8295c18f6097b0bbd8781c3cf6168705e487724a1471e410b849028e16e217a8bf91c911c17715f2385299130ade47080d0bc653c8e3f92087b0f3d831ec12f61e0706439ac8e17921dc90fb894c8e2e1217a8b191c5e943eca08e52261826f417061ee30bed820ec3b16084b055d87cec2fa60a530bc98274c522a091ebf11c20042f921fff0f58826c42b621db1059485ddc3e1e0c8f0f4782e3c2c021e292ec18243c133a7dc30bd29608c3eca1df722618294cc785582384de98f0c89860b83062187b8c2fb6083b0ec58212c13d60c2b0f9d98e0c1a4a1df70bb2827dcc23a0d1304e954f0e13727382b1e1d160c6eaa1ed2bee1da30c64021797042b831ec12f61e07336187724a38644c33761925b43da551c3846a829943cca1df71780827dadd870a530629877dc19120b0eb361c2354137a157705b2925b43da678c3226198474170608430bc9915043b16169b0acd82d6cea8544c3a4c185f4af1870c530fc9905f2d18709bd38a187b8c2fb6083b0ec58212c2d36159b05ad85d6c3e76177d3ea19cd0af6871ead04bd8da02d6870d3925a1dee0c11a97343846a835943da563438f0685bb2868708890f205f50e137a08430bc98314cea871fff061e8feaaca8715bd050b8765cb2870c030ee98320c2ba5714384de9090c1706177d0bad8762c2fb609e30651832b4cc871f5d067a87af42bce1de7063d859ec3b4e0c67170a5090ea08609e32a21826f467f6469d0be95510e137a17d30bd98218c2efa175b0ec582cec15a5504384de85f6c3b16175b19fd57e0e18020cf50678831342f421e40b3c1c55dc71b60b48bdc1c329415aa1f24b5c1c239c18f61e06b9c1c235418ca0d24b1c1c235415aa1ed535865760e137a17d32141935f45bce5083308e5160e2fa617a51eef9460c9307417d04199d00aa30709bd0be998474f2821ea30bd98274c2e761f3b0bc58212c13561eeb041d82b143dc617d90fc1856e2850709bd04f185f6c3b16175b0bbe823541aca09bd0be9876f4c23a083331819420e2f660c7304e985cec3e7608bb0bc58212c14960d1b0fcd820ec1936086d0f71823d42f06158cb181c26f413c65f2d0fed820ec2f16084b068d8226c3e761ed304218ca92d2071fc9046a826f43fa677fd05f285f94102a1e370eef876d419160d270b3d82d1c5bce72030ede9500ae40717d320be820cce8066c03348e9f172d80709bd2601c580c8df97403ab0e826f2a8072de7308e9c00c19461ea30ab79200e2ca21df8b801c26f413c6083b042587cec3da60843348e8f52aeffb08010be482354137a497d058887c442e6e17b70fdb859dc14020c8b3d7e876f49dfa09e30fed820ec2f16084b068d8226c3e760d6504de984743da609d304218244c65494efd8be98b79cc23a17b3237ed25b413a57afd846a913f413c617db041d8762c1096159b0f9d973f61aca17d320be87b4c2de61ef30f16513f6194608d504de935f43c060aa30b0185a8c17ae16ad0b2882ac42bf61dfb063d859ec3b4e0c6724b6886dc129a09d30b5b87b3416ca16dd056b85a7465614d7d846a9d5f6137a177d0bad8762c2fb61ee306b2985f292fb08d5343e82afc9679617da2a09f99282fb781d310e5f9f6a4fa0a63233e826f47a96178d3bce93fb28cfb17f53e2e82354afda5edd053298872a4fb080104de9bc74d4ba1ee30fc685e342fb6080d0ec5856042eb60b750bbe5a1f611aa09bd0be99c974144616230f118248c1a4617af05ff82ef418fa0a330f1982b8c191617db0fed820ec3b16178b04258562c12760d6b0f1d8226c3e7646bd0f2287994ed7a178d0bfa855fc113a16ad2b2693474cb1a3e6505675daf652125d1d056759af6957a0800a35ec5a7cf17a1f8d315e85e32957b2dcb197382b04186162bd840082354101a17f50ac0875d411260ad304e9829943ca578bd84008a424159e7b3d049085fd42b02157f06a085d042d3a08f9047787c542ca216ad12585ecf61002158d0fa0907b2967b0c8b399ed8d74a07a6d3d0f5d8212c3f1631c6b69ed58f4137a17d3331e82e0c3f4617330bd9988f2d27b08010ffa8218cde3a1ee30ac685f6c3e821d8b20f685a6c3c99563da31e998f6d4ba31c6a31ec26f42fa6423d05518580c2e6616f3311edc87415a5423d84de85df415b61e4b0b258c71ae87b0c01234882c2c18f617570afd859ec15620a7b1a25540f6137a779d2f6e96b74a7ba177d0bad8762c2e3617db0b1d82cec2f1a) (ReplayFast.packedGroup 6 0x70ab8fe485da4a8da09ed2b959e9b41326176d0466833caae572b710f4985db28e5709930ee25ecae10c61ff506165acae3ffe168d0586830743b5a1f710eee87c743dd20a5b0b2d8762c10960abb041d85f4c2e663e713095834f2a2571ef50601584aed35a0b2d165b5f8ae137a17d30ef182f8c2da5762b8fe98782cb455662b86008249c57020b26ad15c30043fa6482b0ee48781c1a0e0c7b04bd821ec11ce0bfb0593879043b6a0d0b060e82e84d0570a510598520ae18021fc904448790410f60a7b063d859ec2bf61e070493827ec17921db50bb482d54d9954bcb840b8285c2c2e0c7b04bd85dec3c0e0c8705bd9018aeb97097b14c05572e100224470ac0827642f7159cbb8458300489961d8105b882f243c0e09070683831ec2cf6097b0f7d85e5c130e0bfb0593876d499961fc90fe987ccc16aa546305749b32e17a20b30a665c7f4c3b661edd195587ba289971fd332c59232c3e6644b2a465d3e2cb8961fd32da58a6041912097b04f382f9c10ae369aaba5c30041112474ba79187902f6972261043d56d2e18027d4b04448790410f60c7b0acb9352afa970c01372587684ca954d4b84a98574c152644b2b2a5c7f24ac960bc9047485da4166215fb0bfd831ec3af616e70bf38926adc970c010f208c9541711564b8fe98781c1a0e0c7b04bd85b9c2f2e0be71b4d5492e100209bd0aec8276460815c4b8fe9877243c0e0d070b83831ec12f6177b0b7385e5c17ce0b970ed987b74197a0b3d04a982a4c2ba54f8b8ade8300ce4160817060b8285c2c2e1edd063d859ec12f6177b0f038579c3dce0c8705bd82f24da661dc8b2c5c56f43efa528b39058324c3dba618b27998574ac317410b19d0833cc713616570f2b8255c18f6167b04bd87c1c3d2e09073ce99442c1791528b8fe487f4c3e6650b30f058582c3b6a0b270f93825ec2ef60d070ff382f2411d20cbcb845c30043f921fff0f7f857fc3b6e0c8f04d785b7c2e7e3e713285876d4124e0b270b93831ec12f61d7b043d8341c2ff60bc90ee482dc42ed2450ab285c7dc4c015450bac8587902f21715d104305642e94160c00b485c5f4c3f167a9d352e5442e3b9263a30fa95042e1802159705cb831ec2ef6087b0f4b85c1c3c821dc9044487c243ea54a0b8ed082cc2e4170c010fe9876cc2f2e1f97042b831ec2cf6097b0f038265c3cf6298124059950ad017172d0fdf5202e3b9243430fa95402e3af615a6b005c2f243c0e0907068385c1c18f6167b04bd85dec158e179704c38571c17f60b97335987f4c3ffe6af3054f915cc11aa1fd30fff82bcc12aa0b550f058217c103e6da30fd28e8843f7e31c7051c82ee417561fab0ec58212c2eb60abb041d8d282d5e716930ee28a06c2c8952f38fb882f243c0e09070683831ec2cf6097b0bcb8261c168e0bfb0593876d42b2a2de70400826f43ffe4b730b2c8796412b20d590f6b82ddc2c5e09af0ed7821bce0014b738fff9a9cc3dfe15ff064785b7c2e7e3e71335987f4cd8e6697322b9c76cc17ba0a510f745a5ce3ffe0af304aa82d5482fa085f040f8294c2e723ac6a739c7f4c16aa16550ed9859143ae61dc4ad39c341414f16a738b569caca94e77add04f15c9ce137a17d30bad82aec2f7638050bbe5b1ce11aa1fd30fff87bfc2bfe0c8f0b6f85cfccf661e8504c28207c3ede0b55062882cc43b661ee9068285dcc3bf167b384de87f4c3ffe4eb3059d87cec3b16084b0bad820ec13c61ee324d9876f42d46417d0fb782bcc12a21db305ee87ba293671fd30fff92acc46420bb31d888207abd670d130b8992aca9d6709d30f6985c4cf26566b385968ddaa8d6715dd0bb65eace3dc6553317ba85f6a9567611d22615cace3fa61e0706838bd0418f6097b068585e5c597d74b38fe487da42dd22626a259da2cc12f658b3866e9518ad1670d071e57522ce928a7533048f542ce3f9265432fd1825ec179208e92a3153cce3f9215970ecb82e5c18f6097b0bbd821ec3e0e16e705f385c1c17921dc904749b4cec746249aa699c20f42fe57533a73682352aa671ee30bf98906c2fb579338ade87f4c3ffe0b9331919fa8ceba615fd05fe856cc13fe7a332fb18317aac67163d0ff6598ce2d5a1ebca319c7dc42f517a33aee99b0ccd2060c7f26be8314c3afe0c890ee49ed0c1a0d6c33846a826f4166a08b526be82e0c18860c530f71875fc10760c890425877243f561f3b0f038241c18f6167b056382f1c2b8e09a505228359413a61613057885f1419b215b8aee9c23542d3a4c130ebf5d74efb260b35045a9014cd3a579d385e496d4c3b9169d38fe487f4cf7465ad3062e82974c6265f630fcf935f418a61e7f064491b4e3b926b830ff656b4e180215bd0fff9934c2eb208d90ad78c8043f2e5f630b3d828bc2f8e1ea4b269db14cd6a632010bcb8215c14ae0c7b04bd85dec3c0e1e7b0b4382f243b9263a32da997d8c9afa0c530bcf56d4eb8a61fc8b5a9c23543ffe5f63042f9d5f4180215bd0be987f4c3ffe1d83062985e4c12fe1733064482ecc3b921e070483831ec2cf6087b056382f1c11ce08170bcb8571c134a1da50601876cc148a0c0b060e87e842b260af1158d5714ea7462980b629c26f49afa0b8304218314cde3a50530fce85a74177e16b72d2e5414e3ffe1db72b895014e11aa15bd0fe987ffc14261dff2fb18597cd726169d260985dfad7274d7d062985dfc19121dc914e582692fb2715bd0fe987ffcb1260a130f59859dc3bfe449326be85f243f9209bd05c18310c3dc617db0ec5878ac16d65f6306298597c2efe0c890ee48781c18f61f0705e3826942b2a1e550b2a85ea43c3e1fa9048285b44115144938fce9a40c2cfd5893a68998c4c3ffe5b130edb826f43ffe4d7d05c18210c18a66f1d2b89c25fc3d3a1fbf349e85e32b62708d50fce85a74d2064c1305df58c4e11aa1fff0fbf85a7498261e7ea689c7f243fa61fff3d098217418ba1eaf0fbf832f417ce097b068387724bec61f9f06448bc043cfe0c9f046a87994f1857a138600856f4c826)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4abaa743c2354d2f60c5939038322c8e0e0c6128439d21c2e5a09bd0be992acc7bbe083305dc89d9c490d74878487979ec57ea70910bee82c3c18a65efb1a2082bb2a10f09bd0bbe85d6c3b16091b0bcd8256c16767a070b969130a8e0f7307048785cb4bb056b07862985bb2960f254b0f695cc1e2d1a7e070ec197bec3b160b6b042d82aecc2760b0f38488218cc4f608d53efd987ec6c8e178534fd8b6842ded7e0784de85df42eb61d8b048d85e6c12b60b3b3d03c7ffc13a609130fba8c452e40f09bd0abb915ec980e0b490fe5931145f614c07846a8318471b6090f3fbd9c244e5f61d8326229ac34c7060bd52f7d8762c16d60abb0bdd9f7ec134e097b05f38a3846d0216bd0f2e8d91c2fba39eb05318a012fbf7086330fd8d91c2f0a16f70f1c82414d3f64ab30be69c9cad3f717d3041987a8c4ece0ce2b0fdcda0412f60a1739bd57bee137a1eab05d582cec13a61ed30f898310c17065f31209d85f62e5f709bd0bbe85d6c11b61d8b042587aac16761ebb04e987b4c3e2609131ea09f99410a6413b0efb85f646c8e5844bfbdc2c3caa76175b046d8762c10960b3b0f5d8274c3da609130fc98f502e6f70c010ade8300c15ea0c4d0586879045aaa08510b6e8cac41561457b846a828d482f62e1ab4bdc280cf0f60b0f062c9b9ecaf75417b855d8ce54d6195e7bb3dd83002dcf708d504de85c0c2aea0d030487989ec93760c610bdc821ac19163726b13dc7f242d4e09a7063d825ec3e0e0be71470991ee2d7a16dd11395e1ee137a6bbb2bdd85c0c1a0617b905d5821ac3b160a4b055d822ec5c3609d2abdddaf6cf77567bb8ff0828443c817bbb85899d4ec13a56bbb863083164137a72bb345d85d6c11b61d8b042585e6c16761ebb170d8a32c1a0609d2acddc285c3b2e5fdaa4ddc56f412ea20a70601906ee3f921fd3040b8285c18f6097b0af38321c10ae28e10b5e9aaee2dba3e1aa55dcd7842f5172bb846a8322c58ce1653059d85cec3b16178b042d87e6c15da16ed14658773461a968bb846a877dc19164f3b1b2385e142d4616f71af38a7d29e7715bd1b40825ec3cf60d0704d38285c18065d3b04878e36c3eca3aab25569e74aba7720a704ba9cf6cea7729b11465554ee11aa09bd0bbe8322c18a673db059d8762c10b66342b09dc314cc685413b848d85e6c12b617db067187a8cd309563b8f51833e2cc7709390ac0518ee2fa60b330bdb85a3c7996349b1aa4548ee2fc2623b8608879028477080104de858242e921fcb05158762c1496158b0bad821ac17720939069c8eb6aa07709d90aec900ee2b020b390bbe57f6e2b7a5bdb355182f4c149a164d05a18560c18055bdb9ded856f2d7b70c8b046a52f6e13ca3246b9edc26f43da609d306298acaafbb708d50eca828e4e7054ddb84008258419c21580b2eddbc742f1945db85319bc72f3b70a3f0f0e878fad3b73ab1041d5276e10c61ff504965476e14fe1e1d05bf5076e10fe1e1d0abf57b6e5c820c00b76dc2004137a17d30bda87ed43cbe08bf051f85634de3a171b044d8326c3b16084b052582aec107608bb136f5536e2d561e1b33225136e137a690320be876f4fc4548db8be98274c3da6728d068987e4c4fa95f5b8b568ae44bfda3aab19589318aceb70a03060151d6e3f921ead3d518eaacbfda097b0f3d8341c506e42ad0afd8d69c4f214d5bbc6187b4aeab708013f918911c12722806bcadc7ab45722097b0f3d8341c134e0bc93b2d87722fcb71d95051c8fb1adcb71ee31eea9c9caecb70c010fe4833c4a75a1e410bd485e843e0e0c4d063d859b49729425b842985b4af8b7254b0b765716eb202159ab62dc7f2411aa0ca906459b66ac8b71fc90fb485ba419d20bc904838341c2cf6097b04c382f9c49de1ee8b7cdcba845d354f9b8400826f4e0ca31c70bbe82ee42f720b3931d252e6e137a55cb3f918911c167217b90aec85df2db371fc90fe99dfac3ed216e9044a82a543d2a0ce905e48781c120e0d07063d859ec12f6087b0f7d8769c11ce08170bcb87dec18ce17670b4b82fec17ce1db305799b26cb9370aad05585b26e11aa1fff250d893bc3dfe15ff0edb826bc2dbe173f0fb782a7c3f7e098533598235411a61e650ade87ffc129a496d2e8d8207c92360b9306a985b4c180615f50b0985db2ba370c010ade82cc42ba21e410efa85db4139a0c2104c18764a92370c010bfc8798c7152682b05e885f6c1aa20ba10ed08762c183a169b0acd85f743c9a1e2ca50dc23543ffe4feb0f7f857fc3b6e0c8f04d785b7c2e7e097f0fb782a7c3f7e098533598787411aa09bd0f32905f43b7a70030f5192aca9fd716ad3a595dfaea5e659cb37759afacdbd57beb8689925b42da56beb9e578781c1a0e0c7b04bd85b9c17ce40e32c595b7ae3ffe097f0f0e87efc3ee20bc90f038241c18f6167b0f3385d9c2b5a7eeaa0f5cc6c42da57eeb867a8577412d96eeb860087db497965c6b37b582224d1d61db523a582dc417921e0704838341c18f6167b04bd87bec130e0bfb353587f4c16aa626b0ed95a3ae164e662b04bd82dc41a0e0bc8a075c5f4c2e663fd53c805bdae3b921e0704838341c18f6167b04bd821ec11f61efb0f138261c2ece1e5705fd82c9cead61db4a6b5deacc2fa5756b8600856f43fa61f712b358782c3b661ddd0f7495cac180617530ba182d0c3eaa1e513c8587902acd70c01253582d54ec561d813535c5e44d9954a6b8fe9876ccc8d6626b8eee909ae3ca21ee8be35c31e411095c6b8bcb9f28c18f608890f0387722c8d70c010fe995d2c3b921e0704838341c160e0c7b0b3d825ec3af6087b047d82b1c178e1e27047385b9c3c2e179704c385d9c2d2e1e5705f385c5c3c821db305d99a6ac8b5659ab2255516ae3ffe15ff2d55566ae3d5a72b2b4d5c26f42fa61fff0b118788c3dfe72b3225582cb42d1a08e3041d876b41096165b0f8e56aae3ffe62ab0b6f9cacc195a44aab155c56f4d65644ab0fb887774ae560c030f86834f4183944ab8f6e9cacc197a70ab2455c7dc43dd1) (ReplayFast.packedGroup 6 0xc1b06958d5246ed956778f56858faccef20f1116d519de100217c9058887c443c594a77ae3b876d43f921fd30f4a85ba47a155c778fe98249c3e4e0c7b0bbd85e5c3fce1db30f6e87af2d0ef0c510efc521de797e1fd2b83bc78ac1a561d8b042582eac3f1608db35db53edeb55a3aaabbdbc7f24190e0cc70bd4835543ba20c84b5dbc26f49bb673b785dc95eb4c76f080105dc8c32ccc755db78400822942c8608a10f04556de5b96755ab2dbc7f24a75a4632bcdbcc5047baa7dc4b4dbc2004fe46244712b387ce2c36f16590f2c856e2fd6f08010be485f4c2d021e810f58826c42b621db1059485ddc141e16010580830a43c5254b704f985bcc3de66e5aba5bc7a643c9154b7965b826f42fb61fdb041d828ec3b16178b04258792c199609eb0acd8216c2eb61edb0bdd878ec18561fab0b2d87cec1396177d0ec187e8ca06e1df7241b855dcf86e73e73bab82c742da6171d04498243c3c8a1ead0ade9a61c12f616c70fe38269c142e0a45060187bd4189a0bf50b21878e4187216f70b2a9fa8417da16a4be1bc300418c20b492bab82c3c2e3a090f0f5685f84182270910f20520de2f124037308e540de11aa17950b92500de3bee475704fb96b5c18c277570fff87db4191270d70f8e9d75c12f616c70fe38291417721e39061c85bdc2caa16a4baebc7f2411aa1fd306438561c17ce08570ed982374197a17dd0b1e85fcc2f521ed5042a9276c3ee224ef0f748e52c3da15ad78ade87f4ceeae0c892e3592f2c3b921db306018781c120e0d07063d859ec12f61f070bb38795c17ce50d6b86bc7c4c2da550d78fe482374197a163d0bd487dc4c8b6572abbabc2c3caeaf1fdd0f0687bb28eaf1e452eab5ed5e12ce1f673eab5ad5e3c0e0907063d859ec3cce17673eabc56b43ad95d578b69876b411254d57846a826f42fa61fd30ede8280c2b0a0c8b350b827dcdb2e1df71780825ec164e0be7042b8255caf2e0af30419876cc192a7857165b823542fb6083b0ec58212c2b561fab3ff38598c10aa4d6b0bee8df9af0af1f930587832243b9209070b3d85d9c15e26987046e8264c2eda0d4d067955e5eba2e4b9712a08e5d43c3a7967048752e5e2fb61d8b049d8794c3c3a090f0f569a61adb2f15bd0fe99045cba2e0b930b298334c161e5c6b25e58300ca92e17db0ec5827ac15763d4105d9876cc147a5a970b7b828e47cad5a9784b182d548d220b0b063d85d5c3c0e167b05e48772414f6088731d15525e11aa09bd0be987ffc4a8209e30b9985a8c12061e03055d8762c15560bab05f58306c2f360a5b04ad97cc42f7217150bae858942c6a0a6d04cc827843e395d1784de85f4cb22e254104f185ccc2c0641eb055d5645e2fb6083b0ec58212c83121f3b0b695045e11aa09bd042985e542e4a09eb0ec585f6c167609e30b0185b4ad42f15d9240b85c4c9f4e16c50ec587bac2b560abb0bc58f5042e76425b0bd587f6cbe6231410f9c5205e11aa25410f0a87f6c466e47e6bff3c5bdc3e7216550adc87b6419ee0b851cbb51f9e137a4be7046256f9e11aa158539f352f9e16060ac4b9f3c300411aa09bd0ade9039c2aee64e7347382cd464027e230bcb87e5c10ae1dbd050182d94f03a621d063d859ec12f616a70be3879ec142e0c033a339839c121e496d105387b4c13ea0b933c618214c3c820b0f0efb826242d721da4b273d059c11a944e79b2385e1451b616f6b473cc96c8f4e1ead04879839e71b64966a073d719c11aa09bd0b858c804fc461797042b8295cb8d61dbd06b2831ec12f6177b0587905f4f1861e070b439b9043da679d3059d9ef943bed796786569a61ab2cf09930bb65a59e58c20906a4b3c23542aee7e6727339059e106a457abf33c235412921fd505a45399e3f960c2b05158762c10960a4b0bad820ec19364a72b933c235416ca68c6b133c7f24d5761fd2be33db16cbeb55c67846a85ab41aca47a6ba33c23542aee096534338e36c3d5a090eb433c2d246ae21ee304f189504195a090f2f6e8298c7a814fa784de85bac2fb62c5b0b6251e9e11aa4e87386383164d30e097b0f3d8341c134e0a170645826f4d24e0cb53b9385df42eb61f5b046d8762c2f16084b0fe582cec2bd61ebb3553823943eca09f70efb87b4c13a60d1304298f502d54f157731c182d2418c238db04879a29ccc0a09b939c1877dc2eca7ac704fb9cdec91b60b0eb453c56f4b7b660a7289585932c14f0c01105396f6c13ea0a4d2793c5c343c817727846996c9c11ca09f70aec90022b64f09bd0abb99814160615d904e9827dc16760cbb0bb28762c3c961df704f5858acc70653c305a45a49e137a5ac70abb9689c16921fcb0515858ac3b160a4b0f2585d6c10d60cbb1dca85df2b44f09bd0be98318471b6090f2b6385df42eb61f5b046d8762c2f16084b0fe582eac2dd617db0b1d82cec2bd60c5b069d87aecd61a63830f698274cab8e09b934e48224c10667ac70ade8300c3dea0c4d05fa904142ca67ddb058785bdc2f0a61faaae3c56f42fa65f3139c19eb1c18061ef5062682fd4820a08330fc98224c161e0ad91b23987eaad8f15bd05018300cf58f0cf5105356b1e11aa7a4704879e31c18c20bc92f6d82bc4161e4d1d04fb8d91c91b60ad9050a9f442f18f172d22619a31e61aa779d1c9a5c31e3b060c590ade9af6cd30e097b0f3d8341c2c8e1dc704d38285c18065647065a9751c121e4c452f23877dc3eca6782aea3c7bd4988a5e470efb87d942eca157704fb82d2418c20c4d39bd82fd4161e0c533e2d9236abc8f0d39052992d0c43621ed2ab23d111ce48e090f3d23d79ec17921dc90fb89d96ae48f09bd322382c3cbdb60c610b968f77c17721f8305219976ac88f0c0d3cc35111e2aee68471c6d9811ad08f090f0f7a9011c18c26047a62282d22808f0c010ade831342c9a0bf505418320cf30e0b0f30fd82c341a6a1f350bc28790410c616f70f5c878e44eaa0b930529877dcfd4215f10be25e61ed60e0c5325835a61e3f921fd3064382f9c10ae28e10b5e8237419ba))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17851a6387f5cf2be79b720755ab7e2b7a44df12c0825ec142e6cdf22618760c9abd6cdf848e85adc46aa0cf505868bbaa89bf4f9f056b5e37e137a17d30bd2832d4d6be177d0bad8236c3b16084b0bed87aec13c61ee306519c794f2be789d05eb5ad7e2b7a1d8338af82b5c2bc20cb712c0825ec142e4d5f860187bd45dd60bf5043189932f2bf08d5068a958ec3d462ceeb8afc5e243eca08e5051b830dc1a720a530be99097c3b160bab0eed85f6c16765f3104f185b4c15b217b304d15097e179609eb0f6d82aecf7d608d50be985cccc23a17950fd19b96c114a08ed2edb5417e137a1dbd05019de7aff3f1d8b0bed8fd02df3f65b705e453e7ed8b6795abbcfc2354137a0c593acf8287419160d6526018278c2fb6083b0ec58212c2b361f3b2e7e82352eb3f08d50ade9247c2d5a649f04f185f6c3fb6083b0ec585e2c1096159b055d835ac3e76549f1a6389604be3e097b19008269c142e24b7060187f5c1aca1e631d349e47c2c5a1e8d04e95527e3db208f8b24fc23542e1617d5170d97c7c157634c70ec5825ac19f1409f8ec582aec5c355f1f846a856f44b02097b04d38285c18060c8b04f187f6c2f1616db228f9e47c2bc20ad70472830dcf5fa15d90b89826343e05451fac8f9e47ef58e0cb6ac8fc5784f8ce0ad6a48fc5a8c17ae34c70b5685944156215fb0bfd831ec3af617970bf38c80462961ebcad0fc23541aca521ea50fc25ec3cf6408ea90fc235419166fcf065b83164766a501f320f82874c95d641f84de97f3c13c6083b042587eac3e763b94a80fc26f4f6de53ef3df782eac3f561d8b042585d6c10766e6d0bbe5efbe17725bef84de9130c3f060c432b2054fbe143a62af065194bbc116a32010bcb8315cf95e0c7b0ebd87f5c1a8e09472ebb8a36c14f2175b05eb8762c2bf20bab066c85ee2eddf0acb0b658272c3b16084b0f2585d6c3f560a3b1dc354bbe2fa23b353db79cdbc2e6a60ef05eb913bc3b160bab3877513be2eb60abb387787eac10965e6cb877c5ee419b2454eb077c26f43d4647af05dc85ee415b21d793194969bc1a7240acbdb7cd31c2f0a1fd7146d975dae6df09bd0be987f4c875e0bd70f5191ebc177217b9056c875e4186e5a6f0bed8762c2eb60abb3ee285df42e661fd7069c82bccf95e0a370ed985954192a4a773380569be11aa09bd0be987ffc3dc675f71fea85df42eb61f5b046d8336c3b16178b04258292c15560c1b0ed5857ac3d760aeb0f9c85ccc108a17950b79858d4a06e0a4904cc51ebe137a0bab0fd58762c1096175b041d9d7dc2ef943af8b289eabc845e2911066c85b742f721ebd05d58779c2fce1fe70ec5859ec3af6177b0bad82d1c2ff61f272ebb877e411621db5068287f5af55f0c01054a85a5447c23a9104bd9c4bac55f09bd2ec78278af95f0c01042b892dc12f60c110bf088152c95f0c0104de97ddc17ae5fcf04f185f6c3fb6083b0ec585e2c109634c7055d8772c1ab60bbb061587eac3e760c591d9a82ee42f720cd90aec82c0c186e1f150b289f8bc845e32010bcb8215c18f6097b0afd9c4be3cf608b1055885a84c4757e2f846a85f4c3ffe6329047282b5c2da60853058e824942e660b5d161a879cc17aa1e48a117ca4442dba1ebd0af38779c2fce1fe7063d859ec3af6177b0f2382d1c2ff61f2704fc822c4b4e61db4afe7d6f3c13796fcf84de9733cbeee0bd7236782874a79e5bcf84819af3e2f724bcf85d5945b43f5553cf84f1820ec109634c70fd5831642f7215d90b5685944186e1f152b6799b3c64021797042b831ec12f6171d0afd879ec15ae408f055855b3e11ca634eb367c92c4c69d46cf84de94b3c13c63935041d85c0c6ae952cf84de8780c120629650fc65733e8f1e0bd72fa782874a99f44c33267c26f4d19e17830fc18fc42d19f09bd0f719bc741076178d04258290c55615f4f84de9693c869e08630f7185f6c10761d8b04258566c3f560bb90521858b2c69f171d056b50d3e137a177d0bad8762c2fb609e30651831649c9d454f8b568594417f20d4705a3831ec2cf61f070bcb8779cbc9f1ebd3727d899c2d794e4f8b56859443eba1ebd0af394c743bcd5a4f8b5a856d46402085704bd879ecfb1e09e30f719613c8986171d0f0e82b5c2d6e408f2e355613e137a17d30fc187e8c17060bb905d5821ac3b160a4b055d822ec2e6617b30b6951e3e137a17d338c79f63c971f09e30f719d7dc3d4615f317b35f63e137a5d8f8bed820ec3b16084b0acd85d6c3f56177d05dc8290c3f06162cb8c7c5f24137a17d3364787ca414ee468f04f187b8cebee1ea3334e51a3e137a17db041d8762c1096159b0bad87eac2efa0bb90fc1919dad91f520f368792c3c177217b90b6c82004fe1e15812447c562c3b160b3b3f155823ef88a0908a047cb9fc18017f0f840083284f61e1d8b048d85c6c3b1a1dad047a5ec3e2d36159b0f269c3da961f086b0525822ecfc55630f840082ee42f7209391ead5b43eca1e4d0f84de85f6cd9ee2fb0b287c7b8c10c6590ebc87c25ecd30d590f8400826f42efa175b0fad8236c15b61d8b0bc58212c3c960bab0ecd87a6c2c960bb90bdc879342db270f70ac05483e100217c90be9826c42b6217290ec782c04d7ee175b0fad8236c51b61d8b0bc58212c175617db0ed5857ac3d760bb904f187b8cebee1ea30f9c8f5042de65036b5fbc26f42efa75f70bed8762c2d36159b0f269ecaadbef3d4105799fadaebef09bd0be98278c3dc61ea30fc187e8c453549f784de85df4d9ee09e30f7187a8c2f9208d504de85f4c2efa1fa30fc182ee417561fab0ec58212c1576161b0b9987b9413ca1634b67bc20042fb6083b0ec58212c2b161fab05dc85ee416723d5ab87bc200416420ca10516503de3f5630cb1cb857dde2d461ed9182853dde13c61ee30b5188c82ceef08010bad82b6c3b161e4b05d585c6c2c96637785dc90dde2f1a486317ed575de137a23210bbe87b8c3c7269dab2bbc5f6c10761d8b042585d6c3f564f9ab8bbc5f2411aa175b046d8762c1096) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x475525808aefce9598ec18400828e42b7252a30ba08e103cd833ca7312a69b06137aecc14960acb04175617ab0ec585e2c2eb61eeb0bbe857641989b2c185dc824e4ab9592c184de8562c2c961d8b0f2582eac2fb60adb1a8385ee3d98324470b308562ca4961d8b0b7583313a9831fc90fe9821742cba1ebd0af38779c18f6167b067a8205c18ce3ca70666623063eba1ebd0af3831ec102ec200f060d2c04c3b25aad1958603062f0a7b2cffa0cb72d0601bf41860087724496208891a256bd062c56a000e7a0ce86c5c365f772ebb6dd0618021fc90f038341c18f6097b0f8382fec15620cb14da0c294410a23e00d5a0c300470ce8b418658bcd0617421e40d9a0c762c2b162370c9a0d7e0d94022c610f5370d063f9216bd0f0c8f49b7a831e2b069585cac3b16084b0f2585f6c11b615bb3036755062eb60abb2036795077c82244774c0a3a030a8308d50645a650372830cc105908560332830d6564a08b72d1501c9418f15834ac2e561d8b04258792c175617db0fc58236c2b769a40df20f49043c560d2b0b958762c10961e4b05d585f6c3f1608db0add8b79c3b8609bd0be9a69042c463ffacd20cb86c3dc68a4104f17290612f6d380c520c26f47d0e35873f91749065b968241046a8322c1aca8a80c120c2354137a0c7d06458770c1aca2d5b0bed820ec14761d8b04258792c2b1615ab0fd58272cab6e69b6dc20c23558f020a23043b8263c2f5e1ddf055f823fc17fe0acf0645832b45ab6f2010bed828ecbcf61d8b0f25ba60527021e2b04e58330c5b9608310ba883594520dc781ecc0b16045b9695810be4820c4698217510454bc40451825c8d1f2674e0610aed580c9c0fe805e40232010bcb8215c18f6097b0b538285df801ed81862685a9c134e0c7b04bd85e5dab033201620065606488e164b1823891838b030acb1a388762c2eb65c8cecc0c34ada3022060f4c0c235419162d5b0bed8762c2b162446e8c0c83c4b919918184f1b86079d0217d2d0c0cd1c5fd020830c0c0f4205b501fe818be48d3042ea2f101116d881859201ce81e8408934b1d03158b0fc58592c3b16084b0f2585f6c3d760adb116daea0680da6a5ced40c5f4c1596359b0ec587a8cea018a818400826f5b602fb014280830c41062ef01066887d45e20222db72408218c80da177d1443820ec2b02084b0fd58c32bc90308010f719a974107615810425833044ae998818fa38231c18f6167b0af38221c3f2e5e4ee840c26f43dc609e30fd18cb6b81031ebb0add8212c3c961f8b0b95a5403de030abb0b5d87aec3b16178b042587aac17561dab0fc58236c45b6e000fd80c2b2c813e76eeed80e0c045c360abb0f5d856ec3b16084b0f2582b2c3f16172b0618a540410618301bb77830c41062ad01116d97ddc93edad01846d82b6c10961e4b06958592d2a0308010be48564413222786c280c20c42f9234c10ba8bc40445b62ddb6480cf934518208a8f880c20042f9208db056d8212c3c960d2b0b25822a451821580ef00c30c41062159104c88811b9c031fc9064382f9cc8f61ebceb00c269cb37596018fae833d43d7a164d137582f9bf4030cad20ddb1005e402097b04d3bf00394031f5d067a879b3e4031e7b15fa825ec190e085731338a38384030cf51e539990bf8030c010ade85934149a0af50b7a93c9c18058c018f15903043b164540ea00d79ec195a1e7b04bdb1006190e0be7042b9b93c51c1d8018f5693edc8eb5e801846a82d942b866edac400c7f4c17ce085717f374006a4760c00c800d21dc5721e001b7ff85ee340034ddb05dc9affc2f717fff84ec998eabfff161127cf5bffe100209bd06189d56c973669b70660876f42fb16bff840085d243e921f210b608560287ff080130db826f2bbff0801046a826f42cb21e592f988561483fd79ff8400826f42cb26ee0a4ffc912c179d71ff846a856143b7241ff846a835947bbd5eff8b34875c2ddff1e070b439d5faedff080104de8562c2eb64e7ebd7fc26f42e36089b064d8762c10960a4b0bad820ec1176177d1a3c87b8ae9ff0aab060d99912c9ff08430bbe513fe2bf60bfb063d825ec3e0e0d0737cf543fe3b3a08bd0af382f9c2fce0c7b04bd875ec10f60d070bfd890daf6ff1753060156dfe18021fc90558832c413a21da10bd485da43d915d7f863d825ec10f6657ebabfc7674df3d557f9c39857eacaff0d072f6d515fe2e8e77b7054a9a1dad2ff17490fa49c5fe100217c90538879c474f17e7f840085f2414123038a73fc5df42c1a1580ab3fc5c842b01667fb63f8b72c3c560d2b0ec58212c2e3617db046d929ca84ff08d5064591b3ca99d6c7fb19f820c298ff6dbf04de5d1fe100208d504de82194c77e49bf0ec582eac2fb61ee31c548218c2efa1f5b056d85e2c3c961dab0b258c71c3f1a178d040692efe2b021f3904e0876e2c77f7dbf18e39e6fafb7f690b05519d572db7f0b8b0b2585e2c3c961d9b056d986faf37f08010fc6941742f1949bf84de8566c2eb661bfafef85df2837f46cf04de9933cceee177ca75fc20042f9208d50fff8220419020a81048883444162217110f8887ca411ae09d70f1b85cdc136e1db70fdb859dc14020d010514824a42b0a6e3ea85fc27ac2bd61d8b0bc585f6c3eb616bb30365dcfee4ce733eab9fc2b2c13961d8b0f2585d6c15760a3b30365ccfe89867ea33c9f58cfe159616cb04e58d66c3b16084b0f2585d6c11360a3b3d6e5e4fe137a413f378e87b8c2f1a083b04218daaa827f09bd32ee85e0c7a956e3fad0f83184a0be0c59046a85f4c807e0a1d064583594956669df22619177c1066795f0feb85ab4496e3201301f9dc342bc20ad70fb282394f266496d2459580fe89b6770ca01fc235419164fdeafefc218c3fea162ca7efd6f7c136a32010b56826f4496e4ddeadefc5ab4f1be43df0af082b5cadbe7c66a1efc32dc11aa0d652b6f9ab7a9bbf1fd722ef85df4ff3e175aa2efc78e418c639670f715a77eb7de4ab33caf9150417ae1d8b05c282dac2eb61fd7119085812adbf) (ReplayFast.packedGroup 6 0xb3b045dbaa443b160a4b0ac085d6c10d60c9b49107aa46137a0b3b045d8762c1496175b0435a91842ef9e291f9e0b6245f92282918ece855dbf923b26118e36f247992209bd0b258931459b5ac918b969a473992309bd0ac58592c3b161e4b0bed82cec15b61ed304e9951442c062cd8ec48c76743c9d98918be4823542fa617895f0887b942bca163705fb858bc3cbe09df0bef858cc2ebedf118645826f42e5a15e175888762c2b16175b7d8885df4f37e30d5064da85847269fb1184de876f43fea7aff0bc67ac46100216eb0b8d85f6c2c760b3b0fc685e351f821ee304e98c3544b2a1fcd0416931fc2b01ed118bfa8578411aa09bd0bc685c6c11360c9b054d8762c10960a4b0f258562c2eb6083b0515831ad40020bb9051a87b8c8d9e2586c888c5e1443b61eeed088c2004137a16d90f6c8c1037c23f6110ed7821bc3e5e08d50b968322cbbfdf61184de85f4d9822097d0abe85edc2d1e0bbd063e828cc3c66087f046a8322c8c763ccb0bed87f6c10761d8b0bc58212c2b16093b0f1d830ac3e7629090f698832c13a5cc11ea08829dc9d7e172d065b75046137a801105be8763c14fe8411846a8322cfc562745059d832ec5baa1d8b0f258562c3c56162b1aa485d24fcfe089d05bf6004611aa159d40b0828fc121e1f5f0bdf831fc2cfe08af0687858fc1916bbe16df069f861002bbc16030b07842b01bbe18bc2acf83b7c31dad044e87d74177ebee164f0b4f8567c3db61629074f861802672d125b95594157a097b0bee879ec142e1e412580857442bf60c7b0fa3a6784173e160916338594c16761d8b05cd8216c135a0aecccf0c59541172992156307278618c2244b5a30820041442c4a10ac0aef0583c3158b05c589315f4c1bee18600856f43fa617630ec0821443beaa0e10630877058a42d46144b0bf584157a94e10ae682b34129a1da705d385e9c3f4e0c7b0b3d825ec3af60d1706538245c142e20a5062b822342ae616830ed98300c1846090b0b05832e4118594e18fe48319c14ce16670b3d825ec3af61dfb10528761c116216130ee88274c2f52d3c10f7482254113da0e19af582ac42bf60c7b0ed382533bec30c010fe487f4c10f61f070bc385e5d36c21e410bd4876cc2d1229a0e3b0c32c4156208510528a6d83b6c335c705f766d86180258ad0fe46ad8618021fc9042882f043b8289617eb082af42c7a0a3d6eb085ea3fac315e71e2a8779bbac31fd362b0831ec3b4e179704a6876cc159a1e950b3387ba43af61d86e2b0c7f4c3d0e0867501087ba43f4e1e950ebd8315c3b6589618f8382a1c18f61d7b043387e9c4761a16185258580c4e4d8161846ab19841ac20ae14730b29841002b2610ac06398610021e813273b9984113a0b0ef330c5cb517824d5ae330c235594c2ea60fd30c762c2f160bab0ed5bc983d4c308d50645baf0394c30c8b0b96ba003e4c31f3905dc6c9862b161f8b0b258762c10961e4b0bed87aec15b6172d5d40671862caa1ea4f630c24542c69ac618f2387d1d3b818c618f2387d1cf8d5b461e3e083003a8c30bbf5de082e7bc8c31eb90f526918616720bb8e230c26d46402557f04586e18750c208d4ec30c78ac18561fab54e06a186146a2e1b055d87aec3b16084b0fe582eac3f16a000e030f408413a6ba210f696fe86f21e1e7aefd0c2c3410399fa1adedbf003df438aa1312a6be863eba1ebd0af382f9c18f6097b043d8205c134ed001610061e862cf6176765006ee87a002087b4dd0c31ec16ceca00d5d0c201c3ece8ba1f1d087d7545421e6d0b49877c3c7430a51158868e861046084ce1d0e568410f61e7b05bd831ec12f6177b0b538219c2f4e16171e5382534c4a995a1860085d8c3c824b010ae8857ec17f60c7b04bd87d1c192e09a706428829c1ac5b1a18ade87f4c17fa0b230f918563c18fe625504ce833d43eba08670633831ec2cf6087b0efd87a9da002ab41062669a8618021fc905d887ec43f1ea2a0ed50c30042b7a17630fcb93734f95d8aa18633bca8659421ebcd950c5e149601d2a184b88b755e942dca0d150c7d74133a0cf504b68c15451c1dca184de8274c162609130bbe9f99449a9f4a18bad8236c3b16084b0fe5834ac51a9c4a18ade87f4c3ebaf0a10ff18304c2cfe099d0f5e8e3259401f0a1846aa3c842f0aef216050b3c8417ddc0a184ceb1005e402097b68008269d1181ef21846a85f3d9e430c8b122563c86180208d50adeb54842eb21f59057e827f4115e099d067a8322c3d7ac4014c408579c3bce097b063d859ec134e0b170f838769c18ceb5210fe485d8c1046164d04a682b347dd60a317c106d486489617ceea90c23550a420c8b5c90b148648960beec290c26759382ec20dc90c23541916a120cc90c56f43fa61651358e8568c3b460c030ed98342c12c60a84d090c30043f92d02104e987b4c1726ba2105df82274e122ce010f5ea7b043c82097b0af385f9c2d421ea10ad0b608374430801062987e4c831247110ec58d5243f960bab139a7488614a21730c910c2004137a30cb0bdc82ee42efa09c1052182e333843165105d17b0863f921ebd16aa8579c2fce0c7b0ebd87c1c2ff6a421865882ac413a22468fc10c5ea41aaa1704ec10c2b9c18f61d7b060e87c1c2ff6f0218b1eac08648d208b0e810c20045baa16c13b94680862dba094d1f756008610d66bb6ffe0c20042f921f210bf882ee411523e9b05d563f062e5a6f22fbe0c200419f20cc10fbc65f062f1a1fcd0ffa949f38f831e110f208e20415f5bbc1a11d9c1dc6a919bc1bf3f85d23d7838bc10f6985cb4ee7d8bc18b96925b3e783172d275f6cf06bd6609d2e9e0c235416760cbb38808762c3c9608990ac5858acdea99dc1863c85c13db8399c1046a6b706fcb608d4e6e0c2b6414725f30fae0e2705b001b5c184de8562c2c961d8b0f2582eac15b617b905dc85764af5999c1850a82b643d89a9c19aa4a80039383f2016800627062d6a32011d5587724a55a1796f0e0c7f243fa60c8705f388b0410ba0c5d0f9e67b07c182))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x3f40e778c7bbc5b36c4710f716dbc79382e6f0eb78c5d6c3f56faf0f378dea8c12f61e7b04d3aebc3f5e373b704de6ebc6180297916438bb083d5e3080104deaa0c413b215d9201d82ee3a5e3e43135db64bc63d7a16bd046e881ab85e30bb90bdc824e41a72524aee78c23542ebe087f064582355e1e21585447885d3c3eca08e505cf8227dc862c8f105f7828e4be620ad95b9885dbb91e317f952b8623c6c64aa570f878c235418c29f7105f787a144896174f0fb282e7c1472e43105dc67dc611aa15850400af2454ee2174f0fb282394173eb031044f69dc77262ab7104bd879ed36e20b2d5eb866dc705a232b15b386adc77ae20b2d69c062dc611aa2de70ac2bc5c3a6e3175b046d8762c10961fcb05d5834ad5381bd7184de8278c3dc6d54104318762c3f960bab54e085ee41a5609032b96695c617de17855798615c62fb6083b0ec58212c2eb61fab10ed6a5c71d82e4b105cf625c6beee4d0ef8b8c2355e8e2175f043f8322d792216ad75389376d77c2c5215a38a030505a232b13380878d56ce35c2d060087f243e0e17a90ee8822c410a216510f208268558c1ea718ba7bc805a702408f04bd9f19c1a0e1f350bc287e157e8224b105f785dbc177e085114c082e7dc862cdc156e07d1c63d5aafa0da38c79ec12f6900115c882d54627dc4718bed820edf0e31d8b04258562c2eb61fab5438d376c43b5c8718b6e87d3410a232b145a08313320e308d504de85f4c3bc60be30699856fc14fe1ead41d8a7ac418c215855b5887e1469760aef06b282354568e0c8b056982cec2e761d8b0bc58562c3dd64ddb0f67b29041a0e2f0105e487a7c10e2edc0c1d8c23542f4a0cb50ac2a16c418c2a5b10f678235419160ad3059d8762c2b164ddad2d8c7d94568eef30c2d8c200411aa0c8b056982cec11760cbb0ec58292c3c96158b0f15821ac2c56a9c10f67823943eca1e9f7c988297b3d6308d50ac2adac43f0a34bb5e5882bbb6d6308d5064582b4c1aca0b3b045d832ec3b160a4b0f258562c3c56086b0b15aa704bffe1eced958c26f42fa6168d73988778c14ee1d8f7c587f2c62d5ad380de58c200411aa0c8b06b282b4c167608bb0ec58292c2b16086b19ad792c62d5a24b169c082144eb95f8b196f3b22c371637c672047879ec12f616ad6200722c67ce208d506458274c167608bb0ec58292c2b16086b064d8c71c1002172d47987bcc62c3eaf318b56bc8053d818f31a431a3f042b01b7318b56859452f2197318faebb083ce6308d504de85f4df86216230f1185edc2d1e0bbd063e85615fc62c33118e38562c3b1617db0b9682b8b866308d56498820d4799617db041d8762c1096158b0ad587eac113608d50b968e4d410ca8fc125df82003f26390310bdc6e4c62fb6083b0ec58212c2b16d860e498c20042e5a0ae30bed820ec3b16084b0ac587eac11366376ff18c23554c6209d5041a85cb415c617db041d8762c1096333b0fd58226c90c5a6319e6585f6c10761d8b04258562c3f56089b18e38b79c72e2172d24316c8c611aaa2311cb882b546675a231846a85b6450a2f7c0fe18c7ffdf7a21db7064785b7c7ce2e030e618c26f43c7216390bbea84447e06175af218c2eac10d61d8b0525822ec13a61ed34c18c294c10a64188d418c21acf4120a4b068989c9b60636f311840a40c6fffe0bb8f018c2355cda208350b96b6f43ffa309bd0be982eac3f561d8b042585d6c107654513ca285df3afa3086b0525828acd2fda7d18fe482e642b3217a8fde8c31642d5aebd0ede8d797528a2abd0f5e8cb79d87a1abd18bc687fd4a4fa082d4a28a5f04e8fd93d1e91085ea3c7a30c010ed08ad4387a3f3c1060087f253da28ed10b5882ec42f621ff74ae885c2c11aa158553686574611aaf9d10b2882bdc130ae6d0fce8e674411aa158560286674611aa0c6160e882ac417f6097b0683b87442b0ab050f0e8c27242bc21d76e0e8c5a142f0a1ef718e385cb474419ed1866b824dc11aa1585736863b4611aa1585636887c3c15bee6d1da28b01434da3ac9160c871b462f9217d36aa885b943dca09e50af28779417ee092f04af8577c3fbe16335268b53456aa21e4ec168c300414a216dd0f5e85f9dfac21d7b05e085fec3c8216a10458753462f12408f6c48bc80349a3172d5c68a1346136af15119006e34776a21e4f6c48bc805a702097b6fa8832d43eca9ec10acf9d3fc3dde2d9b051c8762c16d621d4efa8c3004f8ce1f350bc2892c43dde2d9b04288790453020a210acf828e51aa216e111dd6ed463fa6989171a8a9e45e2a2ec210b5e82b743b660a3d76888237bc6a309bd0bc28a91c3dde2d9b0af099ddd1aa21e390bbe85a8d38a18d5185dc88cec43a9b551ef8882353aaa3ac510b8585ad4136a0a8b0b45bb94418c2e9510bfbab243d2a3be517f28bc544141edc50f8a8c7f242f2e0a571b25831ec2ef615fb0b43a9083fca3de5156486f9462eeeb450ef28c7a3c171e3200f728c7f4d80a217770bfb8283c3d1e0b8f0ed985e5c10ae0a57063d825ec2ef615fb0f03879ec2d0ef2512047b4943e4a3364b2dbfb4947d7821576c928c214419e20ab16128c9344179182518bb182b3538420cccee28c5cb4e6799c518f3188a9c81edac51db48ac145c8a217f75a28c5cb4bcba9451dc28826f3c8a309bd44288283c2e5a5e5d5c28cc71cc77e164b352e8792c10c634dac428ff2442eeedb90d828e6245c521d05185dc85ee479421e39508870146137abe91170d82aec3d761d8b042585c6c3f1608db0b9685e34f37e425ccbc8c2ac46296ec20d3c8c579c2fce0c7b0ebd85fed8ec1db91840085f243d6209b10ad8876c43d1e0b8f0b0082c04185247a6d1c8c7d743d7a15e70ef382f9c2fce0c7b0b3d825ec3af6087b0f838319c1a0e17fb2047833343d9a757f0efa82944196a9b6106587a646180215bd063a859d43cea0cfd066682b343cda16511b58706462e5a8bc17d889f9f37d23172d20df77a461002175b056d8762c3c960bab0b25885c36d23172d213f75a461002) (ReplayFast.packedGroup 6 0x1d8b05258562c16d6175b0435a16a71d82faf0fcd4c7ab5735384d157d0766a6137a1dbd350b7a6a6e96e08d4d4d4c5ad464021797042b8295c18f6097b0bbd9bbfb43530cf57360706a7e612170b059a85ad4136a32010f4582a2c2f2e1f97042b8295c18f6167b04bd85dec2bf61e070b538345c2f8e1e7b050b85a1d46520b2d0f96a4aa56562f048c954f0aa42eee8a2978a870aa67ce21fc9046aae2a4125e17af0537acac4115edaa10be7a5f2415620cb106b2b1f2475561dc97c54c5da4f559b8a9f8a8831851152b0a95958b400414fd88a9d958b400410fdb0a9846a826f56562d001204785d7c2e9e0d656290af2454112d371697882e7d0e5235490f158fa1c3b160bab059dba124177187298adea12242e92a0010f698274c17e20bab05c98762c3b4a0abb065c99d6dffa1a329846a826f42fa681290ef182f8c12660d330ec7829bc2b7e17bd061982b4c16761d8b0ac5878ad2252b2b116f3829fda002b3c90f56892dc3d9e161f1aa487a1509119129846a876145b9624475bc4604a6100217c9046aac8a43d6209b10ad8876c42e521777050785a3c2c020b01061496f9c18c28a290ec2aa8a42aeedbc96c246a8a611aa1e994e44628a76562d00104876c8a6137a17d34c148588c3c460b330bd782afc11c617db041d8762c1096158b0f15830ac3f5617d1046aacac410fed00159e482b3c16ca158554e0660a67ce2d5c97ee4ac0a56562567778246c0a611aa87c95958822bc3d5adaa10be78918440c222674be48359483fea08954e0acf04189e2fab041765f2611aa161106b2b1f26c64a0c4ec3e4eaf25a002e7314de476f261aca427ecde4d023d8792174ed5e4f4f242f12b2b17f64acf263d5af5c0e9e4f0f256562174f51e4c7ab5e2a1c3c9846a82d95ab11fdc9846a824bc12be99c959588793c2ebe0b650f56b6a859de1d5c9846aac724125e095f4ce48793c3d320b657ac4aaa233393757f046a83184bcf6175f06b2a65236393d6c90630a7b243dc2dec97f64ae105ca81fec984579d5fc2e9ddec9ff448ba833d930c010ade831d414eab6c9399e858fb6d930cad76c075b277992573f40c482004137a08310fa883345e202c2c90ec585f6c3dc6406d0431856ec2efa1e4b3edf85cadf191c2c984008562c3c56f8c8de64c200411aa088b051a8b86cd2160abb0add8762c3c960acb0b95820c43ea20cd17c64f42242b01b8c98f3185813b1931fd50432b7d23d19308d5041a828d5fa9208d5051a8b86c15761ebb0ec58212c3f16ff49856585c6d8691df498400826f54302667f319fb0d242e361f1b044d82a6cde3a1d8b0bc58212c3c9615ab0bad826ac10760c6b04f1b8d243b7a09030edc82c843e71e34984de8961ccec5c3498fc6a6e242f19fd49840085f242c52175f33bbbf925a2921d8b0ac5a8e256c921fab06358212c3c9616cb054d830c415821f8ccca4c26f4ceee89892367b5a442efa92890f69745263e960acb05d585c6c1862486305c87f9265ff6b6490ac58762c1756171b0bdc85e343db28a88db24c2005471215810fd5831ac10961e4b0b6582a6c54cdda498fae996dcc1621ebcd524c306c3c361d8b052585d6c18764f76c924f0924488ec9417fa0709262b161f8b0b259d5743b16084b0f2585f6c3d760adb70c07d12644e209e164a08b72c837efb016d80bbc045c35f849846a8322cd5d9d8498507979ec121de84984e987b4c16060c430bbe7c126180215bd0bb1831d414ea0cfd0f7ea8e842c7dff89844a8d46b7f130abb0f5d8762c10960bab0fc5bc2231f131ebb0425903db6f130b3b0b9d87cec3b16178b042582f6c2d96083b6f00a3623371308010618a22241061cb89840085b2c1a5608310fa885604df36d088d1c4c20042f720bb976c485b2c1096089b21bb7b62610020c315ca0820c31b1309a304f17d6261836b3416b447562779223ddf5044a30055381c589fd00906ecb7b5f989ff448911b7313162b0f25832ec3da6b08904e972626cd7a3934c4c4c562c2c961d8b0f2585c6c2fb60adb253970626195a08aec0c4ef5045b95fe898ac587e2c2c966a5d0ec58212c3c9617db20ae7da262e3217a8db44f55043dc5d689860d8586c3c361d8b04258292c2b160c2b0f6585d2505121f48d544c5f2497b617d2c544c26f42efa76ff05218852b251309bd05c18310cd3b61ee2c144c20041862083104608e78b391308d505b2a82241a91cc89859382f9c51c216bd0fe487f4d20022b9106858bf7b09130b3b045d832ec3b160a4b0f258562c10d6af40c444c2b04acfdf089846dbebc361130a5335d4742262f9208a90f968a30341131fcb0b15931143b161e4b065d8274c9a0a4188d784c5f24137a1f490ba4859c42fe208a90f158762c167632350f6985df417063148cd84c5f6c14761d8b0f258272dbc01f3098600856f42fa2b2b153f88590416b217590fac823642eee092f0bd7829bc3f020afd04fe822bc3d5a2de7046a8561538120c4f0b08be824f546097b058ba44242f9e80c10bb18339410469600c884c23542ff2b6090b9a87d9411ca0a2f04178322d50620a392f9882b656fe21dcedb04ceaacbfda5aad7304c7f24a68a7f11050c832c3f4130d35065a85e142f9e08d50645bd0242fb6083b0ec58212c3e7609d30f6982e4d7812983105176f0263d4a790f0fe3670262f12b8614a0485e14c64a17cefa04c798c19c60ca33321650263fa608d35e4898c949bb6d3710be7b4bc4145e165567f8a6205a702170504bd877442c0e1fc70f5285a94c49a1d896d50876cca65a4a773260876d39fe366050bb2babc4105db7f1ad51859443bf622a104fc69fc62f92f3f10b948283c2d1e1d8f048787ab45bce08d50ac2b6e43e7e30c010adea41c503e20c75053a879d42f020cfd0f7e959dc2c7ee5f10bb1b4e0412f609a7058b8213557420822f2f8c7f242c220c4d177585a9c134e15a7065a831ec12f61d7b0f8385e5c17ce28e1058385af4179208e9188d607c716e217a5065a824d5b9e21ead5b786bbc788e2)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc8f16f3a80e63ffeb559040fbb5655fb2680aefecc7724160e0cf56aac6bf663ffe1f850fb7b1b6497964f232f6d8781c120e0b07063d859ec3af61da706338569d57b30c01067a83134794e0b0d04a6a97643c81e3d98f038241c160e0d0d0586831ec2cf61d7b0601821ec3b4e0c670ad382bd43c82094d1e53a976610a216cce2ecc5c241112b1d9063d821ec3df61f0762ac82f44c746c2510b986c7663f9215fb0f0385a9c10ce0bc9476c829ec3cf6167b04bd827ec190e0bd149e863b66180263a30f2082a1c2f821d7b0fd38b9c38db31fff04bf830043cc644ff067aa136519b2c2d90f20821ec14f60c7b0b3d85a9c194e3da6e16cc7f2410a20cf10b9882f2414321e0705e8831ec3df58cd9860087f243b4217a1068485cc4189a0a51107d6136618021fc90ade87f4c3ffe1dc90f038241c160e0c7b0b3d875ec10f61f070bc382f1c114e1da70f338205c2f2e0c670ad3825342b5a3ca77e0083134414e16cd0666a556418060a8d0b18827742f520a03064187e843b66171935ab8582c15e21da5054f8217c15b20a390b29b7566be62295b69d47b5663ffe0a1d7aac82e743f7df559ebf4acac36ab317f954ac75566a0160c4ccaacc7dc4179269673f75715662e12088919557e56618021e7b06838790419e209c8d4acc7ffc2f0a081ec4acc7674b719f1598fff87efc193a097ec8acc22a418e21e48d0acccf5c2e65c159840085f25c1321eb104d8856c43b6217290b478763c2c020b010614878a4121e9f990b96b7e6471b615e10f46b966564b20cb50f0e82c3c2d5ab2e8d92cc26f42b7a1fd30bb19f19c3c3a0d350bc29139c161e16f70bbe92f2c9e465c6b1c548798c3c721d83060197b6c2fb61e0704838341c3b160c7b0b3d825ec3db61f07064b85d9c3cae0be70b219435c16c60b930ed9828f48d21df99fcccabe633f33a9a90b8e855db5f3308d50be987ffca17e171d0abbb96655b32b4995d4c8218c3dc617db0fed820ec18761d8b0bc58212c14961feb0bad82aec3f5616ab0f0d975dcdbee17b904cc820cc63ca6a00d6ccc32d43eca1df75d4ca0da417720a3942cc796669aae08e56cd4827db0b33af310b7b7e666115afb0154cc855dd5352f198d4ccfa6a43f96516d06157c6662f12da990fb2823943bee09f7068eb66a4137a5e5d285faea642efa83690bad85ee43b160ad90fa585f6c3dc6e7e905c887634105a1fd0dd4ce4a24d685da998be99355cbcbab499043187fd43dc61d8d0bed87f6c3b16178b0b4d82d6c15760d1b36fb820cc3ffe1e4d047ab90642c3a0c3cda4cc26f42fa6177d41b485d6c11b617b90ec58212c3d5616eb0bed87aec13c66df70bd9829cc3d4647450bec782662f9217d37974a84643dca09e50af28277c2fbe1629069485d7c3c9ea9a94e8ca4c642fa2b3190ec58562c2eb6ab190525821ad22227c66d58cc23543ffe16ab0f0d8f72b663308d50fffaf463263308d50fff8c71c13c2158b0ec5af46615560c1b1ee5674663eca08e50acf8347dca3231c704f08562c3b1674fef28ced70585e2657705d5821ac3b160a4b04f59536c115a1ee3688ca0da42e26a6c0e88cc26f525121f83059268466137a17d3450c8778c17c60a7f0f67aa6a51c32488f18e3638661002ca190fb28239414be1e9f0b6982cec11761d8b05258562c10d6f930f50cc34ac5b96cb88e50cfd5a4f8cd8a1984de85f4db3d2c4190b118348c177a0c7d1e6582b3d06d217db0fed820ec3b16178b04258562c1ad631c754d4a6da3c83308632e2d9ecab8833dde9700cabfa3f033172d2f2ebfa24638e657704f187b8d6d12e7e92c278762dbfd21d8cf00cc5ab5a702097b0683a5cc57fd30cb5457477fa61756080d292585ee35fd31f5d0b56bb0846776172d71f475fa613c208ad42a079fa6100209bd04f187b8d6d121e0304318762d06d2091b59b485ee317d309bd0be9a25c4beee4b8f38c778fa648c2264718e3a25c5fbd328db27bb6f7a7a6d209bceef4c26d464021797042b831ec12f61e070f3d85cb5fd1231c75cf485ab4496e89c10b276e7a70ae238a8ecf4c21fc2e9ea9a954f4efba4196a1f6505cfa47a4165a9730c8f4ffa254ae21e630f7185f6dc2d2083adf74df19c3e6a178505f7a6ba448c21f850bb78a36d9e824f770bed820ec3b16084b05b587eac3cc6a970cd74c2cb5a702097b0683a2ba7b4920bc8f974e35a505d1b2e98fe9959354f22ec210b5e82b7440d582e9ca74826d46402ece90b8e821fbd9d3f4e964b4abbc399d3171d048e82efbe9d3171d05f785ab4979994e98b8e821fc2ebe091d5c74abbc54ae1b8e985969a61c12f60a1770746a3a611aa1d95051c858d4122a0a151efd643a613e2472af074e95c4137a15bd62388798c19c61f5d0651aeda560d21ebd0bbe8579c3bce1d83063d859ec18061da70633857d45c29bb698b51bcda42edd9b69e5b4892ed5e620c1ee5b4ec8c411def3698fc2adcc366d309c1047a74da62b166a5d14438762c3f063e4ac1b4c26f417561fab0ec58212c2eb6083b1e6585df31ad3171d053f7d5a669761f851c5482bbc1076084b0fd58b06b0ad316c10f247e5a62f72d16905dc765a612f6d600ccb4ec5a4136aa3c91900725a6165af150c4b4c5e4c112616d2d8b4c7ab58141d1698400940ec1379e1698ec58212c16d6175b0fd5a16a37cd3158b0badaa1c33cd31e530b697b9a6180209bd0ade85f4c2efa1d830f1c8300c3dea0c4d05fa82c343c82094172349376c2b160b8b0fc58312c3b16178b04258292c3d560bab0b758306c13b60d2b0f5d82bac2b721643066985e4c2e661ea30539917142fb1e469840082ee472e20bab04258762c3ed6158b0f6d856042c860ad10bc98db4b60d309bd0bad87d6c11b60adb0ec585e2c10961e4b0fe582eac18361ddb0be5834ac2c96354926ed82ee42f720a390481820042fa61e636618b7a4479420ce30b608268c3c920a73304774ea6137a177d0f068590c3db609db0aed8762c2f16084b05d582e2c3ed685a8c6d4c296c3cb6) (ReplayFast.packedGroup 6 0x15d7049b87cdc10ee1e770f5bb0914156e0cf506568d443f48b94450b7285fdc3c5e0d2f06af82d7c3bbe0bdf041f830fc19bebc450fafb0917cb0a1e1d59587f116129a8250de22c32b43d7a15e705f3831ec12f6087b040b8269cbcf6c200ca22c30042b7a87855bc2aa115c08a0c75053a858fc2c22b6c8d422c56f43fa61fe30609859fd94020cad5edc78116180215bd49c287e0413fa08af60c4833d451c2097b055382a35cbe1f785fcc4b5b236f0b15bd0fe982c8c3e460c7f0656bbe830f0b15bd0b46a6e1417fa8184cdc2e2e1414b20b2f0637a4e13170bbd8505da85cbc137e93858b56bf2c5c30a097b76108341d7fd1bd85e2c2a26142d5afcb10f5e825ec3bce1f670b3d8319c112ee990f2c2ffa245d42d6c8e2c2c578c171e1fdf05ff85dfd330b08d574c2c7875f7a20d657c2462617835251db20eda5a13a30b17b7053b93afbc30b16ad20479ed2c3d7981858ade87f4c3bfa0b230f9185ab54721ae858645a84639d0b1fc9046487dc444e617eceb42dac8c3f9196858be8acac5120a0c61794261a164e960cbcfd42c7f243fa61f33046ea20042c7a17a90f4a922abe50b2de75142824bc2bbeeb050f2768a1611aa15bd0fe9aa21417fa0b230b918228c3d1e16cf20478322c3c3a1e7b0ebf825ed090a0b2d6700612177bd2d205067787e148afeb9e9050f6a217c10a17770abb87874811e0b0f0b569c243c10b08d5064583475160aeb05245685ab4d30e097b0b7d85cb5a40a26470527830043eba16510f5e85f9c3af617fb045885a8556c21e10f582d023c3cf6097b7e5862c16189ea5050b96b0c13a60b1fc90578bfe24a64615c8e182f48143b9e1f850b569a61c12f61dc77c0c87d742ca2082f0f5e82bc5ff121f1515f06941611ca1f650417828bd6b82c2f132bb82eac3b16172d5b4462416180208d50adea481416b21f590bbb824bc3f5e1f8106278322c3c3a0d650557a1814196a17350b96b48143b9e16ad3f569fc445e2d86058b96b48143b9e1f850b568eaacbfda564d1db587dc4ae9ae608e902f092583f1920596f385ab5380a15bd0fe982c8c3e46a3910b676701611aa0c8b60ac6b0162e3ae730e602c56f43fa615e30ff18204c18260a130b59859dc171e0c6f0fef826fc17fe08fd0b7e832cd03f2167f41fca5fe533f208d51b40825ec191615c30683acac42e3a0d1d04e7877242f4a08e504cf85615f03197f9860085ad4136a15c3595885c743c3a09cf0bbf877248da644ff0f03858f419620ab1063d8239c65560ba1040e60fe733f289390ae1acac42e3a1e1d04e785dfc111295f90b5ab57e69e465edacafcc30046d02097b0f3d87d9cbdb61e4106649eeb333f316850bc287e143c3e16ef05e18235419160d65421c8918583f331c745f4607e63f92fd3904e7bdee417e21dc3417c85a9c134e0c7b04bd87bec3e0e0bfb05f3b6be5197217a904da8a29bb5f30c010fe4832a525f21da171e885cc4136a0ae90f5e64be665561731055885e1417a182f98fe4b55e5bef20ca9747ca13e41a6a0cb50bc2a53e418f615e73756653e6180e0c4705e3b91842b1184f986008da0412f61e7b679c87903d1f30c010bd0be6e4149aa0f91b4096ab412f61f67499c683e62ec60cb50ae98208d73720b16efbcc7f242ec6b8794dbc828643c3216bd05f385f9c12f61d7b058b8765c2ff60cb1065a8574c10459b79860087f242f521f0704438321c18f6167b04bd857ec2bce0a070f3d85af43d7acd790bd08768577720c4ce6bcc30043b121e410ef68b52baaf31fc9046a85d8c2e1609b50f4582d95fcf20c7b0afd82d9c1a2e0cb105588286582f217a90643825ec3cf68638e0bcc7f242ed29338ff3cc30043f92087b0f838769db4f217a96b3c879046556a738eb3cc30042ec617a171e88293417f6fa7984bd82c5c1045da79840085f243f9209e9050c832c417f6097b058bb91e414421689054485dfc2cbe091d1633ae62416761d8b0ac5878ac2b0235490454831c41a91e479860085d8c3c82082304fa8593370f30c010fe485934149a17a1403c831ec2bce16bd0f0c877b42f521d89112a8221b00f30c010fe4821ec3e0e08a70f2085ea57672082111e87dee611aa99b90b42826d42f0a1e1f04b2b0ee43b86dbb8dddcc7d342e61dbb98fe48235419166325048e85dfdc772163d0bd4a6e843e0de3b98b5e8f5843fd9c3b9eedca5ce419babdb9f95085d9bbb730c01046a8770c19166325048e85dfc19ba1ebd0af3831ec10f608e76fd087903f3731d975cdcc25ec17ce6eacccdce5ae410f60a7b0f3d831ec2cf6097b0afd85a9c2bce0ca706738321c19620ab1052887f242f5209d1068c87fb4117a0a8d0fa6831332d739d390f45aa2e51972b2b90bb1bcae419620ab14db0be8e418f60d1704117cae70f421dfad95cc30043f921d810b7a82144189a0ab10afd831ec3e0e08a7047385ea4ac660a8cc65cc30042d4e1ea704d3831ec2cf6097b0bb382fec19620ab14db0820842f821d6cd45cc7f2419520c01679c879046ed615fb0bfd831ec3af608e70b7385f9c2dba08bd7d9c820741679cf398bc882ac42bf60c7b0ed3a9ce32e7309f5066e879b34e7316dd0b7a825346bd5fb39858682cf376731fc90afd85fec18f61d7b0f8385f9c2f5216bd0b1eb8ce326730cdd3b3678ce618021d8105468b52b067308230b267f4e79a720cb50b5aa74e66d02097b0fb3b28039a73ea3904da87a2d7c7289394a9cc2f258a7244ff141b714e63f92087b0f3d831ec12f615fb0643832c5f1520ab0c49cc7f243c0e0d07063d825ec17f60cb10558b8f44143232aadf1cc5d8c3b921e07068382c1c18f6097b0ebd821ec17f615a70b8b832c4156286398411be8e61802164d052682085e681ea39fc1c8574dc4721dc905e4a4d0410f6226161a0788e63f9217630f038341c160e0c7b04bd875ec3e0e0be70ad385c5c2d7a1ebd0411859342dba1f4d196885ea30873172d0b3f7e0e63f921d9705cb9aeb412f6177b05f385c1cb359f0398fff877fc3b6e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcf54460a1b94189a26610641b280413da15accc8afc4542dca1ff704978257d2c29f1158600856f59c2a0c75053a8783c16be0cfd0f7e87d7418b2176369c0be9e5ba89ce1596f3a3857cc2a178f0537820fd2c2bc1654cb2798563f921fd3557282f942fca1fe5040a878dc2fee080f06978777c155216a9045982acc18b23e710adeac055a002087b053d879ec18f6167b04bd85a9c10ce0b670af387c5c3dce17a70fae833d4117a0b3d04a69895504a208830b418213413daca00d80ae4054136aafa0c80ae80542d6aafa0d00ac30042b7a1f5d067aa3b954bca164d06268220c15060c8345f28253d24a250ff5df2831ec10f616e77d9c8790377cb15fb0f0382f243b9228370ef6b0d1317cb17896ef2831ec2bf61ffb04e382d9cb93615c50bb6821443be1dde5843d8769d9bca094d1c33737961802c3a10f20827bc161a6325048e8337b4bcb16a70f538269c2b4e0c7b0b3d825ec3af6087b0ed385b9c18ce0bfb05f382c1c9602094d045e827bc167a62550f3197b6c1946094f62388338b1dcb86e50b5387a9c18f6167b0ed38319c112efc44c372c56f42ec620a70b268300cb28a0822d572c30042b7a17637ab282d6411b209d7047b82e0415fa09fd0fae833d529cacce50adabd395c381cce58bb1b4e05e9cb097b04d382c5d067194e58fe485d8c18b2fcb10b08b06a412f60c4f04038771c3ece0b17048e8208c155edd457db287af4cc86b3650af38779dfac20935063d859ec14a20a310b2887c1c2f0e08971b5885ea59402163d0af685c63f6cb168b190085e5c18ae0c7b0ebd8219c3e2e1fa77e226cd963d7a66430ef3bf5842cf60a510b288225c3fa617631b5882e8c7a9a1f730ae2877c3eacbe16550b2a6593aacb0b1d5044af244100208d526edb4dc5a542e9650ac06659618b2b9a8f4b2ebc24153208991aa4bff043c5624450ec589bc3c2cbc16550b2c31654d41c165862cb270302cb1f5d067a82b337ccb1fc9065e8579c18f61f070bc3bda231ccbd6650fce85a74177dd6658ba782a743e9de66586b29c0043eca08e521ff830bcde621fcecd32c2354109e0b6537708c8042f2e7caf063d82f3c93fe15fb06309280419621e630425835443ed61604d632c5a354f4a94650b968b79c7bbe43feca32f11942e5a45db5452711963ffe98650edb8323d1f4ab2b0cc32fbe95e0cad1850596822b5d7a1f065d958820042f9208ad6f12b0925af4a1eb104d887c3d5452829160d47be963f6e1e8f7de8a3e96115ade256124b5e965b962ea14e92bd4934f4b15bd0fffb4e943bfa1fb70f4782ebc197e09ff7de8a7294115ac249625274e97474a172d4452aa293474b080104de85f4c3ffed6a50b9982aec3d761d8b042582eac2fb61f8b60d2829642cb20b2f0b57826bc11aa16ad64d2a2694185e0a6521ff7269618c23080c4d2c2355e2a2320150d28213c16ca79fed0d2c7d94fa89c1a58be4aba9416520a0f5958822b5894a09e2d752ecac4115a9ca568c28ba84bdb9d6a5846a87a8c1a2abaa5755287c3c2d5edca4dd52c7ffc191e09af6e527aa96100209bd69528596412b2172d348074a96100217c96e5287ac41362b2b15514ad2942aeddca5d958a7296115ad1856d408278dbc4a595d64c46d296115ad1854452aa2943b3ac1a8e252c5f4c3d4616a30b9997b7418c27e2317506a296100250ad04de622962fa6171b13d58226ba14b1fc90bd4a6d842c7a23d4e052c2d4c183980a58454829c43c91bf25fc9882003be4b175b056d8762c3c960bab0b2598c3bee4b1fd32e35876cbae4b1fc90bcb8295c18f6177b0af385a1c64e5bb258456b9613b64b308105dc8f2843c72524ae592c235417561fab0ec58212c3fd6161b350068c9618b27091680060c9611aa175b330087d6bba4b15c35602674962eb60adb0ec58792c2c96ff48fa92e6c25230281810418b02041861a525f0e0b4e038a4b0cad063f614970c4a167efc92c30042b7a0c75053a82cfc2d7eb6c90b1f6249611aa17d3050a858d410aa1d950b99949143d460d131b9282b13bc4b1e2b069585cac3b16084b0f2585f6c11b615bb2e46a4603cc4b08d57a24a2625b19186258af182ffc178609e16b64668963b5aca2505e1b4613944b1fc9046a87f4de78a16e505f285f943fca17f70f178777c107e0c8b0ae1b4095184a17a55de263097378a08d504da835942d5afe897c0c8c71c163eb9e90578827bc17921e070683831ec12f6087b05fd92c03a04b0c6147e285ad45bce408f043d831ec138ef819058f82bc4138a0cd935e763f1611aa0d6545f4855bc811e1f85043d831ec124e1db55de2c2395f0320b1ecde2c7d75758a66330af3975fc17cdf3c5fb62ab7155352f5c4c9e2c562dd431e3c5846a83595c131c3c5846a85f4c1786968506998763c1acaae84d6e2ffb156b8aeb4519007d7163eba9384dae2f27143fa6408f043d879ece1220c7b04bd824c43d0e0c87042bbea143b65c9c5851e9023c14f61e7b3848859ec12f61e310fc38e6855d89fec5846a8322d758a0a8b0b45a53135d8b1fc9064382f9d0d09f6c58ade87f4c14460b230f9187a3c175e15df0bffb6b13758b1f5d5ea276b162b861f5d5a62b8b15030a16b504da85ab49e46b7416afc78b163f9216ad2047821ec3cf60c7b04bd8219c2bce0c870f66822f414a22272da62c2355d30a1d7eca62c2004137ad0c57fa2859643cb2162f0f17876bc10de0caf54d48570c3c3a0c6138ff7431611aa1ebf0f1f8570c3c3a0d65376d7fd17ee8aa9a90b7285fdc3bbe083f066f8570d3309f7458630b6d142dca17f70eef820fc19be15c30f0ea1505f7a1db458fe9876cdd68b4a1f042b6ad16176a1737059782d7c167e16bf049f8570c3c3ac1a8e1a2c29ec2cf61ee7059e6f5163b86ed44eea2c32b44e36084cf6a2c7f243fa6d1857f22831742b6e1f0f0b5787abc15be0d3f059f823fc19fe0aff0b7f879fc197a15e705f3831ec12f6087b04d3b0515848a17bee0a2c32b4bcf6d4c0ff22c30043f92fa45044882a4419ae) (ReplayFast.packedGroup 6 0x1dced17ac5ad52d09c2f58ade87f4c2ffa1ffd0609859dc171e1fdf0b7e85cb43b3aa0f572c2bef4417c2408f0f0e821ec14f61e7b0bbf831ec2cf6097b05b38329c19ce0c870fae9d9b4191ace84d07ae14959809c0f5cd12a03d6143acf74ffbac579c17ce0c7b04bd87c1c1a0ed684e7bac5f45f7a18f758487832dc2e9e0c7f0687822bc2c7e167f0faf82adc2ebe0859046a8561411aac37504da835959cea0a1d54f49023c1a62bfa0e1baf45d5caea16b5190085e5c10ae0a57063d825ec2ef61e070f3d85a1c811efec8f2bae15d59cea0a1d5c58615d62f4a1f65047282e7c113ec97524b6acf0392eb0a1d60ac83184979ec2f0e8bac2cb59cea0a1d773ab79d42f4a8a195fd09023bbceb7c67250fb3223dceb320175a2aa6a39ceb895960d4639d6143a0d1d65126d9d774ea0ad3059d87cec43ce1d8b0425823852789ba75850e85c75344a1ecef53aeb1943addaa758b8eba00394eb08d50be9858d410aa17330f518338c77f62320e13ac81846a9208d50be9a15c5612a09e30f718c50418c6e47512a0829cd06d230ccf23ac5f4c2e668f892075611d618021fc90ae8877443c8285b50bd46a1d63ffe1f85690287dbbe0eb08d3683a6c1d72baa97d4e83afa7553e6a1f6d769a8770c180215bd0fffb82d4136a0d355cdaaa5643cc61f850fb7a1ed4199e4bcb0ee4b8f65bfb187b58fe487f4d88e263250671833d4194616a35834ad2d4189a0b0d415a821ec14f61e7b063d859ec12f608670fc38321c2f4e085704a685b34199a16310528827742f52c5b5a151876cb0b6b15dd0f78909ab736b1fff54ac8798c2ff21f850fb7ac6d419ead1b4d8dad2f2d8bb1d1b584de856f43fa61fff0bb18333cc64ac47106718328c2d46b0690bbe8760d696a0c4d0b26a1b94161a15ed05f6877b4190682b5043d829ec3cf60c7b0b3d825ec16ce0a970bab8215c3cda0b6304ee9e003056b0c01773487904102e0a170428831ec12f608670bd38de43696b1fc90fe985a9c3d4e0c7b0b3d87c1c3b4e17970633825342d9a0ccd04288294413badf610bd4824f43b65e0b58fffbc5457e6a0ccf2791aa5537e6b0cf5579ab01533e6b1fff789a825fb5e6b17d30fe987ffc10f61e7b05bd831ec12f6177b0afd85a9c10ce17a72ab28585cb546081f1e53825343edec4710f318333419c609dd0f51876cc15e617330f5da66547435ed358fff87c654fa21f990f838321c150e0ccf063d825ec3af616a70433879ec142e1fa77e008330d2faaabd904bf7c4d611aa1fff0ee1b3f543d6a0d356e1a82f552baa0ccf771abc0e5ffa9ee35840087ffc2f0a1f85781c8207c3ede28db67a093ddc2fb61fdb041d833d43b16178b0425823ac3dd60b4b0fd5ac0d4153e0ad90adc828e43c4252450ef082d041189dc358fffa5f54199ea039067a85e143f0a081f0fb78a36c40c2aa4927bb85f6c3fb61d8b0bc5823ac15761eeb05dda2494153eb035857882f24160e6b570ebd8564c2b4e86e4ffeac7ffd0a82958149248207c170a1f6ee7eaf2f543e321fff4bea87e64199d97d5848ea12254112bc9104e987b4d40021f93062982eac3b164188e5eac7ffd7baaedd50667824754112bc9131929376c2e920a0953f06f7563ffe95d50667bb757abaa1e070683831ec12f6087b52ca757572a721dc8caeacd524123a1e2b0ec582cec13a61ed30fc98314c8e21e9d5865a82ad42d6a09350b9a8f9c5caaa087b053d879ec2af60b7b063d859ec12f61d7b0bbd857ec138e08270b538219c16ce0ca7054b8321c2f4e08570f638359c2c2e1dc30be487f2411aa15bd0fffb6354153e176504728217c2c8a0ccf383b8d52419ea86e50b268320c15060bc504f885ea413d208a92ab296a8c103e1f6f0ecaac255d8c1d8d58fe4856f43c8adf550ad6833d4414e0c4d43728593419061e6d0aee85ea4196209d1054677d563eda1fc9046a85f4c3fa61fff0bb1876b419ea3ca7105383134161a094d0b66833342d220a510b2882774aaca0cb10bd487dbc3b66081f05b183464142a0ad905798798ce87a365305a987a8c10be0ae50b99a36a42f121f1d38f8795563ffe9455066787d9411ca085f054f8770d92aaa955867ab015392ab1fff04bf8594de2a2a59504bd8269c12ce1f67050bbf0042b5a0c010fe4856f43fa61fff067a8f29c189a86e505018320c3cda7b570aee8277419920cf10ed9be56417421fa10658857ec3bf60c7b0b3d87c1c3b4e0c670bd48253440ce16cd04858594518c21f6f040f82b6414721e636eac651563ffe17890ee1833d5f72a085f0bb282a7d20aa35490f15b01543b16097f059d8247491b590558fffa7e5412fec055d2ca825ec134e0a1757ca831333f2b091d42449236b5f2b0c0105868790410a25c9b0afd877ec18f6167b0ed38319d57b1fb958600856f43ffe1fc5383b8d5252b2a0ae552ca825ec2d8e1dc704d3859142c9a0c4d43728320c15060bc50438857c43c820b0d04bf85824123a9c88cacac309c12f6a59585fd8321c18021fc90658a6d04b9359995842587e2c9bb5a9958f38829c42b0208a9049c82e54748e09450b1a68657fd2abc9506afbda53fd2b1e2f0b57a3a543d16cc95529282ad5b2d18e95d64a82353ed2b1fc95e4a82ea54d2a1e8b614a69a57852a0c594b0096f6c102e0c7b0b53a2303d52b0a2b0f24830243fe215810454827642c2a1635041282313852b08d506458770d3229bc95ec4a8316411aacc95564ac322dd129cc958fe487f4d8b12085d0f5e8579c17ce0c7b04bd821ec102e09a74fd0762562e161e8b744ac770d8129a8958fff827fc18b2e095504a6c2561836f8710b0d642563e5af784f04ac26d56341a0958faeade13812b1fc90fe9a2c5410ba0c5d0b2e8223c3d5e0b3f6d8a8579c3bce0be7758ab9c5618f6167b04bd8205c18ce09a750d476c56117a15b50f9e7ac562bce0c7b043db4003162bed1505da8583c2e5e0d5f60b283165a702938104bd8269c12ce1f675a8a7b457322a0a590fbb878bc165e9614da8ac56f43eba)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4710f31b7cb419c6176f06519200bab5b1f850bc285dbc17dec5add996b7cb30b5b1dc349167e6b618b29968dcd6c20042f9208d55116b0bc56b8217ab043585e2c14961eeb754a786b618b2fcad0ee1ab233035b0c010ade87ffc18ea0a750f3a82d7c167e1f3f0bc0858fd755a0b4f042c832b5219a161104da8bbab755b17892b3b83165f962097b04038269c3ece0b17782487a2d1741e2ad8fe487f4c10ba0c5d6d8a7f2b63d5a99696800879ec12f608571900b64b3195b1fc90b5687d7508eaf0211330792b63ffe1dd70ad787ebc2cde08d550568770c1aca08d50645b0334115e1f9d054e8313d60ea0aaed056c5ab411a6c0cd474a822bb7e5b0cf5042677cb7a0a23a1b584ab11c4175617ab170d8798c3b16178b0671829ac2eb60d6b0b5187a8d94eacc3115649f403565b0d2b333b9c1db165b097b0f3db4003665b08d5051aaa8b3265b08d51c43889ec19aa0b950bca8c3eb7a5bf969054f774b6155a168d0b08bc1d35a5b1e896052734b66a929eccc696c7f4c12e61ff37296754b63ffec0cd0fdf794b63fa6176304c5876cc70e61f56dc96d87b419c5d92df0e09a61b325b08d50f0a8344c8b89c92d846a826f42fa616230f1182afc177a0c7d0645b03343b860ce3043fa0da42fb6083b0656aab943b16084b050e87e742b161e2b0615aa704159dfa2d8fe5828ac3b160a4b0ac5a0083545b08d505ea8d52415327177116d8b76b245bf2e960d4788b77bd2c274d116c306c2c361d8b04258562dade1dc2df36683185ed9ad42d0f2f8257d819aaecd0baf750b6100208d50645a60b413020b2f606687cbdb05b0cad60b2660b6137ab02d05be856fd819aaecd053f6c0b6137a802d0abe82afd819aaecd043f600b611aa89cd4466ba735739ae7cd051f85ab5e402158520478353c2e5aaa74f3e6f03343b8608d560d4a3dd416cacce94de6c7d7411aa15850b569c2443d7a15e7063d87c1c2f0e0c010fe4aad8505a21e410bd4a6d843d42163d6b06af995a14a165106aa82e7c2ede0bef383bac2546a92a8e8dce6c20041502c0cd065b7a73610021e8160668243b139b0c010adeabb3418ea0a750656a2c5599120cc304bd8269c1099decd8ee1a42533d9b091d4de087d235d9b1ead68008bd959911f6cd8b97b0334115e96cd8f56a3a53cd9b15bd496685cbc15fa09fd6066822bc2ec61ead3d51825ec134e0b170411833d42c9992cd8400af33413020b2f6066be6a43e5dbccd846aac335119af8cd0f2f822fc3d7e0a3f06458570c2b0ac4cd3e338353b899b171d5b98ba9d3f19b08d50645b0334196e3e7116f38770d419988cd85dab03342c7db0cd8b46be49532d190cd8b1f959ddcbe1a0cde0acbcc23819b168d040082354137a1fff06458570dda9a0a590b2c8796412b20d590f6b8575c16ee1f770b17878bc165e16af04d7876bc175e086f06378316411aa834d042782d942e3a172d2eff60d362f123e710b96823551ceae664f6a6c2354137a17d30fffb59342bc61de305f1824cc1a660a770f3b8763c2f1e0a6f041f856fc15fe17ff0affab9343d9e08596f26acac4143a51db773aad7142b0ac3c4ef26c23543b0a08ad5b3a6b93611aa0b650b8ea104418b2c1a8eb26c7ffdb89a0a230bdb821dc2d1e098f0bd78777c157e08ff05ff87bfd649aec8d05676c93611aa08590be8acac4143a41db773aad7142b0ae3c4ee26c7f243ffeec8d5e46b0a35251a944d04d4ab234151d944d8fe487f4c3ffebb8d042e83174136e15b70f5782cfc3efe08590be8acac4143a1e1d068e879fc11aa16ad045e8579c17ce17e7063d825ec3af6087b068385fec811e5edb595085e9411ca1fef064f87a15f031bb8d846a87ffd591a09ff0eff876dc176e15af0f6f87cfda51ab2b10fcc828743c3a0d1d04bf856141aca8d8d6ac685cb550e98d8d8fff82395f0320a9eeac6c5cb5231a408f043d879ec18f6097b0f0387a1c190e1fc90fffbe064153e0af10ae4aea34a645918da791913fdabf21e070483831ec2cf61f070bc38261c2ecec00d0fe487ffc103e3d377c0c82a7c15e2ba8d0bd483555b519ba8d8aee8d8d3b51b17090ee885c641662093d05a685d34b2cef724e946e323411a9928d8fff8333c119eac8ce146c7ffc15beac8d0b6f6f2363ffe1f0f56468323bd91b17d16e926b2371eea0c597a46632363b0abb24fa46e62341a6e080f069782d7c187e094f0ece823542b0a172d4d12662367ce2b30d056b855dc139e16d70f2785b3c189e1d7705a7a03d5835248ad0b9687f242d5af2010faebfa252d0a2de718e3ae7a4116a09b51900899842c9e1797052b858f418f6177b0afd87a1c2d0e847558106cc3618021fc97886b28342d620bb10bd88235c3fee158f0fc7a03d59eea1e1d068e85c3c2d5a08d506b2be4342b9208e57c0c857dbf21b1fd30f038341c5e820c7b04bd828f42f2e67acf886c30043f92091104488324419ae0937063b825dc2e5a80f567ba878743d6ef60d0b56b1183ec1b960d0b56b58370c1a08b0cb06c23543f0a17d706b2b48130c1b1fd30afd85fec18f61d7b0bcb85f9d25e1ca0d8b56b0bd5181ae20d05078257de819e20dc106824bc2bbedc0cc106fd0342eee1e8f6e06f03d4115ab2b1050ebb9d5eb898c0d8b96b4613e81b0c010adebe7d418ea0a750f3a8200c2d7ebb255958828741a3aab450b96b40342f4a08e57c0c87c7ba01b08d506b2bffd43bdec00d92308c71d73d1fff58fe485e151bea9bf5190085e5c3f2e0a57063d859ec2ef61e0705b38339c2d0ece850ae4825b42e12274acdfac7f24d30ed20504bd82dbc1a0e16c70ee387d9df0321f1f057887c542b92096d0b84833742f52d72527398e9ab1bebff7512c0825ec1a0ed6850b4385dec14ae320136167e7d62e5acf75050e87874180208d50adea8bd5344a0b590bac87d643f5e0aaf06b2a5a14166a08b504da8c804700617970fcb8295c18f6167b0bbd8781c1a8e08c70b43b4c15ad0a082f0630af7a4caee1ee304f185e8c19461f050afc85f3dfbd2) (ReplayFast.packedGroup 6 0x8bb53ee8bd843c920a550484822843be609f30b218338c4cd216d2ea1ec5f243f9208d50ade85f4c3fa617f9042a87e542e6608a905d987ea43b6617a905a987a24127a1da5569687d0c3d71803d8fff87e142f0a1f6f6f968207bdfbb08010be482fa43e420908fbeec28ac1496086b05dca0b746101a7dd8400826f43ffe087169ee82ee46102a8710b608207c2b020b396f6e85df3a7bb1fff05d585eac3f56086b0ec585e2c10960a4b053582dac3c76083b045da3b75f3badf2d0fb787ee57192165106a8822c3f3bb1fc90ade87f4c3ffe081f6f6ea0da43b060c030f7a8564c2eda46b304ee85ea43b6609e90579b2c93bdbb1fc90ade8280c18060cb9536e63b763f9215bd061ca3d7414060c03536ec5d4c3b4a1e894e2e7eb762f921fc9046a858d5e5ba086b0525828ad45b9f2dd8be487f2417723081416ea8b763c9208717e2e60b76137a17d30fe5820ac1856162b0ec585e2c10961e4b049d878ec10760cbb7fae69376137a17d30f15824ac1a563e87383b8762c2f16084b05d585f6c2c760b3b069d87e2c11b60bb97cb4bfd771eba1dbd05818240c2da60ce367aec5bcc3ca58f5d84de85f4c2efa0c430fc1ae4b42da5a75d8fff832d4126a173551ae8d5243c560d2b383b8762c1096085f05d587e2c11b617655e9668d76100208d54b2e85d6c3eb608db066d82b6c3b16178b04258292c3c961fcb0f5582eac2dd60c1b059d834ec1a561ebb05758592c177230816f2eafc9413b215810f9082ce43c920d450fa2858d49fca9e68ef2ec20043ffe0a9f0bb28217dbe4a63b74c2ea15a42fb1965d8fffbae74153e1765042faacb57f12a22d7d16a61743c920871492e82cb5ab3abde97d78649762f921fc9046abb1742c6afc5d8534822a413d29c5ddd4685ea3d8bb17c90fe4823543ffe1d9505ca8207c11521fa9063885ea5265a1dd10fb7859441161985d8be487f2411aa17d30fe987ffc17e21ff1045487ea42f52094d067a82ab56f3a16350bca876542e66081f05d9877458b69b79d846a85f4c3fa61fff048a82c543ede17330b2882bcce40216ccf5cec791415ca1fc54ace8762c2b161e2b0535823ac1576f969292285eac3f56178b042587bac1776161b40ce821e5124a1fb8eacec2cb4979d959d84de87f2c17560c1b059dbe5a41772308105c5857642f16177d0be58310c167216d30fa282d143c922f61048460676100217c9046a8562c1a960bcb0f1587fac3db60abb0bddbe5a42f561fab043585e2c10960a4b0f758586c145608bb5f8e83355453a1fe90454829c43c920d21048468a77f93ad89d4c969f713f93b08010be482354137a17d30f24879c414e215810454831542e66a86d0689b45a42bb216d3327f82a83b13b080104de85f4c10927c4523f382b14118a0909052a85df5ffa2d1690450877cc2c85bf1d840085f243f9208d50be987f4c3ffe1635050a878542c2a1f6f0b99822a415e609e90ed985ea43bba0c510f74821c43c9217f10ac0827642d8a0a630669934cb863b15bd0fe98770d6a3aa21d050eb88742ffa1fe30609bcfb42cfdb51d8f1b85cdc2cee0cb768c282cb418b2ee1d0b5b82475e23a16b504cea3db5165ad92cf88ef4474133a8f6ce88ec3185a002244b0f3d87f5c12f61785042b8c804133adc2cf70ec2a75464a8f6ce70ec26dc3e1e0adf630e6d876116e1e0f0edfa06b43f3a0b4ee30ec7ffc111eff6d0fbf6e87618021fc90fff829043d5209a9054787e3deaca0d0ee90ec7ab54d41921de292aa253c43b81ad4836688763ffeb8615c98acfb56fda1dff0f9fb54b5819ab0756ab2a8225792263256978bc5649bb6081f042fa3db42caad001053d82dec2cf6177b0be38585d803a354945f6a1ca42eca0a9ee00ec26f43c563e870ec5babc42c760b3b04e987b4ca8a2f7ed85818224b6fdb15bd0fe9b6fb42ffa1fe30609b03342cfe099d79f676fb727da168d04cea06b57f59cbed863ba87b317dbd7d17cb47cfb777428f6cd9f6c2b6c5f02d370c9f6c2355dbda163f063f85efc115e0cb70ac2a57b57f59ededfde8823543b0a08ad68c282785d192e624caf6c28750bda09df67ba85d7b0bdb3e7170f68243c10fe0cb768f682354113a688d064582d9560e9d1ed846a8322d5919e1ed8be8acac343db0c010fe487ffc10820c41048882244192215a9066b824dc176e08770f3b825dd75da0a1d7d7685a359ee9faed84ce82adb75db08d50ac2ad3b4165a172d055bb35b418c292ecd976ee6b4e2fea994c976c235419160d65062c8584588c216d7583a87addac1a1f850bc285f5d8b5a0836da76f0334156e8f6d06568318418b2c461046a8322c1aca16110b6bac1d5c45a1eb7041b85e15ac19d0ed8f5683165464ac1a9048e82c3b01db179d48367fdb6119e1f9d483677db63ffe09ff0eff87dfda6da1fbec7b6c23543fa61fff69b68578c1366167704bb82e3c3f1e0c6f0fef826fc17fe1dff79b687615bd99f36d8f56831659809d36d8fff82ab5fada09370ffba86542dbdfd6d8fffb35b43cee178f041fbe6b42bfdcd6d8fffa55b410ee098f50ca87bfb2adb08d50645bd9b47ce20c010fe487ffd22da0891064882a44176e1f310afd877edce2a0bfac8b6c7ffd5cdabe6d064782a3c135e9c6cdf36c7f25432a1ea950b27b9b6123a0caed736c7ffc11aea1950edb7d9b610021fff0b4287ad554da0c810540824443b6e08d50469835943b868e14d536c7f243ffed26d0f54a9a84151dd26d8fffa11b5f8da15d70f17ae6a4135dfc6d8fffab1b4176e9c6d8f6f85cfde0d9ac6d860087f25432a0891064882a442e621dfb0b3d8319d02c9846d8fff8335c2fee99690647661b63ffe1ead0b6f6a1b62fa61eeb0b5da8563e0db08d516f38322de0e9906ddfd685efd00da0cad7b4a601b6195aeb1571566feb7df5a1f5f0469a5b33df5b6bdb0b5682355c35a961504b2831650b5a0c610ee1b06a5ab5acce93848a6f34116a32010bcb8315c14ae0c7b0ebd85dec2bf61e8706a38251c2d0e8cad05f7829e5665a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xdf435fa1b490c1446087704c7a7d0b7e870cff47a177d0e2f5ee4accfa1c777c157e0bff6d2187bfb1e871fff0adb8223c3efe16ff73a1f2d0c136e1f0f0b57834fc167e08ff057fa090c1786e302e5a1c2005268609810ed7821bda485934384de85f4dc2860b7d0ef182f8c14ee1d8f041f856fd1a86c0cd053f6350e11aa168d064597e351eda0c6116f38770c2da60b3b065d8762c3c96158b0f15858ad628616110f676c50f9a5a0b7f0f56bb873c28708017f2182a042f6ed242ff21c26f51486157d0b478777c157eda43056782165819a087f0fceb990f1eda5e7b0f3d825ec10ae32016a007690f819a087f7121af10c11a9ca4385e1a090b14870801492187a05a4871dc341216490e3b86c242f121c5e75b05a8f6ce121ff10c11a98243f621a310bf8870d656e216f10e1916bb02ee21c235419168982f621c7f243b5215d765f66310ed7b608d50fffaa10c2d620a0f0f878323c3d1ec0cd0487ad20d8f0609650abb6a10e3f921fff402187aa413520a8f0ac783165819ad21d06876010e3fa6df830ad9a9e0bbf071fff53c1826dc2d5e0b3f0fbf85bfd819a17bf4381a03b57605a78396f3b1e0e3ffed38356c182ddc165e09af05d7b03343e5eb4830469aec0c109dd383840087ffc110217370edb87edc11a6c0cd5d81ae73569060ad6d6c1e360c141e8982c6c1c7ffdcb06f18344c182674191de5838fffa260c2fee0c8f0f4782e3d819af18347b685845a1da1576c4c1c234da305f1838469ba735a3071fff654182ed42c1e0d5f069f85cfc197e09bf062ca6a0c2d1a16ad6d41828742e3a79db06a7be434e122ee75204797b6c196ab2e8ed41c5cb4ddb59a83851f87ab4951ac094e541f033585061fff0f0787cfc2d7e163f5d81ad8738507dc830447833fd76068702ee41c7ffd29060a8f0ac78343c3d5a099d5d0e6d20e3f3a161147b66520e3ffef883063f87efd76068f74fc41c7ffd1106b075578185b3c13fe1f9d490e6220f410690830ebf82a7524399083dd81a39951e05a0838fff827fc3bfe1edf04bfaec0c199e1e9d6e966bc0fae0689594781f88751eda161104e775c0e3ffe1dff0f6f8333c173add2cc381c5bfd9c3a17bedd81c23543ffe178905b2b0c0c136e16af059f87dfc11fe16ff7181c5efc133a906ce181c26f43ffecd030ebe85edc3bbe0bff649687bfb9a07080104de87ffde20616590f2c825643c5e0b2f04d7831bc3e5e1dc3062c990043d5a9a65770ebb9b3e2071fff618e877fc3b6e1edf0f9f87efc10021fc9046a87ffc3b86b0756ab2a887412fef1596fb68318549ba3549401e85f85a002087b053d879ec2af60b7b063d859ec12f61d7b0bbd857ec3d0e09c704138249c10ce0a070fc38291c2f8e0ce7064385e9c10ae1ec70b0ba9f454ebaa8fd042fa0ff4153e9b7d0bad87d6c11b61d8b0bc58212c2b961fcb05d58306c2c760b3b0be587aec1772308163fe858d5affa1e490f908242413d217a904f8aea33affb08010be485b0414d21d70e3fec20042f9208d504de85f4c2b2a0cd56a1ebbf743c9216c10eb8820a5064a083304f9bdfb42da583fd8be4823543c8a0a45557e8565419aadefd4ace8762c2b160d4b05e5829ac11d61feb0f6d82aedf2d252456a1e85eac3f56086b043c85e2c10960a4b0f758586c145608bb514eb62743fd280a4ef7ec7ffc2eb61f5b0ec585e2c3f960bab059d85f2c177230816d92830e5dfba081f4e308792417261f450b696abf611aa1fff667e85d6c3b160bab060d82cec177230816d92858d418720b45040fa7184172616d2e67ec23552b3a1d8b0ac5829ac11d6f969292287eac1096161b0b1a83054142a1fb940ce6a3f6100217c9046a87f157f12a22d0b22b03f56b82b2ece07ec5f2411aa1fff054fa6df42eb60adb6f928762c3c961fcb0f5582eac2c96827d05dc8c204c76e0b950512a45642fb19b7d8be487f2411aa17d30fe987ffc2fc20c116800821ec14f61e7b0abd82dec18f6167b04bd875ec2ef615fb0f438211c138e0827049385a9c10ce0b670b2b8281c3f0e0a470be38339c190e17a7042b87b1c2c2ea7d153aea00f59f7a1fc55fc4a88b5f45a1645413e85654172a17950ecaa617411521733040f879243f520c7105d9821c42f52932d0ed9877443ede1f150eda8271410160cd93bdb8c2042df2d59d0458609f62f9208d50ade87f4c3ffe1635060aac1f4103effbd0edaa61743c920871053491cac3b8a08a90ed9a34b42b2609e906058300c2b120d0d060e6c1f611aa0a39547482ee47bf60bab058a96c93ff7b1fc90fe982d541aaa1db3487485ea39f7b1fc90fe987ffc10bef7dd799eaacf5c77a1e35059a8795412aa17a90ed9827c43bba09930be28e26c3dd2572b0f7c820e3c77b08d504de856f42fa6bebd05dc85eac3f56086b6ace85e2c10960a4b0f1d8586c107608bb0b1abeb7417e2e1bd06018280c2efad1bd0b99821cc14e616d305c18338ba37b17d30419a25a3c37b15bd068685d4c3b4a09435f966faf611aa09bd0be9830e5217a1d8b0ac582f2c2b56093b795e8c205e97a1635050d8586c3c36178b04258292c3c761f3b061dbfd73e57b15bd0bd587eac10d6178b04258292c3c76161b041d822edf5ba8f5d05f88280cf6fe1da4fa5ec20042f9209bd0fe98c2057cd2f2dd05f887c843b4a09090ac087ce416a617e90eec87e0c3b660bb33939642f611aa09bd0ade85f4c2b960bab060d85f6c2c760b3b1840858d51eba0a03186582c0c12060c030b698338c2ea616f30ed285ccc17e20b151c836acf611aa1595066ab54f3e67b09bd0be982aec2d761d8b0bc582eac2fb6163b059d834ec1772308147ae876f41606614567ae85b4baa7b17c904de856f42fa6d43d531e830e5ec7a1d8b0ae582eac2fb6163b059d876ec61028f5d05018c32c16060903060185b4c2ea609f30ed285ccc17e21e732f7f87923ec7b158b05e582ab54fbaefdd0f24698f6100209bd0be982ee417561fab0435b56743b16084b05258562c17961feb0f6d8586c1076) (ReplayFast.packedGroup 4 0x168d0ee1a988d30da0c59770e8237c123a099d60d46988e3c9e1f9d042cb990bf44708d549e182875544609d74ae16a88e3f92b2230ed487cddc985b223860087f2411aa1fff7c1182904135208d70b0782a3c131e178f621185a342f3a1f9d0ebb8322c16ca15850ee1b720b88470d0f05e1b3dd3f047a8c3046a87ffd10461f3f0b5f876fd05858823846a87ffde786a0230af1a0b0c2bfda023846a87ffdbf861eff0b9fbe30bbf8708d55b61b130d3786a7c35be182b3d3185b7c3cc618235417fe15856d2169f0e11aa3e7173a1859fc139e179d5e2166f0e3f3ac0cd043f859fc3b8693ecf9e1c288c197e17ff4a6164f0e2b7a1fff4561a370c3bfa0bfd0511831dc197e17ff04ffa630d24398dc3dae187abd5185b5c3846aa970d2b87172f0537bc30b4b87b9c30b078263c2f1e94c2dce1c7ffd43861eff0aff85cfc3e7eb0c30667a630c3ffedf6d0b0887efb43870c014761831043e6e1e7750f6b3b0c1786b483055b73b0ff98616d6c761c2355ad86b6c384dfa0b0bad8708d50adeaab0c2ffa15e305ff8561504860bc30b3fad20d9585aac39f38b9d0b9587fcc304e762b0e11aa1fff04888235c13ae1db70fdb859dd0587158573a17f30e11aa1fff586187cdc2c1e172f069f85cfc197e09bf0ac2bf90b2987f8c3046a7930e18ee1dc350f67130e11aa0c3f6c617e30e3b86158541217630e2b0acb42cc61c23542b0aca42d461c235419fe158547a17c30e2b0adf42d861cf9c43ffe)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x82c2ea91c5f2411aa1fff549185ac42e520cd70bbb8323c3d1e0b8f41616a48e3ffefa230b72858dc126e1ff704978797c12be0adf0b6f8577c3fbeee23606685d7bdc47) (ReplayFast.packedGroup 0 0x23543ffed523052c8575c3eee162f04d782ebc18de))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 102 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 102 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.sepC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 15, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 15, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 9] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [17, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 0 [17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 34, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [40, 34, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [45, 43, 39] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [63, 60, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), (sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), (sz.lift (by decide) (m.bitC 9 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 3 (by decide))), (sz.lift (by decide) (m.bitC 17 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), (sz.lift (by decide) (m.bitC 25 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 0 (by decide))), (sz.lift (by decide) (m.bitC 35 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 43 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), (sz.lift (by decide) (m.bitC 55 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 0 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), (sz.lift (by decide) (m.bitC 7 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 27 1 0 (by decide))), (sz.lift (by decide) (m.bitC 27 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.bitC 63 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 102 ||| pos 103 ||| neg 106)) (b20 : f 20 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = true) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 76, 79, 90, 113, 121, 145, 168, 193, 205, 206, 213] := by
    by_contra hno
    have : (neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| neg 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 102 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 121 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h121 : (2 ^ 121 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h76, h79, h90, h113, h121, h145, h168, h193, h205, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 121/2=60 by decide, show 121%2=1 by decide] at ek; simp [b60] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
  · rw [show 206/2=103 by decide, show 206%2=0 by decide] at ek; simp [b103] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (37, true, false) (by decide)).mp ⟨i, (coord (q i) 37 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
  have b60 : CertH5.Sinz.extAssign p w 60 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (59, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 59 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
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
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b103 : CertH5.Sinz.extAssign p w 103 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (38, false, false) (by decide)).mp ⟨i, (coord (q i) 38 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  have b106 : CertH5.Sinz.extAssign p w 106 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (106 : Nat) = CertH5.slot 41 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b38 b39 b45 b56 b60 b72 b84 b96 b102 b103 b106
