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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (leaf 738254851)) (.fork (leaf 1275125763) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 2348900355) (leaf 4496384003)) (.fork (leaf 2348965891) (.fork (leaf 4496449539) (leaf 4496580611)))) (.fork (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)) (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147)))))) (.fork (.fork (.fork (.fork (leaf 10939850883) (leaf 9866141827)) (.fork (leaf 10939883651) (.fork (leaf 13087367299) (leaf 10939949187)))) (.fork (.fork (leaf 13087432835) (leaf 13087563907)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283))))) (.fork (.fork (.fork (leaf 11545476112387) (leaf 20341569134595)) (.fork (leaf 11545744547843) (.fork (leaf 20341837570051) (leaf 20342374440963)))) (.fork (.fork (leaf 37934560485379) (.fork (leaf 37935634227203) (leaf 81922811273347))) (.fork (leaf 90718904295555) (.fork (leaf 108311090339971) (leaf 81923079708803))))))) (.fork (.fork (.fork (.fork (.fork (leaf 90719172731011) (leaf 108311358775427)) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)))) (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 21441483431939))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 78624276406403) (leaf 83022322917507)))) (.fork (.fork (leaf 91818415939715) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315)))))) (.fork (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 22541129293831)))) (.fork (.fork (leaf 22541666164743) (leaf 40133852209159)) (.fork (leaf 40134925950983) (.fork (leaf 22541129293829) (leaf 22541666164741))))) (.fork (.fork (.fork (leaf 40133852209157) (leaf 40134925950981)) (.fork (leaf 40133852274697) (.fork (leaf 40134926016521) (leaf 40134926082057)))) (.fork (.fork (leaf 79791760533807327459983364) (.fork (leaf 84122371432583) (leaf 110510650499207))) (.fork (leaf 110511187370119) (.fork (leaf 84122371432581) (leaf 110510650499205)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110511187370117) (leaf 110511187435657)) (.fork (leaf 118482109776551452418818180) (.fork (leaf 1138699) (leaf 14844279480323)))) (.fork (.fork (leaf 14844413698051) (leaf 23641312026627)) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 111610833232003) (leaf 1155085)) (.fork (leaf 86321394720901) (.fork (leaf 95117487743109) (leaf 112709673787525)))) (.fork (.fork (leaf 95118293082253) (leaf 112710479126669)) (.fork (leaf 112711552868493) (.fork (leaf 112710479093893) (leaf 1171471)))))) (.fork (.fork (.fork (.fork (leaf 43433863536647) (leaf 43433863667727)) (.fork (leaf 81604190059559036492267526) (.fork (leaf 87420906365063) (leaf 96216999387271)))) (.fork (.fork (leaf 96217938927759) (leaf 120295719893927177397289094)) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 79724190736521) (leaf 97316511015053)) (.fork (leaf 114908697059465) (.fork (leaf 97316510998665) (leaf 114908697043081)))) (.fork (.fork (leaf 114910844559497) (.fork (leaf 120899075936032527735685256) (leaf 120900256527653245146988680))) (.fork (leaf 120900256599710839184916616) (.fork (leaf 120900256599719085723467916) (leaf 120900256599719085723467912))))))) (.fork (.fork (.fork (.fork (.fork (leaf 120900256599719085723451528) (leaf 1204243)) (.fork (leaf 14844816416771) (.fork (leaf 14844950634499) (leaf 28039358603267)))) (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46731190509573))) (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901)))))) (.fork (.fork (.fork (.fork (leaf 117108525703317) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117)))) (.fork (.fork (leaf 117108525670533) (leaf 117110136348821)) (.fork (leaf 122108149311589196837830788) (.fork (leaf 1237015) (leaf 17044108140551))))) (.fork (.fork (.fork (leaf 30238650343447) (leaf 47830836387863)) (.fork (leaf 30238247673863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84023517438318590189256710))) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 118209782210711)))) (.fork (.fork (leaf 118209782145159) (leaf 122712686017380005652349062)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412655427718) (leaf 1253401))))) (.fork (.fork (.fork (leaf 13745439023113) (leaf 48929945346069)) (.fork (leaf 48929945346057) (.fork (leaf 18143619751945) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)) (.fork (leaf 84628054252196339615170568) (.fork (leaf 84628054252200188107210760) (leaf 84628054252200188107194376)))))) (.fork (.fork (.fork (.fork (leaf 84122774184073) (leaf 123318403314792081432674440)) (.fork (leaf 123318403422882320981606548) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (leaf 154)) (.fork (leaf 2080612379) (.fork (leaf 1946378259) (leaf 1946378251))))) (.fork (.fork (.fork (leaf 3959660571) (leaf 2080595987)) (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 1812094987)))) (.fork (.fork (leaf 3959644179) (.fork (leaf 3959644171) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 12550643867) (leaf 12550660251))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 14698373275)))) (.fork (.fork (leaf 1015176725534081272640691126410) (leaf 1286173)) (.fork (leaf 15944730714125) (.fork (leaf 33537051025429) (leaf 85837127663781805736230924))))) (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 121506572230797)))) (.fork (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)) (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287)))))) (.fork (.fork (.fork (.fork (leaf 17044242358287) (leaf 34636696870935)) (.fork (leaf 34636696870927) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342732825) (leaf 35736342700049)))) (.fork (.fork (leaf 87046200935750735069642768) (.fork (leaf 106113677910169) (leaf 106113677910161))) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 106113677893777)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123708011454621) (leaf 106113677861009)) (.fork (leaf 123708011454617) (.fork (leaf 123708011454609) (leaf 1335331)))) (.fork (.fork (leaf 21442960056323) (leaf 54428308889603)) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 54429248413699))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (leaf 24741763391493)) (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389)))))) (.fork (.fork (.fork (.fork (leaf 55528088969221) (leaf 88255274414894044026257412)) (.fork (leaf 125906229436549) (.fork (leaf 126945623549545180858433668) (leaf 126945623585573977877397636)))) (.fork (.fork (leaf 1368103) (leaf 30239724216359)) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759))))) (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 88859811120685952352403462) (.fork (leaf 127005875364007) (leaf 127005338427527)))) (.fork (.fork (leaf 127005875298439) (.fork (leaf 127550160255335989672951942) (leaf 22542605918217))) (.fork (leaf 57727112241189) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))))) (.fork (.fork (.fork (.fork (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)) (.fork (leaf 89464347826477860678565896) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 59927477723179))))) (.fork (.fork (.fork (leaf 59927477723173) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 103915460059277) (leaf 129361999467265690067828876))) (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372)))))) (.fork (.fork (.fork (.fork (leaf 129363770408741611181998220) (leaf 1433647)) (.fork (leaf 61026049810471) (.fork (leaf 61027123585067) (leaf 61027123585063)))) (.fork (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)) (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))))) (.fork (.fork (.fork (leaf 105015105904783) (leaf 131404458745999)) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)))) (.fork (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 129968307114531869905174670))) (.fork (leaf 1450033) (.fork (leaf 62126769446959) (leaf 62126769446957)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 62126769446953) (leaf 106114751783085)) (.fork (leaf 106114751783057) (.fork (leaf 106114751766673) (leaf 92487031319405306755432466)))) (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 33538661834789) (leaf 33538661834773))))) (.fork (.fork (.fork (leaf 29140480991253) (leaf 64324987412517)) (.fork (leaf 33538661720085) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436)) (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702322573461)))))) (.fork (.fork (.fork (.fork (leaf 134702859460757) (leaf 131779851142528144019587220)) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917195880447467618452)))) (.fork (.fork (leaf 1499191) (leaf 34638307680279)) (.fork (leaf 30239992635415) (.fork (leaf 65424633258023) (leaf 34638307581975))))) (.fork (.fork (.fork (leaf 65424633159703) (leaf 93694038668630720082395158)) (.fork (leaf 93696104730989123407855654) (.fork (leaf 93696104730989123407855638) (leaf 93696104703966975552176150)))) (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 93696104730988573316399126) (leaf 135802505322675))) (.fork (leaf 135802505322647) (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430))))))) (.fork (.fork (.fork (.fork (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926)) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558581)))) (.fork (.fork (leaf 35737953558569) (leaf 35737953558553)) (.fork (leaf 35737953542185) (.fork (leaf 35737953443865) (leaf 106115288719541))))) (.fork (.fork (.fork (leaf 106115288719513) (leaf 136902151184567)) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537)))) (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))))) (.fork (.fork (.fork (.fork (leaf 138001394393243) (leaf 138001528610971)) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))) (.fork (.fork (leaf 35738221977645) (leaf 35738221977629)) (.fork (leaf 68723839311925) (.fork (leaf 35738221912093) (leaf 68723839311917))))) (.fork (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877)))) (.fork (.fork (leaf 139101174472861) (.fork (leaf 134200063987519584241811612) (leaf 1564735))) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738356146207) (leaf 69823350956079)) (.fork (leaf 69823350956063) (.fork (leaf 96114251522628260181950494) (leaf 106115691372719)))) (.fork (.fork (leaf 106115691372703) (leaf 140200686117047)) (.fork (leaf 106115691307167) (.fork (leaf 140200686117039) (leaf 140200686117023))))) (.fork (.fork (.fork (leaf 134804600693310393056346270) (leaf 64)) (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (leaf 4362575929)) (.fork (leaf 4362575905) (.fork (leaf 8657575997) (leaf 4362543153)))))) (.fork (.fork (.fork (.fork (leaf 4362543137) (leaf 8657575993)) (.fork (leaf 4362477601) (.fork (leaf 8657575985) (leaf 8657575969)))) (.fork (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)) (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 17248559295))))) (.fork (.fork (.fork (leaf 12953559225) (leaf 12953559217)) (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433)))) (.fork (.fork (leaf 17248559289) (.fork (leaf 12953460897) (leaf 17248559281))) (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))))))) (.fork (.fork (.fork (.fork (.fork (leaf 54430456635395) (leaf 54430590853123)) (.fork (leaf 54430859288579) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (leaf 124808731320451)) (.fork (leaf 1613893) (.fork (leaf 55531042054213) (leaf 55530236715013))))) (.fork (.fork (.fork (leaf 97926681079912863791333380) (leaf 97926681115943859833552900)) (.fork (leaf 117111747322053) (.fork (leaf 125907840344261) (leaf 112713432342661)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (leaf 125908377247941) (.fork (leaf 117111747289221) (leaf 1630279)))))) (.fork (.fork (.fork (.fork (leaf 47834058006599) (leaf 56630151028807)) (.fork (leaf 43435608825863) (.fork (leaf 56630687899719) (leaf 47833655336967)))) (.fork (.fork (leaf 56630687948871) (leaf 127008023060679)) (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127008023044231))))) (.fork (.fork (.fork (leaf 137221566992417901034094726) (leaf 1646665)) (.fork (leaf 48933703852103) (.fork (leaf 44535120453641) (leaf 48933166964745)))) (.fork (.fork (leaf 48933703852101) (.fork (leaf 44535120437257) (leaf 48933703852041))) (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135754491495030974873608))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135754527523827993837576) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 128106595131529) (leaf 128107132035209)))) (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103698205960868233352) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))))) (.fork (.fork (.fork (leaf 99740291233316286277107722) (leaf 138430640403999518663131274)) (.fork (leaf 114912724033677) (.fork (leaf 121509793800333) (leaf 130305886822541)))) (.fork (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788)) (.fork (leaf 139035177055746581992079500) (.fork (leaf 139035177109791426989342860) (leaf 139035177109791426989293708)))))) (.fork (.fork (.fork (.fork (leaf 61028331806791) (leaf 61029271347279)) (.fork (leaf 52232238784527) (.fork (leaf 61028197556295) (leaf 61028197523471)))) (.fork (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))) (.fork (.fork (.fork (leaf 1712209) (leaf 62127843434569)) (.fork (leaf 62127843385361) (.fork (leaf 123709085556937) (leaf 114912724066449)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 46734814781461))))))) (.fork (.fork (.fork (.fork (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726248130400518164) (leaf 134705007206611)))) (.fork (.fork (leaf 119311307415701) (leaf 134705007206597)) (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 134704470204565))))) (.fork (.fork (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132)) (.fork (leaf 141453323896930263275028628) (.fork (leaf 141453323878914215296663700) (leaf 141453323896930263274913940)))) (.fork (.fork (leaf 1761367) (.fork (leaf 52232775720983) (leaf 65426781003847))) (.fork (leaf 103366625961301253300994070) (.fork (leaf 103367511432038939215151126) (leaf 103367511405016791359471638)))))) (.fork (.fork (.fork (.fork (leaf 103367511432038939215052822) (leaf 103367511432038389123694614)) (.fork (leaf 122609976631495) (.fork (leaf 135804653068487) (leaf 122609976533143)))) (.fork (.fork (leaf 142057860602721072089546950) (leaf 142057860602721072089546902)) (.fork (leaf 142057860575698924233867414) (.fork (leaf 142057860602721072089448598) (leaf 1777753))))) (.fork (.fork (.fork (leaf 48934106603593) (leaf 48934106505241)) (.fork (leaf 48933972287513) (.fork (leaf 103972048137830297584173128) (leaf 103971162662587912732344344)))) (.fork (.fork (leaf 103972048137830297584173080) (.fork (leaf 103972048137830297584074776) (leaf 103972048137830297449857048))) (.fork (leaf 123709622509781) (.fork (leaf 123709622509769) (leaf 136904298930391)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 123709622509721) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026697)))) (.fork (.fork (leaf 136903762026649) (leaf 136904298930377)) (.fork (leaf 123709622395033) (.fork (leaf 136904298930329) (leaf 136903761928345))))) (.fork (.fork (.fork (leaf 138003542139035) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 105181121531399715726917660) (leaf 123709890928845)) (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218701)))))) (.fork (.fork (.fork (.fork (leaf 123709890863261) (leaf 139103322218653)) (.fork (leaf 139103053717709) (.fork (leaf 121510330736797) (leaf 139103053717661)))) (.fork (.fork (leaf 139103053652125) (leaf 1826911)) (.fork (leaf 69825364418639) (.fork (leaf 52232641437727) (leaf 69825364353055))))) (.fork (.fork (.fork (leaf 105785658228184424664186910) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862815) (leaf 140202699579551)))) (.fork (.fork (leaf 144474900589715786290544798) (.fork (leaf 144476007398866557538517150) (leaf 144476007394360208863641758))) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960))))))) (.fork (.fork (.fork (.fork (.fork (leaf 145080544100153216969867424) (leaf 145080544100153216701431968)) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226)))) (.fork (.fork (leaf 6913040483) (leaf 7181475939)) (.fork (leaf 6778806307) (.fork (leaf 7181492323) (leaf 7181459523))))) (.fork (.fork (.fork (leaf 7718330435) (leaf 7718330403)) (.fork (leaf 6644326435) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779)))) (.fork (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531)))))) (.fork (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313731)))) (.fork (.fork (leaf 16309313699) (leaf 15235309731)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 64328745918563))))) (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 134706081079523))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 130307497681093) (leaf 134705544192197)) (.fork (leaf 134705544192165) (.fork (leaf 1892455) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (leaf 61029808365607)) (.fork (leaf 65427854876743) (.fork (leaf 65427854876711) (leaf 56631493189671))))) (.fork (.fork (.fork (leaf 108203214782563847118569510) (leaf 131407277777123)) (.fork (leaf 135805324288227) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 62129454243913)))))) (.fork (.fork (.fork (.fork (leaf 62129454243881) (leaf 62129454227529)) (.fork (leaf 62129454227497) (.fork (leaf 62129453998121) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835899593) (leaf 147498100659037338362216616)) (.fork (leaf 147497805479605312215908520) (.fork (leaf 147498100659037338227769512) (leaf 1925227))))) (.fork (.fork (.fork (leaf 67627280851043) (leaf 67627415068771)) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))) (.fork (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613))) (.fork (leaf 68727060930661) (.fork (leaf 62129722662957) (leaf 68727060930605))))))) (.fork (.fork (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127393965)) (.fork (leaf 148707174052606756505026732) (.fork (leaf 1957999) (leaf 69826572574823)))) (.fork (.fork (leaf 62129856897103) (leaf 62129856897071)) (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))))) (.fork (.fork (.fork (leaf 149311710749391465442230478) (leaf 1974385)) (.fork (leaf 62129856946257) (.fork (leaf 62129856913489) (leaf 70926084153425)))) (.fork (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)) (.fork (leaf 111225344864161882050265136) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104)))))) (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627952005219) (.fork (leaf 67627683438675) (leaf 67627683438643)))) (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157))))) (.fork (.fork (.fork (leaf 68727329300533) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389332) (.fork (leaf 112434676557187077582389300) (leaf 112434676557187077582258228)))) (.fork (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))) (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664461525) (leaf 139104664330421)) (.fork (leaf 151125025727869210456785076) (.fork (leaf 2023543) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593046) (leaf 113039213253971786519593014))))) (.fork (.fork (.fork (leaf 113039213253971786519461942) (leaf 140204444672231)) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087)))) (.fork (.fork (leaf 136905775440055) (leaf 136905775308983)) (.fork (leaf 135805189939383) (.fork (leaf 151729562420147570182111414) (leaf 136905775554793)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825207992)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (leaf 8523849851)) (.fork (leaf 8389615723) (.fork (leaf 8389615675) (leaf 8523833451))))) (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266875)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599003)))) (.fork (.fork (leaf 16980598971) (.fork (leaf 17114816755) (leaf 16846315755))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732084797) (leaf 68727732019293)) (.fork (leaf 68727732019261) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)))))) (.fork (.fork (.fork (.fork (leaf 140204578889951) (leaf 140204578889919)) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473)))) (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 141304358969537) (.fork (leaf 141304358772929) (leaf 141304224751809))))) (.fork (.fork (.fork (leaf 141304224555201) (leaf 141303956119745)) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715)))) (.fork (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323))) (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4366867) (leaf 4227337)) (.fork (leaf 4210959) (.fork (leaf 4227345) (leaf 4292881)))) (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4260119) (.fork (leaf 4227353) (leaf 4260121))))) (.fork (.fork (.fork (leaf 4276505) (leaf 4325657)) (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891)))) (.fork (.fork (leaf 4342043) (leaf 4227357)) (.fork (leaf 4260127) (.fork (leaf 4227361) (leaf 4325665)))))) (.fork (.fork (.fork (.fork (leaf 4227365) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4227369)))) (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4358441) (leaf 4210987))))) (.fork (.fork (.fork (leaf 4292907) (leaf 4309291)) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4292909)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4243763) (leaf 4276531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4325685)))) (.fork (.fork (leaf 4358453) (leaf 4210999)) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4325687))))) (.fork (.fork (.fork (leaf 4358455) (leaf 4211007)) (.fork (leaf 4227393) (.fork (leaf 4292929) (leaf 4325697)))) (.fork (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4227401))) (.fork (leaf 4276553) (.fork (leaf 4309321) (leaf 4342089)))))) (.fork (.fork (.fork (.fork (leaf 4211019) (leaf 4292939)) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4211027)))) (.fork (.fork (leaf 4227413) (leaf 4243797)) (.fork (leaf 4276565) (.fork (leaf 4325717) (leaf 4342101))))) (.fork (.fork (.fork (leaf 4211031) (leaf 4260183)) (.fork (leaf 4342103) (.fork (leaf 4227417) (leaf 4276569)))) (.fork (.fork (leaf 4325721) (.fork (leaf 4227421) (leaf 4243805))) (.fork (leaf 4211039) (.fork (leaf 4211043) (leaf 4243811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4227429) (leaf 4243813)))) (.fork (.fork (leaf 4309349) (leaf 4211047)) (.fork (leaf 4260199) (.fork (leaf 4276583) (leaf 4309351))))) (.fork (.fork (.fork (leaf 4227437) (leaf 4243821)) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977)))) (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4211067)) (.fork (leaf 4243835) (.fork (leaf 4292987) (leaf 4325755)))) (.fork (.fork (leaf 4358523) (leaf 4211071)) (.fork (leaf 4260223) (.fork (leaf 4407683) (leaf 4432411))))) (.fork (.fork (.fork (leaf 4440451) (leaf 4465183)) (.fork (leaf 4473219) (.fork (leaf 4497955) (leaf 4505987)))) (.fork (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))) (.fork (leaf 4440453) (.fork (leaf 4505989) (leaf 4407687))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4424073) (leaf 4407695)) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424081)))) (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4473237) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4456855) (leaf 4424089)) (.fork (leaf 4456857) (.fork (leaf 4473241) (leaf 4522393)))) (.fork (.fork (leaf 4538777) (.fork (leaf 4407707) (leaf 4440475))) (.fork (leaf 4489627) (.fork (leaf 4522395) (leaf 4538779)))))) (.fork (.fork (.fork (.fork (leaf 4424093) (leaf 4440477)) (.fork (leaf 4522397) (.fork (leaf 4407711) (leaf 4456863)))) (.fork (.fork (leaf 4489631) (leaf 4424101)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4407723) (leaf 4506027)) (.fork (leaf 4424109) (.fork (leaf 4440493) (leaf 4489645)))) (.fork (.fork (leaf 4506029) (.fork (leaf 4555181) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4407731)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473267) (leaf 4522419)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4522421) (leaf 4407735)) (.fork (leaf 4456887) (.fork (leaf 4473271) (leaf 4424125))))) (.fork (.fork (.fork (leaf 4440509) (leaf 4407743)) (.fork (leaf 4456895) (.fork (leaf 4424129) (leaf 4456897)))) (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4407751) (leaf 4456903)))))) (.fork (.fork (.fork (.fork (leaf 4473287) (leaf 4424137)) (.fork (leaf 4456905) (.fork (leaf 4473289) (leaf 4506057)))) (.fork (.fork (leaf 4407755) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525))))) (.fork (.fork (.fork (leaf 4489677) (leaf 4506061)) (.fork (leaf 4538829) (.fork (leaf 4407763) (leaf 4473299)))) (.fork (.fork (leaf 4522451) (.fork (leaf 4424149) (leaf 4440533))) (.fork (leaf 4473301) (.fork (leaf 4407767) (leaf 4456919))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473303) (leaf 4407775)) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161)))) (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779))))) (.fork (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4407783)))) (.fork (.fork (leaf 4424169) (leaf 4473321)) (.fork (leaf 4506089) (.fork (leaf 4440557) (leaf 4456943)))))) (.fork (.fork (.fork (.fork (leaf 4440565) (leaf 4407799)) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953)))) (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571))))) (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (.fork (leaf 4407807) (leaf 4489727))) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 10201686040) (leaf 286731)) (.fork (leaf 1335307) (.fork (leaf 1138723) (leaf 1335435)))) (.fork (.fork (leaf 11543085067) (leaf 11543863340)) (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))))) (.fork (.fork (.fork (leaf 12080734260) (leaf 12214255627)) (.fork (leaf 12214951990) (.fork (leaf 483339) (leaf 1531915)))) (.fork (.fork (leaf 1138747) (leaf 1532043)) (.fork (leaf 548875) (.fork (leaf 1597451) (leaf 1138755)))))) (.fork (.fork (.fork (.fork (leaf 13422362635) (leaf 13422911560)) (.fork (leaf 14362001419) (.fork (leaf 14362435670) (leaf 1794059)))) (.fork (.fork (leaf 1794187) (leaf 15033171979)) (.fork (leaf 15033524320) (.fork (leaf 876555) (leaf 1925131))))) (.fork (.fork (.fork (leaf 1138795) (leaf 1925259)) (.fork (leaf 942091) (.fork (leaf 1990667) (leaf 1138803)))) (.fork (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080))) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1335315) (leaf 1204259)) (.fork (leaf 1335443) (.fork (leaf 11543085075) (leaf 11543928876)))) (.fork (.fork (leaf 11677319187) (leaf 11678146606)) (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 483347)) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 13422362643))) (.fork (leaf 13422977096) (.fork (leaf 14362001427) (leaf 14362501206)))))) (.fork (.fork (.fork (.fork (leaf 1794067) (leaf 1794195)) (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563)))) (.fork (.fork (leaf 1925139) (leaf 1204331)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675))))) (.fork (.fork (.fork (leaf 1204339) (leaf 1990803)) (.fork (leaf 16643981331) (.fork (leaf 16644202616) (leaf 10200834072)))) (.fork (.fork (leaf 10939990040) (.fork (leaf 94568200896536) (leaf 95667712540696))) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12550602776) (leaf 10201096216)) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 117657945423896)))) (.fork (.fork (leaf 14698086424) (leaf 123155503644696)) (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 10201489432))))) (.fork (.fork (.fork (leaf 16308699160) (leaf 136349643374616)) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11677319203)))) (.fork (.fork (leaf 11678277678) (leaf 12080021539)) (.fork (leaf 12080930868) (.fork (leaf 12214255651) (leaf 12215148598)))))) (.fork (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 14362001443) (leaf 14362632278))))) (.fork (.fork (.fork (leaf 1794083) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 876579)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1925283))) (.fork (leaf 942115) (.fork (leaf 1990691) (leaf 1335411))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 95669054717996) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (leaf 12550766636)) (.fork (leaf 11543273516) (.fork (leaf 13087637548) (leaf 109962706092076))))) (.fork (.fork (.fork (leaf 14698250284) (leaf 123156845821996)) (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 11543666732)))) (.fork (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 100067235512366))) (.fork (leaf 11677425710) (.fork (leaf 12550783022) (leaf 11677491246)))))) (.fork (.fork (.fork (.fork (leaf 13087653934) (leaf 109962840309806)) (.fork (leaf 117659421818926) (.fork (leaf 123156980039726) (leaf 11677818926)))) (.fork (.fork (leaf 15772008494) (leaf 11677884462)) (.fork (leaf 16308879406) (.fork (leaf 136351119769646) (leaf 100067638165556))))) (.fork (.fork (.fork (leaf 12080078900) (leaf 12550832180)) (.fork (leaf 13087703092) (.fork (leaf 109963242962996) (leaf 14698315828)))) (.fork (.fork (leaf 123157382692916) (.fork (leaf 12080472116) (leaf 15772057652))) (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 12214296630) (leaf 12550848566)) (.fork (leaf 12214362166) (.fork (leaf 13087719478) (leaf 109963377180726)))) (.fork (.fork (leaf 117659958689846) (leaf 14698332214)) (.fork (leaf 123157516910646) (.fork (leaf 12214689846) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 12214755382) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1531971) (leaf 1597627)) (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 14362001467)))))) (.fork (.fork (.fork (.fork (leaf 14362828886) (leaf 1794107)) (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603)))) (.fork (.fork (leaf 1925179) (leaf 1532011)) (.fork (leaf 1925307) (.fork (leaf 942139) (leaf 1990715))))) (.fork (.fork (.fork (leaf 1532019) (leaf 1990843)) (.fork (leaf 16643981371) (.fork (leaf 16644530296) (leaf 13422362691)))) (.fork (.fork (leaf 13423370312) (.fork (leaf 14362894422) (leaf 1794115))) (.fork (leaf 1794243) (.fork (leaf 15033172035) (leaf 15033983072))))))) (.fork (.fork (.fork (.fork (.fork (leaf 876611) (leaf 1925187)) (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 1990723)))) (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 117661166649416))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 123158724870216)) (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 13422714952)))) (.fork (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14698594390))) (.fork (leaf 123159664394326) (.fork (leaf 14362173526) (leaf 15772336214)))))) (.fork (.fork (.fork (.fork (leaf 14362239062) (leaf 16309207126)) (.fork (leaf 136353804124246) (.fork (leaf 15034179680) (leaf 1794155)))) (.fork (.fork (leaf 1925339) (leaf 1794163)) (.fork (leaf 1990875) (.fork (leaf 16644792440) (leaf 15033262176))))) (.fork (.fork (.fork (leaf 15772418144) (leaf 15033327712)) (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 1990763)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8e104c04a9a62e460ad29934c77cc103522698f1e8200c68d12c698b21856fa68d30c030f59491a62de60af304c04a1a6100215f306a58fea65442098097d4c5b64144937a98402832524f531e3d0f5a87c341a1a36a90b4182df25b5316bd1ad4c5bcc2fd525a9860a82b4a735308010af98222c130216f105c44baa6191a0d8c9b54c78f43e1a15fd12444aaa63c9632a98b79834aa4553095306518fa8259530c230f594d2a63be624a986a5830e271530b3b1a688276c3f3a3f298593828f25e530c0115148217476c20a3d0b6d8249c164e0adb0b5d8336c13b60c7b059d836a42f620b410af087744174216489514c30041a92209105028bf242bc217e105a082b6c4e9216db05dd824a25f930d4918e48f904187a16490f1382c9c3eb609db0add82cec7393092914e4c79a43ba131c9860083524719209290add876ec3eb60cdb0f1d832ec14761dd10b2482e841aa138c986a485da41ad21dd10b24834ec6e9316db0b5d49d2612a6175b056d87d6c2db61e2704738878476c125498f1e82a0c1906167298a4c333410ea16430f70828e47aa20c0c9d24c3004187a1e27059387d6c13b6167b059d823a450931ea10fe84c12612a615bb0fdd87d6c3bb616870f1382b9c2faa0a3d061e87e746221358986a487da4422217d50fce82e1c147a1ddb0b934da262f46268986068ea263d361df305d54ca261b2a0a389144c28e43f460d4b1a44c77cc3d352489864682e327113258104944a2261722172e9844c2e442b5d208986a48254c1776098706938239c76c20929061e87da42dba17d51284c5acc1865390985c885aba52131e3d04a98f9c414fa16c304e18570c3fa60833066b82ddc2f7a16af0eff8581419e627f10b72821743f720a3d191085bea4fe30c01100885b6c15b60b7b06d38259c2ca63b7104728cbc42fa2093b066d85bec3e8e17b905c6858843cb132f186a4883c410621e3b059d87d6c13b615bb05938cb8241e30c01065185a8416821fe105a14edc61a921fb9110882bec2df60c3d0fad8336c2b761e87049487da42fa93e7186008352412a635511958823cc19e60ad50eea85dcc2dee16df0b9f85dfc2b5e2991061985d9c11ce0ce7057387d6c2db609db0eed878ec15f60adb067d87eec106217d1049485a8412a20b41069c82f043b7132b186a48254c62623b310432831943d6e0d9f0b6f85f247ac23fe11b98c5b6c130e17d49d98c30044a6209410b7b8f5842db60d9d1db0494c64262160519288ff8262633c110bbf484c618020d4904a98f744179224511de88f5842db6163b069d8261c11ce3b61114085f4413520c5d0b508354454a217d49de8c30042b5e085d0b7289e427ba30c01100885b6c15b60bc711b085cfc2b5e20910f728d344106217d10b5082d042f821dc106ce87ab269a30d4904a9878ec16761f5b04ed856ec2ece0b270494830cc2dba0c3c99a8c303418723d518fd58202c2e9535518600835242c821f11068b8775c2c0a0cf30be88f5842db60d3a9528c5c54186532518b97856bc10ba2c519eb085b6c76c124518600878f42c6a0935042e8fe46147a3da106c64de4619b61f4693c8ced84147a16db049382c9c15b60cdb04ed831ec1676349094c8c300419e60ad5160085cfc2ece08e7042e87d6c2db61e3b043d82b6c692308310be8836a42d421dc105a0482461a9209531108828f4187a1f9d1088824a42b761fbb0fad8776c2d0e0ae70bea8c44614e60c329088c352412a616dd0fb4830cc2faa17671908c7d6c2d0d22119e708352278230d4904a98227417be0a3d1eb08c0462db60d269008cdb841a913fe186a48254c2c0a1dd5069785cbc115e15af1eb085b6c17760d2704738ed84125221e1861e8fb863f3a2ee18b6e830ca6dc30d3b05dd8349c2fa232e1849485da418793ce18f1382c9c2e4e1f5b04ed8776c2b760b3b05c3824a42fa20b690bea4ed861a4e08e719b0cb0041479236186ce8b9827ac31e3d06538259c16fa3961862982a0c2ca531618b7c82bec3eb61dfa9730c33cc6cc30c010f1e828f43c4e0927069387d6c19b616db0f938771c12ce1653062982a0c16fa1635069a822b277430c950f298810477821fa29ed0cc8843e8d2da1840d877cc2cb525a185ea8b0042fba31a18bb3886863eb61e269f50c5ccc14452ea1866d8771a6d431fe3059b49a862c7a1e530579892847b8122a18b1e8794c15163ac11250c5bcc11860cc316804c2863c7a15fd0ffe8594a5e430c1506bc4dc86192a20410bd18c084132a0a5b0f2d827cc2fe615cb06658b602524320411e104c48610121f1504744f8861002340104a44d88615ce0c329310c336c2df53a21844682d3254430b59061c4c88619b609269110c336c2c0d3c218b1e8794c60420cc315e08e10415a53021864a858f43ca60ba30bd18230c77830d7305694af062c7a1e5306618ad027b830c950b1e8794c15e615f30ff985bcc3be6080b054d8596c14363f409d60c32542c7a1e53054587a2c131616f30ef98202c1536081b04ad8fd0640820ad306b98e1042f462b41869185af2668309490fff8297c3b912d41842e824a26a830d4905f4820641251294184a48f1043ca521418f9185e8a7c830cbb0b5d87d6c2db6176706938c90658020c3c9120c2f8c16f93c41846987722588309490f298272415a53841864a835cc17861fa29020c325412e617230bd14de062c921e4905048ae0614e20b4099c0c2a6c2de60a6a9ec0c27cc2d352d818b1c835e26b03085104c0496063eb615ba9cc0c5af413023181850d8202c3fe53e818554828f25d031f5b0b6d85d6c2d760b41050485922450308e716008c20259030c01056d85aec16820c090b244c2061a760bbb06938bc0610621fd106a4830f4147a17690f54824a27a031f5b0bad4b40615360ba29a80c325416ca1e2504aa4a40618020adb0b5d859243c920c091300c31c416813a01864a85fe412f1320184948594416813c018be1826e25803300104a94d00613021dc90af9877cc3d1530018bb9823cc1865) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2ed90ff98210c1486080b122ac286c2d793855982a8a1563dc20bd6982ac590c6f2920558b5e8c6046cd12f958f7087fda6f2b1ee104fb87f9c692a0a0519fc877da7b2b1e530bf58206c2de61df3054d8596c408222391dd04ba561b3209809b4ac58f45a2a3cc50506830343f4608fd1e8a4b25619fa16bc9a4ac5f542d0e0d870fad8276c41f20b3b04184bc563b923169067885e22762b1725064a4ac563efa1fa2998ac23f4120616bc9e8ac59d42d792d158b1e8310c3f0616bc9c8ac7c8c175d29158400858f42c861ee105d182a6c3d3616f30ef985fac1a960bab051c830e4181a0919061a87c0c2d7920158b058242c2de6080b062d8366c6ac92be584e68c39267cb16f3054548f9618663de5862e8cb925bcb254905294d79618720ad3140c8792a53cb325905454c7963c7a09530b498264c6dcb0c3305be8239c55cb16db06534cb963bba1fdc9172c254c2eb60adb0fad85b6c2dce08e713ec4c39618020d490f1e8e9941932169916128f194135a1f0917524f596688a3b6096b2c290c2d7935659e6287e8a4acb09531db0828f42db61e271eb087d6c3bc6176706194e99618022dc50bce8819476c13c6584fb87ec43c922ca51c32c8884157528658b8e834742c1d20658b6d82b6c16821e710548836a410f60c7b0fad8336c187615bb049d87a1c3ba2244506a8486962d260c329f52ca5e41b512ea5995287d6c140e1e271f408b292654b1f3b06838f296161217c49652c30043c7a08990b4c83112514b0c010f1e85f8c7c4a1f5b0bad883e416821e71052c879142c0e0907066d8276c3cce17db0b2982ff43c413e2586a4878f4140e1e270b33828f42ca60aa90bfe87912584b0c0106a4878f411320c990b4c87d3c1b261fc5068385c1c3eb616db05038ed8415520c4496e2c78f43ffe0d7d0fef858fc1a7e1dbd0b9f833cc558936c586a48254c758b3ee104944ab163fc60a1d06ce8d982798b0c950f29825cc778124c5862d8596c2de61df30f258fd1650d20d99051c4dd162de60d5a93a2c88e41b453b459b1c830ca568b0c530ee285912468b2d4506a44f5163fda368496a2c24a43b760cdb051d83542528b16b10fc44c5162fe60c8a90a2c5bc413623e209722c29d413013645845185be24c8b092904a887f42548b0831168c83632448b0d9106c64f11645020d0d1a22c5b6c2c8d24458502885e43fa128458fe8820c412a23f689fc2c364410612f8586ce826326f0b168706c382e1c3eb609db0eed856ec167617271780496161a920bc904a887f44167634d104ed893e26d0b09530add87eec3eb61ddb0b438789c15ce17d5061e82b94510b0cdd06194c2161a92171d1f028e0146e0b0ca3065d85aec3d7609bb1f2087d6c2db609db0eed85d9c76c20ba705b3890127c0b0ca30add87eec3eb61ddb0f138269c2cce0ae7061e828f4480b0b431b7c4e0163c9216490fd88c5e2400b088d04a64ffe62ce2161d147c4dfe6199a0875117c85e8a57f3088d06a64cfe616c20ce1176c4f7e653f217d51a9c82f143bc60c5294fcc254c15ca0845061985a4c18a536f984a98594c14a61f33197cc21cc186522f9854d85bcc10d60a6b1d10493e61b0e0ae50bea4a3e63c9237491140483e618020d490bad856ec4ef30b410548824a256f3175b0fad8281a46f30c01046d8581c168208210fe08311252f30c5d06194c5e63fe2092890bcc352412a21e150494833942fa93a7984f48255254f30d4904a982274193a0bdf068f87bbc2fba08a518088a40240f30d3b1fdcc35443ba12fb9865d87d6c1a0d27b99f2085922777308010b1e8794c139617eb0b5e8af04158637190bbc4a6e62c7a1e5304618330c1b452eb9842c828e26d731df306a549ae62f3a09289d5cc9a243f452ab98b8587e2265730c1d0ada83432797309db05934b2e610ba38a89a5ccaa64171124b98b798e2e63c960c38945cc30042ece08e70fad85b6c3c760adb04188ace63d220b40999cc28f463420c329e9cc30f45a730add04944d4e61a920953048a8345412520c330fdd8776c15cd36398fad85d9a4c731e530fa58316c2c7222398fe182b4a78733d810b654b0e62de62f189a1cc281c2c0e1f5b066d856ec2ece1e871aa0898626fb309cb14ac49f663d660c329decc2524192a0c5b04ad85bcc10160aab04c58e7663b92081504aa4c7666c32095490ecc2ad41b3a3b58976cc20044d420980936cc5e8c67020b4c956cc5d6c15b61f5b0b6d8789c11ce3240926cc58e4740138d98f918368a51b3281905694c3663be60d4b051c4fd6613e6085a97acc322c2fe60b4b051c4ed663d5a36990ae3896046a813d598fff8215c2b9a0d5692acc283472b33a890fd14a5663e460d7898acc794c2e462bc116d082b4a6cb309cb0bf58af042ef12a59848a823a264b316f3054d4896612921e5305d287e941af1245998b487e2270b316f3068d4a1661b3a0bed102cc300476c216db056d82d043d2208310f1d82cec3eb609db0bb382c9c66c13999846d8a66619b608ba98ccc7d6c19b609470fa38baa26d333b610f568ea662db60bc6954cc322c2fe60b4b061c4f2662de61e4a964cc5bf4147134998400832542d720ab9056082e543f113f198b7985c2a5e331e4b051c4dc663e420d78938cc7ce42c7208230fa585bcc11353d198646826325a333791049d4d466192a1e5306258296c15a61f6505b2831625c3316db056d4d8663cf20c38930ccb0042fa93a198fd58202c2e960a38910cc21741b513c198b7982bca583331690bc44d06618d20954920cc26043ee21dc8940cc5bcc18b5301984a4858f43ca608c3066182b0c2eae1e77069e879bc1b460a9b0b4d87a6c2de609f30ef982bcc151609cb0ad58222c1756366918b485e243f1223690ee4831a410d217789474c260419e20cb10ee44fda61b22092897b4c5bcc1395376984f9833aa4ed31f23066685e8a56d3177919b4c7ce42c7123698400832c42d620981065a832841019296999108771a62d30949064a85ba415d21dc89b34c20041ac2) (ReplayFast.packedGroup 6 0x28650b098d27251870d490622822a47f713f43864a85d0476860be515964ed0e140a16051ea18e33452593d438400858f41ab227830b798792c625a171d0ff68a194161e15f71c2a8783c2c860b610b7a8ab343fb2098105cc87bcc2d7a2bc104f982c4c1636088293c1c200415e639cd059082602470726ed1cc14f60e1a923b61145282aa47e393983864a8fa0c2e4a0925178e4fa0e18020d4913668837468061f370b8f8227c2f1e081f050f87e3c16820a050bad82b6c3db615db0ed787d6c2db609db0eed835ec140e1e270b3382eec11ce0c070b538d4d412520b05141e8787c1a521f6d0ff68590c123e355512ea4d00e12920c9516868af7459fa083704a78573c3f9e0a050b028263c2d1e0be506ac882b41b3217d90f258352c2de61df305458316c739a16ab18b48f31411e209550bb28772259fb0c0106a4832541682175b056d87b6c2bb61f5b0b6d8276c3bb60d7b05038789c2cce0bbb04738301c2d4e3535049482c1465da0d29163e892343d7e0be506ac8590c78fb366d1cce4b1f62c7a283d0fb687fb4577a164305218210c3dbe0abf0f9f8d5542d792bbd864a8d6f4511a0be506ac8c8f26b7b0801064a8abb46e7a0c39191e8792c12960b4b054a87a5417ca16f304f985fcc711a28ad0fa585b2c19160d990f1c832e415821f889b9ec58f41ab208d91c468a2b41b320a390f258252c169616f304f985fcc3e9617eb0b658322c3c7216bd0be18d262647b0949061c8d7343c9608f10b7982a2c3b91283d86a4878f44bda3b610554831142ffa16050b2c4af761802094906a48794c12a60ba50bd28293c2d3e1e5f0baf8cf5416820d59056d8a8b42db60cc505dd8239c3de209290fcf87fb455b236cd1db04837612920c950f298b074541a2d1d178e8b43417ca0d59061c8792c2de60a8b04e582f2c1a56399d132e87e9452b1265d86a48d7342ee2245d04fb85c742c923c651eba4917618020d4905a085d6c15b61edb0fad85b6c13b60d7b05038599c17760c07049482c141a523e9c9ccec58f43ca60a630f3182b127d3b09490f028d734158a16131a4e85c743fda1e0f04f887722693b0d491db08314c155217e30b028fc762cb20c44978ec30043f1e231d0bfb4ec761802094f060788c761682171d108e4b4761802292d0b8e884741682311d85028263a423b0d490bad82b6c3eb616db065d82eec76c21e491e0ec2aa412512c1d8600835242f0616431432897b416823c650494856ec3f761f5b0eed8789c2cce0ae7051e8dbe4187925ed8bad82b6c55b21f5b0b6d8599c11ce36f91db049bb618020b8119364abb65a1a3cec9976ca8342c861db69e76c325446da388d12468a2b45d5a20ad054a87a543fca17e50502831bc2c86346d061c48db6192a163d0f2982f941ab2266d05318798c3d7e0ac50b218d9b649720d2a9336c87d4415a1643055f4c9b6140a1e91050e8f8b448e9346d8400825243ca61e4b04a582d2c2de609f30bf982bcc15161f4b062d85b2c191609810ee4878e415a60af10fe187a2416521eb89756c20042c7a1f59046c8260415e61ff30b798202c3c960a1b1eaa8c7d2515b0a050b02858ba415b080118468f5544de9372d8bfb85c74765b1e9117944acb61a92292d0b8e8a8d448ea0cbb0fad856ec5a81292d8502877da625b24750f488f8b610ba38a91d1a4d8b61002098110e687bca545b0d2b059585bcc13e61e4b0ff58f5541871382d84008325415e208f104c08f88415e616e9139a4ef3615e615f30b79877cc2e161e8b160c4d73618723c991ce6c2f2c1a561e0506624873613e615cb14ac4bb36125236cd866e8a5e24d9b3d8d17fa4eb36719a0c0e9566c20043fd60c1b050d827cc2fe6080b16ba4e336546a0cbb0b5d87d6c2db60c3b107c881e24e9b0c950f2982bcc2be616f30ef982aac15361e8b0b2d8c5a4798a37d490a6c32242d893e4d86ba85c325c9b0801064a8260415e61ef30af982fcc2de609f30ef985fcc15560b2b0f458596c105631691e628781412aa0cc50bb2823c47c413d8d840082524192a08810640824441a221757056b8325c7aaa0a050ff582c5c13e60d5905f28572c12f1348d8ff982602491b0a0506b74e236140a1e6e9446c28143f5d308d840087fac18360a1b04f985fcc10160b2b041587fcc59e93d0d96ea820025a1b0801064a858f41a320b190b8c85f64140a1e4b0f4785bcc17ca37d89506c200412920c950b18878c43e6e0a05049b8356417ca0c391554833125feb080104a48325412220d11064b82814162e0d5905f2830e4740229f597b48792a63eb2bd5051c487d610020c9506ac82f944deb0c390f2585bcc15e60bcb06958b3d613021e0505788331271eb0801105a8a1a418721df30f2587a2c2de63169057985e2415e209809ebace22419752d758595820ac3fe61e0504c0857c41989217586a4832ec2d761f5b0b6d830ec2b760d3b049487aa45a692c758b7882bc4123d247586a48ed84147a16db0f138249c100e1f5b066d82c142b760c7b11bc824a43ce20da89adac30041a923fd50494856ec3b760bbb0fdd87d6c19b616db0eed878ec140e1687058382b6c15ce17d5111a8d8d4168120b58b858d6a475a92f358bf58d5544e6b16f30b588aae2566b0aa104c04ccd63f12233598a282d2a7a6b099317d44b4d6140a3fb89a9ac78f41a3a0a3d061e8dbe4426b1e4304a182df25c6b17e305be4d8d6140a1e911d1ac8d143ba12a358b8e831c43c9122358600878f412a60899064c85a64148a1fc50ef1886927fab0a1d15f24bf563eb6087a9beac25541b461f6515344af56173216bc99eac293c175e0a051a4a4b75615e63bb904c04975612923ad5178a8c75615161e8b0b79877cc3c9615f31a6a4eb562e160c8b0b7985fcc15e60b4b1a6ac30e449ab08010b1e85d64544220d58b5e8bae413012f558416828b43c66099c9daac5e243f120cf110a248d562f8616bc9eaac58f410862d649aaac25242fd6081b0b79877cc2e161e8b178a4b9561002163d04b087d841302))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9a90b6e8d344125237cb1b0dc56ec2bca1f5b0f834a86e450216db056d8ffac52552c1b97d582f5a683708010ad882e142c5a0cc1045a4806e133208229ff5c789c164e1f5b04ed856ec1676244a99f5c2ad45f0923eb86ce8f7ae3c4e0a3c96f5c352412a60c5d0b598cf2c125131eb84f28fcaa43d716f3062d8bbae16460ad29b75c34ec7f0a354a9d75c9dcc3f320a389975c5e64130122eb8b7987d2c2c72322a9a75c5d642d7924eb864a8794c13960c5b056985c8c182a17789bb5c200412920a310f188261266d70b3b0fe848dae15523d6b9cc5820c25ad7087119558e5aa4ad71e2714954e5ae468a1fd094b5c5f0c6111316b8f9387d6c134d3e6b964a8368a5cd709490f2985e9412093a6b84a4832542f5234189135cb1ac78d708b504164b1ae3ffe099c9a35cccd41471246b9315824ec71520cdb042e836445e952fab8400825241462163106c44aeae192a0b950b4485a127b570c3d051e8d6ae15ba2ecc92d5c200412920a310f1885a12435721a10add4faae192a08050fec4daae59e60add156c4eaae61022e191be54caae167634d104ed82e747e5134ab8b79827cc5e560a2b06b282ac42d093f2b862e87aca5e5709490545834ac75661dc89595c254c130e08e71a6585f525a5708070b83834143f89392b9c4485a1a52570b9d051e4c4ae1a923049049482c546b12230a9315cb0ac18013a2b8ad985e8a54570aab04aa4c8ae3ca609cb062d8f62a58571fd10418879445671382b862d8a0ae64b217a29815c7e8c78720ab89fe5c585412a92fcb86a587f626f970c010fe88dfcc3ca20b4099e5c2c5412a217d5128587f426b970a050f47832543ca62b730fec8792c129616f304f98272c18b616cb16c582b4c3eca20b29a65c7b94186524cb8bf085784168128cb842e828f2619708e71065ca5e476c13f4b84d485f525e970c7b06d44dd2e2d963d810fd14ed2e1a92095304d482794510a1fdc96a5c21c43c91354b86a4834ec1776264494a5c25441251314b847285f5242970ae506194f92e164617a29725c5d9c11ce0ae70fad85b6c3bb61e3b056d87eec4895344b84f9828aa48970c0106a487f4410621e5104a889de25f1716490f2489e2e18021fd1041882e843f820b409ec5c2b4c5b170c950b918bc824b170b9104184e62e16763cb9051e4c62e2c921e490bf88ae025d170c010b24879242fe226009545c30cc173a1fdc9145c2b4c79172da10b5e4b22e3e4217509a45c2a6c5ed20b789c45c7a442f1a2d1904184822e191a178c9f85c3524411216db0b5d859241ad209691185c30f42faa17270eed82e1a4a170d8704ed82cea52170c95059287fba4217348905d14f82e3c7a1f0d1505857f416f93a0b86b4830f254171e3d068685a0c3e193c0b86a485d6c15b61f5b0b6d832ec3c4e0bbb0f248f074147937f38b48820c24fe71e491ba48ed8257e709530add876ec3eb60cdb0b438789c150e17d5061e829cc11293ef386a485d6c15b61f5b0b6d878ec1776083104c8824a259e70d4904a982b6c55b216db066e82eec11ce3b6114bc824a24ee7080106708f18a56e7160505474cdce2c0a091691b9c7d2c139624d896b9c58142c6d35738b02857da4ae7080104a4858c43c621e770bbb8b9ce545a0cc49b39c5814125d26738400879842ec209809939cd6d455a52273865d85aec13761f5b0b6d8776c3e4e1767069382d9c6a692fb38b1e8f554147220150bd1830e419fa3db3868185af25b671fe505694d6ce188e16470f2387d6c2db609db0f9385d9c1a4e0d671a9a4eace192a08f10bf283312456716430ffa4f2ce15161e8b0b79877cc3c96081b1eaa828e241671fc3055c4fcce545a29330b798792c187216a31eaa87fac103609f30ef98572c11962d809499c7d2c13960bcb0fcd8e7342c721e050f78835e4158a0d230b9185c4a5867165b1e624d0ce798a09549219c340c2f4538338b1e82bcc2be61ff30b79877cc10161e4b054d8596c14360a391e628b74e2d7a0cfd0fd14974e13020a390b6087d4263a71e3d0aed897b43bb609430f218eb4e2d4e0b7c9569c352476a617d51a1c85a1c1b0e1f5b04ed856ec167609291a4a83524594a08a904184ed4e192a0bf911c18d98c2e4a1f610f708258458a61e19050b820dc3f1e0a4f04a78573c3f9e0a050b028263c7e26168e9629c914c67260d4e9229ced8c40a63f9319c98215a40a733930edb4fe4e772633930f0f4de4e2cf20b99055c4ee4e5b261edf19c9c28141a3a312d16894b64e10020981057987bcc2be60bf30ff985bcc13e61df30bf98202c15960aab054d8572c16561e8b04658596c10560a1b1b898f44a7e270be506ac8b9326e2709490f2982e943f4a33d506ac8a5627a271e0516094b44e18020d4905a085d6c15b61edb0fad85b6c13b60d7b050382eec180e09290582858147b052c13864a8e38c711a28ad0f1c8f5544bc60a9504ca87f944fc7163d0f2982b4c3f860ab906d182e64124616bc92f1c32542c7a1e5318b48b934798a08d904aa85af42eca1f650be18f88415a60da304788938e2b6616c49c71c32542c7a1e5305f2835646c5a0ac31726858e276c70801064a858f4117a0ad70bbb8227c491a098105f2835643de6399d1731c27cc1655366386008f28c7f46346316318968c3e1d3c6385b08260258c737a31ed14d18e18021ef7050285c74423a38cd05a04fe8e18023ba30ff34de8e18020bd71dd1c28142e3a211d189682d027b470c011f5187fdc4b47171d108e82d04546a2175123a4fa8e192a3aa3050f824946c453aa3864a88a8c124a2a229151cdcb45e393ca38600835243c7a0953044c85a6413ee171d1e32824a42b761dbb0fdd87d6c19b61ddb065d8281c3c4e08bb057385924148a0c3d0b848778c5109362395118ec74140a3acc9511c30041a920c951fa182d04583a2d1d0bad8236c15b61edb063c82f941ab21f5b066d85b6c13b61e3b06bd8281c2cce0a3b05dd8301c12520b05146187a643fb21e4b0b7982f2c1a5627830f0283384158a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15d70b9f8d43a511f08010b1e8b4dc73ee17a305068303415360a750b79826042fd61f350b5e4d43e2bfe31f69287c2394172209cd17944c43e2fca1dc89087c794c2c660d330b164d83e18b6165b0b79877cc3b560a9b040d8b03e60ae17a29a07c76b43b99240f8579857cc2de61df3054d8b0cc3f452ff78b2d8286c6e2d27f78ed582eac5a6e16f30ef985fac18b61e9b1b8b497de4ee60c0c9cfbc2bcc7b6e15f298fbc58f47c6e30770517877fc2ffe3b77127b8f3143f463ab9054d831d45b5124f78b1e8316c2cb616f30ef9876ac10360c0d13bbc31d42d793b7784008f9dc798a0c5b0b2d85bcc3be61dab0af982834181a1f351e3b4f9de10021fa31d5c8956415361f350b7982bcc78ef09cd04c0824843cea2859053f4a1de3e6a2e44983bc770c456e163d0eff89adc736e16bd14db85fac10363db78b79877cc1536165b109b4e6de52d62ab694dbc58f43ca621b78b5e8206c5d6f1df30b2d8bbaa4d6f1fc318448aade139a0d9d1b6b48ade2c7a1e53119b8788c12060c0d0ed585bcc18b60ad30fe1856bc3bfe09cd159bc3674172236d6919bcb4dc7a6f0c7506064b4de3b560bab0b79877cc18b61e9b109bcf3142f453e378517877fc2ffe2c371e628596c3be615f31eab4f0de1a420980961bc835c76ae1dc3101b8248c56ae17a2901bc58f4139a0d9d166b85bcc153617a31b6b8a5ac2d7a3159050d85dbc10162fbb0ff9828f46cd2161d06474db5e10621e3b049d8ab5e3eb60cdb04a387d1c41152cd78b1e82bcc2fd636690b5e85f0c7dcd20d78b1e8e55c76ae0bc3102a8c95a76af1fa315abc2a6c2de60af31eabcd9a4191e161d12abc273442ad3957849185e8c60f60a9a90abcc20451f216db043882b6c2d7632ab1ea34c95e3f8609cd1f734f15e12921fa905284d15e610237490b244e15e192a28578b928323a60af163d05068cc5418192f978b79877cc2fd60c5b0f4d8bc5a672f09230bd148e5e3c7a095304b182d8c155925978600878f419460b4105be834142e862a97044a8276418492a978f6c8298419f20b829e4bc78f4155a0cad06018c25c151a0da8984bc254c11660ce505094bc5e2f4637178b1e8794c1646092305698e1042d793d17846c85af25a2f0d49120b824a42b761fbb0fad8776c3c4e0ae7051e830f4458e0952950bc588c2f4532178f1e8c05c12a53c1786a48599c7fce3888920bc300415b616bb18c54c05e12c60d6306294ff9e1a92096705b385b6c3bb60d2704dd830f41ad2164896f3cfa043c9135e786a4822a43d521e49051e8c0442d753ee79a538275411aa32e70eff87a942e1d32e7864a8999c145e0adf05ff857fc2bae0c2f0647856bc2e7e17ff04528590c153e0805064a85874610216db056d8b99c65561fd11be587e44754e176e9733c264410e22d069333c3254194a1ea50bfb8223c3dee15f70ffb82c3c3fce1f0f0507827dc100a16431ad38264410620b3b04ed82c9c143a2da78bce828f26b4f0a1d184085b6c15b638a9064a87f446f961f910efb8ea9e199a1f2305f2835646e42325911b94d29e3c7a095311938c09c12c60d63044785ffc19e6171d18408314c2db609669193c35243c7a0a7d0b3e877fc2e1e0cf30b8e8c2042db60adb0b5d859243c92278b1cfd878ec16761f5b04ed856ec164e3a0b04944c09e1a9209531a038931c141e173f06798287445022e9b147c85b6c10e216bb04b38caac2c921fd10f34824a42b761f5b0f13828f4187a22c785ce85cb41866087306294931e5a8e0cf316008323c2ece08e70b0e87d6c2db628f90f1d832ec15b63d4793c5859225a8f3a470647856bc2c3a2281147c85b6c73f60adb0b5d8a3ec5df53a47850e88a045d3616db056d85aec100e17071bc3857dc51f2164904388caac4f153787860083254660e0d550b72823946ef628fb0b21833341a0a3f1b0fe88dfcc3dee1ff7058782f5c3fce0c0f0f87877dc3f220b410bfc89a84174217a10be285fdc17ca092506ac89dcc18723c9911b94cc1e520e09911cfd8b41e1062093b066d85e745e95290786a482874655637851d5587f442faa0b690494856ec57e61f5b12b58d4e2680f0d490f1e82ef418fa0a2f04fb833cc2c3a2281147c85b6c10e216bb19558f7ee7c0a16490fe8897ee3cd209289cfdc35241152236a98fdc254c5c962a5116bd4bbee1a922281147c8fc2c2db609291f7985aec59f715bb0b24893ee3eb61e3b13c54a3ee1a9228f90b24832a44f16377b84a982cec69a209db0b598fca246f7175b0add8c8025af733cb0bea8d2541b0e1e5104ed8cdaa42f708010b1e834642e9e31490f7b4e9ee129231690fc485e242d621dc906788e9ac10fe17bf1e624c1ee78322772903dcb93412c220ac97ddc789c7a023fea93ddc8a046f0a2e9b0b6d82b6c61753dbb86a48254c7976243b061985c542faa25850672824a42b761f5b0f13830f410e622bb8ff18314a7977243b06a48254c18661715199d85f5261770d4904a98ef6c48760c330b8a85f547476333b909d8249c164e0cdb04ed8221c167615e50b54820c242770d49051e830f4135216dd186d4e8ee1a9225850672824a42b762c3b8fad88faa68770d9d051e490ee1a921f9d051e8789c164e1f5b04ed856ec167628449dedc30043c7a0b3912ed8836c11320a99112d4976e12a60c330b8a85f5411ca3b5a9f6dc30043c7a0ca30faa85dcc58021f6717258336c19320a99063e82fec3f4e3644986dcd86c125120db9ff58df2c147a1e3b12c08b7aa76b70c010f1e8d26c11320a990420831f4169e168f060e88a042db6084705178d96e19e63785174d8896c77363c9a912dc35243dca0b9d19e5828f43c4e09270fad8336c2b7616fb0494826443b713b9b86a48254c18661715066e85f54187a16e50f138d3443eb61fd10add8a52a5d371767057387d6c3bb61e3b0f1387eec5e013c9b847a82ad47889349b97258b0047e360c1d050e856fa41371ef104e24fc6e1a92095311408de14543616db061982b6c2e2a3feb0bea828f4187a) (ReplayFast.packedGroup 6 0xb5d1e9f5af0618020a0939e0ce47c168153c184f9835ac145943c19cb0878f2fb8321a10bad57706180259c1050482d042eb61f5b0b339c702f38309651fbf5670618024ac105d090702e3831e9306298578c6b7d41c186a49f3043c920aa90454857443c760b3b0fad8276c184e0b27197252b0618020b411ccc85c22c58308eb0b79825aaf9830953065d85aec3eb616db061385d9c1a4e23e4bc60c20042c7a1f990bcc8e602e18309530b24832ec2d7609bb0fad85b6c3bb60c270bb38349c16ce0c33062e87f743bba1e930af18314ac6831e3d05be922043e4e08a7065385a9c18ba1f5b066d85b6c3bb60cbb0f138289c177615db0f248ccfc2c915e418f1e87af4f082488104f183174b48222bf062956906c50230a10f5988b942dce1ee704f387d6c19b616db0add8319c1576363f394087922f0830d4904a985b4c437e0c73043985f54130e0b870b6d8776c2d7617270f2482aa43fb947819a3f85f547cfe2d4ab5c0c30041a921fff0fbf833fc1aae0a7705678297c2fbe37a93b4085f542d0e098706c387d6c2db609db0bad85aec16761e490b2485ec411525680bb40c21c496015681bd4082d02cd031733043c51a063ca20a60bd40da20418015a818f29857cc5d6e39f6b940c592452be1792b140c30042cce0b670fad8776c2eb60c6704dd82d042c920a09060485e4ad1030ba10ae85220618020953061985d9c3ece08e70fad8336c2db60cbb053382b6c590238ef0b248b7bc2f254b018f24832ec157616bb04dd87d6c19b616db0eed87fec2ece0c7b0b03834ec16ce20ff04a987ffcb00209ef37008b7fafc0309e304a18594adc030c9504a987ffc13660d150b8a831cc163e166f172f878947b820cbf13b98356418721e4b06a585bcc3be617eb062d87a6c784158018ff185914568a0b04b800c21c43c920cbb055d85aec3eb60cdb0b6d85d9c18f609870bea830bc63fd2dff8619825741b220da89cffc23e41a7129ff960787e8a63ff1fff057b82b7c17fe16ff059f8f9fc119a31bf064a8254c2ff21ff90bb7856bc2e2a09911f52483fe119a3f849fbfc27f4170a091b0bf9878aa76ff17a31e9f8a3641535237f86a4832a42dca1e49049c832ec3eb608fa98bfc7ccc18a5217f85a18294a7cff267f04a94b9fe3c9238650b22499fe197616bb1f2087d6c2db60a730bb38832a68ff0d4904c382e1c2db61ddb0b5d85c9c5bcd2fbf91df88224782e16db0b5d8b45c3c9123bf86a4832a4135227f29adfca6fc2db639bf8bce88f7a537f16bb16a54c6fe2d9a283e90dfc352471de26df0b6d87924155223de955fc3254142a233e915fc35242cce096705b387d6c2db61ddb0bad856ec184e0d2704dd879242c920aa9199fca57c65c9233f8fae87eca7a7f17a30fd98dd141535253f856e835b2727f0d9d149fc27341479313f853882d042fe22e3f8438824a26c7f1e49111f85922747f0cf305174a8fe5d161fb10494488fe1a92395f16404b0fe19e617fe9a1fcc85c2ffd243f847282912707f0ce51e324a0fe77be15be981fc254c2da63de49fefca40452152fdf8ff8830247cbd27df9e0e87f7277bf0cf516474af7e2db60adb13c548f7e12a6098706938239c2faa31110fee4a77e10020ce105068570414712edf8f248a57c2c9126df8f1e832ec13761f5b0eed87c9c16ce20ee9a6fc78f42eb615db0fad8776c2cce16a710774bd7e2c7a1e530b5e85fac3fd616f304f982a6c10b617a30ad987c4a72bf1ff1104f4a57e18020d4905048a27a7cbf209f05a04b97e1376325f0eed8790c16ce0a52992fc78f4197609bb0fad8776c3e4e0b6705be8250c14a5205f8f1e85d6c2bb61f5b0eed8599c2d4e2135052948e7e1a260913178f4b67e2b9a22809acfc7b344b15259f84b38e3bc3c860a5298cfc325417ca1f789f4fc30041a921767047382b9c3eb616db0eed832ec15b61fbb0f2485924513f0b4104048827e2f6209289f8fc99cc18712f1f8b1e8794c2d7a231f0bf5856cc5055231f8b1e85af42e263f590ff54947e14ea0c0c9c8fc35242eb60adb0fad85b6c19760bbb130fc79242c9208710404824a2443f08010462877c416420c38920fc7a9415ed381f867982bda503f2fef0bdb4c07e3e6e201f846c8ffbe5f9e0c9497f7c25d43f5937ef86008d6cc44e60d0d0b248792414422def850482d026bdf0d4904a982eec12f6098706938239c18661715066e8c4842faa3b4b049448bbe175a0af706ae8e3bc49df3011061e4e3be3c7a0ca704b3883be16fa0a530efe8314a6edf0b7d0fad87c9a76df0d9d055a828f43c4e09270fad8336c128e1f471e8c4a5be2d9a0d9d13f98ed842db60adb0b5d8591c2c92326f860082ad414e20d0d063082d0248df163d057b833cc7a5e16bd0bf585bcc2e163b2f050e8955c415d33af8f298254c16460ad3051982ccc2c663f2f04c2832d4166e0d9d0bfa859c43c920cbb0b5d87d6c2db617670693821d418661fdd066e85eda415f272f05eb4fcbe3ca60d330b19830b24e5f3b1511974ecbe2c4a1ea505eb88cbe50aa0b889e97c580c6c5e16251297c7a94194a0bd70f9b8a15411b234b89717c8cd41711362f9b6787e8c153616f30435829ac124629cf0b8e89f3a485f1fe30b388314c3c920b670eed826ea5f9f15c50b4a87b124f9f0c7515e74ef3e16261fac95e7c2734400a3457147c8357473f62ad91c5489e2a539f0c9505eb85c9452293ecf864a83494198936cf8f298963c12462d370bd182a6c2de60d2b0435829ac11d60d1b062d82b4c5c9e17b70ff68b53c18ea3d4e95a7c32542d2a1e95160d4f53e50aa0c0c96a7c32544c9e1f370ff28244c11b215c490a7c7ffc133a228e9727c59d43c261fac9327c794c18ea224f0ed988012449f1e3d044187eb412b217b706c9858242c920cbb04dd87d6c3bb61ffb068387c9c16ce0c2505be8314c2fc60d0492c7c794c1a66163304918b4dc2f46169b04f9856ac1ad60c2d065a8f23a451f0c2d065a4f23e18ea17f49647c5b7c491d348f85c887ee2491f)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ef30af982fcc3fe616f304f9877cc2fe6080b0b858362c18560aab0b0d82a6c17160b2b067587a2c2cb6082b050d93fc4174a17a5052787a7c12be1f5f05cf8207c15be2d9f0f7885b6c1b1216c50ad88584c11de16a512cf53fc612920c9504a99a3c419e21ef1044487c7c193e1f8f0f0f8b9ac2c3e2d9f0ee4857342db60d29174d82b6c194e09673178828f43d3a0a9f1a9a823542d4a1f6f06b287ca42d0a0c910f4c8266410621e2f049d8d34419b60cb30b7d821e2c5e30c0106a48789c164e1f5b04ed856ec167609290fe8820c42ca22b38b478c2524192a0d890b58856c43c0a65711e6287724e2e21f1f064f87e3c3c3e161f16cf857342db62e9b06538259c153e353517dd876bc2eba0c51040a859a2cae309491e6287724e2e21f6f0b5282a7ae2e30c950b1e8794c756617e5046c877642d8a09550b5e8344c15a6093305998e1041b4609fd0626821343f9a0bacbe38c20041292163d0618828c42c621e31049885f9c106e09b70f3b8b06c3e6e170b0f858322c2de609f30bf9834ac11d617eb06b582d2cc36216610f70876dc2b9a49b1049b828145f760c3d051e835743d3a17ad0616820b416260afd0b5e526c6192a0be506ac8fb3ac363163d1a35830e411b216bd2758c5bf43dfa0a2cab58c200412c21f6104c05eac610020a1b179a8202c12c21f611a4658ac616fa09e306195f2c612920b9f0edb8215c3b9174b18ae68de12a9630d4917df85f547e16392aac58c352412d248b1ad98824a2e16334a90f4d542c612460c750fa6502c66f020c00bf98c56e42fa95f31846082602de630b210b9082712ee6309cd10448d15c51f238a915ef56cc649f615bab598cfc2c71114b3184008fc7c4ce61f5912e950cc62b9a20890b6d82b6c2d7616470f24859248a630c0106a4829c4482e0b410494831842b760d0d0fad82cb47bd56e31864a82494153d76319a258252aac63282b0535598c61a920c9505e49054418aa16552e189df42a4630d490654826a42d524830ae18c27349fa16c3184c2830ac145616f304f982bcc2fd6094b3ce85a0c663d60c32a418c7924157616bb066d85b6c18f60d271da5836a29fa323bf23c05df463ffe1f7f067f8355c14ee0acf052f85f7c2dfe3cc5062d8596c2de61df30f25857cc1036475104f7821c4d3a179d184009b3442c7969d18400858f43ffe1e49065d82aec2d761ebb04dd87d6c19b616db04ed8776c2eb61f270bb382f6c1a7609870f2382d9cf1a20cbf3668cebac4ee616bd061c828e419b232eabc68c352412a62e5f3fa885f5413ca16a927c8830cafea31e3d04a9831cc18667e0105be8578c878147518fd8833943c920cbb055d85aec13761f5b066d85b6c3bb61ffb0b038261c16ce58010bea515463bc60c32bca8c58f4de423f1f13398336414721f990b5e505461a9209533f8883554195209a90b72827942d52237f0f24832ec157616bb04dd87d6c19b616db0eed830ec3bf616c70be38309c3e4e17670af38771c1a760d2705b3830cc87227f918f66820c2bf2316eb17cb87baa9f230c010f1e8b97c19260b7d04a18594c18060a030f1082c34ccc20b40a1c8c32543c7a1fff26488ed2c3efe0d570bef832bc197e1ff9107f85bfc15260a53136f8320c3d0616f90b378300418f21f2313b497a841aa20a9b0fc887e84174216f30bb6821ac14d60d5d044685d3299230bcd204887ffc2dfe1e3d04ee82ab417c60b7d12a48324c14a5609185fe8594a812309cd11df5fc46c642432129889cc445a960cbb0b5d87d6c2db60c2706938c0fc737d73118fff85bfaa6230c0104d69b28493c252110504958442faa73c10bd88792419760abb0b5d87d6c19b616db061d831ec1a7655e104a985c54b3c20c32ab08c261ca74216db0bd885aec3c916a118f2982b4c62b2382aa908c592419760abb0b5d87d6c19b616db0bad87f6c18760c87063d8771c3dce0d3b04c3900442fa960119dbf8794a80230c010f1e8254c10e27de10639830cc3cba0da93e3082df417260d8304c1822542f22468105a05f786180265e10b8a92e841b0255e185489e882cbc3095306199fb84b3c31e5d34f0c5e441b5149e18bb38fa7c3eb60a09065d85922fdc30c0104a99af042c920cbb055d85aec3d761f5b066d85b6c13b6175b0fed87fec1a0e0c870be38309c3d4e1767063d8771c10ce1ee7069382e9c16820c3305199dd84bec24f612f3057d863ffe0cff26b053d862b9a3e7ebbb0c58f43ca61fff04618330c3efe3e7f2f308233419ea09a30f4d85f343be61eeb0f76535863ffe7961052f8f9fc2d9a5e60bcb0c78f4e8c25e61043887974f8c20b7d0fba857742ed95e61862e8f9fc3fba46612b30c21c41b5166618fd0857428cc30d4904548f25c14da7c6112cb8304c3d5a1e8d0f595f18644d208130f565b18612460c7504a65d1863ffe0cf505ba85db42f9a08710f2e87bb41b5216eb0f7585bcc3be60c5b0f4d8794c15a637a93dd0857728f4309b505be5ee866bce08cd1f255ae861aea0b7ca5d0c254c18e67da0a9d0c30042d0e2e8104c35f68618020953375085924197616bb0fad85b6c2eb617c7069d8261c168217d5053985db43f425ea186c885742dd430c0106a4828241682175b046d87d6c19b61e3b065d85a1c14761e490bea822a42e2a7a20b650c7c9c194e16a70fad85b6c3bb60cbb05dd8576c5dbd48a184e28b98c14b550a19bb7832eac1431dc92050c5f942d897f21969b87fd2be4316db16405bc861002267304c085e641471672184a48794c3b9217a50b4f8797c11de78c10b4258c86e0024321b5c08300498420d810bd88792419760abb0b5d87d6c19b616db061d85d9c18f60d3b04c385f54b4420d4904a985b4c2e2a23df0f549e8861aa215d0ad10c254c18660c5d107c836a2a44309e3185087aca84431e3d04c98294c3d060c24a610c254cbc8244210b698d6fa884363412fe09c302b04308750fd6823ac19d616f304f9876ac3de625f6afe0c254cbb822c810b0485b6c2c4e0d27047388f92b783) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xd130569828cc9cf20c59048b8e10411ca08cd39d48c7ea9cf31fc30f5c5d9e62cc21ee10b448215c7ab279b90bf587fac183616f304f985fcc3c960c2b04d5825ac2b960b2b0675820ac2bae57b904bc833147d560b170f0287e64190a0a0517dd828f43d3a341aabdcc35643bb20b1705028beec61025949061e85b6c2d4a0d5d0b238329c3e2e6b0915d585c342e8a1fb504365e6e62c7a1e3d2f9c85bcc1a560c5b225c8356411b20b170b5e828145f76177d1840828f42db61e9d0b238329c16fa2a0b059a9b2e43e2e5dd90aeb5b2e6b4720ce30495858b410161f6aa25cc58f4739a209b058992c242d7a0a2b0fcc827cc12963eaaaf9cc792c15960c2b04d5825ac173615d72a9c85b6c5b3e3b6119b987a7419721eb905cc826643f8608b50b71858b2aa73163d0b238329c12ce6b09274485c342d4a1fb50f8b968e47d561f990b5e82c4c41361f2b0bf987c6c12460882ad1cc58f411b21dd90b5e8338c1709623984a48794c85b217a504cb85adc149e1e9f04af87d7c103e1ef136ec8598412c21ee12b5885a24173e0af30f79857cc2de609f30ef9830ac16561e8b24d885b1415be0baf058982814ce425dd98b5296522dbb308010b1e9d9645ce60d59046c87d64175e16bd05029f16413020af30b7985c2c3c960a9b05c4828e42b620cfd056f823bc3f4616a50466833344f7663a905cf50b66100209490b1e9b16492b21f1f064f87e3c116e0a970b0f877246aaa25d5054585a2c3d163cb30ed782a7c2de609f30ef9828143c961dab04b58226c1536164b0af9830e4c65209811cd483364154215b10b5e87dbc3dfa16a5040690ca4a99149598400825243de21dc91de682a2c2de6170b0f259c962ecb308010bf58286c2de6080b0b858792c3fe6725985c4830e4136242598fac82602f8b309b117178bae2d8b309610fb08f882e8b31e53066985d5c3cee29b914f28c5a2d0b3163d0f299f1c4ea321f4306618334c2eae08d706bb8573c147e1eff069e82d4c3ea6171f0f7893a642cc21ee12b5882afc15e61ef305f985bcc13e617f30b8582cac10560d890ad8857bc3c0a15ff0b52926c4711a59490f3753a6610020c950bc48ef342e161f0b04458322c2de609f30ef985fcc17960d2b0f358316c1ad6179b0f4d82d2c2f5629b91810830e4147209950466835643eb215ff1c46879bcc99209810af7878142dc609b10ae085a942d8a0a2d0b168d03c3d3a080d051e82afcc7522fbaba8cd6064883254193d589c464f45208b7054b999a2e233166104b087d843dc256b1057987bcc2be60bf30b79827cc3be617f30b8582aac2c360a9b0595833ac2cb6082b3a0c822dc152e4388ba0cc7bc4b711541984cb85adcccd144198b0882f9cccd15819840082524192a616904b087d84e9d21ef13af4824441a2215c919b982814162e0d5905f2825e42b961dcb04f9877cc2f96172b17e5926c413321e04baf4c25243ca656b1057987bcc2be60bf30ff985bcc13e61df30bf98202c2e160aab0b0d82a6c16560ceb0b2d820ac14360d890b58856c4b9d217a524d882814175d5ce98f028f314e2e23e20ba74c32542c7a0c97040f828142c0a7ab12b58876bc3c5e0af30f79857cc7b8216f304f9877cc15960aab054d8572c1196165b1e629d5a4102a274d04aa82a8c2f8633691a75835e2ead30c950f298f8842eca0955060a82b4c4fc61fc30b3c8368ac2d3642913669e8a4140a2f350ed78eb54528a25d4b334c25242c7a68290b30990a4bb520a170bcb87d5c2dae1f4905648325c3de217890b858222c191616f30ef985fcc151617eb062d87a6c16963cc5061c828e411b215d70b5e87e6419fa1f170fd185a94119a73a9b1d483334f96163a986008c74cfb531de12894576a6f4521f1f064f87e3c2c3e2f3521548b1d4fd9269a9840082bcc14960c5b04c08f31413621f891a3587c2c11160c8b105a827cc3be617f306b58326c3d360b4b3194830e2855308010b1e85e24779a170b0f858222c191620b50b79827cc3be617f305258316c1ad60c9b0f4d82d2c2f563cc5061c828e4153e632904c083364865216bd0b5287e643edd632984d8984a2865308010600858f412420cd9055085af419fa1efd0fd182034119a1e1f18e9944a63fc20b40b094c20042c7a0a01175c857041b320ad906818368c421e0822bd14c20042c7a1ef10bc485c2c191616f30bf982bcc2fd60b4b061c87d6411b220d4b214c20041292163d3fe48794ad053080104a4858f43ca6678936e49ff26174a17a50b4b8207c3de217890b858322c2de617f30579834ac2fd60b4b0b628fb3c16261f59106a5b726e2921f1f064f8325c2c3e2f3538648b1d419e264c90fb782a7c2d4a4ec93f64c5bcc2e1629451daa53b2610020949057982a2c18b609810ee4876c43f12088b0645882d43be617f30ed787a6c2f5679492a64d65243c3d64c98400856c43f12346b0b8585e6448d170c98400858f42f123bcd0b858222c191620b50b79877cc2fe61daf062d87a6c169617ab061c828e4153e79490f0f965242d4a1f6f3aa4c5e643f32654984c09152619b216bcbca4c33346d295949867a857344f7549498f99830cae29308010b1e87bc42f12170b04458322c2de61df30bf982bcc2fd60c5b0f4d82d2c18720a390fac823641ab216bd175c87e6419fa0b9904c08245c142e17970fab85b5c3e2e0b1704728f3143f4615d7046685a94679631fb1f798836acf1309610fb087b8487115b8986c48f3142d6215b11f1087814e2e14389840082524aa1209110ae48285c2f2e1f570b6b8215c192e3d5916cf87bc42db6164706538259c951215d72744c78f4d612259f0b2985c343e1a0983060182df2951315d70b52932243e2e17eb0ad885bcc2e160d88a644c5a943e2e15b106c485c2c3e1616f304f98272c11d60c5b051592c24d612170d0fda821b41aba0c3d17dd82c5cf6131f2306ac8c67ad61321350f1e52c26192a163d0f2982c4c1a2616bd056987e6419c60b6505c255426100209490f298260415e6) (ReplayFast.packedGroup 6 0x6fd50b798792c15365fd59219830e2dfab0d4904a9834ac11d66dd50bdb9ef56fbaa38ef0b6d82eec1a4e08e71db08d6ac18797dd58b098364c603d6dd58b3a98d529bab163d0b5e85fac2de61e4b04d5876ac12d615eb044d82a6c17360a393b6a97b563b6e59e518e982bdaedab0ccd0fd190554141946d58b1e8907cb4aa1db7346a85af42fd6081b0b79877cc185609ab0ed5825ac1536165b066685e8c675e1fa2b46ac30042c0643550b79821ac14d608eb063a98d542f6e36ab0666891bc19aa088d36308bca41aba1e9116f789ee2c6ab70c50fd650d562c7a1e4b04d5876ac12d615eb044d82a6c17365e55061c828e41a061f0306d18203482ab3f2f278a8853abcab1e530fff959542bea2f54ab2ac91bc2f460a050691824dab4ab0af7352ac352444e635b33832879242c9216db05dd8349c76c20c3d0554835a41251445585eb9ea542cc228550edb82bdc18021e3d2bd29f6542daa0ca5184085b6c15b60ca7358487c342e1a439525cac35d416ea0b7d0eda82d02872b60650bdb5f6561a92163d04a99c1942db60bbb06938239c76c23081061e87a74bd2a16bd0b0198b146b5617b6af4ac5fac2de609ab04b58f1aaad2b0c950f2a9745479897a958b1e82e242e161f0b04458322c2de609f30ef985fcc2fd60c5b06b5877ac1936179b0f4d82d2c2d7a3cc5061c828e41a060da31f978b1ac185a4f15900d85b8aee2b163d049e85df4c5ca17b70b0c832546d5669e5268a87954798a72a52e8ac316c7e322c1aa68ac2bdccbca16613b0a876dc3dc228550f5298694d94a16db06b58c20413e60a050b4d89da4126d76158f1e95e94dbca0bd7210a85b545b3e16db065382df4d6123e4ca10ac3254d94a096b06b582dac2de609f30ef98292c1a561f0b04a585a6c3d962c1b15a782e5497ca3eab383285b6c6102768516b982b642f860ab9053c8368a97cb0b990eec8b5cc198a2d9f0f9b85b6ce7896de58f1e87a946fde6ca135d059796fcca0b8936b282f5ab3cb516506005a7963c7a0b350b9a876dcb74a0b7d06ba9db94121a1e43057b5db961a920c470b2387d6c2db615bb06938ed84e5cb0c3d042e8b4e2c5cb163d0f1e826b4b8ca7a6531b287bf42e6a0afd051c876dc12960b4b2dd2827cc2fe60b7d0515835ac19160d85061682e24166e1e9d05eb82bdc154a3b6112b285b6c1926259eb1b2df99417120bd7057b9b5963d4a6ca506b5827cc12960a390fcc82e64166e1637047290592a2cb0be1040882d0282cb0b9117945f9962c7a1f0b0645827cc2fe60d6b05a58b26414597a658b1e833a414320bd7160d8d1ac3e161efd0b7e94f02b8cb16610b0c99294128a65a5057b95e94c0ca1ea52032921962db6706586538259c9d116065a7a282f5a80cb0d271db0830f43d3a0d5d2dd293f12af4b16471ad985b6c2daa3080add2c352412a61f27065387d6c2db61e2705dd8239c76c20c3d3ad2c2174758955a59770824a2cb4b1db70f708a1542e6a72a52d5285b6c15ee61a58f529b2947ac2176b0fb185fcc123646a516b98d29a8d4b0b990be1827f2b54b30812c9285f0c5ae572a59e6282bdc18b61ea50b79825acd94b082d051687a743ec62c50b252c32543e6e6b2504b987954798a0af7062d8296c194a16f304f985c2c19d6085b160d87c4cc78a1fad043a876dad64b0c9520e285b548c4a1db7142a85cd45ae60b990be1964942db62901059b8338cf381592586938ed84187a1e9d06ae820b412d60d6b0b79827cc11d6169b05d685bd43f4546258b1e82bdc6b6673c50b6d8349c11ce3b61061e87a741aba4fc50f9387d6c2cce48250b79825ac185a0afd04165209612a608eb0fcd85eb42c261f130629826cc92914fc58f1e82df4d6122a0b0b8682cd43f6a082d316082eb2e78b0ca704b394b12c78b0c0106a4878f444e635b318e9879242c921ff1060482d042f620a2104948a82c17762ae505be50716610216db056d85aec2c8e0ca704b39cb143b6e285504528a3e459f6363eb962c2bdca58b0ca5274458b16192a16d505028b5cc126e2bc12c6285bcc2e1650c50f2a8b06ab18b08eb3462c25d45fde70c58b0988bbaa18b09ab04b5857ac15360da30fe1889aa9e8b080104a4832542c7a68590f2a87a54172a16e905749d164aa0a0c310518858c43c6209310bf3820dc136e09770fbb87cdcae0a16610f70876dc2b9a73852e2285b6c1a4e2d9f061e828141aba093724d882cac115609f3040587fac15d616bd058985eb2b88b163d0b238329c12ce7f850b5e82364198a08ab040582bac779e0af70fda90116d612170cbfc2c5fac3fd616f304f9830ac16563ecf057b877649d122bab0b5282cdae70b1e3d0bbe9da1461024a850b6d85fac3fd6164706538259c2de609f305be825ac16562a0b0b6282cd415ee161305169ac243ec60852bb42c28145ae6093705cc8356493622aa91f5552a162c7a1e3d184085b6c2c8e0ca704b382df454160b353842833141a5616f30f25825acea0a3eaab842c3564126e2fbb051e87a74d9720b37057b85a949d1157058b1e895cc171208d90b8587c2c191616f304f985fcc2fd60d6b05a585af49d620a38ba82c5bf4145955058400825242c7a62390b088784412220d110ae482f9c142e17970fab85b5c2c020c970f789d9e44d9a70f92efc82e242e161f0b04458322c2de609f30ef985fcc17960d2b0f358316c1ad61e9b05a585eac89720a3906ac823642bae0b170b5e87e6419fa1efd0b7e87c5c3c0a1fa3051685a942d8a08cd1a079cbe4c752080d042b577e62c7a1e530ad88d7343e2e0d59046c82c5c2d7a7cf90b7982f2c1a560c5b0f0285b141a2615d7056985a94178672f9257c823347ab2173512ac52be6c75252f8b97cd6524a5f308570b9a833344ab17cf98b1e8792c15360a390aeb833f42d4a1fa304668333410ae63a92ca45c3e63ca617eb0ff58206c183616f304f9877cc2fe6170b04258792c15960a9b059587a2c2cb6082b05c4830e4147215b106ac8575c3e2e1e05058b85a942d8a))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x15f3040d9f072c23b0d4905dd85fec12520b1504a8827e2ec3b166705b387d6c3bb6175b0add826ec5dbd4a1db7e682c545655521d84038781c160a0a44be0ec58f4ad626c1d861c8f45ce83b0801061c8bae484b1441d859196f02f03b09530add87eec3eb61ddb0b3382b9c8aa20c52bff6c3254124a57ed1f5553fb6408232592a7655fb63ca61e4b06a585bcc3be60d2b0f4d8e8ac158953ed86798b0043fde1767047382b9c3eb616db0eed832ec15b61fbb2cf6debb43c9169ed8b7982594545571ed8f0292ab2a3db163d054d87a6c2de61df3057985fac1a9627730b5e8236418717aed951f83522b5db0d49120b8b8fa95db2041192c893aaa5db08011f8f899cc59160ad8ae76d4cd42db616bb04b3942d2a9db08010b1e82c642e32322aac76c346416321fd8a476c200412ea08830fa687c8414a17f6d84a9859ec3cf61f5b066d85a1c3c4e1f670bea894243fb96b6d86c98e3ba96db080104a4858f43ca60a810b40828c42c621e31049887b24106e09b70f0082c042e920cc93d36856cc3b6617a3054d88e7c2de62f5f0435829ac16062004a336c7ba43d117a6d9f25858f415361e9b0b79877cc14160d2b0535823ac2fd60d5b04458352c17561eeb0b5e8580c3c464aad0f9b9aab417ae79ad37c6964b412a609ad057b8364c71de16db06938239c18660c950fff85f34173a16ed0fee835743f661e95060a942c43d120ae105285e6b6192a16610f4487a54c0220d5d389685edc15ee0d931c7785b6c12f66fcd361a824543c120ad104745aab63e1252aca556c32543fca16c4a956c7cdcc25a0b37205685984b25a0af706c98e3bc2db60a39061c85d64133209370b1b87854180a2b2aa056c78f412a6592d0b0492784d9421649061982df419760abb0b5d87d6c19b616db0add8771c3dce0d2706a482e743fba0add0494821c4a4627c60ac96dc4b42f6d692d8b5d8591cd969712d85ae825d418d9612d84a982bdc845a29012f0685b6c177608e704f39f134186616490572826ec3bb60b6705ce94882845b166122e685edcfb9a1db70b3a859c43fc60c6d0ffa83574166a5bcd052487fc4df9a16db3fe6c7b1c178e43ccb7e6c352412a60bbb06938239c125229790fee56f3619760abb0fad8336c2d8e1dc721e6c2f342d597dcdae06967942fc609430bad8594ccb9b1f5b0b335173618020d490b048364c4dbe34df1c77829242db61fb1063882eec12f6092905a08245415ba16a1047456b36192a163d049e85df4100a0af70f2997934da9a0b370fcc91fd42de60a4b06958316c969a2c4127a683614145609f30b4d91d342f467d4d127153d363ec63d612ba6c5b6c139a5334a3a6c252c2d363eab102082b62969b0c951c2082d942d36344b3c265f536192a684d0f295b5363c7a09531217859c43c920cbb04dd87d6c3bb61f270bb382d9c16fa0c9322a890f02bc9b0c9504ca85e54798a0c5b052d85bcc13e60c2b05959e134166e444d0b62978343e6d7c4d86a487fc4181209293318833942eaa2be4a226c584c485d784d8b1e97e342d09684d854a87f9415a63841047185a6c68960984afc6c5bf413096f8da9c682f5c703e7b8cabc6cb5cc140a3d95049b5ee36762a78f50ae6876dc50aa4c8ca9c6c3254703e6c8d230696834164a0925057b82cdc3e6e29010b6d8239cdd1a160338fa85bcc11d64bf50b098364c503d6e8d8b1e8794c12a616bd0bf58206c2de61df3054d8596c2f460b230569828cc1866169312175b2362efa470ca646c325417ae788d244683154ad29788d864a8262410aa0b88a446c5c2c11160c8b0b79877cc2fe617eb0f4d85eac53fd770d86a49d69412a5670db3189dcc28e1b0c95268682334f1ea1725049282f5c3e6e0af70666876dcb81a6a54a686c32548c1a09cd3c7a85c94164a092505eb82cdc3e6e0af7330697832821b1f5b068382892bc1b1e3d0b38890bc3c9209932850598362cc26a0ca306c325418aa5a0d84e69e3d2d41b0c95220682c94166e09cd06ce87f8c6cc15c0d8f1e967942bb6205f0eed8264c75a5440d8b1e9e3d49fea1fa3047e833f4147216cd0ba5876dc10161fab050653fd63d361df306a582eacf5e947f58b1e830ac15362b1506c252fd61a9238ef1a6f89b7c2db616490f2482eec1a4e295f0bdb825d4779e0bad0f9b835743fe227deb8faca5bc83ea1db6b0facd37cfde941f5854d95952fdeb0c0106a48e3bc4dbe16db0b24879241776313ebd7ac58f42cc20a390f4c87bf43f320b99050682cdc2c6e1db70b3887f8c11ca59e515bc87912f1eb41353ada85864a66a16db056d85aec2c8e0ca704b3858f4d4ea75750b5e85fac2de6170b120f82f5c17121661142a876dc15ee7d758f1e9ac24ecea47a10f865d5d63c7a177d05be82bdc2d4a1ea5059b82f5c3f326e750edb9d9d42cc22f5905c45b9d650aa2f591d975d9d618022a0b3584856d42e1a5a758bba82d02d4eb7275057b529d6156a2a0ab93ac58f4df6a65350edb942d42cc20ccd343a85af42fd616f304d5876ac196a0a0cb43ac5df47ac21f630ff182cdc3f320d853b18828e2df6b163d05eb976d41712170b064585bcc2fe617eb05a585af41472177d0fcc8da847ac15db58b308a154e0ca1db6badac580c2c321e3d229a94cd42db60adb0b5d8591c194e096705be9f2d4ed6a1db7129782bdaed6b09b5057b82f8cd6120ca5042987c343e6e16130b3082364545a3feebe5adbcd4c96a0af6b65ad67943c9216490438914c2c96b65350edb9bf542de61e4b054d902d4a16b1e4904388b45a816b163d0b3083334bfa96f3585eb96cd450aa0b890b8585bccdfaa0af6ad9ac76dc15ee0be3399adac242ca5533586a48254c17760d2704738ed84187a0b9d0bce95692ca6b59e5352a514d6798a5695057b8296c3d4a09f30595833acf86941358b1e9dc542c3244553a1a8f31415ee0a5b0b2d87a9413e61df30595833ac103616bd0b019f0d6d86a68c50bdb5b0d61a927bd504a95d0d62c7a46d50b308907c9baa16032f6a8333415ee) (ReplayFast.packedGroup 6 0xa9b0fd18770ce58570a3b1d48d6cc90ca3080a051c582c3c16090b0b79877cc101617eb06a58366c5f657b238f4c9cb0ab6473373050282c5c7b2a465ca991c824410ba0a3d0f138249c164e17270fad8336c13b61ddb047d85bec16760b870edc85f4473fe17d4a091dc88c2c797e23859d8e2a413b6085d1f945d88e2c7a7bc30bbe91574122e60230fb69f08ce4470cfd051c9888e3c962f9706a55f08e3f461e9b0ef98352c2c320a390fcc8273417221f17381185a942bad7023948487f8c2bad60238b1e9df0c3f4625590f4d87bf461b177c38b1e823f419fa3a1905065ef0e8186091722e1828742bad73c38b1e9f70c12060d0319a85f70e2c7a17a3169b87a6c181a1df30f81892a28b87163d30619db0c124617a3054d87a6c2de61df305358352c18721f0305a65db0e2c7a16bd0bf585bcc15361fa30ee185864f18572c384e682e4410f20afb0b7d87d6c19b615bb0bb38249cc9870a3d2261ddc34187978c384e682e441b3a0a3d0f138ab5c124d60c386798575a8187163d065182ce480866a430faa877542ee62c010fb38339c19b609db05fd87e9c19f6093928a182a6c3d3616f30ef985fac1a9616bd232e830e42c060b1704ac8d912a287163d0fd185e8c9dba1fc30b118c5642d7a0b170bf585be42de609591c5c5a90e2c7a1e5325419310cc4871fa30bd193b743f860bb311455310e2c7a0a9b0f4d85bcc3be60a6b0bf58352c2d7a0c392821c7c0c1a060b4ca021c58f43eda7383054d87a6c2de61df30bf58352c175616bd061c87c0c181973838b1e8794c3f4617a3276e87f0c6c1e31590b5e82b4c2fd61feb060d8575c2b6616f304f985fcc2e3a1fed0f258592c1656082b0ff38295c18720a39056c826643de271eca541d3c0cf9061e970fab85b5cd6057c83a0019c0f48906593d0fd185e8c3f866882a241c218c11be09ff3f015a20ec4064e3d276e82694132e0a4f0f4f8257c3ebe42fca781c58f43ca61e57043b8317c1afe593d2e815ac0e1292163d0f299f80c2b920ad72a819740e3f4617a3276e87f0c436d55038b1e82a6c3d3616f30ef9829ac2fd60d4b0b5e830e41a06759cbf01c7ffc8006703d2b01833fcb4055603ad0187b5c3f9e093f217e5680eb27a1fa30bd187f0cd80662038b1e8794c3ffe0a5f30015b00e2c7a1e5332018265cc00564038b1e8794c900642fd05279800a9007163d0f2987a7cc0074edd10db5000e18020d49064a858f43ca60c31069882cc42e6216b7047b964f43f4617a3276e87f0c62b238330b5e834dc2fd6081b0b79877cc3c960aab0f458596c18720a393a9e82b4c12b20999045c822dc2f6617370f928785412aa17c506748c5a41a0e17d70fad832ec149142fd8b1e8794c2c32703d3c9e8318c3cc608d3219e82fbcbf7a0c39051c83664139a7f7d0b5282ffafefb08013c3e87e8c3b8608b93e3e8260415e61ef30af985bcc13e61df30b8582aac13561dab058587a2c2cb60bff333e83034141a0cb52f3e87c3c4ed208751246821fc6d567a7d3386579f674f63bcd1c16826b474d60bf0b33ed56f49d7a1f0ebd3ec932c18015a7d84a4832541a9a27691e2b8294414d20954be3ec20041542607d0b79826ac3b561ff5223ec5f341969787d840082a6c2de60af30435829ace9b9607d8435829ac111a6d5cafdec792c1a960b4b0ba585bcc3be617f3040582bcc15161e9b064587eac3f461dc305ff85a94d37a1f0f3adec2734ab7b1fe306ce859c4f37b2e6105da8ed62d37b080118b493af4181a0a0d0fc485e2413820ca104c053af61a9209530676821fc3fc60d9d245e8227c1b260c530b338799c12ce1f5b066d85b6c2b7617670f738349c3fba0add066e9a0c4125148bd8f1e8254c128a09cd299a8b984147a16db0f5e8789c100e1e07242e8e3bc3eb60b050bfe82a4c2ece214b052250cf6192a099904b2828e4ec621e84ba9ec200418720a390fac8ba52f27b713d2c9ec58f415367b5d16d45c4f62f460923271e584f619da0adf0fcf9adb4dc7b16db299a538f61002163d0b5e85fac3fd6081b050d85bcc13e61df304058792c2cd60c6b0ff9830e41472088d06cc9b5741301443db41e82a7c3e4a1feeb41ec32942d4a1f6eb81ec200412921e530b18878c4139217770580967742fd61feb040d8f6542de609f30ef98792c1536164b05958596c18721fa30bd193b743f860ad91620856cc955959dd8b1e85af49dba0a9b0b79821ac14d6088d363057b76588209b325b653b762c7a1e530fd185e8c3f860d030f118d792d5bb1e3d067682ffc10fe6b6d242e8364c87821e83266ec7f8c5a5574dd84c087c8415422bf8a26ec2524192a163d0f2985af43c460d03061c8792c1a9616f30ef98316c2d560ad306d282e9412a97b5d840082a6c3d3616f30ef982bcc1a960c39051c833645d296d5d840087c8415420d4caaaec352c5d722868a2aec5f0c17322288acaec7e8c2f4617c315e05c576100217eb050d85bcc10161e4b0ed587fccecbb0c3906068a77c5669465d8b1e8af042d7a17a30bac9c2c2e4bb0a533e2e8594ac4bb0a53212edd1742ca57c5d8f1e8254c15261e9331585d1763c7a095305f18578cf0bb0b7d0649830cad0bb15e31654521763c7a0ca704b38294c2ca61e93112057e76152615e3061953e7615361e9b0b79877cc2fd60d4b3ce856e7612920c950bf58206c2de61df3055587a2c62d239d8b6cec573413bd4d9d99348f552eb3b080104a4824441622174cbccec3254c33a08050bc793fb43c2a1e8eb0cec2004192a163d068c82c643e3208053ff655a76192a08050f7085e8c73ee4c9cb54ec26443f714a9d864a8295462d229e50bd150a763d620980be4ec2c8cb50217a3264ec7a6cda3a51ecaa4ec254c2f3a0a3d0f138249c3eb60cdb0bb387b9c186609e50af197c76a4423d60b78ecc32c12a54f1d864a8792c1a960b4b0b79877cc2fe60bcb069585aac19164aad04aa87a243e0a1e04b68ecdae4e8394d1d8466821741b22398b3fc85147615161e8b0b79877cc3c96)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9530fa185b0c13861fd30fab825dc13fe720b3085c5814140a16af04b78f654cc162e552d0585c3acc1724c51e62915748cb95a0baa0585b6c15b6692cb905c32542e4a0b25049285c3c3bde1f1f148085b6ca81708c719f55902e1802388b3c05c7f44b0171fa105a05a02e1a921dbb0fa3824a410ba08a90bc65ffce64de7eb317508291a9fe70d49061e835a4781567f38bf58316c6e2d7bf38bbf92fccd7e716db29f952fce2c4a3fdf371854fce11ce51f2b1f9d4ecccd662c010bb38239c3eb616db06238329c856545f386868311c2c8e1f5b0b6d85d9ca3e72c012459587ce3ca67d73111c5fbce3df217550efc5bbce6e2e39f6a779c78f4194e096712cf9ac2413262e350b295abce1a920953044e8327412ae0c77066782f7c12fe0b7f048785b343d4a0bdd0f13995cc1a4d68f38600835243c820941069882cc410520b77067b85f5c2d9a1ea51139829228ee70a3d042e8f05ab6e71dfb05fd87d6c19b61e270edd87d9cc9857d738b1e85e8c3f461e2311aa5d5ce2c1666e32051595ce3eb616db0bad967948f6569739e598772292e717eb040d8286c2de61df3040585c2c3d161ff33b695d9ce191e0b1d0adf599ce3c7a095305f18578c6dc96a73a3d985b6c11ce74730b338359c3eb609db0f938791c856574738400830043ffe165305299f1741b261f27058f87d6c15e20c4704c085c342e8264b2a7d9c352417760d273972828f28f67164738325eece1b3a0ab5051e87c34688a0d26a9d9c5b34b74a48b3335985b6c2c8e42b2a6d9d5acc3f1175b384a98594c14a615e3197c5e6ce1a920953066e82b74186609290af18c7aa83670bb504565face1b3a0ab504565bace12a61f7305b9830caad67344b0f8559ace15b62ad90b6d82eec11ce770d1db05cace156a3e0b1db758ace154a59eca159c30043c7a1f0d0b8685ad43d6a5a7505be592ce16ea0b40a259d67942d9a0adb0b6d922ce17760d2704739130c76c140b386ac82712fe671ee10b218e56445654f338f298590c45661dab10f58b4daf667095306938239c55154b33bed483002e6670c950f298255477b225a8be99dbc7441115d33850c9b4ce63a66534a699c86843fb97533ab589a4cc18716533865287a94152e7c1d040b5a4cee8660a38a499c7de412f22bc105cc858e282670a0f0b878223c191e09f70beb85864d4656633840085c84be625a38ad19c5e6484b16a338ae69618a946715cd38515c8ce1002163d0fa892cc4f2a252ed0b60824f418b17433840085e243f1208a10f6082602b06708012c76858f2906732a90b855c0ce192a1ea50b52832943dee0d8f0bc782014107257d38f258d2ac129547d3865d87eecb3a55bd38f1d834ec3eb616db0add85aecf7c543d38fad85b6c13b6175b0b5d82cec5f1555d38b338314acba71f5b0b6d85d6c93a559d38b0e9ef8ad3a736390f1d5274e2d7640b0b8e9d7b4c2d5d51d386a48254c10ca0c650bea57b4e3df6611d0b729aa72eda717890fc499b4e10020949055887ac448316ad3858a8254415ba08e90bb682a4cfed97cd385498337412d96cd38400825242de228e8aa69d97341a0d64d38400832542c7a09253ea99154c2de61e4b054d85e8c4ed209230b5e87fac143609f304058592c3fe6277305068303414ea535384c082b642b820838bea9db54c4ee67552b6a9d6a041786240ebaa9c2004141a287706065154e2c7a0a6b0bf59024c2d794953b011858f4e786715d0b5e5054e10020949064a87ffc3e0208810640858443c220911068882c442b920be7050b87a5c2f2e1e5706ab87d5c2dae0d01040292e4ac8a70d4905c885f4412a20c8d049485b9410ba0da9051e824b41b195f93866e85c5415261672bbc9c34ac165616f304f982a6c3fd60a5b178b52e4eaec616612bf185864a7c60c950b1e97c4c3ce609950bca8f3142bae0c5b052d8596c2de609f30ef982b2c2b96166b040d85af4c1266a9319b98281419720b170eec825e2d52722810b6d82b6c2d76164706539524c3d4a1fe70f709f5d410ad549386a49c28c10ae1ee1238987f9c3c7628fb33189acc2c1273d592049c248c18ea0b4caf89dac4c3baa2c0104e6858f45c966512a389c7b843fce3d47147c5ac4e139a6e133e8987b843fce511333865f44e10ae15d71ad99c1942db6511316cf5944e162e69130b5e99f8c2fd569138bac8348c691617a2a889c281466e60b172ff192bb4d4216e138b1e8794c2daa4c130b5e85fac103616f30ef982a6c2cb61fa30bd18770c5dd65fe3159b8245a98271e3d0b019b38c3fce1ee1042b88a042db60ca705be826d4788a1fb5049189b62bfc70c950fb2939e43f86374aabf1c5df497c567e38b7982a6c42817be3ad7687922b7c71ea5352a5af8ecc624330a5f1c5864dbc653e38aeb834742e3a08570f7087f9adbc744e304e69478c3f46169b04f985b2ce3c6337330619eb8ae3c70b990b5c5478e192a1e730bca8f314f5c60c5b19b985bcc15961eb8b371c5bcc18b63cc4bd71c78f4450216db0b238329c16fa4ce33a7187b843fce6ce38f528575a99c754e33a71d29d410ad54e38f7099c343fcd44e38be18245c66e609cd05c8820c43c760b3b0fad8276c2ece0b2716008b2e414795763864a9d98c2c4a0c550b4a83654164a17250f8b8575c3fce0cf3050c85c74f2c6656312878245acac717c305cc8c0aaf2c709cd3f318cdcc140a0b171eca8d9645782282abf31d4cd47ff26e638b6d82b6cf4f976638b1e96e8c3ce63cc50aeb8316c14b6165b0b79827cc3be61e4b0ed5859ac10360c39051c87a642c326863282185af2b0c70d1d38515a18e2c7a0b990f7e87e64122e33730f8b823942d4a09cd05c894c8c3eda0d1d05068215ab7477623042b858647ab271a322ae8cdcc183a60c3209187e8c3d361df306a5828e43f321f170aeb85a94e14571a38b1e96c8cc18646a30f258352c2de61df30bf587a6c672e16bca351c58f418720a390f4c8575c1a3a70a3046a85a94194a1f17064b8266411b209170b5e85fac2de6) (ReplayFast.packedGroup 6 0x163ca11dc58f4d07609b7066689fdce87727733ea987fcc73ee080b049189152d0776f9b041b9c36ae077779b302d540eecbb60837055b826dce1b6779b382d53f6e2c7a1f2313508a23ceaa63c8b1e6256f6e2e3a081d3c0d52f6e2cce09670fad85b6c2eb60d273d3e91dcadbb70c39051c8a8842eb26a9ab2edc58f498b63cc5062d8596c2de61df30ed5857cc10360ccd06069d54c4eed4edb985088aa47ac156db84a482bcc3de616f304f98342c3c960b0b061c828e454420d590bac82fc4f1820b4905d85536e10622cb930155136e3c4e0b270fad8276c16765f1ab86dc200412920a310b18878c4126209770fbb87804160217493c7a51d6ea3a64b5b0b438f404f4f94b5ba8e985a1c130e43d306c350d6e1b3a0a3d0f138249c1a4e0b270fad8336c2db609db0bad856ec3e8e16bb059d9e9f4131a178d2ce985ed41b2216d52b8d87f42ccb70c010f1e858d4126a0d350ede826341b1a08ad05c888aa2f8b74a4b0f0787fb4191d4c5b86669254ae8b708010bf58286c2de6080b0f2587fcc7f51485b8b2d89d12e0b70af70b8e82f5ac0b7624b27cd9be6c2c3a0bd6b7cdda06c4ee54f9b8b0e87fdaef371f09314d85a5c196e084f0b4f8797c2ebe0b9f056f87fb43f3e0ccd2ecdc21d43dc24d9b864a858f4181a1dab05d585eac3f5616f30ef985fcc10160af30bf587a6c1916174b3a99830e43caa17a330118f6caf5370a051a6a82ebad53708010b1e8366417323980b14ddb26c1a9e0c2f0ff6885ead937749b050e857fae937789b056b9054c89370ccd042b5e26ed136589b850e82ffad1370a1d210d85e7c117e16bf05db8277ca2555f1b8fe8820c43d220d912b8dc300446f60d48a38dc30041a921e910be087704b4366d1b041e82b7419ba751b04945b46e3c4e319904935d46e12a67e1b0fad8251c2ece0c8d06198363413ca0cc706d48276c14f57e1b84a9821ec2e8e63cb06d482d1c13ca09db0673830cab43715bb0bdd87d6c13b6174705a38baa28437641b06b08238415ee0b3f04009a06c1301641b859f82fb4f0374a4b053f5606ed5d673eab40dc2bcc2be61ff30b79877cc10160a9b0b2d8286c199a6ef2bbf5c78543f8957eb84a987e741566098cbdf5c23ec3bf6424ab5f5ded2c18014beb8aec87f12e7d70949064a858f450d220b50ef987a2c2d561e9b18b485e243f120cf136698772415e61ff30b9485bcc101609550f258286c18720a390bac879e47cd546eb8eea8b004d3a617d0b575c3254c8560b950b7496e744ba942ebb47583252f9d71e3b069d87d6c2db6175b0f938591cfae944eb85458222c1a96578ab475c7954798a0c5b0b2d85bcc3be6170b0f25857ccea654f6ba5999b8f415b5576b868e90112ced76b09215951dae167609db05938d0ead6d7532b19f552dae1b3a0a3d0f138349c3eb616db0bad87c9c2c8e4b333959555ae3c7a095325358258c16c6416b190b9c5ae3cce516b866d8771cfd65416b8b52832942fde0c9f0f5885e648a3a31691a35519ae9666175b0fad8571cfd654a6b8600878f4a7e666b32dd296dcc2db61e072d558226419320a990b4c976ac1b3a0ab5051e8789c124e0b270fad8336c13b615bb04a387d1c167671ab29d5914acaa56098f0646908ac1a9153ab845887ac443b21fe305c7576ae19aa16d50b0285a3c1b323cb318b48d1ac11621eb1062282e3ae357094906a48d67cff22168f06c88366412523cb305d48c5a43b920cb11a3556aae96666b0931f952aae2e760bc72955db2ac1b3a7d2b045687f8c16e16cab86c88914299570d4304865d2ae3c7a09530b3e85b0c13860b770b5f8cfac183a0ab506ce85d1c3e8e1f5b066d85d6c12760a4725999902c1a197b2b8600835241a621f31067b9f4aaa6571f473195cc8841479432b8502898aafa570d9d060e82ad4195a3a991db0554ae416a31d5122c514ae2fd6081b0b79877cc2e161e8b122c544ae3c7a095306ce918ac12c60b6304df83074147a29693f59518ae145e15bf2d15c3074916666b30b6d92ccc2c8e728aa115c3634448a08d135e55b0ae3fc61644a615c36443ba1742b85c88288aa8570b430429590ae10020949105a85e243f120cf10f60832c4d2e5602b86a4828f440b21e27059387d6c13b615bb059d91f2e3fa208310b288fda2d7970929058a82be2e7970add1fb485f42c797085d064688912fb97080104a483254b9961f890bc485ac4705a6acb34d4826047c4216f30ff9831a43c960aab054d8202c12aa0a39050d822e43eca0b99226e8368ad597080104a4822843ee20c390ee48cf943c955ccb8400858f42e160c8b0b7985fcc15e617eb05a58260414720c3905cc91522c1970ccd128f5032e10021eb90b6082ae2de970c0d0b26831d4511d574b86a48254c3fda3daabda5c284416823d01041d52d2ef452451d18b454d2e1a92594b0f1d824ec3eb60cdb0efd85bec3b720d550b728a52c15f1594b86a485f4412a209290b72876e415f616fb04fd857ec3eb60cdb04ed8776c128e0927053d82b1cc8a54a4b8666821d44fee0c0cb125c333482a5424b849c82be2f8970aa535f18b0042ece0ae70fad8776c19761fbb31595612e17ca40b2b425c58f415e61ff30b798202c3c960a1b051c830e43f323d16bbc5d9accf4f9578b98b49d4cacf1766b3259951e2e13aa2c01147c8592449f61766b9c5c352412a60bbb06938d504113a0c9d05ee5362e99163feb13158a32c6ef5458b8400835643fb2319f06608d602e3170c010f1e87c34972a170cbf45c588c13f15e8b9f058cfaadd1716d5278553a2e2c7a0af30ff985bcc10161e4b054d8286c5ba60a38b945c3674147a1e270fad87c9ce5655c8b972a9342ad917656322455322e4c56246b1cfd8e2a2c9170a0513dd5122eb116096137855622e2c7a6563378595ac43ec21ff31b168202c2eb22454b785d64f442814f0bb3858777c187e430ab385dd42c8e170d4904a990c2c113a0a3d069385b6c8f66177ea185d4fccb74a16db0b239caca9a173d9533055d42e3c7a))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9cd33599362ab22f0801054587a2c2de61df30f25876ac2be65e1794ef9832c13014e1786c99b9ecd6d95617850e9e85acc2f09cd05c89536af42f09cd2d0bc3674c0556a1786ac8f1f2942f16610f7087c3c3d4a171d33865f05e1a920d3b05dd8261cc23a092904a882c54fe6215d0ac0bc32542c7a1e530fff9b99c3e8608c306618334c2eae08d70f3b835dc2b9e0d5f0f3f87bfc1a7a173d0fbf85864100a78e732f389dcc15e616f3054d83334174565e7864a98b9c18aa29b9054d87a6c2de61df305798292c1a960bab064a833344ab20925306594d4c10017ae7a233828e2b5cf0a9b0f4d85bcc3be60af3227558b9e10020ccd05d182a6c3d3616f30ef982bcc1a960bab3b2e5e39e192a0c7933b38265418aa0ccd05d182a6c3d3616f30ef98f4341a960bab14ef59d9e53720a9b0f4d85bcc3be60af306a582eac4ee615ff26b382c3c762a3018a6b3c32542e3a1ea506669a59c164a75bd0af75a59e53be2868a4b3c325482ce28690b4a8f43282cf0c9506cc8ca2481956e678fff9069c1aae0a77052f8dea4f0cd7a678b1e85d6416b216bd354d8b0e42fd56267848e859c4bc1a1fe3121787924176a0d932de65919e3e823c00a233d68cc18717867864a9f7ec18aa0ccd2f535c19e17821e44a833c5d9c15ce1f5b0eed85a1c3f7649a70bea5de9e1b522fd50bb359e9e8a56552aa3d3c78ec16761f5b04ed85d9c1b0e53a7b75985f52c74f1fff065285a94163e09ef26d3d1474d096316932d3d25ccf83a0b4b0bf98322ceda549a786a487fa43bd20928b0d3c28cc15a541a78b0c82734c54d5ea793fb988ec990d4ea786a487c242e3a66311a2b8a3e4450254b10b6d825a415b648b0b153c30041a920c952703858943f2a0c5531259149c3c820941069882cc42e620829061482ddc19ee0c9504a985c94124a16f70beb822dc19e6171d0524832ec2d7609bb0fad85b6c3bb60d070bb38ed8416ce42210fce886944dbd4527a413826941b2e0ab70b278367c944e16610b6f833ccf44e175b0fad85a1ca3a60a052c1385ebaf44f0c953d3e85c94101d4a278b6f833ccc84e51d306c38276c16761fd10fc8833344fee5886b213c28142f5e57fb2c13c33344fee65c6a413c32543c7a09532763829f42cfa1fd3066b825dc12be45c70eff833cc164a17250492877bc2e1e1f1f0b8e8a4042db64fb30fdf833344fee623b25255971e7a6e4fdaa2e3c59843bfe0c9506799471c2e4a170ea8e3c5c74f4fa0adb0b6d9292c9f661fbea763c32543c7a09532e63879f412fa0bd304eb85ffc19e642c70b928223a858f171d25ed8c85ab98f6b470eea833cc2ee608f30b9f830041a9209530bbf830cc11ce16db056d9bd1c2e221f1123755bd1e192a6747142b828bcf4f96747b59d820dc149e4d3b3c9d5ad1e1a920c9504a99051c113a0c9d04ab8333c17be083d0f1387d6c2eb659470b928243ab28f0c953d3e82c94124a177f0b8e8a9e2828f5a87064a82c94124a4c473d4385874a7e616db0b5d8259ce48e166129c35c91ec48e0a2f3df95891ea16a1e3d05de831f4a08e0b8ea623c3004148208970eeb85c741b3a16710ff18b984176a3698a823cc2143f1d60478b1e8794c3f86173906bc8572c3b9609f30ef987fac14b6171b0b5e82b4c3c260882a9c3c30042bc217e12ac38293c15be0b410b8e99acaab0f1e3d065195a1c177a0c7d051787e3c2e3a53f30b6d8369c12ce0b4305298364c94961f4eab43c300416825bdb33595ea1e5b8a0aeead43cec5417ae1ff704fb8283c102e0ccd13fb9121c2cc24c878606831d4511e1e4d2c435121e910e1f912c43d88ecde9664d2a443c3254164a0925311d82fdc191e17f7252583034f8b67d070f07831d419ba0add06c993f6cf03a650714969acecae957d0786069f16c18ea0c3d27ed8a4b489b5650786a48789c164e1f5b04ed856ec16765107a615824a2c20f0c010f508268414495e07860082e8450914e07b125830041a9247fb25fd830c41a620b310b5b9881c19e616f6b103c3254980e0b910f1b87fe4fbf54c07a2039501ae80f1ea505245501e192a080532ed5101e192a166137fd820c41a7616db0b5d9ffec100a703abffdc31243dc217d6b7fdc2fe4140a0d372bfdc9dcc199a3dc0a3fdc5f9c132e0c9504029f7ea97f70c950402977ec10ee0c5f3efddc8eccbb55dfb84a48794cfe7609a505d287e94196e0a4f0f4f8257c3ebe53bb0b3096eec3fee0c950b1e83334e7760adf265d9de6ccd6653f30b6d8259ce2ba6fbb3a3d9ddec81f61e55307d832942d4a081f04779a12cf83a413b0ba585af410160c750fd583032c1f7437b1895503ee2c7a60230b5e8248c18ea3688bbbdc30041b22085d051e82c9cda3609db0be082cec168216a10be850dee12a60d5506ce828f43c4e09270fad8336c128e15e70fa383234b4f60c333b3d87e7cc85216931c779b9ee18a616d9266e5d9ee3c7a485d054997e4c190638eead3dc78f412a608b32bf5982447ac1627b8f1e833741526096d052985a0c71dd747b86a485d9c15ce1f5b0eed8789c3f760c3d051e8217412520add0fcf821d49b356fbb8b1e82ebc722a60bb0bac85af4ef86663aadddc7c24f4fa4f9b33595ceee19e60adea9ddc3334bb7643bb8eea9acec58015dbbbd5d87fdc9f3666b329f985b6cb37679bb8f5282b7ab3770c01338683354140a2f2905d78e4543d220b41164082484103e0d59305d833846c597abb84a99de6c997644db359d980ac187a1f9d061983374bb361f9ea65dc58f4140a367305d78e4543dc2715d305d85d642d7a17c3331d582ee187229f5112c5fceef4761dd506799d4ec2cc216df269d96cec2e7e6b3aad9dc77fcda756b3b86a485d9c15ce28b90fad8776c3c761fbb23e55b4ee2ffe2c00a69dc20dce475753b857b9976aaa770ca306c69d0ac1319793b866689fdc181a0c7527ed85dbc2ffe3edaa09ddd54c2f561fab0bf98202c1916174b3a99598ee3e46210b2aae5e8eea076703b211d82adce4770ccd13fb988eee876) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5ccb34259db4af55f632f2e97942bad55f56b10fb08258415e61ef30af987fcc2de609f30ef98202c15960aab0ae587a2c1196165b050d8c5a4c15d50af93dd8263ac15f0949064a87c8c5caa0da3268e8e2a43fa2359f0fc885a3cead21fc305a48205456d27332b197d6dccea5e098f2e97c7c8c1b461dc31db75d4be1b3a0ab51db7828f4da361dc304688368c2c467ef2a897cd67c1722093b1310876e2bc5f09492e1782724136e1e770bbb876dc2b9a522f05eb83044b7c60af6a917c32542e4a0c9504029c36ab85f0c010f1e9e1dcf39e16350f1a834d42f021dbd043e9b67413be57cf065194fcc2db6164706d38243495560d42abe7c352418220d0d1e228311c2c8e1e470b6a87d6c2db609db0add85d9c1a4e3b610f5d830f43c920aa91b625e73ef89e16250b6a9333c2b9a61cea8e7d4ddc428161cfb3c597b3a839f17eb06a595b3abd9f2d9f0b6d82b6c2c8e7aceab67db0742c7966cf8bfb83294191d7acf86009536caaee602aa567d145c2edd72cf851e94b3e187a0b9d144250b3e18720a390fac82364f1814ccf864a82e7c157e48cf0b2a856fc3d4a42eb0b075233e192a714f040297d3c2c1e1ea50adf57d3e192a15bf065285a943c3e16ef228e8c5a4929e0c6f05f283564a29e56b1057987bcc2de609f30f2582aac16563eab04aa835942e0a3ab33e585253e18f2548eb8a7c59848c9d514f8adf87a94194a16a50b078787c2dde67a706ac87ac471e9464f864a820142b7e1ea5065285a942c1e1e1f26d385bbaf89f0c9534bb82014e1ee718f0b309263c173e0abf3027831bc140a09cd3359943dac09f4d8f04e699acca7e67a7d0b6d8583cb0361f3f060087c8cc21e1f2f0b0282e44eef638a90be885a8416820d9d238d5363e798a0c5b0b2d85bcc3be61e4b0af99a63e103634d4a4c7c5734c751718f864a9ec3c12e60d73374791bdc173d6e8f8f2991c3c15a60c5b052d8596c2de609f30ef98792c2b9615f3040d9123c85d6548f0ae6928ccda66292caa47c31bc140a4516a247ddc3c85d634d50b0787c8c8b161e1f04e694fccce1a16db066a8ecb45901770f8ae68d6ccdc7a7064a387d1bdc157d7b0f8f299e85c19aa0a050b029b43c19a60abf14dc96b9cc2ed6d0fb1fb82334a7ee450f2d5b831ba8a1f1f232d5b87cbca7e616db3087973b42c1d610f864a8794ca6ee0da30fe185f0c981e24c53d3382b4c18720c150f258352c2de61df305458c8ac2d563169138c82552981f163d0f2995ac412c21f61057987bcc2be61ff30b79827cc3be6080b056582aac16b61e8b0b2d8286c62d20ad30b5e9d5a4557e16030b098e3baa7ef5ab705cf58fde12921e533cfb83694174a1fa505cf82ebc125e6c8b30bb5e7ded5ee66f73b7b87c8c4d4217a330fbc2a6c3d3616f30ef985fac1a9634d4bb7bc31bc2b9a6e8ab37bdebdc8def15cd2d5b5ebde18de2e550b075abde3e126177063787cbc7b2a1f2313509982cb2ba0a9b0f4d85bcc3be609cb06a5963de8b1678370f0f523de8aba593cb87bdcddc2b7d50f7bbbd8e2a462560d55161d9bdde18020d490add824a412a217d10f4882e44168209a13df55cdde2b9a4b6aa9bbc2a6c3d3643778b79877cc15e617eb06a59d5dead6234d4aabbc21742d1a1e911c549e02c1a196977864a85c94124a0b252f3b585de2b9a6d3331d4911dabcef66770647856fc2b9a0c113df9599de139a4276a33bc794c12a6161306c985a4c3e7e0c33220e9869a84ef6c7731d49de2c2c1d6c77a23b9b4cc3c3e16ef35f98a40288ef5ab70b075e1de2c7a1e5306318298c2cc61e63049f87afc2b9a46b7064a858942daa080538db85984450216db056d8591c194e49b70f8782ffc194a6b092bb58227ce3161fb52b58821fc3de61ef11bb487eb2936f1ea505ff5c6de17fe0ca50b528227c17de7e97219e835bc3d5e4f6b3e758eaaa8d6f0bff31d496ade6b666bf3383252ade2c7a1e530fff833d4b02e086306318298c2cc61e63046982b5c3dae1777047b87f3c11be093f06bf827fc19fe1619301b82fe43baa0cd50b6a85814491a1eaf391b82ffc143a5e373f4b90cf4113e0bef3f1b85b6c100e170704b3904dc3e1e0ccd2c8b8c5a4d12e177122cb9b65c10fd4137ad1b8a402fc6f09cd29f9578de192a1725049282c943e1e089f05f7928dcb46f16d104e88bca2946f5bd714805c8de2cc22773067087b8416c20af30f8785bcc15365fd7381b8ed8cf06f09cd2c1bcbca4a7e61e912f905c0de192a0c5513b4580de97ae16252c4d9bf5abfaf171d05ff5bf5e192a53d70b9287c3ccfaf670d3d3e82b6cb7af16db04e6922ca97af37a931eb94f5e19e60bfeb1ebc2ffc1a924a17050e9585cdd2e7a570f879e9f42fc2175b046d82b6c3db615db0fad8336c2db609db0eed832ec10f60d7b057d85a1c3c4e16670b7382c1c144e0bbb04738301c2d4e0ccd37ab85dc410925821043f820242c122cf304948227c3da20ad11da59fa5c1b520d6f062e8d7badeaf0d493a039ed5c2faa0ca904e688222f6af0d490f1e8254c1aaa6157044f9fa5c1ade0b150b8a824a418660aa90fd8822a4a4420bef0f2c82df4867a43c1334087abac2af0d49048a8345412526fcd0eee87ec41b260d0521108d37af4af0ccd2c8b8c5a4d12e177122cb821fca8ae16db05dd8349c11ce09cd2ba55515e1a921e3d04a98201c2e0e082704b39b65c113e7e97047896a5c1ade294105f7834a490ba1fe32f8b8f58418a66c970bfe82a4c1252521d0fdd82b943bb63620b6cbc364cd6da0c53211087f8c1a094597843a830343b5617ab0b7985fcc15e60c8b366987e22fd2f0c9505f29a85add2f1ea5065285a943e1e089f05f783334b52f0c952c8b8c5a4d12e08f114a08359415624db304c25b25e3c7a0add04a89ab4c11d216833fb682a4c71dd6897840085e24779a0c8b0bf982d2c2f565e16af8bc352412a61de506aa82c542e2a551704788a5041a5209290add87eec3eb61ddb0b7382b9c186615e305ce97c72aa2f1789241985b128a2f) (ReplayFast.packedGroup 6 0xb59045082a6c3d3608e5063785bcc3be60c050f0a82a2c1116343918b487a2411621fe30f2265c06192a163d0f2991dfc2d7a0c390bf58206c2de61df3055582a6c3d161fa30bd18c5a4a91e31590f3c96d7b8603080104a4858f4127a6adf5d0085e8c953a39f7054d85a6c3d365377247b85bcc13e61df3063787cbc14160a4b053585fac1a360c5b06258222c1a960c05051c830e4f83a723304ac99afc3c3e443d062c85bbc3c2a1ec1047287a24a0ce17712baf8364c8cee1f3f0634856b491d9ba0186919523bb403163d0576b3004e8b2d20118b492a74aefe0a8ae900d3a2c62d2163d054587a2c796616f30ef98792c10360c392b7f85af39803163d0f29b800411860ac3069e85cf45372477f054d85a6c3d3616f304f9877cc2d96c801d8008e2348a2e1e6ed800d259c155e90018b029985bc0036223051c830e410020c950b1e8794cb1fe4e8b257f95bfc2d7a17eb0ff58206c2de609f30ef985c2c155609ab0ed582a6c2c96165b0fd19fbfc3fea0aa1377f826043d820b230f4482b4c3e8a5b5ebf7fc2004bdff15c1065a5bbfe10020aa10f9182b62adff08010b1e833f43dfa0859159a9fcca95ff08010b1e95a742f462d37054d94ddc2de60a4b0bf582b642d7a0aa10f7e87fd2b1ff08010b1e8340c3e060cd91cfb8b4dc3fea15c104c05bdfe15e639f71c1995dfe2de60d031c5c51dfe2c7a1e4b06a585bcc3be617eb0f4d8a6e42d79437f8f5f87b8417fe0cf333df9e85aeaff080104a483254ff7e16db04038781c12ce485d203f9d1fc113e0b0505f787d64b0fe09810f79857cc13e61df3059587a2c62d2427f064482ac4c141427f864a87a24130a08f106b28a502e8ff1e3d0ff18239488ff3d610bfe94872b0ff1e990bcc82fbc3fc6243ea83fc7d6415e23feea03fc7854d5b97fbf85dd8239c13ce1de73cd997e4c943967bf9246858144ed21eaf0f4d877cc1a963f44a9dfd259c155d63bf840085a94194a15ef2d1985c7a9b7f584b064a5d6fe11ca37312779596fed37e443ca2dfdf074ad621f6f34dfc28e4cd7e0c38b8dfc28142c0a176f2e45856bafd7f16db23d957afead7e1dd53d1f8b002ed7f08cd359d55afe2b9a5a2ab35fc2004ea92163cbd5fc5bcc3be609cb0bf58352cce7d52bf864a8faac187256b1054482bcc3de60bf30b79827cc2fe60aab0595820ac12aa49b1285fc5c143c0960bf8b75827ac2de617f305798272c2fd60b4b339fd162cad9d473fa1dd92daaf67f466d064a56cfe13aa2c010bb38239c15ce1f5b0b6d8776c8fa55d3f855a97a2ada7f5d5f0eea8b00419e61767047387d6c2db60c4704d382b6cc27d513f8454897eac27f53d7371f92adcdb3a443eb71fc28bccc7e4b332c0b856facc7f4ab70adf9e8fe2b9a6b3aad1fc5b348be56a3f86ce96bb443560a3ca91fc2bcc2be61ff3120785bcc3be6080b054d8596c143661f2a21fc30043c7a0ca30b1a878d43b7a087d26558277a807f1ff1048a85f12bfbf0ce516525bf7e18b6165b0b79877cc3c9615f33baf5ef7e192a1e5304b28266412aa20b316d958f7e2cb61df32aae5f77ea76616cd26ef5b77ea7664ddfadd29ac22ebbf6f3104005577e2d9a0b4eb2efc2bcc2be61ff31cfb85bcc3be6080b054d8bfdac3bf08e904945077ecfe617a2bf6fc352411ca17d5058a8785412520b0506b885912f5bf0ca704b39ccd2d5bf163d0f0185c0ce16217a2b16fc30043b827066be6fc261c1a4e3b61061e8352412a67d331044829cc7e9558df8b6d8259c2ca60a530bf18778c63c940df854587a2c2de61df30f259dd7e103656ceabafc7854144a17d519088341ab6bf0b3304aa5ad7e2fc61de33c2e5cd7e18021e3d0b1a878d41a1a09deaeafc3004192a1e3d05a892adcbc5e0d41044c8326415321699041b8293c2b9e1fcf042082ef418fa0b4f0ae69217c2c4a465fad2f85c9413ed5a5f864a87c24182209250592828bc3f1e0b8f1c1f8f05c88be1755066a9a7bcc6dd445fba588ba6c51f23df91a2b5217e192a08052eb7827dc1822759f16cf85b6c1b4e6b9f04c79922c19461ea506a19eecad73f0c7929cf87a94145d539f947c8d15c73f67d9f86a48b5ac65561e690fe85d67e10020c950baa833542daa0a050b028263c2d1e0a2f21779127c132a3cc5062d8296c2cb61e5b126285bcc13e61df30bf98792c185615cb0af987f2c10360ccb37b7835647d560d991e1b924ca893f0801064a858f4bfde099904b29d07cb2ba6e1f0fc79a7bce63e16f306058792c15963eab051c82d642eb2511f04f05cc7e1002163d057982f2c5cd6611f0515858ac13e61df304a587b2c7d560a3905ac85d641302511fb23385af2c23f168504588792442ea27f2b70fc32542c7a0be506ac8faac3c9616f304e58356c3e460da318cf835e42f862639052685af412261fb2ba0fc5fac18360a1b0b7985fcc10161e4b0615820ac3fe63eab051c83564dedd5fef864a82e3c64e60ba934f787e3c17ca0d5924f785fac3fd60c1b0b79827cc2fe61e4b058582cac10563eab0f0283664198a0ac515668887ad3df1ff121b7527be192a0be506ac858f43e460da30be194fcc2d7a16db0b5d859242ee208091ce687d3c2de609750f259811c7d5542ef864a82a6c2d361e9b0b79827cc3be60af305e585fac14560d4b1a6a9bdbc17ca0d591f558366413322782b7b7c2004192a1f8f173590dbc3fe2636f04cc825947d56168505ac97cc2c6df35b505c750dbe2c922fb90be2575be85d65ae73bd785d5419aa16d5050285814131e168f051783254e8de16612b5887d8412c20af30af987fcc2de61df3040582b2c15561e8b0b2d8286c62d2756905d48205412aa0965193982e3ae8df556b39f59d16c416a67a718ea822c462d27dcb0bc495b6ccda6533505c785b6c3c0e0c44bbd7c28bcf55e08d5065285a943f1e0b8f228e8c5a4fb5e166134259969afb5f0c95289785a3c12ca56af2b5882bcc2be61ff30b79877cc10160acb05558232c2cb60a1b04aa9aabc3fca1e3913f155abeaad6))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16db0f1d8789c11760adb061e828f535c20c6105d0ae3841a199ae1860082c2416821e6d195c62b8618020d490f8685c3418c2ace10fad8789c187a0d690f36824a4161229990edd6b38618020d490bad856ec2f0e0b410494a6984184229c8e270e23843baa16d56c706e3862d1a1dd0ec70dc5ac687d98e1b1958771bd1c309675470c5b6c1a4e2da6c470e1d842eb608db056d87d6c19b616db0f1d8311c3c4e1f870fe382eec3fa2083106c883524125216510bb4835b42fba08f50b46834330ec3cc610679ac5852ac2a3610651b8d843fa208312b8da6e843eb609a706a178d86a2d6093ad1b0c30041a920d810f5a87a441a1a08310f1d87d6c2b7617870be3824a44a7e08f4cab0c3004188e0a470b2387d6c19b616db0ee3834ec3fa208312b8d830843f8216acd8b0c352417920c016b3082d047f0a1e3b059d87d6c13b617c7061382c9c10ba17dd6d3082db43bb9d6618548820c43c761f5b04a3821743d6a0c8d15227698616ea1ddccd30c35243c760b3b0fad8276c2b760b270494830f415bafc60d130c5e74472dc2618bc18214c2ffdfc6186008360411ea32b8ce30ed1842daa09d56630cc2042db60bc73f596d18717421dd50679bbe85a0c21e495c3096f4c4f15b86186a485d6c15b61f5b0b6d878ec17761fd1289f820c3a0c30d49065d85aec3eb616db069d87f4410625e070f34883e3df430ca30b24832ec2d761ebb0fad85b6c13b6175b069d8791c174e1fd104188350d37430c010f8685c341842580ac5d0f668418a683a10b2487924ffe6175b10d093fcb07430d490651832ec2d761ebb0fad85b6c13b615bb06938791c174e0c3d051e8350c3e1a085d0b468e3241251d9a186a48259c16ce3c170b6d8776c1a4e09bb16f3746878d421648c8d0c78f42eb615db102f87d6c3bb60c470b539ac243e1a170d0b5a8260c16f9f6a1865d87aedad431f5b04ed87c9c3c8e676ae350c3005a5420b410f48b0a843c920cbb0f5d87d6c13b61f270f2389ea3a5430c0106a482e842fe25106e150c35243d2217b11ce46f286199a1db6ee50c20041292f7c10518858c43c6209c90f3b85ddc3c020b010ba4833243b6e381f0666b8c8450aa1ee10f7a85b85dc42241f68506c286139af240e850c58f415ee80a10b5e95e34ce1980a18f298254c2c0609230bd182a6c133616f30bf9832ac1a360c5b2f6e8354c146661f50b098220c11b217590f9b824dc2c2a1693050287855fb820c330f329419bc643aa21064a8794c3ffe7793571082f5ddc42a1215410a8884124617a3054d85a6c3d36099b0b79827cc3be617f3065585fac18b60d4b0fc587aac8cba5edd051c827a41aa635191fe5684862daa08a50f9ba88848efe0c3906acae883dc43241f2d666b88619da0af70bdbb98848aba2d73330b858dbcc43da210b6a832943e6e49b15d10d145c126dda21d4108580c139a6c34d510c2b3564420bd72d9fb888364437b3f0b858be5c1115e221920fb088344436adf100f708863ca65acd13fbaa08412460c750bd187fd41536169b0b79827cc10d60beb062d856acbdba0d530fff82234196abac10476823735043163d0f2985af48efe17eb040d828e42de61df30425830ac1536165b0fd197b742c660b330fe18ddac18b1f7c184a48794d5282c5c106d282e943cbe175f046485b24173e1ff72d9f9e6ed9b820b5176e085bcc15e617eb7ee085fcc16967a9b33867f706192a1fff0fc587aac74f1edc1864a87ffdcb81cdc1864a87ffc4ee616e1057985bcdcb83178b05558e9e38b83e1c10f5f87c3cb67ed1c113b982bcc2de60a9b05ff9285c4ed2248ce8e0d26dccf7e670cf0e0c58f43ca687414d608230c15860d3d0b9e8a6e4161e477f054d85a6c3d3616f304f9877cc15e616cb13b996cfd9001bac18491958c4d8c19ac1c060a4b04139a53f30b6d85aecb42ed2c18b6aba50325830d9d04e6980ac525a0ccd58607f306cbbe277363a0ba304515a4acf7a609145c3bedf4c18f5299c33698308010b1e87e8c2f4641df047e8248c2de6477f04d597bfc1471e8c18b1e8794c91ee455d312192a0b618326a11ab989dcc91eea0c19eca9657381836f7f0b1e603063baa2c010bb38239c3eb616db065d82b6c199a65df13b9b1d04139a2e4b23c5877db8e8361f713b461d06157e160f2d9fb0d042daa08a50f0fbcd04119a5a16f9a0d977ca91ed3418f9185e8c15367abf0f4d70d06ce1a0cd50502831bdf28226a10b0287cbc7b2a660b2cae82a6c3d3616f30ef98272c1a961f232c7b7e506119a53f30b6d85aedd2836a3f0f246a5062c7a1e3d21bfb0904ad621ee1057987fcc157e0b9f0b798202c15360a1b0adf833cca91e2e55046687c8c1b465ba529f9b9a042db616bd0f6382f1c2c060b7d58c0bc9042daa1605308787cbbe4830953174d9136cc0560c3d0fce8a2138483f0415a2087754580215ff46209dafca39dac418adf833b414fd8c418bb7827347db5b441fc20856fba8830c9505f28356412aa176504b28c8f3f0830aed0aff82b7c199ae00118b488a84e37e4acef820c33cd3f021e5f05cf827358081a0418f0a9385b80830d9d301582814175e537713b467e07250208cd5bc083334157d8f819c4685814a77db7818666a0e03af030c95061c8792c1a96477f0b79877cc1a461f4b04e58346c3f360c5b0b558368c1106c6810449830545b16c38199b48255307031e3d70c08580ca91e175929bb830e43c960d4b0b79877cc15161f4b062d85aacb74a53f318b4b1a0416fa16db0f0f87b1c178e0ca535b6ac606179a0be306ce906cbc303be8123bf830e4a91e7a6753406fa062c7a8e81051c833f4a91e53771c6c63a061a961df30f4d9523c71b2e6818be1a9a0720021f2ee340c32543ca60d5905f282555e5020ad3191585c8c66d20da2f940c32546a021f651f9964a07b4020abf3ab9b0c049d16970122ae87cbdc9021e4b06a585bcc3be617eb062d87a6c5242548ef240c20042c7a0a39061c9d0745d721e99067e87e643c3e09810fd1910f42dde) (ReplayFast.packedGroup 6 0xe1b1864a8265491423cc4c0d8d217543a20b7d0f49a48c33d630d93115d7bac6e8fe0bef4e58baac414720c396c5882bcc2de6170b061582a6c2f461fa30b118770ceafdeab184008792c12960b4b0b79827cc2fe60af30545834ac14560c8b18b4909fca0fe429cce58c3254132a1e554c58b62c43c96094b05a585bcc13e617f30545834ac14560c8b5058762c6f5ce0800cc58c2bcc3de615f30b79827cc3be6170b061582cac3d16a0b190a6909fb81630c0104a99ab741b266d970484835541a2a0c5305a08578c3fc635390619aaf442f3a099104b89de9bf663684b21678792c129616f304f9834ac1456179b73e887ac4191209810fac8331386633cc5311160cc6f93a0ad2fe98c78f43bc60ae5223f674c63c7a1e930b41825b39a638231055f634c6199aeed0fa98c35242ece0ae70fad8776c3c4e1fbb1e9c614c617320d9932a46e4c63e4e0ca70b5387d6c2db61ddb0f1d82eec2bb6244ae898d4cd42db60adb0b238329c96667d74ff18c20042c7a0aa1066c87fd43dfa16bce718d637d1c63738b29f97d8c62d9a16bedb18c30043c7a16350f1a82f7c2c7e5a3f04ef7e8c616ba1fb2dd18c35242bd217e904947a8c6138a0d2b059585bcc13e60aab052d8d0cb2463168305b6788c693c26ca13b0e9c9730463bc317e18c590dd521bc3186a48254d6fa209a504328319414ca0ab706278357c11be16df067987a95bfa216610b2183254f4fa175b0fad8281c2d0e17d50502858142f5e0d2f1eca9982c164a0cef0b389b0abbfa30d9d77688a4fc3c4e65d3069363f462ce21fe3173f6df47fda2dbd12d9fa8f43cfa3784d05719b0c38fa316eb0b798316c798a5f90ede8ea74587a2d6d116006af462c7a1e530631858f43ca61e6305f790cf43d5da3d186cebbe4387a395d104a99e9f42eb60adb1b5587d6c2db61ed1043d82eec11cee49106196574619ba7a7d046d82b6c6d560cdb0b6d82b443cf6312158e86a747dda20cf30bb9823cd5da1b1d186a482eec1a4e9490f0e8c590d6921a1d18f1e82f8cc12216acff68c77fc19e6d290ef68c35241092e890f768c36752da1aed1c76885b7cb67d8ed18b6f8254c1866d6d1b7318239b2da3f8d10bc1a1b442c868250c368c30041a92aad10b88822442c86b350d568c78f412a692d10b3e87f4c1066d290c968c30043c7accd10b1a878d41b3e0bdf7668a73462c8609def668c5b347aca090ce668c590d49a294d1045f9abcc2efd94d1cb2885e7ddf21a4d185a79577c18227bb2fc68c352412a6ea9163a883274153a169d04ab8333c17be097f05bf87b4c3fba092706938336c2db61f470ee385e9c2d7609cd454885dfc3d4aca910f2482f8c3e5a553ae3a8c30041a92a5510520859042e221f110448828a419ae09d771a86cd4618ae0ab50b668fe43c6a309cd051e8ed84124e0b270b6d8775c19b609db04b387a943e8e17a7059d85e342fa21605276d6954612a6aa510b278367c16be0cdf04e982734147a1e2704938349c3eb60cdb0b6d8251c2d8e1f470ee385e9c2d760bcd454885b7c3d4aca910f2482f8c3e5a0c8d2a9d659462d9a0a3d0f138349c3eb616db0bad87c9c2c8e59e539596a94618021e3d7828b614504a2cc510b1a878d413be0c112d1f609463c7a095304b182d8c137e7eb30b66a638398a30c010f1ebbe4410820c7d05a79577c156a3b610b6d8211c11ea57ceec28c78f412a616c304e185afc2d9a6b6af828c78f419eae0510b3eb4a43c0a3ff910f0c8793c2f9eef90ffc8f5e443faa094f0f1fbbe46139a7e37454885b6cc05616bb696075e47ed2287915dc887f3c127ec690c3c8c573c147ec690ddc8f3a45c322a39104e69f8dc147a16db049382f1c19b61f470bd39996b47231e3d0651b1a44106e0a4f05de831f43e9e09cd3f1b828f42db61e2704938369c12ce0b430fad8336c2ca609470fa385e9c2bc60c8d2a9d821d4cbbe27f7059a89dcc4565e19184e69f8dc147a16db049382f1c19b61f470bd39996d6921ce918f5285cfd6921f6918bff87a94642e09670b6d8349c527dc691dd4882ffc2bfeb490dd48c7a94139a8a912e767aa462eae0ad720a972a4683663d60c548c2734f4fa7dc1051e74a463c7a0953053e85b0c138609cd21ad7f246bf2209ecde48c20042c7a0835061a85a7c107e4f330f6f7d2464c3e0d48da48d2add9122df10ca48c9ae43fb9e49186a48254c2da60b9d3d9982b74125209e52b307a2463fe226b90656722463bfe889185178323cf4fa0adb0b6d9f8dbc123684b216793e743c9616f306669077bbe230a2f778867c46a47ec410f788eb44576221dff6e5082bdc191e0adf06669977c114a3cc513b99bf7c153dbb1184e6bac44199ab310f588c78f412a616c304e190d6c2e1db311ee5082bdc191e0adf33868f314cbbe0a050b0289dcc2ede24c50ad76b44670ae1dff2ba692fcbea231e3d04a98328c104e0da704b38294c3bfa0b430bde85a0c16da176d066e8578c3c5a3338f888f844418a60add12778259bc2230d4906298599c12ce1f5b0b6d856ec1a4e2da704946b846192a1e3d04a98218c12c60d6305b185d8c3ba616d70fbb85f3c3ebe1e3f0f7f856f43f7a15d34208826fc587ee21105fca7043c42317ff0651833cc6102fc118b6d8369c12ce542ace08c5b54140a160505b7826bc2c86a411044785c94199a5c8ad208f6684687dc41193b9ba30308230d494e30b1385cfc20c470b2387d6c2db60c3b0add834ec1a4e80114ab0824a43baa3a0ac008c30041a920bc97bf082e84bc0e1dd10eea87aa41479f7e1907c8774410620a0506a879f861a922c3f42f082f257bc2e3e10baa85b54140af3e165f0c7d6c3c4e2da6f9f0c7cec2ef60d0725f583423c7c30c01184085b6c15b6d66105a06f78618020c61747085c35abc230811cfd85b6c178ea260eaf0c328c2daa0c5306a1aa3841b4d85e186a48328d15c2fee10f34835a4187a0d27059385b6c13b60da704b382cec3fa216d506298350bfdc30c0106a4824a42b761dbb05dd87d6c19b6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175b046d8d37c3eb60cdb0f5e832ec2cce0b0749d8829243f0a4220e9e4c3335939193c9864a9b76c498a1e4b04a585bcc13e60a8b0bf585b2c3c36179b18b4b17243eca09650f7191a94f4ced780e2e4c32543ca60955060a82b4c3f860da31bc98af0393931fff71248343c19da0bbf4764833a417aa49a705dd85b6c3dc2c0c14f88b1b24195ef0c90b3763b271e92b5894b646db2645423169636465b263ffea2c928e7859bb8d930c950f29987dd44e21fa30bd1881041a46d2c91c2082ccc8efe31d8e964c794c15a663df350868b261a921fff0f70b03053e220caf786485b6c1776098704738279c3bcea8c906aa85b9411ca2b2b0494827bc15261edd27ce8a85c2ce5a8c986a48254d5e9217d4f864c7ffc12ce485d50209d1fc163e09ef2b4ea8ec49f3a42cf04918e1048efdaf49858a85c558b118f498fff87d5415aa1dd5375982dcc8f4e17670fb38239c19ce0ae70fad8336c2db609db0eed821ec140e0bfb058387f1c144e1fa7056d8201c19f61fbb32ef8d9a54a920caf049c9722c91ee166f0bd1b2924fd15a54985c8835243ffe51cf0b37b29242ba2b6490494b0524163e0d930f048f4d4104a667363d8834138293a3b12b4e8588c124615f904ac830e41a96477f0ef987a6c7081b64986008352419460bc94cc48577416821ea104d0836842eda15f90f498228b94930c0106a48794412a20b414cc4824a3c4931f09060cb7124135a1fff0be6bf243b8931fff05df823b5a7126eb35ac4afe242cc27a7d0bad82b6c3db61f5b0b6d8276d3e22c0c1050385a1c17760c07065789fdc3ffe087563a088acc2cdeb4c145d893e7413ddbf898fff96f4ccc629f11065782e442ba21f9113fb9977c10ea37f913b988acc2c461f23059aad3042cde4f9d3e0b827bc2db61fe30b389ff33a7131767047382b9c3eb616db0eed832ec15b61fbb3d3e9ef8bdb130c950fffbda24f4fab688fac4c2f3543a1b5898fff858153e220caef2c4c578ca44293b0e2c4c24a41866165d342e6e6263ffea9890b7f666262cba097134f06a626192a9a893759a0625c3121ed50402b4a23c3130c950402ab5c5a8118189864a87ffc2c4a91a123d9bda842db60bbb5b44bda262e4a0d0edb44c30041a920c950fffae8c4c56616490f24827bc3c4abbf0cd44c5d9c11ce1f5b0b6d8311c15b60ca733b574a26192a1fff464485894164a172548d091ecc13de0d0f7b5085b6c177662b2c644c7ffda81216d50f5285a94194a0d0f04f782c7d3c12451d18b4ac225d1133cc50b2d9bf7c3be615f32b586c22610020949064abec24d09642cf72848352c16961ef10ef985fcc2d560c8b0f44bdc263d620ab104c0877243eb217e5173987c1412a9fb09864a87ffcad620af30b7982aad8612095505f2859bc6dd6b9310b6d82b6d54e1c30984a4832543ffe096506b2832bc3b92359f05d4878ec1a763ef30fad85b6dd4e1e5098400832543ffe684b216798e9c12960d4b05a5827cc3be617f3051585aac191609eb0b76856c43d120af10478826053ce23340cf04c32547aaa08430bf587fac10360a1b0b79827cc3be6080b0b858792c15560b2b0f458596c3fe631691e6295ac578121e890578823c4f18233416104c5f641aca1f4504aa6f026100209490f5882ac413021dc90fac8eacc110a17d8ea04c7ffd234247b37b5085b6c1a760bbb04c38351c118e08e757b8b1fc42f063d550b298294c3fd60a1b0b09827cc10160b2b0ff9a9fc48656166f5bf882c7c2d26099333396dfc63ffe4dbf353987bc4177da7f18fffbefc38fe31fff6df8befc7a3420d0eddf8cbf7c163ddbf1864a87ffd36e2432b0b37a89c4a6eeeaf12b5887bcc2be609f30ef987c8c2b960b5b0f458232c2cb60da318b4b97c4163e0d5905f2b0e041af1e5f1864a8794c12a61fff5c78ac7c42c260d930b4982efc18660a335dd882b4b63e31e5304a987ffc18a60a5335848790c114e0aa7066d8276c3ef60b070603bebc41a0a17850ef185f541866160504d9888e4195dfaf18600820943f8a08610aec7abc618021fff47b882c7d51e2b8f1647882ad42bc60be318f28294cd6121e430f938229c154e1f5b066d8276c188e1f7b05838301c1a1a0d05041287f1418c215d8dc78c35242eaa09151fb49fe4351e31fe36478c594c18a66b0904a18364c3e4e0aa718f287d6c13b615c704e382f34156a0a5d04566bdc62cced6a106b363dc63ffe451d18b4a9dc44c56359f7db869dc63ffe0a050b02bedc62cde0caf5138b510336e31fff1e628316c2cb616f30ef98792c2be6081b3abb95ac4f83a166f061c828e4163e66bf1222827bb5ae30bd50f6a91ecc2db60bbb24d3755c619e6d671471887b54fd7dc571b35985b6c2c8edfb0dcb8c35251ce21e2964b8833cc2dbdc9718b6f85864f7666b090f9387d6c188e728ad0b8c322c3d120af10478826043b929e718bcc8359412aa0d450b42639c794e216197938b59c61a92095336ef82274147a1e27069387d6c2db6175b7538c7c9d54e3164733b5729c617aa0cf37938c5dfcbd7db2718fff823fd24e316197638ab1c344e30aab21bb85aab04e30d493283824a4d0160cd1110c7b1c63baa74aad638c3675b0a1cc718fad8336c2db61f270fa38591cba7de4718bee82f5417b9c4718f1387d6c2eb64b32dc38ebec57f61d871851e8edbc124e6d1b066d83644172217a704a98328c45520a2310ec82acc148a0b70dfd8c58648e7ddfb1b59d8b004f59defb18b0c9ecab5f63161933c573ec61b3a0ab506c67dec61a921fdd0f1387d6c2b76167b30ef71ec618026107316f82d0377630c157d1876ec61a9209292b8d82b7454b1cbb1c11882f5b17631fe33f6f7cec62c860b9ed9d8d977c4ee5d3b1fe188215b2763165321e0a96c3476395b10f2970ec618b60a5b0b2d85bcc13e61df30f258592c10360a39061c89355fc620ad8cad8dbf7c798a8330d2d8c78f419460b7d18b582d0b73631fff369fb1f442bd9e9b185498314cecf6627b066e8579c3c5a4d32c8d8c590c3d7d) (ReplayFast.packedGroup 6 0xaef0b0fb7b442ce27406c22cc328cfc6e16db06d382d0b30b30d4904e69f8dcd95616db1c5485aec12ce65df05298f7ec1a9216611f02824a55f32161f06c9bbb435f330c9504929bf7c798ad3414f88821bc511209510be871e662f06eb993e6f85b6c2c8e090d4e687ae662c866d9cd5ccc30043c7a9719044c8326415321699050b820dc2b9e0b81042082ef418fa09cd7acc7b6661946cd98d6ccc590cabbdcd9984d38599c42fdf599be6f85b6c15b6173b0b5d8781c2e0e084706d38259d59321f094e4c82d3c12a60ca30b2182d0cda7e0a530b29833b43e9e5f9d7f4cc5d9d97c2f530ef4cc3254172a31690b7496e747aaa31d4fb4cc32541ab22a2d7d4c82e5462d216e96a0c91473f533f299061c9bf7d8ad253770f2585bcc3e96c680f94cc5e0c7aaa0a530bf58306c2c2616f30bf98792c1556082b624c67266156a0d9d6c386b26613eee89906089d2c45d3616490f248e7ed57527d9ee24cc32541ab20be5056285f64a17e0954f44cc2d3c2c863e050666a4265de32166141d4642661a920c95049282c943f1e0b8f201f824a43f625fdef78cf0305ebd2e8c10b47b1d04131e0b9129a565c6707d2c41904669f37c2db60adb0b9d85aec100e17070f6382f1c194e0967768cb74657a32160f3d3e859243c9239fb61d46f4663e12ad18ee8cd94d55a324132f68cd28cc10adad19a519832543b6e0abf0b92aa4642cc256b10af987fcc3be6080b0b2d8286c798a3d5543d46a467ec321ea31e628316c2cb66fdf0b79877cc3c3e1e4b0af98206c69aa69bf0b779523d9c62777b430cb4863ec339619174db7fa50f519619bbbdb4865ea629ee9392e618661a921e3d06c99adb4db2e1e830f04824a460920d551ea28b4aba4330d490f1e8254d630293b105be8578c1b3a0a3d0f1387d6c2b7617670af3824a539d2a3e8ea0cd6e747aa99419d4a09b4fbc8331e3d35af8254b88334a33042b876dc157eb0190f84b20642f0667d6e40cc273442ae25ed3d3e6c066192a160f0b92befa42cc2efe90bb387d6c3c4e393eeff4c329c12cec7e8f7f4df8dc139a66b32dd285b6c12cec7e96060a77a4a1ee0c6ee3f4c5e0cc4b987e9e060adb23f7d3548f3f1b8273489b66b3b330b980ac2db60c3d0f978259c6df217832e4568fa6194e0967312e60fa619ea0ccd66f46f7a6f9be6e632753677a64542316948f4b1b239bd3fd697cf49e85bebd33cc5062d9bf7c2de61e4b0ed5830e50bd3cce9051c7e7a7a76209cd3e6f85b6c15b6173b0f6382f1c194e09675f74bd3a323d33cc5062d8596c2de61df30f259a63b7dd3bae9242ea7ba618020d9d3bbd828f48e36f531049382d0419b61ea10fa387b9d7ad21f937a886eba61a921e3d04a982f341b3a777b051eb2a443c4e15e305f187d6c16fa15bb0bb38579c125289a94e74c30cc2dba1f1512a4733a6b1fec3b0c674c206ceaedf4e98b219b4fb69d309490f2983694174a17a50b4b832dc149e1e9f0f2f85d4c94660b9f4874b43a417ea1df5369f743a7fad22f94c874c5f34199afd690ffb8325412a6f3b1369f85c9419da1f9f04e69f37c2db60967242eb2da4103eab69047787f8dfa62f1110549830cca93af530d5b4fecc41001cb698f1e984f41b2643c10f418578c3fc62d2b1a9c83454a939fd698f84b44a37ad30c0104a98f585e22279bd185082ed415261f8d061987f0553520ae52910715a6155616ab0b79877cc15e641ceccb4ffea4145e0adf064a82cfc185e15d7057b85cfc2bfe0bff0402a81a42b7e09cd3e6f85b6c15b67a7d1634ad24470ae6d3f5620a59a618020d4906ce828f43c4e1f5b0add9ddec8e360ccd049482d04ae360add1d24a54a4162a30892e4585dbb84d316cd57d8609a61b3a0c950402827346d560a3d0f1387d6c2b76167b0600835248e36777b05a0824a4ae361ea1056ea54a5ef62dbb105c882c543c3e1f2f06379147544e231696a20681a62b9a4b33170c9f37bff530a2f0617beea42e7e0b3f064a8575c2bfe0bff0adf82015c3a22c69369fac285588187a9ee509b4fbf7530cf55b1897afbb75308010f40bc6a41a9daba98600878f587520899054c8210418fa34071b2d8f6eb875358b12a5860ea7bb520c94fed4c277cdb3a57ceeed4c2014139a0d9d7768ba4a414798da9ee509757beb53095306768577cf9a6b9a9051e822b43c4e15e31da26e6a612a60b9d0bcebd4c41865a9a986a4822a416e189a98fb698973e35308010b1e87ffc3c320d19058c85c643e320c170b0b87f5c186e0c4f0f278233c159e1ecf04e782f3c2f9e0901059e830bc19e61643064a8dea565520c551e628316c2de61e4b2c196caa62c320c955a54a92a419aa8ca90f7b85c746b9609250bc782734cd667a7d2c1b632a6192a17251ae56d2a62c4a1ea5381987b843deda4a98666bf4a4b0661e4b04a58352c2e9616f304f9877cc10160a8b062d828ac2b5616ab0f4d87eac2f461fa36e9487b8462d2ed2904e6bdca43eda779afb94df37c2db609675394911f41419a7298f29833b42e9e485d5994858cc3f860b33054787a141b1e9eb13a3f6cca63ca6322b056987a3c2f667fed270b85e3bfa530c950b92b74a63dee171d33eb7b4a6192a1e530ef2825541666799d0569754a62c326d3eca94c5f4412a61e3b059d87d6c13b6176705939cb3b325391295a487a4a63c4e0d270fad85b6c2b7616bb7a48744a62c3a8230c894cb005ada25b3ed094c794c15e615f30b79877cc1536485acf14fa8c41929ee2985dd8261c11ceba3129d37d8a6124a0b1edb14c7ffc956e1f6d5514858943d4a16a506528343c13de0b1f7514c7b85c121aa29864a87ffda792e2293759ab0a41832f688f114c5d9c11ce0ae70fad85b6c3bb60cbb056d87eeddb11ac29c214832543ffe1725049282c941a1e0b1f04f79e9f4c4cd84298bad87b6c3eb609db0ae38599c138e0c950fff85c94124a0b25068782c7c13de1fe30b388314d27620d937ac467f263c7a0d930b04a9f24f4fa16497118832ec4dbe1e83208669f263c7a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ded498287a942d4a66cf05fb9bf7dd60b66330fec833043f3209810b5e82c4cebbd9305ffac82815060a09cd768260c1618021e3d0b1a878d5fb520a0ef682ed41418de160f1a6abd4162cc25cecda82f9ae5aae1d5058600878f43ffe0d41044c83264153216990f0b828dc2c9e0ccf0b678773c105e0b81042082ef418face050fb6a7814145e0d1d20d382d3b3c0b1643051783474169dce0584a483255880a3d550421828bc2fd61feb040d8286c2de609f30ef98202c2e161e4b061582cac3d161ff356ccbe7e42c4a1ea5065285a9413ee1f8f05c795ac462d2bc090f44823c415e21dc93c60835942fb20b450b4271016139ad804c202c9dcc187256cf42f476017f3f216250b6a87b5413aa0b55046a828bcda7e1ea5065285a9413ee1f8f05c7b26e462d2e88946fc8263deff2ea2905a77dfe6fc465b730b7c8588c12a6cbf90b3095ac45d36359f121d85a3c186609b3509472fe6859e6fdf62b48792c12960d4b0b79827cc3be61f4b0b6587a6c3c720da33def8770ce586168ec6fcc325417ca0d5951388d404a57e09550f258259445d5f9f99d1f828bd53f20bf974fcc5865feb1a9f9864ab9be4169e16436f7c85c9413ee0a191f02bfbe42db695d8ff7cc781c2e0e9098ef7cc5865eb321605050285a3c131e0ccd13508f6544ee6660af37cc33d51c6216db0b5d8781c2e0e08470b238259c2c32f5990baa833555ef216615f3c8c475def20c1104fbb50e571f217831eaa8294c3fd6081b04f9877cc1656165b1e62bca643f1e0d93047a82ad41219b8f9b6ed8931544e253770f258252c798a1f230b79827cc1b461f4b0bf585b2c2f861fc362e49e99c66d2322af7bcc58142d1daf79988e87c8dbcf216050b47af9e5f2f209f70b2485dc566f27bb30fff85e0c3f266d3f0fe287e3cc17e17cd0ef66cde618a6165305228584c2f060b8f217782664e83e97b90b1e9b87c1b461f8f0be18364c2d7a1f4f0bac825d43fb208831c2c8792bf2f3e5d944bc87e3c3f8a0d93047a82ad41a198979864a82f941ab2f69964dc95ac43ec2316905799a7b440f5be79a32f83253bcf30c950b0285a3de0f2465f6e3c827dcb9162e550bc18f555a872170d052985fac3fd6081b060d823d42c2616f304f9877cc2fe60d930f2582aac1656165b041587e3c798ac498ee3cc7c242c9217713dd9832542c7a17830fc98f65485deb9b10fe282e8d41821f8f0be1826542f2a1e5506ac85af416269e28f83cc325418a6165305228584c2f060b8f1eca82c94b916660b04fb8592485de177150608a48577720d5970d865ee6798a0a5b1262827cd7772fbb98595936fb77730c5b0b2d85bcc3be61e4b0615857cc3f966f6ed9dcc78f412a60d9d051e8789c124e1f5b066d856ec128e17670af3831ec3e8e17a70f73832349db6e58904c685e3418660bb50b688f58416fa82713a2e85b745bc9c9b98f45936748a39f1b98600835241a620b313a0385f5b43730aed55b4706e618020d490f068594c2cce0b670fad8776c2eb609bb2cf2834c416627406cb5cd97342eb5e6b98b30a9ae618020d490fffb54e42e221f110448828a42c2e1f9705ab87e0419e616cd515cb8ae618220816d15cc32543ca609536b9c85e0cd6121f27065387d6c2db61e3b0f138599c11ce16190be885814187a0a3d05028345c1aba17171262b50e544e26ddb29bb8f3143c96094b0b79827cc2fd60d5b0b65b1724152a1f650569826cc2e461fb306198584c62fdd739e39c921742db608c767d871ce612a6ed390f938229c194e1f5b066d85b6c188e1e270b3387e1c11ce0a530b299d6cc2bc60bdd0619834b4192608f504867b4e79f621747046387d6c2db61767721c754e612a61fff549c833cc3ee60b730b2f830cc11ce16db056d92ccb52730d4904a9a60e508721f09621cae0e418ca0a6504cf87f242d9a0c950f1e92ccc3bc216190bad8236c2bb6205f0fad8336c3bb616130b438311c3c4e1667045d87dec160e16a728e9830f4d6120a050b2985ebd18720c1f05f283564545a209b042f87a4c2cda0b7d0601824331873099306c9857647949d439864a87955bd31e43992cf9d174f5bdc4398627ae0e30873b83906088203b707315cd0b0c98ea330731fff0b2fb40e49665c83984789028310730c0104d085a8415f1d039856d8576c2db61ddb047385a9cdd666b09656c77f6612920c950fff832942d4a0b1f04f79bf7d8ad2451d21678c5a41696e5090bf987bc419161e8949ec82ac4621dcbd9865285a948b7df3d98fff832fd6c527310c9ecc794c3ffe16a504f790b3dca12350105698344c9e39edd9acf2b5b6415b61f55056a877542db6ee28caecdce2ca669e5d98f518f31418b6165b0b79877cc3c9615f346747a7663d4a5d32d4ecc2524130a0ab10f58877247c42168b04f982caca0fdc1d98b1e8794d32d2ff59045e832f418c60a630b318798c15ae17777e6c75b6612a659e52e0685d6c15b6205f0fad85b6c2d26166704739f8041865cad98bad82b6c2bb6205f0fad85b6c3bb61667047385a9c84b9fcd9a51987afc139a91b15ef4980dc3e1e0ccd064a8254c2e4a1ee10676821fc139afe991b559f37c2db608070b838209c12ce485d60588227cfd2e0d6f74d8bbac41866fd3155e87fd661002163d64acb45643faa0835061a828d4172e094f0b4f820fc2e02a759864a8201416a24a330f6f8590c192a09cd3359af7a4181e17250f70b8d65d2b21faef1acc32548a2e777b18958e2a4199a4f330f32835543fea0d7337bb876ac17561f5b0b79877cc3c4e0a0b053585aac3d360c3d06ae969f3d2b30ccd0f919fc8392b31e1904278793c9466dba8e8accdea522b30c010f1ead3a5573216350f1a834d42f2e09b7051f85e043b7a087d552c82334f9be16db0b9d8591c178e0ccd04ef9cd7dd4b20c1105077a9663e1252aad52cf1e64da7edc590f8482734f9bec2590b6d92aac13bdc259be6f85b6c178e08277ad477166141ecc5904ef830456c61cc59867aa116530b1f459864a82c94124a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x4b3325a585d6c193e1f5b06529574bf9cb1fff4672b7d94956e1fdf79ec8787551c98ce58fff858643fbef3d9255b9269c177616db056d92ccc3c3abba4ec72c335df6c998e58eff85735dec9a8e5f1d285984c74ea6b8f872c78f412a6dcc56fb2879f412c60b6304df834748cd6e3a4efb2db4fc1a3aaf64f7b2c347564e1af65864a9069c13be16bf045f82d3c10ae080553b2ebc958ecb1f6d050ebd313f6cb0c0106a487ffc148216410b0885c443e220a290bf38265c16ae08d70f6b8275ddaca1f6d4eb2833d4834d9d65860e8315bdacb0c950402b7994119a0ccd040082524192a0c575cd2859843baefe65735c87a94194a16a5040b82a5c112ec56937efb26e4d0963cc518b4aef14cda6f708ff32c32542e4ae2b8ef32e699418aee3a50b308775c192a0c11040b85c954d72c0c1065285a94152e089737efb0cc5b1619a658eeb833cc2c32ec65040b87a95676265df04e6b099508cafc64e132c3254164a4c46fe32fa3041a2e160523b585f43d8cb0c950f7085c9581829de90b8b82814956e09cd0676a54a42cad84659e628316c2cb616f30ef98792c3b56081b4202621961a3a80a4f832eef14116216ace832c7854eb7e1e36f032c35241a3aefa50b148335c13aee3a53299b9ae3df4bf3a565d2a65139f4b0cf50f8ebde97cd72e3a4dbd2f20e41929d7a5864a85c94164a0925048787bbc52020d1eddd2c7ffc11fe0aff0b3fab694197dcba584bf82dfd0149f3a58fff8597c16be0cdf7d5278e9612a61fff56d285f4c13ae0cf7057f857342c32ae10d6d2c7ffc3d9a95a504cb85add72e20a5ecad2c7ffd734a1ed7047b8237df78a0cfedcd2c7ffd934a08d706bbae5c43efdc9a5e552a4693134b095306938239ca59e3b60c8d2c30041a921fff475285c443e22089105ab82f443c76093b6638834eb1d4b1fff4d52a9a9414ee16770567a92934d4b0d495cb8820a5df61faa5855b8313c133e80a4cd52c7ffc17ceb97106ab72a963ffe15d50eeaa0a942c220be70f4b8355cfbbe15d6c152c35243ffeeca504149ecac2cedeca58fffac295a94a1617062791cfc159dd4a58fffa129416aea4a58b2f85f7d731184a586008352572e217110f88822443ba2093b066d87d1d9f61b0a58fff85f9c156e5ebf053b682963ffe15cd052f602975e4a08bf4f9285b3572e19f258b66b11c59589af25eb9285e7c2dbe0cf30b0c9cddbae4b994504e683255c78ab8710b9282524192a1619581285985c24a2c691eaa8210c19e617eb0ff58206c143616f304f9877cc1016170b0f2582aac16561e8b0ff98c5a4fc6e5ba50b6d8259d624ad159065285a943c3e16ef5e04ba4963d1208f1057887724f182c208d892c5d5419aa16d56be278496da7ee8255912ab1046d568269056a8b0042ece0ce7057387d6c13b61ddb0f1d821ec15f60cfb0fddb751418de0d396a1c94ddc3e46b8f906d187cbc3b86348ed912c200412920c950679b4564194a16a50f0f85bbd9372c56921679a12c62d21e4b5de285bcc15620c890f58834ac3b9209810bf287d6412aa1f0506627a0962c0a0a050f97831bda872b8f8d812e506458d23d55067987fac13e615cb2a479f8dcfc465ba50b6d8259d2f8a91590baa83355af8b160559dc65f162daa0ca50fe88787c3f227b08fde2c5864bd7dbbc5840082524192ac56921679a12c12960b4b04f985fcc1456a170f1e2c5865c98a160f335994fcc2db616bb04b383255a58a0cf30f52b076419aa7a7d0b2485dc4b06e548f78e28787c2f063d5504928294c3fd6161304f9beee3e38b697746d46c71618021e3d0fff858d43c6a0d3506cf82f7c3fbe178104efa5b14141e0a190b66bf6a418221dd51e2265b163e126d9d0b0c9f8dc2db6173b0b2382f1c1b4e443f067994aab958b0d4904a982274193ae470e962c5ffc2e7e1dff6a6268b162ffe173f0eff856fc183ae4c4ee62c5ffc2e7e1dff0adf829fc2fda94c4fa62c56fc58d25816ea62c5865298b98c57262c5734bd7e4b33056d85b6c11ce2c014aec663162b7e37a94ca2b55142cc22c69369fa35150e8a88910676ab10415dae7450466827d415ea36ab4b34828142c0a176f0ad794ddd44e293c8f3a2dc6fc139a36ab4b3461d1615aa1dd51600a44a42ece08e705738323c3eb616db0eedab1043c76087b056d87eec199a87e90bb7b75161a9209cd06ceb2924e79625a0c6a2c32542e4a99291c2b75516192a2c69369fb72842c4a172505928e15ca7dab490cca2c32543ce609950bca83154798a0c5b052d8596c2de609f30ef98792c18561dab0b7582cac2be6081b7022877fc2ffe173f7222858647aaa6d3f7d22a10142b7dfa45867a85735688a996959228598418220c8f3e0e996fb648b22810b6d82b6d848a56cf32df709161002163d0fff95ac4191e15ed0ef69f12c114a1fef758282a7b688b16d54422859848e15e445846687a8c2c326d3f5822a2115508aafb10666856fb508b0ccd4822856fb108b0a051a6a85dbb608b1df525b5856fb208bc57116cf781163c7a095348c2829f42d861ec304e18570c7aaab3850466ade144ee69270dbc2cd354ad9e69bf051c830e412de1f1f0ef787a6412b2f0850f0a85abc180a08e518b082ee3670b84050b5f858642b9af5850b3092ccc69aa0a39061c82b6c12def0850b6d82814e3a5f585f8c295ac4eaee7c1d34df828e41872096f0f8f877bcd07af0850502878542d5e74b118a57c6162e1e1ea5308588c9b230b1e3d04a9bf2143cfa0d630bb185865f50a088f1eaa95ac4eaee7c1d34df830e416de0c9f341e82564efd654d31a1f7ea163d4a343f0b3382d9c3eb61ddb0bad856ec13767a7d570898acc2b9a17ef04df8f554f3a1fc859eaab4214ad6275773e0e9a6fc14720c39341ebc2151109d48586a483675e4820a3d0f1387d6c2b76777b238d95c6c12526beb056e8e923110b28ad74fc7c216100285310b1e742161002163d4782858644ee679d12b67828e4187234d5341ebfd650a6228acc782c20042c7a1fff0b0c9b4fc2bda) (ReplayFast.packedGroup 6 0x8db58400832543ffe96b50540830c4156e09b7043b829dc12ee1f770b0cb46d43b6e15cd698abcb542e4a0bd6e8dac325419ea4ab7057bac3543eda0cf30b12aae642eaa1725049282c9417ae1f37059ba7f251a6196b58600835243ffef0b504a0834c416621f310414830a417ce0c370b3b82ddc19ee1619445a833d4834e16f70fb6833cd996af1b90b5d85b6c1a4e393ee65ac325419da1fb70b92827343c7a89a50b6d82f1c104e0ca704b3a06c4194a16a5045bba8a42e6d88b5cc0a82edbe16b1e3d04a987ffd1a6a0a7d0fe9820cc139e09bd0bde823fc2c32cf354c7285afb9e6b0cf520d3877fc3eda0cf3539a85895f669a735864aaecd42e4afb3584e6bcb53766b170f04e6bcb54192a0ca30592877bdba6a1f5b0bad856ecf4fa62b36cd087aec13b60ba7569a774d6194609a70b33ab4d616861fe30b29634d61a9209530fffab0d4113a0c9d054e8795c119e0bdf0b3f82dfc2c32ec35067a9069c2efe1f6d067987f743c4e0927069382c9c3eb60cdb0b6d8276c2eb617c70f938771c2d760b3b4b1a82735b46996358b1287a94194a16a504878347dd4521eeeed1af88d4121e0ccd3d3e859243c92d7a513c5a7c442c0a08aef11ac78f419da1dbf242ea74c416fa0be305fe822b3d86bcde5045f6b0d6192a1fff5b6abcb542c4ab8350f2782b3d122a0d4f698a85c943dedb835864ab47542c32d0350bcb9892c10aed3150b9287f9ba06b0c01064a878f5d3aad9e5530a87db597aa1635069a8367c1a7e1dbd043e85cfc19e637051f029f8dc2e4a0925059285b6c141e161f057782f1de8b23084e5eac3524192a095356ea8219414ca16df067985c94164a080f0677bb754f4fa8fd0f6eacb0ec2eb5add5864ab4b1419e6e5d557088d0fdf5aa1666f2eae0fa42eaa0cd50b02be756fc6e5ba50b6d8259d6771e9d5867abc055e3aa0cdf4e8a7c756192a1725788a747563ffe0aff06ab8597c3fbef3d9067a832543ffe16ff676a87c75ed11ced5ddd285985d22ad514db6ac7ffc119aea91756a8273415fe165f798a7eb563eb617250bad9e9f4111dead58fff82b3d122a15cd06a77cb5745aabcd50feb8313c139e9554d16ac20043e021e970faba555379abacd504db8367c2c7e9554d66aef255e9aa09776e4a7d3563c7a09530fffac3542d8609c3047f877fc2c320cf35938833353e22390906ce828f47b42178cd86aedc55b92ac0d50f0c8285d6a29c0d586a48254c3ffe95550632859943d2e0c4f04cf8367c2cbe0cdf0b6fbb8542c32fc95754a833cc3eda8b550f5291d6c2c0a0d2f0666a7c4316ab080f0f70833353e2287e9069785ebc515add5506ce82e447ad5dd5586ce82e44147a1e27368d87d6c2f6a1dfb441c9afab2aab1fff68aa82bfc1aae0acf0bef87f7de7b216ff770a833d517ca1f6d71d2859859229d1558b0cbe9543faa17970f27834fc2e7eee157e4a833cc3eda0ccd4f8885cbc2c0a91590f52832942d4a0a0f0b0fba8a415ddfa558f1e8254d80aa096306b182d8c2dae17cf0f1f856f43f7a17ff770a833cc3edaae110b30b9154137e8c550f529e9f47a02ed98c62ac223c19da0c7f0651bf0449f65e455867ab4c549666088f0bad87d6c2b8e1667190b8214c194a16a50b068327c2fde684b206f8c5a5e0c9c0558400bde5411020c810aebbaa45dc2a0cf30fb6b44c48935f7958400858f5332a0835061a828d4157a1701059f833cd172a1f6d0b8e83474d9360c0ec5caece55a2621eded9cac33d4199aa595060787b84fe6622b35e488770c3f562d370fe18202c3e460b2f0ba58a235110a0a39046a9ec8b4b2b1ea553ac8a2343e462d377a8287fd3332bea956dd4abd958ecafc956962833cc199a66b33f11bfa543e127a7d7e607fa57ef8216615d4a85b5416aa777b06ce828f43c4e1f5b678a9bddd0d2a0ced7d4a829bb0d2b1df77d4af03058e81ba95f460b03058e828884f54ac20042c7a0cf57e4a8346416321f190617834751a2aa6a50b309c0cbf92bb9e55e4ac7db5dc29dc958400825243ffe0a810b40828c42c621e310f64820dc156e09b7053b87ddc3c020af7770a8586419e61f6d784ab44c57941f095bf1b99accb74a16db2d55876dd1b52cbb10b309e9f419da17b73bc9bdc559e2b16d505aab5213ee2b68756d106dc563ffe08cd7548b1c54139a0a76e38afec543c32b514fd8ac7ffd362a09cd0b2f66c56139a1fff057f82b3c2fbef3158fef87b35e7b1d315858e83045c749e315845f830750149c3158fff85a94194a09ef4f0482c7b3a2b099f443285b7b5a2b0c2f0652a345619ea0d1d7bd26d456129ed504ea8ac32543ffe16770b2f85bfc1a1e8be50f5287c75dbb2f628f48ac32542e4ac915efecbde93122b0cf578d47c4563c7ae5e50679834753c2a1e7d1a1f8223dc74a16671e80967933c2bade544327b8563ffe8a15067aaa855ac2a41a70b3b758563ffea61520d3829db4c2b1fff6a829069c11fe0aff0b2f87f7c2cfef3d8d50ac7ffc834e0d56c50ac7ffde82a0be7050b87a5c2f2e1e5706ab87d5c2dae08570aebbaa4419e60d1d0466a30562c32d130fa0ac35243ffed3e56a82b6795d02a08290614859dc16eed8158b0ca60562b9a7b2af40ac7ffd602a1fdf0b1fbc0561a7eede4d80ac7ffd802a98e5047f780562c32ac70d00afd8c564e1c0158fffabf942efe16ff0b6fb4b1563ca7672d7f2c254c3ffedbe505e982bfc19e60d1d71d2ac794111e1ea52cf2a5ae4687ddbe58fffb379510ca165f58f2a2f963ffeb5e50f528343ba7cb1fff061882adc10ee0a7704bb87ddc3b6e0af7068eb54a3dbcb173f56f2c34756389cde58fff859fd10ca177edaf2c7ffd4bca16ff72f2dd9cda589a5e58fffbde959f4a0d1d06876e797638a80a4ecf2c7ffc197e09df0b5f822fc176e09bf53b26c7963ffe42eb6f7285bfc2ffeaf65067a83075638aaf24ef72c7ffdadca0d9f0b2f8337d5eca4ab7068ebce93adcb1e3d04a987ffdf9ca1e7d04b18358c15fe0cf30b0c92adde1ca09bf068eb8e942cc2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fff0fa1830fc13fe08ff4a2685afc1a3a1dfee016c78f43ffe9ecd6be6829f42cfa1f43066b830fc13fe08ff4a26a8053af9be7cd0667b1133cf9b0c957de6b1f36129e1fcf6c267ef363ffea3cd0adb859dc1aee08f7456685f5c1432944d05db85bdc19e668f2d1e6c7ffd6b9a1f7f067f85f7c3fbe8acd0687a51343ffebba50608832fb6b9b0c014ce6859043f2e1ed77db2b67342c86d315062b76737cd9a0816cce6c3255939aa9cd8f1fa5b33939b0c950f1eafb343cfa08630f7f820150eea164304dfb4c55bd99becd9bd4a0a33bd9be6cd044767b36192a1fff0b0882f9c142e0d570fabb5b362dae96cd8402a0a33cd9b0c950fffa2b343f2e15b704a78777c2fbe0c3f0f1f8201574198acd860083525309a16250b6a87b5413aab84d57a68250418520d7705bb82524192a080543ba8590c10863d5505db85bdc2fd61feb040d8286dc74a0ca50b5285bcc13e61df3040585984116e17370b858792c15560b2b0f458596c3fe6bc0918b48f315d249af4d860083524192a1fff48a6859042e221f110514858a416ae08d7066b8275df6ca080504a9a1e34194a16a5054b8225c2c863d5564dc8273418ae17eb0ff58286c62d217d171d285bcc13e6080b0f1d82cec2cc2170b0f2582cac3fe61f5b04edaf0242ece0b270f44830f4147a1ef10fce8a2142cad914d864a87ffd889a9e4d0fbf820150eeac31543c667936192a1e3d4b26829f43e86080543ba8590d4029964d864abe9350c9a0d3f5e2661937b49adc4cfd26c325419bebc4ced26c32543c7a0953067ab8e949666175b0fad8599d489a096306b187bfd84c2080543ba6f136100ab48cee26c3255189a0abf04df82015d5e98c4d864aa51343dfe08055d4665136192a080579fa691366f52b48ce226c325412fe080573466e136192ad84d8402b6e33309b37a90b1e8794c3ffedb8d5fc6bfe343e8608c3066182b0c11ae0d774dc67fe37bf1a8774dfc6c25fdcd19df8d8fffb3e342ceed78d0b7b73e363ffe978d047f877fdaf1b0cf349c665e363ffe878d49c6833cd6719878d8fff85bfc3baeab74edc6c573daa099b8d86af828fc3dfe0d3d0b9ea90343efdb38d857f87f7d7d19938d8fffa76343e8608ff43bab76342c8616beeec6c33d5c0299d8d8f1eb9a35331a1e7d04eb833dc3dfe343f43ba8599c3eb6175b6cc6833d49666e3a4ecc6c590c137d998d86a487ffdc31a08290b3b835dd0eea16436c0a82edbc31b1fff674687dfc3fbe87755f46c590c192a1fff065f85c95ef49ce8d8600a0a342c82fb650b218ec554519e68d8fff8255c18ee167f05bfa0a33751b163d0f2987ffc11860cc305618235c1aee0d5f069e85cf5f01a1f7ed146c235def4a0c56c146ed2343cae087704678777c17be1e7f06bfa1dd42c86e314da46c20042c7ad70d0f408346416321f19060b87f5c189e1e4f0f6782f3d122a0d4f678687bdc192a17250617a34555a2a0d1d0b5285e3dc74a0d8f0b3095f4c2fb1cf0d858eb8e94185e0cf37dba75c362c7a1e535706822f418c60a630f3182b5c2eee08df049fbb8343d7e0bff0679a8c343e1e0a190666bf5a3461b0c9548d887b842e4ac50d4f0687db42c3209cd60eca57642eaa16db04b39ab74113e7e97124671436194a16a5044f82fbdd5620a396c5882bcc3de615f30b79827cc3be6170b061582cac3d16b7a518b4909fc150aa9d8cf06c2875aa51ee0dc30682ffb5c1b08015d06832043d2e17970baba1dd42c8608570aeba183619e60d1d567a6e8362c7a1e537bfa87cf411860cc30561879dc1abe0a3f069e85cf5481a0b0f050cab03419ea15ff0b8e833359a61ac0d855f82c75c74a59e5056d85b6c11ce2c01225969037f01a0abf5a7a857fbf01b15ff067985864199a0c950b2187b842e4a0ba3255b82a6c2d361e9b0fb685bcc13e61df3057985b2c1a960c39051c98efd1f029158fbfae1fd4156e099f06cfa1dd42c869d150bcf61fd767ea0cf579fa820042c7a1fd5041a830d42c8694f4f9fac590d0ee9b3f5840082524192aeaf50b40828c42c621e3104db876dd0eea8ef505eb82c741432e3a52cf28f55415b615db057b85fac3fd616db0eed833cc3d4ae9d96b6c85bcc13e608e70b53b06e440be1f37061582cac2c26e41904928ffbc2d8a0b3705ec82a544b558ef5864a85c947aaa0af70bf5833cc1a3a16f371d285c2c2cc21e890674b36d3d5ebf2f50fea8277d3c2a173ef97af33d545ea1edf57928287458d1a2f5fe7aa21942c32a2c4fe7af73d419e60b3eee7afb3d41a3a0b3ef67ac2cfd59eb15cd460a733d70eea1edf059fad3d61a3ac26971d2653d63dbe0b3f0679b23d43eda171d060785864192a09cd0b9298a6b91eb0c950b0cb7dd4181e17250f70ac354798a0c5b0b79876ac199a1ff4efbac7a9583b21755066a85814fc6e09cd25ed85b6cb74ab3b8f3bac27345e5216d12c1b61dd796ea9374fdbac32543d4ad6d9468a824942f1dab758b6fb4b1396eb0c0106a4831042c5216176c7264dd618020d49064a87ffd1b6a1e7304ca85e5418aa1e551e628316c14b6165b0b79827cc3be6170b0f25830ac3b5616eb0595857cc1036da7504a0830c418520be7061b859dc16ee0cf70b7b858653cea1f6d068e92addb3c99e75c43a82edd5b4a166134df9bf7c69aa0c39051c85cdc887a08b7069bbc214140ad064ed3afc1d419eaf1a9255b87db5d0ea1619613a82bdc2bae16df0bbfb4b1384ebfc75224dbaa43f8eb0953663aad1d417a617d30fbba651398eb09b706cf82f7dc089b47584008252510ea0a310b18821ddb0ea1f090666b2ec3b0eb0bd7142a87a23d0eb1fff06ab829dd10eb0ccd42027c1d63ffef7b5047f82bfc1aae0a7705678597c3fbe167f065f85bfd17ca8fb50fb6b6f931f6bcbd97bd27ded62c32583375da87a5c2f2e1e570fab85b5c2bae3d59042b834751829ebb58f1eb4ed414fa09770b5fb81943bfdd3b5c1daa8ed4183ad9e4d1dafbe941a7eb9e4c1dac2adc136e08770fbb82bdc3b6e0d1d66dac5735a261) (ReplayFast.packedGroup 3 0x1755066a85b54834e16050fb682735f3a9a32d8f7087fdc2c3241a70efabf5a3ba5b41a70fb6ad3a42d4a1ea50652823bc3feea1b9040f654b619ea0adf068eb8e95414aafb0fc96c3255805a1f6d54968285d8f99a92d8fffb04b43f2e0b57046b87b5d425a944d062b684b61a3a1dd6e096c7ffdec5a15b70b3b835dc11eece2d068e85bdb9c5b0bb70b219069bec5bc44d064a87ffd0c5a1fdf0b1f834fd2d99862d864a87ffd905aaa2d0431a5b3419fdaa2d8fffb88b43efe17df4a26832fc3c3a16fef116c3255539a0c956b66be935d05af82d561682c3d2899ac2dca26832542c7a1e5304618330c15861eff069e85cf4100aa40cfc16cdea5051a09bf068e85ffbd05b171d0bffafb33905b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xc37042782b3c139e17cf4b666f2b612920c950fffb92b4186209c90bf3820dc14ee09770fbba5b33c95b0949064a8794c3ffef92d04d283694174a17a50b4b8265c2d6e0a4f0b4f87a7c18be0a5f0f2f8257c2ebe1f5f0ba9a54b4173e0adf067982015e7620c955196bacb42c4a1725049287fdc103e0a190b8ead3a419aae774f596c5865ba5a) (ReplayFast.packedGroup 0 0x192a1fff5e56878642c2e))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 102 ||| pos 103 ||| neg 106 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 102 ||| pos 103 ||| neg 106) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), (sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 1 [3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [9, 15, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 17] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 26 0 [18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.pinC 31 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [42, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [39, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [39, 46, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [39, 46, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide))), (sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [40, 45, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [40, 46, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 37, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.sepC 46 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [42, 62, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.sepC 55 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 15 0 0 (by decide))), (sz.lift (by decide) (m.bitC 15 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 4 (by decide))), (sz.lift (by decide) (m.bitC 20 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 1 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 4 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 26 0 4 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), (sz.lift (by decide) (m.bitC 35 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 43 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 0 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 49 0 3 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 2 (by decide))), (sz.lift (by decide) (m.bitC 50 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), (sz.lift (by decide) (m.conC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), (sz.lift (by decide) (m.bitC 21 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 3 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 0 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), (sz.lift (by decide) (m.bitC 37 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), (sz.lift (by decide) (m.bitC 42 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 102 ||| pos 103 ||| neg 106)) (b20 : f 20 = true) (b38 : f 38 = false) (b39 : f 39 = true) (b45 : f 45 = false) (b56 : f 56 = true) (b60 : f 60 = false) (b72 : f 72 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b102 : f 102 = true) (b103 : f 103 = false) (b106 : f 106 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [41, 76, 79, 90, 113, 120, 145, 168, 193, 205, 206, 213] := by
    by_contra hno
    have : (neg 20 ||| pos 38 ||| neg 39 ||| pos 45 ||| neg 56 ||| pos 60 ||| neg 72 ||| pos 84 ||| neg 96 ||| neg 102 ||| pos 103 ||| neg 106).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 41 : Nat) ||| 2 ^ 76 ||| 2 ^ 79 ||| 2 ^ 90 ||| 2 ^ 113 ||| 2 ^ 120 ||| 2 ^ 145 ||| 2 ^ 168 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 206 ||| 2 ^ 213).testBit k = false
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h76 : (2 ^ 76 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h79 : (2 ^ 79 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h90 : (2 ^ 90 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h120 : (2 ^ 120 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h206 : (2 ^ 206 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h213 : (2 ^ 213 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h41, h76, h79, h90, h113, h120, h145, h168, h193, h205, h206, h213]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 76/2=38 by decide, show 76%2=0 by decide] at ek; simp [b38] at ek
  · rw [show 79/2=39 by decide, show 79%2=1 by decide] at ek; simp [b39] at ek
  · rw [show 90/2=45 by decide, show 90%2=0 by decide] at ek; simp [b45] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 120/2=60 by decide, show 120%2=0 by decide] at ek; simp [b60] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have b60 : CertH5.Sinz.extAssign p w 60 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (60 : Nat) = CertH5.slot 59 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (59, true, false) (by decide)).mp ⟨i, (coord (q i) 59 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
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
