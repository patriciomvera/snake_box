import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 469803011)) (.fork (leaf 738238467) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 738254851)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 1275158531))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 10939834499) (leaf 13087318147))) (.fork (leaf 9329238147) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 10939883651) (leaf 13087367299)) (.fork (leaf 955748349207967563039883952259) (.fork (leaf 1089541) (leaf 7147429601283)))) (.fork (.fork (leaf 11545476112387) (.fork (leaf 20341569134595) (leaf 37933755179011))) (.fork (leaf 11545744547843) (.fork (leaf 37934023614467) (leaf 37934560485379))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 81922811273347) (leaf 90718904295555)))) (.fork (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011))) (.fork (leaf 108311358775427) (.fork (leaf 90719709601923) (leaf 108311895646339))))))) (.fork (.fork (.fork (.fork (.fork (leaf 108312969388163) (leaf 117273036364967636236304517)) (.fork (leaf 1105927) (.fork (leaf 8246941245443) (leaf 12644987756547)))) (.fork (.fork (leaf 21441080778755) (leaf 39033266823171)) (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 39033669476355))))) (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 39035280089091) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 91819355463811)))))) (.fork (.fork (.fork (.fork (leaf 109411541508227) (leaf 109412615250051)) (.fork (leaf 117877573070759544562450567) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 40133852209159) (leaf 13745036271621))) (.fork (leaf 40133315338245) (.fork (leaf 40133852209157) (leaf 40133852274697))))) (.fork (.fork (.fork (leaf 79790579942186610048679940) (leaf 84122371432583)) (.fork (leaf 110510650499207) (.fork (leaf 110511187370119) (leaf 84122371432581)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 118482109776547054372307076))) (.fork (leaf 118482109776551452418818180) (.fork (leaf 14844279480323) (leaf 14844413698051)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 23641312026627) (leaf 85221614641283)) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003)))) (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293))))) (.fork (.fork (.fork (leaf 42333143965709) (leaf 24740957888517)) (.fork (leaf 81000833945388945089052676) (.fork (leaf 81000834017446539126980612) (leaf 81000834017453136398098442)))) (.fork (.fork (leaf 81000834017453136196747268) (.fork (leaf 86321394720901) (leaf 95117487743109))) (.fork (leaf 112709673787525) (.fork (leaf 95118293082253) (leaf 112710479126669)))))) (.fork (.fork (.fork (.fork (leaf 112711552868493) (leaf 95118293049477)) (.fork (leaf 112710479093893) (.fork (leaf 112711552966797) (leaf 119690002524450360552145028)))) (.fork (.fork (leaf 119691183188135269071143044) (.fork (leaf 1171471) (leaf 17043571204103))) (.fork (leaf 25839664226311) (.fork (leaf 43431850270727) (leaf 25840603766799))))) (.fork (.fork (.fork (leaf 43432789811215) (leaf 43433863553039)) (.fork (leaf 25840603750407) (.fork (leaf 81605370651179753903570950) (leaf 81605370723237347941498886)))) (.fork (.fork (leaf 81605370723245044522893318) (.fork (leaf 87420906365063) (leaf 96216999387271))) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175))))))) (.fork (.fork (.fork (.fork (.fork (leaf 113811198713999) (leaf 113810124955783)) (.fork (leaf 113811198697607) (.fork (leaf 113811198828687) (leaf 1187857)))) (.fork (.fork (leaf 82208726765350394861289480) (leaf 82209907429028706310520840)) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 79724190736521) (leaf 97316511015053)) (.fork (leaf 97316511015049) (.fork (leaf 97316510998665) (leaf 114908697043081)))) (.fork (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599719085723467916))) (.fork (leaf 120900256599719085723467912) (.fork (leaf 120900256599719085723451528) (leaf 1204243)))))) (.fork (.fork (.fork (.fork (leaf 14844816416771) (leaf 14844950634499)) (.fork (leaf 28039358603267) (.fork (leaf 45631544647683) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 1220629) (leaf 15944596496389))) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701))))) (.fork (.fork (.fork (leaf 46730922074117) (leaf 46732801155093)) (.fork (leaf 46732801187861) (.fork (leaf 46732801122309) (leaf 83417800140907063963435012)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 117110136283269) (leaf 122109329903209914249134212)))) (.fork (.fork (leaf 122109330011296305306026116) (leaf 122109330011298504329281668)) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))) (.fork (.fork (.fork (leaf 47830836387863) (leaf 30238247673863)) (.fork (leaf 47830433718279) (.fork (leaf 47832447000599) (leaf 47832447049751)))) (.fork (.fork (leaf 47832446984199) (.fork (leaf 84022336846697872777953286) (leaf 87421443301511))) (.fork (leaf 100615985504407) (.fork (leaf 118208171548823) (leaf 100615582834823)))))) (.fork (.fork (.fork (.fork (leaf 118207768879239) (leaf 100615985488007)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412722577554) (leaf 122713866717087114120544390)))) (.fork (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 18143619768341))) (.fork (leaf 31337759301653) (.fork (leaf 84626873552489231146975240) (leaf 84628054144109948558278664))))) (.fork (.fork (.fork (leaf 84628054252200188107210772) (leaf 84628054252196339615170568)) (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 84122774184073)))) (.fork (.fork (leaf 119307280507029) (.fork (leaf 119307280507017) (leaf 119309428007063))) (.fork (leaf 119307280490633) (.fork (leaf 119309428007061) (leaf 123317222723171364021371016))))))) (.fork (.fork (.fork (.fork (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422882320981606536) (.fork (leaf 123318403422882320981590152) (leaf 26)))) (.fork (.fork (leaf 154) (leaf 2080612379)) (.fork (leaf 1946378259) (.fork (leaf 1946378251) (leaf 3959660571))))) (.fork (.fork (.fork (leaf 6107144219) (leaf 2080595987)) (.fork (leaf 3959676955) (.fork (leaf 6107160603) (leaf 3959644179)))) (.fork (.fork (leaf 6107127827) (.fork (leaf 3959644171) (leaf 6107127819))) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 14698127515)))))) (.fork (.fork (.fork (.fork (leaf 12550627475) (leaf 14698111123)) (.fork (leaf 12550627467) (.fork (leaf 14698111115) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 51129505521691) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 33537051025421) (leaf 51129237069837))))) (.fork (.fork (.fork (leaf 51131384569883) (leaf 85837127663781805736230924)) (.fork (leaf 86322065875085) (.fork (leaf 103914386186389) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 18144022454295) (leaf 18144022454287))) (.fork (leaf 52229017165851) (.fork (leaf 17044242358287) (leaf 34636696870935)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 86441664369572614550765582) (leaf 87421577519247)))) (.fork (.fork (leaf 105014032031895) (leaf 122606218076311)) (.fork (leaf 105014032031887) (.fork (leaf 122606218076303) (leaf 122608365592731))))) (.fork (.fork (.fork (leaf 125132013540254747425161358) (leaf 1318945)) (.fork (leaf 35736342749209) (.fork (leaf 35736342749201) (leaf 35736342732825)))) (.fork (.fork (leaf 35736342732817) (.fork (leaf 35736342700049) (leaf 87046200935750735069642768))) (.fork (leaf 123708011454623) (.fork (leaf 123708011454621) (leaf 123708011454617)))))) (.fork (.fork (.fork (.fork (leaf 123708011454609) (leaf 54428308889603)) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291)))) (.fork (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717))) (.fork (leaf 55528894275589) (.fork (leaf 88255274414894044227608610) (leaf 88255274378863047984037892))))) (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229436549)) (.fork (leaf 126945623549545180858433668) (.fork (leaf 126945623585573977877397636) (leaf 30239724199943)))) (.fork (.fork (leaf 56628540203047) (.fork (leaf 56628003266567) (leaf 56628540137479))) (.fork (leaf 88858040197222780681601030) (.fork (leaf 88859811120685952419553314) (leaf 88859811084653856798556166))))))) (.fork (.fork (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127548389367904913555996806) (leaf 127550160255335989672951942)) (.fork (leaf 127550160291364786691915910) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010))))) (.fork (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 59927477723149)))) (.fork (.fork (leaf 90671650296583557193433100) (.fork (leaf 129361999467265690067828876) (leaf 129363770354696766184784012))) (.fork (leaf 129363770408741611182047372) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 61026049810447) (leaf 61027123585039)) (.fork (leaf 91276186993368266130636814) (.fork (leaf 91277957943850287122169894) (leaf 91277957880799342247591950)))) (.fork (.fork (leaf 91277957943850287122169870) (.fork (leaf 91277957943850287122137102) (leaf 131404458746027))) (.fork (leaf 131404458746023) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))))) (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 129968307114531869905174670) (leaf 1450033)))) (.fork (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446929))) (.fork (leaf 106114751783085) (.fork (leaf 106114751783057) (leaf 106114751766673)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242)) (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 33538661834773)))) (.fork (.fork (leaf 64325524299797) (leaf 93089501971846011145191444)) (.fork (leaf 93091568025198314593337380) (.fork (leaf 93091568025198314593337364) (leaf 93091568007182266614972436))))) (.fork (.fork (.fork (leaf 93091568025198314593222676) (leaf 134702859460757)) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140)))) (.fork (.fork (leaf 131781917177864399489368212) (.fork (leaf 131781917195880447467618452) (leaf 1499191))) (.fork (leaf 65425170161715) (.fork (leaf 34638307581975) (leaf 65425170161687)))))) (.fork (.fork (.fork (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654)) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334)))) (.fork (.fork (leaf 105015642841239) (.fork (leaf 135802505322647) (leaf 135801968320663))) (.fork (leaf 132384387839312852956790934) (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414))))) (.fork (.fork (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)) (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558553)))) (.fork (.fork (leaf 66524816023607) (.fork (leaf 35737953542169) (leaf 66524816023605))) (.fork (leaf 66524816023577) (.fork (leaf 106115288719541) (leaf 106115288719513))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136902151184567) (leaf 106115288703129)) (.fork (leaf 136902151184565) (.fork (leaf 136902151184537) (leaf 67624059232283)))) (.fork (.fork (leaf 67624193450011) (leaf 67623924949019)) (.fork (leaf 1548349) (.fork (leaf 35738221977645) (leaf 35738221977629))))) (.fork (.fork (.fork (leaf 68723839311925) (leaf 35738221912093)) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861)))))) (.fork (.fork (.fork (.fork (leaf 134200063987519584241811612) (leaf 1564735)) (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063))) (.fork (leaf 96114251522628260181950494) (.fork (leaf 106115691372719) (leaf 106115691372703))))) (.fork (.fork (.fork (leaf 140200686117047) (leaf 106115691307167)) (.fork (leaf 140200686117039) (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)))) (.fork (.fork (leaf 4362592317) (.fork (leaf 4362592313) (leaf 4362592305))) (.fork (leaf 8657575999) (.fork (leaf 4362575929) (leaf 4362575921)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4362575905) (leaf 8657575997)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 8657575993)))) (.fork (.fork (leaf 4362477601) (leaf 8657575985)) (.fork (leaf 8657575969) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613))))) (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 17248559293) (.fork (leaf 12953526449) (leaf 12953526433))) (.fork (leaf 17248559289) (.fork (leaf 17248559281) (leaf 17248559265)))))) (.fork (.fork (.fork (.fork (leaf 1109271653573455062324326301856) (leaf 54430456635395)) (.fork (leaf 54430590853123) (.fork (leaf 54431396159491) (leaf 124807791796355)))) (.fork (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))) (.fork (leaf 1613893) (.fork (leaf 46734412161093) (leaf 55530505183301))))) (.fork (.fork (.fork (leaf 42336097181701) (leaf 55531042054213)) (.fork (leaf 46734143692805) (.fork (leaf 55530236715013) (leaf 97926681115943859833552900)))) (.fork (.fork (leaf 112713432342661) (.fork (leaf 125908377247941) (leaf 117111747289221))) (.fork (leaf 125907840311429) (.fork (leaf 136617030250594996665729156) (leaf 136617030286623793684693124))))))) (.fork (.fork (.fork (.fork (.fork (leaf 136617030286625992707948676) (leaf 1630279)) (.fork (leaf 47834058006599) (.fork (leaf 56630151028807) (leaf 43435608825863)))) (.fork (.fork (leaf 56630687899719) (leaf 47833655336967)) (.fork (leaf 56629748359175) (.fork (leaf 127007486189767) (leaf 127007486173319))))) (.fork (.fork (.fork (leaf 137221566992414602499211398) (leaf 1646665)) (.fork (leaf 57729259987013) (.fork (leaf 40136939708425) (leaf 44535120453641)))) (.fork (.fork (leaf 44535120437257) (.fork (leaf 57730333810761) (leaf 48933703852041))) (.fork (leaf 57729796874249) (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)))))) (.fork (.fork (.fork (.fork (leaf 99135754491495030974873608) (leaf 99135754527523827993837576)) (.fork (leaf 99135754527527676485877768) (.fork (leaf 99135754527527676485861384) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722))) (.fork (leaf 138430640403998419151503498) (.fork (leaf 1679437) (leaf 59928820162629))))) (.fork (.fork (.fork (leaf 59929625468997) (leaf 59928551661581)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 114912724033677) (leaf 130306155323533)))) (.fork (.fork (leaf 139035177109791426989342916) (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500))) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109791426989293708) (leaf 1695823))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 61028197523471) (leaf 100948774286038799349235726)) (.fork (leaf 131406606508239) (.fork (leaf 122609573945487) (leaf 131405666967695)))) (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 131406606491851) (.fork (leaf 122609439694991) (leaf 131405532717199))))) (.fork (.fork (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)) (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803861134) (leaf 139639713815582235803828366)))) (.fork (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 62127843434569))) (.fork (leaf 62127843434513) (.fork (leaf 62127843418185) (leaf 62127843418129)))))) (.fork (.fork (.fork (.fork (leaf 62127843385361) (leaf 123709085573325)) (.fork (leaf 123709085573321) (.fork (leaf 123709085573265) (leaf 123709085556937)))) (.fork (.fork (leaf 123709085556881) (.fork (leaf 123709085524113) (leaf 102158438020455122562727954))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981))))) (.fork (.fork (.fork (leaf 64327135158341) (leaf 46734814781461)) (.fork (leaf 51132995510293) (.fork (leaf 102762974726248130400632900) (leaf 102762089264516544363790356)))) (.fork (.fork (leaf 102762974726248130400632852) (.fork (leaf 102762974708232082422267924) (leaf 102762974726248130400518164))) (.fork (leaf 134704470319253) (.fork (leaf 119311307415701) (leaf 134704738771093))))))) (.fork (.fork (.fork (.fork (.fork (leaf 134704470204565) (leaf 141453323896930263275028676)) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (leaf 1761367)) (.fork (leaf 65427317923927) (.fork (leaf 65426781003847) (leaf 47834326425623))))) (.fork (.fork (.fork (leaf 65427317907527) (leaf 65426780905495)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804116066455))) (.fork (leaf 142057860602721072089546950) (.fork (leaf 142056975131983386175389846) (leaf 142057860602721072089546902)))))) (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 48934106603593) (leaf 66526426882133)))) (.fork (.fork (leaf 48934106603545) (.fork (leaf 66526426882121) (leaf 48934106505241))) (.fork (leaf 66526426865737) (.fork (leaf 48933972287513) (leaf 66526426767385))))) (.fork (.fork (.fork (leaf 136904298930391) (leaf 123709622509721)) (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136904298930377)))) (.fork (.fork (leaf 136904298930329) (.fork (leaf 142662397276985583665217688) (leaf 1794139))) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 67626072629275) (leaf 138003676356763)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 51132995575837)))) (.fork (.fork (leaf 68725718556701) (leaf 105181121531399715726917660)) (.fork (leaf 1826911) (.fork (leaf 69825364418591) (leaf 105785658228184424664121374))))) (.fork (.fork (.fork (leaf 123710025162959) (leaf 140202833862871)) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375)))) (.fork (.fork (leaf 140202833862815) (.fork (leaf 140202699514015) (leaf 141302345490649))) (.fork (leaf 123710025179297) (.fork (leaf 141302345441489) (leaf 145080544100153216969933008)))))) (.fork (.fork (.fork (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)) (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192)))) (.fork (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483))) (.fork (leaf 7181475939) (.fork (leaf 7718346851) (leaf 6778806339))))) (.fork (.fork (.fork (leaf 6778806307) (leaf 7718363235)) (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330435)))) (.fork (.fork (leaf 7718330403) (.fork (leaf 876496006111077417330701516834) (leaf 15504023779))) (.fork (leaf 15772459235) (.fork (leaf 16309330147) (leaf 15369789635))))))) (.fork (.fork (.fork (.fork (.fork (leaf 15369789603) (leaf 15772475619)) (.fork (leaf 16309346531) (.fork (leaf 15504007331) (leaf 16309379299)))) (.fork (.fork (leaf 15772442819) (.fork (leaf 15772442787) (leaf 16309313699))) (.fork (leaf 15235309731) (.fork (leaf 1193447346517305449837751713954) (leaf 1876069))))) (.fork (.fork (.fork (leaf 64328745918563) (leaf 59930162520133)) (.fork (leaf 59930162520101) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541))) (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 130307497681093)))))) (.fork (.fork (.fork (.fork (leaf 130307497681061) (leaf 134705544192197)) (.fork (leaf 125909316706469) (.fork (leaf 1892455) (leaf 65427989127267)))) (.fork (.fork (leaf 57731273482279) (.fork (leaf 65428391780451) (leaf 61029808365639))) (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 65427854876711))))) (.fork (.fork (.fork (leaf 56631493189671) (leaf 108203214782563847118569510)) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))) (.fork (.fork (leaf 128108608643239) (.fork (leaf 135805726941411) (leaf 131407143526599))) (.fork (leaf 131407143526567) (.fork (leaf 135805190037703) (leaf 135805190037671))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008828350631) (leaf 146893563953245979992965286)) (.fork (leaf 1908841) (.fork (leaf 66528037642343) (leaf 62129454243913)))) (.fork (.fork (leaf 66528037642341) (leaf 62129454227529)) (.fork (leaf 66528037642313) (.fork (leaf 136904835915977) (leaf 136904835899593))))) (.fork (.fork (.fork (leaf 147497805479605312215908520) (leaf 147498100659037338227769512)) (.fork (leaf 1925227) (.fork (leaf 67627280851043) (leaf 67627415068771)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 68727060930661)))))) (.fork (.fork (.fork (.fork (leaf 62129722662989) (leaf 62129722662957)) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349)))) (.fork (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 139104127590573))) (.fork (leaf 130307497500845) (.fork (leaf 139104127393965) (leaf 148707174052606756505026732))))) (.fork (.fork (.fork (leaf 148706731317236538923385004) (leaf 1957999)) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071)))) (.fork (.fork (leaf 69826572574799) (.fork (leaf 69826572574767) (leaf 62129856700463))) (.fork (leaf 110621361574202983892762670) (.fork (leaf 140203773452495) (leaf 131407143362735))))))) (.fork (.fork (.fork (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 70926084202605) (leaf 62129856946257)))) (.fork (.fork (leaf 62129856913489) (leaf 62129722695761)) (.fork (leaf 70926084153425) (.fork (leaf 111225898279995991730552880) (leaf 1990771))))) (.fork (.fork (.fork (leaf 67627817787491) (leaf 67627952005219)) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451)))) (.fork (.fork (leaf 138005287166179) (.fork (leaf 138005018599635) (leaf 2007157))) (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061)))))) (.fork (.fork (.fork (.fork (leaf 66528306045013) (leaf 66528306044981)) (.fork (leaf 66528305913909) (.fork (leaf 68727329300565) (leaf 68727329169461)))) (.fork (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389300) (leaf 112434676543674628493180980))) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021))))) (.fork (.fork (.fork (leaf 136905641205973) (leaf 136905641205941)) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))) (.fork (.fork (leaf 151125025727869210456785076) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511255)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 69827109511223) (leaf 66528440279127)) (.fork (leaf 66528440279095) (.fork (leaf 66528440148023) (leaf 69826975162455)))) (.fork (.fork (leaf 69826975162423) (leaf 69826975031351)) (.fork (leaf 65427854778423) (.fork (leaf 113039213253971786519593014) (leaf 140204444672231))))) (.fork (.fork (.fork (leaf 140204444672215) (leaf 140204444672183)) (.fork (leaf 136905775440087) (.fork (leaf 136905775440055) (leaf 136905775308983)))) (.fork (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393857718) (leaf 151729341059218685667492022))) (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 113643749955258445950943320)))))) (.fork (.fork (.fork (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 136905775325369)))) (.fork (.fork (leaf 136905641107641) (.fork (leaf 136904835801273) (leaf 152334099125940578825339096))) (.fork (leaf 152334099125940578825339064) (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624))))) (.fork (.fork (.fork (leaf 152334099125939478508273848) (leaf 250)) (.fork (leaf 8523849851) (.fork (leaf 8389615731) (leaf 8389615707)))) (.fork (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833435))) (.fork (leaf 8523833403) (.fork (leaf 8255332459) (leaf 8255332443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 8255332411) (leaf 8255266907)) (.fork (leaf 8255266875) (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)))) (.fork (.fork (leaf 16980599003) (leaf 17114816731)) (.fork (leaf 16846250203) (.fork (leaf 1252872095844639916863203786938) (leaf 2072701))))) (.fork (.fork (.fork (leaf 68727732084845) (leaf 68727732084829)) (.fork (leaf 68727732084797) (.fork (leaf 68727732019293) (leaf 68727732019261)))) (.fork (.fork (leaf 68727731888189) (.fork (leaf 139105067245805) (leaf 139105067245757))) (.fork (leaf 139105067180221) (.fork (leaf 153543024963568506460930236) (leaf 69827243729007)))))) (.fork (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)))) (.fork (.fork (leaf 140204578889967) (.fork (leaf 140204578889951) (leaf 140204578889919))) (.fork (leaf 140204578693311) (.fork (leaf 154147487882384119948886206) (leaf 2105473))))) (.fork (.fork (.fork (leaf 70927023743041) (leaf 70926889525313)) (.fork (leaf 70926621089857) (.fork (leaf 141304358969537) (leaf 141304358772929)))) (.fork (.fork (leaf 141304224751809) (.fork (leaf 141304224555201) (leaf 141303956119745))) (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4268551) (leaf 4276483)) (.fork (leaf 4301323) (.fork (leaf 4309251) (leaf 4334095)))) (.fork (.fork (leaf 4342019) (leaf 4366867)) (.fork (leaf 4227333) (.fork (leaf 4243717) (leaf 4210951))))) (.fork (.fork (.fork (leaf 4260103) (leaf 4276487)) (.fork (leaf 4227337) (.fork (leaf 4309257) (leaf 4227341)))) (.fork (.fork (leaf 4243725) (.fork (leaf 4210959) (leaf 4260111))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))))) (.fork (.fork (.fork (.fork (leaf 4309265) (leaf 4342033)) (.fork (leaf 4227349) (.fork (leaf 4243733) (leaf 4210967)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))) (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4227361))) (.fork (leaf 4292897) (.fork (leaf 4227365) (leaf 4243749))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4210983) (leaf 4260135)) (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291)))) (.fork (.fork (leaf 4227373) (leaf 4210991)) (.fork (leaf 4260143) (.fork (leaf 4210995) (leaf 4276531))))) (.fork (.fork (.fork (leaf 4325683) (leaf 4227381)) (.fork (leaf 4243765) (.fork (leaf 4276533) (leaf 4358453)))) (.fork (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4227389))) (.fork (leaf 4243773) (.fork (leaf 4211007) (leaf 4227393)))))) (.fork (.fork (.fork (.fork (leaf 4292929) (leaf 4325697)) (.fork (leaf 4227397) (.fork (leaf 4243781) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4292939) (.fork (leaf 4227405) (leaf 4260175))))) (.fork (.fork (.fork (leaf 4211027) (leaf 4276563)) (.fork (leaf 4325715) (.fork (leaf 4227413) (leaf 4243797)))) (.fork (.fork (leaf 4342101) (.fork (leaf 4211031) (leaf 4260183))) (.fork (leaf 4276567) (.fork (leaf 4227421) (leaf 4243805)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292957) (leaf 4211039)) (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4309347)) (.fork (leaf 4358499) (.fork (leaf 4211047) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4292973)) (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4227441)))) (.fork (.fork (leaf 4260209) (.fork (leaf 4292977) (leaf 4358513))) (.fork (leaf 4227445) (.fork (leaf 4243829) (leaf 4211063)))))) (.fork (.fork (.fork (.fork (leaf 4260215) (leaf 4227449)) (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753)))) (.fork (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))) (.fork (leaf 4292987) (.fork (leaf 4325755) (leaf 4358523))))) (.fork (.fork (.fork (leaf 4211071) (leaf 4260223)) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451)))) (.fork (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955))) (.fork (leaf 4505987) (.fork (leaf 4530727) (leaf 4538755))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4563499) (leaf 4424069)) (.fork (leaf 4473221) (.fork (leaf 4407687) (leaf 4473223)))) (.fork (.fork (leaf 4424073) (leaf 4473225)) (.fork (leaf 4424077) (.fork (leaf 4440461) (leaf 4424081))))) (.fork (.fork (.fork (leaf 4456849) (leaf 4489617)) (.fork (leaf 4506001) (.fork (leaf 4424085) (leaf 4440469)))) (.fork (.fork (leaf 4473237) (.fork (leaf 4407703) (leaf 4456855))) (.fork (leaf 4473239) (.fork (leaf 4424089) (leaf 4456857)))))) (.fork (.fork (.fork (.fork (leaf 4473241) (leaf 4538777)) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))) (.fork (.fork (leaf 4522395) (.fork (leaf 4538779) (leaf 4424093))) (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4522397))))) (.fork (.fork (.fork (leaf 4538781) (leaf 4407711)) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))) (.fork (.fork (leaf 4440485) (.fork (leaf 4473253) (leaf 4407719))) (.fork (leaf 4473255) (.fork (leaf 4407723) (leaf 4489643)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4506027) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4407727) (leaf 4456879)))) (.fork (.fork (leaf 4489647) (leaf 4407731)) (.fork (leaf 4473267) (.fork (leaf 4522419) (leaf 4424117))))) (.fork (.fork (.fork (leaf 4440501) (leaf 4473269)) (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271)))) (.fork (.fork (leaf 4440509) (.fork (leaf 4407743) (leaf 4456895))) (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897)))))) (.fork (.fork (.fork (.fork (leaf 4489665) (leaf 4522433)) (.fork (leaf 4555201) (.fork (leaf 4424133) (leaf 4440517)))) (.fork (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903))) (.fork (leaf 4473287) (.fork (leaf 4473289) (leaf 4407755))))) (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4424141) (leaf 4440525)))) (.fork (.fork (leaf 4489677) (.fork (leaf 4506061) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4506063))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4407763) (leaf 4440531)) (.fork (leaf 4473299) (.fork (leaf 4522451) (leaf 4424149)))) (.fork (.fork (leaf 4440533) (leaf 4473301)) (.fork (leaf 4407767) (.fork (leaf 4473303) (leaf 4424153))))) (.fork (.fork (.fork (leaf 4473305) (leaf 4424161)) (.fork (leaf 4456929) (.fork (leaf 4489697) (leaf 4522465)))) (.fork (.fork (leaf 4538849) (.fork (leaf 4407779) (leaf 4440547))) (.fork (leaf 4473315) (.fork (leaf 4555235) (leaf 4407783)))))) (.fork (.fork (.fork (.fork (leaf 4456935) (leaf 4473319)) (.fork (leaf 4424169) (.fork (leaf 4473321) (leaf 4424173)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4489709) (leaf 4506093))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4424181))))) (.fork (.fork (.fork (leaf 4440565) (leaf 4473333)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4489723) (leaf 4522491)) (.fork (leaf 4555259) (.fork (leaf 4424189) (leaf 4440573)))) (.fork (.fork (leaf 4489725) (leaf 4522493)) (.fork (leaf 4555261) (.fork (leaf 4407807) (leaf 4456959))))) (.fork (.fork (.fork (leaf 4522495) (leaf 9663807499)) (.fork (leaf 9664815120) (.fork (leaf 1204235) (leaf 1138707)))) (.fork (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 1138723))) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 11677319179)))))) (.fork (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12214255627) (.fork (leaf 483339) (leaf 1138747)))) (.fork (.fork (leaf 548875) (.fork (leaf 1138755) (leaf 13690830859))) (.fork (leaf 13691347020) (.fork (leaf 14227767307) (leaf 14228217940))))) (.fork (.fork (.fork (leaf 745483) (leaf 1138779)) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 876555)))) (.fork (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 942091))) (.fork (leaf 1990667) (.fork (leaf 1138803) (leaf 1990795))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981323) (leaf 16644137080)) (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016)))) (.fork (.fork (leaf 9663963152) (leaf 10939924496)) (.fork (leaf 92368640737296) (.fork (leaf 98965710602256) (leaf 100065222246416))))) (.fork (.fork (.fork (leaf 9664159760) (leaf 12550537232)) (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 112159850332176)))) (.fork (.fork (leaf 116557896908816) (.fork (leaf 9664421904) (leaf 14698020880))) (.fork (leaf 9664552976) (.fork (leaf 15771762704) (leaf 9664618512)))))) (.fork (.fork (.fork (.fork (leaf 16308633616) (leaf 136349106503696)) (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 11274616851) (leaf 11275493416))) (.fork (leaf 12080021523) (.fork (leaf 12214255635) (leaf 483347))))) (.fork (.fork (.fork (leaf 1531923) (leaf 1204283)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 13691412556)))) (.fork (.fork (leaf 14227767315) (.fork (leaf 14228283476) (leaf 745491))) (.fork (leaf 1794067) (.fork (leaf 1794195) (leaf 15033171987))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 15033589856) (leaf 876563)) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))) (.fork (.fork (leaf 942099) (leaf 1990675)) (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))))) (.fork (.fork (.fork (leaf 16644202616) (leaf 10939990040)) (.fork (leaf 92369177608216) (.fork (leaf 94568200896536) (leaf 95667712540696)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 112160387203096) (leaf 116558433779736)))))) (.fork (.fork (.fork (.fork (leaf 10201292824) (leaf 10201423896)) (.fork (leaf 15771828248) (.fork (leaf 10201489432) (leaf 16308699160)))) (.fork (.fork (leaf 136349643374616) (.fork (leaf 11274616867) (leaf 11275624488))) (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 11678277678))))) (.fork (.fork (.fork (leaf 12080021539) (leaf 12080930868)) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1335355)))) (.fork (.fork (leaf 13690830883) (.fork (leaf 14227767331) (leaf 14228414548))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 15033720928)) (.fork (leaf 1925155) (.fork (leaf 1335403) (leaf 1335411)))) (.fork (.fork (leaf 1990819) (leaf 16643981347)) (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))))) (.fork (.fork (.fork (leaf 98967321215016) (leaf 100066832859176)) (.fork (leaf 11274772520) (.fork (leaf 12550733864) (leaf 11274838056)))) (.fork (.fork (leaf 13087604776) (.fork (leaf 112161460944936) (leaf 116559507521576))) (.fork (leaf 11275034664) (.fork (leaf 14698217512) (leaf 123156577386536)))))) (.fork (.fork (.fork (.fork (leaf 11275165736) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 95669054717996) (.fork (leaf 100067101294636) (leaf 11543207980))) (.fork (leaf 13087637548) (.fork (leaf 112161729380396) (leaf 11543470124))))) (.fork (.fork (.fork (leaf 14698250284) (leaf 11543601196)) (.fork (leaf 15771992108) (.fork (leaf 11543666732) (leaf 16308863020)))) (.fork (.fork (leaf 136350985551916) (.fork (leaf 98967723868206) (leaf 100067235512366))) (.fork (leaf 13087653934) (.fork (leaf 112161863598126) (leaf 116559910174766)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677687854) (leaf 14698266670)) (.fork (leaf 11677818926) (.fork (leaf 15772008494) (leaf 16308879406)))) (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12080144436) (leaf 112162266251316))))) (.fork (.fork (.fork (leaf 116560312827956) (leaf 12080341044)) (.fork (leaf 12080472116) (.fork (leaf 12080537652) (leaf 16308928564)))) (.fork (.fork (leaf 136351522422836) (.fork (leaf 12214296630) (leaf 12214362166))) (.fork (leaf 112162400469046) (.fork (leaf 116560447045686) (leaf 12214558774)))))) (.fork (.fork (.fork (.fork (leaf 123157516910646) (leaf 16308944950)) (.fork (leaf 136351656640566) (.fork (leaf 548923) (leaf 1597499)))) (.fork (.fork (leaf 1597627) (.fork (leaf 13690830907) (leaf 13691740236))) (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 1794107))))) (.fork (.fork (.fork (leaf 1531995) (leaf 15033172027)) (.fork (leaf 876603) (.fork (leaf 1925179) (leaf 16643981371)))) (.fork (.fork (leaf 16644530296) (.fork (leaf 13691805772) (leaf 14227767363))) (.fork (leaf 14228676692) (.fork (leaf 745539) (leaf 1794115))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1597531) (leaf 1794243)) (.fork (leaf 876611) (.fork (leaf 1925187) (leaf 1597547)))) (.fork (.fork (leaf 1925315) (.fork (leaf 1597555) (leaf 1990851))) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116561923440716))))) (.fork (.fork (.fork (leaf 13690953804) (leaf 14698512460)) (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 16309125196)))) (.fork (.fork (leaf 136353133035596) (.fork (leaf 14227824724) (leaf 14698578004))) (.fork (leaf 14227955796) (.fork (leaf 15772319828) (leaf 14228021332)))))) (.fork (.fork (.fork (.fork (leaf 16309190740) (leaf 136353669906516)) (.fork (leaf 15033172059) (.fork (leaf 15034179680) (leaf 876635)))) (.fork (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339))) (.fork (leaf 942171) (.fork (leaf 1990747) (leaf 1794163))))) (.fork (.fork (.fork (leaf 1990875) (leaf 16643981403)) (.fork (leaf 16644792440) (.fork (leaf 15033327712) (leaf 136354475212896)))) (.fork (.fork (leaf 1925235) (.fork (leaf 16643981419) (leaf 16644923512))) (.fork (leaf 16643981427) (.fork (leaf 16644989048) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3ca81dd407aa2a1ba16c81e560e9e077583d780f6207b207ff83d7d1eae074e07ab150e00ad2522542dd01e290f60543c47b30150a9f2c1eb81ecc0f5b6894d2a082de522583a701ec41ebc0f2b077583ffc1ebed42c074f03d9823c94ff2118e04d0074f03d581eae0f6629fe227dc09f809fa02a2015080f5807b227db9506da8311e0e9f6e0f67467dd11a874f1503c0f622a906a08b500513f63b6e1ecc11e4a7f108c707af0aa410f624fb703d803d9d0a440f6603d714fed0a8807a845b5cfb187ff81d681dfc0fe643fc03d781e5407b203a701ec01eac0569077514f9c1eae4fb723c181eb01eced3eb458d06b0291241eb80f1485bc2830d224849503d5c0f5c536d67db85d3d0c0a0c0706c32361d0d8886c6467f01a000d040685034301a501a6c0d3e06b3835d80d9c0688068d834e80d420d7b036801a640d081260092581eb01ece8cfb287aa1eb80a340a7a051d028dc0f5287a845b594ed41eb685ba291222c6a830d4ec50b2007664268539682002251d0f5c53a21ac934e2008f008ee04df02059095c8565056fa21590b3263b6080087ae024b01228a6fc172e440b226b80ab40419456fa2d3dc1d42c680c480b1e058d948911eb4d38c0d4d83d3d80bb1c2aa710848a0244022da963c1001128e87ae1ac9211e011dc08164257211680acb4dca080087ae024b012282e5c881642ad0112415bec8aa05a7831a859d522a4191c05ac42cc8189456fc12911ffe07ae074f14beca6a088df0473811d0096004b1074b01dd00f008f07078703b19a5804fb702c813ed8a27a078869a883b991334086f2911cdf0852352bc879501ec455208f5e077514bf40e9c056927db83d9d19f60f66295034d051ead48360f5c533543ea01da50b204a4007d5a1644a5020f1a44cf93e96915d4c9c1dac0b6b0763b44bc148c532c458d13e965245283d9da64a486896b2a4da89c1eb80b201756287892900a63e531623c1d31583d701ed99e3407be427f14a040f1c8a4604cfd124a6b25281a9892da21133f44eea602899f2907242c51e3c8dbb0379237a90e44072506db01b800e520742277a94049165d3be6a1e8ced2078ba13f878b416c8a0054afe118e0eeb07af140080f6252c8077503cac1eac2a90426801eb01ecc074e07ab815a41e5452a0693f03d9d19f652316800a2c78a596c77f48c4846e46ad00dbb1b0f01c94174e917b0394a1ca91b6c06dc073f01bd81c6e0734296722a68a09d404aa1e48549054bd1279c0c8d87816d63c7a164caa420ba88bba46c3a1a000d4206a6027009ea83d711e382b494a981dd74aea133e05bc8947040044a3a3ffc0f5c52a84238011c40ef0077e077fa1e080f0a4eec678c948f09f4849f844cf8772954823d9a950410011ffe080f074b03ad90ebc4fb7278c94a5493a64bda03b281d2497bc0edb24188479294141eb813f6059003a713ec81e56528643ea01f840fc84f1a293f14a0493f0899f0f1d07b107ab03d786b80527ea501092aa46549f8454dd21082002251d0f5c05b22924a3a981dde07da04a7812a80cbc4f1927db81da11f6e89fb02c8016e80b78480c43eb21e3115dc1e200f168266810de175446b3a1ad11ad48d6b467f01a000d040d07033f035e80d820d9f06bb835fc0d900d1f034b13b75a1d08a87051b860fc102c8478122a5247a920a27ee4f6410010ba887ae0467a20b84f4b3bee9f6e14a5278c948f00e9d48da0800894743d7011c008e2505782f30f6742de06b010ecc899aa347522a43b4a134016d60f1a66b802d987d743d9d19f60b6b03c52291a8f253edc7b3c327a907c1eb80a7c0541054385769391e0daa46d5a1b591b5e8cfe034001a080d0a0d17034a0346c0d02069aa4010f67467dd1d0854fb89f83d7033bc0a7c05410543815182bb49c8f036b21a080d0206c428ff8f67a8edd1fe83d8d1fd891451f987b305d3ca3d0892aa3db040044a3a1eb89e0c4dcb26ee0233d119cce6768a10129412d73eb6a3d288c702c8135828d1d3bba802ce23c8f06512468f101eb0608f46760f5c059008780478c6d0e88cf5c4548a082002251d0f5c4ef126e5848a0119e88ce6733a25ac2136e0f6a33c88c7074f146b0a248874e03d503ca8a3620eea02b4816400f600f5703d705d589140878a6802136f110cc4d9c24a5b3eb02e9e94b506c321b1919fc068503474e5f8495026681dd407b007abd1a382648267c0f540f2a03a703d5c1dd407b003c521eb80ad2059027d9021be892c3a780f54074e28b3a24a89ddc514342a482a5c3b1a35a703b3276791e540f57077501ec0347c87ae08dc9377923120dbb073d945c41eb6cedf24cda18082e9e8d86436221b1919fc0682034281a500d32068409300492c9f3a4f9f03d433a203d4c2e9d0e52872a46db01b700de40e3b039b01bd80e690b82a25e5143454b876340ecc8e9e03c53453820448dbb06dd01bc06c3c0946425134548237208da42170104922f7291a43e2083a2521b264422a446d983c2477f48c4811a4089c0dbb020921bc00944891b8f050e9ea249040044a3a1eb8213a045670e107ae07834eda83d7144c8a268d13543ae129028985401285341eb80f233b721d2e512893f105910ead099f02680ec7a4fc3292116d650041d8f4fa12e9f4ee7609d09fe04ffc5e183d74e89879503d5ca1e884fc04fd027ec0a88054203d601ea80f6011e443a703cac1dd4511203c52e06a7e1c47910f5c0b260811236ec1cf60f2b07a7a3d3916d649f867d8818082e9e87a84657a19611b0c86390296018e818de0cfe0b50882551eb6869403d4a219a7cfc2dae82b41ea80f580f2ba1cf07ae2782252d51a5e8699434d233f80d040685941105b49d2505692826941ec0f60074e07751436510cc4d9d4ba7a1b190d0a068408785000a852224a8a1a088c718238408923120dbb1b0f217183d7142992e9ecfe303b3336701b0c86c64811246249f64175627d6033f80d0a0dbb07ad23d3d9ffe94b5034701a100e280716039701ce41cf6388e05d3a233d119c872a4222022a870f806dc2753a3d390dec07342451223ee457527e19da52922a14007ae03c533f8e83a410010f5c501224fc218080c0a174f47ada1e291b0c86c44363233f80d040685034a0359c1aec06ce034c81a1024c04f9d27cf81ea10f52d07c07ad22ab815be8565040b2184808f00c6a09c4092f82ca4e88a80201ec00e9c078a683003ba8a0e340160ecc899a27d94e8983d7018082e9e8d86436221b1919fc0682034281a500d3206840930141511b761022676a4ee58200221a810dc0eea040b21a110d0a06c60ba7d005a7d2076283d70e3c5ec2c1eb81cf6065845b5818e89f3a1ea2844509be16340590058f02c6c20448dbb06dd01c880e4a072e073d940200e9c07b003d71406c93f086020603818142e9e86584657a36191b0e86c44363233f80d000682034281a501aec0d7e06bd81b080d3206842801935f0a04624af6bb707ae03b32d8780f1492600d3833e749d101ea215b450134495128456c3c0ed7676992a4e5245404016cc0b6b1e3f4a2e45b583b1d1e3cbc9342d281070106c4e5e0adc0adb03a749f885b5c9f884954fa58ff8b5fe87abcfb7a51e49f892578766a7f083d981e5607ac27eca3ca89fce4ff602d2cff5858d48daa7f9b3f8dad35282d1b7606f0073b839ec9fc6094642512d545151e0a6e029ccfd782522257862ea8b1a03a703baa77343d981e5607ac27e41282d1b760dba03784fd888f5b6458593202f82522196512ceb2fa4379237a91b6c06e0070f01d080aa0853a0667331750c6cd71e0948895e1971a47ad164cc5d60f580f4e67db83d9d9f768a8f029713b5daa8d3ee4608e81c20948895e609305699f3909fb254ca5d3d9dc41b1a13f72fae8f02974f43632d7b1c36d3c6022e434bd0d328cfe03410359c0d0206c43bfb0b769ae1092a1483a628a787d3b6111dcd7ba146e4f637b0b0a3a6d6d0c9e033d018181e5405d447ff81eb89ef68c4f0314018a4197c0660075d83af80f08078607a383f281fde0bae065b03fd99efa0f2644cf93dfc1dbeca868f0309fb02c84f17828f02dbdff2452949eec0fff07afa3d7a7b0c24a80a3c0b6f27b313da913f6059004cd021bc0e9c35900ff5ce8d83b101d240ed04f659de908c79d1d09fb27470766824d211e0d5ace23c1eac4f5644fd81ec41ecc4f21077593cbc0e920e9e9ac34f4903a601dc81e4e0e9a03c601e481dcc4bc242d913c641d8ec7359ddb04a4474f13cb911be08e7023a03a580ef20f07078713cf10b204f2f1d8d4f3505b513c641d8cceed676d0146a251c16c816ec4f19077d23b193bdb3c7616d51d8e1ecc074e03d503ba89e460b6a278c81ec493f08b7626c2076682c813c7d0b644f190ecd4bc245b54bde8f100b2393cbc795a97d65c02118f1d8e084c24ba9e140c9f4368a36993c9c8cfe0341010da6b2c1001128e8470023891ff03b1416c816de310766b80f26a4c8326509145236021e04e6446c321b1119fc0682034701a65c42418510bd061e60cb2cef0653c22e59af9417205cfd3bc8947d3bae16d53bb60c4d37720ba08a9f173f04d00ecd0590916b47810ec50ec7428f076cc2496feb69ae01dca23c8076643d803d5e6aec1a140d0810f09b070f5b45b7078a84fd91c88763b2fadb44427ec97d6da369dac1b1a164c47920d0a35eb7b0b08c7608f4d5b9da1059026b84d9c85d5219650c444a5a48c4836ec0de00722072701cb81ccc0e7b02cb10ffc9d58238e5af802e9d0e52872a46db01b701cfc06f607438d835199cb0140304244f50c940bf7252cac409126e041a12ef05ca048f1129116bc88368ef704a445d3ae290712c0729439521cb112ce8db6036e01b80172e0539037c837f81cfc0e8e071b83a1c0e2412140991040044cd0d54d6be224da0c0d296e0cf4060624230fe4e4f341eca743d1f7e6ef41001128e97562732a14f80a820a870aed337706d0e9c8f06d5236ad0dac8daf4467a33f80d00068203428345c0d280d1b036201a682e9e49902733a129412d6045c4213359c8200338004a3d377672f51e807128b89504672e228467c1a11c4243d690f580f2b2704a16c89ba08602030305d3d1b0c86c44363233f80d040685034701a508f7c8699034202339119ec854028d028dc0888387c03d8819651eac0f4f47af03d9d0f5087a9645003d3914dc0cfb02961387c0aa085ce0858a1bc91bcc8de746f5236d80db80dbb0370038d80e780e86074781cb80e844e0f032b231bc199c862019dd0e1e470fa1c411b6c06dc06dd837f81cb40e7e0381038dc1d0e0e7b27078195918de86fe17548659464b01924179cbe2f199d4dfc428d137ed0a4407a8670085d3c16d7223216d6e1b6095c844c44bf01059ace537e023d60f6745b7cdd0867d81ec41eac0f5e26e6a36ec1cf64def05b5cdd0830105d3d0cb08caf46c321b1919fc0685034a01a1016d647be642a028dc0f5087a9431c96c79c4f9022a6dfca05829f01504150e15da4e4781b591b5e8682034281a040d341228710935902423121523f8c3958713e2e9e0a7c0541054385769391e06d646d7a1a080d0a0681034d048a1c1645d3d0d8c90379b0704a4432cb2fac9b4485c105c301fa50b2205d04394a1ca91cac8db6036e036ec0db40e3b071b81bc00944894666d201049107486e2085c04300b134d7026c32327819f64d9b24fc22d987adc12912e9e8d86436221b1919fc0682034281a380d3206840a5a843c0119e88ce5c41122801e9cb5c0113ba25798bac47ac627d27e293389dbe1b0c86c4467f01a080d1c06990a5acbb982002251d1ffe0470023882398094c04a903be2c1386aee856a3355074e07ab01ec49ab84a00079513589148c35a6459301eca6b2419fa510c1ec00f55358223d64a6993f10eea03d701d9997d6d7020b4b342e19f60a46025222ea90cb2cd2c269c0d66d1b760dba0392839ec6bf085c8262f0333918dc05d1489ea1ca50e548bdb06db01b706d6086f2037c83a1c08fc08ff14d68c05112cecc214547b597832cad8790db48dba48c4a36d81b7608d706f58379c0e804a68199d06594663819200b924d2657ed361e8f300129117548e4e073d8d7e187fea9204657217e817ee059e02d8a1745123c042c0394a1ca998428db6036e010680de41f0b437b0259d151e25de1e544cff42a70291897824cf3267a933e423d649f865361288a60ac1ea899eeccf9467d92f04980f33920ff290b7982707b003d94cf183ff32a1a609c3fe994f3304e99ce8cfb067b833e8200c874046dd836e86c3c4bdd982b4bc126039305598b84cd926142797d126e042c06dd930850e440725020e1397825222ea90cb2cc75449b810b0098809872610a107099721e5f46dd81c941cf6359a5b580e181199c8e7f43a0a1b701b7c071e038d015d899760caf42fd02fdc2c642ea917f530220cb2cc8846db0391c0e64073c264a1328d0c704bf15acd232b9165c8dbb033a01c850e320e3e036e015d81c5605680b190baa432ca1888179c8608072da1cb9195e86dc06dd819d01c56071e038c815a1879c2ea9191e0c3e0657a33b917ee0e8f43a421b701b7c0718071fb0f38715038bc1c760720072d03a380aec0b2e05d52196598160bce42b4018e00b188b47433a01c917c6432ba98e61e61894908ff02401308510b408572635229d80990aa2a0df306594f2fa36ec0e0c0e17073b839ec0a0448a4262ea31b8199c91080ba32fe143e50b9705cb01965987c4c492252210b09842841c2610231b8199c8e7e43a0236d81b760e47039102cba5f0419651bbc8ddf46db01b700e400e7e039202cb8199c8c6e168d04a445d5211f811fe048004b3a1bc91bce8dea46db036ec0dc00dd607130391c0e78072203a10e171165c35d945ed8abe82523309012ceaa2a0de5047e02e8a87b4250ce49043dc12910cb2841a020e0d6691b760de706f701d0012cebfd6199d4c1225e187ec830349f8a606a18187022ca2325f5ca6d878792fac3b8c2ea9187c0cee45ff058c9b0f221dc0db48dba436f236d81b760dbe06ef038981c8e0729039e0379c1c8c0b2e25fa847ae53652fb9126e4bf1055f05a285d5218e062bc2d1e0948c4a4423f22f4a52025d3d1b0c86c44363233f80d040685034701a640d092f7e126e168a21e11f3e8ec63b7a97b60f5694010f5697b347630ed304a4432ca33391cfc874043a1236d81b7606e006ef0391c1b74072206f502cb894ee04124216012850b22047e085b110b830302daa4fc52e850c044bbb430303ff98f072a5e0f6207ac97714ba3119d060623c183cac1ebc059105d3a1ca50e548e5646db01b701b760720072d039f80e480e7b059703d581eceb65d94f131c0045738788252219650e9c4b6445bd817040b840b8603ad01df81e7c07a007d783efc0fc20fea07f583fbc0ff0095f0332017450e52872a472b236d80db80dbb036d038ec1cb40dce071b81c900e6806f0253b810490b220baa65b72231c23bc07c1423108518179c8aba057d215f10c2c229e1db6c781653b02da80ff48a46253c225190c7005a0879d04a46593a104008220441022102218110e04b2074b83a6c1d4e0eaa03ac81d701d740ebe075f92cf40e94859423c0a2e9d20448b6a03952395d1b760761436e036f81cf60a46071b81cd00dd4057e446da27fe15dc2ea923bc075042c8841ad712c10224394a1ca91b760db6036e01cb81c0c0e3702bf22be917be0bce461f816290c00e24e1eac0baa432ca15a496028bc702f202f280c140c1a060d818380f0407a207db03f180fe807fc253a247781f0c85910835a76980e52872a46db01b701c0c0e3b039001c90165c4a77020921188712684310b150f2a07ab83d9893f0caf9257ba3d1c1f952a561e8c0fc7952b4ab9255e12b1d95d28ed642ca11dfd174e8dbb039521c940db80e37039a41f0825222ea90cb28622254aa20780bc00bc603b2a16508efe8ba746dd81ca50ddc06f0038b039981cf6060808bd836d80ad006584657a38ec1cfc0c6e1c2e033390ce80649058ba22fe554529b50b28477f45d3a36ec0e548725036e038dc0e6841f094d90a462536b2aba53652ab4956c8a4694d34ab1254aa3b9c1e7e4aab94bd0ef603f012aac16d43f3a1e6e0fa7952911de255283cae54ac259d0928047e09430baa432ca1550155405e605df81ef90b2238960ff8844c518dd229e932810f093212248650f8e7ba4fc329a50b2238960ff8876982044b56806dd81bc00e4407250597129dc950a104a16d41ffa1754865945230d82d94f0b57a45ed031b810ae085b05e72441466742da87fd4e13489ec23fd12ec16503b4cd87a1754865942f20183018360ede42ca421c85b50771846391e0594c7297e16d43d9e09489e5f42e50259d14bf0f2e94b80b6a03d30e0683ca5297516d41e9a0f63289216d43fee16df1dea1cace4a217548659431101c881c9c0e66073d832bd17b4060842f082fdc0b6085b142cb2172418dc522a0e92305093f104a4447d020e88cac12910db406f26af949615b3190f08763a2dbc3b8c2c6894668a9e0803233ec0b2049ea45b7816da506c1640163c4a2b454d128b416d7283a1eb4c4ab0ecd0b6b2512a327894288a97250b878a83b3328743c542da8787c2da87dbc1a64296b22661b760e5620d724af454d02c986c2c8dbb1ad2313e9ad30c1898698c142941cca1145234a099b22b1d806b4cc142495e3b1e0b2035b0940504a446f3a2f59257877186cb81b101b5ee252928c49940914498d83b623b1d0a9c1006473f21d010e848db606dd81b81c0bd266d19de054c02a702a78200c8cfb03a0236ec1b7449e942c849eba3c091e4a3c087669d86077183d903ba80f5d27720a3c099a1c1e3276c926493690627233f86e0a0d8648f107b093b3051e09144815a4eaa27ec0ad2477a23c949cc24e931e0476b43cac939ac9ce5ab30766a3bd07669ad8076683d5126fc6c7e4846248a052d49264c8f0467f099d51b0c0daa24a88f6784330da98933a49aa4914219f919fe8681434229cdd21f84994067f01a000d0406850368836580dac06c61b160f678252215a423c610f064aa123601e56079443e221ef192a422a744af22cf87e73255087851e109124892a03d90d76c0f580f2b932748340ba949504a52c95586db06e6a4ba125189058040042ea31e6c119c88ae022c0e1e092f08cfe06cb8313945428c3606d5a36bd1774868003428d9b81a36069a92c50400433f034681a5f258a0800867902a3057695e2e479b06d5236ad1b5e8cfe034001a140d1c0d1b034d02339115c045823e588169b319255d0a8c15da46d5236bd19fc0685034701a69c16520f9907252d60ad3254e51a2a3727f26d7020b221fb29268175223c848e54433052940eccc930428d02a18150e0eea9283068e4348a33f80d0a0d9b901f05d46423124c919fc0d8606d501ea80f5c363f2494923c14cea8f6753b609c3c5dd41a381acf23c21dd407ae03d5123b892548a46916d48b65c168da986d1891e31b1f9211811540f4f47ad2e23820448dbb037f01c500e720e7b248a052d4119ec90e5c3e48a08697a1a6519fc068206b381b10ca0c1965119e844424782359d19fc386405d3ae2901e9c8729439521cb1183c0db6036e01b800df20e7e074701cd01d0e071223b922a3c0a72053a066731df82e4122ba15ccc89c0ae505460aed236a90dac8cfe034101a381ace06818fad48dc428d029180f60076643d703ba81ece87aa916b07ae03d548cf9aa8a2a3cf73c19f90d028684467f01a080d0a0d97036b01b19c4a4529491948eea24640462244f43ba89170b5a603b32477820448dbb037803d6d71481e200f16878cc2bb4389424500cb8c8eead5466c8ac8b447b3a19e921fc6a6d0ee29df2033d11dd84ec51de285c63845615da30b8ef0429588f5429ac171c261a199c8b96031005888247029bc28b422980a5c25de1e9c84fe1e9f0f6763931dbf82002233d8fa0233a1a3e069903648233d119cb82c1c3e0614a43ba14680f6411e41aed852940f540eea03b321e291334487c043781eb88f7c8cfe033f034bc1b0c0daa240a843d23e0d21e5245096b890f107ae90a307ae2bb54803458d1218d1dd414a52437a1da110de1e3290d88edf44378f26a416b21a510de3b6a90ce886f90450ec748f20492d6cc6d6c690be89fb076f81dba418c1001128ec8564238011c412ae04ac03c081e11acb452940f65213e147438431c1bb6b68aed24ae63df520d5150c0a872416a28e8900a483f42c901646406419f90d088cfe03428359c1b2e06c64eb747f190633663241ba33f80d1c382c434d2d720e80434bc1b551efe905d20c60d08a7375b37438982c9016447f263b5e903e0790904514b54697a1a650d348cfe034101a141b2e06c406d7a3ac9b44216440b24fcf61334480502c8816489018480b487d0476c21f8382629650d9a46cda1a080d0a0d2b0348c80e9b348c4e824d3200449b4e08c7d551ef919fc067e0697836a82bb51f060b2405918ea907aa03d747fd82002233d119c841628170eea8ff705906de547d942a102a18150e078a451d11f340f64076643d801001128e85901b462478c6c7e35900c04a233d094a109b04b590968520e8426040b2117160b233fe1b760e7b032c232bd0c720c6f2d4307b203d811f383c5410010b2036874467a2b990ae4882e6d3914b5705947cc4437876688f247c584a3a12b9088a109b42322163822e41d991334479808f1c7b2920c2d641b57cd905c1641001128e868e034a0233d119c8936424d225ac082c042604bf10f387a7a16408f4895da46d531e2819fc07a8434711e89119e88ce42960e2287a7490616b2068f63dce84b430130d9746cda33f80d0a069170c9058e022c8476c46751e3423c60f4f427f0164030128f4e44478233d712086786c7f478a0aed0478e3c4ce32c6d5416406b2024185af5211e849b4231e3c0c89903c551a785d3c15a40f651dea0b28408a09488ba75af3916e842d841283d811d8d5484d8cc4e1ea4127132981a094884a25971bd878252219657098055042970297812ce8cce45cd0188009908cee427d27a50145687da09a00b2623a8c1c78252224a80b7832e312d1256812044b55146dd813101b74356712cf075803f422c79c0dc2bb88952851a054302a1c14f4074e077583d580f620f662399a33ec19ee0cfa03d6012910cb28f5e066721d011b760dba239ba11040884f6368950c73448f5051e0f150f2b6c3d0f5e2385a3a788e368a3b028e01eb08e4a0f2b2391840891b7607a8480b33068795907852b38b61e449d012780db48dba46db036ee389c3cac1ece85bc08c4916546c3c3407454bc34c86f581ca40e80418c42a4811a811ac15302a9547060f151f7d1257ae4e00b75138a0a3c0a37051d117110a920a9704ff027fc3b3c9a9b43d421eb81dd40f2b03d501eb00f528f67474f101848b9e4689236122ea90c920c96236991b65172e1a65634f0205c8d5a889f046d2373d0dd08db6036e01bc81cb40e7e037b038dc1d0f12ee175486596345033398cb8291a0ba505ba088d218e870b0102248c48e290712c0729472bad8751b760db606df024180e6c06ea7a3746bd07ada16e80c7421a620450659459791a81172e0b960d32a205c8d5a889f046d2373d0dd08db6036e039f81d0f19f20948865944b3a1bc91bd48db60370037581bee0e0f074301d08120f019a8d2c05d2425221ca51cae8db606df01bc80dd43d0e12cf04a444af017490e528e5746db036f80db412e5437501244291a236a3e9639fa10cc08d622f0a16e81eb6c67a46dd839580e800744032ca1749172c0cce460f172085d5219650c4406e5037701bf80e120e17038b01cb81cf6462e2324a2e5c8cb48ca6032483258179cc65c0667239fd0db806fa038f039b80990862102160684858bc17493fe455361754865962f185265106c0837050d301780c720bce42e921ca51b6c0e3b073f03a382464333a09488baa432ca259d1bcc8dea436e01b800e3c0742231b1178c29328492041b020dc0a32c05e1f1584e585d521965194c0649064b04c11199c8c2a179d04a442ea22ea912bc04b42307a36d81bd60e360394825dd0ba488ea041b017182e5c043e62f1a18f8192c0bce45e782ee921c205642309a155a0bd415c51ace8cfe061345f085d5219651cfc45ee431f01924192c0cce45e72333c179e154d461504e1c1d0e874543a321b701b7c06e00395038e80df005d2457f225dd0b8c05560475113ad19fc0daa036c12d1832cb178c29328492041b020dc0a32c05e0272a3339172c57ba0858085a0a33102248c48e290712c0ba746dd81ca50e548e57438a039ec1b6c06dc06df01cd80dec07340375440285d5216e020388c9702e40d861712c0dbb1490217e817ee2c5e8b240e9e0811246246ad00dbb038a01c941cf638a405d3a1ca50e548e5746db01b701b7c0dfe073f01bd80e040e37039a01ba883ecc59507b3a3cac0948c22203d4a1ea1862042e322cd0259d113e0a5a046da2bf912eea13485770a6f045f82e5c2308440011b70baa42aa02aaa128c1eb08b1e0f2b8b0704a4422081108110e040c03b0a236d0b7406e8436e0389c1c6f07160f5287a847b3a16e80b7044e2602e91579085814994227020d8106e4570473fb15010db808bf06ed84928252219658a204514202f03339172c456744af4520889aa36ec0ddc0492445f8236d0dd48dbe072b85d28252314e5089c089f0228011a08a8045474547814e014de147c44b3a31bc0de4930446db030a81bac0df7070781368120f14520cb292e546db038780e5205504ad705d2873f21d091b6c06e006e781ca41bd505f60948c4fb22848236d10ae08bf0a4ca1070106e4528473f21d091b6c06e0071b01ca41bd4ebae0cb2c510228a10178199c8b9603249147d14b45c7e0948913544b3a36ec1bcc86fe070b81b700a328e8f08e284e5832ca2a3c0a703172143507084384a1b701b76072a06f7054c089ac12911b9e86e84375236d80db80dbe0379039f80dec0711072b8f6fd2a60406a106c1499422f0236d1b9e86e84375236d80db80dbe0379039f81bae06f607438395e0ccc3ffc0d280d6706bb035f8125e857142e282d3c59bc2ea98458393e61ea0373d0dd086e94375236d80db80dbb06df01b681b8c0dda0379037f81c0c07050385038681c5e0e3b072d01bd80df8070203840389c1c6e0e87073d81c44801640011eef010498974154f20a60bce82522196509220967444f854c114b405d260a601541172c051406672851018df077e8380118983c9074e894d0a9e21ea1006874f03bae25142918250c567c250c2ea9880889f7027e027e80a880545224aa2a9c155407be48b581181e24c3cac883407b12224911691eac07ae077503d3d0f540f6607a721140873c447d07b3b1195104c087703c52e6d41eb685ba21110ba7a232a21dc106e078a5c6901ea10a583634432ca373d0dd086ea46db01b701b7c0e7e038101c4413bc8c2e0667214e80aa09d883e1b363646db01b686c3c0412445d8236d0dd48dbe072b901745d3c3d581ecc394a21160401888548c9e10f621eb81dd407aa07a7224a808a01f5942dd0e6587adc2198885a8cfb07b303d587294422c07a7a3d393f3c845006dd823793eb287140397039ec1b9e86e842dd036d80db806f206ff038180dec0e370743c001a1ed03d981eac3fe01ca50e4f9200c0ba746e7a1ba183800db6036e01b680de406f6071b9002c819a3d3e0948865942e082e181fd607f803e0a1ee108a00baa42300236d1b9e86e846db01b701c760e5a071b82c590afc8c3f40250f5e03d543f9a17010aee172c1138a4cc2ea90b92064802d7232bd17eea48287228cef02a502a7819f60cf7067d10fb510cc0f5621ea01ec61de41965877643ca477381de01dec078203c283c3d199c8e7e43a0236d81b760dcf06dd0e4f96c3c137a0ee50729472ba36d81b7c06da0375413b873f21d091b6c06e006e7837aa0fb4188815f4bc5c0af9047e12ef0f5603d603cac877cc3c307b3ae3843c5419656c3c8dba47b301ec4af1c1ec46b600f66200d0efb079f81f600fc007f407f7040290ff28e7e473fa1d010e848db6036e036ec0dc00dcf037d036e81bd404a45ad830e756c3c0b9703c82259d7fa8889f02303d8d82522d6c16c3c07905fea2118011b6844e044f8104912ce842c099107ae21b12219886c60f5605d530d680f630e1e0d0a0c36330d0eea079583d982312102246dd839ec174eb8a41c4b092bd0e52872a472ba1524152e0a9a04ff027fc1b6c06dc06df10d300e6c06f6039a01ba80f14924b4340a1a080dac15da0ed983d9d858efe2680d705de848a0eea21a2a3d5845440baa4ed310d590aa80aaa03f203f2e128c3cac83c88a97054d10d38869e07b1869922481ffd0e7b46dd901c825224624714811b65b0f0227c6b7e259e1eac4258211a90bb50a8c15da46d521b591b5e8cfe034101a140d240694034081a680f6242fe2198b0cbc7b3c1e29726e3d6e165e106b4394a1ca91cac8e5746db01b701b760dbe036d01bc81c760e5a039b039f80dec0e37039201cd01cf606ea218603c9c861e89df218821524152e0a9a04ffc2e0a137a4af878ba6aec84447c9e080084a45ec701269126cb6b4040b2121808f88489025a0259d25ca8a6f0f530baa44d3026a80f48078943d324089726e049a449b2dad01b760f3b447501e650e120522792b429f42a482a5c153409fe04ff83cac85ba1e2a11ac384545d52107062be2afe7a36c2c7422742a69ec701ec485723e524835a1ca50e548e56472ba36d80db80dbb06df01b680de40e3b039b01bd80e680e7b037503d9d449042bb1e8da1138094888da445f8117812ce841244bba20fdc24c43e0237c44f611ac3e524835a1ca50e548e56472ba36d80db80dbb06df01b680de40e3b039b01cd01cf606ea07b3a89207a36841c041b0e115272c90f8237d07b12148a1e901034081e08112e290174e8dbb072ba1b941b7c06ea021f41f685d521965495ec285462b818b0177c05e20793a3ff978523b050fe110225ab40e290174e8dbb0394a1ca91caec2220392836d80db80dbe073f01bd81c6e0734037501e291ecec26f1d828f5b825222ea90c443bbf422702aec106c3845446da2be9272cb6b005ef022fc161c0b0f1aff07c2d185e89674547ae358200309402ea42ea90aa80aaa03f203f2c0f1cc06b1ec3424b858d8d9b07c5a366f1b22057282522e290712c0967445f82e5c2c4c2ea90cf41db3210f90884846a423442aa02aa81dec07e407e58207c0f1c95b744ff3d72a035878aa118a3b9c71c21e26845a8eea0d4da52303c55089d257c1ca51cae8db606df01ba9fedc2e9d1dd4078a4a4603d3d08c1007e0ef038e11e35092a07ab01ec610342e9d0e52872a472b2395d1b6c06dc06dd836f80db406f2071b81bc00dd4361e02be215f96dc88abb044f82a687fae11ba83ce8b7605d3a1ca50e548e5646db01b701b7606da0379038dc0e4807340378107c20fac4cd425243cac6c3c36e4454d03d99dd142ea9154e0aaa055582efc0af88afa42d0a11408df50778839007ac83c7361e495f0f2b12572d8791ecc462609b4285a1dd4040042ea26a6d3b3c8f5b60a8a1b451b4e8cfe0683836181b1c0d6b030882ee921c2064102b2017e50ae289ba2ee941c603a73c788795c1c385d52f62857d43d980f1487ac025222ea90cb2c18c1c9f27df46b600dcf437421ba91b6c06dc06df01b681b8c06f2070d039680dec0e37074381c440ba4c14c05cb02e5c179c8cce44b3a297c113e1530424e024f811f41f5202a8210493d5c29de0948865942e922e58172e0cce44b3a227c7b200977441b030782e4012120948b61e424f01b691b748db606dd8373c1bd6072906f381d0082fa88bf0234262182522236d113e8176183c2bfa1e1e85bc0ee5086603a706b0080e8330520b801ec60ab41001128e85d44238011c411cc04ac025483c3d0ee48b7603be2e3cc82a286d14369233f80d000d7a0360836181aee35731abba2ee915ac52921e560f6603d603d581dd705360ca486515aada3179a325050c7b3c12910cb285d245cb02e5c199c8967444f8f641f17d04900f148b7607adb04e51ebc410c43089d9e823727b4c46f43d780ba8c10c4d4da76790f14c07c605121b453be48cfe056b836181b1c0bba4870819040bf284ea026e07dc0ace41001128e85d442df02df816fe04a803c822dd81fb4add41c0aa2b5c0ad8149e05dd2361919fc069206bb02cdd166c8414031908f78fbe8d6c00f148b76206622f3c7e7c8baa45770e4f91b9e86e846db01b700de40e5a037b02f3981c68f5b4318019490da286d246d3233f80d000682068d01a800d4406a506d501b600d900d9a0a860331914d40c3a0308b8b0825223ffc1eb685590318019490da4868006bb835fc1e9e8c3f02e927f61172e0ccf04b3a12d0113e05c50a98223a859dcff35c61c2dd8815a40c0467f01b380da20652603e0196568d005d2487f0c6b8200217510d400d8606c7036a81774950c167327e6c198cc0af456b831f814ce05f9421204de8fcd87f01720c3d6d80f8c0a24368a33f80d440d8604e724384184c1fc0714d094742ea301f10da286d246d3277c919fc06800341015b01a5e06a0035101a941b0c0daa036c035dc0d600bba4870902110a680a6a0299012b9198c959c423d27a584a3a4c5d270889e64a53825ec09b83f4b151d05d44328a19490c640c5e0acf219080c8078f20f18b6f947dba2dd819fc067a03eb236183eb0d56e125407aa079501ec00e9cff96199c9720466d030a809b4286a08d408bf022f1d84852db00c825221180803e405146db01b680de43fd302e930090172e127772b104a446e7838d81d0c08db42270227c08a01499442d100f51cfe874143a121b701b7c06e0070381c001bd4ee0609488baa432ca1749172c0b9706672259d1bcc8de7437a21b701b760dbe070381cb80e0004e8027c227b90b0c0c3f054782f392454ecf20de40dfe0703039681cfd006a1caebb7b46df011380dd4236e094885d245cb8259d113e08db437421ba50db80dbb037b0389c1c6e0e87073dc0008252222fc08bc393c04b3a10497b200977441f849e82e94118009488baa432ca1749172c0b9706672259d14be089f04bbaf8bc179c8c3f1ff782bf9107e2afe17548659466d030b809d03e31427ca17f017fe05480cad07b27fc3067a188524b29c704fe49feac393d0e508db606dd81ba408dc88de42270227c401a129214be25de0f5cfeb229441f0208c03fcd046da113876f83b7b0ba504a445d5219651b9e86e84375236d80db80dbe0379039681cfc06f6071b83a1c1cae05d245cb82e5812ce8cce452f8227c2a60be2f024102cfc179c841248de030fc138cf8c67f26e3867f30886a043703ba81eae0400440b219f90d028684467f01a080d0a06d1036b01b182bb40f6742ea24b40920cfe4c1dd40f5707b3a19e9c70c2bb9e3bc32780b7405b8077501eb81eae3ea944330fd59128e924b4435021b87e7c867e467fa1a051a0c86844d4da76791eb68aee067f01a000d040d07034284ed51a2e0694069b0357c1a3606a10353035680db2069906a301b580d5006c6058d849802bb43f600257222d811dcfd4e0ba88488029a01261151cb5da1fa5a18440a2084dc17750f56077581eb1fa04fd3d0a780a6a097b0cc68547214a414ac09ce3b51094742ea2311c19ae1270027a233193cda84c20673a2fbc27043d787e780f5a458f38118925a21a810dc067e467fa1a050d088cfe034001a080d0a069406af8346c0d3206d60363049802bb43eef1f932fb807adc3cac175486595f89a1830183605de1c9f2373d0dd08db6036e01b681c4e0e371f8a2205c157e15f23bc8104a3efa35b01c9f2373d0dd086e94375236d80db80dbb06df01b681bb406f206ff038180e0a070a070d038a81c760e5a07470375c0dec0e27071b83a1c1cf607111f7907d241eccfbba08bc0f5b5f5ebee3858db89182092fbad08c0f77a7bbc89df1ef1a22dc0a6205390e68a7f00ae94205c1ecc3edc4291014800f50b5550f5304a45e0183d3d7d94bed402a82f6fd7b204cda128e84a44547829bc12ce84b40257225dd091008ea09310947425221ea5122c0532024c22a3911dc052602572154109783dc212cf04a4444f811407278046e46e7a36d80de40967425e043cd11dc049842430245825e4932f029883da90a522a3a0948865947ab0fa250b820b86077f01e800fc20fdb42e92e4dc72883e331f1c81ca50e54975446db01b70163c06da071b81fa57cec3e624211015940824857142270155857d42ea90cb2be5642f202f2818340c1b030703c1c1fbcb9441f148f8cc7c7239370baa22c780fd4be755e963e528200217517cc484010245015940ae2855602ac82ee97ccc88aa02300215913743e1a7cbe3c4947c32f9208b3c1001102c882679a7042202b2815c50aac3c4942270227c082492e66ba13d8e1f2903d980f58f8ea1eb6b93702002e510102c848a0d4da7679184e3e331f22233f81a5e126075d50d17034a0359c6b24849a5c50223b80a80069942253e238775be2286b3a35ad19fc0d07069781a59c50468e9af741b7073d437f81c0cc42e24540c2a15fd0b1b1b363947866721800882c343d0d108cfe034001a500d30e2820d0467ae1e56393b4577012911754865947adae4dc760a393e4fbe8d6c01b9e86e84374a1ba91b6c06dc06dd836f80db40dda0379037ec1bfc0e06038281c281c340e2a071d839681cbe0e8e06eb81bd81c4e0e370743839ec0e223dbd1ef0010493e923dde42300f78d151e0a6e029c8825512ce9530441f84bed19b40c2a061702f3909d03b024ffc3d889edfa1249172e480e08008422728b081702270f7197bb03dbf4aa58492825222ea90cb28a6f029c0259d09240cce4a9821204107e0502097da336818540bce464b0c03432b41291124e3dbf502ea129112bc150914ef05505ec812e5820022ea90cb28548054b014800ca80ca706550f680728808164211010493e920927027204b9512ee85d2441f82e582b7092fb4667216180b080c2a03008bce82300f6747806104a0cb2881702270249c25ca897742e9220fc172c15b8466721618237879fe094889762a6108267aff0a9e08032db8c46dc2afd17be15fa17fe195a0988259e113e45521b0c86c4467f01a080d28069926df05691eb8a15182bb48daa436b236bd19fc0682034281a500d02069a6ed70460788b3d07454f01524153409fe04ff8f1e115dc3d085e9603d6d0b740ba74394a1ca91cac8e5746db01b701b760dbe036d038ec0e6c0724037281ba87a963d5307ab3d4685d522a9c15540aab03f202efc0b428c6e2b8b04a4422081108081c043e11b50baa432caf4ed17940c1a060d819981e0e0412422f0f4442c5412910cb286221e96a1704170c0efe03d0019940824845e058b21625159e18861dd6f4ae76086a6e0b74106b4394a39591cae8db606dd836f80db406f2071d81cd81cf606ea112403cac0948b61a4209211787a1a3d11058ba2e5c172c35e712cf0430042d84b95113e236a175486594311017e87858a48271c23d9e79a6854a067d833dc19f43cd545770f3f971c21f72094886595e798f3c90882044204b303ae81d7e08db5b718cce9c708fce9e690f3bd71c21fea79dab8e10f1138e10252219650f4c0ffe1d86233391cfc8e7f43a021d091b6c06dc06dd81b801b9e06fa06dd037a80824845e02160236d113e551e78ee38e10fd907b179a338e11ff704a45e5621044088204420443812c812cc0ebf046da373d0dd086ea46db01b701b7c0e3b073f0389c1c6e0e571e5c22bb8796e38e10ec33c770ead0aee032ca2e9d0b740eaf5d8201d413f860cce42bf2ef0057d4f23924c08d2f467f01b4478f08aee1d7283d581dd607ac1e4f8e35c7b3c2ea90cb28f5e1e4b2315c0c580bbe02f10f0a43f843cade4a418e828643d6d0b7424af4835aeefd7788edee1dd604a4432caf1e90b820b8603d001f840ba48729472ba36d81b7c06da071d81ba80824845e02372216c2c4c3d5878ec0f5a458f381f85d522bb8787a8aa7055502aac1f960bbf1e360ecc07e74188878b607de42dd041ad2044872a46dd81b700e4a0e37039a0168515f4857c463701140617c175108f0055a1d31824d90f7c8694434b2118019fc0d0706c3035ac0ae2856405dd2184422d608db437421b701c6e2bea174e90225c4b0eced1b760589437702e5cb7acf0a90f48081e1e1c0eba079dc1291785685ba05d3a408922f60e5746dd836f80dca06ea021f1335833a06219d9807a687b33c218311016e8174e8e5646dd839981cf6060819573bf044ef811807832bb951e0d0ec59dbf4ec0c7adce4f93efa35b00fcf2373d0dd08ba746dd836d80db80dba037601c500e50072e0379037f80dec0e8702092efc4718684a445d5219650ba48b9705cb0259d199c889f0a982297c09088c6f0aa6846f0179c8abf02743b178597bb96825221965779c393e4fbe8d6c01b9e86e845d3a36d80db806f2037b0ef41165e05ba1dbf2174928e60b9705cb0259d199c84b4044f854c16bdc26334475030b8126c9ae40f790f4f5d820f5b9de40ef281efebb03762d0b2f1ddfbb7e9de3051cc7b3cec10777e3d6e08bc08bf020925269d7a430a855fc12911754862202dd046246ad00ba748bd8e25808248729472ba11780858085b06db036f80e6c06ea046da227c12ce92e545cb8152014ec0b175b05a17e8310c1291174e933e4394a395d1b6c0dbe037901ba808dc88de445d127782dd3b7e825222cbc76fc85ba08c48e238174e84124394a395d10b4085706db036f80de40dfe03750236d08a0089f02740259d0a7227ba764ebb711ecf089f76ef07295d9da36d8085843ae09488b9705cb0ed6112ce885a25d138f00209221680858085707ada3d3d0948bb3b02e922e5c172c3b58046da373d0dd08db6036e01bc81cfc06f604b3a54c111d4138071af04a445d52196508a0089f04b3a1bc91bcc8de7437a237a91b6c06dc06dd836f80dc00e36070381cb80e00074202740333909f08586061f82f3915740c2a0af904a44394a395d1b6c0dbe037901ba811b6889f04b3a14e4972ce35d0da286d449c0233f80d0a067e0697834b9c78c7df4727c8ba746e7a1ba51b6c0dbb037901ca0718684a442e922e5c12ce889f060f263384e33b02859786539163c390e07e701f700fd887a61d828e53dc9f4196519f60cf7067d01e981ffc1f3f199d3b031ecf3ae574c70cfb755f089f046da373d0dd086ea46db01b701b7c0e06071b8395c09f095b842c305d2825221b691b748db606dd8373c1c6c072906f38ead04b3c251d7510ea1608f0055a1d6d2265c24c08d2f434ca33f80d04069406b3835d81afc0681752f09365d3181a510d2c8cfe0683836181ad6057142ea22ea90ac80bba45e78184475600412436d236e91b7e8db606dd81b801b9e0e26071b01ca41bfe0e5e055f8ead0756a0f7703da213a0179c8c3f6ba10450226b089f0adc2236d161c174a72442eaa1e5604005d4aa1328132e12604697a1a610d328cfe034001a080d280d6706bb035f81af606c203408ea5c102cb94708e7224adc93c11e0336412660800894747b30e8c174c63a854d1ea1a5119fc067e06c302059091419ed42528309891f41001128e85d44d1c0e510102c848a02b2812690d288d2a434b233f80d000d07069781a880d4a068c069b835ac139c089602b8a1564177490e104dd0529d3dc48cd7066b014d02b7212ba0800894742ea2100408f0055a049b24e380d288d2a4695a1a5919fc068003410341c1a340d2f035101a941b0c0d0e034601ab81aee06b006b5815c5746209ce1d1982ee9747204ae444b814d008328a8e45eb0135814ae866c167709474252822d83f1885c406330b3b82ea22faca4ace8842ea417511e9eb9e407a72e88108f0055a049b21a510d2c8cfe0683836181ad6057142b2106d9cf2a205c089c0837041b01070347a840042ea22ea90d288d2b434b233f80d040d07033f036180d600d6b040b2118011b68dcf437421ba91b6c06dc06df037ec1bfc0e06072d039f80e100e370388813a00aca057142ac82ee917cc0bce5cf8a15200a4077860cb2b9e90547214c409f2855043100478866741498149c07a8431c8a1a9cd9840082280e758735a1a3d420021a5119fc067e040b21180084408db4209240646e7c1751175486594413011e00ab40936434a21a5919fc0d070230036181ad608db42b8a373d0dd0856106db01b701c760e5a073f0389c1c6e056405dd22f3c179c8abf08828e1b866741001735a1a3d434a233f80cfc081642111499820e068f5080085d445d521a510d2c8cfe0683819f81b0c0d6b040b2118011b68dcf4374236d80db80e5a071b8159472e615c6080085d445d523cac1ecc0f4e47a7a11403f3c88de46dd8373d0dd08dba06e381bb80e5c0db6036e07c9d1c0c0e3702dc068e07288396e040b212280aca049a434b2341c1ad6057142ab0156417748be605e72185857f4175117548826023c0156808248936445d81a591a0e0d6b02b8a159017748bcf05e7227185f3c8c3f027d214e414dc249a08c008db4374a1ba91b760dbe03940395c71862e9e0dd28dbb0394092b90b4a2dea1cfc9fea06db1fc8858d82b1c2b9420590cfc8681467f01a080d280699714108de423721178fa4c3d69163c14a5702305b82165040044a3a15182bb48daa436b236bd19fc0682034281a500d02069a049b2e3d424d416e05d3c15946aee85990ae30412480c86e484d30269c09a80f2f4797211407234b8d30de504a45b21a373d0dd08db6036e038180e0409da4547814b83d5027ba080089475c7e819490da286d449c0233f80d0a04780477019f81a5e0d2e040b212b924c0595e08008947431804aa925a01371492e84b0908f008ee25790b1b1c7138999b57049a836d236e923128db606dd8373c1bd60e36072781ca41bce074008030e305c61c2c6d1d9ce35d0da286d449c0233f80d0a067e0697834b86d5c4b020ca48651432084a0c955436d9b1ace2e070da06524f828317c198c9f85436b236bd19fc0682034281a500d02069a6d6d0b7a42e405d282e921291172e0967444f8236d2a608b0e059f15b88368a1b513db68cfe0342813280cfc0d2e3fa7094742ea227380c289f8c4f712529c1756128642611f8786d504749720c37a922f686e003a1100689301a3d8252219651bce0e560858a17045cfc194918bc063059cd117a1c77388d7121388d289104f842a489f69150a7378eb0868e84cf878a88bd0e0682ea231390c3441b60dac8daf434101a140d02069a70f908cf5c3e08ce836221b190d040685034c81a1008008947444781118ebbc1001128e86c4436321a080d0a06990342012b92136205a185c2bfa1b0c86c44363233f80d040685034a01a640d08dada119e88ce444781118ebdc2ea90cb286380637169d832ca1961195e8c6e2b470baa439e239e91b6c06dc0390039680e480b2e05e7218e0157416860cb2867c067b0cce857f2e1151c6c9474200d0ba748898afe8200224d90934b6b4421307b58697c502c4974147816de4da2128e896f04b58b3784a3a34bd0d308cfe034001a380d280d1b04672e07424d44625abc41001128e88ce4467a2238089075de128e909d088908cf87ff83cd81f4c381b0fb30f570795381c84bf045c954821eb9c08cd8791b748dbb6c2d0dde06f536e482ea22dd81fb4905067f3375e44fb813f013f409fb02a20151414f60a7f02a1047911dd40eeb03d503a781eac0f5e07b301ec41e5607ac07a723d3d09a0379244330ded90a9c05481bf401e29148c052107b3a1ea16d1c36f0420022dd81eb68aae6cfb05d4432cadb9824968f67467fa1a050d08b047029001a000d0406850f9f811800f5286d9036b01b1808dc8dcf4374236d80db80e2a0717838ec1cb40e8702bb07f0c199c8ccf06632408d17548be6032201868179c8ce74615818d80b8c1fc1139ca162525ca85b8021805689bd2adb9824968f67433f21a11608e0cfb067f01a146de80d67036307fcd0b740f5b455736ec82ea21e290c20379307b3ada386dee0f5b455702b790ac80bba46c321b1119fc0682036881b58f6243279baccdddd179e0aaf05732359d1ad6b6ee067f0341c1ece867e069781a5819f63769424d224d96d7e36b407ada1ea10b740522031d044f51b7630472045376546b3a35ad6ddc0cfe068383d9d0cfc0d2f034b033ec6ed2849a5b57093683c5229186eb2b6f46c3d040042ea22b990ae4855802b2060285dd43ba86e1888661bac01841babcc11d0f641ea9b2e41ea86d4c3663092581d991dd60e9e07ab03d781ecc07b1079581eb00f1484d01b9f0dc910a34371e06138c11c43d89f3f064f0401946ec10010ba88cef033d057691ece8dab436b216f0148c06800341035ec0d7206c405dd22f980ac80ade4557015601eb68b2b1b74ad61d108ed61a0800b716040b2156015bcb71d46139d9e82b20a4101ece8a461b87a309c608e856208008425056f22ab84c0c0f6745230309c608e1d9e4309040043d50d98c6cb80ae642b921560c66c17511ace8d6a46b5a33f80d040d0706c3036681b4e0bba495d0c4e869d8357cf99c2dd86c848cfa6dc50b26023036ce84fd821bdacb42c9823727c226cb885426d1d0ade42ea21590811c100108709b24102d124b4308367b85bb36218a3a0dcf85d5240191cfc874043a1236d81b7606e006ef0391c1cde0dea04a323cac6b5e8480055382aac177e063c0b4304a4436d236dd1b748db6036e036ec1b9e071e06f381c6411b68576044f07f0dae542ab815cc8d6746b5a33f81a0e067e069781a59b57c1269126c840044a3a11d811de4af218dc16926d56126a08008947424512af82002251d126c88ee0ca712bc8200227ec6cc610f01b4d8d9706d188ae642b921560109e205a0a8c15da46d5236bd19fc068503470359c0d3408cf42b921120111c44826ca817520b223bde6cfc94b54697a9d8034cc164478f415182bb48daa436b233f80d04068e0340843c04674d8fc4674d929084a2b7a0ba8867e4340a1a1119fc0682034281b440dac06c60328ad92c5dd4d9b5183ebc5e2496d99e1acea675467f036181b548a8608008ae642b922ad8ae4418480d02b06c539ba1a080c34a31a6bfc32be0ba88d67533aa33f81b0c0daa03080184922e4359d1ad68cfe0683836181b540da70328a490518fc73fa0800b4685a3121b4511ec47b665c6d4ca158c40ea08a0d8d265c6d4360c2435ac198d068e468fa1a4519fc06820342836181ad40d9b4eb7045006e78118046dc17514ed826750627215c91b348bee2b4505d4428f0d89817748bea030d362082ea22eac0bd0061e466f86509ad789468663219a0328410e5b0dc44d915744e5a10ee104a0b2235686c1705911ab436158593102282e402e990e528e5646db036ec1cfc0e7b0657ad80832c441ad2044872946dd836d81cf60e7e0657ad7f832c42ea90cb286480325355785d5219650c700c6e05e72323c66742ea90e5c0e7b0657a19610c94424a18dc333a0914d5520cb28a5f291506c64cc6a1a140d08492e3012b590023c8936832ca2e9d0e52872a46db01b701cfc0e8706672297c18dc3014227b05900ecd0a070a0104a4432ca259d090a8dea437001d08199c8c6e0b4304a446f381c1012ce8539045f04f98f7f214e44b3c1841ad1c19651bce8dea46dd81b80227a874262e505911eb50b97045f852a12132091b04a322c98174c93a4072ba10491b7c083a037508da82c88ed785931f3f8252288b408fc259e0d229b6b4342818681b36313a13fc1d9a20448dbb0378357a82ea234bd0d328cfe03410365c0d888a96133424ba1cac59a20e44072505970b47842b84c883b92d6496b208a876ae1092f45430499834a234ad0d2c8cfe03410341c1b0c0d9a06b5a75b94e2b585831f05ac82522a48153980dbb0251225191bce047e047f8259d1236104a128c847e44f1356c6ae50fff02d622d590ce02e3e0c82a4163ae011886ad505460aed236a926327fae10ec087a0825072e073db56488c4072e903306f2821d010f020942ea96ab8295f432c215d115d48bfe02f88bce8d060baa82ea219450ca486412a1b0bce431b0cce823c9f21823c081684cd048a024d41291448c102246dd836e80dd806f0073b825190944a2781a91a12910cb2acc251c7224783cce048e026281215174c883a039521b700e18353346638336c5fc2193a443214c20948b3cf1a8722c6820448dbb06dd01bc00e0c0e1702512d4490cf435151128352182a827778f7ac80bc627c04a442c801db81dbe076a03a481d880ec8117b1a0409678252213108c8c2c7876bc2c780b2007ec5a03877187b3a19e869348f2a05b50d2e46976040042ea2d3c90aa2055207d303ef80fc40ade46b3a35ad19fc0d0706d50369c0ca486515a7a07af133ac27ec4c1a1daa69a88ea6077781f6869d689fb130687689a6bad3a1698ad35609488faa5a6d0259d0de48de746db036ec1bbc0946447f840801f34ae513bdf2ca445478b945975ccbb1461034d3094907ae69a109674379236d9634c1291698c848004a3237790de08db606dd81bc8697a259e697cd306445aaca446dd829796754100155b0880662b9260d23c92cea452daca482a101ea976b41751176e06280314832f8197e0660075d81e100bb20cba064fa1b451b4c8da7467f01a081a0e067e069781b281a3e0d9a06b58d27c4c1a3b7e13f610df0f27231395284187a080085d447750d1d9176e05dc0314018a40c540cbf033003aec1fbeb107064fa1b450da48da7467f01a001a0e067e06bb835ac68f00edf5a0383f59155c0b3a456f22b99084a0414102d09fb16451e4e99f283ca8683c84fc04fd027ec14fe0f57189f0d18c0ed88f7f4593052b8ff9c19490ca29ff0462f831fc9c2cc11da22418c80ca486d143692369d19fc06800683819f81a9c06ac06c301aa81a2c0d6b0284228390a02b448020025d51190c082a040b2211c0848289e080084020202810e0baa440891b760dba037601bc0128c84a244750d0e0686c87494ff98e9f9982281983b3410010ba8848544130d0810c6406524368a1b491b4e8cfe03400341c0cfc0d3f0355035ac102c850844d7a2f5c0aca2b7a0ecc9ff31ef5040042ea2cfdc627c340c42a8815481f7c07e2056f2359d1ad68cfe0683836a81b4e06524a3e86519a032d01c294a2da555b12c2f59f90594423b094742ea2a3790b7c0b7e05bf81d601fce0fda43f424140155c134105dd21590a4f43a981f4c07da188281f593c4e07684593040894b4495a046dd823a81b7406f016f3a79d9260acc1209488542051d814701e5433dd43e32cf647cd4129167a687c947cfa40591b760de703880259d14decf4a1eaecf420aa08a5b59d5313e51bd0eea02ea2ceb10c500629031501ff90cf433c342c9040891b7689e21fbe85920811236ec16ce0dba037801c501c5c072e073b8327d128c84a2599201b45090c330b467f020fc1af40ae742b085ac82c9040891b760dba037801c501c5c072e073b82519094488ea113c0cc901754b30b440b82098107408fe041f876fc3b6e0ae7548b82f390ac232f005e78ce1c23c8338b1982b34b99c4a19e99c241fb1163e1dc64e72954505cbb2fa825221965660632fb0a5283ca8668a32fa425e013143bbca73902930a8a51b6c0e2f073f015d85904b34d59b22cd981d560f8f476bacd8916ce1dd1066787b487bf42c7c0e92cd6a1f9e8b1f0ed9335a07c7acc201dae8b6703292b8f13e3275c6128e8b1f076722d9c3d9406320ef7a12b90da48b87034002bbc1aee2cee1d9e8b1f0f9d0f6759818cbec294a0f2a19a2245ed5f2c1001094885d4597d21314130e2a2946db038bc1c760576058b21864189ca73706cba366919fc068206c3036381b4c0bba599421908664c06515894881687cf22d9cf2d41908137617e60948a91708bd8259d585e04c502620246c3bbc8ba6420921ca50e54883a041f846ec1b6c06dc0ede82b9d19360e37057da47880b0a7c2e175484124218312087e7a18c87c7c14703d4c19e87b3cb1c0252410010ba88551055303eed1f1c863205b3ae1f9895ade182522259d0de48de646db01b701bac0ddb0242a205c24a43edd0fac867a05b3ade7973d8faa8328a77bc0c7c0f9a4613812381ed6852c58a704a444af012d062da8678033c819e80a820a8702a28151862e82a9047b3ac5d5637e14a5195b0cb08659c8ebb6529040044a3aca5110fc087f04ad0256c198c8daa467f01a3808cc4ece08008409020501e10211e877646d521b5919fc0682035481b11957423ec128c8dde43782ca811b6c0dbb073f323882522175117549f1d4fc1a316c17ac0bba45f302f3965400946447d025d97c2c37791bbe86f04378a36d80db80dbb0370039f81d0e0e56039f32349915825191bbc8ddf437821bc51b6c06dc06dd81b801cfc0e87072b01cf864688c5b191c01ec80cb2b27f463716b9992da1eb864c407a8593c81ea8aed410010ba88daa436b233f80d040d6703408c9b50aa2055218278ade820023d6d16cc08f60f19820590ecc856502ca02b79155c3d6a080085d44268813481e6c079858c6850682002175164a63244426883cd80f30b18d0a11094742df02df816fe0fda485c0c8310b388be602b2035d953988cfe031f035e82d5410010ba8b23d42a8815481f4c304f4aed07aa066323d6d16cc1e33608f0659452d031bc6016333a1754865957f0832b9179cb178087c0c3c83f82333a128e84a442ea22ea911d408fa047d811f812ec04ba17c282f3917cc320c18e90c7e10a4a0f3607d301f190facb05819072316c0c682fe145dd2bc883c401da2141c8b266319094742ea216f816fc0b7f03cf03ef80fec0fda485c0414017748559059ba35d919fc067e06bd041a0206c3b6a63a40cc646d521b5919fc0682035481a041a9e06c418f3ac78518b6113d46dd81d105ca4aa760f300f8e03e42c1ac3c660b261d9d040042ea21421141c84d10f96a286c632a0bba426b02f5c102c8f5b45b3015957dac17511ffe06280315031581f2c8fdf5835028391aac8d57434101a140d8006bc02ce22ce9155c171621e05bfe09488659472d2396d0e5c8e5e587e036d80db80dbb0370037781bee0701070f01ca40e780e07070d839d81bfe0dbf04a32128911f408fb04bb012e80824af8502e8aaa750aa0891f0217019d8447c8cda02c10b39109d089b613bd040042ea215440aa40fa607df0c13c5f6a3e6e3db8331a128e86a943552355d19fc06800342819f81b5406b4035e0c5ec2bb485be05bf83f69217016720fac8768582c1e1a832ca297c2b4617465970c1221634317155210c6f199d2cb818240567c5a14251a0948865958a8a25d814be094646ef21bc11b6c0dbb073f03958199cb15d552105f105ed865885cb05d182002251d08e207810787a1001128e8470047301dd91476a406609ab10302d28aa416278313e423f025192b408dde46efa36d80db80720037b0389c0e480738059722da85b502d983f8c164822ea0ba742a821ca51b6c0e7e15a782519094488fa047d811f862182fbb4218010b9893c1fe516ce3f6a0ec08b671d5d0baa588e8164820448dbb038a038b80ae88ae745ed8560859384089174e8dbb0394a1ca90e280e2e039701ce41b6c06dc06ff038181c340e3b0743ad1a95a71020827404f882ea218a00c5219420ffc85b61fbf0fb742db07d69876aa90836d01c800e4c041242cb012402d8439690e5c8e5e46db036ec0dc00dde06f3836fd536415d82c6419650de0a9cc46dd833ac8b1c2ea90cb2b048458d0c2dd102e08fa04a3237791bbe86f04378a36d80db80dbb0370037ec1bfc0e06070d039681cfc06f6074381c401cac073e02a82c02c199cb01404bba1745179c8452044d011445fc291e40274031b8604c1ebb18270c13c160c05821809229b80f60074e03d501ec83b463d3e0cb2af851855a331c5eaa8c8f16340b2d90aa088fb033b079844a34c1596110afdd0593015a46146305044fdb0a282c8b07698270c13c60d43058085c0c15c60a0b07b184c22d9879d42ea90c44308448f182f9860ca8bce5834a39691cb6891f06db01b700e64073c073b2f8685d5212895f6029191bbd0aff02c88164860ec306a182c03d6960ae307a45b30eae88f18c1b960ca842260d3047e0637025191bbe86dc071381c90157c169260d810f060c91b6e0ba90b660f910b661fbf041257dda1b6914dc7bea16cc3dfe0800b061102d0b661f9f1b6b044706dd108ca89960a5aa11710d3086801a370b660fad0b660fdd065946672bf390e80afc846dd902085b3076c85b30fbb85b3077c9776aaa41608c89fb18238767d7a842c983b34c025102e08fa04a3237791bbe86f04378a36d80db80dbb0370037ec1bfc0e06070d039681cfc06f6074381c401cac073e02a82567d3d76300b04bba114808a2302603d9302483f42309c7b7c2ea90cb28cce42e8a25dd2b2e045102740c050179c8b0602c10529460248a6e03a72fed831b043e066f42ea914ee84f845ff87fe0657c17f028c431bc50d41965198eaa760cb2af50458d0be145ffa8cc717aaa323c596c88fb04a32b23c3784be7517cc2fb0424303ca80f5c074e03d90bfa520408dbb03880154114dc0b260a5283ba81e9e8f5703d51da397e40bf39199e07b0077501ea85fc0afb91f3711391755059105930bf61092005c8020921745220e1b6a5f76842217e801ea51eb49da311a9075c51aec1ea5146c1ea20cb2af064667211f81cfca910128d0659447d825191bbc8ddf46db01b700e0a0e7e038402818199c8c6f142f0412499c04948200217510aa20552056f283151acea6754339139e8251237790de08db606dd81b681b8c0e1a0388039580824855042e8a2b3c160c04324aa78271853bc2b3cf5642ea90c440bce472d2396d0e5c8e5e46db01b701b7606e006ef01cc80e780e7606f3836fc128c84a254d50a6b40824891f03272ce585d522eec5eaa2efc431b0bd700aa0af6b06572a7305240873c4251236ec1b6c0de706ff81c100e1c0e5603a2017453f8285820615813a1670cbc4421f00cde4b3e03a191d0e874446db01b701b7606f2039d0377c585e2f13128d0e1f438821b701b760e87073d843e0fe0c1965198e2c904675833a964c42ea90cb2a1f108ba876980aa084124acf82519094488fb023f010b8123e0490081122e9d1b7607294395237e80e5c0739073b836d80db80dfe0703038680e042f2e45dd8a48119d6193a1754865945e7244f5136c1ddf466d02778198e04e8167222fe966e41cf11cf6873e46db036ec0dc006da037481bc4082491a508d90681539ba1a080c38a31a0944a9ad0c9d073c439f236d80dc006da039d01bc4082484a242480247c32742ea90cb28cce577e239f90e808bbb06db036ec1cde777e0cb28cce473f239fd0e808db6036e036ec1bbc0e7606dd04080524084a25490864e87ff8b8d0128c8dde46efa1bc11b6c06dc06dd81b680dec0e870388015410a622ed442a103d7d2b3e8b1a03d501ec81e5407ae07abae7a87950b9e55520959f458d0bb2513f409fb04bba3d39113c1d9a080085d45762215440aa4b9b20ba8aea7431403158197e0660075d81e10196c06524368a1b491b4c8cfe034001a080cfc0d2f03570347c12eeaeac4613816447eb43dd9113c2e64076fa295d71e4251d5d1c2e7a45bf02dfc0eb00efb07f3825dd553aae9103f42ba600ca2861058db06d146d3233f80d040d8606cd0b95c6274165015ee2e8a1db50ea6077781f685cfaaa7619bc8c5b032921b451b4c8da7467f01a081a0e067e06c3036681ad6b9125ca22e530ca50c271ed70eea55b10fff078783edc0ffc0ff743f30567d16342b5344fd027ec0f78ae420ee32a9d460f0337918b6065246d3a341c1ad62b7a08008977422201144113c0412476fa1088296a08164467a105010547a620ba8861005dd22faca4f4316c183c337a0da28da646d3a33f80d040d07033f036180d3c06b006cd035ac3e668c4e48782478844f097782ea236181b5406d8095f8bba8368a369919fc0682069781ac0296a2a3a114c25de094888ea047d023ec08fc04ba1548210010ba8ad1157060b83d14762de10a528b8745c0e8551055303eed0c64065248e08b3a82ea23ffc0c50062a065b03f7d0ca486d24340035dc1afe0b3a42ce215e02e2c3e580f940f8e5c0f040042ea2134409a41eb51e752d9016820b71d0b22059216fda1508147607c603bb01f240ea2a3760ba8add916f08b79c5bd089fb076721db11dae86320557019490da28da7467f0341c1b0c0d6b14810bba877528e084a3a291c0a4a07d643e3218c8fbfc251d0b7c0b7f07ed21f250c64065248e0859c84a3ab74d0b7c0b7f07ed215649a0c1001128eadc916e5a11c411cc095704032901946f23a996cd427ec0c203b5e22ea1da605d3a4089522e0550420921ca50e548dbb0acf836d80db80714071701cb80e720e770810012891bfc0e06070d038bc1c760e7e0381038dc1d0e042e02180b4685b422d9d43ac03bec1fb49e271db50542028e0a4941f34ad4a5b308ea6077781da13c4e1f5a175491e41690a3ba817762d2c064d813a1681c1001128e85d4458d045d43b4c0ba748112848c0aa084124394a1ca91cae8dbb02988567c1b6c06dc06df01c501c5c072e0398839980e720e770810012890de40dfe0703038681c760e7e074381ba8090c0490042f810b808602d531696a1470190c1def4368a33f80d580d7a06c301449144e8bba4292811c80bf0290845bf847916a542ea9179e0bce568d01888220a0a77464d030fd1af4b5210b201d26128e85d45696a1470190c1def4368a369919fc06820697835380d580d7a06c3036a80d6004ae42892289d1774850042fc02d69097c0b8e080c0cc682c829d385d52443d0cb284e944f5814e80b148cce42bb248a818562bfa1754865945e7231e8220a0cce460f1fc185d52196515ce85745678a2f6c0ac084e8568404e9878783edc0ffc07a503f30b41d1634212302c80771829d273e95a9a27ec0ee28b2642472cfa07958b3f459fc1dde471d2cc21ecf0c9e55b11e6705031e17825222578597011750ed3015412b3e0f2b166e2ad885d522b9d0ae88bdb05e7244140bf4b3920cb28e5603a0045282e8c97bd48241820657c247c10be04f814ef06da06ed01049123e2c8914ef0baa432ca2519094488fa047d811f808248ba748112247c0e528dbb06db01bb80e720e7b149021bc81c0c0e1a0657ab2510bf42c8906638a77965c040891b7606ec03780b2c1128cac76040b889e0242c129112ec5682591e06f0039c839ec128cac54195d0baa432ca36e80de00739073d8a48108248946465722eec19b6a8ea0948ac9d46dd81bc0094484c40262ac98825221c401cac055044c785d182a821c490dc0072c0ba30baa5648232b9177631ee52408dbb553b0c4e533a89cdc3c8e90f032a1094642512a6b45450ac83021704f8842f8494825222e5c0b240ba64394a39591b6c0dbb071d81bc0162c8987094504a444a321424195c873c46db01b680de41e6712cf063e149e0a6680f62b13a0e5241ae09488e1e470fa1c411b6c06dc06dd81b680de407380378039ec128c84a246572a8e80824891b04b3a23ec08fc31ee09448dde46db01c140e144e96128e85d447ff8ae610a94054c07b30b0b516f605be05bf02dfc0eb00f3f03f92402919f60e7e43a021d090ff28db606dd81b80190c0dde06f503e7d585e8b7615c40fda84a32af942514a6d01ebc0baa47ff8b075134e09aa03d0a33ec200c87a6473fa32180db8079a470b0a2e82522175157c42a90467d840191cfc874043a1236d81b7606e006ef01c041b740dea04a32128911d42be515f381f490ec0064514d701918198c87ec45dd236190d888cfe034101aa41abe0699060f019a019ae0c2603de2afc00f989e67047d8967851b01421141c89ab028702779151c84500a5a87718643019055f24af8c2524ac8d4824a6bc81043ffc57860f5f42ea233ec200c8b7605cf01d800fe2abd105dd2a6f93c40064503b8a982c663410010ba88bea05f70aa5c189ca675056f220593c8e0aae021101dc529281fb2193c0c860320817511ffe0bba54822361919fc0d9706272337c198c8c2607afa4019173c0e7e473fa1d011b6c06dc06dd8373c1c2c0dba03d4a76fd0e9c2ba0028ca7a9d573884e10ec70f4f848f8123808249db21e9d05194f53a217808dc1d9a1ecc2b8447af0ae1d128e85d447ff816f816fc0b7f03ac01fc916ec05bc07ed2ad4d20a047421ffe0f5f42de2ad887af03cac55ae2a9044a3a175155c60bba46c32361d0d8886c6467f01a000d040685034701aa41abe0d6706b70365c1af60d96034c81a10189c8619066f8ad4456a68c8615a92ab610b7c0b7e05bf817000eb0108a4413040811b760e560835840d00fd08eda42ac294f83fcaad887cfa8e095a6812890de08dbb535504a442430ac41565e8c8603fc81d80198ca9ae066781fb1164e117b159d0259d098804c50f85a441c5d34251d09682123047d811f8095c877143e621fc5132c0a3652b329be43d70331952088ccf03090309814762b151590a379d1b7607a9480b1dbf82522ac75091c091f535704a443e2a1f391ed488fb0593814b03bbc259e1b748dbb157101f39164e4626128c8dde46efa1bc11b6c06dc06dd81b680de40e7e037b0395852c02ae4158021d6157bc1291198c861203d4a3d69091c091f059387abc4b3c1001128e84a445bf02dfc1f3e8eda45ab21238123e0967420922098102ca951021281195088805922a630c861ecf06411ecf065946f381c400e800cce4252212380a70096744bb055082b4a8e084a3a17511ffe0c9e1555216f816fc0b7f02e001d600fe48cb7156022f9817d40bee14e60313909448d974243033f81af42d5a0ba88bba46c321b1120a00cfe034103f690d480d6706b70363c1a8c2916084521f25529c89cf44e7240d009d410821db529b414fca286c0c8a0cc646678aa3c5520a9ae061301d991eb4859443d906594388039580e80055048a685d182002175117d40bee133a82b79105615ca1ffe3d7e080085d45536a1bc91bcc8de746f5236d80db80dbb0370037781d1e0dba149021d08128c8be605dd236190d888cfe03410359c0d32074e0a5a8a83c102c842214c221049146c08fe0f51074e54d5094654d684a282ea2a95c23c62a6345f502fb84ceaa77a0ba88bba46c32361d19fc068006b38365c1b2c29de46272158830f410010ba8aa221525025195398aa1c05f30205917748d86467f0359cf0cc2ea9547004a246ef2377d0de2a9cc46db01b700dc00bbb036d01ce00e7c04124657223fc11fc31ee0c8c04a442ea22ee91b0c85a5067f0365c189c8619151421310098a1f0b46db01ca42e8c129112ce8494447d0376d3fe8104a08008422040b2a870128caa0e094505d446ef2a7311b6c0be6073f03a381774a9a346c322a1819fc0d670878246184a3a12910ba8891b04b3a12d011f6047e032302ee91b0c86c4467f01a081abe06990a5a812b914cc10180f1007c882ea2a6f917cc0bea05f70a481189ca67506dd81ba41bce0e5614e28a730128c84a254edaa7900824891f03a929dc82522209811f40967424701d48f23c3ffc1d6c10f00ae504a447ff8a74c082488fa14d48259d091c1f420948842e048d8247c12ce8ecf425d046c85d5237790de28db60370039680e7ca476175486da46dfa36d80dc0073c072f291d82ea22ee91b0c8d87467f01a001b2e06d006272337c647417510d08a737434282fa8cc3412394ad41914e7f412910920a57252b4104a0b24408a094889464251223e812ce84c50ba30d864362233f80d040d5f06cb81a64189c8619532505d446d521b5919fc068206cb81b103c9e313a128e84a4432ca3319296a0ccf066b83339151c85310533033b9095c85cc36ef040042ea2196517748d8646c3a1b1119fc0680034101a381abe0d9706b7836580d3206b6036b03139296a0cc6466b818480c32295105472333c15d608ce4298814c8199c84250677218790b8c16061654408a1cf6292046070caf82092247811f4259e128e8528080c2319c0a1c0a660507211e8257422b808ac187a111c15ea0800a94805732209c1054057a528904004417010600ab00614452704ec8200210d80ae48ae642c0020b8232c1468148c0a3f02908a4d01ecea90446430f9f82ea22fa8189c8d9746cd233f80d040daa06d309cc50c840c7e032923e7c260c1f160a380a3b0777240583bb4124020942ea90e5c0e7b05e7232bd17b432ba0e528bce46db0e5a82e4290f831d01200195c8946439f21b80378c36d86ef47c3c094885c80a5421240123c1eb112cf06460b59086f04cd092f82b205ac9463a196946fc159056f4a3d4518e93c44368a369919fc068206bd03668189c8672066f8b5782ea22eac4bde86120334033580ca486d246d32369d0d0006820683835981aee0d9a06b581670189c8ab705f58ade87ab28de92f385d483a701eb1462c17510cfc86814342233f80d040685036881b580d8c24c7177505d4433f21a054e6e8cfe034102fa80c3406d1036b250892d6a5b2836b0cc68a52810010ba8a73007b3a19e84edea89f46d5236ad0dac8cfe034001a081ace0d7606cb81b380da20d7b034081b10189ca8004200217511756288d05f582fa815bc8c9f4415819a018d68598040b2211c2d641751501e8bab14478175151228bea030d033190cd00c9f4368a33f80cfca2424e6e10f00ecd288d0795a86582002251d0ba88a3b12f7a7af925a02606466b819680cd00c26067f078e80ca48d2f06a701ab0189c86d246d3a2fac0bec0bea03400341c1a7e06aa06b582b791056081644d78211c3ce29f2a4280a11e8144e8a66095d040042ea2a12850488642028e097bd3d7c92d00328a98190cb40cfe06d3a78e81a9c06ac0683831390a000d6b05f5817d8144c8ade4423820ac40b4100121f80c37133a831391b2e86cc46cd233f80d000682035101a941b1c06c806cf0369850628c260663231f80ac80ade42fca20acf9341751139c28294334031ad0c289ee242fc273582ea2327d0ca48bef053d09e6940da1868198c8ccf061302c984f0407b10ff08f4f933a89cdc189c8d97467f036380ac80400456f220ac102c84244933040042ea29fd84cea273706272365d0d988d9a467f01a000d040d8606bb83698177485e902f402b79193e842505a70205908280b3a1eb7040044a3a17511ffe061907ada9f290ab20c1f0308017a0198ca51d066f8339818740ade464fa10940da286d246d3233f80d000682033f035dc1afe06b00925843c0102c8414059da171512d404b80547214701476078a47ad216444f4c1d9a080085d445dd236191b0e86c44363233f80d00068203428359c1aec06d10353035bc1af60d9606a301ad80d08124b087809e8d15ac0425040b210504f4a1f9b49c3814701476078a43b322c983f7e56720cd00cd616770400456f220ac155c0816457581088108c0847021209cf10cb40ccf0334030983d7c8c9f44e7077bc14f40a3b031f013c80c3c8f5a42c0a17180ecc859403d883cac2928277c47c3a1f451eee8f974537014b0fff41965199ca777429d014e07bdc7c2d19dc8db60747a373c0db808de46db948d938789d884eb43d6e0ba88beb05f5018680ae48cc646b5a19a01a0e0da7193f0daa436b233f80d040d6706cb81b1048f0313a0ba8a74f02b92359d1ad6a675467f0341c1b0c0da713a10bba8200217514e8e856605f5899d44e6e177415cd05d445dd2361919fc0d67301f061a05f50331918bc327e199c8c7a23790cc643390337c5ad42c983efa2e9a0cfca6bf0d030612055702b794af299d60c8c1f4a165e247f133701751183c26901365219e84e1e0bba5384836190d888770076f033f80d040d97036701b440dac0c4e5367a18483d7c8ed7428f028ec1d8e8ece45bb012000b2256820ba88c1f02f4817a015cca51d4ceb040044a3a12910ba88bba46c32361d0d888cfe034001a081a6c0d6706cb81b380da20d3a034c81b5815cc85724627215584d9e866806130184819ac0cd70f5f2327d48b48a86053d014781476082e0417812e4095c85a802d4812f0164c09864455011b91b9e86e846db01b700de40e3704b3a459415fc0fd703f5200b866327e6d19be0a3b06358c9f82ea21e981ff60ffe03b8a9a544d760bba535c036190d888cfe03410365c0dac99be0c201f54134887ec8200217511774938706c32361d0d8886c5467f01a000d040d0703520359c1b1e0d9606a301b580d740ae6466322cac0c3806721257a2dd8211487944417020bc083005580b97293790a521852184c061203f6245a40b2898ce0ba8a67746230186817d40beb02b92359d1ad68cfe0683836a81b4e0cc64334030980c240c9f03de21fb11ff60ffe03b8a165008a098ce4cea05640ae50d6746b5233f80d040daa06cd05768627496a84c0c07a607fd83ff80ee2a6634aed21b590d0406814c21261a060f0993d4caa0c4e46cba33f80cfc124b03ca22dd8423a8594125887ec82ea22fac0c340cc65257a801931a417514c8a07ec43080309c177486c6434281a10249698320ba885941310233f81b2e0c4e5319a7d5017749387036321f110d0a1ff6034202e9d24960b760f2904a4446f2373d0dd086ea46db01b701b7c06f2073f01bd81c6e0e57057f21749174e8b97059f054c04b3c17510cfc0d86092582ee90c2287b20ba88ccf130a8307c32f0982e4c100c4e46cba33f80cfc124b03ca22dd8164c8476164c87b2184c0612125e21ec861b892543e2410010ba8867a12f722eac4bdea5f345f582fa80ca286d246d3a1a001a0e0d6606b582b790c24082b156f0c4e46cd21a081b4c499e25707ffe0ba8a5ad12d9219683dd81ef412f202ee93f361edd1b0d040042ea24da40bd0061102f5019490da286d246d32369d19fc068003410341c0cfc0d270350035380d700d7a035501ab80d600d9a06b58492c16560c4e484602b790ce40cdf021282059137e041405aba96ec3e5685083b29094752dba7651122e7be2128e8501048d2283c094a295e0ba88cc64f5f233f81b0c8a7a0ba88daa493a06d68543829e814fc24791261228ec0a3825a00ecd101c48c504a2820021751183c258b4415817a4495a8d67435a235a919fc06800341036181b540d6606cd02ee9156e8c4e4309245b92b4a18400c24257452bc831391b2e86cc46cd233f80d00068206d5036781b4c0cc64635831f864fc175117d6061a056f25c046634175146a40bba46632361919fc0d97036701b44189c8c6b4a2d05d4526d2957d186c1ea342b10307c15bc8bba48e98d678200212910ba88b26128aa2eac183e05e8030889474496c84011296033191b568dae43400341c1a3606a10353036581a8e04e0030f2273813be04f249c5a22a80978046e46e7a1ba10dd48db6036e036f80de40dfe03810395c12ce8f2b08b282e9d16ec0792078b213a40a5c13ba19be0672064fa1e290da28b76067f040710d700d7a06dd82cac0de00b57424304a286b3a35ad19fc0d0706d50369c198c8cdf193f05d4528382b791ace8d6b467f0341c1b0c0daa06d382ee917d4061a092a0c9f8200217510ac2042505f582ee91b0c8d874362233f80d00068203520359c1b1e2492435081a981b2c0d46036b0209c105404e0126f265a4139c04f24455011b91b9e86ea46db036f81c760e7e072b82e9d16ec0f2703c9110384e78187909d8065a0c2905d446272365d0d988d9a467f01a000d040d8606d5036781ad40da6056f2931c17748bee064fa19a0635c1751183e05e80663231fc64fc1e981ff60ffe03b8a1e5116ec92ee0b281fb2164c1f45100401f49146c1f32495a07a603b8a1e5116ec92be184e0b2643630b260fbe8ba782002175114762492467f019f80d700d7a06c303638102c8b2b02128211c08480ade524c017a40ba88bba432085f982ea2925117d416b2164c7f860ba885e91775040042ea21a280d640d97036701b4408708c4e421282b790bd20ab74309031ac193e8cdf05f508d486634231c23c623ab123a891050f14851e1ecf05d4457325f802b94251d0cf40a8702a3057690f288daa436b236bd400c886f067f01a080d0a23c2034701a500d02069a09db9120820022b994898882e0b5b8d8685dd218686634175115cc8572455ba2fac23a81aca088c08cf43472347d19fc068206c3035a8080085d44573215c920d4082e05dd2233d17d6069149c90c4e920c01e5147748436121ca33f81a5e14b5486b0d6706cb87af820d47ffe0ba88d86121302b991ad48d6b43410341c1b340da70627219450ca48cdf05f51f2082002175126d2082e05dd2233d1a3e8691434101a141ad40d9b02b922fac62741001128e85d444cd021bc47841e47062728fb447f48cfe033f035781b0c0daa0bf922059094a23fd42f484c8017748572430d035a9198c85363cfd040048f4a1098912c1001128e868e034a0359c47ae88ce4467a24d90ae484c10427825ac879c175147c40ae642b9217a417d6132011e526dd019fc06b2156f0d6746b5235ad19fc06820683819f82fe48d1f034b07328467c251d1a2e068e034a0357c1ace08cf449b22a3915cc89d704b5815e4226410010ba8867e06c3020591774848902f4922589b702b991ace8d6a467f01a082fe48d1f213705d44f270791c0ca48c4e4334017a0fcdc1b451b4c8cfe0341036181b540d9a11508c4e825222ea916ec22f011ca22f2c1ffc8f87433d08e7412ce8539117fa12391cac1bc91bce8db606dd83778128c88ff081008c003e8c8e341e56238e5116a36ec1cac52be232212920948a2fc4240023fc46988a8f11798259d0de48de646f3a37a91b6c06dc06dd81b801bbc0729039903a181c0e0730073b036e80e5c0742025128c990a740a6e0795810490920085f0217010c0193405d145d5219650c440582027c21838199ca34e05e721824300c175146a40cc643228184017748d87434001a841ab409bf144f05d4436b21a080d88408e18ec122a273b04a445d528c8812ce86f246f32379d0de88dea46db01b701b760dbe0370037781c3c0e0706dd01c000e8404a242a828c99466089a7026a027bd160e27ba17548659420927a5110be042e060d027b909d08a5e3da5121e4797819e820408c3a4612121e4797819e8445a8dbb06fb08c3c09448dde46db01c140e14073a028108c350b9805ca0f08a30e824708c007bdc128909908dde423090ec9182888b51b760e5645e307a6433d08bfd091c079a4f021def825121bc11b767afe0948894646ef21bc11b6c0dbb03790395845e2259e0948898f3cc90b970ba3047e04a3237791bbe86f046db01b701b760720037b0389c0e480738072b02e9d45b88baa432ca315c18b42d1a45b49668165d0baa45a3216890be222d204bba107815ec2afa0cb28cdb052d063c8677815283b681006473f239fd0e80874146db01b701b760dbe06ef037ac0e020e26071b0376c1c0e071e06dd01c000e340412515a22dd808fc251a0fe2a2b145cda2ae8251240800920898e3c5a0c4e460f018643d24057602310b169151a33ec7b3c2ee90c34313a453a85bc1ecf05d4430e030d8e734307c5dd4129117548659513b83ddc0f6c0f2e03de22918448c102246dd836e80de00e770251289e8174c87294395236d80db806f203860259d3bbc848e048f0799c0a608cc7066d832b90cb08bf60c9d04a442629191912804a4825222ea944ca8554055503f2c1f9c8a460811236ec0de004a248bd8259d098a098705d325764394c8971148c3d9e09289e330f1687a512bb40619189d0abb0b452246079583d9d0948a2480811236ec1b7406ec037802519449ea22d232304a448bd8259d3cce1dde4242a20e9121c2ea9444819660948873c5111116d825222a3c14bc052c111b919185d5219650cb08cae45fb018b019d4193a175486595111088a1445a8dbb08112315c0c580cae1ffd0dba037801289128c891b20d90f6745d52196544328c5703160cae8252239ed0e7c8dbb0370039580de20ba6426284a2825222ea90cb2902246dd81bb00de006fe039c839ec3bc004a244a32246c098a048e04c381215174c883e0394a1ca91b6c06dc06ff038181cfc070206672276d09d2a1f60657232bd17b431ee0cb28c8f033a0139827d41938657412910974094645d3a452c378486c50a9c0548054b087000f4c079443de23f380a4221c510eb2227811bc86e8437521b701b7c06f6072b82e9d127c25de43a2893b0a57081cd260a4b960948901c46dd836e80dd806f010db811b93b4404124242810b825042dd820388dbb06dd046e5039c29183c542ea90cb28cce45cb07c2d187c06202223083f15f50dcf4375236d81b7c06f2072b9ee885d5219654348218d462b818b01e4e8ffe467d816f020388cae46dd8e7b825222ea90bc80bca07fda1e4919f605bc080e236ec1b7406f00251225193ceca12306e7a1ba91b6c0dbe03790395c3b70259e0948a15810b4086110f1c8fce43ef233ec42d4858a42ea8cfb080321e510fe28e7e43a022dd81b6c0dbb0ad02373c1bbc0dba0f3b04a290b801e510fe28b76423b06f0405f216a0811236ec1b7406f01017878a82dd016f078fc12910f4c8f3b43c4a33ec16ec10224ad0236ec08fc06f008dc845ec0944846e44c38967859788170428e881a040f01e990f128cfb02de040892b408dbb109181bb0090a9dde0ada9b559098878a8567830fc2c542ea90cb284e9053ba276909dc9da10617017c019b4041242bb02f39192c0acf0acc8656822f011803b72104a0948a12147e7233ec0b78102248ba856811b760550437801289098811914252212e8facc84600f788cfb02de040892b408dbb06dd01bc10174129142109006473f21d010e848db606dd81b801b9e0dba06f5011b911bc9da2044f100d8252219654162895e025a022783b3a08de46e7a1ba10dd48db6036e036f81b8c0dfe070d038bc1c760e5a073f01bd80e040e3703888395c0aa0a0b346638333c0ba4897745d3a1718093808fb047d016f008248f0f07db81ff80ff20ffa03b0047ac08bc20ba44ef829b80fa4a0d203f622c7906642ea915dc0c2e057f27ee10be4277a0fd885760557083150ac20432427b058a84a3a2b791ace8cfe0697835e81b5404ae46632245c0c8a2d6a175484e9053ba276909dc9f5202f80bce832ca7694667412910cb2a07042de082204124046e4ed108278199ca0a402a82803870f412910cb284c6033b0259d3e961bca09488e7e43a1236d80dc00e1e06f501541098c259e0cb29fea08aa9ffe8252219651b9e86ea46db036f80de40e7e038887bdc4b3c12911754865943110331c40e214ae1039a373d1b6c06f20717838ec0e6c096742bb07b38172e08bf058b27b502c4c11b93b444c8a15dc8192094890224ad0277781b7609674ece81bc00de484a246db0373cf3b4129122d208de48a60373d1b6c06f20aa5896782a60815c0f4c07bc47e720139016216e020449ff108c4836ec0dd806f00391039384084204903c70165901e412912b40a02f44bb0206c0f6c852c090b081a079721e250a5c052c024295a0832ca80bc1e2c8a5e02970333922c4064802e4811b93b440b5f421704128ad021289237279da0948a01642de0408922ea1ff10ad0236ec12ec06ec037701bc01cf604a248dc811b911bc89870217020e8092895ad090b0f1643c701e2414bc80460c2c2f3a0cb29f3f0fbe950a86db01b680de440361f9e8f1e47c7a120016ec56821b5486d6467f01a081ace0681092585728fcd8c4e8f670154132248711445d836f8fbcc2ea90bf8139a0e5290193f9d06dc1b6f1fce174f10ee1d0f117a1cfd05d44fe3a17510c080c0617751f250ee50e7e43a021d091b6c0dbb03700373c1b740dea3cf7046002372373d0dd48db606df039f81cae10063f8906594fdf87cfc3efa10062a15040049c0212693db688ef2baf0729472ba36d81b7c06f203751e7b893c87b48329219450c6247422a141966172c0620162d0a5f19bd05c60ba50baa44d3813501e5e846002372779427c419653e7e1f7d0803033393f5a046e446f2118008bc1f491efd04a446e7a1ba11b6c06dc037901bd80e700e8704b3a4594174e8cde4a9822cfc63d41ba43d56889f11bd05d44fc8833191b5486d6467f01a080da206c40f27865182ea2186819be0bba4fa386518352836a8198c8c3a053504f4827021900673c36181b547c42080089474238011c8507419493d2c283a1cae9f7846df011780dd411ba0e528e5746db036f80dd4046e446f222fcacbc10010c6406524368a1b4919fc0680033f01a880d4a0d4e06d501aa80a0205064f388283d0a780a4e0663223d8139c0c3a3e8d11b911bd0da6434101a780d607cce0c22061022d308de4aa2a373d123e045e06db03718aa7c36d80e52174a089c089f2b3111c01b0d14a7102d15a04811236ec20408817041d15458252239f90e80874246db036ec0dc00dcf06dd037a808dc9e6c201d094747ff81490129e04aa04cd9d8c84a3a1494280c7ca448d4317c2844251d12f44af623727b820848205a080089474238011c424c4245824c417511b0c0daa3e0d040044a3a11c008e414160ba88daa436b233f80d0406d10362019493e0019463e0a331a174c91070de507a9451f07a8832ca39f81d1c7b06203892e63da3123f177505d44329219450c620c7e1775063103210bba832ca1c400e801ec00aa10db6070f0550852784ae8667229d82a8445b470f434bd0d348cfe03428365c0da20daf09560c4e8338833980ca291d1189d10b6174d04a448bd8259d0a7211783baf06a506d51e6e823722379117652362702313a3ce436aa128e86d149c0233f808ec6b4619fc068e119d0bfb0c43045e291b0620199d046e4ed1022ec209414e4117c05504ee9846e8697a1a6919fc06850368836bc0ca48651462f126886770cce852f0cce8463154a8368819a03294337c92a423e812ee8452022881e71184e1e5a11d408fb03cc228ecf4cc16e423121d9f08250acf04e301188219412910dd20de72b8f08be12cf0dba03780104911fc24fe0ac40ade46b3a35a919fc068206d503668198c861c189d063203292283d0da486800d55085f021704fa8f44825dd127e845204530104909d0085f021709ee825222ea9097408fa057f21049157e85f202310277809d013e60d040cd703580a8e8252211b911bc88bb045f1594823722379085c083a08250cfe0d530a3b062f814a028343319187443d6164c046e446f211781134104a09448946448d9011825221310094486f046dd839582e8c175118fe061a09200c9f86cd278e90d040c7f2b4305d44f10078cc198c8c5e060f8327d17d42eea080086d146d32369d19fc068206839dfb82002365d1b348d9b467f01a080d0a067e0697835a80d2277de198c910d17750d9746cd233f80d040daa06d30473c663436a90dac8cfe03410359c0d02786a1b2e8d9a467f01a080cfc0d6a3c3505d44ef6819450ca48641031802ee91b0c86c6467f01a141ace06840878180f8878015942b941d990b201e0c03e421f153bda77be1754848e0517a145917fe193214761dfc0f02077bc0ca28f9e431f01238517c1b451b4e8cfe0683819f81b0c0d6b0878194183191df0833f034bc1a3e0d6b040b243c0296a0572442788ce8368a48bc6d3477b432941470190c19460da28da7467f0341c0cfc0d8606b5843c0baa444dc6e7c11380afc92f711bd04e613dd10f8063d913d8252240891b7606f002512131409880ba642a821cb10dc01c4a0e228dbe0dd509474319019490da286d246d3233f80d0006820697835380d5406b00257252d4149e047a09450a8e87b3a28ec3d442ea915d49db702f60bce82749da182628ba685d522b9d17ee2baa3b64401a25a0492209488e7e43a1236d80dc00deb06f50259d08a208fa12ef0cc6461d04f488bd06da832ca19d82e94478c3b34226c46f420e8107c276a11f4568213fe3d3a094886da46dd236d81b760dcf06f382379113c259e0ca286d1467f035380d5805000a2311eb23bd09ff0ecd0947452383edd0cf42a3a122c0c86024d25284328c327834ca1b6744fd875f836aa6cbe1254099a03d91d7682002251d0cfc0d2f0ba2881683d4a28dc0f540eea03a71d6d85338cc68717236ec1cac68361e541cc0429f014c814ce0a660eaba21bc0f5c059003d80757d19fc0daa2891094743470233d111e04ae434d21a141b5e512239881ccb043783d5c0b200947425221eb839e41d414413010491b748dbb06f38259d096804ae434ca1a080d88174f36ed040042ea274a4102c867e467fa1a050d088cfe034001a080d0a068e06cb8346c0dac06c604672331908b8974f06272307c186c2eea128e84a442ea22ea909121cfd45f30742919fc0d2f06a701ab0095c8500025a0289912ce863e05f502f9c0de48de74627236d81b7613be439e01cb80b640bce431c8cae84a3a345c0d1c06940467a24b912d604ae422621a690d0a0daf03090cc684a3a73cd19fc068e034901a50119e849a4497225ace17473a02ea410010ba88a1e0e7287351109c09bb046721a3919fc0d8606d5043985dd41001128e84a44413010491b748dbb06f38259d096804ae4697a33f80d1c06940467a105849741751385a85f4374104a4436d01bc80824896744131b3c8e2e8baa82002251d2136096b040b21224497412911e8c07c24dc887b98e5da1eb80f600f5702c8175683d703cac0f60059007ab8726510d612284433819f919fe86814683233f80d00068206838357c1b2e06a106ad01b580d5015da028002a3939381ba006272144519ae4aae35a085d442fa09bf8e2fa71a8082488260dfc272213902888f02948233d0d1c8690467f0341c1b5406b10aed0a8e820021751374089bb04270233920de1a3a0800894742ea26fe10be81c2d424482138119c868e468fa33f80d040d2f034e035380d580d2b0257214000934898642d305128252236e91b760de704b3a12d00b201bd54ba7a46250b645f4617549c5744d3013501354081a0797a6e107974129138249c494413010491b74918946dd85d3d0b2005b206f38259d09685f460800894742ea270a10be81c2d4244821380c4a08ce4347234791a3e8690467f01a000d040d0706d5034981a5606b10aed01269125c8a8e425b016d023e41001102c89bf467fa1a00350c100137f08b1f02c701898383a0816433f233f80d1c0d5f381d0947424486a7919fc0d17034701a501abe092e4547212d8e08c1640deac113008c888ab37d9040044a3a205919fe8681468321a000d040d07068d835680d3206d60354057680a000a8e42882243c08b804ae44b7046484a3a6fad09121a9e467f01a380d2808cf4467224b91156096b0d5504ae82002251d102c867e467fa1a051a0c8cfe034001a081a0e068e06af835680dac06a80467a57680a000a8e4288225b8d4241291379888260209236e91b760de704b3a12d0dbb41001128e9baf0ddd2243c091208164879a19f90d028cfe034101a381abe06d60467a576812dc2a3a128e9a9e467f01a380d2406940467a1269125c8b6e04b5847c8200217513740842a0427026ec119c868e468fa33f80d040d8606b502ee90bd215c2080085d4440b219f919fe8681467f01a000d040d97035081b58137e95da02fb0c4e827f0154127e40e1e46db01b680de4070502092259d140c04d80240850a8252213f80aa093f2070fa5775142c86dc031d0375c0e040907425d09da825a09678c04a16c8811410010ba89b6b0467a2238102c8684434281b18811c17510d1c8cfe030811e0825226d5c0aa093f2070f21c451b6c0dbe037901ba812ce998f425221d952bba84ba11bd09f70d9d9af9825222ea90cb289a604d501e250b78162b04b3a1bc91bcc8dea46db01b700dc00dde070781ca41bb60742025122859174c8494463795b6825a10f383a703ca81dd407b203d4a6a6d0f5c0f5703d503cac0a641b2c03c526b550b7869fe12540a370d8d220980ecc87b004ff86c887a7419f919fc1a2a0ba8886a0925a6a650d0884dc034281b18836c1291082486da46dd21b791b6c0dbb06df037dc1c1e0de707070259d140c04b40437021a8249699804879a19f915b604ca0487833f80d280498447501429142e863903b3227fc26d41291359e074e079503ba80f6407a94d4da1eb81eae07aa029906b55146e0f2b0209236e91b760de704b3a12d0d71c4c64cd241d990f6009ff07a7240890b6405ba0d5f23d6d08f0198d048b06691263212660f1485bc08c483cac209434bc2574245828842068104c07aa03a703ca81dd407b203d4a6a6d0f5c0f57029906b05146e6afe34fe85bc0f151a7f42d9016e835723d6e1d8e89fe1e2f04004d5a86ab935486a6a0800848904878205921e6867e44cb9a368d4f233f80d281a83434c21a650d00068206ad0353cd4e419f90d028cfe034101a500d324b021a9c06ac028005108cb6876684db88168200220590cfc8cff4340a341919fc068003410341c1abe0d5a034c81b580d5012600aed01400151c851042948243c879c1265093488ee026510b5825224089174e8dbb0394a1ca90e0c0db6036e028180de406f60ac88259d090225de0ba887a9477503ca80f6407b003d703d5c1eb68a370d1d8bba82522286c33ec09674379237991bce8dea46db01b701b7606e006e7837781c1e0e1e071b01ca41cce0e8606ed838581b74072e03a10154113ee19fe020926800174e85b202dd016e009241a3903b3227fc341452de184e3d6a126c88ee334f198d44cb9a3884639a3486c32663519fc08ee293f0baa42c801d380f148eea079501ec80f6007ae03d503d5c1eb6899a04378683909fc1a1307a722f390c7204d9050d223a8342e974f46c325cb919fc088f2d6d18094c07a223c2de835aa192c479617548568464b02fdc32b45dc87a7c2ddc5d3c3038181e2f3a089c08da432ca1749172c0b0e066722be92a9a083f2a2305bc047f094685d521965134c09a704d502859145c8c6f2bc904b40b81a5c200b6405bc02dd066390b200b1e33b119a4498c99a78200217510d020689035f020590aca057142ac816680b320bba42d6226e8184c0c87042b2331908b4570a0ecc8f2b07ad26449113e09ff0ce08104909020977437b237b91bde86dc06dd836f80dd0072a037101c241c740e6b0a8a08da832ca1b691b748db606dd8373c0e520e8603a0023690ba48b0e05cb058992a9a333a08008fff0245024ac102c855a02b8a2d3c166e8b3a433485c5824d224d909105752128e85d44697836a80db004ae49300576809100534024d234ad0d0406b00547214a8198c8b8e061d0339d190e41b632241d9a32126616128e8d864362233f80d040694034c990b83630bba8cb621ea81eae0f2a03d903ba80e9c05d44cbb21814180e078a43d802ee92070492e0f14886e043501d380ecc8f2b03d706449276a09fe1e9f0f2a077501d38cb1436190d888cfe03410365c0dac108c2891078a43d501eb8080085d44ca7a49811a5e8699467f01a081ace06c403d9052943282855102a90adf82ad0ae683d9194c823c01568aeb43d5c128e993c0257234bd0d328cfe03410359c0d8807b002ea25d3c15cc857242f49750824401ec0323e8cfe034a0359c0934892f453d010011e560f5b43b326449301e847804ff05d3d180e0f4f46c3a1b190d000685069d035ec0da006840ba6081686c3036a82e9e0f2b07ada1d99301e8d6a434103668322489fe087a0f4f82a8238790e228db606df0565c0dd4237a095c9260320d08c70c8283ca8c764122024d41001128e85d442a881548154c075403bd03e981f7c0f1b44cd021bc15be8d6746b5233f80d040d2f06bd0347c095c88ce4244013085ab463a910de1e2a0800894742ea262b90c5006290315032fc0cc00ebb03c2032d81e4c8fdf44cd063310d1c8d1f467f01a080cfc0d2f06bd034ac095c84880497a16b108f00565102d040044a3a4721119e98b4467f035d81afc18790c5d8205921e68cff44bf013080d000d7b16af048a02b2822ac0b58909e46bda1a0034c4251d1a5e0d7a0257225f809842d5e080089474c190628108e0047103c081dc90ef8899a0497a5d950d2891d32e9f187143028301c30e6174f46c32361d0d8c8cfe034001a140d1c0d7606bf01b381af606c2036801a100f5c040044a3a3ffc306884aa032e019780f1887d6463503238133411c84467a61e4102c848a02b2822b8a51c10011ffe088e0417010580b8a2cee0cc20662306914a504a3a619d0b7c0b7e05bf832dc197607904bdd8fda82002251d0ba88fff0c1a212a80cb8065e03c621f593066899a06b3a1ad11ad48d6b467f01a000d040d07033f035e80d820d9f06bb835fc1b3c0d1f06cd01a58119e91c84c1f82059111c082e020b01714167685e818d505d447ff812280aca08ae024d22e3c150e0b5a462722fa864745e94c144603c3eb43adc1d5c911743472347d19fc068206c3035a82e9e5d52080089474be98529430120789078fa3c5d301e8d6746b5233f80d04067e06978347c296a04ae44672233d11560816422303c5909fc5ef208008ae642b925d510ab405652073040044a3a26682fe48cfe034701a480d280d6708e42233d15cc85724427820b8102c90f34342225f80d0a092f436305d5023e4251d0ba8867e0697836181b5404ae4aed05f791a3e8691434101a141ad40d9b0573215c9189c85e905f58bba82002251d239088cf4455825f8102c882e020b02b99244024be2fa207b02e9f040044a3a36190d8886c6467f01a080d0a068e034a01a640d0814b5025722339119e897e045582059082c092f0f1516d00aa1040042ea241402ea88d67435a233f80d00067e06bd035dc1b3c17a705dd231a80ac80b3645ab215680914205a0ba88bab20d1040044a3a277c2ee685be05bf02dfc0eb00efb07f382558196e079047ed226682f0610500baa2359d0d688d6a467f01a000d04067e069781b201a3e0d9a046721158102c855a082c10ae8200218142e9e8d864363233f80d0a068e06bb01b380d0808ce463501158166c855a102d07b00bac226682eb417324bb284779222e868e468fa33f80d040d8606b5175482002251d08e004710497a1a510d2c8cfe0683836181ad65d520c0a0c072e89074c03b9047792dfc5d3e0ba88ae642b9215640ac82eea0ba8860506038bba82b281168130c8adf45c701664191c16b2115612ba0800894742ea22ee91b0c86c44363233f80d040685034701a500d320684088b8437d08e00471125f077c075703dfd23bc1db2128e8d86436221b1919fc0682034281a500d32068402572498024960488125f0c6f19bd0baa42a824fc81c3c8e1f46db01b700db40e5a037b05c49134e09aa2ce30baa42092120412ee883b050d218e418de0ca60af70bce84fb827e80aa08f4e479596d08b3121eb0b79c4ae46b3c16447dd41160467436190d8886c6467f01a080d0a068e034c81a1086fc172024944708467c5a64175486594b70a2698134e09aa0b15a24a82cce8dbb072b01d000ba2967146db0383c2cd2285a0cb296ce439e239e91cf68db6036e036ec0db40e7e037b01c201cac041242e8a12042cd625de1c3c96751c3f065942c905b1c195c8caf4637818e8b5ec2ea90c440c960b50a2f3918de0e5a432c236d80e6418222d6a8dbb072b01d0022d8174621e21b5a19fc068e119f0baa432ca1bb81c2e0722072701cb8202c059605e7217f017ee05194249216b90b920cce473f236d80e5259a217548659432483258199c8bce43a0236ec39742ea90bc006390b49832b90c925a2e0e788e7a46db01b700db40708020921204b2c42ea90cb28658487c017b82cf804124240828691c1e870946db036ec1cfc074425f90659436d236e91b6c0dbb074301d0097e436d80db806da037b166e838505781192e28ba0824848102288977841d8286918de45b20b9017460ddc0e17028b228b9192e124a1754965b44d3826a82c5685a5049515e183d6059090c92595a09b2286a121c126a1754902245d3a36ec0e5286ee070b81cb81cf6101606db032b9195e8e8e031c82f390bf81187428ca17242494196520448ba74b1a236ec0e52872a431c839ec1b6c06dc087c039f81d0e4bf20cb2902245d3a36ec0e52913d46db031bc1cfc333a0f1288fb04a32577521da377e0cb286220b03a36ec1b7407090209212041134097746f5a1bd91bde86f846db01b701b7c06e0073f01ba00e540e3a073581d18199c88da446f231bc19bc89ff0a888618832ca18881bdc0710038e039a80e800744081121541199c8b7702dd027fc18de0cde430c2227c2b708977424081049157e86da46db0e2685d5219651bb4070a073f03a38092405194667217f867741924667436ec0e80333a22f40dda03850124828b42ea9134c09aa0a15067821c50db6071d85898487081685732488049b4122808f043ce0994048804c321a711a748cfe034001a5019fe124b09350ac7102d0967445f046e8311038dc0e685676128e8daa46d7a33f80d0a0d36034d012b924c008ee0973089f15f5148c0f7d05c9199d04a442de045ec2b3e09464251223eca65c296c8b6456a00aa0947c4515031bc6574196514b60509066721924657433a866741a081b4c1946128c918a20450f5e2b390c2f0af907a9451f83d98ac9417e82c5452b8209412910db406f20209222684b3c3d58ac6436dc0e100412441d820e828545519102e091f0abe0129108bc07a8446d2373d0dd28db606dd81bc80de0093f447d956b83d8855d1153c1006473f236d81b9e045e08dd04a4422f01ea12972156a02372373d1b6c06f2080d12e5825222ea90a920a9704ff84b951b6c06e6039483a1808a8954a46dd8371c0e5c154f05e7255491cfe8742436e01b800df40dea2a8f065942e9255348b64271c159e10ca18ee0c2a19bd0b970ba504a446f3837d822e0259e2a581ea2094888de46e7a1ba10dd48db6036e036f80db406f2037c839f80dec0e570209240182a620967453781238970423e80cb2897742e92297c8b641ec4299414dd454f02a5c13fe0f4e4a8421bc91bce8db606dd81b841b9e0e0f071b01ca41cce0dba046d2104911fc0c2707ad2544509b2055e084305d2458702be929dc15fa0c602eea0cb28ccf066722e582e94129129d888bf04b3a23ec2a008dbb06f7097786dd01c2408248c2707ad225dd0dec8def436e036f80e540e3a073581749161c0afa42bf21578084011be143504a4446d2373d0dd086e946db01b701b7606da037b01bc0082488fe049fa1238979c129111bc8dcf437421ba51b6c06dc06dd81b680de406f603780104911fc093f42470259d14b425de091c259e094894b90a5d810491b6e8dba4a5721b701b760549023481be81bce09674247117082270226ca5bc227c113c0f5a46138f4e84a3a1330132c12ba1f540ed742c810df85cb8ba6825221b691b748db606dd8373c8084426425141001263013d2182c17520c602cea171e2d6a0f5c52320da886851a5d0694126d06410328a16a9208c1b4608380412436d236d80dc810fa0bf04b7a1cfc874046db036ec1b9e0dba046f21138209451cd0e9c5222174e9108199d12604697a1a6919fc06850368836bc0ca2865242ea230580cd049a2094886594537814e012ce8cce46f521b803a1436d873f410010ba8946c4403810180bb00bb627e7146802ea230580e9c518a080085d4420202038175e05da27c70400493481269126c9447447584ec828148c3709680205908500429021304d1518fc144e467f01a942896279e0da20652433413c38351036a8139c8c26198d142649c8850ed19ae09d6093821a8919fc0d5b03688295d0a08194a128e85d449f50508119fc0d2f035101a941b0c06d8025722739177490e1029a025f809800c2604f52331917de339e283613ea0a10233f828008c1f28130d5f036882a390ca48a6a24a9040042ea2335c28128cfe036701b440ca4850402f4031ad270e04780a0524b4025b48426102d13f92795094742ea234bc1b5414004257233191756097e25110947469781a941b0c04ae4870814d0958410010ba8840604070305824d24c861e544f8e1c1e870846db01b700de40e7e070f842c49724251d1b548daf467f01a141abe069a278d040044a3a175127968408043f811001d6e094e05dd249a425100d864362224d919fc0682034901b440dac065246632317818be11f21eae040042ea22059182c4922095c8534151d0c7f0ca306940367024d911dc047618d7094746cd2366d0d040685069581a44126c896b119f0400487e08168593074982ea22eac0bac0bae05d78176026f412530924012690914040043a7081682810a2f836d236e91b6c0dbb039481d00849c4ae466341bc91bce8db606dd8391c0e44477e165c168a0b4893324723a40ec858c1a146cdc17510bd0061126150b1b093b245c8573413c913cc8c3b116d0b4f16750c3a0870a443466341a941b0c10e109e90cfe1b2f06d1436a233f80d0a0d2f0697136f82002251d0812047002388255c0958078103c212c3892e8499824c024da0800882f0417024d92388233e0bd21752080089474912a47a515cc897e043f8359d0d688d6a46b5a33f80d0006820683835780d180d1f0358036680d2c0da70467a3139126c865144b58337c082c044c44eb82a390a480a1f027885368328a17e50da28cfe1b1d063003292470459b440891b760dba0209211382054237a1b6e86dc1bb7049112cf046e446f222fc93bc40890b488dbb0e4b04a4444f8113825e48a6f04b3a1bc91bce8db606dd8373c1b74046e422f04128245049a8200217510acc042905dd212691b0c8cfe0d29084e13cd05d4468d01a941b0c0bba4870813d113cc89ba05f7822d90ca291d124ed065244e721b4519fc1a8a18be331a1b6c373e0cb286f246f5236d80dc00e8603a10401819bc333a11bc86e8436e038dc57f445383744309819ac08960973097712cf04a44972a36d81b9e08de423721138117e045e04b3a10491bce8dbb1b7512e3094910060aa106f2037c8259d172e08bf0991094744f3a2799098222da0ba88651432922fbc18fc09e7435321a001b56495219ce331a0cfc8681467f01a080da206d624af05d4431401e100ca4924b4368a33f833f449a424cc497424cc126009350cc6463f0ce784bf8a8e840b2243825742fa8328c33f86d54365d1b348cfe0341036a81b4c0cc6463f065184bf04f4840b2122011d612ba0ca28cdf198d040044a3a175117748d86436221b1919fc0682034281a501abe06b206b381b380da2069903420194924c0124b024d224d924de04ae44bf82438151c881643350141008f031ae0a640501141d0a6a061d1282893b022d80c22455a0bd017520ba884f44352a1a9919fc068003688361c920c2c3857d411401b9e237a113e259e18760b1b189d0cfe034101b440d88490613ac273a080088eb047702059156e04290ae3126624a70c7f198d06410ca306944697233f80d0a0daa036a125784a3a265c099412ba1a5e869a467f01a140da20daf0328a194918fc0668198d05d4434a247510ba88d2e4342817a00da8194a0800886a0437081682ea219f90d088cfe034281b440d8c065242f40bba83170cc684a3a34bc1b5404ae46632265c0a520a6a024d22a391a5686820d610baa4882a30f88e4c33f80d040d8606d50366887a42ea917be4822080088670435881684cd0164010de049a457321a591a0e35ae0fcc07f903b001ff80f4a0fb707fd03c3c0ee291e30f890baa432ca480d152e04fe02740481c179c91f20667230a815fc85f119bd0baa461f82c5d0c0027da1754855048fea30fc162e860009f50baa432ca2f3923e40cce48f1229780abc04e802092217c4f741880162e8cee421802d6c2b4433f80cfc205a0c0c3d9e0b8812e60b20086f08e42470c5734138828cc27ec3b3416408ef419650cdc2bfa1b0c2eea165c1686219010d6086fa1a390d228cfe0342836181b540d9b21e90bba467f0d8685350cc688b78da683208bba862f0652820021a041a5608164245049985ff0cee84cd021bc0b20233a187c33ba238434ae1ad486821a3f11bf0da50cfe0da306801aef06594311110686170cde82ae02b38573c1ba91b7c0e57174f11a4481122e9d1b76072a472ba36e80de006dc06df01bd80dd40977447d01049087208da421704a288d0210e410ee1189082504a448c984264174c84a24394a395d1b6c0dbe037901ba812ce898711b504a448c8045ec4b3c1291131c04c5046d212890dd28dbb0de10dba46dd902285d522fd80bf433ba174c8729472ba36d81b7c06f9037501321085811ba0de48db603948ba782522263c0aa0871245d3a1b80396436690d0435aa172e13220d04366a0e52903b12cf0b96199d0fba422807b683f6211403de41ee908a01faa113c089f1edd07100aa104a4432ca373d0dd48db606df01bc81cfc0e5704b3a33390b982e9a139c13d20a74333a17548aa7055503ee9174e911315f506dc1c6f0676199d114909490dbb1cad05cc199d0729472ba1cb11b6c0dbe037001bc80dd4071204b3a236d098c15421754872e073d82f39195c8bf60cb10db61c0d0cfb226304a443748379c201c236e17548ba74394a1ca91cac8db6036e036ec1cb40724073d81961195c8bf605e722a9c1556168608008947440b212b9109e0996119d076647ad21340835c1001128e887e043f846588770e37822404ae85e7213a409dc85f013b506c4434106d6854f840190ba08e7e46db0729866d0c2f85cb030f858bc19650c320c3a058ba3319172c0ccf199d05d4460b10d682ea2305886442ea90bd80bde0cb10a6a13cd108c21d5040048028947834106818200210d0828c1b7039541b70384436d80db4104a0ba890e5460b84385183e331a0ba88c4e460b019e466341751182e42e60800894748660205908ac0434046724274099812ba0ba8867e4340a1a1119fc068203428365c0dac06c6217d0947421b0426c213a12ba0ba88d2f434ca1a6919fc068203428365c0d880daf0846033190cf20c1f0627230dc5dd42d987ed42da83fcc2e5c4b3c251d0f5c07aa095d05c8174d04a44267026784b3c251d0ba890a8025723f9c196e42960ba887da032e02ee9186e0c4e42a30233d088c088e0c291091128f0996045788ce826601114467c37790de08db606dd839f81cac1006174d0638179d0cbf033004ae84a3a255c0958331a0cf00c3a189d040046c3a1b190d00068506bd81a10207e205a0ba884360223041c420d40bba46c3233f80d1c06a406cb81195119e854602a00313909e0402e0ba88d67467f036180c222eea11fe104a0b222e9e086c0ab615cd040042ac84160102c8565081fa16a916ac8d67435a2123019fc068006cf835dc2036323a0ba88436057321ad10d000d7702f40b36821b081686c32361d0d8c8cfe034001a141ace0d7606bd81a10822c33f86bd41001207e081642ad02cdd08282b9a0800856505ab2211c2b9436d837942ee9102c86c64342868482ca018403f442098164c102246dd836e80de004124251210b808dc8dcf4375236d81b7c0e7e072b840185d3c18405dd41d00200c40721b7406f002092247c251439585d3c18c059b429bc4b3c36d836d414a0146c2a3a1b7406f0025122519123e08fe08250de70237222fc4b3c259d1174104a13f413b216f607d803fa03fb820021966102c84ae4340a1a0834cc33dc19f4333a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 17494 21589 == pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 17494 21589 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 8] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 7 1 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 1 [6, 5, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 1 [6, 3, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 1 [5, 3, 23] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.sepC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 15, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 10] (by decide))), (sz.lift (by decide) (m.upC 14 0 [15, 12, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [15, 12, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 11, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 10, 58] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.sepC 34 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.sepC 35 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 39, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 0 [33, 39, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [39, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 0 [39, 43, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 0 [39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [39, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 35, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [35, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [37, 35, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [37, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [40, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 57, 9] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 42 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 41, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [35, 59, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [41, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [42, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 43, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 43, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 63] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [32, 16] (by decide))), ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), (sz.lift (by decide) (m.sepC 49 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 52 (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 63] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 63, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.sepC 56 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [57, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.sepC 61 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.sepC 63 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 0 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [59, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 2 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), (sz.lift (by decide) (m.bitC 5 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), (sz.lift (by decide) (m.bitC 6 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), (sz.lift (by decide) (m.bitC 7 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), (sz.lift (by decide) (m.bitC 10 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 15 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 15 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), (sz.lift (by decide) (m.bitC 18 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), (sz.lift (by decide) (m.bitC 24 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 2 (by decide))), (sz.lift (by decide) (m.bitC 25 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 29 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), (sz.lift (by decide) (m.bitC 42 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), (sz.lift (by decide) (m.bitC 45 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 53 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), (sz.lift (by decide) (m.bitC 58 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 9 (by decide))), (sz.lift (by decide) (m.bitC 0 1 4 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 0 (by decide))), (sz.lift (by decide) (m.bitC 2 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 3 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), (sz.lift (by decide) (m.bitC 9 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), (sz.lift (by decide) (m.bitC 10 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 4 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), (sz.lift (by decide) (m.bitC 22 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 30 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 31 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 38 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), (sz.lift (by decide) (m.bitC 40 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 2 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 2 (by decide))), (sz.lift (by decide) (m.bitC 53 1 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 61 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 3 (by decide))), (sz.lift (by decide) (m.pairC 4 0 7 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 7 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 37 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 47 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 47 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 37 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 37 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 52 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110)) (b20 : f 20 = false) (b32 : f 32 = true) (b36 : f 36 = true) (b43 : f 43 = true) (b54 : f 54 = true) (b56 : f 56 = true) (b61 : f 61 = true) (b65 : f 65 = true) (b84 : f 84 = false) (b96 : f 96 = true) (b103 : f 103 = true) (b110 : f 110 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [40, 65, 73, 87, 109, 113, 123, 131, 168, 193, 207, 220] := by
    by_contra hno
    have : (pos 20 ||| neg 32 ||| neg 36 ||| neg 43 ||| neg 54 ||| neg 56 ||| neg 61 ||| neg 65 ||| pos 84 ||| neg 96 ||| neg 103 ||| pos 110).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 40/2=20 by decide, show 40%2=0 by decide] at ek; simp [b20] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 73/2=36 by decide, show 73%2=1 by decide] at ek; simp [b36] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 109/2=54 by decide, show 109%2=1 by decide] at ek; simp [b54] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 123/2=61 by decide, show 123%2=1 by decide] at ek; simp [b61] at ek
  · rw [show 131/2=65 by decide, show 131%2=1 by decide] at ek; simp [b65] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 207/2=103 by decide, show 207%2=1 by decide] at ek; simp [b103] at ek
  · rw [show 220/2=110 by decide, show 220%2=0 by decide] at ek; simp [b110] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have b20 : CertH5.Sinz.extAssign p w 20 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, true, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b54 : CertH5.Sinz.extAssign p w 54 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (54 : Nat) = CertH5.slot 53 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (53, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 53 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b61 : CertH5.Sinz.extAssign p w 61 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (61 : Nat) = CertH5.slot 60 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (60, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 60 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b65 : CertH5.Sinz.extAssign p w 65 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (65 : Nat) = CertH5.slot 0 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (0, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 0 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b103 : CertH5.Sinz.extAssign p w 103 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (103 : Nat) = CertH5.slot 38 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (38, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 38 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b110 : CertH5.Sinz.extAssign p w 110 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (110 : Nat) = CertH5.slot 45 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (45, false, false) (by decide)).mp ⟨i, (coord (q i) 45 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b20 b32 b36 b43 b54 b56 b61 b65 b84 b96 b103 b110
