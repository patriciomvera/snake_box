import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 13087318147))) (.fork (leaf 9866109059) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 90718904295555)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))) (.fork (leaf 79791760605869320014209030) (.fork (leaf 79791760605869320014209028) (leaf 84122371432583))))) (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 118482109776551452418818180)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (.fork (leaf 24740957888517) (leaf 42334217674757))) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))))) (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 120295719893927177397289094))) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 88520417976457)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 30238650327047) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 100615985488007) (leaf 122713866717087114120544390))) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 31337759301653)))))) (.fork (.fork (.fork (.fork (leaf 48929945346069) (leaf 48929945329673)) (.fork (leaf 48932092846101) (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462613) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 119309428007063) (leaf 119309428007061)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))))) (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 10671579283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186381)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157)))))) (.fork (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 57728185999397)))))) (.fork (.fork (.fork (.fork (leaf 57727112224777) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59926403964965))) (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 59926403915789)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130303739125925))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471)))) (.fork (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447))) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 105015105904783)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 129968307114531869905174670) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 1482805)))) (.fork (.fork (leaf 33538661834773) (.fork (leaf 29140480991253) (leaf 64324987412517))) (.fork (leaf 64324987412501) (.fork (leaf 33538661720085) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702859460773))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (.fork (leaf 65424633258007) (leaf 34638307581975))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322663) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 35738221912093) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))))) (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 98531217821735768226848834))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 127007486173319)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 137221566992417901034094726) (leaf 119310502125765)))) (.fork (.fork (leaf 119311039013063) (.fork (leaf 119310502125705) (leaf 119311039013061))) (.fork (leaf 119310502109321) (.fork (leaf 128106595131529) (leaf 128107668971721)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59929625469003))))) (.fork (.fork (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (leaf 121509793849485) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192721)))))) (.fork (.fork (.fork (.fork (leaf 114912858317001) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995624981))) (.fork (leaf 64327672078421) (.fork (leaf 51133264076821) (leaf 64327672045589))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510599237781) (.fork (leaf 121510330671253) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323878914215296663700) (leaf 1777753)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (leaf 142662397308512430458568856) (.fork (leaf 1794139) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 138003542139035)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 53332555767885) (.fork (leaf 53332555767837) (leaf 53332555702301))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797)))))) (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)) (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699514015))) (.fork (leaf 144476007398866557538582734) (.fork (leaf 144476007398866557538582686) (leaf 1843297))))) (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 53332690018385) (.fork (leaf 53332689952801) (leaf 53332555800657)))) (.fork (.fork (leaf 53332555735073) (.fork (leaf 53332287299617) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 6778806307) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330403))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 131407277777123) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642281) (leaf 108807751456828358694338600))) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257))))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129856913457)) (.fork (leaf 62129722695761) (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 67627817787491) (leaf 67627952005219)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 113039213253971786519593046)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 140204310323383))) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554745))) (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523833459) (leaf 8523833403))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 16980599003) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 141304224768237) (.fork (leaf 139105067245805) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4260103)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489))) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4292927) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4309327)))))) (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4276569) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4325725))))) (.fork (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4309357) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4260215))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4325759))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4456839) (.fork (leaf 4424073) (leaf 4407695)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4522397)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4407743) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4538829)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4407763))) (.fork (leaf 4440531) (.fork (leaf 4522451) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473305)) (.fork (leaf 4424157) (.fork (leaf 4407775) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456935) (leaf 4424169)) (.fork (leaf 4456937) (.fork (leaf 4473321) (leaf 4506089)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4424181) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 1138755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))))) (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1794195) (leaf 1925139)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))))) (.fork (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 113259898847256))))) (.fork (.fork (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))))) (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 1925283) (.fork (leaf 1990691) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))))) (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 113261241024556))))) (.fork (.fork (.fork (leaf 116559775957036) (leaf 117659287601196)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 12080341044) (.fork (leaf 15772057652) (leaf 16308928564)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019))) (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156)))))) (.fork (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 113263120072776))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 13825171534))) (.fork (leaf 14698528846) (.fork (leaf 15772270670) (leaf 13825368142)))))) (.fork (.fork (.fork (.fork (leaf 16309141582) (leaf 136353267253326)) (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 15772319828)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14362042454))) (.fork (leaf 14698594390) (.fork (leaf 15772336214) (leaf 14362239062))))) (.fork (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 1925211))) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e530fe18308c41530b3d1f94c7d4c2fd61fb30f2d49ca6179215e90ef4874a26653150b058587c2c2b661fb30b3987c6c2fd6155b1094c20f43ca60ba30ed18230c74530b3d1514c2f0c3ea53229862a85a64685216b49614c25a4135134298f15854ac2b661fb30ef58312c79920a7897e4cbd24193537c98ad9878aa4f932f910f154ef263cba1d2895e4c2f242a16164b0e9485be43d220c050b988752c176616f290e4c56cc15560bab0aa682cb24d9315b305d98592c3a9622c98b7c830127993083d0b418fbc269931cf9047c877143b7128c9861085a0261931d290fa885a027e933fb10ef54bd263f661f9a9ba4c31cc13d527498fd987baa76930a790b10825e266930b55044248d26104a1cf89ea4c56cc2e960a449aa4c25344a930cdb04c34e5267e1233d10b2987b8c11dd3e49860085f24187a095304318318c2cc61fff0ff78227c509215c91bf88772250930c010b5d87aec3b760cdb0b6d85f6c11b6090705538790410a617f1063a821924b130c01158085f225313373110104c6262b921da10b5d8336c187536898600830f46f8215b1066d874ec3d8e09db0f5e826ec3b0e0b7d0ae48268418993f0984a98cf442ca60a530a718244c3da533098400820f418720839059e85a047213081b1484c59cc14e5310984ed8269c67a13e09861e82f6c57e217db0ee387af254130801041e85a0413660a730ad9859cc12e61f8b040d82584167a099904bc4dfc63d1227f18ef885fc446012bf184a98236c3db634b1066d8276c1226172704d387b4c29c616529f78c260c16792ef18be4857243b921e890af8826a265e316bb0ae448bc661a2084a9e78c5f2412a61f490bf8857c42c4a09a9057287ba416660b129bb8c79e478e20a789db8c5d946c22099299b8c56cc3e352371840e8b7427ae3166d16b8c55443b6135718536895c6126215b09cb8c200417d216b50f15854ac2b661fb304d98312c3cf232718430859842d013c7185a085a0258e316db0fed4d1c6187a0b230f5e8790c3d8e0cdb06134fec62b660aea97d8c2ecc3e9537b185ac8756477631ebd045c8790267631d2b05d1831cc15352db1841e82fa4143a16b50f15854ac3a5615b30fd9831cc3bd61f9b054d82cf413260bfd0ed14b2c63c8234b1846d87b6c19b609db0b938269c7e6333d105294bcc63ab21e409b98c7b1c7fc215c89d98c3004187a2a310e8e873e44b221ebd0bac853f43c8208db0f6d8336c13b6172704d38e8c667a216529518c74745b213231841e878ac125615b305d9877ac3ee61d4b059e85e4411861e0497e8c2a6c6fa316b513e8c31cc3a553bd184d4858c4582133d184a987acc2d661ed296e8c758c154a37910ac94e746187a1ebd15288fb4243a30cdb049d4fb462f920c3d0f5e8a544138e15c7061885b6c13b60ab1050387eec3ca215051c084c34617661d4a9068cf4443c813f5184ed8571a5ea317fb04ed820ea4ea317c9049d854ec19b616db05dd82fec13520b5505824e54610260b3c94a8c3004187a09590aac8b9463c8236518f5e8994617b617db0ee34a94612763251866d87b1a44a3155105584f14616aa0a849628c5f2415621f450f28820d413513051850085e4240a31d3b0ed84fe46167a2f918ad9877aa6f23179b05d98572a772309b30ad9825ca67230c0505028330c2f212d9191f088a426b231f410bc849646180217c90f638571c3b8e0cdb04ed85f6c127616bb0fdd82f6c4e212291860085f2411f61cfb057d8336c13b61ddb046d82eec3a7615bb1388c79042b921dc904e08f042462308fb0a7c4f44611b62d11866d823ea6a230a0505d18e4463a96291185d98226a62230ba30fde8564a7c231dcb0ad98272a6c231dcb0ad982e6a742309a904fc821ec3bb615fa9e08c57c44b412c118be482eec180e381184d4820d42a8930118ee487b1c7fc30cdb0b5d4bf863f861da30fc287c6c2b66174a99f0c336c180d23e1847d8ad045bc30cdb05dd4d7862f921d390618853e4156236610f288bb863d8e15c7066d8276c2d761fbb1170c572479c3168904d44b3862f860b3c9a70c2b1414461f849c70c300412761d3b12808336c13b608db0f63826ec39f636610ae48772429f21dc10f508790272c32a610f204a58611f60b7898b0c2b0c3d452161866d87b1c6cc12e61845c87af26cc30c3d052187e0c3d792a618e9c82de264c3083d059e82ff413260a93040a8238a70c30c6d10404a1862b6630618f8d8768a40c31d390a7c4fe8612762fa1866d8236a6f43083d054187a0c16792ba18be4829443f820ab10af8858c4135125a184d482ba4156129a185e48794c3e3a089d05ee4ba8617921e5305a985d4c3a512aa185e487cfc133e1d289e50c30044e421dc904dd856ec13b61ddb0e9d82e1c3b6215c104a649c86180209c105e08cc863b62282104a64f4862f921db10ad882544106209a89490c3004784215c904dd856ec13b61ddb0e9d82e1c2b6216a10f264f08618020ca104d0890862b621e4d1410c74ec604309db0ec348086187a084305c187af26f830c01049d85aec2b620ca10ae448f0611b61edb066d8276c127616bb0fdd857243b923ec18be4876c42b6216690574826a2558317ad066182e8a4583166d0ffa8253259830c01061e8990419b608db05dd87b1c3c822b410e7c89d06188617830f5e4ad06180217c90e7d82bec13b61ddb0e9d856ec2b921dc9065085a241562166904d449906180216bb047d8572439f20b790bc187a846f021e409c20c26242e7215c905bc8fe062b761ddb057d4de06187a08db05ed8336c2fb608fb0ee3873e418861ebc92c0c300411b61efb0603879043df20cb90618855124d0316510bf88aa063b923281861e85aec3d760cdb0b6d87b1c3fb61ebd0a8687f0241030c010be4856c43b620a310f188ac062ca209511180c790413521edb04ed87eea4a030c3d049d874ec19b609db0f63873ec39f20b790f018290c3d793201861e8254c12860b430b8287aba48030c010be48744416220ab09000c7ecc1615) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1ebb1f4ac5b6c2cf52e9586008261c2b0e0cdb0b6d8236c3df60bfb0f20825644bc924958f6b85cdc61d128958611827541889209585df82e7c3a7e371598748f5c24e2b166d0ed84ec562b7e0b7f062f88c5661d238609e8ac300417761fbb066d8276c11f61edb1fc24845675ca1d1d053b824c43eed2615939485f72742b1e53056282ad42fba16330b1187d4c1636381585d98596a502b0a2504524c0563e360a9b0ad9831cc2a1609eb139487f7257cb15b3189c4cf9675ca1e1d04df824c412dd35e58ece8c4e24bcb17c904a9824c414da1db1043a82c143f2a09f89372c787414fd3ae58e9f824c42cdd32e58eba8c3a43f262ce599c282eea69cb083d0b2e854cc3ffa1f2c9872c23fc6ec920e5855a89ca45d4a1da29bb2c300416fe2f451de2879043fda08db0f6d8336c13b608fb0fdd873e429f2294514a8877643e7216fd0ac78b1943b5a15510f584b19648ca1d5f14324919660ca169f1432cc3a444a130658aa887ac415620c6d187482a542bce1ed7052f821bc143e0b9f066a8288c634939a58ad98302a534b0c0b0aa44c6966d4a27291e928ba9666e2150a9b52c794c494a1f530b2d8256c17660c730fa58252c5e4924a58b2e85f7415d615b30b2585d2c5e4b0af91a70855ba4e4b3fb10bee4ec964b0a17dd0fee8797463093d25841e82ad44e5215a30ed182c2c2b7a1fb30bf582cf25c4b1e5104d44d8963ca6262594c287c6a744b154905a4828842d0122258600824ec3a760cdb04ed8236c39f63f849812c30f452a21ebd0e7c8b4443d8d27c59c028568a778b0c01061e8bd143c8208db066d823ec39f214f914a885c0c18be34b09f62c794c2c96174b052d82be43ea60c230fc248b163ca61d4d0fa682aac135615b3063987c6c12b63f459a9c8568a5e8b17c904a98294412b21cf90a7d8f9142db61d950fca82fec160939458a8285512528b1cf90a7c82ce452a13e458600823ec39f60cdb04ed8236c17761d3b14224f1163fc20cde9622cde84143a1deb1fd887f72508b1e4118748294415613f859754879025f0b1e410bac87af24f0b1fe10b9f4ee163fc20c3695c2c7b1c3d793385866d85c9a470b1dc50be2828ba5b0b1fe105f085dda4b0b1e531cc2c2bac530b15b31bfc4c61617921e530ece89ce25d0b083d05d5877ac7a0a1d2c9542c794c5a0a0bdc9142c5b6c17f53c85859a878d411c934858aa6874b2490b08850f5a85d12510b08010458829a418921d410eb04dc162b662ff89382c27f42a653b058bb08280416c1330596828794a460b3e05041e4f4162bfa0b3c9682c59743ea53505840082f2419a216d112cc4c416700a1e529082cb444180d3e0585968568c2bfa15bd059e4e81615e615f30ad9859cc14b6169b1a02c794c480b1da31c02c208c3ea5280585e487f74400b17a905a44ffe62e8a0b6e97fcc794c6ff30a5b0fa949fe643921f1a9dfcc2c8c130e0c27196c48fe6180217c904c382e1c19b61ddb046d82eec2b7622e10f204bbe6180217c90fae8236c1776097b0b6387904135209a10f8682d743dd128f984d985ecc14e615b30fd9859cc3e361e5b040d884a266f30c010406827045af3094d0ee482e1c72f31ddb0add4a5e6183a28b898bcc307476322e789f3ccad643a512e79989c85f726cf3083d0f2983054443215b30fc5878ac3e3609790f3c82e8c3b460c7d0bfe85fe4167a16b50bf5878cc79b12bb984c38be843c8123b98ac987ef415852db9860e8a0e26b730aeb04f5856cc18e61deb052d82a6c45b12eb986008261c3b0e0cdb04ed8236c17761d3b1e90879026973159d0b2a82dc414d128b985e48794c763217dd179cc79742cba27398e9487d4c3e1616730aad48ce664e208009e9cc74a45a7320010bf54d4e618461f52929cc7994144939398b4d859cc2be5313985e48794c2a160a5b1eec4d8e610021fa1053085a02547316470b6d8561a44733ce10f204f0e6148e2c3996f08c3a268730801063085e842d01283985e48794c136617b30ad987ecc15d60b0b0f2d8ec642fba3dd9998c874a25bb316431bcc4d7662f92091d06268fb6463b31fe9060c826a27db30c010ae48772413423ad98ff88790255b31e330b5a4cb663c86094c916ccde8442513cd98fd98796c3ea534d98b1987d4a49b30c951d2c4e3663a520b7105a44c3662db61eba906cc794c103a37a10ed18264c10661f5295acc2004183a0b490ea487dc46ab30b090b404956617f616db0a7d4a5663cda14ec98acc2bac2b661deb1e648fa626cb31fb30b054996639f614f89d2cc74742c32325994908f6a244b30aeb04f58b1662b660c730ef58296c15362128982cc77c43b9120598574857227f331d490bb485f726f3317f50f0e8253277330c010e7c853e43ab217390f204b6662d6a09650512496663a520c910b404a666180215e10e70879027d33083d0f75827ac3f660c73062582a6c61312299841e87bcc2be61fb30b398312c2d3630998f3c825e417461da30bfe89c6618fa0b3c9d8cc30742b3a1fdc998cc25743ea523198af9898627a33080105e4877ac2fd6081b0ad987ecc2ce60af30585829cc4c331f31045882a443d2230c8910cc2004107a09b30ef58296c42520c9b0fd98312c12f21e790f4c826642d020a39059e4cfa615d609eb0ad9831cc3bd60a5b054d8a7a67992212898f4c30743fb921e98e94855c416912ee9846d8ff843b9126e98f20828c43e1a09ac9974c2f242f9217510f188291413521ed50ad4874a261d325690be4483a62f922969051887c34135a09470aa38336c2db6093b0bdd882044ad30819050c826a252d30c010be48a1a441020819050c8962413520bbb0fdd8336c13b60a470f6d820b470d3080d0f204a1a61802093b0a9d8336c2db608db0b23879045753080d0b28820b2475315a904d44f6a6180223c11e50879024b53080d04a64e6a6180209c10ee0886a6190a1fb50f824baa612b21cf89b54c2e8c3b4608c312544aaa62b660af3045848aa6126217449e54c56cc3bd60a5b1094492a6107a) (ReplayFast.packedGroup 6 0xa730f3c85ad43a52302d0b40854843a421ce89d5ec2004107a1f1b064d856cc3f661deb062582cf412320978985ec5a4c2c3920bd866d85b6c1776167b161449cf61072088904724acf6107a1e530ef58296c3ea63b8d1ed6854ac18fa1fb30625825e27c7b083d1fc88d7726c7b15b3052d498f6107a1e5318ac8a684707a0b3d0fa182e8c7b5a26249c1ec794c3bd617eb0ad987ecc3c561e5b1dc687d4a77bb09f904424af7610020bf30ae58cc727bbb169916eec3154194935dd8fc5878ac3c361f1b04bc85ad4174617f905614db763fe20bf1111c4eb762d1215310f744cb76180217c9061e8e4b46d3a1dc90ae487fc417e21e410b448ee725ebb0c0113f885f224ebb0c3d0b5d876ec19b617db0f6385a9c154e33d11caec294c7e1215130f5e485763fea1ebc9f2ec5c343d792e5d8476853c43be9265d8a858742c2b660bb30575853ac2aba17dc9a2ec5f2412761d3b066d8276c177609bb182c826a26f3b0b750baa87b4a773b09a905dd87eec18f60cdb04ed85f6c2e4e15c70ad38c67667a2219d8b2985b8c39c6249c9b4ec30f42d761dbb14a68336c2fb616e30e7187b1c493b2d2d0f5e4e2762fb21680944ec54842d01309d8a858742c2b660bb30575853ac2aba0bdc958ec75743dd1331d865282a9415821ef0968ec30f417e21dc90b5d876ec459a0cdb0bed85b8c39c61ec70f5e8cb345a59321d8fe2829b474b2202105c18964414623688940ec3134603b1f0d0f2048076100216c10b2c4bfb6176614eb0aae49fb615e61f1b0f98854b43b4523ed996688cd27bdb080105a0831626bdb0ca5055282b0418b129ed8400879e416820a789f76c5d943eca0839064449bb612561d2b1576c2ecc18e6091b054d82b0c174534ed863485ad249db09c70ae385b6c13b60a0704fd8bdb63df21d449bb6c74842d01276d85448792276db1da10f204adb67692080099b6c56cc2a15236d8b708f5b63ec21e4096b6c55246adb1fdd12b6c9d242c15396d8ab082d2252db094905a48779415113e6d8f70823843c81366d86008278429c21e409536c779460d9326d8f2982eac14b61f530411859742e59386d9fba87454103d306d840082f24107a1519058c8543c171e1d29056a85c2416c93dad9dc68f324676135ad8600830f43b8a1cf90a7c82ce43a722f849756c307416e23b190e7685bac1766096a9156c2fd414020a889656c2eec135134ad84ce8c7a2495b17090fb24e2b62c0e1d070b1287392415b0c010ef082b843c81372d98ec85f224e5b27d1054d4ecb653320bdb1e168e4b2465b1d1d0a8e82cfa5a5b095305538569c5f69392d9896830f2525b169104584c4b611b60bdb16c68d2c419b617db0b598784c2e4e1dc7111a4f0b62fb61dc710104d0b66f9a1e529216c2eac14b638050e964c0b63d3215990f2a4ff3613ca2fcd862a85ad26f9b244d057549f36187a08db0f6d82f6c19b609db0bed85c9c134e1dc719e88cb3414a62d8d0b298784c786926cd84ed8eb363f7609a89566c55643d7932cd93a0830f2459b0c3d0b5d8a53419b60c430bc18ae12519b08db0f204c336107217d90eea4fd3618020c3d1660873e43d020c4312c887af2469b1e410ff8877225a9b206114a24d5365b2a16e492a6ca5343b91394d856a85ad2529b16bb0edd8336c2fb616a705538e8c24c9b16991a864e9366c721f309526c772461b209069126c276c3a753c4d8bc385f6c2df5344d8f3685bb2489b15b304f58296c18e60a9b13e24fe361002083d0fba853d419993b8d85e48794c2d2a1e950b5a4f6362d4e1ed296c6c254c11b61edb066d8276c2e4e09a70f698cf446fe9368d8a898f8224d1b2a8d0a7d4ea363b8a330c9546c5b6c120d328d92c88d982451b1e530ef585fac2b661fb30f8d8796c4809308d919c825e2411b1e53066189f125e1b0c010be4831c414e209c90fcb4cc362a7214f89186c200415aa1de513064d43618aa0a049286c77642a720b1f056a877942e1208e49706c5c0c3d79360d8ec8858124c1b17090472873a42a421e389106cb03410793c0d93c28573a581b0b3d0ec1877ac2b660a1a9406c2acc3da5300d8ff082a3a401b16e30ef64ffd639f2255905824dfd639c6165293fac23ec6faa0afa95fac74ec586a09db059c899625beb30e90f2882ac24beb0c010be48794413520bbb0bdd87eec19b616db04ed823ec140e1edb0f20874e4728a1f78927ac5f742cba3b24947ace0543ea530f58b368e96241eb37351eb84fdd66f423cc906174ddd65b72233918ac4edd618020c3d1160825343c9a1ebd0406822343c8139759e648e2d43bd617eb040d856cc3f661673057982c2c14e630b4913ac30f412a6098705c38336c3bb61ec70b538329c3d7a2fb58f698cf443c260a529ddac3004187a088d05818b2c27b6b0cd11a828a2126b6b0c3d0f5e8c094546a1ec698dac23ec19b616a69f5ac5f2412a60b950fca8233c3ebe37351872874e429f221050aa2492d62db616469c5acf32472123638985acd8d43e6120b5841e8786c3e3631549b9ac74ec586a222504ed822e44cb12335861e82eec3f763d15066d8276c11f615c70e7c853e42ab22e609b1acd4141161263585dd8f454546b0cdb0e9c88c42446b16531e1ac5b8c3d792c35861e824ec3a760cdb04ed87b1c39f62a550f5e4bf56186a1ed29beac336c3bb616a706538fcc267ab165d17fc48f562f3a17d29eeac7a745bab0a5d05ee4d75610023e55041e4e7562fba165d1b124c756107a1ee5064a822542a2a17150bbb85b3c123e1eef119c879e412f20c390ecc82cf251ab083d1a0282e8c3b460a5b0b2d8208c2f8615b305d982cf417361d9b0fde82a4c2b260be50b094c5562b4615bd05614f9561446084505968300c2e420b0c952ac556439f132558f2982aac17560a5b0aa687d4c1046172c942ac75ac15d62b94902ac226c15360bb3063982dac13d62b9585ce82f72672b16130b4948e562c6223a89ecac8c143b452d95866d8741a6b2b0a0904b449656192a0bf10ee48c65612d2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1deb0bf5856cc3f661e2b05758796c49e620b49395c8cac66562b2b91c58834a66570c95196e48cae47160c010f5f83254725a236c9c95c254c11b61edb066d8276c3bf609fb04d3827e43da609c30442488ae115a1ee89e15c75fc2e7e17f510058577c6995282b864a8ecb260570b030f5e480ae146a1ed29fe5c2d5417e226ca9be5c794c3ea60ac3052d856cc3c3523cb85d187c6c153615b30639874ac6c4a16d50b5a8d42c14aa31389b65c776c3cf526cb8fce825a27597379104d24ab2e6d8632dd0f868808441660c4c9a65c74dc6e9524cb861e82c8c189a094d0b01880843afa1e429ba5cc12c2b661f8b0f8d82e8c2e86344b05d08f92c4715254b9dc982a12729709530b5385e9c5019214b96f08dcb27c970c01061e85c6411321fc50b0c855447ae21f051142854ea6897083d1d39825e418fa33b29825c296c47160a4f0f29858642fc23b0b0fe987d4a67170cd50b5a48e2e2fc22d8a9ec5c7ecc5c152d8b861e82c8c3f8a16190aa8859b47ae2093b0a9d874ec19b616db04ed8236c17760bfb04dd8761c2c4e35d90626825342f6a0c950b018ef4c3c85270b843683132761709530fe28f5c47816093b04e18c02a6a170bc9054d8815418e61d2b04f589dcc2d692e0b85e4854ac2ed61eeb0b5a82f7444170c6905ce4f02e12a61fc51eb88bccc1276280b8bce8c02e19b63d8c9005c2f24107a1e530b4a8265413ae0b0f054f8597c145225331dc6878ac125626ed0ad982ecc3bd63dad0fde87f142c32155115ee853bc10120b151d814d3ce4e5224f38f2987d4c17921e530f19858cc2d6a285513b9c31a417b93b738f5087d1256e70bc9041e8794c17461da3063e8a50c12f216330f198312c17ba1fb305ce854ac69d93a73841e87e2c3e3622738f3c85ff43b452c73841e89ca441ca150b0bfe8e04a60e71e5313768cecc15863b8d05e18a6143c352bb385aa826a26767083d059e8eaf43bd60ba30ad98e44a736717c90b18830d413520b5505ba4bace2dd62aed04f549ace3fba30150b7582e8c1766091b05614b2ce3f8a16191eb88cb74127632511010482ce64a209869f99cc9f417912f338fe2858642aa2166d1eb8858b4466724b50a9d4f4ce3f920a5506128fbb24a670c3d04f487f142aa217e10b368f5c41276153b0e9d8336c2db609db046d82eec17f609bb0ec38d764129a0c4d0bda832542c0634711de9c7b0c2efa0a8499e9c2ecc16d523d3852d82f243ca61f53189c858cc12660c6917e88768a7da736d30ad98ab4a6da717dd1a698bfe275a7091d0b9f4ab4e107a1e1b0f8d82e6c47720ba29a69c794c2c660c330ed18bf24132520d38ac187afa7ea70c01061e824ec2a760cdb0b6d8236c3df61ec705fd8790413f21ebd0ea8833643d8621a89f29c30f46f2609529b29c2e6c2b252653840e8e75454a7228d146a4c94e2a160b0b0f85856cc3f6616730f8d82e6c2fd6155b106c4fe4e2bca0a15064f4de4e10c60a630bf64ee4e58c60bba95c9c7fc43f8133939d498336c2ef61efb0603856e46326156e94c9c25b42fd93193861e8254c604608c50ae282d0c3df13a938b5d877ec3e0e0987052382b1c512625129249c2bac79c631589449c55bc2b8a0cae9049c59bc2b8a172e9789c2f243ca620b50b11878cc69da0b9c9189c2e742b661d6a9689c2bcc5f2222989289c844c2add39138f0d82b0a52270c6d0aa8826c242270c01105185b6c15b617bb04238271c3d4e1e411b968938c602534138bf28579411dd38138ad98a04e3f161e789809cdf8c5fc634631a714bf8e2ada3de29bf1c56bc3e5e172f1010821b4533225a89ef1c23fc187a1f5d0f5e8cf4416ea175505aa831742a1a1d510f61828b42c5a0b4d043685cfa79c715b304d98d8e269c73e6315b14938e18020c3d04a98250c16861eaf1cd4875443b921ec10f824ad8e187a1ebd19e882dd42e5e0cd90baa8255416aa1d510f618968a7cc70c0114cc877243fe20bc10f3f826fc40423c6384368253258c70cdb0efd4d18e10fe176f0b5f856bc12fe15c5043685fd4604620a3066d85b6c2d760987056d85eec533235d892d1c3004187a23230b97859bc167e15c518118336c3e8e20a30b6d82b6c168e09c70f20825b43d7a1ff104868cc8a41471f7b05038ff0a5e470c3d05a38271c12da1ebd1991c5b8c2fd923238fae8e30c6d86096f04df822bc2b8a086d18118336c3bf60a4705638549c2e4e0a85062e831d45f86162d0ffa85e343bc616529811c5dec180e3fc38adc87d125f870c0111e187d142b72177b1ae187dea47870c0106038281c6b870cdb0b6d85aec148e0adb0ee4858b417821e409b61c3004765a32dd101087b1c3b8e0cdb0bed85aec17b6234c9c61c21d412ea372d05dd85eec10f60cdb0b6d8776c3bf61f7b0503857ec150a15b90f7c85514145d2943841e831f412f22b3d0ad987e2a6c8708010a858742c161615b305d987ecc18161ff3051585ecc619a168105608b40a7f07083d10548794a6f071fb30bf549e0e3a92256d0bee4ae0e1002083d0f8d8226c19360a9b0ad982ecc3f660c7304d985fcc2a161d8b0ef58266c2c160c4b0ab587e6c13d609790f3c8a6841232250313814820e100208b10f9882304513927038fbf8bfe27607166d0bf0877243b623d039126826ea5a071e490eb282a224a071e530aa9828cc126615d504ea85b5417ba17dd177e8900c3a2e2203841e8eff4167a0a391ffe4900e10020bc90bd887ec43c9217969ffec2f243a52297d0bd489db277fb080105e4820f4147a167d049c85a4c16021d210e94856742f521e490b0e4bbf610020bc9041e82e2471fa0b3d049c859f43a020b010b498e9f271fb083d051e828e43a2e397c9fbec3004478215b1049d874ec19b609db05dd826ec5afb15c91778826243c81397d8a9b8a5f610020bc90b40874a42b32159d04718c2f274fb1d290ace8587264fb14e90aae489f610020bc9041e8246462b20b3d05ee877ac17d617eb040d876742b660bb30fd9859cc3f1617cb0f1585a2c1616) (ReplayFast.packedGroup 6 0xc5f10cb8dcb2466f0bdb0f204f4de18020c3d061782ffc172e1dff0faf8207c6e5a0bbb0fdd8336c13b608fb0f6d8571c712d3c378a7f823fc406e0b17181b4e0de19b616a719e84c0de6fae15ce901bc5f242d521ea91d334df5e2efe27d785bf877bc18be2ed719e88f75e2d4e09a70ad38336c13b617db0b5d87b6c18f622d6976bcf55c51ae26d7866d82eec3d8e3097116bc30042f9215c90ee485fc43be22238946bc30042d7608fb0b93857243b9216530bf882e943c821ea1047c4f55e187a08db05ed8336c2fb617270ee38855e667616529f2bc336c3bb61ec7057d8e25a74af0c01061e82f9c2bae1e9f0f2f82d7c2b3e1f5f046787474104a16190b368a48479421e41046d82f6c19b617db047d8261c3b8e14f911608e86c3c99219785dd87eec19b609db047d85c9c2b8e1cf90a7c8294c16b22e0c9a4bcb6142fc216ce9c4bc73e46f6214f8984bc76ec2fb63b3a9f8bc20f43ca608c30fa9888342bfa3ea705ad87d6c17660c730b5587eac690929178511857447b292117861782ffc18fe08251c708e182742f1deb0bf5856cc3f660aeb058589852682f0bc9041e8794c2fba0aeb0b75827ac2b660bb306398542c18d61d5b0fb98322c3a961f2b04b58266c15361e6d18b38d39c6d4e0b3d0fa987d8c7d4e15d50e94856745cba3b7a9a73c2004107a1e530f1a859543ea63ea71106856f43b7a17bd05de858146b220aec9eb3c565c2b6e082f0b5f87ffc52cf0825187a4c59e15d615b30b258296c3ab62ac70b7c4e99e156e08d705db8bc342d761dbb066d85f6c3d8e3b3a9433c2f24107a1e53062a8da9c167a1efd0ad187d4c7d4e09350aea85b543a520a250ace873c4114a1ff905344fa9e107a1efd13824da9e107a15bd0bde82812554f166d16e34ca9e75360b9e9153c2004107a09190e8c82404672138a78ff882fc447f130a78b2a87a4418093f27840082f24107a0c81054085ec43f620b3d0aa48e6943bd535278f7d8301c5ed939279f4a825a2524f16bb0add8849e19b61ddb046d82bec7731262784fb85bdc3f2e15f70abb82bdc2cce0c77053b8225441ea263518744809e2a7e1d1d05bb4bf1e14ce1d1d0ecb49f1e107a0b3d056187bf42b4523c78bcb874743b6d2dc798e3856c43b621631061889622638f093b0e9d8336c13b608db0f63873ec6b592ac7841e8951c3ca522c7919a8dcd4598f30e910404d31e6e8e1577057b821dc3eee0c7716c28dcd470c137478e8e85f84185e0c7f0fb7876bc3bfe1f5f15fa8e1824a8f2e470ad1856f43ea60b3d04ea89c125c8f35390f294d91e3bd617eb0ad987ecc15d620b51e23c796c63352c4784a9823ec39f60cdb04ed85a9c190e33d11bce4be1e139e091d043b49e1e2cce091d0a8b4ae1e730e1f1b054d8c0542b660c730ece8ba6a730f1e5305d18768c3e86291b05e187d4c14b61e5b0ad987ecc3d360b9b0bf58c982690f0bc90f29875ac15d61f1b0fee85f743b46163305ce87d4c3f92165b0f2d82ecc3f6614eb0bf58a3542ab92907841e828f43f7a161305494b81e107a1e530ef58296c633621290fa987bac5d6608330fd987ef43f360a929803c585429fd20079874876c27ff71e530ef58296c680a21290fa985cbc184615511d72887ea6bf71f1b054d8e7ee2b660c7304f58c5e243f7172f0b378247c3dde16cf104982f542a7209550f2c87d14150a2c6306034e3ee7af61fe50ef74c3ee158624a9052c88b225ef7232d0bbb8787411ed3b7b840087bb414d20cc10efa4f5ee29ee2d7b8e8e85cfa6af71fdd180a82bac2dd60ba30ed1856cc17660c6b0ef58296c12d61e6d163d489ee29ee151d053f4b1ee107a1e531c5d8e8a270f7080105e4832443b5216810490825226f770bc90f29858cc11d2155c99ddc200417922a9b182d82bac2dd61eeb04f5856cc17661fb306398542c3ee6160b04f9874a411621f310eb4821443e8209489c5dc20f410fa1fbd0476482ee122615130f6987af47ea209a69d9dc30f4529a333b857187b8c49393d3b8aa8858647605353b8ff28305411ae095704aa8590c4db53e3b840082f243ca61f530f1985ad417521e550e9485dc46ab1343b841e890ee6da615b30f8d82e6c17461da30ac98264c3f7a0bfd148d4af6e62b217dd1b698fb4c69a615b31d39898f273b71e53052d8fb1443b709d50fa94fb6e3cb217a4976dc56cc2a161d28936dc30f43bca1fe5060a8585415ae08d704ab82edc3cb217a50f038241c2a0e0cdb0b6d8276c3df61ec70b53853ec110e1f270bfd8cf44469217790f9c854e43d7a09f90f7182c143f260cb10a7282dd244b717f505f64f16e17920869046682e7248b71f410b404e16e17922b591c6c4c16e17921e530fee85f742b3a31390ad982bcc3e3627ed0f988768c6b3708e90b19899743a51299b8a7e8b83263371e531a6c85f727d37159d174dc27ac5cf1369b85ac87ce43d793a9b8bfa8f18a5537080105e48f4644e362129052d8796c2ab615b30fd9859cc15e617b30f85898624e37080105e487c6c2d3615b30b39826cc2a162318928dc794c54521da2948dc20f43ca60b3d1fc1877ac2c662724930dc27e416093a1b8f8187af254370bb913754c86e3e1a0a3112104f06e3e863a28960dc5f243bf60bfb066d85b6c1776153b1af54ffae2f92094d19908261c3b0e1e51066d8276c17761d3b1af5c26a44bd71e310ad84e7ae10020bc91c5a8e9341162292d04c88c3224dd7174d1d698f0ac1906158304c185a0c2efe20eb054785fd42c322c6a9075cddac2c32346a97b5cc9ac1791376b95b58834c2fea2b2a95b5c3254725a2d6b1b968d9aa5ad70bbb0fdd831ec19b609db0bed85c9c2b8e15a713554d9ae18022c6b1995824347ad9326b847482b445e260bdc9635cdeac68d70c010be48310418e20a7105db832546d3a1ec89bd5caaac107a15e90ef4886ac53560b0f044787e3c167a2d3913944a6ae565631ab94158ccaa4357083d046f8aa845a720b3c9355c30f4192a319c9555c20f44e560b0f044787e3c167a)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1b045887a44132237cb28205b5062b9e23850eef82c5c2efe14ff060085f242e7e7e410638859c43d52353b0eab5f90616fe1def167b882b4491e0caf0ab782c7c6b6a3b9918da8e5229483624104178590c3ffd6241861e8573c2c8623850521854fc17fe0bb705cb876bc103e1ebd04aa8a5447f7e1ec6a820c20f42b461efd05d15fe0617921e5304348bfe43ea615b30f2d82bcc3f6608b10bd98d0e297030aeb04f5856cc18e609b304f98d0e4545d6d8192e78d0bc130d75818fbf820f43ca667010b1e8e614107a41811b129ec0452de1da2a0c0c2f242c9248812b40821a455522ff8ab40c2f74f1021da30f8d8226c1936169b0ad982ecc3f66167304d98542c11d60c8b0eb9857cc2aba3db51dd75e206107a15bd1b128568a9103370505e48794c15e608b11dd7821a417ba1f530a968bfb42cb567018ac78fe0a8e03158f2a805ec0617921fdd0bee8c66c10d22ff90b2d856cc17660af30a7585cc42a5a155caa80c7dfc107a377f1a1c8798418c209b30ed985ecc10e60a7316dc856cc17661fb30639859cc15e6098b0aa58272c3c56172b0ad582bac3e361e9b0a7582c2c3c961eab0f2d87b2c10363f7f127f89bfc2b4615bd05fa89ffc4bfe09910ece82b34550a1d4c93ffc75c414aa16b50f2987d4c2ec616d51affc2894154925ff852c882d43d221655185385cc42d6a09850b7c49bfe107a17230f7e88834177a24f304c8876743d9924ff9a028768c69e6295f0ece82f727eff0a1d1bd08d0ea6eff0bc9108f8ffbc76320a1d1e6f8befc13661db30bd9856cc17661fb305798302c3c561ff30a758796c11623baf0f48826443b521fa904348acbc17ba155d1882882d27f7f2c6305424befe17921e5317cf8857c15e616f30f79827cc2be615b305d987ecc18e616730bf98592c2e960acb0ee5830ac11560aab05d5823ac3bd60a5b06458562c2b961f2b0ed58246c1336161b0e9585a6c799227df05ee8e4fc3c920ba9102f85ad2727f080105e4820f43ca60849174f8fa7c184a1e350fd4859543ea616330619859742b461d4d0ade8760c4f8e1dfd056685d94455927df840082f24107a1e530bd4831a43b3a2ff90f248ba7c2d6a2b2f0b6a827543c660a890ad1828042b7a0a5915e489f1a79bf0bc90f298997c5f3e215f0579827cc2be615b30639859cc11d60a5b0e9585a6c680a1da314af82f744abf0c69156c8bfe252bf1e530b198557242bf0bc904588d47c3b521e48932fc26cc2f6615b30fd982bcc3c561f1b05858796c11621da304c88d3ca40bf09331542855725f3f0bc90f298302c2c1615b30fd98542c11d61ef30a95822c4775e1fa904348d414799d3e9f9c4f85ad25d3f083d0f29829542d6a2ff90b6a878cc144a15a30552856f42ec5389f84008794c14d20bdd064887a44132209330b4082be42a9a155d049087c24725d351f8400822c4775e0c91049085a02423f080105e482bac3dd609eb0ad987ecc18e609b30b05827cc11623baf0648876a42d0209210f244ffbe525e0bc90fee8a01410d2160b045887ecc3de53def9e64877ac2fd6081b0ad987ecc2ce60c0b0585829cc78de0c1510778e4b46cd932ef849987d4a45df17f504264f3be17921e5305a48a0142f520ba905d689b3a41df266f05a48cdbc122e366d04788b3dc39cd336f9c2d829fa46df1797060a8900a5adf08010ea482d241242245a94b7c56f42b45316f9dd7875246cb21ef29737ce6dc29ed366f8bf08e9ba4cdf0c1d053f4e9be5b0a08769537c794c2d6a226f8aea87d4a78df17e10a7b4b1be10020bc90f29878d43ea60b9d04ae8f2bc3ad223af0f2449ebe725a0b3e9dd7c7eb43e612baf863c894e4114923af92d785c942ee2289d063c496be100209f10f2a8280415820cc31b06882342fa21d850ad14aabe124a0b649957c2f243dba20049e57c20043ca616b50e7482c242e121f530b408284c605a1533063c892a412712b2f8400879242d6a09210b6a82a226a5f0b350524829a2725f35d50eea4a4be15d609eb0ad9831cc136609f31517498be15e639fb04f94a8be17921f3104588e1ec10d2356c9a17ce0dc2ca5242f8eb487d4448b609489817c2f2415d61eeb04f5856cc3f660c730bf98582c13e608b10ed48a5b26b9f159d17564973e2e4e1f27066d85b6c3a8e08c704b6877b26d9f0b9d0eee49b3e599e1ddc9d67c22544f992acf85e48794c76323dd89e67c2f74599f16b5049985572499f09770e7b89ca2519f1df705f085eda419f09830b4182afc182e0c8f041b886aa569f3e6d06004cd3e1262291291a7c25543cb21fa496a7c7524500a17690e944e53e3d8a367915ed4c53e2fda1f9d04844f93e3ac608f10ac982d2418b6167304854c93e46da0c009127c7b8c11b21ec3057e4d13e187a09531f4785af410c60c63066982b4c2b2e15b704fb87fbc3ffe0c530b9382a9c19b617db046d82eec3b76218f9b9688b5a7d1f1ddf058b853dc406e177f0a7f877bc16fe0c5f1647cc03c1879348f9f87853da491f0c01061e85c9c7cae0ca69047c24c43d613f0f9387832543e2a0c2e9387c763c49ed3b0f860085f243a22171105b382b9c3ece17c50f2c825547fe9310f8add88b5a421f0c3d0eba825d46e5a0bbb0fdd8336c13b608fb0b938571c39f214f905298a66c2ca5300f96fb875d46e5a0bbb0fdd831ec19b609db0bed85c9c2b8e215696fbcf75c67a23d57136b830f42d761727116b8594c3f760c7b0f7182b8c13b617db0ae38927259ef1edb18848f55a49ef31b71fbb896dc19be081105674fdde187a27770b5e896da4eef25b7060085f24187a0af50b7a8205c3fae1e9f066f820fc147e153f0bc082af4159e16ef101385934130e0b870bc38336c3bb617db05dd85dec2d4e15bb065385bec6e5a33d10ae4877242ca61df105d2826a43d1234c892dbc86dc736f173f04088573a636f3d7b0a7f486de187a09531e1b875d412ea28b704318334c15a615970adb87ffc496f165316728dcb2516f20371e9b82dfc162e177f0ef7830f42b9e) (ReplayFast.packedGroup 6 0x17270fdd8269c3b8e09a918748cf44659a17d50fc9903c616ea09130eaa87b4adee30bc931b8874a42a160b0b0ad987ecc15e60c0b0bd9822c45ade3baeb1b8c2f24cae217dd13c1827ac3ad20c7304f98eebacae30bc90bb4823a462dd5971857587bac2b661fb304d98542c2c16385abf38c78744f9a6b50b738c7eec13b61edb0ae38ad3c47d946718f638571cb4e30cdb04ed824ec3f762314a938decc419061f7f23585f1c62cda7470ae38c780c39c96c71860a829e298e3295f0ed15d1c6180208250ff08d9843d8e15c70ee38336c13b617db049d87eec17b630e937d8c76c47a4256b0bbd8c255c2c860bb6b3d8c2e5c2c860b66bdd8c24ec50d20cdb0fc382d32e7630c010fe2876c42b620a51041887902db630b0510d4821542e86661105d1516c6187a177f0f5e566c62cda0c4d04c38761c19b609db05dd874ec6e295eb1849d85c9c7ae21d75042955ac62ca21e40b358c5fd412fd46b18b9f8763c18be1d37047f82c5c3bbe177f05bf8563cf26214ff0b21880842b9e1ec70ae38771c182a5861243088ce46cf20cdb04ed85f6c195e093b0fdd82f6c3f8a30e91b368f5c2f663173f0fbf8763c18be1d37047f82c5c3bbe177f05bf8563ca26259313c98853fcb02226e4bc98c5854b5215931860a96184ae2271319372853faa26317c9366883054b0c248612b8888ce414fe14ff18ac96f4429c209e11b368236c15b61edb0aed8e4b419b616db04ed8776c2cea09b50b8a854543e761f47055d855ec3f761747048482c7c3b1209a904b691c442b7e1e310bfa87ba47baa0becade8c30f49da20a6d3ae8937443c9a094d0b8698d44181a3650a6e8df2442f9175d18f2982f143f8a156f0657859546cf23cc90ef585facc3a315b30fd9878ac3cb66ed190ed85ad29da30c3d0adf91c44163e67613c4885454130e0b870aba8336c3bb61ec70b538329c72b96cd1861e8573c104a1fe13da887b942c2a1de50ff2853fc163e1def167b8ee64491e08fb13fa8336c2a261ec70b538e5243d797b51a4c896d46f1220a7eb5a8c29b4c6a271513db087932c6a30c010b8687c343c820a0d04a68261c2b0e0cdb0b6d82eec118e30e913908bc8ae2a30c01061e87934130e1d8705c385e1c19b609db0eed85f6c1776177b0f6385a9c3a760ca70b7d8c3a46b5a33d10ad8853e414a60aa10b81876e2c8a30801041e82464163209010b80877dc3a2a0a0f0eb882954114a15cb05d9855cc141616eb21b051e463bfe089505e756e46cec217f50b368bae42ca23320b1c8c28343c121f59052887f045ea20a84bac8c3004187a23490a7c9e6462ab209591dd85a6462b060a78a4c8cec645b720aeb0b7587bac2b660bb30fd98542c18d6096b0eb98582c3cda51e0ad48c794c143a62913948c2baca52364e114c258a46143a72e13cb05f246130e1d87066d8276c17761d3b04d48c3a44bd57891b3b0859b4130e1d87066d8276c17761d3b1874876c42ca22eb8a788cc3a4522577118f18856b2ae230a1d27b059c4610da22eea388d6c442e9a7d10ad88dc4443b46082329305cc46187a095304318318c18a57d119e64877ac2fd615b30fd9878ac3cb669110f1a8cc145c1569118b5a85b54a4c1711184008326c3f660c4b0f3c8c234187208391d5e9584617321680b308c2a6c570637d0bd08c56cc17660acb0ae58d7fae4230b230b3699d842fea15870b6d8591c118e09270fe685f34401a15510ae15604676322db9057585bac3dd615b305d987ecc2a160c6b04b5875cc2c161e6d28f087f94d7c15be18ead8fa9ad7c3083d060e8567416e23b19057585bac2b660bb30635825ac13361e6d1ae7853b414fa1f62b4f0c2bac3cda15b306355478610020c1d0ace82dc470b62d6d0a7685d0414421560b370c30042f920c710f388896ad5c32b831a8552b863a9a0accb970c2f243ca664e10bee87f746876093306348de844f9216b4b270c794c15d61eeb04f5856cc3f660c730ef587e6c153637a104c9820cc3b454f618ac196184d0c2394eb3b0c59b42fea094cbdb0c261c2f0e0cdb0bed8236c3d8e16fb24b050d862ac22804beb0c5854182a0c2eb6b0c59b42fea155104a68cc848ac32c3904c35e5863ca616151f948fdfa92c30c01061e82094469241618a7c87ce42e722f84b730c30543fca0b4ebb30c5c9c424e0ca6b330c296c3cb615b30fd98272c2d962814b930c2f142a8952618f2987d4c14b61e5b0ad987ecc3e3617eb1e648e9cc174629431fc1561866eea3b18b430c8ce490c309b30ed985ecc14e615b305d987ecc2ce61e2b057587c6c29d60b0b0f2d8206c799224fea5d0c794c3ea60a5b0f2d856cc3f661f8b04e5878ac3d3617b30b6585ad446720a2515d782a943b321762a8d0c792412ca16b4a0d0d1c043dca0935059a85854182a1de50ff294f043fa652a13e505aa86117e1dff0b2182f3aa54315cf0b9f8590c29fd7ca1862f823fc86421fed060e82dfcf14214fea250cfc5c2b4578a18eef85dfc3b1e173f0e9b8573c162e0b1f0ef7829fc759e09e30bfa882b4964216530aba8cf44636a3b98a590c254c2e4e280b12e758c862d8623d4a190d58841742158f20e092e043fba17dd0f4e8597416fe177f0a7f85cfc4dca1d370eef877bc2b7e0a7f0bfa8ea6c13c66d80ab10c20041792083d0f29927043fba17dd043485ea43b3a1633045882bcc2de61ef30af9856cc17661fb30b3985fcc2e96158b048d8582c2c36169b04a48768c2b460a890ade8760c3bfa170105008248415860a5905228af22a7831d8f30e058f062f920bbb04bd87ba413516dc1847d82bec19b61ddb0b538329c67a21f92ace0c236c19b6163aa4e0c20049702170118175870618be5ec0a0e0c307497023b18af60c2004107a75810f1e854f42dfa0a3d3fc091d0415d616eb04f592e042b660bb3063987fb42c9209b30645827cc1536352f1dd79410411220c910f4885d442e86168104108234496820c830ed18770c948221faa3a0c794c3fba164914c29cd02968308ff36a05cd0615e6)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x153aafacc31b4a0b2386111e0874ec68ba09db0477826ecfde16b5985e48c564dfd276e90e94855a4195e173f0600830f4c4b20af50b7a8205c3fae1e9f0ba69056416ee51598fe285f84b3614159860e90964107a08dd2930881542baa1da305d19cfa460e60c7d04bc52966178617e30a99549663e1a15acb12cc7f14a731425985ee82574a4c15c598b0c8325464394c59866c87f02e8b3093b04d85516610c60c63042951166187a09530aa182d0c7ff14859860088c042f91505985dd9be6419b60a51049d876c2df330c0105dd87eec19b609db049d87b6c2b620a310f2052e66172e0a1d0b3354e663a6e08ff3acc50e66143a081d04fb825fccd62238abaccc5dfc162e7998b2ccd1624174a1508bcccc317ced320b890bf09fa64a333166d314c586662f9249e9196e5fa66dd32156d150d5ba6614fe081d0a7f5da66fe32166d394c91a66d53208f7050e855fad533081d060e857dae5336299294cc99bc78dd6299bc4c8f5c461d20bbb0fdd8336c13b609870f6d8571c81317899849d874ec19b609db046d87b1c3b0e409990108edd2fe334e19338c98c62de330979278cc79e43b321599198459c662aa26d610b36977a4404230e90f63887443b616319861e85544dac217f52cd88580c68e2177d0f61924647ae2087512a58c3a2923317c9049d854ec19b616db05dd82fec78a209a8a70cc5f2413c2366d046d87b6c19b609db049d829ec3af61dfb052387eec13f60c471874826a42aa20b550bfa859b43f3a1fcd0b16825a4169a1ec30b048cd3c13b209f936d85bfa63ca66b69110c825e42b6609990f8d8e9cc3b462ac13cf45cfa63f160c4b0ad987ecc62722e0aaef4c2eec3f760cdb04ed8261c2b8e202133b05e7a67f061e331f1e5a7a6121a1fc0a4f4c8084bc1215c705f889b3283d31f8b0ad98e76abdd308ef04cc87a64661176e98a8587c2c2b6616730f8d8556c3b467fc905d15cba6126209b0a974c7f143ca20b04a174c2f243f9215a9223487b94142a0c150bf28579416fe1d8f3474c74dcded214feb874c30f412a61ec70b5387af42bc61ed2b7b4c777c29ee08ff0ef78317c162e177f34a485cfad6d31f8b06259cda62b661fb30ef58296c19362128aeb4c5c9c2aea0852a6b4c30f412a61ec70b5387af43a261ed2acb4c269c2b4e09db0bed87b6c18f65648a0b4c30f43d8e1ebd04de8df2a9cd3095319e888f543da566698efd82fec19b616db05dd854ec9e217269860087904b3820c10a134c20f415860b3d17c88786a98d315af33588b62aa8d317f511c5591a667c2093aa234c2f243ca631591689932a417124ba905ee8567418d21d9d3c94949843b461e3305e185ad47c7a092b19e98adca97530bc9041e8794c11ba52610b19830cc12661da30f8d8226c19360a9b0ad982ecc3f660c730635888642b16096b04cd8312c2ad61f9b0e95879b412f216b5052a82ea4b952081d2154879f42cfa16eca154c80743ec616ecae54c20f4aa52161ca654d52a4763214f6aa54d10a43f6617b304058582c2f160c4b0ab585fac2b361f9b04bc879e44106692905d187c6c153615b306398296c3a56792905ee820f43ca61f530619824cc2d6a0a552294954a62d26167d0471514a6a4e2161cbc94c23743b3a6ae0b494c2004107a0c7d059e8200c74e617fd0fec828e4187215b30ed185a042a160aab052d88864113608c10b6082ecc3b56091b11018794c17ba1f5305618597495c144298a95873ac19361e5b0ed182e8cfb927fc90ad992f22ff93083d0f2987e2c74e60979063e9af243c661633113e8c1cad7931f530f2952f26680a63c914af82f72c7930bc912af8794afb931e530b2a8ab643ea54dc98400820f4939209190a8c8543c171e6a890b3c527263ca67ac9276499b243aa6175f050a9e922dd930b511fe553b26534215ff050a8c562cd935909050a853faf5934b89316487b94192a57892a649fe22c5931d3734648b5ecaf1254c93fc4830547af554c98f298754c12ee0c153d24563262d8617d2b464dc324107e6f48b864c30048192164137a45032611fe67490f4f9bd2616fe08ff0ec78317c8e9167498eef91d26c8926d49044b873fc534231590bf28579417de171f24a487cfada93085f3fc485f942bca173f058b85dfc3bde6949858f92526cc9229991647880843d8e15c7066d8276c2d761fbb2b24cdcb4fde1664985ed8f0b459ed7a49841e8ee343c56152b0e95856cc3f660c730ef58acf418960a9b113982cf2a893096b057659126af127b8904bb83054771a1e2b0a95856cc3f6609b323045fe2662b217dd0f299498482123138abc4c73dc53420c1518ac5ee263ca614f7060a9a42297130bc90514858a42b5259090f72830542fca15e50e9b8f5ecd31214f6a2c4c7b1c2d4e20211d185a62616fe08ff20c4829fcc313159d1abd506262ada5f09062f85dfcd9114e898bfa8ab2aed1315b30639877ac14b60a9b128d82cf2d5131f8b0625856cc3f660a5b0f758326c63361da2b644c2c5c3bbe1def0b9f8ecb410122c8f101087b1c2b8e0cdb04ed85aec3f76372d0ee457c26180217c9061e85c64193215670b878263c121e160f04f18202418ca1e0704838336c2db60bbb0f5d9d822ea13083d148d82cf43b4633710ef5564263ca6690998ac87f742fba23d32930904262b661633183057826404217e11808538262b525270bb04cdcb413521e890f64518261002160b06259a82616921d4904bc879e41582376ca104c2f2418160aeb1fcc5b026834215a93d985d0262a1615b30fc5825e46c861e78ac04c5aec64a20c3d0b5d856ec3b76294d066d8776c2fb616a7057d82a9c67a247f18e7c853e453360a52b5f8c30046f620c3cb9f8c56743a5153f185368c962c7e30c010be48d984123a1ec70ae38771c19b609db0bed85aec3f760bdb1b969c7c6135215c90ee485a2475b17ef196be83002bde30c3d233899bc44692369b0a7c59bc611f61cfb066d8276c17761d3b118a5cbc62f920953046d87b6c17b60cdb04ed85f6c3e0e) (ReplayFast.packedGroup 6 0x158f30329c894f4f20b7f0eef82c5c3a6e5b50a0b2d7194f8ca15ceaf32c5f742cba2ff90ad98302cedb21f0b0b398556c66096a65841e87d0c764a34e5059e589961002092136625f1962bbe5324ae32c2004107a09190a8c877dc3d8a0c78a232c7e2c18960a4b0ad987ecc18e6150b2a6258196a64a6fa50ec78317cef496fa5841e942943ca577a5b3d2820942b9d67a58eef82dfc3a6e15cf28d28320ccf6216430ed187ffc17fe0c7f0562927e46cc21f6f32d2c7b1c2b8e0cdb04ed824ec3f7671a598748d5c2a34b1fe1047f82c5c2efe14ff044a856fcfce20a7f2cb89ca943bde5aa5bbc299bc4b64a7f84b952cc5e411e215b3060582d22f94b2bf50f585729610020bc9057587bac2b661fb304d98542c2c1621e90b40522963c3a7890b852cfe84928950a5a19282bac2b661deb052d8de84904a1ea30ac987ef48e4b0b3d0bf187d4ab64b1dc7233885f6c17b62b4ea992dc094a44a3a16a192c2f242fba4d250fe4900929a4b1e5324929db64181615b30ef58bfe418664824a492c794c1616265d0fd9830cc2fd64824af12c2e6c66da44c4a712c794c15d61eeb0ad987ecc14b61f9b0fa9830cc13257225acb88a5e2a44b1ec538128c5643bd617eb0ad987ecc18160b0b3b6c59096138a6bf8a212c236c3a761e410628876c2904b37a104c95c09617721ec51e6499b62804b2be521045ff1611fe53c50b8787a7c119e1f5f0a97821bc173e159f0ff08225412623eb4a9e2c3004187a45c538e282bd42dea0acf1e228337cb3620b2ea2e2c2fdc601a1ff704c79b584151d71c5bb62859d4fd8a08950ae75fb16185e157f0f5f87f84b72176c59e069eb142afe78910f5f5eb162b9e52c50e9f85cbc18da22c6a962d0b14c58b7e71053f50b16137e67190f9757316104a5ef0b662c2f243ad21dd0ba62ceb3c569d54c58f758782cac8944c58fcd8316c3f6616730f758242cac8950c5847885522c18b1f5d058e9fd162fea6184afa2c55a43a516f458fdd88cd413b615c71b3059d16524e77792c7c823ec5f4222d6a5a2c23ec3db615c71b308d6b2868b0c2505b25f5163c3a392caea2ca44c2aa2334f0f18827e490b2334905aa94ba43d8609d8a4a2c2f14e5d171458f8d8326c153615b30fd9831cc2a16160b04f595916edb217dcb322c21e42cc217910b0256916187a17f5048e8202455961dc90b5d87aec2b760cdb0b6d8776c11b61ec7048382e1c3c4e3b7506268932c2c0634710bbe82992ff0b7c710e8a9be1629f26bf10e7c5de1611b65a710f6d59e162aa26b04a3c2c2bacb2e215b304d988ce2970b0bc90be587f2c2b660bb304d98542c14164984a6c2c2f243c56152b0ad987ecc1366150b0b059261646723e78b8c2c80843a3a5e04b0c2c30042f920c3d0b3a826d43c2a3861049d854ec3a760cdb0b6d8276c11b60cbb05dd825ec2ef61fdb0b238761c149a1f0d0b86879043b121ebd0b2885d643f821f7904f6828243b721fcd04d4824c444554f058a8582c2c2b661fb3060585ecc46720b48b582c3004187a30e9050c82eec3f76087b26e88336c13b61ddb049d877ec3db615fb0f58828c44bca1e41066c820343d7a7e058b8682932bc0b78991c308c3a414321fbb26e88276c3db63b74ad02c74a43daa16b4a502c893470c172058f8d8326c2b661fb304d98542c2c164c05919c8e16ae80b09a30f8d957e4193544058fe493822f00b093b1b9a9a01619b61ec719665c0163c3a6718a802c550410a16005841e82f7c53423f49059e5bfe6144a16a4a7fcc20f43ca60b3d0bf587ecc3cb672e10fa95afe67fde6f70a5fcc2afc3fc21fcea9fccd7b4100163f985e4876749bf17df985e4822942f524df99fc19d7e612ba1d28aafcc56cc3f6609b33cfcc8ce48c1159f985f482874edf149f99b3089944415951f985218d9843f061ec71ce88336c52c14ef99f0493de2edf342f90b0a8de844f923b8cbd7cc254cdb820ae30f6987f5416ea15a50e7250be6107a16151dc68b6c42a561d2b0fd9831cc3f360a9b1888563e618020c3d05dd87eec19b609db047d87b6c2b8e41610e7c53de64eba7ef0bbbcc30f439f214f91dcc82d643e723650b5bcc27e43db609db04fd54de63df21544b1bcc7474591d43798a9c82f5449da35271b308336c11f63a8cb2bcd9924415a3b993b30823ec4fea0cdb04898544ce1d24588bf3cdd8e43afe4e78b73ccbdec2bed4e79ad3c9e9e4570e7ed90b0a853daf4f371310b9f569e6c312357b0f4e82674a67231b71afd8ceec50721da305d18770c2e865fb90575965c42b661ee50e9b877943fca0a5b1a02982e47ff55fb9840082f242f9217dd18bc8a5e4633615b30b2d8256c2ab6177306058262c2a961e1b05d9831cc2ce614eb04a587c2c52be385b0ab485da43dca0b350e9b877943fca094904b887dc42d021791187d82084118660b90acf8337c2d7e0cbf050b822fc2d9e0a8f0f5f87bbc2e5e258904129b9c412aa1e590542826a461d21ffb1b65825a2c17330071c7d82c7c2b7e15cf0ec782dfc162e0c5f0eef823fc2efe08250ff08590cbde15339bf6c87b943a6e0be5040a858542dee09f705bb855dc2cce1e770b3b821dc3f6e0af70bbb967644ca63a6f23ec87ddadc73161504c9538e62c2a1592bb1cc2e243afe4a392d1c518e62afe091d0f5f568e62e7e091d053f528e6d7b23d7b0ae7986246af61d8f05bf82c5c736e1d37062f8777c11fe177f0b9f853fc3e2a099d3f6c8c4e417ca08150ad982c7c3bde0aeb1329856fc8fb3082523388d984bde16bd98bee82bac13d615b306398296c15361da305d18c6dcebb31e53170387d4c3e860bc33a845676615d609eb0ad9831cc15361da3170382e8afdb31e531a1d8d6e4a5222ad2bb6ccb53c179156d985dc99b669b921fed042f8563c3afe42e905bf8763cd6b21ee5050a830542fca15e534745d36618121e40aa6cc336c180e1744a26cc5d0c110978d98b6d82b6ab1b320551e548a15291b3334f323485d12a1b33d710b369e26281b317f516c55fd662db6)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17852dfa82bb43bb209710fb8823c42d021e55244685ad43dca1d370a7c853ec2db6090727fa85f2412a61d950bca854bc7db61ceebf66c320cae6a78cd26669db36143a16151a1d59b36e99a1ebf045f832fc186e0cdf0b5f82a3c2b3e0a170e9f82094b64a32cca666d53342e7d74cda26685b3aa99b40cd3266c573c899b2339336c5e3363ca609b30bd9856cc3f661f1b0f2d9ccd2819b0bb90b219aa84ef6267b104a787d7ce6a9674d85e48794cf29a0c831b5487c6c6bf615b3052d87d4c1846454d046e95534880a2054aaa6c767419864eb4a2a6d6754d1a9794db6da9abd4b96a5a553786826748c9a161515c38560c3d0658b51254878d49eea68d4a326c20041792083d0f2993ad4627215b30ad582bac3e3624f50ad18daa4a08222c50611892a4630a1f5305de8260c3daa17690b2d8796c2d9a177f05bf82ecc3f661d91058b82f2c3b3617b30bf585a041826488d2ec687b945f9a64f4aec6c5cfc2b9e1d37040082f24107a1e53189c856ccf4f214ff04e5856ac3e3615a31b5494104184624a918c287d4c177a1dbd0bde87b542ed2165b0f2d85b3417661fb30ec882f2c3b3617b30b6585a041826488d047f8777c104a508ca446c77942c7208e4a846c28943b1e5f0d0ff28b772be1b0c5f370a5bc3610020bc9041e8794cb7ea35fb141c8568c6d52504106118288c49521f530f4182ef413061dbd0bde8296c2cb61e5b0aad856cc17661fb30b3985dcc2a961e6b0575879cc17960cab0a758766c14d617eb0f8585f7418261e6d0e948deec3a1a0aed0bb487dc411e217910b4085814120a1e851e4287c84c9ea0ba105bf85dfc3a6e0b17047f97fd618be15cf27fac763c104a1ddf0ef7856fcbde20b1eadfad8fd4173a17dd05b582ecc2dd563f591898c4e287eb170f0f4f87d7c119e159f0fcf820943c3a166d0bfa82534130e17873db08336c2fb60a1f046d87b1c2df61de5066a88d2429f216b535f88315439dd6af585e48794c118624a9346a93dd43daa09d50fa98556c2ce61f0b290a593d670da1515044a85d3ab1eb17c904a982a742d3a0aff0469822fc3bfe167f0f0e9c8429eeb083d323a94dd42fba3a17057588964167a15b32df09f9d2a6eb5d7519948768ca46a3624aebac2004107a7e75291a859743a160b0b05d987ecc29e61f4b0bf582cf43bfa547505225f9d61002083d0f2987d4c7f06165b04ad8556c2bfa1dfd05d9831cc2ce614f30fa585eac16b609ab0f8582914d42a5475861082f42c8eb0bc9041e8794c3f927bb50ad982bac3e3617dd1b54823a412ba1f531fc18596c3bfa0bb30fa582912f76b083d0f29877ac14b61d5b189c82cf43ea617dd1f5388962db6b083d0f298307411ba5a55395a93ad411860cc3142a963642b661deb052d8756c167a3ea70fa953ad63ca64ab50ad98296c3ea60c230ad185d3440a94ab58ba68a152e56b1ed504ea8c6145ff215b3142a572d63ca61e2b0e95856cc18e60a5b054d8fd12f16b0c230ad1562d617925a05309a8cca2e16b1ed30f118e52ac16b1e530a8587c2c2b6616730f8d8556ce66957358f2982bac13d615b306398296c15367335abea87d4aa66b14eb1f9958cd6180208db061d8edb2ba6b0ba70be987b4a9a6b0aeb0f75827ac2b661fb30639826cc2c1609f31a1c9d852a26b3a9b053f584d62a160b0b0ad987ecc2a961e2b057587c6c2fd616b51fbf8568ca08215851b5388832a46b0bc904ae94852846b0bc91bd082a0c3d064ff93afc8e85aa86b0bc90f2999094687209b30bd9856cc3f660aeb05858796c2fba1f5304ae906843a5177d584ea87e12afab0ac506118768a8fab1dfb05fd8336c2db608db0f63853ec569e7590a1eac7f8441ea5dd5b7388c3a2dbab1e5304198768c3d4616c505615175673a20b78bceac30cc2ab959d58ed187c6c153630150ad9831cc136609eb0bee8e75447a60c150b0a913548dab6aa123aa830f42c8617830621832fc186e0cdf0b5f82a3c2b3e0a170e9f87af4104a5b24a26ac77dc199e23390ae75a356b82a1ee5045a824d4182a16150ff28779494aa7d5535508573c86aa47558f5f8253c3ebe0bb705cb9cd563ffe0bff0a9f9f1c286ab16430b9f5f5562efe15cf0ec782c5c18be08250b9f87f843a6e1ddf0a7f823fc16fe0b1f270a9e9e452f215bf2e62877ba9cab0adb0f6d85b6c13b60a0704fd94de2b4ab0bc90fe49b02294ab083d057587bac13d615b30fd9831cc2a16174b055582eac3bd61d5b0b0d82a6c3b4615a30641856f4ff2a093d0ec15fe561002083d264a878642a321d1904b38295c3a1e1f0f0bc78313c2c9e1df70f278783c141e1f85040782f542a721dc5334a8ad3c11b61edb066d8276c11f61f070fdd8269c2ef230e919e882dd42aaa1da5397859a5612a677792c7c823ec39f630e9066d8276c3a0e16a706438cf4481e27af8a64ac3004107a0c3d059e857f43bfa6a150b9f85dfcda2a17190ab38595c2e1e084f05fb8c0343d1e23490412829b411f61cfb066d8276c17761d3b18748d5c42b6232e906075b456162e1d370ae78209411fe0c5f0a7f8777c16fe0b1f0ef7995e4e26225851f539af8462716e15858f93856caf21deebb0ac200417922a2f1dd7822c4485e1d28b50ac2f24c42a1e5d290adb0243a5162158e968fa9c764a154cae0adc514bc4a44650b9f8763cb1ca0c830ed187a8c198a0ac50f62827142a6a7be504b38295c3a1e1f0f0bc78313c2c9e7c712e325ef969bca4be52f329819297cb17750ff385f5c2d3e17df061f858fcf8e20ccea6f2c2004107a0aeb0f75856cc3f6608f3055582eac3bd61d5b0b0587524c4ca5ce50bba823d429ea1fe70beb85a7c2fbe0c3f0b1f8333c18de49f905968d984cb4a0adeae72c2004c0ca6a650aa682cb42e5a0b210f2e97292b1cb6d650aef95d94bcca158f3032583963ca61d0b132e82ecc1866093305e585d92aecb0aeb0ad9877ac2b1e6b64adb2c5d442b616b65841e8de84904a1ea30ac9896143f7a17e3059e5b59618be4165041287f842bbe) (ReplayFast.packedGroup 6 0x96b04f9823b42b3a1d290bbf9fff43f12580384fb831dc2bee1fc528cc9800e174256d91d375fff610021ce90ba89a7f410420a01061095b64bbfa08ff0657937f474de1fe11b36830bccc926e60aefec779413ca16f0a6fec7f147c8a5199064f87dbc185e7c711d465a7f6100216810be8875043e8208b0a0fed73f42b660a5b337e82a6c602a56fd86398fa6acdfb083d05d18768c633616eb175982ecc10fa1fbd2a2450bf63b467cfd9a028a57ab9fb083d0f358786c3e360ba3056187ef410fa0aecac7ec2674e6fa1fdca47eda5f4133a7ed8a87ec5854fdb160fd941c90704687233baafbec20f478361e52a7bec5aecd00a5808abbeccb346b59677d84a982c14150a0b7504fc8270c5fa9737d841e8794c15d609eb0ad9831cc3bd60a5b054d82e8c78361da2a2bec2074d2fa099d20de5a5f63fba3015057582e8c3b4615b3052d9d762bcfb0c3d04a982d0c2f7e0b6f0aa88e1841262093b33348336c110a0c070f5a9116284fb0c010be4876c44782093b0f208336c2be22caca23ec3004a37a0c3cac3ec59b42efe7fbd203e832baa0fb2e470ed1581f62d122988a03ec7f14c5317fbdacde95ef48f7a154f2a348273aaf7b157f2a34876ba8f7b0a153d6e906f2b77b0b871cbc9d172977b16db1a38879043fb6177d0b288ae4abb7b0aeb04f5856cc18e60a5b054d8d0128b7b1d3b181083132b37b156d34dedba642b9e41bd0a7f546f62efa61bd8ee082762837b0a153f6c5faf62cda0caf0fe298a6429fd76bd8b5f856bc3ffe166d0fe289362b57b17e10b9f5aaf613d21d350f9a832d44e52150b0e8582c2c3e1615b305d987ecc2ce61f8b04e587c6c17360bcb05ad85ecc2fd6155b2e6e8320c3b460ba31a02884a43b86174317239b4f41742625d0f678553c3a9e0c6d0aa89c294649d6d3d8b9f859b42efe6add24ee88364bfba413d0f97876bc145e202105e2919c2827b15510fe298a647ae20c7f0fb7824ec3a767785282c824c419b609db33348301c1376643d04da85ed43e8a0a850eec82a6414f1643d841e8fdf42b9222d7064f87424103e5b5d059e82ff42ffa08e4afeec3004187a095304318318c197a087f0bb7856bc3ffe0bc504988325470c25eb11fbe874ec19b609db0603826ec114e15c9042982ed476e63392a4eed4774e3bb4c6904bf54776cdba6edd1e1587f14c532157eb76ec7cbc3b5e08af064a93a22cdbb089315699eb76195e3c2b374c5ab76105e1ecf0aa797164185e20d93e6ed0364139d5cdd8f2994374680a3cc91fba85b3c192a3497187a82f143a9e2d051563543762b9e3cc90ed182e8c42522e47312e82e842efe725d372e88364fab95b5d8400820f43f7a0c7d15b68269415e21680beaec5cfc2cda455d0fe29c5743ffe0c95187a51576145e1f2f0ed782f14192a53f0b8aec30043f8a62990aa8831fcd4ba3320b72ec300412de0b3f04df822bc178a166d1ff59a976643677851c345c9762e7e17f52e2e58976107a0979163989c62b8bb2d8b2a2e82f14145d745d9c5387722a8bb621d2af693e74ebd9785d8585961766f063cc8b42ed9074643609870ec39374419b609db221257e762f6617eb24f653e76180217c9061e8254c14820bb10638829c43ce20867052b8275c2fae1f3704db82e04155209570f62859b42fea676104c38561c3b0e0b87066d85b6c13b61ddb0f1d85dec3d8e1fc70b5385e9c118e1d3b0add99b842fda1e9d0bce8798c3da61fd3368e87b942cea1e7504da856c47ae216c90eab87e5c17d27d1d318e82edc2dc61d930a8a87af4d63a16370e9882eb4124633e916ea82acad63b35710f1185c3413720882b18ec560c143a1592be8ec794c530a0b9ab68ec20045e1a0be9060a9e874176e1583050e8564c1736085b062d856cc18e6167304d98292c12162339350455876104a621d2d0e95072f43b16e3113a5687618020c3d0b8c87c64c3da1f78b10ec30042f921d110588859b4cec228210f58550763a6e75ecb20ec3004187a094d0f2682834181a170d0f868b942c03b1f152ff6500763ca642350fa957fb62c3253f0b7f6c558c72a14fed854d8dd2473a957ed9bd082a0c3d063a170b2e8fe0ad7db150b058587c2c2b661fb30b3987c6c2fd6155b1bd08d012ebdb1ddf3c48557b6187a16bd0adb9e242f3db3d391e64567b613661deb24f6cf324899971ed951c87f32a3db789104df587b6789a6760a0f6d9d34fd9a472d2c5685cfcc1da7ced0bbf91bb6b4aa42ed227682fdc12ae0b670aa787f148ed942ed8ff08573af9db3cc904c192eb43bd624a90ece856cc416944ed841282c5c91d958ed8f58828c45d2948edad2a874dc3b1e476cb076c28746f420a830f4185f742fd63f830fd982c2ca469476da5d682dfc10020bc9041e8573ca8da17dd189c856cc3cd66c6d1a568a0e452f220b51b23823fc3f860c2312548c66c177a1dbd0b2d8796c17661fb305e5853ac3b360a6b14af8fccc18261e6d0bb482bb43ee208f10b4092234c9ea5ff4b636c23fc3bbe0c5f33d6551b6183a08dd0ba6820f43ca60b9d102a8a1543ed615b30639877ac14b6151b13e387d4c2b7a78b4b3d6d6fd449ea14ff044a98b142b7d4bad9e648260c2d061deb12548fe0c2b6620b504ea82674ab5b0bc9060a8f324130616830ef582fac2fd6081b0ad982ecc3f6616730ef98302c3f16154b0be5878ac3ad61f1b0a7985a2c17161d9b05ad82c2c3cb60a730b5a874a446722c6eaa56c833c1306168304ae8fe0ab15b083d0f2982bac13d615b30639877ac14b639db054d87d4c3bfa0c2314b782cf28e5b5735305a9e334ed9a4b2da99685cfae65b1fed3f3c54cb68a5a0c1d046e969542e9a1e53142a881542b6657d51bfc514b6107a1e530bee948d43ea60a5b0b2d8796c12b615b305d987ecc18e617cb0f15879ac3e361f4b05e5853ac3b360a6b04a58768c17460af90fe18288c49521f43043e87ef4c99a08250bbf87f84e059482da3ea82212e05b080105e4855746f763f33060982dfcb4aa1e6d047f82c5c2ed2))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16cf06178273c105e7004a299c2e84adb27e79346a85dfca8660c2f0f6785b3c105e0bcf1b368538413c208db0f6d82f6c19b609db0bed824ec3af61dfb0fdd827ec3b8e30e92ea2880842e2a2cf6aa19d10cc3fc208bea219c2f2490661fdd220296fd290670aeb0b7587bac2bd615b305d987ecc2ce609b30a858296c3f96160b059597c4c3dca1d491f1d82d22a7a760fd2d8987f74fba70aeb19b6934d2dba71577057b827dc2dee6cd305dc8e9bc187a7ad33f6c9b30cbf460be50f72859dc3eee1e770f2c96c94cde21ebd0f9c82de2f5a715f7044a9e014b9a64fed0ed18288c2eee164313135734ecb261f76b669c21dc9b9241bd05d0857dc2eee31b728cc5634e107a7a5330a99454c2b6609b30ef582cf42dfa4953326682bdc13ee16f70fbb821dc9b9241bd05d0857dc2eee467128cc821b440426e7933c29540c70c20ba30ed1824ecda260cdb20b45254e2aee44cd04675454e3e364312b0a9c2ee494a61e5f05af855dca1fa1f5f044a9b9c4b4a66a52bd29d3fb486255a538ff08567ad4a778051d8a5294e107a7a930fee85f743d3a631333899164c86261f1b064d856cc3f6609b30a858592c3bd623d30b0582be4167a1ee5049a82dfcf7260ba13f3c8e9bca1fa5092bdc9d2a4ca1fa6cc305f287ddc2cee1e7733788796416f21dd90a9c8bf8414ed5593bc029964ebbaa3860a2c9c30f412a609430ea185b4c2f7e15510636830b4148e1647066d85b6c11b60bbb0a9d8ad3c400d7a93841e82baced1209eaa549d4a4ca92572938f0e95872a5275c9304bf85afc2c8648a4ae49de014bbaa6e711c3088252a9271fff063f87afc2aa25b2506369984c6cc26b04a849d7c4c70b6173f049a9660abe271fe115a785afccd9a27af0f5f59c4e9fda165d1be582e8ab6270bc92dfa92c4e3f9241a0b989c2e242b1e6512b189d540c86270ba30ed18df2cda271e530b198bacc2fb955138e8e92522ca275ce33e7182e84e2261ee53f6c8c6dae2277be32a8182e8c3b46734318db5784e3da6175d042e856b43d1a162cb309d033441e946138400830842fa15a138be48254c3d6a0b550baa826a43da61d5d05595704e180208db0603879043a721f44b209c77ec17f60cdb0b6d87b1c29f632cd0e7c5404e180217c90638829c43aae16370bab858643f8a334f1e8182b22f7c70b1706578763c3bbe1d3717bd918e4837a4de32af18be1c2d9d4de384bf824742d7d55e3acf182474117e159f24f15678e2cfe1f9f24f1c5f142efe5ee33f718547429fd7ee3913d855fabdc77ed9366182f94bf460b1f0ef7856fc2c321e591c3099bc416f21f390a9c85ce47ea57ce3ab6c9d8e2b9c71d37058b9438a99c7093b0e9d85cec19b609db0bed87b1c2d4e08a7196689aaaa1c70c5f05bf97d8a81c716190fe294362bec71ddf25b15bd8e3b62153b0b6d8591c105a1fcd0ba187a74602a0ba2a5b1c763cb68672a32d5e83004187a7ea30f8a82094cb465a630457857bc3cfe1e590b0c8b64446920b790f018fd344d02157f3f6c82f94bf461d1f04df8e104ef0a1e40ad31c5864e8c61eaf0b179408c10121daf0ee497e8c13764a050f975d18e2aa26fa3040485fbca046081f3f6c82f9411de5fa304f7831b4b5465f58afd1d3fb454a56fa3860085f243b9216bb0f5d826ec19b616db04ed8236c17761fdb0b3d874ecdd920ab104d4820c43c82095934f45968e187a095304318598c2b5e097f0ff78586410122a4d11a75fa8ef54615af04bf87fbc3f8a0b1504048f4ec2d7d7aa3ac3e85cfab5471e311fbe5aa8e192a0b15040f5ca8ed98673c32d5e9928c3dca0c953261855fc3b5e1fff150d5928e81460bb90bf29228ce3ba16bea451d828c7856587d059f5828eb0fa172ea051c30f412a649c30b5f9e48c104a562304a18750c3d5e1e7f0bdf858642aa20c6d1c30854ec3a7616db04ed8591c1376082d0616857b43b917923860085f242a9e09cf0f67831b42c321fc51040941644782153b3c11874eaac4708253911822bc2afe09bf0b0c9e01470c17223860085f24a0461daf063f85864ef0a38610636854ec3a7650593c11c5b6c13b6167b04dd9bb24e3e15023860085f244f9a4f7d0b0c8ccac5a3a15c90ee48cb343fe215c70f208276c2d123accb9e1c2f24107a1e532ede93fb43fba17dd05d18768cc7ea33d50b1985ea418d27ac318cd5270e2efe41c3041790334ed7941c3ab6182094819a541d045790f542afd56c38aa78273c59660c2ebd61cdf2c2b661e5b063e87ef413961fb30f52826942d967b42b661c2054fdb14cc38af7827bcc7e23a9ab261c7b94192a1f153f6c830bad1871f1b0f2d8d012e18708fb057d8336c3bb608db05dd856ecac914f43840085cc411620c210fe851d0e96060800bda1c279414495b438b9f9540ca2865942b9a1c794c91fa59d9170385f74633615b30b198596c173637cb05d98766cba055943a4a198e0c8f0549438f4e8567482855143864a87c54b379414385e485f24a4860a5b0aad856cc2ce60aeb0f8590e0c3a5241fd0ab4825c4b0855243b1c19f10c12e241fcbe21c2f242f921da318cd82bac2b66150b0e94855a4b08716190bf0877242d761ebb066d85b6c1776167b04d499e0c3f6a1e691d8159e0e12a20968a3c1c7f74602a16eb05d182ecc12d638bb135958e0ed3c243838fee85f742b3a31390f36856cc14d61f1b0fd98f11c3b455983a1419ca0c83fa6e830ace9a7842fba319b14308c4e2dd07083d0fee8c0544d6616eb05d1821f43f7a0bb304b587bb2e5076d030eb69a7843fb9428385e4820f43ca60a5b0b2d8556c2b660bb30b3982bac3c361f1b05cd82c6c3b361f0b0fee85f7417461da30ace82b0c2c661d29051e879742c465d03298152c0e2e6250050f9854c0e1662177f20f69600afa071fc528cc5740e17ca2906b681c794c3ea659032a81c7c6c153630150ad995bf2b2070bc9041e8794c17461da32bea8c66c10461633057585bac13d659d91759856cc17660c73043e87ef4136608f30a8582a2c17e6) (ReplayFast.packedGroup 6 0x607d18d55ca6e11fe789aa94dc30042fea5bbd062687c347db21e410f5d87fc42db608c70bf65e26e18be0c0120f5961f466524e1b3c4c93a24ca3623f93e8d879043e1a1e4d2f04880843d8e15c7066d8276c3e7616bb0fdd88b5c2a117d1b846d9992419b61f3b0b5d854243b91651b8be485944101a16b10f18826a417761fbb066d8276c130e15c71010825329c370c3d34de85fd4b77a3a9b062685c343e1a34713e75875f42aea15b50fda9306c2ca27eeaa60dc3004179217c904a98790490b208db056d87b6c2bb615690f188336c2db609db0eed874a4127616bb0fa38769c164e1fa704d385d1c2caa16b10ae487724c642096d044885ba43d1209710f69877b42e261e9d0559829a43b860c8b30f5ca4443b4541ebbe389daaafdd70c3d2dde87fc475360c4d0ee498fc42e1a32810bbe8d1c2d5d70c01046d8251c4dd152eb846d88f0419b65d68be75c3004187a259111e0879043fe20a0d0ee4831342d761ebb0b868336c2db61ebd0ea38231c3afa2992b7b5c20f49fda0ba30ed188a3411862ce0bdb5c5944f7621db0b5b5c261c3b0e0cdb04ed8236c17761d3b3295575ae2cda080d0b289d5ae8b7a1db0aab5c20042d023b9104b05e5aefdb2081d0e8f857bc139e516b91e5985ae107a5bab0461830e47f060b3d343585b547b1617eaa335c5a043f820a9915b65a9ae2f9209870ec382e1c47f20cdb04ed8776c66f20bbb0e9d856ec2d62205904d45e1ae103a58fcac35d5eacc005686b841e8794c167a3f832084877aa80d716db05135feaedf560c3cafd5c308439d16fab8bbe82df43f8177ab8f1182acaaf570ba12b6c8d25a8f5731390e745eeae14a24c58add5dada42d320a78a5d5c300414da685ca9d5c29b4c83963ab851885ac287570bbb0fdd88cd419b609db0ebd823ec130e1edb0ae3873e429f2164d35f883034141a15d8a0d5c30f42d7a15b704fb821fced570825300e55aae171245cb0ff682874183a742b05dc823fc2f9209530bbf9c4aca9560c9d355089e14b1e954ab8b9f92cac17ce15d70f4f87d7c3f3e08950b21820943fc2676104c385e1c19b617db046d87b1c2df6462b1ad6964ac2a5d4b2ba69591a64176e0b970a9f9f1c4104a1fe13af6534ae2c863c0d2b0e899baca5717c90ed89cec45c49592b84378daa44e5a43f4b895c2a3c129e098f18068590c104a5a1cb715c26cc2f6615b30fd99a30acc5717c52315c3004187a14f93cc8873e2945709b30bd9856cc3f661e2b0f8d82c2c3cb634f30ed15d0aeef9615ceaa15d2c4c1791642b8428822c288571773057991d0ab05709b30bd9829cc2b661fb30b3987c6c3cb6081b37e5c2e8cbefa1da2bbe5d67b4182a5f9d2266856cc3f660a730f1582bac3e360b0b0f2d859cc17461da3040d97df469e555cb8f158b1643a5545cb8ba6943f4ab162259199487f742fba28f93ec585dfcdb16438b05dc874dc104a42cb355098b2cc99616430faf8253c2a7e454ab165d9ec4142d42cb858b82dfcc9961fe13c6585c3c3d3e554ab265c337c151e554abc65c3004187a674b2aa582bd42dea16df0636829343b0e4dd104ed8286412a22050b3a5c3004187a17190f8c87a3c3ef208fb0e7d8336c13b60bbb0e9d8c3a46ae2674d06075552e16fe0c5f22a5d392c3d7e16bf0e9f82254b64a32cd13c29de14cde235ad33a6859ba9c971e530ff09e12c3ffe0c7f3e389de14b64a66f1291a9fe14103e1fe5062a88f4c3ea615b30b2d878ac176653350b5a5e12e112a164305e4820f4c71655031d8c8ab3c17461da31b54874a42cb608c305d99d42417960bfd0ab7894342b7e66f10a7c58e2eb4aa5bf4a1c5d57cc2b9d7d8b9a1c8aa6abb17467110105b62e17921e5d3759874a2ab17177f20c59462cabe60b670aa78255c17ee75f2a8c5c2ee4104a5a8aa0c5c3004187a0af50b7a87bd4102e1fd70f4f820fcbc160b2ead45c32bc18020c3d384585c643e32089905478253c601a40cd044a8554411f23ff50e7d821d413b61d3b1eb85c22e2f92550b0b5487aa42b6e0bb71dc2830dcef6208950aa8859b49a165503141c9decc3b461637368585d5c3f8657353db95b42e57ea208ea685dca4c126d750bb289831daaa170c01061e9482c15ea16f50f7a8205c3e1e1e9f041f9782cca260b76af05d43f42a7e0cdf0fe2855442cda720b1e228590c149a456137b15c82eabe60acea905c30042f9275f30e8882c443e2209670b4b8565c9be650fd05cb87f14142e500b2af982d9aa0170bb9044a830f4cf621fe10b3687ac412761d3b161a8336c13b609470e7d8761c29f22dd90e8187c0c2a2e09ad3bd98785a9be765130b335d7ce3f8a45f2aaf9d13345b725b32a2f9c5f24107a1e5304a99cc4c2b1e58d3051e826f4dba650fd29e995eccaa06283905d18768c2e86177f3bd99933417727b730575857acae6a15b30b398542c15161d8b0ee58746c165616230f19820cc2c664c7333b9876543f2a0b5f0faf8567c2aa21643241659dce781a60732ab95edce3ca61fdd0bee8c66c2c66165b0aad82ecc2ce60b1b0f858588c999a4b2caab9c794c15d615eb2b9a856cc2ce6150b05458762c3b961d1b05958588c3c6608330b1991b5498e65073061e8254c10c60c63043f85dbc3ffe32e51c3099bc440c22224a639c2f243dca08950e8a878542d6a0c9f040f82954461a1d28a839d724ca925607384ff91e443bfe6aa13c0288cd4762977b3aede8a2e2af675bb32ede87f74dd665bf4add9c5dfcd3660b5f05cf87d7c2b3e1f9f0436878742aa255b32d998233aab6708950b2187f846e6a58ed19535a6ce2f920953229991ccc177256b3064e9aa84b1e96eb385e487f248d625a54ab59d1acc99661da2a359c7c6c153630150ad9831ccf4f209eb236a85f7411fe76c50f7288f4a996744b32b9a91b54f4f27fc4a259c794c3fba17dd0b198c66c2cb61e5b0aad82ecc3f661673058d85ecc3e161623236a92cb28e675b3305e7934cab66759ed060a97e742b661fb30f1582bac3e361e5b12798768a9a67)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8c33a025b29e3f160a4b0ad9831cc1366150b0f0593012b14f09990bfc892a4134570a78be482eec77a160a78a858742c161615b305d987ecc3f160bcb0b6583094d64d7b2785658772c86896b278400879e453da0b650510955aa864f1e2b0495854ac2b660bb30fd9826cc2c960acb0ea58572c18967e26a493c5f2412a60bbb0b53880ac13517e27840085a6414f22b6d04bc85a043a82154130fd83014144a0bd90b7c5c89e10021699062a85ad43c56092b0a95856cc17661fb304d98752c2b96099b0625825e456da16810ea085504134a0905046185d8a9f8f155105825df1e12627260abe3c7e743bd967c785d082244b78d7bc78ab8874a2b78f1699062a825e43f1626c9042558f1e2f92155119a7824ec4ea20cdb05948b042ab8f1e3114895971e19aa0bd919145e71e2c320c950bf094baca53571c7afbe82e8aa38f3cc9060a94c9410365ec7948488ce2dd8f6edb04d653b1e85fa17dcbb63c7b142b9d56c7861e9991c14ea16750f3a826d42f6a171523388e1841276153b0e9d8336c2db609db05dd85a1c128e1d470b53822ec118e0ba70453825b4968e4f47272382c0c2f254f478600830f43d7a0a8d0b7187834d30e1e8118a752d1e2f920c3d04a99e51c3d7a16e331909a61c2f261ed30fce874ccee2209a8bca3c30f412a64e470bc98240c3c2616ad0f69939a42f3a15cd0ef65391e12a61ce30ec99c2d2cc8f0c3d04a98e4b4990e09750aba856d4178a1fc50b3785cbccd0e17270f938229c19b616db04ed82eec128e1d470f6385a9c2f4e08c70e9d825b4930e69870f5e9f61cd70e1ded0e7187b4c3c2677aab5c3c3004121a1e41051885ac43b9a1eacbec3c3004187a0b0306468540c3c82394b05598243439c64b20b4c3c783440194987860085f243f3a09a90f1885ac4c782165105e68790413421eacb343c30f412a6165305298278c39c616e30f7783154b90e20bb048f5721e17b20cd51cb85321e187a4671304388204598e1d7505dd831ec19b617db0b9388672c10f0c3d049d874ec2e760cdb04ed85f6c2d4e08a718ce51c1e820e09e11b368236c2bb60bdb3ea28336c3bb617db0b8a87cec130e1f470ba38771c12da0c3d0bfa99c442e1a1ebd0b718c53c40194107a9d58261c170e0cdb0eed82eec2d4e0ca718748cf4497560a752503d3fec2ca572078ad49881aa40f5d6b276d5881efff655f93e03c5dac3dd636ceb603d58742b9d4c078400877cc18161e2b05cd875242a9216b50ea0827c43e4a3f830f418564afff71d6b05758db3adff7242d0f2953fee39c67a1cbbfdc23c418aa61fb16cc85522f7f714ed0476825c43cc6254cb9fdc5474421e32dcb1fdc5674627143fb8f298542c3e1615b30b39878ac2ab665fb9fe6917ee2daa1f52bcfdda7ec179159fb8b368c962d3f71fdd0bee85674779151fb90108c3d2c3f716990452507ee3fba159d1eec57bee1186167d048253beedf620c00bb7dc33547f9956fb8636895c2cdf7226f0f2951bee2f9272fb217d832a4fbb60af6b97dc5f2411527ddb0abb50bee99f614f6be7dd51d410015cfb8b2a8567414d14cfb8be485864bbb60b290ad49c5ec2e9a177f328997dec3e2a797b24bd90e642b5d5f7b8b3690decdd320bf10ee485aec13760cdb04ed8236c17761d3b065798dee3f8a652aa1bdc32bc3f8a1e511d2c876c412760cdb0f63915ee11fe2020bcbdc7c54192a1fff24bdc5d34b0f9717b85e4857e466521d292ae58763ce4764abb0ab685dfc2e7e0c01061e82c8cf0f60af50f7a822f42cda52bb04a88561c2db616470493820b43f9a085d0ae15e1eea0f60825047f8e384e0f70951138a541ee12a2166d047f9e6ecab7673bb0ed882f14f776457d32dd87dbaf7770c2f0ea782074aa0636a8b9ddc24ec3a760cdb04ed8236c177609bb3f788fe4c2b9d55bbbc1d853facb7736a9374c9540af3770c013aad9e2643b9215c90b58857c419421e41046d82f6c19b617db04c38771c40421e4d11608eed48b614abb8b9f85d34d97552bb8600830f415ea16f50b3683132d977177f2d9d825442cda533b04bf8277cae76096f05e2876c4760638e11a2e9e26484fa157f06188fdf4f2d5573b9b5487c6c2b663139102a56cee12a2166d289d9b4eca6770bf10fce8ec0c3b921fb518ca5b4ee12fe09df0abf82054142a0be50af78273c3a3e08253e3899d12a2777a3b04bf8277cf132755b0ed887724104a1df104e785f942bdd7a3b85f887e744b2a1fb51d815c8ee3dca0a750bda87c54192a0b15048a960ecf076703b048f920ec3ddd783b840e923f2b077081f064f920ee18aa394cb81dc5d342cda09513bad876c4f2d6153b05f887e74724d57db8ec79f76acfb70ba304619cf6af7b71f1b0ad982aac2a9a326cb9edc768c104617c31fc150f6e178a3570beedc2c5cbbb71d3738ed5b76e2fea67610bf68d984499565db861e9782467a21e4d11608c0ac14a571db85bf99b6aa3b71fc51eb8855442a7624b50fe65bb6e43a20946a76dc300464362bb90f2659b6ed5b6173ea36dc7f4c2eb97adb84c487a2490b16adb8eef9cb6a95b7786b15c35cb6e12a616190b3685d342efe5d5b0f7287c54192a0b15048a9436cca267f5b374c82b4ca8d215aea86dd7d6c2ada796b0a7f5fd6e18be587cafadc573c3bde516b058f5dd6ed5460c2f064f831542d325bab30b582f64174635110f8d85be42b66164aaeaddca6c11fe0c5f24ad5d56e2d7615bb066d8776c11b61ec705c39026292b70c010be4830f4c7364b9b0bfa96ef4cec20c4d31f88580cb0fa3471112c85df42afa5b9b37cd85aec3d7609bb066d85b6c13b608db05dd825ec3f0e16470e9d8790413523d2105a685a84134215b50be68f7543dd16f9b8600857247db209a1056d85a342db61e86adcdc59443fe22a80a5cddba6429fe5fa30adf58e6e100278992d4d93a6c128216510b58876c42ea2082505e2961f451f216810adf8573c2ade56d91b548288c3c4227f8a74dc30042f9223f93e8d879045dc24098ad4dd86646d86) (ReplayFast.packedGroup 6 0x15cd04d65c93e18020c3d354793744cb1e644f057a85bd4189a0b9305265913e179217c9282c826a42ad21e310e94856c43ae20a55049d8336c11b61ec72a7b87fb4fb1e23390b30826cc2b661773044587e4414d2159d13725f63e16927ba70f0582a6418e60a4b04bc5963e2a160b0b0ad987ecc3f1617b3184688ce49e31618f85e482f64b90e0a550e948e76c161615b30fd987e2c2f6623390f3c5aa3e180214e104f09523c90b21e410f188236cd91f0cdb049d8a44ae91f6bf739305523e2f920c3d045e9ee9c13b25a570ebd9769c5225508f840098fdc174214e104f09d43c165e16ef0f0f9e59ccb8e5c770fc58292cb78e1d712987c56cc18e6159104d98782c2d021f090f245d43e18020bc9242c879042ad208db056d8336c2db6093b0fbd8281cdfee79670fc58212c18960a4b0ad982ecc3f660c730a858322c2b96152b0f05874a4655e16550b5a9a03c13de151f0b4c875c4114a09650f245a03e3c625bf704d88224414d21d7104779721c175d6ff78f1787cbc3c625bf7051782f6483d21e78adfbd3954d7ef17450a91856e2e7ef1fed32b3832bac7ef0c01061e93ddcd3ee0af50b7a85b7c165e16ef26e883154f1ee0c4cb4fbdbbdcfdee64f72e3b856bcdcee1f2ebf7bc7fb4bece0caeb77bc32bc2caa5c873c7b90bdc10fe1e6f3c4c876c42b6216510b18830c490b142f7a6e8933dc19b6093b1040533de11b61ec72a7bc23fc813164f78ff79b9dc13dd78f78f2987fb4cace48f7919c826cc2f6615b30fd9878ac3cb66f77a2fd85ad29eef1e1f044f823bc2a3e1e2f26e8919c4ef0a16991010902646f321fed0e8f9b29c974e6c710bd787764cb4d65778be482ca42b526f1733eb9d8dcc66e4bb7273b8787c113e151f373bde26441014e7784a8876c412761d3b066d8276c11b61ec70ec39f1dcb8ee0b2f0ad790262f8ef16ef35db571de10020c550b4c9971cff6e79672de387e2c109640b70ad982ecc11e61f73182885f42ff6f23390b30826cc2f6615b30fd985dcc2a961e4b0bc888b22d76f1fef204c52ede174214e104a89e6dc2dbe151f0f978d9b4f2ce08db205b8336c2ea27458bcdbc2f24a56e1e1f0477878bc6cda0c553cb38236c3f160c4b066d856cc3f66093b0a85854ac928a1d290b5a87b542f5d52b7861e9e2dc12760cdb046d85dec180e366d055e92cdc2b7277c6bc5bc26c4928a1751205b9e59c3cf20bd90517502de17921f8b0525856cc18e6150b05458782c3a5246570b8482b743a914b37859785bbccb8e0a6eb19bc3004187a1e5129749939c3bf6080705d08336c2fb608db0f238d9b415ea1ef50b6f87f34a4ce1f9d0f3c8277c4cde6ca6bb1bc5afc3a7e1eef048f8337c12a26c3705ec9971c2e5e39db3273856cc17422812b61bc30f412a6166f1d72925141276153b066d85b6c180e1ec70b5382e9c2e8a15230e9187af43da614e3042e96322cfaf0c01054c9cb5c97ae44170b9752f5e8bae707b061e854ec3a7616db04ed82dec3b0e1ed90421873f4129945d7860082f2417421ec104bc85b643f160c4b0ebd856cc3f660cdb0a85854ac11b61d291b3682cbc2dde1e1f256bc2b547f9972d785e487944af2e4557286b82e8412f21f8b05259b29c2b660c730a858782c3a521d49386bc5da4c40d50d78600830f43b62093b0a9d874ec19b616db04ed87b1c16f60bfb04638761c66921f7d04ec876043b8217c104a6880843fde3e53044f94c5c12fd4557856e9b15c18020bc905d087b0412f21f8b0ad98542c15161d292d2b826c42ea20b1f232bc2b542e121ce8ad2bc30f41276153b066d85b6c11b60b7b1b36822f413b16c578600830f43b62093b0a9d874ec19b616db04ed87b1c16f60bfb0ec38cd243efa09d90ec085f048af6094cabcbc30f42d7e1d3f0f778247c19be6697060e82cfc3f3a69970ed8854ec2db6167b05bd82fec12d23349050487df413b169978600830f43d82726905188a44cccd2153b19a485b6c3efa0b7b04ec59a5e10020c01298b82cfc3f3a589705d087b0412f272690fc58292c104215b30639826cc3c1616810bb882d22b12f1db10a9d85b6c2cf60b7b3903825a414ba447d2b635bc5e3fda0b9325f382a64e82e0caf0f289945c3dde091f3d3c94c5e17926ca704788c2349e0a09b30e94856cc2e1229a4b28bde45c2b7d45179cd2826caf22f71173d3c5645e13b21ebd0be09f812e22f0c01061e9b29c12f20ba10ed8824ec2a761d3b066d85b6c13b61ec705bd82fec3b0e33490fbe827643b0217c1052685c3411fe1ebcba0bc30042bf25f67220bc74fc3dde091f04a89971c2cde3ae524a2824ec2a760cdb0b6d85dec180e0b7b3be385d142db215230f40856e297cf0bc90adf9e39c3bb269e72cf397d9c3dde091f0b4c8c8a4d8e20ad5176d87e2ab3cf66e73b735a79e18021e51297489d44c9ce1dfb24a28228419b6177b04dc5db9e2e5e1e1d045759b9e17926ca70f3c82e84467209b30bd9856cc3f660c0b0585874a4c9ce1e2f0b1785c24a18964e78f2889d443b6178e7a4b397d9c3dde091f04a89971c2cde77c7323492512becf0bc90f0e9959c467209b30bd9821cc2b661fb306398302c13961e2b058587b2c3a524d673bfd877ba9acf15ef0e8f82b54e44d6567bcb39b29cf4f179678f3c825e42d325ee8a4b3c2544f4f26ca7233385cbc123e0b0513a8999a43b624da71d725999e17b21e78a333da99c3b62275106575a99e17421e7906579499e160a27510efd9251419b608db1b36829bc17b21e1eb233c20043ca61e7904bc87524181615b304d982a2c14b61f530aea85ad439d2302d144e55e9e18da2d70b3d3c5eb4e38e20e4bdd3d8e9c9f8d5ba7ac5385ad2d74f0bd9305352e9e183a720536539569ac74f17c90efd999a4bb4f0cdb0f188b2b29b4f0bd905d0879e2ab4f6ea72cd35969e178a70a710e88d5c2b34f080120d388ce4611a1e790f4c8e272834f1e5304d9987442f656ea7841e8794cb14e0a79184687f642f660a730fd9859cc3cb6081b0fa982cf41846))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x5fff3fffd1bec2e7d5fff8ff6963f45ef54fffb5ff85cfc8ffe0bad0adf51ffead56586b2dffcf5ec85f56bff8f1696bfa97ff0c01061e856c412761d3b066d8276c2ef61efb060387b1c3a4e16a70ec38229c3df215450ba28808467a2748f0b5c856843a461ebd0f898293411fa1f92a37fc5f843a3a5c58ad7fc30f412a60c6d22df8218c18c60a63065e85afc8fde77bf0afc85544a4fe09f73e6f9daf43a3a3d3b1c3097ac42a761d3b066d85b6c13b60c0705bd82fec137608a7223e8572410a61d0905da831d4160a0a8504fc85d0c2d0a0931353f8770c13461f1b064d82a6c2b661fb30639823cc2a160a8b0625874acde324613333f85b546c49667f85e485ad414aa47ab0e945a9fe18021f450f508c08aa4ff0bc92b559963cc4de15690fe482b542e12493f0be48e184a0b2153b04d485b6c16aa0bfb04639edbca5d24a6f054c83074a62d77bf8ad787be42d3265c730af85dbc11aa0931240f824ec19b60c070aa28776414f234290fc5856cc14b674dea2dfde77cad56658f369f9f2fc2e5e682f0b4c83154cb8e5c771d72859bc2b521d71240f928bc12762339066d826cc582215b30eec87e2c14f17cbfb85f8e184f13273f7119c826cc2f6615b30fd9878ac3cb674df06575c2fe1742366d378c9cfdc17b61f8b06258292c2fb615b30fd9831cc3b8e09b3052d854ac3c1620213a6f8e4b4c4de2b5904575b4fe179215513137855a43f920ad50b84988fcbc7e493f85d08d9b4de3240b7046d85d44d91d5e3f8be4919c470c26b6b282c880842a7609a90b6d82d5416f60bfb3db79447ac47f17c93fef82e8470c25059049d854ec167609a9066d85b6c3bb60b550f7d85a9c2cf60b7b05fd9577affbf6f19205b8312c2ea21fb31489999a42a56093b0a9d82cec2d6a0cdb0b6d8776c10aa0bbb0f7d85a9c2cf60b7b2aefc2e9c150e33d139cf5e77e89be0ba1378c87e2c189615b30fd98296c2a5674df2a6f9f37c2eee324f0fb085b8411b61edb066d8276c12761d7b0efd827ecba897cdf9b3685f8411b621d1370f5d37ecbf61e52aa6fc31dc2fc2172ea26fd19c470c27785049d854ec3a760b3b066d85b6c13b61ddb065d82eec12f6177b0f7d8301c128e16c70b5385e9c1176167b05bd82fec2c8e0ba704dd8761c150e33d12c2f87be4fcbe0b75046a9857c18ee71850b975857e18aa43271fe65f97e187a1eb5232f88084813251fb368f831da8cbf0c0104a985ddc2e5e65c70b378eb94e91e1745393087a043a461ea10f698572415921f550a8e85422b0bf17c904a9855448d3e177739cf87ad42eaa0b550f69826a43c621d5d1d6e9ae7c7ea61d2318115ae7e3c461e132d095ce7e3ca6095305ba99df41532499f04fc859bc110a0bd904e1829e43da61f8b0fe98a612933f0c010be48254c106a0c3504d487b4c10ba09c30be9825a429c661bca34fc5f2412a61f5d1010901f4a3f6789f04d482d5416ea677d288f8741413f2093104a2830d4bc25789f861e8254c3c62471f0f5a85d543da61d5d0f74876243e1a0a4d0ad687fd43c461ebca38fc2dd4a23e083504fc5ac7e14ea1e7504da85ed42e2a1515064a9407c29ed6d1fb2e3829dc422a748f328fc5d143e1a152310ae82932d23f14f30b459184c39d1511f8600830f4110a0b050f619645adc3f174d0bbb859b4983e0c771eb8961ac29c209e11b3682eb411b61f77066d91fbcb83f1d7b0efd97512983f65c7053b9207c3eee0bad33ed961acb6ca7bdaa40fc8204cf8e4944a80fd5aac3b5a0bad0bd685dfcaf9e15bf383782c7ca7de1deea3f7c7bec13f60cdb04ed824ec3db645eea9f7d963cfdde1ef90f7d827ec19b609db049d87b6cf3de45ef9b3688202f3df0b2f259b85a64cb8e5c771ab8875c4174261cebf77c300417920c3d3137855a43f920ad50b849edbc15ea1ef50f1f85e04157a15513277826c43b6249450ba882e84f55e0a6eb277c5f2412a6093b0a9d8336c2db60bbb0f7d85a9c2c8e09a904fc87f341262085d181199dbe3a461ed2a3b7c538490b17b6f8aa894dbc4102334f35bc8d9b2a6df17c9049d854ec19b616db05dd87bec118e09a904fc85a14dcde23390ed985ecc17661fb30a7985a2c3cb6461338d75b9be187a09532d578218c14c64a6f060e9b29c9e325316a537c25fccd621e1d2be3589be17921d290eb88295490de4a2f0acc8766466121e791cb887e2c2daa3704a437d23dc3ca5706f85e48794c2d7e1eef048f8337ccb1e682f0aa8986bc174223391040826cc3b6617b3049d856cc17661fb3066d878ac29e6168b0f2d87bec13f2168523099c6bc3a520a5537bb5c6be3ca63319232b586be1792432f0ad4874a415aa17092d57826c42ea23ae53d57d02dccccd5aaf849d854ec19b616db0f7d87b1c2d4e0bfb04fc85a14ee5e09790fc58312c149640b70ad987ecc18e608f30ee5854ac3c1617d10b5a8792410722aaebb97c30f412a60a990ecc82a143d8609c30f5e87b4c2dfa1fd31fc150cbe179217c9061e8254cc74e642f049d8336c17761efb0f6385a9c135209f90ab4874a43ae20a55251782a64150a1ec304e187af43da615230eae8784c72954a2f84bc8212c18960a4b05d987ecc18e615cb0a958782ca34208a4b217c5f241362334f0f188e842d05f1ef90b9787bec2d3265c72e3b8336c3ae2093b30e782e84410157cfb2bb9bd3c2d7e1d3f0f778247c19be4ecf0b9785a64cb8e5c770b37875c4c39e0ba1119c882041366093b0ad98336c3f1670a70eec9b1c2c39f080104bc96f1c3f16530f052553b3e18020c3d0afc85544f74e63a7044287df413864ccf0f609c9a413b20a3105bd9fd6452254ccf8be48254c41025059049d826a419b615690f188301c2d4e618f0f69859bc3a461744b7a7d423c2bf215bf061e9ad3ce49e1fef0b7794d3ad69f0c3d0f0f8227ca69f15513dd398e9c110a17430fbe9e53c29c209e12d2b9571c90b1794f8be4830f49ba25059233898a64af4e09a9101087af43fda093b0f1885c34e80a0cdb05268770c128e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f1b066d87a8c12760ac31d928d5c42f7db4618e8a8785508c2e461841e853bcdfda0c1ec230fa184107a0bfd059e8558c3bdde861841eb8184167a15630fde823bc3d461fe31b127818610260b1ed030c30042f921d11058885c442d2e1f670a7387f841562093b0a9d8336c2db60c070f6382fec6cc22bf504da85ed42a8a157905827ae86180217c9041e8794c3b6a08750b3aaba843a220b110b888779c2d2e1f670a7387f852342a9a10f128558c167a17e3040987d4c3dce0a5b0a9c856cc715a1f1b066d87a8c3bf644d8d4d0cec3c15ce36610f2c87b1c58c60b04c8d0c20f43b860bfd0ba282cf4140e15630b6d8ec3c138e3660d750e3a85e541cea1b7a28c3a31d430c3d04a98550c16861eaf05b787f8461d20bbb0bdd898d419b616db0efd8281c64021d790ea27ca863fc230e96950c2eec3f766f45066d8276c968a0a2efe50c5c74112e1f370fc78297c3fbe1cff0f7f82abc3b9e29a10ff087bac3f661f9b04c98564dd1426f451874bdc83d143083d0e8a8785417de6fed0b8f6c2863afe90a0e850dc30c751990a1c79082ad43a2e085f0a9bbbf03fe43085f0fa96fc862b6609631b2967c8610020b410aa0830139e433b05040063c8610beb720fb90df1c441e9b7218a9bacc83ae4309530f53974d3ce43083d0f2982bac3dd615b30fd9877ac14b61d5b0fcd8564c12c64e255fe06cc863a2ed321841e8794caa0685217880afc042a6a08b5057587bac9c4a15b30fd98e85c14b61d5b0fcd87d4c2b264a596290c258c16798521d89082bac2dd61eeb2cec856cc17661fb3045a877ad4441b1218fee85f742b3ab421189c8796c2b661fb30f0d82e6c2fd6fc210ed182e8d308241bd3c1d8770ce6861ee505f2857e46d525339058b85cfc10221d8f062f8777de4418a219b308ea33e443177f047f855bc163e1dc521bc6888614b6091b0fcdb8083f843083d0b62822d42b26482504b182cf415860bfd0f516d0863ca61f530619858cc3b4608b504c99389417361fdd0ad998febd0430a5b0aad856cc2ce60aeb0f859e7eba0430b0b0f2d907ebc0431e5324128564c12c66dd50fa96ff06167a4a590fa967f0675961592f7e0c57a43bd20cb56c4063f0612620c6d376395e9baf831f57062a987ebcf83fbc105c4a37038f8317c90a9ba1703f78399c10a9b95aabb7830ba10ff088dbc3cadabc186058582c2b661fb30ef58296c19366fcaf1e0c2ec418ae1ed705eb85cdc196e1eb70edb820dc2aae46ff051b63707cb8217c9063387ca4b0d657daf2e0c54dc2f92586b42e0d5f6c2e521ddf0ec79fffb338317770b3385e5c3f2e1fb705bb961ac8df5d1c185e48573c142a8e417360afb04185296c0df60c2f259d8258d90414bad035d830c1938bd73b076a82586b45a095f6c2b5296c1902aa4903cd831e5367a082e8c3b4616335060be3056a82586b45a095f6c2b520bc9041e8794c3ea6c441189c8596c2ab60a3d0fde831f42b660bb30b3987e2c17360b1b0ecd87c2dfe0233950e9482f643cba1622fc60c20f43ca608c30fa99a1ac14b60bfd0bfe856ccb7561e9b05cd8238c2d25a0c1840082f242c021d010494ad9042b66097304b0949839e831f1b054d856cc18e608eb052d874ac3a2e0bc96da0878a43f923138eda0c794c5a0ac340f5a0d61ac2b5257db45a0c5ddc2cce1f970abb82bdc3f6e0b77648070d063ca6155d049985ad410aa99415aa08c4e4b0d615a92bed853db6a830bb106338315c3dae0bd70b9b878dc106e17972a348555b32831655062a8c4e43eae0bb106338315c3dae0bd70b9b832dc3d6e1e37041b85e5c146e0b150b0c829b42fc25a44c720ea9052c82d240db20c23ac14b67cfccb20c2f241252a4810579857cc2b661673047585a6c740a4c70d520c2f25a4820c2952408e4e52481d2418a9ba71032483083d0f2982e8c3b4628552c6c856cd9882c440ce20d9b6449264a2b1b1c7310614b61fbd0fa98794c3c66083317058bd242d25c4418561909a46f96091b05e1987ab3083f9816420aa1062b0615cee420f8e0567020b350b0a82854102a1d670f2b821dde20265131adc87f742fba348757c0c56cc3bd60a5b10948226c19360bb30fd98752c13361f9b05e4820f43ca61f532dfa830cc10d20a932f7d8238b6703083d121d9ca443ca5e381841e8a6843b9e0aeb0b7587bac13d60a150ad982ecc3f660c730ef58266c3f360a9b0ac982e8c3b461fbd19307e606107ae2815f408a6843b9e1eeb04f5828543f660c730fcd82a6c132615930ed182ff412c66004df40c2f243ca658fd5b40878a43cae59d9050abea036d030bc90f298573c142a457d049496765f50317dd1a6987d4c14b6165b0ad982ecc3e362ad30a758768ccfb6295ef140c2f242b063f750f4182a0c3ace1dcf0f2bbb2063bd617eb1d0b856cc3f660aeb058587f742b3a4df8d240c2004179216110f0885cc371037cfb0f3c76206179232530e947a20618021dc916bc85aec2b76080d066d8776c11b60b870f2087c343c99ff01850a9a6437e03081d04ce87f733e03091d2dde877245af21e4d0b5d8336c11b61ec70600830f4141a0c0d0f20822343d79db0184ce87f742dd60bb305f9876ac12d60acd0a76826442de1e3018fee98fe42fb9c301f68089ca3060316c50f628553b7a03159d0fa9857543a51ed018a8582c2c3e1615b30fd9859cc3e3617eb0aad99e9b4a030c0104a987d743c826aeb051887c343d5a1f330bae72406fdb21fed217d7c4062f5a4adad880c2474b77a1dc9320e885842d75c10184cc8230c14f209a30f42828133c0336392b6c7b806107a1fc305c285614167a0999050288bc414f1e6018518878c45eb9c6018fa982cf4184608c304d17680617921e53066a82f64d74eb4010ad985d2c15961dcb052d9ec9c184a6b27062587ecc2a5616b50b2a874a43ea61d6906118291368031f8b0f1587c6cb74e0a78d200c5f2413524927041a8270c77b9d80184a982d5416ea0bd50fea827e43da609c319a4740062cca4fff0bd695aacb0d6) (ReplayFast.packedGroup 6 0x159d05b685db5586215b304e587c6d0c621d29058587c2c87f61fb30b3985b2c2ab60a250fa982a94104609352250618c61002083d4b688596c3cb6095b05d987ecc18e617ab0bd985b2c2fd609ab46e8855343f321799110685a043dfa1ed111826b0c617921e530a85822ac15560a5b0ead8c9543a52154d0fa987da43da26ffb1f5382c33d063083d05758d0b42b6617230ade82aac2a9a2e84f018c59741002083d0f29b65443ea61cf1052d8596c3cb6095b0ad982ecc3f660c730445879ac3e3617ab0bd9829ac2fd609ab2e7db6b44167a154d0ac885bf43dfa168111828208413a208250b0c8ecc581a1bdd1840e8d6e5d042fad0f6e8e97443fda081d4f68637463d4a7b4304d26d74614d617eb42e8657461792309d0e9469747f3a236475f6861747b5a227c6fce8f674503a21e5aece8f27446b72ded0f4e8c73c43d225cfae4e8c2f243ca617dd0fee856743ea6095d0e9482c2d03a31fb30bf5afb466f42ded198dba7b462c328250f768ef545d5a214f6e768c5fac6c8e3a170fd98d6e5a04196d18f2987d4c104615d5225061b4661d24efafd68c794c5a0a17dced68c567439e2d2d0f568cd7ec183a262f16dcbcd4585a2a2d0e968c20f4177a1dbd1a2668b46b4aabcd0e168cde846c8e35b930766f34617921fe10412afd45d04228b9057585bac2b660bb30a858592c15960aab05d5877ac3ab60c8b0ea58572c3a52154d0f2e8a45c2df2ff5169508c3a501a2c0d1955387dbb01a343d506577fd4650ce3416dfa8ebd443fbafd913ca691bb35ea30bc90575856cc2a16174b0ef58296c3ab61d2905e4856fdfb2266f10f6a853e4558e2e470eec823a41489f35185e48794ca8567dd31a1c8a5e42fba68d51acd8eebb7aa33c0d4ea877546143a8d50cea8e71443fda14f73898a35462c2af5519bd087a0c15062c451d0b93fe4c7e9c5519d4d87ddb0aa33a9b0adf7e546ac3a08f6dca8cea6c3cddd95185e48bce43ca5e95184c382e1c19b61ddb0b538329c67a24a06c8a8c2f2413d215e90ef482fa4196a1fe15328854dc3a520b0b0fd985fac6f4214f718db82094b3f5e65185b1826934ca3153705e4874a5860220e50a8587c2c665215b30b39820943e36155b1a028b91dd8a2fc511a63a094652ce2116fe28f620455a61fed4e28db01c14fdec51fb90831db58a3220b05e4731473e4228c8c628c57dc3b6e0be92b557514617e263f0ca28c78ac2a5615b36228c7ecc3bd61f9b24126e14610daf0510b868544c3e721e4d12a48e2b3e0a30c011f0493be43c820bbb04068d52380a30b6705cb8599c2a2e1619041282f8499c62400e7c8c794c173a1f531b1e875abaf23e7910b188aecbcf230c010be4830c42c6209a975c88256441a2f190f5c8d904ca5d21e450b2282de439f62c4704ed85acc190e39b2e1c8c30059b220c3cfec8c56fc29fe0b7f047f85dfddd22156ee6c8c5c643e320899042787fdc181e1e8f049898f1b8b230953041f828fc3c7e0a6f0b6faea44adf61d231805824ebe3230c0116a68cb342f060c430ee3917542fb61d39119b6fa4617e27adaef48c7c6d1d225502f748d6c94cde277852bbe63a4666da2728fb48c2fa44e521f970f85832542ce6155b17238d014a025ba918600830f42dea1ef50597829bc2dbe15c547e06ca46ad56e290e948d5aacaa16750af148d944cea160b770fdb87e5ca415bc91866282b142d8a1ec504e282ad42a6a1735045ab12442e7d9491841e8794c2ac64724e248c794d01221deb0bf5856cc3f660aeb05cd8796c534217dd04c9830cdfe419091840087c243a92162105b260247f94285e105cd85e6c3f360c5b0ad982ecc3f66167304d98762c3b9608eb052d87dcc2b1615cb0ed582dac12361eeb064d8242c3fba17dd0f4eb8c443b1e9d10f188c2e846cde17e1120187f843e9e1d672f12674462b9e8611062f8217c3bbe0caf047fb444540c20c3d04a98cf543a6e99117b908250cbcf999118be48254c2d3a167f05df829b42fea51dae888c76d410ea156f19ea874dc162e09534f0885b4d1d419e118be48254d9d4215510b4e859fc177e166d0bfa87f34126223330f58618462cea1e750bda87c543a2a1e157ff08317de7c2afe1047f855bc107a84116a08828f43a2e35e519ea877bc1792083d05ce8e8542f521ea3063e82693a8231d171af28bfe43ca6163318b061046107a1e530f3187d4c3fa616330b2e87a8c2e861fbd05618d7943e2e0a970b0bb5c84feb23570fff0c2004179217b10fd8855242f2dafe1840082f24107a1e5304ca8279c2dae14ef060f825dc2eca1f650f8485a043c721771051e8229517c33ded05a47cf861792083d0f29830cd4bc26bc904ca8279c145215290a7783294173a53f9042c831f43cfa0b910aae87a8c125a16ccd2f0c794dc8c21f52c2f0c5f24107a095304c98564c17c61e63557082e542f2a170f0f4f8797c16be08cf0437854bc3fc2cee10e8a8785439de6fed050f73b86107ab8e10e778558c167a0813050f854e439ca1d0705838336c2db608fb04e3a288355c30c01061ebe3842e321f19044c8559c2cae084f0ffb82fdc181e1fe14a7082de5d9c308fb0a7d8336c2db670a705fd82d54a5d194e1841e874543c2a160f37f68243bf1c31d3768706e386469e1e590f038241c19b616db0f63853ec6cc22348e870c573c16fe0c3d04a9a15842cc609970acb87adc2abe15af0bb787f8536c21fef0e8a8796412aa1fa50f038241c19b616db05dd854ec6e299b61841e8794c2ac60b3d0bf182ff410261f53044f8296c3c2a0bd50a9c873942b661d0705838786c3e360cdb0b6d87a8c127617bb05618ec9461d23571043f615863bbeeba15030ad18522c21fe164b06a58617b6637ae4b0fdc84195d89618f298238c3ea6363d0f4d6458618020c3d04a98250c16860a97065b8597c3d5e1e7f05b787f85b4c21e5904aa98e442e0a1dfb05fd8336c2db608db0a7d8e583b4c3083d0f2985fbc2ac60b3d0bf182ff410261f530f8f8296c17aa15390ad98e2b43c36))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8ff62447952618020c3d057a87bd414de1e1f0be682f542a72354d052372526179208a3054187a0c6f423f830ef582fac2fd61feb71f8856cc17661fb3063985cac3cd6168b05ad82c2c2cd6ca494324874a42baaba48c324c567416e22958dd24c25742a66f2490649879b415d9ca49840085d043be9f249840087dc42f125fab0ab0789263a2a1e15047770927ff12080105e48794d1812a889371c82e6c2f360c5b0ad982ecc2ce609b30a8582b2c3b960c6b052d825ac12160c250fa98e16d5d1216d50f3685884495a15617978874a42e82159d0a767fe263ca60a831bd0877ac17d617eb0ff5856cc17661fb306398302c173614f305c587d2c17961e4b0f2d87b2d07120c250fa9a30242daa84091256b382521221e39057ca0a2307131d63460487a4b7b133b756ec4c74ec13b6ed898663983135b130ac31be58246c2fc60bb30bcd8264b2b13083d052d8796c2b661fb305cd85fad8a421592ccc4c794c3ea63f835f908296b13130cb513948542c16161f0b0ad987ecc2ce61f1b05cd85fac2ab60c8f046fbb2235d1316d50ff18edc31d1309530f699249c5639d689861e8780d9511e68984b9875cc16e615b30fd9831cc3bd60a5b064daaa2610b6ec88e544c580c3b418a898ff28315411e2ebf105a464a2705e21dad05d6b12238513747142f860a2610020c23144a9df542a420bd0f644c20f43ca648251bd08564c3ea617e3041982cf43f7a09a2e244dd1c5ee11848985e4a62243daad8899f99a4fc3311316b505fc87e1351131e53584487f8c1026dd08d844c794d28a2099305cd87e6c2b661fb3052d87d4c2daa16b5052a8c4e4f80e08f166847dc26104a1fe16d84856fb2e1308fb0e7d8336c13b608db05dd874ed0da1db098600a07c41879eb0984008296c3cb666610ad987ecc2f320c0b0bd98e89346131e9b05cd8264c3d261e830471774263ea63f830f2d8558d8811cd09840082f243ac6dff10f49aabc42a920b4905cd85e6c3f660a210b84856cc17660b0b7004874a4159615cb05a0829551ba1e109848eac2c342130c3d0b8687c343d7ae7f11aa487b1b3c130acb0ee5830943ec9ce0985e48264c904a1e830451877ac17d617eb1fc1856cc17661fb30f1582d6c161616b50a9985954ebf1f2098400820f41736179b0ad982ecc13660c6b0ef5825ac2d021e6d059e87dc412c60aecc604c794c3fc608130fa98fe0c3cb609636204c7ecd55e18409d804856cc1736482505f587fac17660c7305e587b2d2011b00985658772d20130c250bb2780261002168104d9856cc12e60c0b1cb677fc61816090b0ad9859cc3bd60a5b062d8de849c72949104c979fc61802fbf1061e71fc617367a110bcd7efc6101a1ff5172876fc62b660b9b371c7afc63ca60c0b0b05856cc3f660a5b0a959bb4327e373f10eee78fc63bd617eb040d856cc3f661673060582c2c14e6385ad6f8d38e555e20b9b062d87ecc2b6616730585826cc1216385ac2f8c3004187a1fe140f8a67c743e21f2ef4f8cb71c61d20bbb0fdd8336c13b608fb0f6d8571c6b59a1f19b9a88cd4412981f1ad929de14cde2cef10a7c820343fea3bb0e778c3004187a5b253bc299bc439f2faf1052685c343e1a2f84fd78c761c9ba209db050c874ece0f5aaf18bf587e6c6f424e38f978c2004179209b30a859ef1c2d01a2f18f3e877d385e33e1105b260bc6f8e291510ba6b53c3b9e30a1d0a7f673c63c6e0c1d0bcb6b3c66f421e83054185fac4002e300ea78c54dd756256ab71b8878b526e21fed1737bb5c4104a14f744788c3d4dd3188f1e858a3dc4195ee0f10bfa85933c1e30c3d4fb88336c2d7608fb37cd87c0c29f19f71846d87b1c8c563f811f6c63dc618020c3d04ba8dcb4177617bb0fdd963e487560cdb0b6d8276c11f61f7b0f6d8571c6b5a14f90ad087c0c3b719371b7b5aca43c6e3b57140b887f85dae2732d6790825cce6d21d72f6b8c5f25338271db0594856a55d81b571d94887fb429ee081144b8832bc2b7e17c50436825343c9a1ff50b8687c346049897184c385e1c19b617db046d87b1c2df6662b0657605c6553655cb19948a3e444b20ba15bd88224def62d6712d1c853dbace314f77a388daa43e36089b0b4d856cc1766167304798752c2be69271693882055c0e2c730e938fbcc4ae759271d3988261c170e0cdb0eed8236c177615bb1b969fbc445ae1d1f3b7d857bbe8e3b8715398825bc130e1787066d85f6c11b61ec776d86e1c78e62372d05dd87eec19b609db047d8261c3db615c71ad6ae543c0e309751b968306417761fbb066d8276c11f609870f6d8571cdf0a4cc2fbd8c20756641b7b185e4ae6c42ada31b70a7bb2ec42b3a1d290a7f8b23c421e27d7256bb56c397630bdd0feea76c46d521f1b044d856cc17660c8b0a7f8843c4faee9d1189c676c75b626e98f6d8c5bec6b59adb196478843c4fae0c5572d8b56c62b7e84b1058f796c67f9a16d5056aa574439e2aab0dcd8e86c5fd6288b104df855fdf6622c8f1087a12c43a3e3fcd066aa06c343636e7917bd918e303639eb17f58c23dc2beee95162a867ac6179288b17058826fc2afefb3116478843c18aa84b10b5a8747c15aaa2b10e946eac7dda20b890408b6cc53e61aab18f48829a411160c8b0ad982ecc11e616f327a168ac617921e530fe487a45696215b30579878ac9e863fcd0a7985b5451e9b4b184798bfe49e8616d504f989f447f9984b1b86189d74b2d215c919e882625fe6215b55c28622c6e7f60c7f5858cea6da163098710a596ef3c163fb3104b782795a1421d1eff98d63e429f21f39277c67cc6b4729c50f798c200417921fc90b2a87a449e8616b50b988261598a1a731a89a826fb8e635bbd42a861cc62c3259fafd98c57bc591e157eed98c794ddba2b931769885975ba62348f0fa9b654414b61e5b0ad987ecc3cd61e1b0f8dad743ba6337a1040e8d91bda63e83105ee85f742b3a081d5618856cc416a0a2311c2b4a846e5a30f560686e4c617921e535ee88d23c18aae031741882f742fba) (ReplayFast.packedGroup 6 0xec811bd06ca661712085f764c8563d0132bc91064195fb42efe08ff4e4cf046533e1ec998b3a826d42f6a1d150f0ab02641002083d0a8c82c64120217010f0799145c13215b304b98302c15d615610bee90824edb2d9513072782662a161dcb1536702676e328099c7908de843bd617eb1d0b856cc3f660aeb05858796c559db719de4882a0c3d060ca31bd08b11585d268d50ef585fac742e1e9d0ad987ecc14ba0c0b04c58272c3ad60b0b1ef6877bc2ade7df9065785f247ae2093b066d82eed2a3209a5748c88e541739951985e4825c42f525f45428cc5f242aa23d71049d882f42a75e919859282e742a9215a90e8498f0362331ebf050e85ddb2233b0a15e48784662e7e1f7f408c7046614dadb08c08cc200429fe1d7f4e0cba865b432e61904408265d94321dad05d6a6da42c2de61984008217d58320a810f5ba48652511da198f338215d5831ea198bf382f5d5831ca198e8b8217d58321eb74178a48663dca1f150e8a85e5c3eae0be9050eb7fc5ffc19c19854b832dd58330801041e8217da7d209e90ef482fa42fd21f35065a89ca42a1615b30bb9877cc2a961e6b57f4876b4175a15dd04eea7fa43eea1cf50a80aeba411da14ed0eb185bc33fd3177f6df4bbea35fd3b7e90aef85dfdb7d26becdbf4fefa42eea0c3f0b1f82b7c3aee0a6d6eb47efa62efec5e96df4c7c3c2c9e17b7115385fdc3e2a08257b906cfa66f426fcae9f4f5da5ebd2158f0eefb77a42bbefae92bf6a4dc3bbd30a1d0a7b87c542efe15df047fa0bc3ebd3bce90ac785d342bbef1e92b55b17a63bbea6e90a7b7e7a7a5226cc359c08d6e4690e0b350feeabe042fb9f1e986418de85baa217eb0fd982c2c3cb68ee9200e87b943bbe86e904fb821fdc212097ec774c7fb43bbe177f20d5be5443e2a82f0d374c7c5411fe86e98bbfa0bc3f5d3c2e9256d6eba62eea0c3f0b1f82b7c3aee1edf0f8a82475a162641d31f8b51441832b100e174c577d05d337a11fa4ab3c379d3081d77b4afc04133a0aeb0b75856cc17661deb0fb9876ac12d6b8e90b0a8563c2bbeae28dc74ea3a42b1ee8e8cc74c308cefa9e8e99bd09e1ab51d3080105e4820f43eea14f50e7a854047f1a08ed0a7682b3419861d630ed4b6c041721ef698aef8563d9ed30bc90f29b4c859da237a0ebb4c76b4175a17ad0fd6a8da42eea0c3f0b1f82b7d36d374710412bebc4b64a77854b84b6c2476ea16750f8aaa5a346d3177f56b4af5a5fad31f150a7b6f5a63bbe9548eeb4dd1c43e2aed698412b6c235ad30b89050e8585592d21f0f0b2785a3ce8e208256d84bebc52e125b253bc2859d476eaa969eec48e18392d30bc97344ab8a5fc52c0a977d4a39a43f92be694894b06a42d69be6984aebd6a58f527c070ad987f8d88a18e6985e4820f43ca61d295a34b1ea42daa1fe30b5a8295418d216555184a10243bba15b30b19823cc3b16164b0ba5877ad3c120af91bd0920943e1282890fcd878e43f660a3d064dab6241345b46985e4820f43ca6c7a90fa98296c2cb61e5b0ad982ecc3f661f1b05cd853ac163617eb5578920946f420813059e855743f7a1ddd04d1831a467161622f7d4c542c16161f0b0ad987ecc2ce61f1b05cd85fac2ab6ec88e3d4c2f243ca695a9054187a0c6f423f830ef582fac2fd615b305d987ecc18161ff30585bd6a43a52ada90499830cc2d6a0a5551846b6a610020bc9759487773eb530bc90fe482574fff595a985e4afca42d6a86a90fe4b06a412ba1ddd3e039ffed58a21fb30ad982dac2fd61f9b052d82ecc1136ec88e0d4c2f24107a1e530fa9b3e4414b61e5b0eee856cc3f66176906059301d55e21549051e87c9512c186a985e48794dc5520a550e948542c3a1615b305d982e6cfff614eb3cea8264bc5531e53465487d4c14b6165b0ad982ecc3ad614eb5628855743bb98ca98f29b12a42b661d6b5184ab14418661ddce254c200417921e530bf98542c3a520ba906348777418666e39062d859cc12161549459482d2381531e2b0a95bd8a43a55bf29840082f243ca61e354894bcca412660a330eee9b8e417361f9b062d856cc3f6616730bf99f01c1216eb29995785ea42a928b29851082a23e6530bc90f2987d4c14b6165b0f2d8556c2b660bb30fd9859cc1816098b05cd8766d55e21f0b04c9874a5f25215630eb8bac2517c26660fc94c20f512c20a3d0b09664a618020c3d057a87bd4165e155128ed8f0e43f99912985e487f242baa14e967c887773fc53c24964a4b90a52852e22943146b8a615d61eeb04f5bd8a62b661fb30639877ac14b61f9b054dbb2230c531e534d14a4b241466dbf0cd14c2f243ca61f530b2d8556c176616730a7587c2db111e22985e48794c2baa14e905b487d4c14b61e5b0ad987ecc18160aeb5578855243eda1ddcca14f9c85c051e42984008758dbfe208f11f278564c2a920b9b0bcd828842b660bb30ab082b2c2b960b4137fc780a618020bc9041e830f43ca6e249736487d4d33120a5b0b2d8796c2ab60a3d0ad982ecc3f66167306058222c3c56172b0f3587c6c17361f4b0a7585ecc14d61f0b0b5a8264c70b61e6d05f18200c17faca4904d185d0d5b12080542448d2e4104a1d297b648297419ba14ed0fb8855841042c1c90b7a87bd42dbe0a6f049887ab4128e1547066d85b6c127617bb38d2707261802c4890bb7821fc3fde089f4b849de142a722f3105bc7db263bba691f0f4e87425aa91e6c985e4820f43ca6a8c94964856cc1736159304c98258c186617e30eee82cf42b3a3d38c964c2f24107a1e5304d98542c18d61d290ace8777418661633371c85e6c3f360c5b05d987ecc2ce61f2b04b58326c1216864904d18e16c10faca48d464c20041792083d0fe4825743bba1e9d63a4856cc15161deb0ead92964167a09630ac9ab7c418b6f2490b398242c2a920a210ab085d05e411c74985e4820f43ca60c0b0be5878ac3e360b9b0b5a8564c13261e5504b187db417c617e3041982cf42a9209a305f5874243ad2174305fc82ecc3e9628956aa4f95252a93)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc550b4c8758d3f81c0058b6d8276c147615c70ed0877643d72b4010f5e856cc137a1deb052d8756c62720b3d252c9af230ff30c010b5d826ec19b609db046d874ecc7561e40c5fcc7e2c149615b30639877ac14b6aa88d1fcfd7e530820cc50f62a0c0412aeea995e488273c19066d610b677d7e63b5a0bad0fd68573c3d8a1583050aab8a58152efa90bbf874ddc0f21ddf061ea0be412ea1619050c8206461d2177704fb87ddc9ba20bbb0bdd919c4ef0a0cdb0b6d8edd412760a470aa3aabe44e161ff5040687af490b20a030518826b43b9a1eb0d57cc3004187a170d0f868d1c43c8225890abe8aea4155a1eb0c17cc5cfc29eed979043fab3e42feacfb8d67cc300511f21e8167dc87fc589f2f8f90626a61e4bad5c4f9aa2e829d53e01f8f9861e8580c68e2177d0abe96e6c14ea7b6ac47cf3ee447161f2f507c8313530f22eb8d07cc30057af20cdb046d87bec180e1d470f63879043df2096d04d085a842b42eb790b6487aec2b7616db0eed8231c170e1e2736ed7ade612e2080905f8827bc2d320c550b5a82354e4c22ef90f3787f4dc072efb8debcc3004187a093b0b5d8261ccec2160337cd829d4122a15b1383d8547c2d424859701c858c43cddd979860082f242f920c3d67dc85fd44716d87906268ea6c2e1a1f0d7e3c8790411b61edb0aed9de1419b609db0eed829d4127616bb0fa38efe43f7617470ee487cf43afa096d04b88202417e21ded04d487a742ad21e310e9485ac411220a690b2a829542c5dfc79861e859443fe2e4791a3885df4ff565b9b0fed829d42db6153b1040791e6187a0b230f9e8f94c3c86406b0463761e7f5e29879853ab42c3d0f31ce9054585a2c2b660bb30f8d82e6c17d6ec88f03cc222c191615b305d9877ac14b6089b0bcdbb223df731e53333087d4b9f7308ff0eef853dc14fe15bf71dc85ad5a7720b1f048aaaee4178a156f04ea87b553451abb99fbe878c414622589213e8ec0ba77316d5056aa68a3c7730c01061e8215565721e81040685945d372170d4b5cafae414ea0b156f1c919c466421def0ee0857c43d7a0c55160d855f4150a0caef4dcd45644e16756b06578261c170e0a75062a8336c3bb61def046d82eec621dbeb9861ea5ae414ea174923388820466421ebd0a9d8b1c4ff5596b985e4aaae43bde0c55052a832bc3a521fc51e9d855a484f9aab9934085fc415b2347174406cae618020bc9769cb92e43e1a1e41046d9de1419b60a750fe285aec195e1dc9062a859543bde1d290ab48bd73c9730c0105e4aece581720bc50fe2855bc195e0c550b2ab80e43bde1d29058f855a413121e4117ae8bba381730c01061e87d74a40e778510408790412760a310b448da2419b616fd05018251c2d8e95890ad691b6cd791bb398600829d4162a17497d789de1441021def06268790412760c550b448336c195e09470b63a1464139aa500f69cc3004187ac1390f2087c341462d139066d830ec3d8ea939053a9481df5e2d689062682df43d79a9398ae4856ec3bb60b87491c87933a273093b0b5d8820414ea15c8e09cc236cef0a0cdb053a8cbc3bc730c01061e85b242d761ebb04dd856ec19b616db04ed8776c11b61ec70fed874ec170e20811dba829d52472170d0f8687af43c8216513fd5648e618020c3d062682df4101a1ebd0f208780c14623188f61cc7f14af4dac398ff6820743a6e1ddf5c1c85eb5487284390b67690e63d8a158373e0610e6ed8ea841217d6e0e790721ec5418085b3cf9ba0876e41cfd7643b5a0bad0bbf85cfd40726e98f01cd971db401a0398bfaad7642b7e0c01061e8573c29ee08ff050a85865f7b278917d789de1441020c4d0a9d8580c3e1a4bbcfdecc3004187a1fb5053a82f15a1625a457084855bc189a1def0b0187c34cb8e3471058f85df4b7361e41046d8336c2d761dc95f4885723ebb3a84168e06d7662fea14f711c5832bbcbb309e905f4832d4156a2729556c8542c16161f0b0ff6820742bba15b30fd9859ccd7da1f1b0bf58556c7eeab3e91094941f441ca1dc35d48bdb64d57a14f6fb6cc56dc12ae1f97049b8f0ac3aada6d985dc874ddc5b186d9de48aca43f5b317ad4174af24495b59ad9a56dab8a559e1aad9865a82ad5df522728f96cc796412aa17a51346873e3c5b3e119066282b142d8a09c5055a85cd4116ad0590ed682eb42d46ec5977ac824bc2e5e1daf0bb385fdc135e1eaf0ad782abc2aae1d2f0f979d1c5b6125aa57d78a5c24b64a77851dba87c542c5e1fed063ba3964fe8a08aef7acc5cfd7cb2db590bb7879bddf32c2893a38bebc52e125b253bc28f5c43e2abd88edacef56411fecf9977ccb0a24e8e2561d0adf8d5c412761d3b066d8276c3d8e1cfb76c46f566dd3208ff67ccbbe658512747135b5826d43a2a1e1542ac826fc3eee8659063f61566187a1f5d04988d5c412761d3b066d8276c11b61ec70e7d8331d44b20b1d05288cc843c9a160d1f2e6f966187a095304a18550c3a8620e90bdf6396611e21d636ff888dc42b26154963f8855959a1186598fdf8547c13de1617051b876fc15be1d9f0b47b7fc411e2cd0911b8855942a91a2598600830f43c825c130e9c8548c559a1f78f62cc3004187a0953057a87bd4165e0a6f0b6f8337c126215514c9487ac41276153b066d85b6c177616471874820b43ba6c590e82cc7dfc3bbe173f57ccb73c42ade0caf0a7b823fc2efecf98f7ccc59d59d41af99f2cc853fb9f331f150b0ca5a65a542db991b30947e43f1a1dc70ebc85f6c4a02a960edcccc71c5a9a08fb0a7d8336c2db608db061d8301c3fb6652b0ec6826357b32095915d06f66618021e410e9c830c43b422c5105588b7d45822168904a2897d3cb3315df74cc82e3c53420aeb0ad9877ac6f429118f4ccc745c2a6eb2997f4c8593c2abe09f7754caf2449bc6097f064195873fd33085f6b4c8313c2deeea995e4887c543cfe0c83048ea1cc3ad33158f434c65a665b2238e116a68d78465198699f54caf244190657ed7eb4a7263d5330bc9479082a0c3d06) (ReplayFast.packedGroup 6 0x289504ae875a4f80e6ca704789919db18a4517119c6f1962df28c651874ab714145e43db0f97631963ca60c550b4c9d37c4c9a16b50602b61943ea63c5b049987773b0cb0bc90f29a5b143bba09330a7487753e0cb30e956e2b3e943fda15bf5032c30049df61fb51337bbe942fea651b140e7be9612a2cd45133773e975a8a1fb30e7982c2c3c9608cb0415854ac3dd61e5b55d2827bc2c5e43db575282ebb574b1e536ed287cbc15f243db05178876c2d6a0bc90f2987d4c3caa1fc941447769618020bc90be48794c12a6aea5277db06943f6a0bc50f37a46942d6a16550fa9874a43fa615690f69826a412a2085d0b58825a4146274d8c8d2c794d2d8a32ef0eee7069618024efb0fda82f143cde096f7752c78758549aea5a5d3bda951d4bc6a50b5a7da9617921e530b2a87d4c3a52095d310371a9643b61e52c352c2f243ca616550fa9874a412ba1709232b9184cc8cdf2a585e48794c974e5c870b2a8f764f80dc2a58bfab3514189a1651180e7729617121d1d1b96bb3142b921dc93f788742412e2341369928775c153e0adf05778587d5b8a43db0e97831bc18aa1699066a82f6414f21f8b0625856cc3f66150b0a9589ca42d69df2584b987e2c1396c5c5378c73c963a6a1f3504ee89ca42a161d0b0585856cc17661fb304b987e2c1396172b0f3582f2c14d617eb378cb6715a389d325840082f255b8a085f1f6082f15aa4a087171e08335c16ae1f57062a8335417b2c2f130fd75497d24a0caf6c9283154864e16b5058f833542addd9258477b6804175de9258e9a827744e52150b0e8582c2c2e1615b305d987ecc18e61f8b0aa58272c2e561e6b05e585ecc2d960a6b04a5a1895384a1e2f376e828bc17b2d1c4c312c23bcd74e0baedd12e57143bba3f491e647a89618021d1d0b0cb2b15158a78993aadba20412a209870ae4857c42d620cdb06508a333384b0c553f137b096177208950b2182dfc3afec7c50412859b52e1243d574f8853e43bb2c825042fa9f14158a16c505177209610020bc90f80822043c2209110a8887a5d578a1767047385b14144608450ba587d2c199615b305d9859cc3e360beb04358f6534f8b1f7f71e271f163b5a0bad69e2aaf15978a0cc50b62a17c3578bed690b0b72f1610beed690b4782b7d2511d3c5f6b487efb278b28950fa978f162bbe158f417870f1614ce1cf704bba77137b8b15df4178777163c624858cee2c75dc2f6e9288d6e2cc3a4c6f5cdc5bc6c879031b8b16d51f997d71616feb5c5d36c875fd0b8995c585f4ab5144e921ddce2e2f671414f185c5842fae713f38bc101059e6e717258a14feece2c2004107a17b90b10830e412c20b3d0ea0b9943a38b6b27053c8a7b43a4a152556628d133fd8b1deb0bf58206c2b661fb30b3982bcc16160a731cf56db16cdb2582b1b1c65b161792bd010f2969b16178a09312b7d91fbc12761ef92a6c66b16ac220b3cf562c53c42b225cfae562da9ad158b1e4d1160a8423658b15f728e39172b258b1f7f0aefb0b13458b0a31292c70b162b1e1d1766627f3163f861fd9042277316133208c30b027b316162a22d6d662e8bc41079ccc58a9ba6313198b083d064d87ecc18961f9b04bc879e42b2609930b3e8200c7579d8c585f485523318be5d962a2828742c2a76c74c20ab8a58152efa90bd6a6d155082f7450ae7ab5143f661ceb064d8796dc68ac345119c7dd1617921d290ae7ab5143f660c9b0f2db0d1446721d4915ac9c35b368b0c0b0b058242c2b661fb30b39877ac14b60c9b76a278d1617921fc91e7770d1613660a730ad9859cc1736081b76447b51618b6ec88d6a2c5eccf3f1cd45860085f242d621e310518826a43c821f9d1aca715175872a3f90598874dc2e7ea945050a8573b528ba84178a28586429edf145bb63a61043b5a0bad0adfa61042efeae296054bbea42b9e96050a7b8777c11fe5a39668282c7d8c8a0caf7642ae6142addc645860085f24187a15510fe29adadd872505923f7919c4ef0a093b0a9d874ec16760cdb0b6d8276c3bb60c3b04bd8581c3a0e16a70fed82dec17f609bb0543b011412621e310518827e413521e411fa98cd24c9ced80105aa87d642e7a09c305da85894a23e4d692e38701162f920c3d04a9a0e141652d80105aa82ed50f0a09f90442ae0143d861ed30f5e87f4c2dfa9988c3c2c3005d70a1e410f8682625f309eb85861e820342be27bab428c87f043d7a085d0fac82ae49ad238acc1c2c5f2413520c010bea87a24c7828e890564875742eaa09c3044282a1413f21dc10f208bbe5f30b0cb90ed06e6161792dd050ef7a4c143a5215690f6a85ad410aaee850ba8b9805fa0aeb057d82b2c143a12094143fc82b23dd0b0bc90be4aca142d62093b0a9d874ec19b616db04ed82eec2cf609bb04d4877c4159209690e8487a75f60a08e90eee6ca162f92083d061e8594412a225893d6d826a43e1a17bb600287eebd90b0bc51ab8824c5f5e247ef2338824ec2a760b3b0f7c8336c2db61ddb05dd825ec180e16070e838749c2d4e1fdb0543a8214b472cd05058f6821618020c3d04a982f544b0215450ba287a042ca2080d055c8748c79e21ebd0f699fead700a0a4d06568a5a3f60beb054ac4a662412bae878f582c7f643f86d304e582ca825331217d90611b4c167a92b400c982c2f243f9216550b5a827553451fd058f18828c44b11dd0585e4a401418aa1cf12d02734161792d3b90b5abd8141736179b0ad982ecc136617f305658772c3bd60a5b0ead87f2c18366bc90ff18f4cc10020bc9041e874a46272273d0a99929642d021f23059e8c0b412c615f504be7d8162b26099304b1a98132c0b0a757d02853db4c0b1fe304098fe0b0c0b09313a477e81610020b150664823243bbe77851040824ec2a760cdb0b6d87f6d880a0b9b042d856cc18e609b30525a3014128216510406919ab180b0c010f208208414621f0d740287764c669c4058ac9968e43ac61deedc02c254c17a609d305ba7a01610020b9b042d856cc18e609b305258ddc3200b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xf0b58bcb87d5c19ae23c724a4782d63aee0aef2a898587b016b30e9639ab3cd4b7fe1d77057787475d989cf358bcb87d5c478eecc4db9ac76b4175a17ad0fd68745df269c73597e38299dd98a1ce6dd9ac794d666a0beb0bf582ecc3f661f4b0f2da4f13666b1e531e64b34d43c6a09d5769a8230c3ea63f830b2d8bec5f989ed358f028e44582c9cd35841ebac14167adcc50aa58752c2b660bb3052d8226ddac9f93585e48794dc3caf6350b4a87a542dae150f054f8767da3caea250bcf825dc17d20c15060e85ad5bc6b1e2b0a95856cc3f661deb1e64ab513ec6bbed56b1a6d8d72c6ab834eb1af10d50c69963585e2919c5f5e20931651a618d62b7ea43505e2824c48ce2faf10657b28d62aa2666933c287ac48fde5059049d854ec16760cdb0b6d8776c1976097b04a385b1c2d4e17a705bd8591c174e0a8719e8b5753486bb8350517710d62d0a15bf0657ae0d62f9209530fe2855448ce277857d789ac148fde3861282c827e41276153b059d8336c2db61ddb065d825ec2e0e09470b6385a9c2f4e0b7b05fd8591c150e33d171ea87ad416aa175504aa826a43da6469f0f18875743dd2158935cf8fd4bc7ab0c010be48254c16ea677d52009447c1652d8010fac858d43c8208b30659a8b13abab095354ea87ad4186a0bd5520087b4c8d3e085d05718270c2fa5a9d58be48254c16ea0b550baa8255413521ed3234f875743a46091305596fb562bf2a995662aaa554182a15370ac7b47942b7e15df586ab535479929ad50b5a854ac3f66266f56a266b5618aa1655053f83074d94e720526c292e155a8a1fb30e7982c2c3d161e5b4352855bc178a0931233882c7c3bde0bd57b2aa2953a9ab0bc90f29877ac2fd6081b0ad987ecc2ce60c0b0f1582c2c3cb60a730b5a88ce567c9b0d585e4823543c6adb5505518f3243bd617eb040d856cc3f6616730bb98302c2a961e4b053985be446720a050f0287a642f221da9133782d23b6abb55504b782f14126246717d78bc5544cde4bff56a287ecc16161e4b05a5858ac2a56176b0f758326c3cb616f9452aa31942bddb555860e91e155a8a1fb30585858ac39d61e5b4b62b61951b8a95c4f4aacbe447991a955c64a87ddd1caa1e6ef8aac30f461d2081905dd85eec10f60cdb0b6d8776c12760a070afd87ac43df2651f12c463956178a3a58fb2acc3a410320bbb0bdd821ec19b616db0eed824ec140e15fb0f5887be44b120cb9393062956187a43db5362824ec2a761dc30a918336c2db609a30f5e896042f8e17430ffab825398ab09e90ef482fa43a6a1f35065a85b75de2ab8550b47ba8942f6db85584008794c4e52150b0e8582c2c2e161f0b0ad982ecc3f660c730b3985dcc3f16154b04e582d6c2f6616cb04a58556c2df21f537dca85a644c9a0c05055185e442a027e26fdcae6e543eee637904f766e57d44a1677053b90f6c178a0931049d874ec167647ef066d8276c3bb61ef906038749c2d4e08a705438cf44187a09530fe987b4c15c61d550fc982dd417c60bd50a9987c4c3b86170305a26a657fbcac09578ca62656182a4ba6f8caf325417d20c150aef82f25fd2a4ba70f14aea53fd2bd1e5053f6fa56107a16b51cb8878ac1256152b0e9587f642b660bb30fd9831cc3bd61d4b062582a6df389ba95840082f24974e17b10fd882c0516c98a958f2987d4c14b61e5b0ad987ecc3f16154b0f8d85fad8202d49560b2672563f861fd95c4082913992b15bf464afa89429edf4958aba875d470c1d4958f29824d43daa09d50fa98fe0c14b6165b0fec856cc17661f8b0a7987d2c14f21e790efc9f3edf989e0958f7182b6415f9c09585518228c2d060983400ab3c55de2b0a37751285e5b9e2b0801041eb4795a62a09e904ee857744e52150b0585856cc3f661e6b0bf58f3243eea1cf50ebb87b7c3a3a7bfae98ae8c55d44ad915047b68c56107a0adf0fbb82cf43a3a2c8f0b0c877ac3fd6755b04f7856cc18e61dc90bf2831542d3265c704e587b2c12e22814ec8ac2f24107a1e537512875dc167a1deb05f585fac3fd6081b0ad982ecc3f660c730b398222c2a961e2b0b95879ac3d36168b0fa582d6c16161e5b0b35829cd802aa0150fa9b08543a5216550acebab142d6a1df50bf287ee43ec609050ed48d133842b156904ae854cc17c68c1505dd8336c130e31b745626305610020c010be48c3a4598e09a90ada825442d62175105188cba439d21dd905ec85f643a121e770b4085b941282cdc5058368056636e7898e00ac27547f05801585c482fa4182aafe4eff2c30753fcb081b2f63b8fc35fcbd1e541f28577c1792083d0f2982cf43bd617eb040d856cc3f6616730605878ac16161e5b053988ce51d4ab3e58b2a87d4c3a52095d15ac899bcfff583e5ce788fc9bfbcb0801041e824642a321d190b8085a3d85caea250bdb83054d8e25c6505518228d93ca15b3047985d2c3f0a08450f6a82f4393cb17730aa5828142caa6644e8f2c7875d2a23798f0f2c2004107a0c83101087b1c2b8e1dc7066d8276c2fb6093b0b5d829ec130e1fbb04d382f6dd9ca09190a8c874642a1e168f23388c3a4178a080f6172829e4d8e215e50bdb8783c3a3a7ef0e172c794c3f1615b30ba58296d31d21f52f672c2f243ca6dca50aefb7d942d2a1e950aca85b5c14521d9f04bb919c55b8a0be9060a82f14125e3b8d1cb887ebc3c56152b0fec856cc3f66323104d98312c3d32308cefb2c200418020bc946b285ec43f620b010f14828dc492a17972338ab71487b60be9060a87ed42aae0b5745b2bba943c6d8b65860eb63141816160b0ad987ecc11e61deb052d8326c17a2ed650f1abafc3dacb083d0f29bac158c018d658a7b82fa4182af06540b287fb4183a30e95cb2ba5958349b9659874ab71540ca1f2ef4b2c2f2418aa65c7391387b5413aa4ba10eb883124e8121d28e0b2fb804134581658f29ab5143f660b0b0f2582d2c1196082b0b15854ac2ed61eeb0f2daf195f4ca4ba710ed9c89bf4cb1e53057c9bb4417921e53052a87d4c3a52) (ReplayFast.packedGroup 6 0xdcb50ad987ecc2ce616af0f8d85fac2ab61fc51e648d0141746507d05df85d0c3ade0c6d0aa8830b44666334eee66ea3342b2e1eb70adb827dc4e52150b0585856cc3f661f8b0f8d85fac7992c30105d1989741742a94d7ae26a336180217c90a9b89ca42a160b0b0f85b72d42b661fb30b3987e2c3e3617eb0aad8f324680ac301107282e8ca0fa1dc30ba1989741742177f41a68744416221711050b8539c3c2e1f670ae28d5c41276153b066d85b6c180e0bfb124260d37eb8a08937b48aa5342eee1f77053b831dda5eae4f50aa885714126217b50b8a854545ef666690542859dc3cee0a996f926a5367af66abce4a6ef93417620c670f6b85cdc196e1eb70f2b85e5c3e2afe4dc94485cfb7c9b27290a8582c2c3e1615b30fd9859cc3e3617eb0aadbd13417ce15d70f2f82d7c119e15770f8a8209417c2fc4d0fafaab64d7da37a10ff682e7c6652159f0a978e385d871fc4d8449a713419063a56ce26cd01466520b9f0a979e015d871f44dec268325c116e0aff04ff82bdc179e0be17ae2bb094117dd84dfec68d25d809af5c50acb8285c172e0b671bd082094a0fa3329503070136180217c90449832554f1afb8d0638829c4156e0957061b82b242c8608250e8e960234f1b082f0b5fa1e362c863d66fdc6c30042f92938d0e8882c442d2e09810f948285c16ce1d1d4ac664e362e9a177f18db9aaf5d84a173efec6c599c3f2e09f70b7b821dc2eee3a6f61e282255eb89b58d847fbb093ab1b17c5152a6563780a208250b0c855b415624f7d049d854ec3a7625010ee48336c2db609db045d8229ccb31918d8bbf874dc162e1ddf047f82dfdf219be8d862fb5a359d1a0a175d46a8a339d1bf5c55d46830dc19bedd0ceb46e6104172e1fff05db82ffc3bfe153f6c866ea361022928d6946a40343ffe0bb705ff877fc2a7ed80ce946c2dddda19928d85cba40342ccda28d860085f25eb8a1f810e8887c44172e900d58068320d05d237a167b4877ac2a2e27870ad985fd415d61fdd2bf687a743c2e513504369c7b3911b0c01061e83314158a16c50f62b1c342e321f19044c8559c2cae170f04278303c17ee1ff776708c0343ef20b79064182255e7ea094ee386ecc343bbe0b17062fbd7156a1acb0d5586c30ddba19cb0d847f874dc2efeec24d986fd435861a830d05b387f84142dc30d9e2282b3b061bb50d1dc287f85ba1b0cbf0b5fa9433da1b09f70fcb85bdc15eed80cfa86d694c119db50d841785f3c12ae0bcf6c8669436117ef90ce286c30046dba17c8fc86f60342bbed90dbb63aa43411269840d486f1035341ab60d0b67a69d42eee0c957b068320c79921deb1d0b856cc15d61fdd1ebdaded4167e159d2a567d8367af6c7c0db06eabd43dca0a750b3a879d4136a17b50b8a832542a2aa3f4cd06c2e842b9e66d91e64a69d42d0609830641877ac2fd615b30fd9878ac15d60b0b0f2d8f5edc602173f1ef785c54192a15150b3b879dc523674df105a710376b8a0c2f0f5f85f856589d80d85dcaffd5001ab5c50aefa6fd5201a2d84d806ec284570ef9e8c806c5854ad5680994d6cbd543001b08955ee285cfb7feb0cc5056285b150fea089513c2bb095efeb172f0b379b9c4bbaa78051432b5e442f9187f5dae282e8517eaebf54dfac7f843d7debf5f9fab4fd417122d84c5fac7f8411bdf3f5f54cbeb650db1d3f586519a3545b09e3f59b468d2c347eb14f705e48794dabeab9f50f8e822742e2e0b3705ef85bfc3b9e1ec55d12757d613ce16d7054f8257c3e9e1ec56f1a8ee3373eb1f7f0e8b9db1dbdea1fad0aef82004179254350f00820a43caeffe1553aabdd41816e95555e077bd62a6e15cf0aefa69d43b5a0bad4b7aa7f947992501ecb7ac9b95b5e9e6f58ef585fac2b661fb30f158796ce9bddaf5a80f8320d15ea51ecd57ac75fda5ea15cec57afebc4ef0a4671204c74bd63d8a1f7f717aedcd5ecea158f6fba82fa410bea4f50e8b8577d69ea153713949e1758601b4f5f27a9aaf481c61556f27adf40c18eda4f58ff687474478ea1b117e3875dc499e0c776f4882c2c3e161fc50fd9859cc2fd6155b1e648d0143eee086d2ec5ad8d3beeb9975042f854dd8ee9af758bcb8798446de0a0b0b0582ecc3f661f730f79990ab8eeb1d170aef82f243ca6b97505c4a69d4b3da5f9d2b55830742b661fb3064185a0c3c561d6b057582c2c2e361e5b2d2a874a5aaea66fb2ad682f74a46a1f52eabae15d54aea2f6b2215695d76d8afec51e64615d672ea6e2b4f006e5d629ee1d1d3f5e665d6182a17e578ba825dd1cea14eef8bafb9d4190620210f638571c3b8e0cdb04ed85f6c2d761fbb05eda02d3dcebc8b5063b8f5ecfa058e758e8ebfad3eceb158f765aa3ed417120be9753a8279c2dae0a9f1dc68df24b3d99a75a8e395aabd4eb1537713a6a9d61816160b0ad987ecc3bd60a5b064d8a7a3c4eb1d1705e48577c67d2dcb576da967b4bf3a56ab0ad987ecc190651c70b418260c79921df3060587e2c2f961e2b0eb587c6c39e61e8b0f2d85d6c183a0beb040d96954176616730e9482e2c3b360a7341da88ce454de2c6f1fc18257417b98fb5842f8577d2f69b7b596b58dcb465b997b5ee5aa4ad5db6adbb50bcb88f1dfd6ae1b4eddaf4ed47af68bb50533bfad439cd8bb59394bb5c41906344ee9dac31542d32fdb51ebdb36d429ed83b59b1c8f463fb6b080105e48584412220c04f6dac552d456a1d4ae6daedad5dae20c831e64877ac2fd61feb0ad987ecc18e61e2b0f2d87b2ce9be0a2530fd8f77412e21e6314a6877243aea24b6f0dac2004179217b10438b5f03fd6b2c8f3324880843d8e15c7066d8276c2d761fbb10c76dad610020bc904f487cd44e5217b10438987ec3eae2df73324880843d8e15c7066d8276c2d761fbb679a64ad6139615cb515ac56cc17661deb052d8226c53d1dcb58585961746651ecb5865a830542bca17e5705abc2d5096a98b5060f825dcaa2614eec25acbf1c14ce16e724a48739b316b5bff06418f5ec689dc8b58e8e8b23c3bdd)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xaa7701c8336c2fb6089f05dd876ecfde1cf9dad5eb69b31f3b1eff7bcef04743e7db79d84f4857a43bd20be90e9a87cd43afe085f041e8794d2d3a1fed6ece85e8c3f461e970b5b87bdc5d42150b0ad982e6c3d2617ff0e8e82afbbb3b8b1d0449b36745f8e0c16e6cecb5ec1792d42d0bdb85e5c3aee09f70e94bf6342eee2f7b0a8582c2d923a15b30fd987e2c2f6617eb40cebe9b42e2a15150b3bb3c943ced819d8bbf82e846cda14e10f3c825e411b61dd94c768336c14ee21154bf665a763efe8b1d0449baa742f6e0a67714ebf635923ab11cf54ec3255a53ae29d588e8320d8a3a173ee94ec265d823a0c16f14ec27d410020bc9041ebe27412321519042b8593c2f6e1d29064a8542d823a15b30bb987e2c2a96ca1d1067829e3f13b0bc9041e85dfd7b9a09dd0aee85cfc2feaeb1d7ec685e5c3aee09f7648e823dc17721d2948f68542c16160ba10a70856cc3f66e7f10ef987e2c3cd617eb0b7e825e4167a167d05cc876642de21eecf58ec5f84192acb1d847fbe9b3163b0bc97ae282e851a3a17e105f08305c106e1d290a85856cc3f165c655ee68577513121ebec68ef50b42f6e0a670afb85e5c3aee15dd556c71476187a0953064a85f85823a094d04318318dcbd9c91d85e485e5c3aee79ecd88ee04743d6e1797064a820dd823b17e17d366047617921d290a858742c161615b305d987ecc3f16154b0f8d853cc3e9617b30bf58577d443ad8ad7ec68d25c2e7efa6d43c6820bb943b177f0b2788a9c3bee28cf0bfb82094ab25a21d8400820f417729c1d048c8546414f19c1ddee6a9fb463aa1777400eac074ef0a3861049d874ec19b609db05dd826ec45ae7ef10ee4857243dde091f6286b3c94167db01d841e87f14178a172f0b37a7255f389801d8bbf82e843ec2324f0f3c825e411b61dd94c768336c2cde3ae54bf6c24ec178a83ecd3f6c5dfd3bda1f0d047fa47b4174217e11b36879e412f208db0eeca63b419b60a77049d82f14126283ed99a793954928added841a896233bdb0c3d04a9ae7b410c60c6304fb85f84192a0c4d72f6c2e1df5e21ddb0aba8329c10a5b9ed8bbfa47b46cda08db05ed8336c2fb609870ee388084109991ed8bbfb8bd414ea8af4e0f6c2dfc11fe14ff77768d9b5b1daec6cf776c5dfc3db60bdb04ed85f6c3f761dc7187488084d63e392d133761bb6187a095366768777df9da086306318298c19a609f704bf859b42fc2f5c5237d9e71c175a087efe76f73b478def5c4ee76c224dd9d99ced8bf0b13b3d9db3c6f05bfa13b399db15b70fcb85f85eb8a08930600829043f2ec4ed864abb1b309db177f0eefb8bd5b1db1675358f663b61002083d0bec87f65358988ed841ea26541332b555059e85ad42ffa17f904d1603b610020a1d56a2a6d15198a8bf90fd982d243a921e7904bc8796c15821d2161a285a038edb0c01061e83314158a16c50f62ad5b43c3217190f8c822642ace165705878213c17ee0c0f0ffbbb384151e1fe105bc859d43e2ad3cd419682eb58721b56d842f8563c2bbe0c010be485dfd8cda084105088744416220c670acb82d9c29ce1f674b368285d40c21fe10b0c8599d9cda4b996446876b43d62093b10b08afd39cdb177f0449bc2b42c861dad3e52659b62ceaa061050b699b62efea62ce336f60b5b65af5c4fd36c5dfdd84aaaf4ed36c2c5c11febcad0ae76a9b744da16f94632629b75a8a1fb305858796ded4a826d5f4a689b618aa72274136c27551529fc6d860aa2654183a9fe51e647b1b63a6e177f05bfaabd318db0c010be482ee5055a0bb10638859c42d521ea904338295c13ae1f370ac082e05eb8a08934836bc2b4104ae8acc836c30f42efe1dad05d6858dc186e932d3bd8820942adae9ad4dd68261c170e1787066d8776c2fb61ec70b538329c2df633d123f891623375b0c3d04a985dfc3c9a22c10b8687af43d8e09c70ae38336c2db609db0ebd823ec2e4e1f7b0503827ec134e14f90e7c87be467a215d90b298294c15c61ed30b998244c3a6622a90edc7a6b6187a09530bbf85545e5b26d0b4356879344582170d161a87af5d8721ec70ae3875d410ea0cdb04ed877ec2a4e172704fd8594c13f21de30ae9822130d5b0c3d0bbf8261c170e1787066d8776c2fb61ec70b538329c2df633d10a7cb56345c1a0a52c156c317d7959fcade446afa33795b177f7ae2bb0943e7e085f0ac78577c104a0b7f0e8b85dfdfc9a0ac50b6285dfdd84a08bf7bfa762b6112a0c95043b7a2b62f92177f0f54acf3412adf0ad85c4b6cb417721ec5060a82f242bbe9a752fce95aac79920c1d0fd98320c10360b0b0f758796cb4aa16730e94829cc46720b317d96d9becab5a4258ed96c317c2b9e1d8f13c285cfc3a6e0b170bbf8777d6b19932d8be487aa4186e77b1268560cb63b1efd2d8e8b82f25225a1ec50eefaa4b5231a1e290bcb83055ffc20c0b0b05856cc3f6608eb0ef58296c3dd60c9b1e6493b1b525b177f0ff38775c2fae17df0b1fbe433225b177f771685dd43fce1dd70beb85f7c2c7ed80d06677b8b62efe862d644682ec418ce0bd70f5b8795c106ea62d8ff0bb095eb89862d8eefbd0b4162e080105e485dfd185adc2d05d885ec43f6217370f5b85e5d05e21ee5044ab6315368a1db6ee16f3a3416fe177f0e9b823fd00198c2d8f2bad433e85b0a17041baac33a85b0be9055a8299c16ee17b704bb873dc3f6ebdccec16d2fe42b9e0c010bbf87f84788a2d85047087b8417c23b8518068305c3e7e159f050b85afc133e08bf041b85cbc191e1e41046d87b6c19b609db049d87eec61d2cbcd558687fb4183ab1193a6282cfb979b0bad1d728a44c3a7db3cda7be8bc33a79b08950f8a8253c143a1fb6e1e6c7eccbf3983cd8b9fa4a242b9dbdcd84f482fa42fd21f35065a8577c2f92095364a682ee55d9adccd05ca87e543dae27290a8582c2c3e16dcb50ad987ecc2ce6152f0f8d85fac2ab61fc51e648d01441ca507d05cf8770c10de0931246c6bb362f920953064e85a742e6e27290a8582c2c3e16) (ReplayFast.packedGroup 5 0xf4bd05d08d9b429c294bd056d82f6c2a9e1ef90b6d85f6c3ef60a070ee388085597a86050ea7a2a24139e1e1d7f2e6b2f63fda0c1d7f2e8273be97b177f457a87fb56c1994bd8bbf827846cda14e1046d8336c12765c1eec5ecf035f4d998bd8bbf82ee5b47a1575053a87f14178a085f0ebfb1cf42f2e09f7063b829ddf4da0ba11b3682f6c2fb61dc71010b5cf47af63deeeb9ec5dfdc0721e771ebdb8fd38e7b080105e485dfd9a7a17b10fd887adc16021e290aab82d5df4da366d6de082f6c181617db0ad98771c3bd620211e649f51516ca1e36e69efc4f43fda1e1d796eab5143f66152b064daa4f5f4da0ba1749e9db9d14da096ef49efd774195da93d8ad785dbdf8da097ef89ef2c742efe0ba11b368236c17b60cdb0bed85c9c3b8ec63d4b1ead8f4cc9220213ea2b8fd5d1b9b63d861e9516412a5963d8bbf8320ce6223deee31ec5dfd83da08ff06418f7bbb47b47ef0ebfabd7410be08ff0bbfbe9b4174209e11b368538411b60adb0f6d82f6c19b616db04ed85f6c12761d7b0efd87c1c178e1f7b05038209c134e1dc719e888084fa8ad4dd0ff685634171ad9dd572e820041792177f0f7c853ddb7ba17b10fd882c043c52ffe10aab878dc18161e0b0ad9831cc3bd60a4b1e64879e516ca1dd905ab824c417aa4e54edeefcb755a8a1fb305858792c1696162b0a9585dac3dd60c9b0f2d832bc12a6177f575285be518caf5dd0af7825bc67cac5dcfaeef7f94d94e09794476879e3cbbb17d90fec8a8238bbb0bd505ba85d143aaa676eeceec5dfda5ba1ef90a7babb7419aeffe10aab8302c3c1615b30639877ac14963cc904bc879e413320c3941f26bb77e5baad450fd9873cc16161e8b0415854ac3cb60caf058fbca9555ba6ca75aaaa1a942d69aadd8bbf825bc67caf4dcf96ecf325bfca0a7ee96ec30f412a6177f0aa89751412aa224f19a782dd472561ebd04dc822cc2e660882fa6ed2515bbda5bf6ea6ec5dfccc92e3f50a9b97514a5323def746e879dcf3be1676f46eeb5143f660b0b0f2582d2c2c56152b0bb587bac3cb6df5d3cb39b29d54da15eeefaec5dfc3c5e70bf0b176bd762e2a151559ae85b5c2abe3b8d04bb8307c29ded5f50f15854ac3fda15b30fd9a47b43bd60c4b05d08f324de31b35d847f85dfc2a6e6b1f06418f325caba1fed0f0ead83413c2366d0a708236c19b6093b0ebd877ecba8af15cf2aec5dfd23da09e11b368538411b60cdb049d875ec3bf65d457f2ebc57742badfe50f3b859ddcdea0c76d0aec747c115ee6f50af77f9762efe4706df2ec7f14178a17675d9a8239b5cbb15511489b6005bb89f65d8b3a828641032fa6d04f091dbb4cbb0b890b0c832543efe1d17061e8254d1f3a173f0bf087475823a0863063187adc2c9e155f0b1f94badcbdaac5d06418590d68ba082ed62ec30058a3a1e4d04068c07368bb177f782e824ec3a760cdb04ed82eec137608a73f7888b5c10a6089f0ff7855d5a001f05df61cbd25487b615af042985dbc2e4e))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xa0fd060a85dfc11fe83ccd07ef4df5fefacf9d7ec67fdf62efe15e50bf285cfdaefa09f70b3bbe9b46cda3d7b332475df6187a09530b0c85f85823a1d1d06318598c7c92089f04c4aaee5a27215b5066d8741c15c9d37dfae2857dc2fc21ebed1bec224c142a16157ae28d25dfb19dd7ddbcebc6f5eb8a0ba10b9f87f842fc2366d0a708236c15b61edb066d85b6c13b6093b0efd8281c3f7609fb1874b51f518faa17d0e7b8299c3aeec47cd0bec2f243ca60a1d5b3e87c74113a1717059b82e3c17be16ff5d128773b6cfb08010aefb41f43e021e97040082f242efed07d0b088784412221d675f2e8560d198a8bf904bc879e415321dd941de85dfc3df217675d9a8239c126249456ef68551318fb15ff049f8765d88f9d47d8a87825dc2ebe0a1d6afa711f7a0fa1fed354cbc1f5b9e217b70bcb8e9bc2bee158343767c1f62ffe0a1d0f7b741f61002083d0f29beef43a7a17a30fd185adc2ffe1fcf0f7b87a4c2b060b9b042d8316c2b660c730b39826cc1496090b35047eef62efe85bd4cde85edc74de15f70ac1a331517f209790f3c82a643bb29dbd0fe2a0ef62aa2334f4a5e825544c359dbd8bbf87be418ee09990f4cb977466120a770f3b82f1412620bd50aa2616f610020c810edba6d15b78199bd8ae78563d137a15830a7f626f701da14fef8dec224d4cba173f0e8bb06f411fef65ce0dec7dfc2bbe158f4c5ebf63411fea66d0fa78773c2efea66d6c5e829d4136a17150a8a91fbc169e) (ReplayFast.packedGroup 3 0x1e5b7d96874a367fb089372feb0ff43bae0a9f4afe70ff76bfa16d70aaf825dc133ea66d0fa7967b4182a15b30f158ee336bfb15377856853db2bfbf0ad0ebb797f61762086704eb87cdde15a1f96dcfec30042f92e2fd0638829c43d520867052b8275c3e6e15b76e7e85dfc2c32bafd0ed6830dc2fc2f5c5064a87474159216bb0add876ec19b61ddb0bed87b1c2d4e0b8705539976b75fbbdcd597e82edc192a92fd061b8747518da9cecd97ec224deb8a92fd8bf0830dbc5fbc2fd2d5ebd71385fb0893064a823fc16fe9cfcee7ec2ad58ed99cfde08e85cfbd9fb1e2d063685d35bafa1ee54c7e85bfc3dfea37d0affbde7439ee1f3f060ab63f74cda1dcecc7ec217c2bbe1d170fbf8563d46fa)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xecfd0adf7f00fa85a158f0598a100c2e2e0b370f9b82f7c3dfe1f3f14d0873dd4cda1eeb61e68773b08071d1705e48794d67faf5c505d0b7ff5200616950f4a82a7cb3f20976c801ff4b43fdab119050e87f843aeea8414ce077ff61792093f05db857dc3d7e175f0edb87ffdf95a8c5153368307419063f7506179f584b4aa17eb18ac87ecc1616) (ReplayFast.packedGroup 1 0x62f8763c162e1ddf0fbfae7f5a4061ec56e7e87cdc3dfed8fd0f9f7480ff8060bad0fd6874dc16fe))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 102 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 102 ||| pos 107) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 7, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 1 [1, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 4 (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 5 (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 1, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [7, 13, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 1 [7, 13, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [7, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [2, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [2, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 2, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 1 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.upC 7 1 [5, 3, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 11 0 [10, 9, 43] (by decide))), (sz.lift (by decide) (m.upC 11 0 [9, 3, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 11 0 [9, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 0 [3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.sepC 18 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [26, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 19 (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 27] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 17, 5] (by decide))), (sz.lift (by decide) (m.upC 21 1 [20, 17, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 7] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 23 1 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [24, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 0 [29, 17, 9] (by decide))), (sz.lift (by decide) (m.upC 25 0 [29, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 17, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.sepC 27 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 39, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 39, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [39, 43, 51] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 7] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 57, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [41, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [41, 37, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), (sz.lift (by decide) (m.sepC 47 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 43] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 0 [46, 43, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 47 0 [45, 43, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [53, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.pinC 60 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.sepC 62 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), (sz.lift (by decide) (m.conC 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 4 (by decide))), (sz.lift (by decide) (m.bitC 2 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 3 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), (sz.lift (by decide) (m.bitC 5 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 10 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), (sz.lift (by decide) (m.bitC 11 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), (sz.lift (by decide) (m.bitC 12 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 14 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), (sz.lift (by decide) (m.bitC 21 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 2 (by decide))), (sz.lift (by decide) (m.bitC 22 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), (sz.lift (by decide) (m.bitC 30 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), (sz.lift (by decide) (m.bitC 31 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 34 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 0 (by decide))), (sz.lift (by decide) (m.bitC 37 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), (sz.lift (by decide) (m.bitC 38 0 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 38 0 4 (by decide))), (sz.lift (by decide) (m.bitC 40 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 3 (by decide))), (sz.lift (by decide) (m.bitC 41 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 43 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 2 (by decide))), (sz.lift (by decide) (m.bitC 45 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 46 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 1 (by decide))), (sz.lift (by decide) (m.bitC 47 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 4 (by decide))), (sz.lift (by decide) (m.bitC 48 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 3 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 2 (by decide))), (sz.lift (by decide) (m.bitC 55 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 4 (by decide))), (sz.lift (by decide) (m.bitC 57 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 2 (by decide))), (sz.lift (by decide) (m.bitC 58 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), (sz.lift (by decide) (m.bitC 59 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 1 (by decide))), (sz.lift (by decide) (m.bitC 60 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 2 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 2 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 1 (by decide))), (sz.lift (by decide) (m.bitC 7 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 1 4 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), (sz.lift (by decide) (m.bitC 12 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 3 (by decide))), (sz.lift (by decide) (m.bitC 12 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 3 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 21 1 4 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 26 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), (sz.lift (by decide) (m.bitC 31 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 1 (by decide))), (sz.lift (by decide) (m.bitC 37 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 3 (by decide))), (sz.lift (by decide) (m.bitC 41 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 43 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 2 (by decide))), (sz.lift (by decide) (m.bitC 48 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 49 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 51 1 2 (by decide))), (sz.lift (by decide) (m.bitC 51 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 58 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 8 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 19 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 25 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 19 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 21 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 38 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 41 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 102 ||| pos 107)) (b32 : f 32 = true) (b36 : f 36 = false) (b43 : f 43 = false) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b62 : f 62 = false) (b64 : f 64 = false) (b72 : f 72 = true) (b96 : f 96 = true) (b102 : f 102 = true) (b107 : f 107 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 72, 86, 97, 106, 113, 124, 128, 145, 193, 205, 214] := by
    by_contra hno
    have : (neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 102 ||| pos 107).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 65 : Nat) ||| 2 ^ 72 ||| 2 ^ 86 ||| 2 ^ 97 ||| 2 ^ 106 ||| 2 ^ 113 ||| 2 ^ 124 ||| 2 ^ 128 ||| 2 ^ 145 ||| 2 ^ 193 ||| 2 ^ 205 ||| 2 ^ 214).testBit k = false
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h97 : (2 ^ 97 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h106 : (2 ^ 106 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h113 : (2 ^ 113 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h124 : (2 ^ 124 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h128 : (2 ^ 128 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h145 : (2 ^ 145 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h193 : (2 ^ 193 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h205 : (2 ^ 205 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h214 : (2 ^ 214 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h65, h72, h86, h97, h106, h113, h124, h128, h145, h193, h205, h214]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 124/2=62 by decide, show 124%2=0 by decide] at ek; simp [b62] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 145/2=72 by decide, show 145%2=1 by decide] at ek; simp [b72] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek
  · rw [show 205/2=102 by decide, show 205%2=1 by decide] at ek; simp [b102] at ek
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48) := by
    apply CertH5.posOk
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := u1.mpr trivial
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p, hs]⟩
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1)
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
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, (C5Format.layer0_iff s q i).mpr hs⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, (C5Format.layer0_iff s q i).mp hl⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5Format.layer1_iff s q i).mpr hs⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5Format.layer1_iff s q i).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b36 b43 b48 b53 b56 b62 b64 b72 b96 b102 b107
