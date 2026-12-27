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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 1275109379)))) (.fork (.fork (leaf 2348851203) (.fork (leaf 4496334851) (leaf 738254851))) (.fork (leaf 1275125763) (.fork (leaf 2348867587) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 638797008801739530532833755139) (leaf 9060786307)))) (.fork (.fork (leaf 9329221763) (.fork (leaf 9866092675) (leaf 13087318147))) (.fork (leaf 9866109059) (.fork (leaf 13087334531) (leaf 9866141827)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387))) (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))))) (.fork (.fork (.fork (leaf 20341837570051) (leaf 37934023614467)) (.fork (leaf 20342374440963) (.fork (leaf 37935634227203) (leaf 90718904295555)))) (.fork (.fork (leaf 81923079708803) (.fork (leaf 108311358775427) (leaf 90719709601923))) (.fork (leaf 108311895646339) (.fork (leaf 108312969388163) (leaf 117273036364967636236304517))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1105927) (leaf 8246941245443)) (.fork (leaf 12644987756547) (.fork (leaf 21441080778755) (leaf 39033266823171)))) (.fork (.fork (leaf 12645390409731) (.fork (leaf 21441483431939) (leaf 21442020302851))) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 79187223900077411688054791))))) (.fork (.fork (.fork (leaf 91818415939715) (leaf 83022725570691)) (.fork (leaf 91818818592899) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 22541666164743) (leaf 13745036271621)) (.fork (leaf 22541129293829) (.fork (leaf 22541666164741) (leaf 22541666230281)))) (.fork (.fork (leaf 79791760533807327459983364) (.fork (leaf 79791760605864921497911300) (leaf 79791760605869319544422404))) (.fork (leaf 79791760605869320014209030) (.fork (leaf 79791760605869320014209028) (leaf 84122371432583))))) (.fork (.fork (.fork (leaf 92918464454791) (.fork (leaf 110510650499207) (leaf 110511187370119))) (.fork (leaf 110512261111943) (.fork (leaf 84122371432581) (leaf 92918464454789)))) (.fork (.fork (leaf 110510650499205) (.fork (leaf 110511187370117) (leaf 110512261111941))) (.fork (leaf 92919001391241) (.fork (leaf 110511187435657) (leaf 110512261177481)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261243017) (leaf 118482109776551452418818180)) (.fork (leaf 1138699) (.fork (leaf 14844279480323) (leaf 14844413698051)))) (.fork (.fork (leaf 23641312026627) (.fork (leaf 41233498071043) (leaf 85221614641283))) (.fork (leaf 85221748859011) (.fork (leaf 94018647187587) (leaf 111610833232003))))) (.fork (.fork (.fork (leaf 1155085) (leaf 15944059559941)) (.fork (leaf 24740152582149) (.fork (leaf 42332338626565) (leaf 24740957921293)))) (.fork (.fork (leaf 42333143965709) (.fork (leaf 24740957888517) (leaf 42334217674757))) (.fork (leaf 80999653353768227677749252) (.fork (leaf 81000833945388945089052676) (leaf 81000834017446539126980612)))))) (.fork (.fork (.fork (.fork (leaf 81000834017453136196747268) (leaf 86321394720901)) (.fork (leaf 95117487743109) (.fork (leaf 112709673787525) (leaf 95118293082253)))) (.fork (.fork (leaf 112710479126669) (.fork (leaf 112711552868493) (leaf 112711552835717))) (.fork (leaf 112711552966797) (.fork (leaf 1171471) (leaf 17043571204103))))) (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43432789794823)))) (.fork (.fork (leaf 43433863536647) (.fork (leaf 43433863667727) (leaf 81604190059559036492267526))) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318))))))) (.fork (.fork (.fork (.fork (.fork (leaf 87420906365063) (leaf 96216999387271)) (.fork (leaf 113809185431687) (.fork (leaf 96217938927759) (leaf 113810124972175)))) (.fork (.fork (leaf 113811198713999) (.fork (leaf 113810124955783) (leaf 120295719893927177397289094))) (.fork (leaf 1187857) (.fork (leaf 82209907429036952849072140) (leaf 82209907429036952849072136))))) (.fork (.fork (.fork (leaf 82209907429036952849055752) (leaf 88520417976457)) (.fork (leaf 120899075936032527735685256) (.fork (leaf 120900256527653245146988680) (leaf 120900256599710839184916616)))) (.fork (.fork (leaf 120900256599719085723467916) (.fork (leaf 120900256599719085723467912) (leaf 120900256599719085723451528))) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))))) (.fork (.fork (.fork (.fork (leaf 28039358603267) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643)))) (.fork (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941))) (.fork (leaf 46731190542357) (.fork (leaf 29138736029701) (leaf 46730922074117))))) (.fork (.fork (.fork (leaf 46732801155093) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980732527781374738436)))) (.fork (.fork (leaf 83418980840616371454885892) (.fork (leaf 86321931657349) (leaf 99516339658901))) (.fork (leaf 117108525703317) (.fork (leaf 99516071190661) (leaf 117108257235077))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 117110136316053) (leaf 99516339626117)) (.fork (leaf 117108525670533) (.fork (leaf 117110136348821) (leaf 117110136283269)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109330011298504329281668) (leaf 1237015))) (.fork (leaf 17044108140551) (.fork (leaf 30238650343447) (leaf 30238247673863))))) (.fork (.fork (.fork (leaf 30238650327047) (leaf 84023517438318590189256710)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 100615582834823) (.fork (leaf 100615985488007) (leaf 122713866717087114120544390))) (.fork (leaf 1253401) (.fork (leaf 13745439023113) (leaf 31337759301653)))))) (.fork (.fork (.fork (.fork (leaf 48929945346069) (leaf 48929945329673)) (.fork (leaf 48932092846101) (.fork (leaf 48932092846089) (leaf 84626873552489231146975240)))) (.fork (.fork (leaf 84628054144109948558278664) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760))) (.fork (leaf 84628054252200188107194376) (.fork (leaf 101715094462613) (leaf 119307280507029))))) (.fork (.fork (.fork (leaf 119309428007063) (leaf 119309428007061)) (.fork (leaf 123317222723171364021371016) (.fork (leaf 123318403314792081432674440) (leaf 123318403422882320981606548)))) (.fork (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152))) (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1946378259) (leaf 1946378251)) (.fork (leaf 3959660571) (.fork (leaf 6107144219) (leaf 2080595987)))) (.fork (.fork (leaf 2080595979) (.fork (leaf 3959676955) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547))))) (.fork (.fork (.fork (leaf 12550643867) (leaf 14698127515)) (.fork (leaf 10671579283) (.fork (leaf 12550627475) (leaf 14698111123)))) (.fork (.fork (leaf 1015176725534081272640691126410) (.fork (leaf 1286173) (leaf 15944730714125))) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421)))))) (.fork (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 85837127663781805736230924) (.fork (leaf 86322065875085) (leaf 103914386186381)))) (.fork (.fork (leaf 124527476834463938610626700) (.fork (leaf 1302559) (leaf 17044242358287))) (.fork (leaf 34636696870935) (.fork (leaf 52228882915351) (leaf 34636696870927))))) (.fork (.fork (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582))) (.fork (leaf 87421577519247) (.fork (leaf 122606218076311) (leaf 125132013540254747425161358)))) (.fork (.fork (leaf 1318945) (.fork (leaf 53330676293663) (leaf 53330676293661))) (.fork (leaf 53330676293657) (.fork (leaf 53330676293649) (leaf 106113677910169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 106113677910161) (leaf 106113677893785)) (.fork (leaf 106113677893777) (.fork (leaf 106113677861009) (leaf 1335331)))) (.fork (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))) (.fork (leaf 54429248413699) (.fork (leaf 124805644050563) (leaf 124805778268291))))) (.fork (.fork (.fork (leaf 124806046703747) (leaf 124806583574659)) (.fork (leaf 1351717) (.fork (leaf 29140078370853) (leaf 24741763391493)))) (.fork (.fork (leaf 55528357437477) (.fork (leaf 29139809902597) (leaf 55528894308389))) (.fork (leaf 55528088969221) (.fork (leaf 29140078338053) (leaf 55528894341157)))))) (.fork (.fork (.fork (.fork (leaf 55528894275589) (leaf 88255274378863047984037892)) (.fork (leaf 88255274414891845003001860) (.fork (leaf 88255274414894044026257412) (leaf 99517413531813)))) (.fork (.fork (leaf 95119098552453) (.fork (leaf 125905692598437) (leaf 99517145063557))) (.fork (leaf 125906229469349) (.fork (leaf 125905424130181) (leaf 99517413499013))))) (.fork (.fork (.fork (leaf 125906229502117) (leaf 125905692565637)) (.fork (leaf 125906229436549) (.fork (leaf 126943852662114104741478532) (leaf 126945623585576177102004386)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 126945623585576176900653188) (leaf 1368103))) (.fork (leaf 30239724216359) (.fork (leaf 25841275035655) (leaf 56628003282983))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30239321546759) (leaf 56628540153895)) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 88859811084653856798556166)))) (.fork (.fork (leaf 88859811120685952352403462) (.fork (leaf 100617059377319) (leaf 96218610196615))) (.fork (leaf 127005338443943) (.fork (leaf 100616656707719) (leaf 127005875314855))))) (.fork (.fork (.fork (leaf 127004935774343) (leaf 100617059360903)) (.fork (leaf 127005875364007) (.fork (leaf 127005338427527) (leaf 127005875298439)))) (.fork (.fork (leaf 127548389367904913555996806) (.fork (leaf 127550160291364786691915910) (leaf 127550160291368085226799238))) (.fork (leaf 1384489) (.fork (leaf 22542605918217) (leaf 57728185999397)))))) (.fork (.fork (.fork (.fork (leaf 57727112224777) (leaf 89462576903014139050622984)) (.fork (leaf 89464347826477860678582308) (.fork (leaf 89464347790445215167578120) (leaf 89464347826477860678582280)))) (.fork (.fork (leaf 89464347826477860678565896) (.fork (leaf 101716168335525) (leaf 128104447402149))) (.fork (leaf 128152926073696271925018760) (.fork (leaf 128154696997159993552978084) (leaf 128154696961127348041973896))))) (.fork (.fork (.fork (leaf 128154696997156145060937864) (.fork (leaf 128154696997159993552978056) (leaf 128154696997159993552961672))) (.fork (leaf 90068884532266470469812234) (.fork (leaf 90068884532267569981440010) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 59926403964965))) (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 59926403915789)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)))) (.fork (.fork (leaf 90673421238059478307602444) (.fork (leaf 95119232770189) (leaf 130303739125925))) (.fork (leaf 129361999467265690067828876) (.fork (leaf 129363770408741611182047396) (leaf 129363770354696766184784012))))) (.fork (.fork (.fork (leaf 129363770408741611182047372) (leaf 129363770408739961713229964)) (.fork (leaf 129363770408741611181998220) (.fork (leaf 1433647) (leaf 61026049810471)))) (.fork (.fork (leaf 34637770743823) (.fork (leaf 61027123585067) (leaf 61026049810447))) (.fork (leaf 61027123585063) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))))) (.fork (.fork (.fork (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)) (.fork (leaf 91277957943850287122137102) (.fork (leaf 96218744414351) (leaf 105015105904783)))) (.fork (.fork (leaf 131404458746027) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670))) (.fork (leaf 129968307051481475121987726) (.fork (leaf 129968307114532419996565646) (leaf 129968307114532419996532878))))) (.fork (.fork (.fork (leaf 129968307114531869905174670) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (.fork (leaf 106114751783085) (leaf 106114751783081))) (.fork (leaf 106114751783057) (.fork (leaf 106114751766697) (leaf 106114751766673))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106114751733905) (leaf 92487031319405306755432466)) (.fork (leaf 92487031319406406267060242) (.fork (leaf 131177380490087439629828242) (leaf 1482805)))) (.fork (.fork (leaf 33538661834773) (.fork (leaf 29140480991253) (leaf 64324987412517))) (.fork (leaf 64324987412501) (.fork (leaf 33538661720085) (leaf 64325524299797))))) (.fork (.fork (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)) (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025196665124454420)))) (.fork (.fork (leaf 93091568025198314593222676) (.fork (leaf 134702859460787) (leaf 134702859460773))) (.fork (leaf 134702322458773) (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)))))) (.fork (.fork (.fork (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 34638307680295)))) (.fork (.fork (leaf 34638307680279) (.fork (leaf 65424633258007) (leaf 34638307581975))) (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))))) (.fork (.fork (.fork (leaf 93696104730989123407757334) (.fork (leaf 135802505322663) (leaf 132386453901671256282251430))) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453901671256282153110) (leaf 1515577)))) (.fork (.fork (leaf 35737953558581) (.fork (leaf 35737953558569) (leaf 35737953558553))) (.fork (leaf 66524816023607) (.fork (leaf 35737953542185) (leaf 35737953542169)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66524816023605) (leaf 35737953443865)) (.fork (leaf 66524816023593) (.fork (leaf 66524816023577) (leaf 106115288719529)))) (.fork (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703145))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 106115288604825))))) (.fork (.fork (.fork (leaf 136902151184553) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924949019) (.fork (leaf 67623924883483) (leaf 138001394393243))) (.fork (leaf 138001528610971) (.fork (leaf 138001260109979) (leaf 138001260044443)))))) (.fork (.fork (.fork (.fork (leaf 1548349) (leaf 35738221977645)) (.fork (leaf 35738221977629) (.fork (leaf 35738221912093) (leaf 95509714816837451367415836)))) (.fork (.fork (leaf 106115557138605) (.fork (leaf 106115557138589) (leaf 139101174472885))) (.fork (leaf 106115557073053) (.fork (leaf 139101174472877) (leaf 139101174472861))))) (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 69823350956063) (leaf 96114251522628260181950494))) (.fork (leaf 106115691372719) (.fork (leaf 106115691372703) (leaf 140200686117047))))))) (.fork (.fork (.fork (.fork (.fork (leaf 106115691307167) (leaf 140200686117039)) (.fork (leaf 140200686117023) (.fork (leaf 134804600693310393056346270) (leaf 4362592317)))) (.fork (.fork (leaf 4362592313) (.fork (leaf 4362592305) (leaf 4362592289))) (.fork (leaf 4362575929) (.fork (leaf 4362575921) (leaf 4362575905))))) (.fork (.fork (.fork (leaf 4362543153) (leaf 4362543137)) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))) (.fork (.fork (leaf 12953575609) (.fork (leaf 12953575601) (leaf 12953575585))) (.fork (leaf 17248559295) (.fork (leaf 12953559225) (leaf 12953559217)))))) (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953526433) (leaf 17248559289)))) (.fork (.fork (leaf 12953460897) (.fork (leaf 17248559281) (leaf 17248559265))) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 54431396159491))) (.fork (leaf 124807791796355) (.fork (leaf 124807926014083) (leaf 124808194449539)))) (.fork (.fork (leaf 1613893) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380))) (.fork (leaf 97926681115941660810297348) (.fork (leaf 117111747322053) (leaf 125907840344261))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 112713432342661) (leaf 125908377215173)) (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 125908377247941)))) (.fork (.fork (leaf 117111747289221) (.fork (leaf 125907840311429) (leaf 98531217821735768226848834))) (.fork (leaf 98531217821732469624815622) (.fork (leaf 127007486189767) (leaf 113812943986823))))) (.fork (.fork (.fork (leaf 127007083520135) (leaf 127007486173319)) (.fork (leaf 137221566992414602499211398) (.fork (leaf 137221566992417901034094726) (leaf 119310502125765)))) (.fork (.fork (leaf 119311039013063) (.fork (leaf 119310502125705) (leaf 119311039013061))) (.fork (leaf 119310502109321) (.fork (leaf 128106595131529) (leaf 128107668971721)))))) (.fork (.fork (.fork (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)) (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698205960868233352) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233316286277107722) (leaf 99740291233317385788735498))) (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 59929625469003))))) (.fork (.fork (.fork (leaf 59929625468941) (leaf 100344827939109294114947140)) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114897932)))) (.fork (.fork (leaf 121509793849541) (.fork (leaf 130305886871749) (leaf 112713566560397))) (.fork (leaf 121509793849485) (.fork (leaf 139035177109791426989342916) (leaf 139034586759936223286427788))))))) (.fork (.fork (.fork (.fork (.fork (leaf 139035177055746581992079500) (leaf 139035177109791426989342860)) (.fork (leaf 139035177109789777520525452) (.fork (leaf 139035177109791426989293708) (leaf 1695823)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 61029271330831) (leaf 100949364644900102929465414))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929465358) (leaf 100949364644900102929432590))))) (.fork (.fork (.fork (leaf 122609439695047) (leaf 131405532717255)) (.fork (leaf 113813078204559) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (.fork (leaf 139639713815582235803828366) (leaf 1712209))) (.fork (leaf 62128917192783) (.fork (leaf 62128917192781) (leaf 62128917192721)))))) (.fork (.fork (.fork (.fork (leaf 114912858317001) (leaf 114912858316945)) (.fork (leaf 114912858284177) (.fork (leaf 114912724066449) (leaf 102158438020456222074355730)))) (.fork (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51132995624981))) (.fork (leaf 64327672078421) (.fork (leaf 51133264076821) (leaf 64327672045589))))) (.fork (.fork (.fork (leaf 102762974726248130400632900) (.fork (leaf 102762089264516544363790356) (leaf 102762974726248130400632852))) (.fork (leaf 102762974708232082422267924) (.fork (leaf 102762974726246480931749908) (leaf 102762974726248130400518164)))) (.fork (.fork (leaf 121510599237781) (.fork (leaf 121510330671253) (leaf 141453323896930263275028676))) (.fork (leaf 141452438435198677238186132) (.fork (leaf 141453323878914215296663700) (leaf 1777753)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66526963769429) (leaf 53332287332377)) (.fork (leaf 66526963769369) (.fork (leaf 103972048106303450790821912) (leaf 136903762026697)))) (.fork (.fork (leaf 119311307448473) (.fork (leaf 136903762026649) (leaf 136903761928345))) (.fork (leaf 142662397308512430458568856) (.fork (leaf 1794139) (leaf 67626206978075))))) (.fork (.fork (.fork (leaf 67626341195803) (leaf 138003542139035)) (.fork (leaf 138003407855771) (.fork (leaf 138003407790235) (leaf 1810525)))) (.fork (.fork (leaf 53332555767885) (.fork (leaf 53332555767837) (leaf 53332555702301))) (.fork (leaf 105181121517887267174711324) (.fork (leaf 139103053717709) (leaf 121510330736797)))))) (.fork (.fork (.fork (.fork (leaf 139103053652125) (leaf 143871470702081848601378972)) (.fork (leaf 1826911) (.fork (leaf 69825498701903) (leaf 53332689936415)))) (.fork (.fork (leaf 69825498701855) (.fork (leaf 105785658223678075989245982) (leaf 140202699514015))) (.fork (leaf 144476007398866557538582734) (.fork (leaf 144476007398866557538582686) (leaf 1843297))))) (.fork (.fork (.fork (leaf 53332690051161) (leaf 53332690051153)) (.fork (leaf 53332690018385) (.fork (leaf 53332689952801) (leaf 53332555800657)))) (.fork (.fork (leaf 53332555735073) (.fork (leaf 53332287299617) (leaf 106390194929471084095537184))) (.fork (leaf 106390194929471084095471648) (.fork (leaf 106390194929471083827036192) (leaf 106390194929469984315408416))))))) (.fork (.fork (.fork (.fork (.fork (leaf 98) (leaf 226)) (.fork (leaf 6913040483) (.fork (leaf 6778806307) (leaf 7718363235)))) (.fork (.fork (leaf 6913024067) (.fork (leaf 6913024035) (leaf 7718330403))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 16309330147))))) (.fork (.fork (.fork (leaf 15369789635) (leaf 16309346531)) (.fork (leaf 15504007363) (.fork (leaf 16309313731) (leaf 1193447346517305449837751713954)))) (.fork (.fork (leaf 1876069) (.fork (leaf 59930430972003) (leaf 64328477483107))) (.fork (leaf 57731139264581) (.fork (leaf 57731139264549) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031237) (.fork (leaf 64328209031205) (leaf 55531981545509)))) (.fork (.fork (leaf 107598678076773038304034852) (.fork (leaf 130307766132963) (leaf 134705812644067))) (.fork (leaf 128108474425541) (.fork (leaf 128108474425509) (leaf 130307497681061))))) (.fork (.fork (.fork (leaf 134705544192197) (.fork (leaf 134705544192165) (leaf 125909316706469))) (.fork (leaf 146289027247455171178430628) (.fork (leaf 1892455) (leaf 61029942616163)))) (.fork (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279))) (.fork (leaf 65428391780451) (.fork (leaf 61029808365607) (leaf 65427854876743))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 65427854876711) (leaf 56631493189671)) (.fork (leaf 131407277777123) (.fork (leaf 128108608643271) (leaf 128108608643239)))) (.fork (.fork (leaf 135805726941411) (.fork (leaf 131407143526599) (leaf 131407143526567))) (.fork (leaf 135805190037703) (.fork (leaf 135805190037671) (leaf 127008828350631))))) (.fork (.fork (.fork (leaf 146893563953245979992965286) (leaf 1908841)) (.fork (leaf 66528037642343) (.fork (leaf 62129454243881) (leaf 66528037642341)))) (.fork (.fork (leaf 62129454227497) (.fork (leaf 66528037642281) (leaf 108807751456828358694338600))) (.fork (leaf 136904835915977) (.fork (leaf 136904835915945) (leaf 128108608430249)))))) (.fork (.fork (.fork (.fork (leaf 136904835899593) (leaf 136904835899561)) (.fork (leaf 128108474212521) (.fork (leaf 136904835670185) (leaf 147498100659037338362216616)))) (.fork (.fork (leaf 138004616012003) (.fork (leaf 138004750229731) (leaf 138004481728715))) (.fork (leaf 138004481728683) (.fork (leaf 1941613) (leaf 62129722662989))))) (.fork (.fork (.fork (leaf 62129722662957) (leaf 62129722466349)) (.fork (leaf 110016824868412175078228012) (.fork (leaf 139104127590605) (leaf 130307497500845)))) (.fork (.fork (leaf 139104127393965) (.fork (leaf 148707174052606756505026732) (leaf 1957999))) (.fork (leaf 69826572574823) (.fork (leaf 62129856897103) (leaf 62129856897071))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69826572574799) (leaf 69826572574767)) (.fork (leaf 62129856700463) (.fork (leaf 110621361574202983892762670) (leaf 140203773452495)))) (.fork (.fork (leaf 140203773452463) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257))))) (.fork (.fork (.fork (leaf 62129856913489) (leaf 62129856913457)) (.fork (leaf 62129722695761) (.fork (leaf 62129454063665) (leaf 111225898279995991999184976)))) (.fork (.fork (leaf 111225898279995991999184944) (.fork (leaf 111225898279995991998988336) (leaf 111225898279995991730552880))) (.fork (leaf 111225898279994892218925104) (.fork (leaf 67627817787491) (leaf 67627952005219)))))) (.fork (.fork (.fork (.fork (leaf 138005152948451) (leaf 138005287166179)) (.fork (leaf 138005018599635) (.fork (leaf 138005018599603) (leaf 2007157)))) (.fork (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))) (.fork (leaf 64328208916533) (.fork (leaf 112434676557187077582389332) (leaf 112434676557187077582389300))))) (.fork (.fork (.fork (leaf 112434676543674628493180980) (.fork (leaf 139104933028069) (leaf 139104933028053))) (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941)))) (.fork (.fork (leaf 136905641074869) (.fork (leaf 139104664461493) (leaf 151125025714356761367576756))) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 66528440279095) (leaf 113039213253971786519593046)) (.fork (leaf 113038991888536552793096246) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231)))) (.fork (.fork (leaf 140204444672183) (.fork (leaf 136905775440055) (leaf 140204310323383))) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729341059218685667492022) (leaf 151729562420147570182111414))))) (.fork (.fork (.fork (leaf 2039929) (leaf 66528440393833)) (.fork (leaf 113643749955258445950943320) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216)))) (.fork (.fork (leaf 113643749955258445145505848) (.fork (leaf 113643749955257345633878072) (leaf 136905775554745))) (.fork (leaf 136904835801273) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064)))))) (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152333840858011647692439736)) (.fork (leaf 152334099125940578019901624) (.fork (leaf 152334099125939478508273848) (leaf 122)))) (.fork (.fork (leaf 250) (.fork (leaf 8523833459) (leaf 8523833403))) (.fork (leaf 8255332443) (.fork (leaf 8255332411) (leaf 935920755438411884356153589818))))) (.fork (.fork (.fork (leaf 16980599003) (leaf 16846315739)) (.fork (leaf 16846315707) (.fork (leaf 16846250203) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 141304224768237) (.fork (leaf 139105067245805) (leaf 139105067180253))) (.fork (leaf 139105067180221) (.fork (leaf 153543024963568506460930236) (leaf 2089087))))))) (.fork (.fork (.fork (.fork (.fork (leaf 69827243729007) (leaf 69827243728991)) (.fork (leaf 69827243728959) (.fork (leaf 69827243663455) (leaf 69827243663423)))) (.fork (.fork (leaf 69827243532351) (.fork (leaf 115457138711701987074490430) (leaf 140204578889967))) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824415))))) (.fork (.fork (.fork (leaf 140204578824383) (leaf 140204578693311)) (.fork (leaf 154147487882384119948886206) (.fork (leaf 141304358969537) (leaf 141304224751809)))) (.fork (.fork (leaf 4210947) (.fork (leaf 4235779) (leaf 4243715))) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))))) (.fork (.fork (.fork (.fork (leaf 4309251) (leaf 4334095)) (.fork (leaf 4342019) (.fork (leaf 4366867) (leaf 4260103)))) (.fork (.fork (leaf 4227337) (.fork (leaf 4260105) (leaf 4276489))) (.fork (leaf 4309257) (.fork (leaf 4227341) (leaf 4243725))))) (.fork (.fork (.fork (leaf 4210959) (.fork (leaf 4260111) (leaf 4292879))) (.fork (leaf 4227345) (.fork (leaf 4260113) (leaf 4292881)))) (.fork (.fork (leaf 4309265) (.fork (leaf 4342033) (leaf 4227349))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4276503) (leaf 4227353)) (.fork (leaf 4260121) (.fork (leaf 4276505) (leaf 4325657)))) (.fork (.fork (leaf 4342041) (.fork (leaf 4210971) (leaf 4243739))) (.fork (leaf 4292891) (.fork (leaf 4325659) (leaf 4342043))))) (.fork (.fork (.fork (leaf 4227357) (leaf 4243741)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4292895)))) (.fork (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))) (.fork (leaf 4260135) (.fork (leaf 4276519) (leaf 4227369)))))) (.fork (.fork (.fork (.fork (leaf 4260137) (leaf 4276521)) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907)))) (.fork (.fork (leaf 4309291) (.fork (leaf 4227373) (leaf 4243757))) (.fork (leaf 4292909) (.fork (leaf 4210991) (leaf 4260143))))) (.fork (.fork (.fork (leaf 4292911) (leaf 4358447)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4227389) (leaf 4243773))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292925) (leaf 4211007)) (.fork (leaf 4260159) (.fork (leaf 4292927) (leaf 4227393)))) (.fork (.fork (leaf 4260161) (.fork (leaf 4292929) (leaf 4325697))) (.fork (leaf 4358465) (.fork (leaf 4227397) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4260167)) (.fork (leaf 4211019) (.fork (leaf 4243787) (leaf 4292939)))) (.fork (.fork (leaf 4309323) (.fork (leaf 4227405) (leaf 4243789))) (.fork (leaf 4211023) (.fork (leaf 4260175) (leaf 4309327)))))) (.fork (.fork (.fork (.fork (leaf 4342095) (leaf 4211027)) (.fork (leaf 4276563) (.fork (leaf 4325715) (leaf 4227413)))) (.fork (.fork (leaf 4243797) (.fork (leaf 4276569) (leaf 4227421))) (.fork (leaf 4243805) (.fork (leaf 4292957) (leaf 4325725))))) (.fork (.fork (.fork (leaf 4211039) (.fork (leaf 4260191) (leaf 4292959))) (.fork (leaf 4227425) (.fork (leaf 4260193) (leaf 4292961)))) (.fork (.fork (leaf 4325729) (.fork (leaf 4342113) (leaf 4211043))) (.fork (leaf 4243811) (.fork (leaf 4276579) (leaf 4309347)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4358499) (leaf 4243813)) (.fork (leaf 4227433) (.fork (leaf 4276585) (leaf 4227437)))) (.fork (.fork (leaf 4243821) (.fork (leaf 4309357) (leaf 4211055))) (.fork (leaf 4260207) (.fork (leaf 4292975) (leaf 4227441))))) (.fork (.fork (.fork (leaf 4260209) (leaf 4292977)) (.fork (leaf 4309361) (.fork (leaf 4358513) (leaf 4227445)))) (.fork (.fork (leaf 4243829) (.fork (leaf 4276597) (leaf 4260215))) (.fork (leaf 4227449) (.fork (leaf 4260217) (leaf 4276601)))))) (.fork (.fork (.fork (.fork (leaf 4325753) (leaf 4358521)) (.fork (leaf 4211067) (.fork (leaf 4243835) (leaf 4292987)))) (.fork (.fork (leaf 4325755) (.fork (leaf 4358523) (leaf 4211071))) (.fork (leaf 4260223) (.fork (leaf 4292991) (leaf 4325759))))) (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727))) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4473221) (leaf 4407687)) (.fork (leaf 4456839) (.fork (leaf 4424073) (leaf 4407695)))) (.fork (.fork (leaf 4424081) (.fork (leaf 4456849) (leaf 4489617))) (.fork (leaf 4506001) (.fork (leaf 4538769) (leaf 4424085))))) (.fork (.fork (.fork (leaf 4440469) (leaf 4407703)) (.fork (leaf 4456855) (.fork (leaf 4424089) (leaf 4456857)))) (.fork (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))) (.fork (leaf 4407707) (.fork (leaf 4440475) (leaf 4489627)))))) (.fork (.fork (.fork (.fork (leaf 4522395) (leaf 4538779)) (.fork (leaf 4424093) (.fork (leaf 4440477) (leaf 4522397)))) (.fork (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4424101))) (.fork (leaf 4440485) (.fork (leaf 4407719) (leaf 4456871))))) (.fork (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4506029)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4555181) (leaf 4407727)) (.fork (leaf 4456879) (.fork (leaf 4407731) (leaf 4424117)))) (.fork (.fork (leaf 4440501) (.fork (leaf 4473269) (leaf 4407735))) (.fork (leaf 4456887) (.fork (leaf 4407743) (leaf 4424129))))) (.fork (.fork (.fork (leaf 4456897) (leaf 4489665)) (.fork (leaf 4522433) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4424137) (.fork (leaf 4456905) (leaf 4473289))) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4424141) (.fork (leaf 4440525) (leaf 4538829)))) (.fork (.fork (leaf 4407759) (.fork (leaf 4456911) (leaf 4407763))) (.fork (leaf 4440531) (.fork (leaf 4522451) (leaf 4424149))))) (.fork (.fork (.fork (leaf 4440533) (leaf 4473305)) (.fork (leaf 4424157) (.fork (leaf 4407775) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (.fork (leaf 4473315) (leaf 4555235))) (.fork (leaf 4424165) (.fork (leaf 4440549) (leaf 4407783))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456935) (leaf 4424169)) (.fork (leaf 4456937) (.fork (leaf 4473321) (leaf 4506089)))) (.fork (.fork (leaf 4440557) (.fork (leaf 4424181) (leaf 4407799))) (.fork (leaf 4456951) (.fork (leaf 4424185) (leaf 4456953))))) (.fork (.fork (.fork (leaf 4473337) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (.fork (leaf 4555259) (leaf 4424189))) (.fork (leaf 4440573) (.fork (leaf 4407807) (leaf 4456959)))))) (.fork (.fork (.fork (.fork (leaf 1204235) (leaf 1138707)) (.fork (leaf 10200743947) (.fork (leaf 10201686040) (leaf 286731)))) (.fork (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11274616843))) (.fork (leaf 11275427880) (.fork (leaf 11543085067) (leaf 11543863340))))) (.fork (.fork (.fork (leaf 11677319179) (.fork (leaf 11678081070) (leaf 12080021515))) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 1597451) (leaf 1138755)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1597579) (leaf 13422362635)) (.fork (leaf 13422911560) (.fork (leaf 13825064971) (leaf 13825564750)))) (.fork (.fork (leaf 14227767307) (.fork (leaf 14228217940) (leaf 14362001419))) (.fork (leaf 14362435670) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 1925131) (.fork (leaf 1925259) (leaf 942091)))) (.fork (.fork (leaf 1990667) (.fork (leaf 1990795) (leaf 16643981323))) (.fork (leaf 16644137080) (.fork (leaf 10200743955) (leaf 10201751576)))))) (.fork (.fork (.fork (.fork (leaf 286739) (leaf 1335315)) (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11274616851)))) (.fork (.fork (leaf 11275493416) (.fork (leaf 11543085075) (leaf 11543928876))) (.fork (leaf 11677319187) (.fork (leaf 11678146606) (leaf 12080021523))))) (.fork (.fork (.fork (leaf 12080799796) (leaf 12214255635)) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))) (.fork (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883))) (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362643) (leaf 13422977096)) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315)))) (.fork (.fork (leaf 14228283476) (.fork (leaf 14362001427) (leaf 14362501206))) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1794195) (leaf 1925139)) (.fork (leaf 1925267) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))))) (.fork (.fork (.fork (.fork (leaf 92369177608216) (leaf 94568200896536)) (.fork (leaf 95667712540696) (.fork (leaf 98966247473176) (leaf 100065759117336)))) (.fork (.fork (leaf 10201030680) (.fork (leaf 12550602776) (leaf 10201096216))) (.fork (leaf 13087473688) (.fork (leaf 109961363914776) (leaf 113259898847256))))) (.fork (.fork (.fork (leaf 116558433779736) (.fork (leaf 117657945423896) (leaf 10201292824))) (.fork (leaf 14698086424) (.fork (leaf 15771828248) (leaf 10201489432)))) (.fork (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11274616867))) (.fork (leaf 11275624488) (.fork (leaf 11543085091) (leaf 11544059948))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 11677319203) (leaf 11678277678)) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651)))) (.fork (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939))) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475))))) (.fork (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13825064995) (leaf 13825761358)))) (.fork (.fork (leaf 14228414548) (.fork (leaf 14362001443) (leaf 14362632278))) (.fork (leaf 745507) (.fork (leaf 1794083) (leaf 1335387)))))) (.fork (.fork (.fork (.fork (leaf 1794211) (leaf 1925155)) (.fork (leaf 1925283) (.fork (leaf 1990691) (leaf 16643981347)))) (.fork (.fork (leaf 16644333688) (.fork (leaf 94569274638376) (leaf 95668786282536))) (.fork (leaf 98967321215016) (.fork (leaf 100066832859176) (leaf 11274772520))))) (.fork (.fork (.fork (leaf 12550733864) (leaf 11274838056)) (.fork (leaf 13087604776) (.fork (leaf 109962437656616) (leaf 113260972589096)))) (.fork (.fork (leaf 116559507521576) (.fork (leaf 117659019165736) (leaf 11275034664))) (.fork (leaf 14698217512) (.fork (leaf 15771959336) (leaf 11275231272))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16308830248) (leaf 136350717116456)) (.fork (leaf 95669054717996) (.fork (leaf 98967589650476) (leaf 100067101294636)))) (.fork (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516))) (.fork (leaf 13087637548) (.fork (leaf 109962706092076) (leaf 113261241024556))))) (.fork (.fork (.fork (leaf 116559775957036) (leaf 117659287601196)) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 15771992108)))) (.fork (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916))) (.fork (leaf 98967723868206) (.fork (leaf 100067235512366) (leaf 11677425710)))))) (.fork (.fork (.fork (.fork (leaf 12550783022) (leaf 11677491246)) (.fork (leaf 13087653934) (.fork (leaf 109962840309806) (leaf 113261375242286)))) (.fork (.fork (leaf 116559910174766) (.fork (leaf 117659421818926) (leaf 14698266670))) (.fork (leaf 15772008494) (.fork (leaf 16308879406) (leaf 136351119769646))))) (.fork (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 109963242962996)))) (.fork (.fork (leaf 113261777895476) (.fork (leaf 116560312827956) (leaf 117659824472116))) (.fork (leaf 12080341044) (.fork (leaf 15772057652) (leaf 16308928564)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 136351522422836) (leaf 12214296630)) (.fork (leaf 12550848566) (.fork (leaf 12214362166) (leaf 13087719478)))) (.fork (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 116560447045686))) (.fork (leaf 117659958689846) (.fork (leaf 12214558774) (leaf 15772074038))))) (.fork (.fork (.fork (leaf 16308944950) (leaf 136351656640566)) (.fork (leaf 548923) (.fork (leaf 1531971) (leaf 1597627)))) (.fork (.fork (leaf 13422362683) (.fork (leaf 13423304776) (leaf 13825065019))) (.fork (leaf 13825957966) (.fork (leaf 14227767355) (leaf 14228611156)))))) (.fork (.fork (.fork (.fork (leaf 14362001467) (leaf 14362828886)) (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307)))) (.fork (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))) (.fork (leaf 1990843) (.fork (leaf 16643981371) (leaf 16644530296))))) (.fork (.fork (.fork (leaf 13422362691) (leaf 13423370312)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1794243) (leaf 1925187)) (.fork (leaf 1925315) (.fork (leaf 1990723) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 113263120072776))) (.fork (leaf 116561655005256) (.fork (leaf 117661166649416) (leaf 13422518344))))) (.fork (.fork (.fork (leaf 14698479688) (leaf 15772221512)) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136)))) (.fork (.fork (leaf 116562057658446) (.fork (leaf 117661569302606) (leaf 13825171534))) (.fork (leaf 14698528846) (.fork (leaf 15772270670) (leaf 13825368142)))))) (.fork (.fork (.fork (.fork (leaf 16309141582) (leaf 136353267253326)) (.fork (leaf 117661971955796) (.fork (leaf 14698578004) (leaf 15772319828)))) (.fork (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 14362042454))) (.fork (leaf 14698594390) (.fork (leaf 15772336214) (leaf 14362239062))))) (.fork (.fork (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 1925211))) (.fork (leaf 1925339) (.fork (leaf 942171) (leaf 1990747)))) (.fork (.fork (leaf 1990875) (.fork (leaf 16643981403) (leaf 16644792440))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0x3e883c6c0e8c0fbb07f797f38c04a8a372fcea3b3c1fee5f8d1f9f601f42d702d7c1d9607f62fcd8fdaad0a83c6808cc6010474701d981d9e07de07fb83f3d21648ef36d99035ddb3c23cee1d16049e4653b7f98a3ae842e2ffeb8011152c0a9703e509f983ba5697d16fe4c4642e1021fc1dd6410a8399049e43f201db81df48fd747d703b6c1ffe5a9f628c36cc80b8206090aefa1e85435e2a9606bf24d4419be068606d3969bc4a5c1920bfa65fe1475d81f2afea57f591d6c0faa03ba21f31b6640f2f56f32150419b40d472c770eca2d438ef2ad438eeb823701cc00eb80ecf2d438e9f8200a24f9bf46847102390255c0e60075203ae03b3c1db45f9d07f702618bf5c8b5b03b0a21f8a3ae854905c5812691bac8dda46eda1b641b760dbe071b839580e1c072a6dd359de2fd301db90a925fa403b0a2e2cb6316e720c9051d7443f0761afd08bd5a8ebc19200a9207f803fb5f9c82b55b71ae208fce85a3816c4165c5f5d453b97e311fec0ff72fb103fe9b9ee0ef347e7a1504b6643cee0fa00fba074583fbc1e345f622fc1215041fdc07f8b3c15f656fbf973e6c6fc3fb814f40a7e07e737dd40ef80ee66d97a5b3537ae92660bc2865444c3021f8b8828b8b031883198249e87c8424613ba99c8a8ada036c8382c29d5475d1df4887e1faf064802a102a18a3ae9d25b1bf5cf62f639475d085c0fce443f821f82d9a8872036c21b691b6e86d906db01b700dc80dfb03810377c0df812e12f8a97c61be840ef3039903baef88c1279194e85c22f9b22e3c0b900e8e03b301e380fbc0ff629170f3b820023ee8be0a880f074b81001093c8fee2f82a2218110e04440735b74f81834519827f4013d113ce84ca04dd97b801fdc09f70737359b80e708464145236f7451543fe80fc80e9bbe230f0a03ba23eb90b855f56be0a8b7f132a97c1c8f3a0ede074f07b2d1df48c1ab7610ffe42e10ef7820021781194edeef45e58317818be0ed607ff23cfd1dee8c97460d01b390da086d1466d019c419cc066c034901a1120ac3fb8bda05ecc076f07b2d1df48c1a28cc13fa009e889e74265026ecbdb88a3f045507964bd28855436190fee04fb81dc5099809972ee9848640ee48ee7428f011900abc28aa08008409076db45b20f6c3ce91e345ec8460d0ff2adc00ff28324174c81f9c8e8b2f60a1fe2e9bc3fbc1f740f1a2f461637d0ff05b32079783cec1fdc5b322f46a15c80ad80a8e05450f7e00f2cde97421705b3510e45e94036d21b791e5489f706db036f81bde0702071d84200bd3450300795b22a00f388b87ba7f0b7f02e0974fc3ce43fb8af508b7fb06d0fee021e05b3510e406d8436c81b91f074581ed97c3fb809dc5e2d4575015c8147e051e03e803facbce20e9e03be01dc50ee4db2f421705b350dbc8dbe071d84200bcea9bd73def0fee270183b9d37af5f8e0800849e47f71796511bc08df076b81018128e0eaa43ab36cbd2d9ac1ed436f21a051b7c0cda071d835ec21001267145794da0763d791d16fe0b872ed39456919be0d4a036497928b65e842e2f258e76db6501ed2bbae1ea61eb48f6e6d8f87f4ae34a3fb8085c16cd436c21b790db20dbe0727038ecbc625e342f1b09264210028af2bf1dd8b82f0a9a2832a43fb80c1222333def0fee2de0a1fe00c127bde7bf00feb2ebd01f400ff00fee2d97a10b8087816cd443901b610db48db7436f21b641b6c06dc06df01b901bd60dfb070781c781bde0702039001cb01c76117908400a2bcbb2a8b7f058d01638bb9add3a0200212791fdc09f70779377b511bc08df02030251c87fe8eaa4763a1a051a0e8cda0338835ec0d24126704f3b4da01376075642320157954e5769ca2b48cdf03430349c0d2c0d4606a5035b81aee06c906d381ea50ca88fee295d027d8a6305dd707bd21ed129f37746a7fa394d027a36e204f3c26f8137e482a0abc0576451722aadedcc3fb8bb4a09f70779376e90eb2c3ff475521a051a0e8cda0338835ec0d241267027a2279d099804e1a7c15da728ad2337c19e60686068b81a801a940da703d4a1f19a54e5daa5ca695558a5602b5a1fdc07b44a7cdd978933b4ff43f9417850ca88fee04550a2b90aa81e480f2c815d935268bd74276019a0199c18225148dbdd77ed0fee124c95f8c1d9428ae132907bdcbb160ee75f738ee6a8ad2337c0d0c0d27034b035181a940d6e06bb8369cbafab9a75ca696ca87bd43fb81e8ebf431e8d0a8e0545175991d6c0faa0b1da1dd10f828f726beaa351d1a948b7f066d0337cb7888d7b0348810b824ce98f60ff00fee07650f8d50c1212676ea9a2dfc170e5836421e05b3510e406d8436c81b901bd60dfb14575d4787f716f11087816cd443901b610db206e406f5837ec515c5d3f2ea134ff41dce8ee66bd9877187c5a1ea1af663dea1fdce0e2147e051e0737359b839c422a83224c00da3bb0ae6026101300b65e843c7b71048e04c3015241fde0e8b02f0a1951b9f00fce443f02e2cb8828630031883b5c1e4c0faa07e30d748b7a65d1a430483098ba2c1e820802dc514593a1600b80c3fb8ba0e86e446e5a1b640db806ee037601ca047be1d68032821f211efe8aea800b4e1b2a4b8dbc01eb4865047b7239390e54ce03036c836f80f9086ee06eda3df97ab5b2d87fb971047e7c12f012f4097b025f02b2c159e0feb03e801781194edcb445bf9737518bc0c5f074b83b581dee90ae4685233680d9c0c9707ff22e2c3f5571a10c905cd94e3f07418deb01279b42a8ede074f03bac0ef8094b6c6fa3bb937bc8d0a43433712419b40cdf068f833781afc5cc02d97a2a3815140ee6693c8ee787f7010b82d9a887204f3a13d10db089bb2dc601b640ee49510b7e90fef2e3421920b9560ede03991728cb1bedc49b88d05492e529728cb88c86092e288fce83a6171043a0c15f00800849e42f03723d0988098a03a803c981dbc894b42a483429b8820cda06770347c1a545c294f3004f2824f217811fdc59de42ee02ee81f9c8afe2e359637d1d3c0eeb03be171240ef084ee04a5b6f111a1486864217021c819b40cdf23f9a33ec1a3e0d6706bf02fd809e885e645f301338133608f616ef087e02a481fe2d97c1279a3ae842e2e2c221f8087c074103b00252d1a148cda068f8a638b3bc8bba24640fd7ad0aa3b780e640efa474f03bac177536aa0bc2865442a4821f8b88285944318018c6de9c12791d3c0eeb5bcf5c40476b83a790a920760443f5b2f824f2252d1a148d0b4343233680cdc0cdf068f834a81b1e0cf20697833781afc0fba2e1116a34b1be9d2507e736cbdb1e01e821fdc0f260e5403bed3cc40efe4290326a82002178109dc5c1c42620262827956779b7e41571077737000b80c287b0861a1b911b9686d9036e01bb80dd81d6811ef824ed12748f7743e236144a4f21f9a0bc08a3f028f03d391eccd49ca39f0fee0217021bc3c9289e7427a21b6113765b8c036c83d9929d606e4028f5be087f716f71161e07f82de2210b810fc16cd44f3a13d10db089bb2dc601b640ee486e4028f011903cb22a9c54522158091a417850ca8dbce4318018c40ef8887e02a4816450e1cc7af46dd82ba80e5219421fdc5bc44b66a1b610dbc86d906df01c301c7610800b210fee2bd1a15cabd441fd80ff00ff26ddd85b34b71b6c6e1fdc0db7436f21b701b7c0ddf071d84b8421003e350b499ecc82f0a1951b7320fbb2dcfa18c00c620632032c81df10fe88b66043f1475d6fb0b8e702d707f0adce87b1e8ebc1922dcdc21fadc8c7b1c0fed6e421db40e9f443f1475d0c900401420903a7d0a936c6e1fdc0fbb2bd1a2b99f1ac10010bc089be04dfd1ac82f0353200998555602f322b5917fc09fe0c59040042e114569a2d8519827f40337c092c892b44f3a13d11b4e041a04259458440b410050bc28519028d028d8146e5b5644c382638131e04c8073503a980f0c079003bf21e051dfec39b03c5221fc09ec8ae6054796794b4c085ae89c307d0078d03ee80802893e47f716cc5082004420445811180e620e9a039b239c91cdedb3403a130c0910fe0986073336ce44ce8588945ad8235d0dc890d02bf50fee032416a1d184c0b5b529f0ae62181074287f75a32ad06969b68ebc3fb8a4375eaa0e8c07f82d4f0f3aad91027da98c5456919be068606d394adcb64152fa0aa2391342ae54a882a0953210b8253fc24cf0ecb07f701fdabd541005127c84ee2d50211b808e208e604ab0255c0e60075203ae03b3c1034040e28eba1920b6085a8702905a8b82f0a3fb816b605ae076321d85b4c8a37b029002da8b5965aec438621c391c3c86d906dd836f81c6e0e560394837d822f223f848d105e1432a23fb8164e9068058702f5d1c6e871c471d21b641b6c06dc06f581be01c9c0def038101bf00e5809f244f9a27dc22f209ba4653219490c740cb7466701910199612a813b705e1432a23fb811544da71a1696ac0164e906805870561817aece1b471ba38e915d60570036c81b701bf60e4a072701bf0194c84fc063da32e8284417851fdc070c4387238790db20dbb06df038dc1cac072906fb045e413e4d8d50b07065283e8da9eac44d8be87f71475da4360fcf03e803c681f74052003fb03a2c1fdc593f428d028d81fdc521b03f457f782a4015243b8424f91fdc09572cf307548247169b509dc0a3702a0812791f74572c573f2d56924ce85c1066f818240d80868606bb8369c552c0ce604a5a19c8273004661bec8b5a934841f441e748f1b0a1e03f391d96074607f703eeec6b424f912ae076151bdb42c878d83a2c093cda44451b83eecb49458c444a383a790a8243ff4340a341919b40cdf035c035ec0da40d7703648499dc6e43fb81cfe0ebb075f03ef81f8d613e1fdc5a3b4577039fc1d760ebe07df03f18b01a1e661fdc5a306c44a11b80e62075e076b83a9d0ec0887f290dd1d787dd9685d0e8c0400424f23fb8b430da1d42370237811be0ece076b83a798f408a7702a414635a2d83b6eb17287f607f703b2c0ff160021d4f615a0e840760b0d504be02b501cc80eec0ede03ba03bcc1dbf677a4fe80f3a4200a3fb810fe14470a1b210e010ee043e0a1d858040e820fcf07cd01d081fac07cc03f401d801e9c87890413a1b611b6e86d9036e01b901bbe12e12cf4961a916fe05c126232a32c3f3416b829d619121f972fbc2c3d0548054781e510b843b7e19beb9fa1f9cc8a41e7504bc025f025f8159e056907dd024f90ca8d9494277166e8b33a854e054f83adc25388d0a43432343dad3a0cda066f833981e948d8f06bf036a8147e12670a02853815f0407ce461d81ec108c89b12127c865442e482e581d9c129c468521a191a1ed69d066d0337c19cc0f5646c7835f81b540a3f0933850140c5caf8203f7230b81ed685b104550168533307966b3148e9a076b83b680ef8929c468521a1919b40cdf068f8363c1afc12672030818b95d22842e2ca551d78200a24f91d94129c468521a191a1ed69d066d0337c19cc0d1f06c7835f81b5412670a029018429c0862e57c1030ec185c2e91421703fb8b2c0888b0223022380e848e724743a39bd147411d54372237290db20db6038081bf8a125475d0c9044b72ca503bb91dde877243b8b5e95af2688aa051d0119015bc0a8e054506f794b32050a477323b9d099549f637aebd56b27c846e039883adc1d9c0769076b83a9d1d3c8a8f24520fce894e234290d0c8d0f466d0337c19cc0d8f06bf036a8b22e873e075d03e9c0fac0798477522a3c0a40043e2c8f83ebd9b54adf5085e82dfc0f9c929907cd23d2921c7386e0c90591c43049d4b8a0284a640f9c8f4a5403ce1bac86a1d240ed007fa03fe01de90f3c843e28ebb486c3f45637d3a4a590128eba3a680e84874e439b242f40a402f82094cc3028200a24f90c9005492c79163bd08e2047203b501d510ec2849a4613014801716901a0f408fd646131cd78200a24f9b1c8888b022303a580818094f03a121cd917176352165c0fee0ed88bd55a4363f3a1ccc0e9f03be03bd80ee08eee4f65947850a91475e0ff1486e147c552a8a02852004c302da808d4afbc0372237291b969014449da1b641b6c06dc037401ca1334c3fb81d96074607dd81fe00fed613e0fa258b56c5ca1d09b15d628aa3aed8ae03b081f66c2ed04300e9c0fff03b701ff81ff60fcab09b04402c5216295b0080fff03b701ff81ff60fcab01b0776b0b7074e6c020e668200a24f9a3ae881f04458223c0e9cd8042c0321824974010bd65bc835ed1d149c3c066d02bf80d740bbf56fd02e5c1d0eab2242d82de38200a17850a32051a051b028dcb0e2898e04c7813201cd40ea6078701e400f02877e477fb0e6c2c0209ef427b218240a9057e70f29586607dd81d180fa251d76c2b361a40ec361760ff00ecb07f7521bac2b96184b0c08736443f87428a23879aac2b250ec10fe07e907eb585283be03a7c1dec077ab01b32960f3107a0079f01d500f3d61360fd1613e0802976d127d580d07dd0e36cb0948648821958116c16160d81e6cd72c077721524b06e86090933a35ed3a168cda035d02efd37ae56f603f322e696a546f5e0f8d5ea914ee0572057302b9c0ad80ade05470152415155f8a085c0f3a536ca499dae580c160306018241af68d7e466d0337c1a8e06ba03430369c37ae406307e727bdd151c0549054503b991dce9b121f6595a0a8eb21e851fae887ea34d04ee2bff16000a3ac8fba2bf636010a1b50a1838752f3e150c355a6640136b22abc1520a3bc3f3a0a32051a051b15fc10a90143c290d83d391ecca39d15770a01c2984c4f5127d51d6421715fa0afd6087f1faf57e76bf2a1238a1b421fc3ec532ac9b5f36c20c522ac5286d162d234b0ef2424f2329dafaa57ce45c7817201d1c076603ef03fd81e768a37a45d073c075b01f280fa80f2f451b958f4b1dc3fbc1d1638db2bdea2d7c1f740400424f2ac29100e04a00753b0ffdae54577a4340b552e0f543b281e748fba2b9622d6c0b5c57b469fe0499df01453b2bd6c35ed1afc8cda066f8351c1b4efb2e7c0486092bd42de287f595e9479d51ebc50f623984c810a3707f7959d8ae6e0f1a2bbea12f80fa05792074583ee8af2c8eca094e2ba1e030d5e4d5eaab1c01d55302f0ee30b7f05c5871e08d849c7e0775879910ee2c4bd03432343d147e0cdf0673035f81b5412670a0283bbd0b60346eac6d574c03e803b2abb8c3a7910ce1ed84341234190cdc0cdf0677833dda84c3a2c1f74049e4653b5d39091c572c56f32b9f96ab485c1066d0337c0c120c1606a3835ac0d74068606c70369c552c094b6baa8df645ad405de55890cafaba815d4835bcd422a36cd1bf24cf15d31a8ec03c877922e2d7afc150414fc574743ba35ce07b955ced0c121080471ba38e91c7686d9036e036f81bac0ddf036f5680ab4481dc537aec0be17175afe1e34569b2b7c21238097c572b439e03ad80f94163b493eade69c71355a876557238340a341919b40cdf06bd81b480d924bca1d16049e47dd04be4ad3a56db16f32b9f96ab48cda066f8182471c48c1603060499d19f60681068f834f81a8e0d6b06c7833cc1a2e0da706d7017040d7c86c0554b019b819cc094b43470366c0ce456e009cc07b293d8c183f42ea05de83e803eeab7a46b582d3a5da6ad3a56a42b6d95bb51d3c9c782b5fd6c3ab7286f5cadd087326b5f8e73894e11d6d0c1279160aa209962b6f86f5cadb23bca271a4c5e0800849e444301110280c34a9ad4434aead6c475b43048499d1af68d7e46bfa336819be067106a38369c1a6e3ecb02910df852eee847406338594812768aeb3b490400424f2237808e107d63c4ca4990840238dd1c7486d9036e037581bbe78c20800849e425e02b3c253888de02380df841d5e9df6524c842011c6e8e3a436c81b701bac0ddfacf3069c469d233680cdc0d7b036901b2097941a195d0c4a660ad20541053d029f8ad0656872b4815a310f82877459150f728e3f01cc91ceca4a41ce73ff6430486f5cf22c2e2c3c4c3dee1d3c8eaf43aca71e125243bad0f74b22a1f0d12e12b38959e47fec8eeb43dd22e2e8cdc3a791d5e9c78a3370b5b02d702d7816be0e8bac9f1c7e03993466c739c329daccc86be46bf219b819be0d2f06d3d1e48653a499cacb28ac702ae1596d0c300caf4c1fa3699237d467e140e9113a68305e0683581799a33a8d2a4695a33680cdc06d20364535b824f2329da7865637454b02a5c1d6c0f0a03e503e6da78a522b07cf21dd1097c054102e082b591a8e8d4a466d0337c1af61267a2b555beac6b5634ac1d5611ac61051e11cc11ebc08c958a61fb4d612428f01190473047af03d4a22a84b322879046baf7e04d0406e446e521b990db20db606dd81ba40de80714071b039581cbc06f6071301cb80e141179abab560e0f450a1607ed21ea5127c8654451f822a84730287b23d78a0d47bf010c35341013f00dc88dca437321b641b6c0dbb037481bd01c1c0714071b039581cbc06f6037f038980e1411792af1a2b5c0aac0aae02aa012b1196ebe58446382eac12ee891a1f3a995f8200a24f90ca8857657dcb00497c4484a62006826bc158c88274334019a68d141951ab948ad702b08157880248cb75f2c217400c74061c197d093e432a215d90aac0aae02aa012b1196ebe5845d58312c0c8819aa13f454ca2a8c955290a820eca078d14f141fb48fba2ac31565424ce55ac056b2352919be1ecca2b50551055301fc90b82394d14098a1b050e8515a466f833cc0d0c0d1706d394ac01ed4851e023208e600f8c8f7b42af154dea9441279194e8d7b46bf21b0119b40cdf067301a041a8e068606d3819c815ac9398a7cd049e42ac02b1caada862a0933a35ed1afc86c0466d0337c19cc0cee0340834a81a4e067204fb04e600a048a0744cb8227912b61ecc092d555603da2147808c8239823d79551c3d983ff468ad2337c0d0c0d27034b035181a940d6e06bb81b241b4e09f62a9414c607bd4170450f0515a466f81a181a8c0d7306d3946d0a61ad1d8a3a9113e24cf54980777b54e07b3c178525c284c00377237790de086d906db036ec0dc8070206fd0235d13ee3e292469051e269712e1426001bb91bbc86f0436c836d81b7606e40381037e811ae89f7091a213a50c9c17856de0d1b243722372918760c4a036c836d80c588bd7481a238f8185c0affa90704bc04bd812f815960acf02b482ed8a8f6550e478b348ac76f41001194e929c46852342d0d0c8d0e4687a33680cdc0cdf03388339819dc0d1f069501a700dac0cde069b01a501b5409f60657b53bd132c164c4280a18a8113c880a723f54ec0777a9ec43de548ac1dcc87725b782147808c806e446e5a1b997bf006d9036e036ec13ee07010725839580e50070a08bc817850ca88cbf065ba18e815560c9f42bb218f80abc0cca4647a30ec181c145aa7be5481a98f054172e95499425f015041f74049e6a5fae5d1128f52baa78a1fca0bc08ad648e9a351d0d488d4a46a5a26fc19b4066e066f819c41af60d2b034881b2a8e7c1001093cb974446f0237c080d4da2194e8caf43692369d19b40cdf068f834a81b1e0d7e2020952569a0c30fc137e408e0a250fda69158ef2857502bac861c329d0ac80ab702ae032bd307e86d246d3226fc19b4066e068f833c81a5e04f244f3a27ec6f9f467e18ee04da0bf5062a0314030580c1854002a3ca1d89a4563a7a080085e069e295195097805dc05dd04a711a148686466d0337c1ace0d7e0933a2bbc15e60eeb47dba2e2dbfbd5189a456544d0ef105e043ed03bbd0bcc8b8b0f13026181af68d7f5b5581ef119b40671049da29f80aa209961c7481a701a6e04742a05049e42f02329da4560eeb02f3235ed0d7c8d7e46bfa1b0119b4066e066f819c419cc068806950351c1a9c0d6706cb834581a5e06d603430369c1acc06722a0095008195ed42104a5a2a98173451ab056b22bec14fc09df06378141112b6591612d405d40665218f8a83086ee436c81c303b6346a208008401449f24b8438cc84ac456d0115011ac88ae023104ba512e689bb026f026f812160ee7440b229d9082851d90e0d1db14c8f055c307f048e025f015069fd417040d80b8de8fc753c529f003ee8093c85e04653a17991af68d7e43602336819be0ce603408351c0d0c0da7033904e60a5708aa60657a252d0ba8135a0f6637ffa3ce1c9f8200217810988098a04c5820381e2cd3a1291583b790a82238d54c7218a80c5053c9466d019e01a5c0a1f428822adc22f433b81a5405024553289985c39152c99ec10010bc086090840238dd1c748e3b436c81b701b7c06e406eb01bc80e180ddf039601b78a73684c404c50262c1e140f1651cc24b840a3c078069d0813c9471a0a7a076f23c1d17168f7e194e8d1f466d034b80da44b8c195f049e4653b4a741f74537d454b02a5c15340eb6025103e6d0ee8a39868ed012f80a82051e03d2258ed23a68f5f46a3a3529137e0cda066f846250cd8069104cb9621820021005093cd358446f0237c080c094703b1254901d3ca39868ed0dbc0097c0541056f83aa90eacd368295d8ec782e0946350d028d06466d0337c0cf00d7b036901b2408bc535b4563c7eb82f02329da0d700c61de484be02a094c1da6808b7f02e084b84a69cd34ba58312e128ed14c087a7c12790aa238e91c89a2adc0ab821744475812444816252e807618b2194ed15a466f81a181a4e0696034c01a801a8c0d4a06b7035dc1b4e531e6997ae5d036e0e44e194e84fa116ea1279194e85520657a252d2a4485d404b58e03d729a04781cc4b463574504e6213ec53180970947680f44b6f01e9f0ca742a8826587d96164c456b21405a61a0caf4da3819905ddc1279194ed1b405dda199012e42aee25c251da297ca2dfc1fb484015bee22b7c3d98d2fb057f0d8a4b8141150a2b27b32a2b48cdf067981a181a4e06980350035281aee0da7297501ef11e8cb6f0295d07ae8653b4b741e9e84fa1b7801e8936e00ad6424f2329d195e8aa7449fc8a08200a1279127c8ca7432a34ae86fb8d2c1456f814781eced2c4056b22a98195e894b465f825a8196e84ac422a0174011ac84b4423126cb8653b46d03dd22eee0802b7dc456f814781ece87b445c3d2a19cba14adca5622b5a093c8ca74553032bd129685d470231b70194f049e4653a2a98195e894b42ea024387530b2187313049e4653ae5d0709c8aa609bbb80f857f145650b2288a62e03048e05c585a74a336093a449da8f7c121604740c82949951d7607ca03ed21ee91f0cd1da1b7803d2d0f62855104cb0156409bc04f2468fa1a4519b40cdf06850352825382b5a0ce80d1f034e1474531ec2b2c159e05dc094e234291a168686466d019b819be0674068f81a701a9c0d67034f01ac81afc263d68e6d1c5820021279a3b407d00837a1478a4aa847020f1a1d650eac8eaf42a88156409bc47a16fc3524b03d4b49350aa23930056b21f190ab23daa0f70c02d0f5d0acb02ee04a711a148d0b43432343919b4066e066f819c41a3e0d2a034e035381ace069e066f034d80d6406942918348701e8eaedd43d12137a8e2c1ee172ea1ebaa3a88bbb492f92678200a2e2c130c51a968d42991c6d56408b422a01c31127488fa046b21b640852598a0aa2e47e09dc0548061301fd81fd651f1029002d9890e82af023e5827c91376520903e8147c90a340a360f450400424f2203c081008870222022281d2e51ea473721ce1146c06220288234b91a5e8699466d019b819cc0d8f035f01ac0a9bc3fbe8f1c2d6c0b5c51e528f5147a50a320a368fa14b5b1d0d07d025ad83c580fb5229296b63f7e2a4432be1f740f1a8f410732077981dd28ee43eea3d04231d34243bac1dbd229225c2dec64d8e209e156c667e0fec4db207f5d1d0825f1456924b82eeea39a13ca0fa1473a8082179aa3483fca080085e044ef0211809c2043442f3220ae299ce4d509e496f2052582928a33459161af68d7e43602336819be0ce6033d01a180ce46bce4db2b506271b049e602f0ca7828f011906fb4bdf80372227dd365488682f3423c81134df3a6b2a0b2748344842877d2e389a7443fbc1f75468608c49a4a1e340e8ba3330c3f04df851082660186050341518eb451e882f043b2a8c6417810d928cdf03488367c09e889e7464d2193117cc06002f5704be12554dd328a8a1708150c38db2086328e895024afb05af145b082145177479d3456919be0d7303648369ca2c6d1612731049e44a5a3ce9a2b48cdf03648369ca2c213980495a4d69d61c1a051a0c8684466d0337c19cc0d7b036901b268adc1279127e7b9e0cd88672466d033980d9c06c0913706d191370cde4fcf0401449f22359118e046202562209d173e54d69c344fe2423303b2c1f9cd14a42a10f3aa0851451d130c3bca71b6410c45ad816b81fb4c10c47f7128e895024afb079d340d01de48fbb03fc09c59a0b207c6689881ea5a13650ce1ed50401449f2178511540a3f1ada9386d4d043df811cc0a1ec0dc88dca46e5a1b990db20db6036e036ec0dc206f407030382c1cac0dbf037b01bf80dd8070a2880a1190118e0462027e012b1104e995f492cae725801a855604d782f380c38056e05230f8894b588e3a127c85e1432a34381094c400d42ab015b8a1e004fc028434038186e0cb745eba32fc17ed23320802d0eb0413a2c3c0919433e0bc28580047d0d5dc98a0883f45eba1740135e04ea12d616a3849f212b108028abe048b883c59170849a45d582ab80c3805084285213f11076082749f7013a442dc1279a0ba0f7b68320252d12d40ab7056b21540a17688ae20199417ca0d6506f6834a242c08284ff00935049e449f3429811ac86e446e52372d0db20db6036e01bb81bcc06ec0256223ec093484b4448582e5ca0de84b81777093e42f021785114c0454091a2db5c09588b0f06ef340046efc147823aa846423d78f7e0473006e446e521b9913ee06d906db036ec0ddc06f40380838181c160e4b072b036fc0e145082138b341643e3410050bc2865442af040d114548a2e440b822980b0004ea06258479c17ae8cb75abf940380b2485a925a5506b246a123310ba93c2e137e0c3fa0cb120a6466226f80c421257802d049e449f82a9815ac855c945908c702311234824f340110aa208f3502d049e677282b59a06e86ce46cf233680cdc066c067f01a681a760d7b0369036ac1a7e06c1127aa31fc332e0400424f21781129693910bce033294d2808164627817992d020634057d05f4864d219310c6940ca0ae4502f1de50c7f0320183f82323c4b8200215180932049807dd8a1ec204086e446e521b641b6c0dbf2808a1b390da08cda0338819b00d245018420a022980b00d66208028827421001188161e500b44ddab31864d29c5918d63dee0ca8865e032e0576820021b390da08cda0338819b00d2447760aa209960635c1fc86db01b700dc40e3a042da26ec13ae401645eba33680bd80d7b0369036ac272205e6534a24f58200a37590dd886d9036e01b601b963571104f0d1f4349233680ce20d7b036948aaa7eb904310a320a37203021d509956449e43ce21824435a3cda16b605ae05af83ce9146e0c1a02a1128e895024afb07f703b2c9e060fbb02f0b3e810ae8098602610130025c28eee43be03bbd45d806ee46ef28e6050f606d906db0576d0dc80712071513ea834388aff02c002f5d4d0886020231016b11676235e080285e1458702c3c238a8827491a02fa8257485aa11af0fce477933d340fe04f9a457f4ef98200b3e21102e4ef9447f93e459f1e0591678635ae9745215ca03e41785180c11c545f702fa86cec85726b6f4ef94d1c03d3d9f040591678613ae8200b3d790db206d806fb81c041c560e370413a27dc0b68042c042b021689ed6093646eba37691b6c0dbb038c01c381c8edbb608e80480023f01ef1132c0551056b21560432613ee47b3a32fc9c073bee080285e14372037580e1821b946030d9f50ae40544046d2de0c1f14885613423380c118c3d9e0802849e449f217859df28afe0d1c13c340b229b2b458702c3c9e3e0827436c236dd1b74a87b436c81b701b7605720372037581c5e13fb46ef838b812768bcf05f5816d008e80480023f02ded09588b9704b50231c129688d64224012c9154c05521e8d05e14453023fc9e2611c545f70d5fd6cec8dbf42b9036d81b9440820bc2862605e78653d184eb5800e3147af42b9468584b9a1a291a2c8cda03370363c0d9c06be913706884344a33680cdc0d7b036901b201b3d226e194ea199195f07f807dd83bc90fe48fda677182b599dca07c642a213ba90a3c0f6a42ae02ade51645f7d118e0462091a0be40c0dc2ad80ab528b2080285e142a813a99102e0580045313b2d161c4eb4675f015c80a8c4e3d51cc042651ef6883b047d02f5d0aa21b0605f5014283d4c9a883438b5ab43d4a1c310e1c857202a881b641b760f7b436c01bb8f08c17859d688572049708e602040909945eba3729238cd5fe093cceaa07bda15440aa407a944a5a28fc372e896a5f21102c447f01368238b022e0802849e672db3a4d161e0827436c2a1ed0db20572051f837580f52893b42a882a981ef6894b44b5175e8200a12799cdc4e81428f028fc1ed487a942a882a989c060f7b44a5a1f1912d4048c0413a5d78977410050bc28baf1c092a1ec20408827437221188122c122d436c82fd80c040714071b1235016b4b6d849eb040142b901518125c47af143d840811ef685914413a1b910aa20916036c81ea50e280e36262821672029410050bc2ce410413a2c3c08c44e45436c81b841c6e4e4a42b90e0498f5e48b502c8a17d85ebc24e91bb48dbb038713890593c1b901bac102042b9093a836c2a1ed0db2057223d3040142f0a24d91bac8dd74376237690db20db6036e036ec0db00e3706df8372c0e1c10204aeda15c89c488b0e058782f5d104e88a66aff040142f0a16450bec058005eba209d180e046224630a3f72f50b7f02e003b2c1f764e0e45af138489c203cda146e0c1a83e738db208537d0a704a28dc80c08f3657678770a6eba2d6c0b5c0fee07e73380932ece3a6016c2bf89bac8fda4200a17851e748ef243fc01508130c4def1123b1ebc50f6102042c8a3729180c0b0f5ee9040142f0a2b7c0ae4051e23428a25890868f6a42c8a3ded180c0b0f1c74847150f8c8bee1b3b0209d0db086d906eb024ed897c24ea8215071615fc0ef24d1c07a9825e012f80ad2056a094e336a91a1486864687a2dfc0b800bba066d0337c19cc2df506c7835f81b5415df25f304a405f0414e0461d912b89b6e2f551de50eda03aa23a7d0ec89a871d5704ee0765cda3a24f44a685af12e80893cdb526da8ca3a8f35056902b512bec94e4269c0aa80a5e4b1609f3a621a14640a340a36028e015a8159c05682682a2d6c0b5c0c56268d935ec0f480f4e47ada39b81dfc07ac07ab83d680f540eaa07a583d3d4716486d54ab11ebc90e82936143d8576d151e0f4645bf81dc59a7028bf0f510fce669f135b41edc0f67667d92285471647af243a0a4d850f611d74547c8dea6af21fe099f24cfb2450a8e2c5c348fda48eaa1b911b9686d9036e038dc1be7236e4cba07f8267c933ec9142a38b1ada815b015160a8726a801fb11ddecd300fe305e145d78119023aa86e446e5a1b640db806d8071b837cc0e324d2242e30114821328b274583174f82f0a19510c280c2a061584b807ef411e018d647fd08ec232691254c7f14535485987ef83e290f788e8603b103f6c0fb40f9b078b11ff408f0485948ec229a8495410050bc2882759072272c1894166a13df040142f0a19510af40af703d321ec91f6c87d94232022a8949888d74372237290db20db603770389825c205a0465dc4d187f783eec1f9cccfa63ce83da90f528ef243fc03fba67cc2b9a15cd334c7f942a3c130c4cb46152933b5219aa7e2458f838ed13d60dbe080a434a8e38859590df08df2436c836d80db006e10380836fc6a528b1b02c61337909a842ea0802882744e58118410b691464235257d8220c8916028a15f487dd1332d0f1c10b2435d233681af610bd98890e8b076513298997e8f2607d501df19956449e58f601fd10c12b86a0fa04cb543c883bd99956449e454783f9d0c1205c48ce10f1a9961113608718595921ea58a69956449e43048b7e896bf3272093cc27843050305c813642f6091c07d0264d83c689900449e43048b7e81fdc07f82620c7cc8573015b015bc0a8b054393205080085e044c5013180808080e0783a8a2499068cda033a01a040d74086a05df290404db6c54d53830d0a069d96caa63b309e1217a8d7b46bf2742d19b40cdf035d01a181b4e79aa893c860a060b818a4217a944665d08ab151af68d7e4e85a2e5c19b40cdf02e901a040d18069c06b581a182dee0f7b47b529fbd0f52893e48eba1b910db206ee262a014b1989695380b9d049e423a02578517c093e44550475d0dc897a01b95052602e7224a912b4090b41e30fd742e10eeea143449e87e723fbe620416ca436c10011fe48feb260e130ac985a4c33420401d3098528b5b02d712db0743410010fa04c1a420503b5c984922921cce075098350e7e03af4c1a874581f4098348ed723d0229dc151e0a8b074f23abd097c05c223fec3ff83a501da4080085e043e812f950978097b025f025f8159e0569094e2342919b40cee067d834a81ace4bfa45ad816b8177405dc25fe22bbc15e6080a25d7216e116e48c6b11ed0fee25f6cafba5fb23ee81fdc4bed5beb4bef457701f841f8c07da4775a16ca5aec3fb897a28f0f079303b7939500efe45478148213bc42f5a7ed2dd497ae8f1a07dd92f741f744baf16fd476482e103bc9151e0fee07dd01fe23d052e781e340b2e07dd12f1c6ab40fbb25d90ef2a252ac33481cc93b50e12a1598177ec0fa177d0609085eb15741afc8cdf03430369c97702e00453b83eec9760877c43f83210c3fa42dfc1f760fee1ab01153d151f1e82151e07f807f747a0a5d0b6d4857701f841f8c07da4775a3edd151e05c423428b82547e2c5150260c04687dd042f524bf1e6a0b804b7b603f217300d748d76466d019b81af60cef06ad81ad0971c8a86078d03eea51d52e281e352e2e0c42abee217ad61e0800849e42f022bbc15e40af30405058fd0b708b7242cd2186418d6095b2036844e87dd03c68093c8ca76132b16e485ec2d6c0b5c0b5e05af92d8915dc07e107e301f694716052023d78a4d850f648742436a576d15cc0a8f96950fee25ad12d79151e3bca1f77255247160a8f0290486d824701708150c4b49478783c981e2ca38b0290121b58f5e4874149b0a1ec15cc15db646e90c3824f322cc94744a3f254092bec9670893f259f1291095822b5a0ba84ad76578ae03d19b40c7f8a23049e42f02329d1296cb166578a2ad818fe0ad642a9012c4154c4862640822eed19b40cc6033c0346c1a4c0d2e06bd920f109f410bd14822243c91400d9f44e3a337c0bc406c9246d062c824f21781194ecaf14657a1b491b4c8da7466d019b819be0d8f0367035c80d8c0d7e23d52a411217a064002f322ea817be0bbb4316212c43472311a1a1486864687a336819be0ce606c781b381afc0daa9137049e4653b2b510c140c17085ea60fd1af686be46bf233680cdc0cdf0340833fc0d0c4ad704a5b2b690cc80661056b2154a43141001093cca6b1777049e449f81751bffc127994fc0ad66558224fc958285d405ddae03d6ffec51a466f833680d6c8d7e06cf81b480cdc06c89137049e42f02329d195ec4f903692369d17768cda066f825b80d02380c63d5224a90bc40a4f8691049e4653b2a8d0aa4094b46852342d19b4066e03670dffd1ae42ae70c990ca7654c032bd0da48da6466d019b81ad60d72228d02ea85ddc329d95228cda06b5921898a34066117770400424f2329d19fc0d0a04a5a12b809620bbb433089c750da28ce60342024a994d0125a1a8e8d4a651b8d4b820021279194e8ac725221299d0cc8066205dda9c750d9c8d9f4368a336819be0ce6067f0e03d0d081ea944af024a90844122a093c8ca74657a1b491b4c8da746d5233680cdc0cdf067301a040d1806ce06cd91ea91a1e064c44a5b293d18d408eb243590fa10ccc1781869085e2190d040142f0a15e815ee07a644550db89270e2cfe093c893f055d025c889f22eee92424949250992851944728c20d748d77435e2336819be067106bd81b481b3e06ca91370ca76516326910cc51fb6093c8ca74657a36991b54866e0673035c81a1f2236093c8ca7455d025c8096c0caf43692369d19b40cdf034081ae88f54892a45b78bbba139ca038200231ac8ffa04780f27a3269125486ce46cf2108819b4066e043521a681a7404164ffb0401424f217810bc28ca76491926cc195ec8cc4369236991b4e8daa42f1033680cdc0cdf067301a040d100d4706a70359c1b1e06ce0697835c819bc06b2068782b590c989b4345b3818f80c0005fe2494818b1185c48da428012240274a052004a5b26dd0ba405d905b9223bc10d4842024e0a2bd815ee0fb643d92119016ae8714471521b641b6c06e406ef29638200b22451edc87f047bfa1f2190e8287b04e50467827b42eed7c4a8b970485c955824f21781194ec98a24d2233680d9c0c9a4326218d00cc20c7e05dda179917344e5e093c85e04653a19b01a1406b104a5a2e6817768661066309c751b3c8d9f4368a19b819be0ce606a781ad00d9206842498218b1368685f092530400424f21781127e05d405dda2e5c92e28cda0345035ec1b56269402f3218d01934c7da4368b249c19cc068404952108810d4882e904f049e42f02329d0d020d3e06a38363c0d9c0ad6464d21931154e863405b7818f818fc066002f3224a90c5886be4485825ac185c04fe0337034bc2a44495303fc48918200a17850af40af703d923e1d167c855e04e505954389412790c50060a060b842f5307e8d7b435f235f91afec7e3466d019b819be067106a70359c1a2c06d60343035989252493004a5a2aea49742e6808ec4d4a0ba80cca64938192416ce16ea0800882e15f704004477824786afc21aa15160a870f7148ff020021279194ec818244509c750d9c8d9e4368a33680cdc0ce60336034280d340d3b035881b480d6806840290832bd3686c8ba455b02d9c108c16a4043531e9c1296882e05cd0b728653a1828217a8d7b435f235f91afe8cda03370337c0ce206810367033c80d1c0d2f034f0349c1b4e0d37247001484195ec818055b120412d48483922420271d09f5228218d64818192f15db46e5a1b700e32a3060c349a7d4362231f80cdc0d9e0c9905e043692369d19b40cdf0367035f884a2326a194e8caf4c1fb09f8369415a425388d0a43432343d19b40cdf06730363c0d9c0d7e06d501e240fb1226e156c0c7f23b70654465bae490b8d41785180f22a60ce88ceb433b2336819be067106bd81b480d9206d091370c0610b70a7f02a8811e08fd6125a8f408b5b02d7489191c5c7d08200218842a44aafb4425045e82f02329d520890bd064d232bd18fc066002f322f7c31648e2e43bc127991188ab70ccfc7e4856b213f850fc329d910c8c7f0320485d8653b14500c9886ce46cfa336819be06d20657a2ad815ac855209c88e03d08f121660a40087f24368fda837c237cd0db206dc036c01bb81b9716c20802c7c00bc3040043692369d43328cda066f826780d020cde29170d97036701931192e8c170c710caf4c1fa369d18d520460800849e463591ff4192ec7aa4495212590d9c8d9e466f81088121c0cda033701a189006894b434d034e8082c05528bb105c48d0d05e1458702c3c17aec7f3092a8e37834d034ec0a4229be093c864c54822305c0c500d7b435f235f9307e8cda03370337c1a8e06d6034302b5919948aa64fd7040042f021b391b3c8cda0337019b00d620d7b035a0205916ce05e64477818d02dd4329d18fe06400657a60fd1b4e8634066fc7aaa403233680d9c2904435f235fd0cdc0671034f034de40241a681a76052114dd0400440b219b119b40674034096d38340a1a1119b40ce606bd81b480da210bd138e31250326410058fde17860d9ca2171b3d0580057f914e866d01b3938ec329d0d028d06466d0337c0da40d4a45bb23f317770d7b46bf21b0119b40cdf067301a040d0c06723687271c63d521b390da28cdf066d033980d0c066c03421b438200a178510fe47c023e10f4f8e3b24b850ddc8ddf436c81b700df00db7071d16b58ace85660a904a4d850f623d923dca27c90b000aff2377040142f0aa4d850f623d904f9b1ebc0b248b0e0587943e870da8bb10db804c206e5b78386bf0367c217a9c720800849e43360342871ee205a17ce2bee221e14da471e45440597479582e10ff28763a170474f442f5182e060a06bf24002031c3b288d5c355a23b1a2d1c8ec88b7f0f6711d6c0a400ef263c40578532ed1a148ef007a963c182bf8593417858ef886d906eb01be06cfa8c0f13e506d8071b8d461207e4dbe080285e142ba05a750ddc8dde46efa9f186ae086d906db01b700df00def06db838e82d6a09f2442d0303c4edcd6f625351d598e80087f23adab4cd84f2867452d98ceb849f307316dc684a604ad41baa25322dfc1de4844023a401ea51fb48a3e02d801651164e8aff058702c3ca40c1c311c3c86d906df01b601c6e0df61a8c87a98d952d3a8253213e209a4010b88dec8648237b91cd54e2c3bca1de4c7174956a363d0d908d96466d019b819cc06780695833e88e48c72542a011c0e338d19edb9d519c90e18870e436c836ec0db006ee06ed05a7447be1d6807c5adf6c7bd51c388ce487b44386238790db20dbe036c038de36dd19c52d3a86ee46efa1b640db806f80386036dc1c7416b58a9d05740b4ea13040ddc8ddf436c81b700df0070c06db838e850fac3320b81099a093cc6ce45b5076c41de4c6e945cd0252d1fe49e260f08075f175a91b560bbc8bbf636e24ab51b1e86c8466d019b80d120ff24f08075f18b964e468db499761bec5ad63c4c1e100ebe215448da60fda634807c68b3fa2ad80ab445d44479c6aaa36111afd8d1007ec47f5319bd3c4c1e10234803e2d2cfe85598d81279d4def2718a35e01de11df4c54b8aa3049e634411a0c0fd88fea6337a78983c200551234802b591f16855a2351094ba2dda12380880466d8cf90897025921a210d128cda0337019e019ecc2f2093c8ca7449f8225c8d2c8cda033d0351c6178967f467922ad8af1419e027fcb0bc455b019f122f859fe6186175c12d3024e922f2048c233fa2b6a2874dfcc0fe29b2b4386269417bb519bd0f68853c21428f8b93e3027c9139e9f724e2d14720800849e449f82a98112e30bc456b223390a19146656441fb25eed1542130cdf9a1ef49e261fd50ca762edb19388cb68ba6232e87895195ec54d43692369d19b40cdf06b38361c1b1f175a217a85c0389b460b02ef22ef9173405c0230d233682b4086220a1c10a942d3a15e18b03049e4653b17783c4a855123019182c0bbc8bbe45cd016d816dc461a466d01a701b1e463004a5a1a191a1eb7f0066f833981a6c0daa0291032bd0a54862002b221488200217818b688da646d3a1b510cdc0cdf03388357819bc0d3606bf01ab08bb08b2a04cf826782c10881645fb822dca0c41279194e8d0a035401aa80da40dab0aa4a252d16540caf44b7822dc6ffa9caf0b0d05e0435d25a1519b40c4e05ed01aa8165450ba174c040042f02329d8a9a8caf447981b491b4c8da7436a233680cdc0cdf033881a201ace0d8f06af033780d640d7e03560df398b5a05e645950226817ec0bf7040b250610840045c029002618233716060b8013b52105c5afa2e922dfc0b8116f214aeb0b70a5906b206bf45d0824f25c844a5d173c389b16fa8b5a71f28b9ac5c01b4f45c949dac5bd84798225dbe741279194e8bbe45dfa2e68195e85d404a5a1a1919be0d7e085e876c4130d14828abcc5ab1de50d7e4e26a742d19be13b5840b0ca74657a18801574852225c2df72194e9416177d0b9a0479c5a58dfa817043d1813b622b3916862d1417810bdc0bdb2c8b2a968b3d10bd4e26a4ed56e0c127910fe052022bf3082c274486ba46bb233680cdc0d0a069301a680d5406ae06bd836ac0d120d2b069d0252d16540ba70e89027d88afe42a509709160039543dbe55e01ea6398474168af40bbf626fab29d6ec412790d748cda0685034b81af606d206d58252d093c8fda626fa8f64156e09f24e3527138137604b80a25049e4653ad42865de138509e902ef9558a9b353d7716078ab905c28ab1451c45bf83bc946468a86085ea305c0c1414464e85a9ff15f8c6cac777c6cac7ed4b8683bc46cac7b3c1279273c329e0e18870e436c836ec1cac072908bcb814824f212f012f4097b025f015a410fe453247650252d0d0c8cdf06bf042f41de49db1029037e6831b052c8765012791296c0610a70234291a1e9299066d033980a400d8f06d505014389c451b628f8719439a47442811a196a45bf8e0343f9509dc3b8c682024f509f093143be91db604be6ab5047e47e30d4746a52336819be0d7b06cfa90482d81141d161c0c8a04e782c9d24a85a8e0802920f13ee2209d0ddc858024ab073643a7239991d1489860290010f863984012194e85ce4657a5e346b5d13cd118c66ea0802893e4230823180958c4eb426a04582263cc8244ba48a270513013d91be69c46436e033580e1266ce0802c4d90bc30fda47f921fd80ff00fee225d8f6a84c70263c09900790077fa1e051e2e846471e3065443f001f881f8e07b247db312b96fb48c4b0d0086e48200a59592cd28c1e0308838ed55d08dbe04e59d98823f36d786c7b12e18154a4d847b2287b5f7516d9253904be094e23a7d1a1e85490673036a8389c14056405040142f0a2bd815ee07a643d923ed9147507e26ab5128e6ab4342a685732291a15a1dd81dbe0e9f68250519028d028d8146e051c02b502b28159c056822488fce82f02329d18d4a4e2194ec48046bda35f919b40cdf035d01b381b4e10b205df219310cc309fe0800890f0495a211829b50a7c87a086ce46cf2367d0da28cda03370337c19cc066c068d834ec0d7006d20677834681a740d5b035b01b101aee06c9034202efd177c8b97223183c6e22e410b83d9a887e0c02021fc1e5e0e6b523d0f3a621801f440fa00fbb03d4a1fe0888a430202f0a19512af20ecb2226109dd0c28be7a127c865445cb03f990fdc85b2057f36e2856d815c01ed49579076581d180ca8c43c465b42b8849f21951857288aa05cb03f990fdc8b66057f02cfd08c8199811af0ae6057382b78151e0a8b054390ffc0fa243e721fd01fe01ed485e06208110550bc40e8b0a7a855e41ef6849e42f0217392a16095e062ba17c429643a2c29ea13fe4653a3318868c1781194e8c670657a32fc198c0ba6062ba30b817be061a4a7aa3a3c0e940e86613aa9afc8eac1001093c88de046f824a874f41001093c85e04653a15300e780eb607b921f050ee88a6e4537a243c102c89c74477017880a5096f7092d049e42f02329d0cc243d2127aa15300e7804a204a503dc90a5285ce53f9213400be20be7022702ea918ae85a4166d0ca761898caf849f217810ca8864c464d218f818ce43aa42a702a781e1c0f9707d381f580f3087b047a5221fc87728a8b054383dcd5bfa1f0a0bc0c38e07b9a31a80bcc864003e12272814e68e0b438321b641b6c06f8038e42288200a1785871e898e04c7813201cd40ea603c803bfd0efc8781443f90e5009ec86f846f921b641b6c3943437f015592e94178115160a8707832b7f43c243b2e1c2c7961134e0e07438221b641b6c0e3706f90433492c43ce90fec05e1432a30d4118cc074c074d03b5c1f540f5a47b7221fc86d80f7f45458269c0aa80a5f4703a1c110db20db6037703728a8ec1781194e8c6a02f3231f80bfc06400657a1f210da48a8702af0272814e68cda0705a1c191b0e0d8f036c836d818ae86e406ef01869293612e108ea87f087dd90bac8604431621a2021fe1a4c1b79bd8d09dc3d4c329d0c708caf4bc68d978200a17850ca88614030b01d280ed20fa607aba3f9d0f6c887f2196a269c0aa822710507237ed0dfc86d906db01b601be4434e0bc08ca747bf231a80bcc8c7e02ff01900195e8f8f43692157813940cda0b51a361c1b1e06d9062ba1b900c34949b08ea8fde854582a1c862085e047b92b7f43e0d0c2d0bc085fe02f3231a87bdc1781860605e6463502f7c0f708c57463f948d832007c68200a24f911160446044703a581cde8e72443f811a90dc88dca436c836d80e020e37037f043342bf4856c056f028a913d4141a0802893e42f02329d15b60570057310ae9111604460447039ec1d2c0e6f4739221fc858842ca4523831a80bcc8c7e0320032bd1cee86d244e5033682d468d8f036c8315d1bf69b223c36873a4866a269c1c6e98c60a0d05e0461d817f8145c85e64381231a81b6c1e1b438e10cda15c42a7945e92e182f0a19511854061607aba1ed910fe12e14377237792b1886d906db037ec0e04100944f58a2b843f84b850ddc8ddf545e81b640db828b40f450b8e03a403b3c1e3e07d207df83fcc1fee07aa479da42c910fe0d77466f8367c0c988c9a61458a2f425c309de0bc08a8b054381ef95bfa3e3a1fd70a12618658ae84f0856a074581f401d9507ee0fa032be19b40634329b0400420b020a8280c506c20041f4213b48e3caf043b2a133419511caeacba0bc08ca7435d235dd19b40cdf06bd81b481b560d9f064d218d0523907fa1d1605e04653ac0a884a0c047603f22b280ad006ba46bbaa47019b40cdf0e8581b481b560d9f0657a32694d2806340bcd4246435d235d91aeea6e6466d019b819be056806bdc22285dfa2ef91734421649c8a369d19b40cdf06c381b381afc421f062da18b98218af601b83a30ec61668a77029f027e8255a273243a303f3908800f1b03e883eee113c4334b15c3fb80ff00f6a43e3228ed3d841b480d880d9f840705e0451b015a01934a904431a017990c3405fe18af0ca74657a1984198c0c5b42b401931523806ce45dfa3369bf8c1b491b548cda067301ae81a1edf9e0d0c0da76fc10ca75482232690c682aed195f05e6534a0caf8d358c9a84bd025ec0ad3023608c805b11c6eb97a8757a1545bf0d07bd091d0762127c8eca83a141cc4765355a8217021fc3db03a9e0d028d06466d0337c1af606d20364b4fd823701d441d6e075e076701da41dae0edb43b023aa97fb01d8a83a6893e43988253c6b0cdbea1d94093e5ac30dbe9129c0fbb078dbfff8777239981d3c0e9f076f81dd86b0cdf62093c8f3a42a1104e0836641be4250c1b4824f306e54d8c84a082d704c16f4741561ac3105a16df4895a0aa041248653b05e40c5c8c5b466310608831e41561ac3105a16df4895a024f21781194e8caf6088a4e451b4c8daa42f102f7c0be20cda0337033981a3e06ce03630366c1a1e407f4a9ca252d09bc0ba7188d05e04653a1860195eb5854369217f817fc0cda1abb0365c0d9c0638192d0400424f22018101604a4209b233680ce8043443250d8f4365233680ce206b803690352c1d16049e60b6a251c127e4e46194e941682c3358604ad0dbe81ddc8e66074f83ba80ef40edf03bb40498653a2ea90cc80ad642a81053082ac13915ac3025686df43bca08dc073103a883adc0ebc0ece0763a1d811d3ca58a1d550aa602a884e451d5e846e039881d441d6e075e076701da41dae0ec743b023a790ec4854604c3016c810fca25a8254c134824b06b803692fcf824f212908124867a467d2336819cc06b806cb0502d1c641279824a84a1204924e4e09243b2a08e41781194e862e462da55094d8c0cda208cc111936ca64906a284e360da40bdf0657a329d198e06600d072497864b418694b209a7d436221879af0d033c82128c1a1e7540e3207321598150c054202a0039ac1d4e077060238c8a5276a0bbf45df2709519b40d7b036904a410d9086c943370337c1a5606cc06cf812790bc08ca74657aafd90cc204b003252df7831c417813708a253194f05e0485923ced0d748d7646bba1af10a840cda03370337c0ce20d7b03660367c0d940c9a43172316d17be43260bc0c0a3205f242c91e768d77435e2150819be067106cf81b280c988c9a462da17f80c68a006093c8ca757e3102d9128e0ea753730150a057c1279194e8f3a42a10bea1094826e605df26594195e86d246d3233680cdc0d8f0cb5235c818b6b6f93ea5049e460d0577d182e060a073583cec1d4e0d7b46bf2742d19b40cdf035d01a18177e8b9a4fd90400424f22218110e233a6f9e279e093c994912970401449da4f591bac8dda42c001b641b7606d803870209d161e2c9e0a8489960b8005cc177f05c417bb024ed27ac8b2746eb21b640db00e370200a17850b0405810413a16205ebc1730177e8d764337019f81ab606b402cd22dc9089823da177ea7f1177d405b25390a36051b8f2a85cd032bd1574252e1a1486864687a336819be0ce606c7835f81b54e5e60802865445d78209d6baa8462058782d5d199e2eba4dbe8b7f6fa10b5e6da905c417bb024ed5c1290d01bad04cc030c013c90c588a170a05138d4db505e0461f81438143405e642660140923d013ca08c408c72ebd0caf42f3218840c3018b2093c8ca742ac8137872ea4016466d034b80d340d3b03690e4dd0a4239354348a337c1a940ad645530252d195e896b03108512868f8351c1b1e397609e5093e42562e4910ac0061c2ef7065442ab015d90abc0abf027e032dd0c38496614cc3ffc45af0d5686b0c3ffe1bec0fce85bf8bf18def4ffd41f9cbff842d70fda9aad0d61837aedf42168eff5a080285e1446d21b911b9686d9036e037b81bee0701071b8392c1cac0e1b0394027dc14548a2e4840045e4789689d6042d0312c17ae8c8f02c9217e064fc21f817169a3a0bc2865442d88fda10c6006310319017a41facbdf81fbda27e811543f9203be2fb3c5eb68b8b0dcba430d46bc8dca46e5a1b641b6c06dc038081bd80dfc06ec03940be20127486504485815b80ae205064285213f1185c0a1602320fe551876062c46c7a1b250d948cda066f819c40cf00d0a034501a441a96263d590c0fe65156c5236093c8ad642a90d5e04a5c1005145e88573103049e5aad2f1a47b22896a049f81568121c3f24049f2430d4d040dca4256236d80aac06fe038c0f6dc4ba4bd94426501705d1943d6913ee09961c748fa851edc855802320f8110dc886d90380828a9137604f249428347d19b406d27d973ee75aad2f1a47e5a3f4f07a72f414132c05511c748ee3929d60f6644ad023ac7c08bd14437224e610db2066c48832336813760d1f09e53f430861a991d77e6939843362337919b40cdf06a38369c7d961ea6085c16cd531eaefcc0dbc8d1f4348a1a491b7c0cda066f819c41c76066c0369035281a0e10801f6585a4c7b22935a0f51049e44550f64512d4093f02ad024387e22bf1e421705b354c7abb40436c222b9e26c24f9473010c35ada89a0821000dca4256236d80aac06f6037f0f6ddf11424f97dfe842e0861a9a080dc88dca4373212b10db20db606dd815581bee0e5606f301bd80dfcfbaa4c7abb404348a22b819be191252cc835280dc88dca437322b590db20db606dd815400ddc0df7072b037980dec072e0385045e5f39cfb21085c263d468fa1a4519b40cdf0369035287d963eca5f6783bb93c92886f043b01b611b6e86d9036e01b901bd60dfb037e28ae8b66a21f80db091707c3b37e9194f0771443f0f4e91cc0430d50f606e446e52372d0dcc86d906db01b701b7606e9037701bd01bdc0df7038081c501c6c0e56072f01ba01bcc06f6037f038980e5c06ec070d81c2822f23e8604fb8fa7c0aec85581f5081dc550c63d3a0aa239302cff05e1456b8fa61210026405bf10f8b43b8c10050ca88eee47a72e3a41ecc94eb1e25a28b94326881706258215c196e893a424d22abc1714242a127c865444550f9601ddcbe73456b82ab80aac0cb742562231c1756176b1f3a8657d18966206188e0c87642d0ca7432a215d95f7284ca1f32013f01ecc8508426f0187009e48cb7468fa32fca1941005127c865442b00158409588cb742e801870197c84b446392f61849f21951175e108017c02df887c8e04ac42ab015d95f72be224505813f108c8051402b0b21e82f0a1951118e3e38456b82ab8196e8bab04bba246d161e059245ad22bfc188e2f5e0aecbe2242b004fc82b902b9c0ad80ade054702a280a923e021de538e903b92544078968a2e4587831282ea0164a19e40d16190c09738200a17850a108506461bba26859703bb916cc3e0c03b8a475d6b0c8872021e05b350b5c06d84777a1b647bf00deb06fda8ae9c7481dc97c080eef42d70dbe56b0c29b66def10205c7ca8a49aad22d6c0b5c0b5e07f70f3e91fb4bd8343e32f7c87bdc37dd0df886d9036e01b901b6ef7a278d23ddf04fba37dd0df886d9036e01b901b6e3de70b66902083d32ecd1132c38e91dc72475511d6042e79c30401424f217857b22896a049f81568121c3db742bd02bdc1f8e081e02f5022a87b92046c446daa290115c042e1eab87b2849f219510dc88dca436c836d80ddc0df7072b03898095884fc459fa11900ba0188146258cb78439268484550f6c820409e5913da96cd849f21b911b9486d906db01bb81bee07180256213f1142c3d9d49cc2336d19bc866e066f833c81a2c0da7190c3d6382f0a19517aac863003190f6510b82394d131e3a3283fa28d64170ee3ea093c894b4475815487b083d1444cd0266c243209e748e9a347d156c50767788329e093c8ca747eb03ddd0f8887d91e348f41511543d61421704e612040866c466da33790dc88cda03370337c0db20d470679034581b4e0df7027e2285864303d6304a5a1549ddec329d2632ea62093cbd3044ad0252d0ab4090e1eab011b1115c14eb5da039998372237290db20db606fb838dc1cac06fe027e228587a7604f4468fa1a450d24bb40466d0337c0ce20678069d835281a0e08be456b2249d09c07aaa0bc2865442650266c0a148c37030e02f5d196e8bf6065f983f824f224f90bc286545cb88f4250dc886d90377037dc1c6e0e560256213f112d4094b4475815487a2884ca0285230dc0c380bd7465ba312817560c8734a704f4434821a450d24866e066f819c41a740d4a068388588294424f908d89e590463910b84fba3d391bee89961c748ee390db208eb03720f385085c408277523cbd07eb03f2d1eee87c443ec8f3701e9c89961c748ee391ecc88eb1e70a10b827309020433621b9119b406d9068f8e50d13768e36080084f45c7b2347d78641a4a080285e144fd022a872eeb971028422fbc0c383ccc441b8964d09b88462037b29afcc89424f90ca89020534101b91095886d904b50231c0e020e561e30832dd1ecc8c4b145d3c4244fd03f690bc2bcb55e4983dfc1eecf2ca0bc28f8703e4022a872eeb9710284230b817de3ca74439010f0752c38ea4d09093e42f0a8bb04d0423981328ae5e90958908005eba2dfc0dc888c705870a02d0db20592461d81c50167416b2080285e15e2a88bb078d23c8942bd02bd80b22864e0b25049e449f29a080958896a04638252d11b488eb02a901b910db206d8071b8ef2916fe3c6f49cc221980cd88cda067701a20113e04b245cd14ec824b2e5dd1a0e84ca033881a4827a434290d0c8cda066f8347c19bc162149cc263c824f21378709c855204a5a6dcd0d0c8cda066f8347c19bc139813cf04014439010f0789426844413a231c0db086d9037219129dfaa193849f217850bd03977426e2ea581bd6b96e322504005df8a10b810e4043c1e15a1e991eec8f875cd3ae3a4771c8d1f43492e3d911d60cda0338822680cd80d07040b2243c493c1005093ca6844413a25a80db086da436c836d80dc80def03810eff5734e8d1f434821a450d248cda03370337c0ce20d0a0344834e81a940d0704a5a7aa4154c0ad65e0281ef11f1489960475814a10a68249e118e3bf6023621120096488eb03dc2e1383d743d1d1e9e88c71dfb01e8909bc25e013cf2a9c4517231284ed42dfc73521ea6080285e15dde2ef950af40af607db21e991eeca2ec02a88ef1c2c8cef7477be3bc95dc703d68773a3d3e16fe39be0f5307a945530e138778e3bd003f803d9d4c8e08db446d22298118c04614d0922ec1de621b640dc840820db00e3703fc264087bf8ee743de4329d16fe39a949cc219b119bc8cda066f8351c1b4e37e815ad0f8703e401ee11f148f47517608e6050f60996084009901267a0b7f07c5ae53472e8238d47af226edcb4c24f9094c095a1d1e8ebe47636bb311dba0ee701f0e07c807c52991c8104115011b686e446e5a1b640db806d8071b8386c771ebb8e03d303d6932043dd9dbac10010aa209961c748edfc734eb8f6468fa1a4176808cda0337019e019de1141117d13984433019b119bc8cda066f833b81a540d27044f126887bfa6408217021c808a83b6707db03e291e9e96cd5cd3a1b61768086d90457268b824f2ed481f0e07b847a3a5b350aa239a7436c2347d0d2286d9066d0337c0dc80d0a06a50a29012968ad6455b8f5e82f0aed1d0dc886d9036c037b80e0216cd42f50ecd113b4e3ee08d8a8a404570ed00734e09e7426f07a2824f2347d0d248cda0338834280d140d0704a5aea61121c05da125707a647bb2e3a43d9410050bc288a712e92e7251bf68700421701b641b7c06d8071385b350af40af707db22cfd73240b9f04f3a1f713d98e5361fac0fcb47bba1f110fb204541d86a137871d20f4e4db9ae72519b4042e320505e1432a23d9929d628a44372237290db20db60380838dc1cac072e05172312818960bd7465ba31c80ba0931a080284ca1d698ebd074103d3a75d0378342f0a37291b968db6036e01bd81c3609b7430802fcc2ca41005093c842e041b813d1136c8d1f4348a37ad19b40cdf036c834281a9406d804a5a5b350f4c8f7647c3a1568b3fc1279114e3a7a5d540eb09085c04f4468fa1a49729a0cda0338834281a0e094b4495a25b9c08c10050bc288db4372237291b9686d906db01b701c6e06f6037f01c601c36125945f7813711036083b041f0165121008f7f4ca781f2174641fd20bb43a8d4200a1279085c0837027a2347d19b40d0a03450252d752c046c445701f190ab4090e12e705e14372237290db20db6036c01bd82d9a85e809b9040142f0a236d0dc88dca46e5a1b641b6c06dc071b81bd80dfc0e1b092ca2fbc09b8881b041f0dea02ca417851fac0fcb47bba1f110fb23a5942e081f99173e3a65046da37291b6c0de6037b01bf809689259424102fbc26e410050bc2883712c9a11883224a59906e5249651b6c0bef037b04dc820021005746407e645cf8e919085c0837027a2964d1a3e86924210033680ce2066c06838205911dc125a11b68dca46db037980dec3813425a217485f10e36a16fe064e1cfa21328741607a944538e8a41eee87c453cba1279729a04780b10aa0f00cd8894b466d02438a594e89c7ed452cc3364e88d3cbc137117ae883e503f040142f0ae53409e8842e046da1b911b948dcb436c836d80db80e37037b01bf81c36125945f7813711036083e02c922c380ff02f5e080289fa1cdf03f2d1eee87c4422a0e3a41ecc94eb145221b911b9486d906db037b80e0206f61c7da28b9136c8c4a040b89da824f23f69738e89bb1cf28e799737c0f7743e2226582512a38d42ad06db868fce765cedc1005114e25d248ae0e7251bf6a8a4021401b641bdc13b21e9c8b870f51049e5ca68279d085c139843362337919b40cdf034081a181296b9c907a3a3d19121ca30a114e115c11b739a45cdf03ddd0f8884541c7483d9971f6a5895149049e45c38e6a52730866c466f219c119b40cdf033881a040d380d470343034dc1296b9ac5bfd8f7b87bd23e2d0ab4e44e734eb94d4f2f09e7427a226592ef411504f2eb94d1ccc03d390f88850648ae0966511b6b96c29d704de13cf3995046da45703d4c10b813ce87a94283245701bf6a8a4036c81b602d9a87b2426f0f8782002329d13ce84f44495a1a0519b4066c034501b48195e8aba056b225cd2d025c8a0b62475a16bc38e329c1397171f9394615ad04de728305c114098e535cb5424f91bf6a599436c8231cb5341378085c279e72bae59a0a3c394348b811d582002e5802730162144f3a265cb91c329d0cd8a2e119bd05e04653ae51809e4962144df833790ce48cdf06730369c0d800caf42f3218840c30a02e1a3e8692466d019c40cd80d0a0683a80c8266027f8254818b2127c86ee22f70d0a4685a1a1919b4066e066f8347c0d3c0d360290b935834d034ed4584100113ce96f2029b21089ad54351d0d488d4a466d019b819be066c069301a681a560d3a0348b91f849f219510ddc0e560d4004ac82002265809e496da027a220591056082a1bf0a14050a4484de13ed040044cb0154415ac8d4743522352919b4066e066f819b01a560d3a036601a4409e896da040b220ac1054052c428221860637422a8283411910c9c2e7c5bdc10b80890e3da11d4252e132c0551027a2347d24d81a42127c88aa0f2ca1b9122b886d9025311068463991282ac81378944c26180a92087e1ae9365297df062e8933a1504526486c0490913989b6e85ac97e80bbe851b8f3a82f0ae2650ae40ae60573815b015bc0a8e11cc0430d0dc88dca46e5a1b641b6c06dc0377038580e280e2b072b01ba00e30072e0394016d07168b8bc5c4e0181864f410050bc28bd742c5231d8160e3865440b9e51849f217850ca8b8a705eba31d842623865464f232dd173e0ccb111d84ac82f0a195171380c9e43020321c16ac8cb752ce22e7816742dee0ca88c73064dab4382f0a19512d26384c42ba02ba815b4051e051f83d991e9cb85947272393d0e5086d906db01b700ddc07140715838dc1cac0e5e038c0372c0b6838641c3282f5d70de387505bda31cc196e8c876af7040142c20209d08c408d6459d8b578200a17850c0c058906050209d34a6866a02c2031cd09a42c1cb0041005127c8b9f02562231c11aca0f1445301678104e842c16af05e1432a232990ca4863c0639831d81eee85511c2706e803e2413780ab2474e0bc2a3981c208408138cc8aeb037721bc50db20dbe0727173082f0a1b911b968dce436c81b701b7c0e56039417319c10210f02d9a86d846dd21b79515e86d906dd836f8151c0dcf0386038bc1c5c0e3b02da0178515fc2239458702f5d18ec1e512c013572438621c390db20dbb0377039580e5212e108bc8d5d10ae437fc194d095a702335ae6db937ff53f5035b81aee79b65c343cea08008cfb03408351c0d9c092b449522b591056047c4527860fd182e326a1ad606ba3cdb1684194f0c735c2f047802a88df85266c24aa16e485b8423a0319cb2a42e283c205da617344e46194e8d0a4687a336819cc0d4706d5059fd156c32be6fca127a16cc4d26177e8bbe45cd127b884015e184cb052885dfa2e689bbc186017cc141246fa10060ab259fe0b6247523d90329e127cb7d31be8212a46dde1dea127c84a81b778eea9be60ef295c50400855302e68259424f9130c36ee4253025686f460b2e07f70c8a56f7c8a8f1bd3ade914ce03d6a16cc37b0132ea11f812768dd6437621b640db806d803770372c0f528a3f6a5307a9451f8229c269688db437221b641c6e07f821010a8f02a483ffc165cbe1a093c89fa094c8252d69d40f1b1b898dd5116d40fee07e7210050bc286261bc3a15e815ee05e805b30dd4908a80e1a46db038980e4805a0459fa174061d4de090a4007f8087181150a8e4115016cc07f81bb38dda96ee608db428f0dddd5f5037691edf07a14795a170060544ab60dc88dcb436c81b700db006ee037608f7c327e3cea6e0e3fca255aa65d605504015b558991c1276893a446b223e808520827436c21b790db20dbe0386038ec21000b274834056ed1b443f39165cdd36080285e142bd02bd816cc16461fdc3736022a02d986e6407f403ee0dce80f68851e046da606d21c6174513238be411fd484610befb5a78956a363d19b413912a81045405b30dc886e5a847e05cf8606d12768adf2a6307f403ee03fa90a800542029f03de90f388f8b429008e3d45ccdc5c0fe807dc13238daac11b6893b4290023ec0f388a7e1ef5047e05cf854d115be606e14ee0572056f02a3c0a92054602a20dc196e0e370303e22dc107bbc17017e241f010f9285512ca70b2e05b3011506d7688db5ad3a372908fc0b9f39270f1b6ddf062e430c36f386c7a33680d540b2a2d930c5b4310030f8c1fc14788eac1d181d96db8e15fc21b945bf24334d3241785483c11790593a41a03502194a0fecdb66147e11d74455037292b482cfe22e01c5208029b0909dd0b279b6a8fce865f8bae82460245d34243eedb69cd61ce1d41951130c0b66059703fb86d5c8a770547815240a8c05441b610c8a56d7ea65d432d096287ad4daf916d435a71fe507d15f0d0f3a47bdad6883e34c5550f4287c942a8826586aecb5a1026f018b9222a8d8f44fb233686934d94c0ff007d16d490dd646ed21b641b7606d8071b81c3932041005127c85e15b388d9d115fc2f7610dca164547e20c0617c32471526900bee05f50d9d86cfa8dd646eba1bb10db20db6036e01b600ddc06f4070f838981b96082742562425d0b2c0856021602b68167c957712ef0401449d24dbd085806da458b236d870bc229811fe40aa4cba0ff258bf0fda82002991c6cac365c420a0229811ac88db4457014800a3c2f8649f1020591fb48f3a47b529b69255a8622042393fc8200a24f927f0362f0413a43b93204998530daaf81356307f86c8f0401457f0bdd80b228b0f09b7a209d1bae88ff06db01c605bf41f440802b5e017c324a646c38a647122e0d8a427f0362f0413a2c3c164ea41e4840238dd1c7486d9036e0373c1bac0ddf0eb4090a836c292640db20dcf06eb0242849dc24f9114c0580046b2231c095886ee46efa1b640db8070c071d042002ca417855eca8afe17bb06cad0b228b0e0587847156b9e8beb057502b6815be360c445335df8200a1279127c86544413a9a110db086da46dba36e912d408c7036c836d80db80dbb04a5a1b901bac0e2f072d81c981cbe072c071702a9811ac893a449da84c40b68044804bb0245c08e80cb745bda3238172e066a4259230ec0d12911218b7238f6ab705e157bb023fc36568591449da8fc4161c102945f711c58200a1b600e284bb20db09078436ca5ae8200a1785226810780413a23fc0b04093b42c8a37591bae8b0e036c836d817ae8e2b038c02facc99417815bf8062e462da58a00c30439a114c237711b7070c470da1b640db806d803770372da94c2d980b0008a617b408db820022059227610d24dbe85c007c5a3de90f389a7842f02d5d90c3004e10c1fa17996b0a0ab60d1b8d7e840b220fd09945b6a127c870c470da1c3927f086d9036e036ec27b206ee06e58376811ac9340095905c05f8d357a600305e04653a1799307ea4201af70db60e45357d0bc3042112e70bee02fb083f8623866a821709b68e92c4e444b9c1149346496d4132c13ca080285b25d0b05b25c13046211ad06ee46efa56600db206dc06f581be00e180db7071d027cd13e48b2651fa816040b0426ea0bc28bd6076d01df10fe085205c03048e1a7422dfc0b8405c11a85a13b80ff0093e432a23fb86a46354a42e4885542878af1a1f9cb534439f03ae81f2e0faf47cfa1520184c0520043f886e50e188e1e436c836f80db00e3706fb0d4602d6a35261e95352c132c21db80e9c0fca11c78148010feb7ae184c1607170d1ecc849f2236d46e6523a0f6092ad4b4e2bf083c521e510f18960106130148170b419b119bc8cda066fb0c5851f010050bc289f2513389f383362337919b40cdf06a38363c0d0c0da70cf28c5b9a7d8f3a991a049e822804688677019e985c419b119bc8672466d0337c19cc0d8f06d381b000c5cafbe18b72de642a08b9f959908cda066f819c91a8e06ba06c781a181b4e0ce603172316d0d802fbe33cb0d4749a30d4b85970bf0868d49348094c82efd177c93e21a3783fb868da3470427703b2c0a4034d050aa8d34469928c2607d781e501f94d2a246f21d0a0e8c07f61a64a21fc698e8f0e07cbb4aa83ec81e29a55410050bc2b4b91a55215e815ec0fb642d8816491c36a2ec436e0130808a84502080285e144c70263c1e2e89ef437c237cd0db206dc03770372c25c211d5165c878183fb01f4469380fd747eb03f2d0a9029360b34850f050f623d90b5a8b2e47b34329d10fe348707ff81fc5471e287b149b08f645624287f03e0229fc0aa219784657a33681b4c8d4703370acc856b41520184c049e42f02d1c56054131b0f35218b918b692ad04a5a36990c30066e1215a1a780bfc0f6a4b0a03f6947b227ca552cafda67d43cea270a6caa47304202093c8ba719ae894b87f70d18068c433ea039b03ca90ea8077e67d704ee029034568200a17850af40af6057b81d001d7e0f9703f00d0783d341ea5080285e15a21a2638131e04c803c521e512c022cc002a4022a809f095ff46f9a15c00db80dcb23af093e5a152255812ae0eda03b7250ec0ec2a37b02a4022a816cc342c581504e0866f60c5b47632d0b41d5c8c3f159d33b78afd1e2099298764991487718200a17856824857a057b02bdc0e800f0f07cb81f80683c32290eed2fc207e521f65147e08aa05b30d04d288e0c2602c9286a18deccfa83cd41005127cb3eb444581118111e0734074b03a6867d8afc203a7228fc0e84b40219f507368277015200bc2a379043f82d9811ae86e446e5a56190db206dc038a037cc1c3609f249bb0302c181e0e8a42d60cdec743cc8a4733428fd9f44b321276cccda127c85e04653a195164660f1a1963217880bd832ed57e10cbc866f4b02a09c1018b918b68c2e07f70cdec599284ee19dba1ae91af4ab3a066d033981a14068a068d834ec1b1606a606232331c0cc00cc619c60cee515360a9f03eb03ebd1f3488aa06132d048b038ce059d54329d177e8bbe4d98a33181b4c8daa4337033980d8c0d0f06232b33169a4329d0d748d7a559d0336819cc0d0a03450346c1a760d8b035303119198e066006630ab606718338242f0a19510c60063103f823db91ffe94e90861a8f6421805222093c8a7702a402a2c150e0ad643e4a1f010aa416181297324e649507fc113c03fed42aa28070acc151b97b713a299bb2bdb8177eb35d57ed0fee19b2a1f580f9c8faf47cd23e7d0b600b8704550cda8666c1e620a900c26043f856745b8c72a6127c865459940cce109dc335a42e4885555e341279127e2358552d335819a60c5b86c7a1b292a028cda033889e5c0d782ad805df21fe051b68a7732f13348559d0ab604f2ea3fe194e8bbf45df2331836628da646d3a36a90cdc0cdf067301b1819bc0d0f06232ab6169a4ccd80f3cccb25bcc8541173f2336819be0d47035d0363c1b4e19e418b70f3643d0a1e710f40a00e085c26da13cf8ab151fdc330a03d0a3cdd1e6c87a003cf05b3510e4043c036c236dd0dbc86d9036e036f80dc80deb06fd8377c0df80e3b09708a2b921000a8e3bcd3308443f87e8824f2cc10177ea80857ed06ba46bb235dd1af48cda03370337c19cc066c068501b481a7e0d0603530c8f914ee092b4dc7849697e08c8d8177e86ba4b6cab2c877501de80ef80ef61966a13b83d9605e1596ba9b7d619a317e029f029dc1dcc8eef4773a269c526c23d905eba273c27b43be90a90280719672b7f018b68622077723098e464c9a4777c1dc149d8af60021703be91ddc9db14cc505e0594b8ca8465448cda0336035ec0bcc8bf619520b3240ef4077c077b03bbd0ee0a4ec57b0010b81df48eee51cc099890b60108013ceaa1e4605410c343172316d0dc8b22d036ca5a087752b3203cc4363d918413b865288fa703eb03ba95f840faf42a408e74652cca565bf8c8c210fe3e6a500e546e0bc0b25705dfa2ef9172e3231191c8c9a064608d8f4364a336819be066c0685034981af619784683013e80bcc8a7702b201fd864ee842e13cf87b2d5f84c90a64a8afc21866814f81dde8ee64773a8f64134e04f644dd8272821fc1dca500e2aee218705e1432a2185018560cb607ef222a80b6205a14389238990db20db6036c01bb81b941e5a380105e0435d2916c35e4c94992542e1d70d4c9390fe88fd64613294494038abb8473a10c32a410fff03f8a3f5d1154293602d88c865219aa0d6647c9b4347e721591833421fc3cb48fd6166c87af07ebcb7f0174c1a7d0c5d049e55fb224fd0b0412381e34c8a66054062e462da69f5194e8cc60cd70bbe85c5a4a498e72c73d085c3223453b89b7ced8cc7dd6054062e462dac2cced8c32dd175c05d005ad22c5c5a34b300af041001084222fa127c8654456b81558155c04ac465ba2eac335410050db007010413a272c517c37ed0dfc86d906db038dc1be4166913e70401449f211c408e40eab476323ab9130c0a3f0f2ca605c24d41d180f528f1b07dd83b2c37bc271857b00c7b063d41c3e1e6d07f442e20fd698f3217100fd00f9a63c90fe607cf828f81fdc31de18efa2e287f946f207f549b7d619a053e18bf01f191ef68fda44c30269c2186a3d9027b2273c139409ce32bf26da4e370ecb03a331c283722372d1b9c86d9036e036f81c6e0e560394059a4d5641f440fecc6fa130c0a3f4d850fbb636908db46e5236d81c4c05a0459fa30b8172e15010c5d0f1b185b0c54c5eac040142f0ac57d151e052018b48c6580f508f7a47f38269c130c1136092c213d9180e165f081603fa94dbe853e18bf03e2d0fd89043143d882784c30c62c1eae0f465881012001eb6893b58bf01bb150283d3e1154317d424003df8620407c0536fa14f80f70b17e03de216c462ac9afa5bf8652a0802893e449da37591bae86ec436c836d80db806d80377036fc1bcc0dcb126e811a9095884600413a13512f2c17850ca88630063303d690fe88f7f44c3012002c94796262ae8f5a43fa23dfd147e0546024006e5c7eb4be187e74231cbefc15240a8c1f02619a30f317ab0c52514ee05491864a3fa91eb68fff361531404277029f86288aee31fad31414d438be183f34be187a7417850ca8b0e407eb0c49d0a40311a430a030ac1eae8fe747ef22618115405b10861a37291b968db6036e038980dd805a042d0a2de849dc1005127c8f2a43ce23cdd0b620986051f840814d04107806e52c41c6e5c1480622607a847f521fb1130c280721870401449f2c4081eb687f144c30a1ec218685b106e52372d4d040db6036e037980dd824dd47c70401449f259f05f7809860d4ca5c581274893b4b34a23fc1c748827436e02458b35c12790bc08ca757b70b7f0177e8bbe43172316d57e29579466302578096230d736630fee187021e815980bd6e61b4852016600b8280f50aaf01fd50f2a43ce266983d0c69f519b40da742f882f7c0d380cdf052ba14b11a6cc2de0a809b7e1ef487bc51f89b2b853b81524151e26df0f430d8f06d39405837c21be90db20dbb036c01bb81bb4926a080088ce42342108445fcc0d0200414f029143f39605430a2614d0ca757e229b98381c8bbe4d98a3368198c0da64367069f50cdc0d9b605d30a41838b07885cb82e6985041524151ebd9a093c893e584921b491b548cda067301ae81a1e307004a5abf8112d40474610d30711847a11d17f041279127c8c5b4d98a1ae919b40d0a04a5a25a8130c087e049da37591bae86d906db01bb81bcc04ac583ca2b7c12ce606e08a812d2177e950106bb218b90cdc06b40dd199ac90f282efd177c8b9a09c8a2d9d19b406b246c78337c388e316e60a0305317f02c175173421e505df26cc421844e460bc08bbf4a80866b11aec862e42f802f7c0cdc06b416ef302d45b5887945dfc12790bc08ca74369236991b548cda0337033980d740d8706c781b380d8c0d9b068782efd177c862e462da2e680c348cc604a5a1788174e0c465817303284672a008467c11981fdc2de0600d0a3f4cc5053e38250ca74657ac0991b1e86ca4a80a33697ed412790bc08ca743172316d55f41b314310033180d748d76435e29b98335c8cda0337019c40be00bdf0336019e01a14068a033f01ad00cf805b845cd0252d1fdc2fff448f81df00ee28efa451f89989085c26da3d97040044b9a22b85fca84200201010844db42fee03fc01ea55fd89ecb443f85b350f42a499433b0a7b029e08f6851f8513c4cc407c947b7a1e85471e58ae08008816445f220ac105e11a25f9c8cda03690bf650d94950143389b2f82f0218b918b69b3146bb266b90cdc05f005efa48a862da5014fa9417811ace0d8706c7818b90c348bdf02f805ba82e60becc5dfcbe950b989b7e150c9b7e270420e009c29bb982f026c1c653c3759500a901a2cd25ad60ca885064285215d909f8861c2afd05e04653a1ae90d788cda0338835ec0da406ca031726c1c62dc17005f4a85cc5ec10bbf4a8081ae90c5c8c5b466d01b49375c17850ca8861607ef21ed9115410c3423201b914b3206d9028421c0415ae9a220802893e446da41e00dc88827436c823e8b53410055ec4178616cc0fee17bfabe003d4c713862dc2458919428fd328cbd985ef4af780795296283ce43fa94b143d6e0a842ed75ec1070e49e9ae8b86db04715104e8dbf05f702298c9d41ae90d788cda033881b480d9450161b9690810b230b6a132e83ce95ec03fca17dc083b09b905424dbf0b6603d4a28fc4ca23fca1fac8f5a47ffa2d98147e4d9210fc3f3a09780acb0567815a425388d0a4685a1a191a1e8cda03370337c19cc0d1f034e0363c0d9c069e036b033781afc0daa17672182418b6862e4a0284a4018760c2e0e270bcb5085c2e91079ba3ca91e5685b104550a50cf24c3f3916cc0fee176aabb9126c02efe179003d3d1eb687a24840214791cc422a8147e265108eba1fc51ede86e446e5aa1ec4d040464036c81b704b32070103760bc250ad80ade0517a1429137604ca09e505e04bef824e93ad007c9448581f015d6c05e642ff02ff829c410050bc286544318018c40bd207f047b723d691ffe851e0232015242186a35e4bef8372d0db206dc038081bb00e50093a4328215b833b664e65dc4a58c0fe92ed9176ea6a1c147e26511fd50f4f47ada1ea10a9291720c90196a43d4a6a1d32ec1e801e6e8f2a534701e8526c026c00f390ca757612501524ce15df479b215243a4a15e1428f03cad282c71aa1e749267062da18b925201c4e1748a10b81fdc2e93174ea4d81757c10010bc08bdf02f885b680a58847a102d0fce45b30baa1147e2ea347ffa1524af0c1e891e9e8f5b428f015251f941005147e2651045501fc55d2a4266080287b443f321fb10f50851e05b306bfd3612287b25870fce457f2e8e82f0213d1338c4c72346c2e8a428f07a28e51893b97088b7a85cf8b7ae0d0c983d24cf2e094d8481c311c36a2ec436c81b71484433781afcb7920802893e42f0a19510824046e0238811c811ce073003a901d701d7c0ecf03b60103809540754451b82d9815fc21b94386238691c36870e436c836d80db80dbb06e3837b81c6e0e3f072b039780e300dcb06ed0876516fc8b9705cf0319c196e8cbf1716a29dc15cc0ae702b60236923ae09360755a3a7d097c2e2f171881db918ec0c9b054502f5d5c6a0ec64465a16b80c4812f90abb066a88ea8311c161c04ec0c110c1a02e10c9a8653a50c8367410012c3c84be02a08b85c0edc8c1a02e1032690d9c86d04368a33680ce20ce6033601a480d081398482b052017088b859705431d8ae4410050bc2898e04c78b7844f7c1005127c888b022302d984372908211af0ecb5bd7040142f0a1651164e858202c082c38161e453a151eb7fa194eab10195f098647e50c6a22a706ca492e9573885ea1828182e1d0b45d3183f868521a191a1e8cda066f833981b1e0d7e06d5042f4a02c3eed123c178517ac0eda448f139724cf066c06bd8499d66444e2859fc891c3f64591d0dccb2e459be2d3856a303f395b822dcf07f70aa585ba02dc803bf01d500e6c0f2a451fadb8843f8f3a8933a18305ae88d7b495202e6c19b456820a4007465b8908d74231152e954b03b2c1e36b6e20b8410bd43050305c177c8d7e4c1fa337c0d0cac4a5ae807f60200212790bc08f3a56c502ef927228cda06b38b6352d4a138209e905681389a07f8061f8188425489b3142f702f6c1b4c8da743370337c0d3c0d7206cd81ac83ea4999f032082d9c12dc05ba4477811e0102cac4415e4abfe83fc03eec0fa2b5e60b8205d8059701781194e85ce4aa0055091ade8cda0338835ec0da40d8a0e3e232bd17b4ad1e57ec95e407f92152051a23f6a24ce860c060b035ed2548183f466d056810ab805cc024f2150424ce860c060b035ed0d7c8d7e4360233680cdc0cdf0673033ec0d020d1f0695034f81a8e0d6b06c7833c81a2c068e06cd81b580d0c0da7033902b59129693983d8d1e604306030580ba860fe0bc08ca7435d21af119b4067106bd81b4836e686ca0657a2fec0c421ed20bcd2b3a15a08b31c59b62d321f9d0b7f4f3f2d2842e081760552c0b2e0653a55092a800cda157d13fd82f02329d177cab120657a1b491b4c8da7436a233680cdc0cdf0338834f81a8e0d6706c7834bc0d3c0d7206cd81ac80d280c5b4317213e8187e06220952230bc0be00bdf1664a14801fdc087f5a072af80a110400424f22ea9377a199f032081fd8552c0b6703fc01d1812dc0a1e55fb216e9137604740477811e0102c8aa7162202b5914ee0ecb04f9237c91b6c070415fe224f90ca88a9b054f03d2936de3dce0c122b3a16638b3310b840a86370b2ccb47eba1fa00fd2076103ec83f580f140f9a03a103f2d0a4029362cd32cca1f9d2cc81e6d2cc0079d24e6136cc329d0cd88cde466d0337c1b1e0da7566704ee06130855446f6237903ca03ebd559c1279194eaca7430484ab51b1e9bf5066d01b48195e8621165421760595428082a810b9b030cab5c95732ac595b68af54569c2a96161ea173059308a860e1d23068182e2b46495202b1c5778ab160800849e42f02329d56b89391466d035680d740d8f0af203169255aa0820a3401884254894314657a17b80c180ab704b7036991b4e8b3647f701fd80cdc0cdf044d81d180d3c0d9b066f035f8102c864116220b1b914ee167e57930fce479d23b2c0800849e42f02329d27228cda13cb83fc90d380d5a06c783169255aa082031084a9128628caf42f702f6c17bc0ab704b7036991b4e8b3643370337c1136069e06cd833781a6c081643208b1100ff00fbb02902c42853d8271829c414881e362c3e453f977683e8aa1d8200212790bc08ca755fb26fd427040c5a4956a82080c4206220952232bd182e05ee030602f6c17bc06d246d32369d1b548cda03370337c19cc0cee06950359c0d740ce7034f01aa41ae40d9b0359035f81a1e0bbe432082d9c12969bbd0585816e912dc08ef023c02278102c8a0642822285c284e084f55e4810b80fec0fee076581d180ff007d1079d23c6c0a400fbb07bda3f6947bc1f1a57e205ce45df21ad90cdc35da32304e461e1c0f9707d7a1e611f348f9f429002e1c16cc0afe02ca21c311c3ca1b7036c836f80f8486d8071b837d814f60559092c227c915aca3f502a88f73824f2329d0c3012a41562aaef1156e055c0657a36a919cc0d0f542516c3454501520797424f90ca885ca05cb01fe80cb007e847fda3f99170e884e0bc0ab8915d902ef93a1606ba49a42179919b421f6573f2bae094c8316d56245236080085e055cfaac49174c0d0b4343219b819be0cf20697835f80bcc8bfb15c50512820021781194e8caf4c1fa36990da88daa45fd02fec0cdc06710673033c81a5e0d5e036b01ab01a1e0512550a8108422f412790bc08ca7449f8addd19b406ba06c782ef9255a84b802ea032bd307e8da645fd819b81a5e144a0bc08ca746bd81b481b56139102f3232bd177c9caf269105e04653a17040bb02a9615a98ad710c3006190aa129b1919b40d7b0369036ac0bcc9caf195f0ca755aa233680da40caf431083169165c5502165c550a156e055c0a1884ff919b4550a194e8d4746a5a33680ce206d20365145f83108c5a824f2a05956424a66196e8c4734a70ca746852343d19b40ce606c7836a9599c329d0d7486bc466d019c40da406ca157d0caf86b9199f8200a1b600dc25b6e0e5c0cbe196f06ba46bba1af119b40cdf0338819b01a0c067c09c2aa1b8d9587f2868521a1919b40cdf06950351c0d740d8f06bf02b593fbe0c5a504102868395a5822093c85d45425049e485ea1828182e27fc13f59d0b824f2329d5212938543362337919b40cdf035d01a181b4e0bbe4657a175042c0252e0ab8287e0a34062118b70dfb437f21b641b6c06d8071b837c83cb489ae10fe15e051ce92e18653a198018b68c57451b061a88b984f683308baa862da363d0d949501466d019c40cd806bc05df255cc32f0854105430ab2142aa2ab842f0a3098183c061103f481d840fb20fd603c503e680e840fcb45eba148149b43bec0f3213981e752a0e453b815a00ac805410543029fc14f62a941557a85541e74aab007eba1e501f5e076e03a703ffc0ffc0fca471f0c261f9d0fee079d23c6c0e8c07d1029003f3910fe0ecb07dd83fc90ff007f603e32a8714f2e93d207ed2a3387bdc1b691b6e8db6036e01c080df89eca093c893f481b05e0435d235dd0d788cda066f819c41a140d2e035501ab81af60dab06c301b2818b68c5a430482f6854fe85e41837040042f02a931130e098a04c581cd00ea40f0b078783c780f220f26077da3c9d1e0e8782450f81e010abc09ca051d8a9653cb486d846dba1b640db806f807078377c0e5809ee4970845e40aec8aaa052da3d3832a29eed4f8c06f846f9a4b840db206dc0705839580e12117911e027d78200a17810bc285e645fd02fec542a0fce47f70a8b5131c0e6a075303c380f20077e4b0083c5d24b0852002d901be11be686d9036e01bb81b9612e108ea8236925d21e060e8c0ecb079d214800ff007d107f923eec0fec07c647bda9ea5464694344e57a87d49c8c1f194f523dee0800849e4f4507aed08d09e841297049e5508a2e9c481a252e16969caf0a4d8b2a94518a47853100fce478d8a7190c120c5b462ba14640a340a37028e02b2853ee873403a903c2c1e1e0f1e03c883c98471ea63a53d829f414cf29818577039fc1d7c0f9607df01f841f8c238f0f33040042f021ae91aee8cda066f819e00d5406ae06bd836ac1a0c092b54c88a73915dc05780579039fc1d7c0f9607df01f841f8c079943d8a9f900b4c10cd54b487da82002a605532a0b2a02d322d39084c0ba7529d29ad47dd0a6e8533c0f1a53030ca74685a5d310cdc0661033201a7853741ae919b40d7b078d29b5845708da82f0242f452088c57464d250d117be0c7e0bcd07d114d02148010fe0fba078d0a6055226279703fb03eec0e8c0ecb456d298e14c78f3a85df22e9827fc8cda034089b6d1a1e8ce606d5141982f0230bc293694e50bcd0400421228cd87dd29328200217810988098a077da28dc278c347d0d228692466d0337c0ce20d0a5195293214be83c6c0fa2a5ee0bc0a942194f297942900f3a87dd81fd81d960f3a54b12182446f20c26062da3ffc0ffc07f1428d09f90219a8f6f471ba38e90db206dc03720377c25c2475610fe07f803a303fb81fe4854807ed28e7c0fe4a3a614a983ded50f623d9149b287f89e8a11e019b40681092d15fa11af0400424f21ae91aee8cda066f819b01a140d060978081685c3a247885fa8a4949821ae919b40d7b0369042f452088c57464d22f7c0bcc8c7e195f0e3b51cc236f80dbc796a5206a9123a17049e45df2a4b1127ea402194ea924136da1a0519b40d7b09ff219854824329d0d0c974c466f819841afca4120d9c96d951910ca7435d235dd19b40cdf03690367c195e86610c9923a627a50a371481a4d441af68d7e466d0337c0d0206864db7051c4feb06d806e58209d08a2236e217a193209dc0a370933a6d98a7d241083fc0a3c91e1c0f9703cc23ebd1e9487b043e723e6910fe0548023215af8200a178551d028e342bd02bd80f34944703eca8d983d341df92c020eff43c6286b43c54a36d15cc28df42a40f3a83d0a3fa91fae887f44ed1607146b83fa9448e3f5e1e74a8d207e5a3d390b6271a251a0a39f0fe507ec531c8f4f829023de824f225ac45dc79acf2d435dc1a0ea26a1b3e86d1466f833981aee06845135047812550baf02e322bf9430c25a84a5c377d2b3086dc071d10cd8e4909eed4f8c06f8485f1d68837c036dc1c7410cd2d6b05210a6d0b872d271912445507964118e04fc1342249650aac25d2461b84dc828f25d386c7a1b250d948cda066f819c41a140d06035e09b6c5df413c010cc089e140d05e1457f0171009001a6a049da37591bae8dda436c836d81b7606d8071b81c100e1c0e470aeda164534c80c0608e2a2fb829948e3c151609f251fa89f3836c28e586dbc22a941ac1ae9474c8cda03361398824f234f91a7e8cda0337019b01a14068250c9049e46a3a352919b40cdf0336034281a0c1398279f108005c5a81e8200a24f90bc28ae602b602a1c218686e446e52372d0db20db6036e01b600dd206ee037a037b81b7e0e26070d81649161e0b0e0413a246c17ae88a604d7020fd13de85bc02410276d167e84ac42321a88868521a1919b40cdf0340833782730125a080285e14970a13080ddc8ddf437828bb00db206dc06dd81b901bf60db706fd0235d08c414f44413a13640b000bd74587059293238430d25c284c206efa8bb00db80db72bb7094b455b8ad68b2410c386c7a1b2519b40cdf0336034281a0c13983687062c46c7a9fa8364c24fd20e41b912b3a86d9071b966985c3a6398415045082f021f782164925f0bcd052214ad05e04653a17991afc8cdf06d38874c657c7bfd1dec1fa910fe3cfe2dea1002093c8b9b4fd9049e429422578307e85d412970cda066f819b027309062097c05c24fb710cd48a616a0830904335183e0e3748b981b648694483d3de49f41150c10bd493e163b832a283b50c740cb7455f815d914b429ce0bc08a860b1da46d91a948d4b466f819c41b3e06ca2223040142f0a1bb91bbe86d9036e01be01b6e0e3a10d009f38bae23df82f0a27cd13e4933b426b0273c8a6c13f11b6e86dc0df909f714550b8b3c4d09ca02af05b90392a90cd036c81be0b15c92642d40133b50cd81be12bf886d90322032284b8691a24e360feb4f391bde1df5279613cba70e84dbe8a861de523231f9d24610deaa2e5c0b9827320ed8a6fd437721382062da18b918760c2e13bf21ae9474c8cda053b83b2c14f60a7f0369050144e826ffe0800849e449f22ef927a293d20d98a33681b4c86d446d5233b80d02068c06950361c0cdc06710673035c80d280d0f0fa926d0d12d4096e053b815981d960a7b053f8125108e808ef040b2227837c28420030c09d041f3407d907eb01fa40e8407e8079b21e281fae8f7747a7248d00a40239d02aa0269c0a1484ac4970837fd34da12d238029be343e323f691e748f1b03fb01d180fa20fbb03fc03fb80a40087f061323de936fa29dc1d96053e02a002a181dec077c03bb03ba81ccc0ee7477321dc11dbe077a077729b9832981ecb137c0eef8543064c85430c9a824703fac4e289c5a1fd485c41faf0fce42e207f2937aa6f5c1e74a4610deaa3c6c0fec07460ed983b2c0fa20fbb03fc03fb81f9c8ff24547817304dbe9391429f0150019b407c647bda1ae832980fda429008e60219a8f7a177c86ba435e233680ce206d203650316d0c5c9db14653a7039195e8c2f030f242b835d21af119b4067103650316d381c18ba194e9b8549da88948cb54795824f413b849d88b7f03e803c681fd625d003fb03c6c4d6a8a7702a10150414fc0a7a4b8b0481104f06d903808a2e8617050886db06da8aa004a9caa1479654b1228ba23ae8b664c8f0afe346d0db61b9505b113410430d20f00dcb4ba281b700f7086ec47bf049e49a8897f44bb6094b44b501ea51f9c840142f0a9a450af40af603a003afc1f2e0b2e135001dd9147e087e46cd05c11348217810bb021924aa002ae818b6862e52f9867050be213d20c3c0c7e19950b0f16b50a3f4ce505de42ea219284c301524b84c136441fc1b90236418c00c6219420bc286544615018589ffc1005203024fa0ddca67d436c811480dc8236e080286ee46efa1b640db806e406db8236908c4209e0e9c85c21ccd0ecb03fc266b82e1017000ef887f451ac9a3887f701d19333c91a10a5c242a0fa2265b4247021f84cbe8b664ca3093e52f21769932ea2da8d8541fc90b803fca4c7e0b661329899540ef085c21fd505c002e08efa9328a7b30f63c991c23ae92e143772377d0db206dc0386036dc1c7499020dc88dcb436c81b700db00e37070d84200aedc98704c7298c609e889e744cd8266890cc22a8435a8b6612f70420125c20e3748b808db82f0a22a8435a8afe11b323018238a8bee061b8989023ae85700d2a12e1849f21b911b9486d906db01bb80dfc11470959093e421e05b350db08db7436c81b700dc806f206f5837ec0e240ddf037e01c4425c204ac44550155815fc0b6605cf82cfd168c84b442cb230dc120c1e59026e013f11b6c329d4b6a1308427a2336809980d8f0ce58316d20d4979e1a3e8691466d0337c2722683a0ddc8ddf436c81b700e180e3a084021b98c1fa331cbc7c161041fc4201483c8e3a423f166c868fa3368db9c1ee10998099724330d0a4687a336819cc0d8f06d50316d49fe18ba08c811b2147e08a70a0d049e449f825684b108a7702a10150414fc0a7a03fb03c6c1d9625bd1fe505e1432a238dc1cac0bd7463d0cb787dd83bc90ff00f7b43e881d181fdc24a51f9d0d1f4348a336819be0d7b036901b249484393815d419420bc28654471b8395817ae8c8b196f072c472d21b701b7c0db70378a49a82f0a38dc17ae85ec34fb065448bc855e065bc37ed0dfc86d906db01bb81b9488f2080288275073044182f0218690bcc913e1b0f0f5a51ac9a36857f1a38887c86e4824f2329d26a2191612a6212384ae805de45cd012c41736252710c92316d198e061e056b25e3d0d48997933b5049e42f02329d0bb021924663019840cc80c5b46c7a1b210d9286ca466d019b819be0671035884c201a3406b4036601a441ad40d9f06a582d9c09e88ad642a9012b84a9c85c012a822f9c17cc2dda2e000c6f16ed05e052950b8692a524c6c7794942119be0cde0340034181a3c069106b5035f81b340d9f027a2279d3040252503172363d0d948cda033881b481a96252702ef21781194e8caf43308199015ac855212942325917cc18e247242e1a0bb00b9b43ab040042f0217c40bcc86000ce5a2ff8137e04e202708336818b68816468501aa80da41308036421060106c066e06ad81b1030100ca742ef232bd0c348ba643a90d4a06b981b241b4e0c5b4317293bc49fe8cda49e905e04653a347c339604f442f8893d5198e0cc60be419c186578ca78a02893c43ea4177a093c9f54194f0ca7455304da8657c10010bc0a4e44262026281e14078e122a89e68653a935c49b824d9465583eb90a84925e08ac69fe21648ffa42a113519213215087f9491d049a28a7702a4891e8499491fe1d9624c54deb091e84994247f42a09bd78653a32ac0ee88541492f0c36197d24c343f024bd8200a9301104c92f60ff024b947cb81fd80ff00f1b03e8a4b887dd89225495a874807f9842c926a28a7e053d01ef91f1ca4a41f9f07d0123fa29f814f40fce43a303fb81ef687c6524c84cc83c4c9080471ba38e90db206dc06eb0377c2d3a8f7e0dbc96873bcd05e04b1da351d1a948d4b466d0337c0ce20d7b0bcd01a440d9419c80bcd06b40b75247a123ba1dd10a82163b46a3a352919b40cdf0336241889a882ef9194ea192521013918779a42c90a824d46194e8ef242a0a425824f21288128c095a1213229dc0a820a7e053d03b2c37ae24651de50e37072b042008c5c1fd80ff0246003f922e68deac2da8487c07d107f7244d857f1a6a866d019c41af606d2036506c502f34347d0d228cda066f81b481aee06c90d988c5b83a303eec1ef68fce4b4d812003c4c9080471ba38e90db206dc06eb0377c2d3a24ee0802893e42f0a263809920e6a078701e310f088f06431e012000a628e07438221b641b6c06ee06eba41b82f026c480bcc8c5b48ec8d7b8653a4d44177e8bbe4cbc2864919b40cc621831080443f110184ad23928b4e812b1122e24de08008d06034881259125684f444f3a1068b6ec12790d0206ba267f216004ad23378685233681a3e04f44c2689e786eb245240bc28dd646ed2376d2ca486d906dd836f81cac06fa0395045e413e689f24d9906528200a46f42f0c2e684a5c16c89a4c1005127c90cd42e2038dd1c748e3b436c81b701b7c0dd606ef81b782d3a04ac449d224ed122c4dae2fac10060bc2a39811ec84961365a27ca0df08df3436c81b700ddc0dcb2a31093e432a21b611b6e86de436c81b701b7c0e0f07270377c0e580e3b025624b8422f21669055f0327d0aec864405558cb7824f28ec412968d0a43432336819be067a03408337808d09ed63d77049e51d482ef9307886bc44b5819c40cf87aee093c896e025c1ed1835d235dd19b40cdf0336034281a0c6d0e170e167c456b0ddf436e036dc1c741e5a2df10e37471d21b640db806e406ef9518919ba18241fde8d6216cc8e2e180e29ce0a8213ca3ea4316e08028520043f843351c6e8e3a471da1b640db80dbe03720377c0dbc12e1046da425d1ad41d51184c1dba0e9c8c260e6d06e4496121b641c3e165a08028a3f046da236908a40460104f0506495821540185c22190c5d05e147f70bd785b3016450e188e1b436c81b700ddc0dcb2a3b06e407270475d15d61942114c209e15fc1fd21f9c8f1b03e883b2c0ff0074607dd83fb80fec0f1a119383fc9184c1080479d238dd1c748e3b42a0886184308139809e681b640db80dbe03d4a1b901bbe06de051f84b842d9a475e1f9c8fef078d81f441d9607f803a303eec1fdc07f6078d08c89464c232707f928818a7642a1912b41504430c223a0a760ff2849f28b350a82218610c2088e8273007f247f924d4445ec8872021e05b350db086da46dba36e92d2686d906db01b701b760ae602b602a3815140dcf071781ba81bd40ddf0717012100f8c891b0256216d044700fda446382bf812ee95770b7d05e1516e216c845d622ec0593a1651161c22b142c0914d9127893e8653a1478147e0f6a43d4a2a98279a926746bda35f919b40cdf06a38369c36e02b5a0bc28fda511c01f194372a247454501c310e1c8aea036c836ec1c6e0e560394975382f0a3ce90a40087f115ba29dc150c0a7b053f83fc90f8c8f7b4ef304ced3c4806f84afe21b6419140e37072b0494c5ebc8990448e1fca0b6422b11151a86dc593c1005161c0b0f0413a16080b28870c470d21b641b6c06ee038c04b842138627a080285e14593a1c311c36870e470f21b640db80dbb06df01bb81bdc0e37072b0372c0e520df6097085ad422f208da44f92194908540c0e13b7040042f021310098c0404040703bed151607824475815480a508d3a4337033a80d040d7643610ffb42a4079e90dca2bf816cc13ae4453109982c10241c135e0452041fa4578285410050bc2925844f9226a809a846ee183413ca263693b6035d235d91aee8cda03370337c1a1406b1035a033ac1a0c0b6743c50ca742e1089450d74a1c9286505c210e9a1a783862386d0db206dc03770372c095892e135e921b945b301c311c3686d9036e01bb81b9612e1046da22989d744b84c894231c5ad417090de416c0f74488d9165c88be44460c5b4310219282f0a19510c6006310ca3126746bda35f919b40cdf06a38369c444a8ac70a0c9a0e856b22ad90c9410010d928cdf03488279d2c4284e1027005ead099c205a0d94983a22fb0cda033701a681a747fd60c4c0b6610dca2bf81c348db6071301c600e480b3f459f25800115430ea263693b6035d235d91aee8cda03370337c1a1406b1035a033ac1a0c0b6710f1229fd0fac36ace57c17810b820b9a023b04c6d0d748d76466d019b80d6206b4036602d9c3cea8b7242f90c6f835d22d9d19b41ac6080085c105cd011d8368696d645b9220b8084421aa0802893e42388239cda4460e8d0ac2cac2cd41279194ea1c905df22efd370a86640258842f524f82b5a194e86ba46bba1af119b40cdf0338835ec1b3e06ca085e819310cc0316e1834218610c29e5385b302bf82ca41c311c3c86d906df01b601c6e0df64349086a28050a8602a087a185b302bf811540594484ca4e183864329d150c129f3fbf040142f0a148024b089f244e782738a1f4150414fe1e5a1c9c9c900e5306d246d3a336819be069c069b1502828f0a2a8653a32bd0da48da7466d0337c1b1e0d7e09338672c0c5c9852307f15dd2637139843362336d19bc8672466d019b819be0ce606a381ae81b1e0d7203430369c0d8012673fc90ca74657a1b491b4e8cda066f8347c0d380d4706cb833781a6c0ad649cc014883d74852a44cd8c6e8493a14d056b480e114ee056402b302a180a820a7b053f883c9197e2152429f07e847fda30983cf43ce91f9c8c261fe507d103fc084c116fe05c103fb0851c7f94747c62d43eec1fdc0f1b07e723b2c1e74874603e323ded0fe49e6b031e02bf82d402134065322ba822f295b126770654472726808f3a430d8abc48469085c0f1a1070081d0177e8bbe45cb82e980fec0fee07f923f3929d80ecb07dd83ded1fb487f2457f06cad0c7881b60800849e42f02329d41c80bbf45df212c012bc0b9b0663011a10cf48cf6467ba33e919b4066e066f8339819fc0d2e068d01b101a0c0d8606cb0125118b68c5a424522f6818368bfb0407010080848061a42690144893d43c6d070c24f90ddc06f404bb84ac837c21be90db20dbb072b01ca422f2327e0db086d91b8d0400503a22038f40c1f4506f4170440e84c6e080085e05035a2f1c17940bf602f1081fc417086ba46bb21af140e88cda0337019c416fe0926033601a240cf806ca0f4aa7aed4104844802248225c115c0c2e040b2108008b020b443048316d1876209437e10ca745dfa2498286482ce0ff082b60cf40d8f02342225c08981a7d41050f3a4a1c03eec0e8c0fee07f921005127c8fce504fa11c411cc09570dca8eab83fb03ded3bcc16a00f1201ea51ed487c64adaa4ced2b62494e412287a046130fff82f0a3ce9184c1438030903f280ffc076e03a703d6d0f808bd742aa045483f7e38de0bc08c5a45fb862e824f2329d096013fe4657a33681b4e867a066f811a119bc4e160d7486bc466d019c40cd8067c09c29e8a8f3a07a1438643fbc0bc08ca7501ca2f18286605e0503005234406e1ed218b7049e44930811040b484b0095513fe82ef2811c18b68d8f436421b251b2c8cda03370337c19cc066c068501ae00d120ceb067d02ea92b6e7aee0bc08bda0a468c5a8a0e81279194e867a023427aed096005de4657a2d282dfc369a1e3460fe1e3480aa093c8bbf45df26cc5096013fe46d3233680cdc067a06b90233916942eaa1fde05e04feea4e1510ce043103362336d19bc8670433924ed819b4066e066f819c419cc067a0346034a80d380d4706a7035680d740d8f06cb835c80d0c0d2706ab8369c1a6e06c00fef87f913fd80c5a45ed015f83ff81ff4422602e6c0b34942a165708eb02a902b59194e8caf463702ad80a4414aa09a415a0444b82a98394288ce456b214304fb41781189c0bf70b04217b833c8844c05cd8b378a028316d33ca9f5205cd85de82e1042f4dc2c12793e201eff498d817083ece9fbe43362336d19bc8cda03370337c0cf4068106a3833fc1ae40da7023427aed112e044c04ad8257c09601e9a02ef22ea928225682318c142a093c8ca74f9f07d410cf48cf6467ba19f119f48cda03370337c0ce20ce6067f034981a5c069a069d81a840d5006aa035701ae01af606d20344834681a740d4f06ad81b100d980d8606a58365824ce1f7c02ef27e4c124e84ae0fa00ad68200212790bc08ca7424807cb83e5e852105638257c154c0caf466301984174c0c5a459582f6818369c7c45fd8166914dc5aa20800849e42f02329d12bc04b105cd84ff9124e9f2e056b27a68156c055c06638122918b4840205ed0134824f471f2093c8ca74fa607cf83ea0867a433e233e919b40671067301ae00da40d4b06cb0501418b69f5202ef212c426d44ffa194e8cc61755049e423427c5412b6249e0cd88cde466d0337c0cf40d4706c781a181b4e0468462da1130cf2c199028542eaa093c8ca74340a341919b40cdf068501ae019ee0d4a023427aed12be04b00a0a9e678f918ad682f02329d0aa40ad649ff22ad8198e0522062d214a917b431ba08008ca742592177908920897022601990102c84fa059502ea90848090f3d270400423427aed08920424102d0400424f21ae91aee86bc466d0337c0ce2066c0683019f008d09ebb42248256c102c8424124f1e92024f22efd280484b00683211a119be33de24ce8d7b46bf21b0119b40cdf067301a040d0c06720f63a15043dc096932d9b0664195f0afe0b21049e4653a12592804895e0257016b8f3647b30092c9ed943a225b3508f01de61ce71b430fe50e9e42a098048200224ad092c842436890bda18b51ebb4495a4d3467bc76cc779421f8f65c17043f9450d83b84329d15ac8aba195f087e1de50400424f2329d158e0caf42e7217503d4e896b0f5c09278b4987e685af88cf8278a4e5029447ad1149c08ee0b9104f18200211f1154e8402020d018642c1a9620045f2286c62d4149029b41279176e500208008ca7456b225cd090c090e0657a20590c8416810665213c52548139208008927456b21090156c122a0acc049209651575157706ba435e233680ce2066c033e1e8a833d26fcc33e41279119e84684de1a12c0b6ac760c653425ac115e1b440929049e435d235dd0d788cda066f819c419fc0d06033e011a112b65b4a17345aba1c9c8e4f436c836d81c56071802da0b7b82e70bbb8f330bbb82a4167c824f2329d26364dde0bbc8ad643320baa83ba03bcc94e43bed087c3b7a0c180c1603f501d040f120760356116cf080304643225055404d38a5f8495a500812dc252e146e13cd36f50b7e45cf84848635811e0193484964368a339834245b60200c31dc09b00c370bf505e1432a278bd17ac06300318819640cb40e9a076d01df11efe8fff4328a39390e5486d906df01b600ddc0ddb0b4e9d6887dd81d181de49d8007f703fc91ef687f603e8878042f0c787c779410050bc28e4e4ea78729823208d78f0e21524151e1e861e3677920802893e4445822380e6c873a4737a28f8134e05542bff0dda3ad105e14575815d02d3a86ee46efa1b640db806f80727038e813e689f2432926cc8653477d915d6169d43772377d0de286d9036e036f81c9c0e3a3aa11d7708bc8755c3ad805e146eb039383ad08ca646efa1bc518ee063a036e036f81c745c921b6e92113aaf1db10eefa76d10fb284400f3505e14eee22f58eda476d10802893e42f0a15e815ec0740075f83e5c0fb287e003f103f29103c05ea03cd23dd939000b26438621c391c3c86d906dd836f80ddc0dee072b037680e520df60b4e845e41274893b4653223ec0a5c04ac448b92658ed823f3908803cea37ae3fca0bc286544ec3a2bac0ae81da24318019640cb40e9a076d03ffd194c94e62d3b1d800ecba1fd80e8c0fee07bda17851e7487d10e98169d836f08278200a17850f4287fe03a703fec1f5e07c04b4ea1bb91bbe86d9036e01be01b6e0e3a3a470ff243fc076000e8c76060db20e5622f31d7d1e75093e44ab0255ce65c3fb80fec0f7b43e8875b922f28e564396239690db206dc06df037581b6e06f13ad11d570eb121b640ddc0e370e9081005127c893a449da23f811f64e2208028dd6037c039381274893b4653223f80a5c0827442b84f882f0a1b610dbc86d906df039381c761b99194d06d906dd838dc0df4748e080285e1439f03ae81f2e0fa703eb03e691f5e879845c581480130c0b6608490429c104e86d8436f21b641b7c06f80386038ec13e490680d858b2783772377d0db206dc037c039381c7409f344f92194909ac583a286c087e1e6d09f348de89f286eda36f8dcdc1781194e86180657a582117f41caf436b236bd0cdc067106ab0357ca12c1888117454de0f4287fe03f8a148021c6430e1af68d7e466d0337c0d7406862a19049e42f02329d177c86ba46bb21af119b4066e0338834280d620dab067781a241a560d4f035a01b300d940b670e6887394395a05e64657a31bc395e8aba04a5a2e682e9c6f6e080085e04653a2b1c154c0caf4e578582117b40bdb05ef017b8140c91350b750e9a076d01e811fac8fff429015e1835d233681a4c06d206d5871a84fb41da80eb0876e4b0f237591bb686d906df038dcdcdc12790bc08ca742a8872b40bcc8bf7062d232bd395e8564055d02ad81296852205cd023cc0a5089ff096505e045fb941c82f022f6817bc140a16cc71da36561f3a080085e042620262c080844e611fe047e27f10aa6044b85018200212790bc0840902050237811be05e64495252cc6bdc37dc0e025b7a2a5e12d21bac8dda436c836ec0db006fa2677077c077b03a7c1df48eea03bd039980ee2877242a4057812b184b861f948b8b0eed073245c58e9b82f0217990c340bf718b50e9e45c58edb8e388236911b688c60230923483722372d0db206dc036c038dc1be65ad60bc09c54194f15980ace84b84810471741dd4077a03b823bbd0ee294360ace90c385c5821f80f4287f147b7a3d6d1ff60faf0afd10c38e270316917b40caf42f321570a0e44e54653c35ed1afc8cda066f81ae82b408da736630654437c237cd0db206dc072b01c2422f25cf60f3885c40ee10e6642e20e8a8e19a363d0d949501466d019c417366cba194e862e462da30bc3624861e0657a1b491b4e8cda066f8365c0d9c0d7e2193049e4653a35ac0d740d8f05dfa2ef918b68cc602e7232bd127e0da646d3a19b819be0d7206bf055885d5417810bc40bdf0643064a82f02329d1af606d20d98a4a40195e8d774cd72198019be0bdf06cf864a85430ff2897088db8653a35ec0da414050948032bd1e9c86210455053acdf84363d0d948cda033881af09e8c3d391ecc87c447bba3cd93240055e04e501550134e0a2f428526318380c6f5d14fe3dee0c3492a4026912688b4c03bb9170e1de208008b7742592106457dc3bc917163f3a177e9501035d235d90c5c8c5b466d019b80d620d7b036901ad016ce6f1a1de48b8a0fe505e04653a6e8c945c1001093c844904ad8205908481252093c8ca74663012e05d541001093c9b2a0da0a1ae91aec8d77435e233680cdc0cdf03388342819de0d06033e0252d08d088cf44b581141105e12520bc085f005ef85b8832203228196e8bd748af872c82f0a59490c740c772e4908aa04c3181b853f815040eb0875442aa03098db641001093c8ca74657a331c15ac84ae0553a252d11dc4d560bc0996d466d0363c0d9c062e462da32690c988bdf02ff1b1289a882ef932da996f4cb28336833965e32194e86d20a37a1570657c269c52f433681a14252e0bc28a7b053f81504150c075a43ac21d510edc89a7052f2381d0e088e0a436c836d80db80df7071b839581be407080727837f822f2125844f72273c13940bd7427e031dc0a0c8c9f4234829c82bb42bf82df41279096005980b9d082f102d049e49ad1363824f2329d177e8bbe45cd04e4519b4067a06c785bf0119e8c5b425c033182e98252e17e4583a194e9365177d0b9a035e13ce826b0273c5ebc2bf8c63c1001093c93170d8e04a410da48da746d52336819be0ce6033d033781a1e4c320800849e46c7a365919b40ce603360342898c4329d2514316e0bc08ca742f3260fd1af68cc6293904fc0a0d0c0f17af04ee35d90b0f023110848617928b849f237ed0dfc86d906db01bb81b946bd6127c8594484ca1c311c3688a7036c81b700ddc0dcb02562231c46d41001093c95a30b25a11a12d24044c24c30b2e0cb586a1d0c120c1a0306030581fdc1ae043c522bf8130c6b1a35ba8986358b1ac9093d1ada0cb022bf8d4d415242d261ad60b4e9acd83772377d0de286d9036e036f81c9c0e3a072d1aac8200a6b19353285842daf04b8022d064782ef46af50802893e4208811c408e4076e42a485cb449bc6aa90bc0897a04bd86ac13564878603c403c7c0bcc939625391a9a4d411a9982f021f60215493960bcd05e142a4973182f026a710f0c0788078f817991af68d7e466d0337c1a8e06ba06d386790ad046a6035321a3832c105492ed31a380200a3f5d0a9216932db10654436c236dd0db206dc06fd81bf00e5804fc065ba1870284416a04bbc3fac1f9c8afe0d0003ee8d32c1524b4dc18185ebc158865bc155808fc69b2194e8caf430d21b4919b4361e0c5c8d8f4365233680ce20d4b0a46a2ad815ac9a1542a9139186dd8de785cf84b4889e852c8c36a5da5161e10804cd0059187659a5d82f0a18980b22859446030420017d6309e34828cda068f8363c0c5c8c2e0d22a10b8349e68e23276142a0ca88e56072f1602887b169d8200a1785131c04c8051f82618115411d74507a50a06e541781339604f442f899b98369068e10f240ca744c3021f834368cbf195f055915ad087e346d0cdf341d05e14313028fc130c08aa05b30475d0dc88dca46e5a1b641b6c06dc036c01bb80dfc06ec070d8391826ea859142ca22b780a920c060cbd8c2782d80591832a228fc23ae9a07437221870d00c12790d94954043388352c0d7819dc15ad049e46a5035b81aee0ad642ef212c42e741951147e11d74ccf21b91173c06d92c6f049e42f02329d152c054c03ae01e180f940fa60251066502c768d47435225bb119b4066e06bd85add17be0a3f04c3022a82ef40f72424001518c0dc4a70194e8caf424f2329d198e0cc6056b255090962177a10ae28be093c85e04653a18b918b685f10c29213d1198c0cc70348a177919be05ce46a516e582f02347c1b1e09e745ff0c5b82f024a7129c08d0a45ff19038653a5bb03372861a4b1d818782864361e0aac12b20bc085e64bd5835ed0c5c8cda3227093e446301584095885560aed0d764b7506bc85dfa54041aec862e433701b1030d428fc130c11d74bb4a1b912292420222921c322f92127a147e0986045502d9823ae8b464ad20dca849f815480a425bbe0bc284bc051f822a810fc0b6608eba1b911b948dcb436c836d80db806d8037701bf80dd80e1b09baa16510b228ade02a483018238a8c3705f7050a833706b6836901279194e8caf49c8a33180cc804b108bf0c5b8cb6a3368cb542ef932ca4ffa0b883f3a0bc08d8706c781b38277018ba194e8cc603308316d24fc193218343f5e080285e14372237290db20db6036c037dc1c6e06fe0413a13f017ae88ab026c830dc95841785327a19520d9c326a0b8015730b141562868521a191a1e8cda066f833981b1e06ce06bf036a89b0429e80a841f260c60063216fd18c60ddd08ff107f192b436c837b81bee070104ed064c47b5416d05bf417850ca89881428c228e80c2c27de1bac0dfb070781c300e24071a0c911914835d2639c9a8c3da914741ea61ecc8a3a1e9d049e4653a5681188c8cc70b7285ce82e7233686b5c19e9227c4ca232203daa1b0e186a0b6208aa08d904014c50236d80db40dde038801c701cae08274b4e86390c80c29f814f41ee219b40d1f13cf18fd4c7f06314c72c2da8c7bc3d681e9e8f4e4840016c026644ad20ff005e145d782f5d22f205764557015580ba20b0a0455830dc0b448b4642cb216c07e7433680cd84e36319e636a080285e1432a218500c2c0f574959822ac12768837141f05e145eba45e40aec8f4e426c82ab80aa805560455830dcc5a410052664093b447f810781fce07ec4840016c02ca41b646fdc1fc11edc8fd647ad21fd1147405b0057f06205314086d906db037580e1806da06ef04cc89bac10050bc2989807a723d990fcc8a3a0c40a1b641c5e18a046db01b680e2c071c0413a16d017ae88ff02c2189986f781c08c3fc17850e2c071c02da02f5d18ec2dfa175e18630c3681ed10fd887a8451d016c0310286d906fd81c480e340e4a0727014290ba205710c3f22d1915fe0b1e063d8ca686f701c0413b428be080298780517a27691bdc98751bdf04014380a1c090db20db606eb01c480db4093b45a321078413c10052d3617694840238dd1c7686d906df037580dbc59620ae005740b4ea1bb91bbc86f0436c836d81b760dfb06f781c081bf4050a04ed027dc14541e8a0bc085f1027a25e6919b4347e08008d0a4685a1a1919b4066e066f81a0419fe06a2066f05984102c841a302d05e049500ca7866f8d7e8495a5b505df410010bc08d8f436421b250d948cda03370337c0ce2066c067f034281a360d7b0366034180d220d6a06cf81af009e889e748590131030286072080084684467a1060b9143fbc9ff42d9810fc093b446da59203764249d14d6122a194e8caa0331019901574055c055b01779177c97ee0c0203a2c0bc097fb02f321388bffc1001093c88de046f8249c74f41279129697d244af16dc8200212790bc085e205f301391192c040604258252d1734095e04938b868200212790bc0848e0bf18179909c88be6040581018192c5f2e0bc085e2027103a2cbe9c100520f008da43722372d0db206dc037701bb0127491ee02460827876501001093c881644a5a2668173406382f43094b45cd0b8684b90baa8200212790bc084c409a8817990bbc8d7b435f235f90d808b9b066d019b819be0ce6068f834f81a8e0d160343019c813ce8ad644a5a5a04102c884a042589738200217811b1e86c9466d0337c1af6069102f32131027a432585c341b641b6c06ee06f3128682700122029c41781194e8d7b0369032bd2c7696b746a5217c419be069109e905e0489f9775866d06d282f02329d26a210b20bc181799185e062e4b5b948c8653a35ed1afc8cda066f8351c1b4e163b195f04fc0a110400433f034e8b8cc26580aa214a61a3e0d4706c38363c09e88ad64317227f830d423fc08fc4e22122c08ca12ef0401449f217852d26172d049da24e911fe047e0413a2458b9dc100523f824fa0bc28dd646eda1b641b7c0e37072b01ca822f20652490f832285ebc2bfc5ebc2c385ebc16e111e42bee1a148d0b466d019b80d740d7205d50bbe849f21b911b9686d9036e01bb80dd813410959057645570cb7825621bb91bbe86f1436c81b701b7c0e4e071d0396822f20ca6463b031ccb92417851bac8ddb4b2921b641b7c0c760639838dc2d2c2f5e137c205a1094205a1a148d0b466d019b80d740d7205d505de85d589778294a14a9083423de0bc2847e049da37591bb69668436c836f818ec0c73071b82f5d2cd25a5a147e05b209a5a42010c1c11344231122d82c8a2c3c413c1001106c269a0cdc0d721755067a06c78233d1694316e2cd256620800841609a30529429521068268c100113ce841609e50a6e4537a1380244c1a911a96866e033881b100d94061a0c5d04b115ad071c471d236d80db80702037e027dc515c212c40b41228493c216c413c496c20043368685421d810de209e12548bbf492e0d0684350496824a2125914f6122a10ee0438104f0401421e021c8413c29ecb60c329d0d5c06d20657a1880174c2d3a2bbe8a8b0f810400424f21781131404c6078501e381296855a048705368b1da499c8dcc10050bc28a3b04f9a27c909cc09cb287d05c1023b04c6d16e68d76433706b482bf2100824541bb825641730978c2438537c38181c160a4614e70401443d810e8413c4dc449f445f036544cc90dbc96872d270b8b05c507e6832a21ca81cb456fa2d221786112c11a20db086de4b1b246950db20dbe066b0321c1c9c0e3b2b110dbe071d90808b3e8ca7835701b4828062d2e132e099a154f053c02a88ad68b2206ba82f0a1b611b6e86de436c81b701b7c0e4e0396038ec22f216690329258d9194c8c872b0f06dc06ef84ac84d50bd7882e05e182f0a37592ca486d9030883078a1d41b60413c1380137c2aee080285e14833227cd102e0611089a0bd78413a23fc49dc4300a29454d853b4594849dc156856b437591bb686d906df039580e54462e132c5856271a233e127693610e0906dc1b970e1e46df0df685b38b76866d01af10da406710365147c82002178115de0af20b33049e4653a2a58152e2b5a1cac32de0ca886d846dba1b640db80e4e0396032dd22f257f61914483e2c5437ca147658661b6c1c1222684336194e8d7b46bf2336819be0d8f06d3940489cc04f48653a1864a3e41005127c847102390127074fc27284f9410010ab40a7b2c1905510a0509bb04e501f190ab40a7b0487053886070bd7844d8a068487014e112e6884a138f16060bc1143c1e7505e6460da35ed19b41b0a0cd432de10fe1e2a18ec2dee13e693540a0d0c73194d06f84abe86fa86e5a56190db804e6269912e10453846a8200a24f9114e04ac4377237791bbe86d906db01b700df0070206db8209d1396145313df0bbe45d3149b8a818caf85b3134b8ace91d7885e8499c3d0c4ed827304d46080285e1483401651164e8bd742c001620413c499d2b460d7b46bf21b0119b40cdf0673019e80d0c06722b4305e1432a21c310e1c86d906dd838dc1cac072905eba32dd22f20c870ca5040142f0a16200c0c469a08b21415284505e145eba52052b1438de0df086d91cad093e432a21538153e079847d7a567429c289cb04f925040515436d87134499d24264e362b1a233e0bc08d8706c7955186e5a5619291086dc0274134c82f0a1bb91bbe9517436c81b700df00e3a04f9a27c91354433a282a11a20ddc9517436c8272c88c4329918ec2f5e0bc286e446e5a1b640db80e3706f9855285ebc158465bc1b641b760e560394919f85d313fe85cf0cbe85cb817482ef410012a9e1782177c8ba6291b05e0453b815240a900a8a054703bb91e6c87c447bba4e6013ce84f442708266c2f341781280a862e462da1b491b4c8620061f033680cdc05e643670366c17be064a464d214f86434316917b4186a0c44051042d321804109c161a135427ce194e86aa035701b4816540caf43100b4e86b581ae8a9d41b210d94866e033881ad80d7805ce0bbd0c86192d08c62571141818b706d91c17048209690549023f024ed09688dd746db0de68200a1c311c3486d906db01b601bee06fe0413a1350a7a43adc1d9c4b860c42055c0a2307ee03e703f2d25c2475e16cc236e1fb487f603e884b84861c10050ddc8ddf436c81b700df00db7287f14eb45c581dc908c83bbe25382efa194e851a02b502ef9198c0c464657a1b190cdc369a0a4414a21b1e86ca466d019c41a1406bc094e0bbf866d13918a75a2e1c0fd884640f690b9b2723093e432a211900b6408db42b801419153e13f2170e1fca1f9684641ecd0aeb0970a327d28721bba0bc08ba6066522ffc5a7c1fe0a6ec15a8253894ae18b7040143fb0517828f6882745bf81b611b6e86d9036e01be01bbe09f344f92514822a489bb04e782fd81e3414c645ad822a846bc53111f56530a29828f960970914884550235d08d485b10970a15281cf40eb703e901ec10f8487ce42ac81888a58c3368340c1a04495452b52538949748ec8d0a8653a5290195e8da6436a219b80ce20d2f034a149e85d302ef90d748cda0693034b809f410e51ed511bf177d143405df22efd174e50c60bc0856a094e2316918b6868645ed0337c1afc179a114e12b2194e94321b1f092a424b2108840b410050dc88dcb436c81b700db00df3287f05e148a902f5d13e691161c6f140318b5040142f0a5178104e86d8436c81be013e689f248a9230380fa24696194e8d26069701b4809f40caf43108a1f8653a2cad165e06aa4356233680ce20d8f036a04e5462d424f90ca88452026a027cd1be4944f46db02a6c153e06fe0a0d0a0a145509f344f9213988a9410050df08df3436c81b700db006ee06e59442843f87d9885ea17081af691bf177f082749708114823544ab8413c209d135c2f5e10fe3f3a10fe1d861c6e2f5e0db2393a14760a3e0f45087f021f0eee8653a1ae919b44ff6093c8ca745cd939c82f021ab81af6141716970ca74a0b05de86db06fe82b302b1c29c42ca85a5c142115ae28ba08008468425921244105621ae19b44ffa0bf8332a10dc8402086d1416194f140f0bc10bfa0bcd0ba6195f0400424f21164116c4cd22806329e222c1c060b4c8c5a45fd02f682f3419e919f48cda067301b481b2c0ca7462da1880657c1279177e895e092d0a2e0f6d0ca743690caf89380d8f831301c300e424da60802893e438621c390db20dbb036c01bb81bb410e8104f0401449f22ebc0db006ee037a038d8104e84ac421602c3c0bac25de0cd88cde43392336819be0ce606c78369c0d804a4208028580020e016511276870e46dd8dda82e093a282e084c6c9e744d684a5c4e445df41781194e85410984233681a3e0d4706c7813d113ce862e462da17c417fc09fe02f322b591afc8cc726cf070c485f0827864d22f7c30d417049c141ae90d788cda0338835ec0da406ca26d1040143862386d0db206dc036c01bb81b961097104f0b9a0553011d825941279194e931b05df22e9c174c094b4657a343d19cc36aa23921002129690001afd0621195f0a670a450d9646730cfa824f2329d1a1406d226ef0400442f810c840b438991b6c386a21ce209e0e2490f625c3040042188217840b41279194e866c466f2336819be06ba03430369c26360bbe498c894b8613133d849f217100b22936f44bf81304256410051274893b4216023fc413c331c56b4309c2ca442f49484337c1b4e32be198c32be0a924d2e12968476092d0db61baf0ca742e0042f418b6864c43300caf820021704092c892b44778121840b41bf91b6c37ca16ce2dca0d748cda06bd8499c997c337c683437cc4f942e2c130c1092256f06ba435e233680ce20d7b036901b28948423ec49dc12e849d424ad12dc2efa15fc0b870b29040144f9a27c9135609ce104f0ad6429a052284a5a112440b4100510f40873104f05e046bba1af119be0671034881b28990c178119ee8cfa466f833980d220d9604f3a13d10c5c8c5b45ff017c42f34170417342efe0ba832be19f44c320800849e46bda35f90d808cda066f833980cf4068603390233d08d0844a044b92618200217810cd80d7b036904a410d928cdf0348813d113ce899702660205909c4179a0d7486bc466d019c41af606d203650499c948417045dfc252d11d4125a0db090ff12770827423102c3c2d641279127c88ae04638144909588ab704ad094b896a093e849f24b4908c40b0f02d621c511c5486d906db01b901bbc102042600130825641005127c92c208102130009841234025621bb91bbe86d9036e01c481b6e05a042c008278200a1b911b9486d906db01b601c4c082742c0022982d0425682564100520f010a7104f05800b290401420e020ec0a128adf141f04d413e7062e462da1860952433680cf411a208c828ba19b40d7b0369129082f02329d187e062102f3232bd1afc8cdf1b4f049e44bd025ec4a5c34290d0c8d0f466d0337c19cc0d8f06bf036a80bc08ca743172316d0c3005e6430f0caf82a882658250a2b5a096812b21a8e8d4a466d0337c1af60691093384f2892f06c9866d0d47889f0d4785d3894b824f234281a4c094b44fb0225c0a0288ce4695a19b867b433680d5406ae059505a6866d019b81a4c0d2b04fb050182f0230588f7c27cd09f08a3b13b70421102d094b4457881688df8d7b866f8d9f833886bc866f8d7782792211827a41558284414804f9c33681a5c144a0b2886d90e19121f08bc8329918ee1ee20802893e42f0a19510c600631063303ffd1efe87c84921024e923fa24ee08028dd646eba376d0db20db606df01b600e08072a0413a194111fc05710a610401480d093e88ce9080849d2216d1bac86d90dc3040142f0a41f511b486d906e5a38dc0db80bd743760386c0bec093a42160591832a245e4194c865246390191065bc10010bc084e1027001799102c86c046730672836e01cb08bcc17850dbc91fa06df038ec5ebc10010bc088164336219c919b40ce6033a0347c0d80043402f32133027a4245c11f608fe20310654436c236dd234a86d9036e019101c9c072c065ba31c8653418302f3424f91274893b448b823e82564375849d44584348424f90ca8892f047f023e8148c04ac429d225dd0ccc191a13ce91c709e50a6e4886864c866d0d8f82e0117685b3022a846dc16c808c8236a080084be056b2351d1a948cda066f819b00d2209e742180219840b4105840b436d86dfc17850c4c0bd74613a38dd0db21c8619b41aea0cdc34be09ac09ab05eba13a0413c352d0c5c86710d9505e0425f0170815ac8d4746a52352d19b40cdf0338835ec1b3e06ca02f3219310bfc316e104e86d846dba1b640db80e4e0396045e4329426ac413c38dd21fe24ea080285e148c502e2c13e6913405eba26b817e40827436c236dd0db206dc072701cb022f2329a171644da0bc08d474352233680cdc0d7b0677834ac0bcc889e030c0a07836522b590ce2352e095888c6220d0654466b8335865bc31ac0a54913d193505e145eba45288b7c1b64372424f90bc28bd748a921c711c74846106db01b7008d4870206ef8229c1414440e0cdc34ae222e209e0db838ea1bfc86dc0dc1093e4372237290db20db6037701bf8095885560a0d06400bcd040142f0a13501354082745eba1b791b7c38ee0dc886d91c6f08aa08d505560a15093e4235228bd114e056009590402113d0dcb11b705e6466d0d7b86cf219b869d419b119b419d20a028502430c889e887c11288417889e8200a24f91c6e8e3a471da1b640db80dbe0372037581bbe06de22390401449f21be11be686fa436c81b701b7606d803770372c1bb40827449d224ed0838441e0df027ca0db086d90df105024317234ad0cdc1b220c5c8bdf19350d3b466d069c869da3368367412b109f886f046dd8dfa847d10b4849f21bb80e0204ac42b00a2a849da38dd0db2375a187e0c5b450fa363d19b434ba0db21c060df0905a436c86ee849f2272c08c209f2423524335114e0e37471d21b640db80dd606ef824e9122c12b2187c179a0a340622143f040143722372d202886d9036e01b601c6e06ec06f9843341274893b44f9220ec10ae209e2194209e0df013da0c34315e0db20e37219b04e817af05e143090307c5ebc272c27b417810bcc85fe0326219290a8018e20b62408219b40d8f18b709cb13e506e4436c86d882f021828182e179a127c8452041fa11a911f408c6095904ac425d046a824f2329d171e05c80bbd049e4653a1958195c252e093c8fcf03e6094b8200a4270127686ec46ed21b701b760dcb03870236d107416520802841c020f0236d21041652127c88db446d2115008c012b208029087049d21bb11bb486dc06dd8372c0e1c08da442b0b278200a10a4085808da4593a372d0db8386e0bc2861003070bd78200a1b901bac08da4214893a836c236dd0db206dc0372037581bbe093a449da24f911b688da44b3012e825642d780c3218ba16cc0aff0b29040142f0a41310db206d80377038dc104e905a04f9a1844183c2f5e0802893e46f9a1be90db80dbb06e5837681274893b42148245808d489660959040146eb01be0127489f3427b2307810ae103d104f048c04e7024e909ec8dda46dd86fa82f0a1b610dbc86d906df01be01c7609f343088bd78200a1b601bee07010413a27dc09d20461145508a6047f024ed0bc28dd646eba1b641b6c0e3706df82f5d161420fe0802893e446d2236d08c408c7045301150104e84ac46dba1b706efc17850dc88dcb436c81b701c6e0df304f9a13d9180e061217af05e1432a218500c2c0a0e1eaf0401449f2222c088c11aa19be1a1a

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20530 24625 == neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 102 ||| pos 107 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| pos 36 ||| pos 43 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 62 ||| pos 64 ||| neg 72 ||| neg 96 ||| neg 102 ||| pos 107) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20530 24625 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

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
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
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
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b48 : CertH5.Sinz.extAssign p w 48 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (48 : Nat) = CertH5.slot 47 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (47, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 47 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b53 : CertH5.Sinz.extAssign p w 53 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (53 : Nat) = CertH5.slot 52 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (52, true, false) (by decide)).mp ⟨i, (coord (q i) 52 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b56 : CertH5.Sinz.extAssign p w 56 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (56 : Nat) = CertH5.slot 55 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (55, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 55 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b62 : CertH5.Sinz.extAssign p w 62 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (62 : Nat) = CertH5.slot 61 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (61, true, false) (by decide)).mp ⟨i, (coord (q i) 61 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b102 : CertH5.Sinz.extAssign p w 102 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (102 : Nat) = CertH5.slot 37 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b107 : CertH5.Sinz.extAssign p w 107 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (107 : Nat) = CertH5.slot 42 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, false, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b36 b43 b48 b53 b56 b62 b64 b72 b96 b102 b107
