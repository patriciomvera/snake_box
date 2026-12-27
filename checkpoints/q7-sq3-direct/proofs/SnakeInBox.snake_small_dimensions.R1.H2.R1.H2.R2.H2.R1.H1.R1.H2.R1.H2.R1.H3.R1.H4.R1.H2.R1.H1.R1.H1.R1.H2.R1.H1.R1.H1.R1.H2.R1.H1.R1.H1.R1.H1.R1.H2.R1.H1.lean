import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 1275109379) (leaf 2348851203)))) (.fork (.fork (leaf 4496334851) (leaf 1275125763)) (.fork (leaf 2348867587) (.fork (leaf 4496351235) (leaf 2348900355))))) (.fork (.fork (.fork (leaf 4496384003) (leaf 2348965891)) (.fork (leaf 4496449539) (.fork (leaf 4496580611) (leaf 638797008801739530532833755139)))) (.fork (.fork (leaf 9060786307) (.fork (leaf 9866092675) (leaf 13087334531))) (.fork (leaf 10939883651) (.fork (leaf 10939949187) (leaf 13087432835)))))) (.fork (.fork (.fork (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)) (.fork (leaf 1089541) (.fork (leaf 7147429601283) (leaf 11545476112387)))) (.fork (.fork (leaf 20341569134595) (.fork (leaf 37933755179011) (leaf 11545744547843))) (.fork (leaf 20341837570051) (.fork (leaf 37934023614467) (leaf 20342374440963))))) (.fork (.fork (.fork (leaf 37935634227203) (leaf 78582687194285503361908741)) (.fork (leaf 77524764762243) (.fork (leaf 90718904295555) (leaf 81923079708803)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 90719709601923) (leaf 108311895646339))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 8246941245443))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12644987756547) (leaf 21441080778755)) (.fork (leaf 39033266823171) (.fork (leaf 12645390409731) (leaf 21441483431939)))) (.fork (.fork (leaf 39033669476355) (leaf 21442020302851)) (.fork (leaf 39034206347267) (.fork (leaf 39035280089091) (leaf 78624276406403))))) (.fork (.fork (.fork (leaf 83022322917507) (leaf 109410601984131)) (.fork (leaf 83022725570691) (.fork (leaf 109411004637315) (leaf 91819355463811)))) (.fork (.fork (leaf 109411541508227) (.fork (leaf 109412615250051) (leaf 117877573070759544562450567))) (.fork (leaf 1122313) (.fork (leaf 13745036271623) (leaf 22541129293831)))))) (.fork (.fork (.fork (.fork (leaf 40133315338247) (leaf 22541666164743)) (.fork (leaf 40133852209159) (.fork (leaf 40134925950983) (leaf 13745036271621)))) (.fork (.fork (leaf 22541129293829) (.fork (leaf 40133315338245) (leaf 22541666164741))) (.fork (leaf 40133852209157) (.fork (leaf 40134925950981) (leaf 22541666230281))))) (.fork (.fork (.fork (leaf 40133852274697) (leaf 40134926016521)) (.fork (leaf 40134926082057) (.fork (leaf 79790579942186610048679940) (leaf 79791760533807327459983364)))) (.fork (.fork (leaf 79791760605864921497911300) (.fork (leaf 79791760605869319544422404) (leaf 79791760605869320014209030))) (.fork (leaf 79791760605869320014209028) (.fork (leaf 92919001325703) (leaf 110511187370119)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 110512261111943) (leaf 92919001325701)) (.fork (leaf 110511187370117) (.fork (leaf 110512261111941) (leaf 110512261243017)))) (.fork (.fork (leaf 118482109704489460334379140) (leaf 1138699)) (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 85221614641283))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 1155085)) (.fork (leaf 15944059559941) (.fork (leaf 24740152582149) (leaf 42332338626565)))) (.fork (.fork (leaf 24740957921293) (.fork (leaf 42333143965709) (leaf 81000833945388945089052676))) (.fork (leaf 81000834017453136398098442) (.fork (leaf 81000834017453136196747268) (leaf 95118293049477)))))) (.fork (.fork (.fork (.fork (leaf 112710479093893) (leaf 112711552835717)) (.fork (leaf 112711552966797) (.fork (leaf 119691183116071077963448452) (leaf 1171471)))) (.fork (.fork (leaf 17043571204103) (.fork (leaf 25839664226311) (leaf 43431850270727))) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039))))) (.fork (.fork (.fork (leaf 43433863667727) (leaf 81604190059559036492267526)) (.fork (leaf 81605370651179753903570950) (.fork (leaf 81605370723237347941498886) (leaf 81605370723245044522893318)))) (.fork (.fork (leaf 96217938911367) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 82209907429036952849072140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 28039358603267) (leaf 45631544647683)) (.fork (leaf 85222151577731) (.fork (leaf 85222285795459) (leaf 98416693764227))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 29138736029701)))) (.fork (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 86321931657349)))))) (.fork (.fork (.fork (.fork (leaf 99516339658901) (leaf 99516071190661)) (.fork (leaf 117108257235077) (.fork (leaf 117110136316053) (leaf 99516339626117)))) (.fork (.fork (leaf 117110136283269) (.fork (leaf 122108149311589196837830788) (leaf 122109329903209914249134212))) (.fork (leaf 122109330011298504530632850) (.fork (leaf 122109330011298504329281668) (leaf 1237015))))) (.fork (.fork (.fork (leaf 17044108140551) (leaf 30238650343447)) (.fork (leaf 47830836387863) (.fork (leaf 47830433718279) (leaf 47832447000599)))) (.fork (.fork (leaf 47830836371463) (.fork (leaf 47832447049751) (leaf 47832446984199))) (.fork (leaf 84022336846697872777953286) (.fork (leaf 87421443301511) (leaf 100615985504407))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 118208171548823) (leaf 100615582834823)) (.fork (leaf 118207768879239) (.fork (leaf 118209782161559) (leaf 100615985488007)))) (.fork (.fork (leaf 118209782210711) (leaf 118209782145159)) (.fork (leaf 122713866609000723063652486) (.fork (leaf 122713866717090412722577554) (leaf 122713866717090412655427718))))) (.fork (.fork (.fork (leaf 1253401) (leaf 13745439023113)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054144109948558278664) (leaf 84628054252200188107210772)))) (.fork (.fork (leaf 84628054252200188107210760) (.fork (leaf 84628054252200188107194376) (leaf 119307280507029))) (.fork (leaf 119307280507017) (.fork (leaf 119307280490633) (leaf 119307817394313)))))) (.fork (.fork (.fork (.fork (leaf 123317222723171364021371016) (leaf 123318403422882320981606548)) (.fork (leaf 123318403422878472489566344) (.fork (leaf 123318403422882320981606536) (leaf 123318403422882320981590152)))) (.fork (.fork (leaf 26) (.fork (leaf 154) (leaf 2080612379))) (.fork (leaf 1946378259) (.fork (leaf 3959660571) (leaf 6107144219))))) (.fork (.fork (.fork (leaf 2080595987) (leaf 3959676955)) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827)))) (.fork (.fork (leaf 3959644171) (.fork (leaf 6107127819) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 12550643867))))))) (.fork (.fork (.fork (.fork (.fork (leaf 10671579283) (leaf 10403078283)) (.fork (leaf 12550627475) (.fork (leaf 14698111123) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (leaf 15944730714125)) (.fork (leaf 33537051025429) (.fork (leaf 51129237069845) (leaf 33537051025421))))) (.fork (.fork (.fork (leaf 51129237069837) (leaf 51131384569883)) (.fork (leaf 88521223397525) (.fork (leaf 88521223397517) (leaf 86322065875085)))) (.fork (.fork (leaf 121506572230805) (.fork (leaf 103914386186381) (leaf 124527476834463938610626700))) (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 34636696870935)))))) (.fork (.fork (.fork (.fork (leaf 52228882915351) (leaf 34636696870927)) (.fork (leaf 52228882915343) (.fork (leaf 52231030431771) (leaf 86441664369572614550765582)))) (.fork (.fork (leaf 88521357615255) (.fork (leaf 87421577519247) (leaf 105014032031895))) (.fork (leaf 122606218076311) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))))) (.fork (.fork (.fork (leaf 1318945) (leaf 53330676293663)) (.fork (leaf 53330676293661) (.fork (leaf 53330676293657) (leaf 53330676293649)))) (.fork (.fork (leaf 106113677910169) (.fork (leaf 106113677893785) (leaf 125736550106432867944038544))) (.fork (leaf 1335331) (.fork (leaf 54428308889603) (leaf 54428443107331)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 54428711542787) (leaf 54429248413699)) (.fork (leaf 124805644050563) (.fork (leaf 124805778268291) (leaf 124806046703747)))) (.fork (.fork (leaf 1351717) (leaf 29140078370853)) (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))))) (.fork (.fork (.fork (leaf 55528894308389) (leaf 55528357404677)) (.fork (leaf 55528894275589) (.fork (leaf 88255274378863047984037892) (leaf 88255274414894044026257412)))) (.fork (.fork (leaf 99517413531813) (.fork (leaf 95119098552453) (leaf 125905692598437))) (.fork (leaf 99517145063557) (.fork (leaf 125906229469349) (leaf 125905424130181)))))) (.fork (.fork (.fork (.fork (leaf 99517413499013) (leaf 125906229502117)) (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359)))) (.fork (.fork (leaf 56628003282983) (.fork (leaf 30239321546759) (leaf 56628540153895))) (.fork (leaf 56627600613383) (.fork (leaf 30239724199943) (leaf 88859811084653856798556166))))) (.fork (.fork (.fork (leaf 88859811120682653817520134) (leaf 88859811120685952352403462)) (.fork (leaf 100617059377319) (.fork (leaf 96218610196615) (leaf 127005338443943)))) (.fork (.fork (leaf 100616656707719) (.fork (leaf 127005875314855) (leaf 127004935774343))) (.fork (leaf 127550160291364786691915910) (.fork (leaf 127550160291368085226799238) (leaf 1384489))))))) (.fork (.fork (.fork (.fork (.fork (leaf 22542605918217) (leaf 31338833174537)) (.fork (leaf 89462576903014139050622984) (.fork (leaf 89464347826477860678582308) (leaf 89464347790445215167578120)))) (.fork (.fork (leaf 89464347826477860678582280) (.fork (leaf 89464347826477860678565896) (leaf 97318121824421))) (.fork (leaf 92919941079177) (.fork (leaf 128104447402149) (leaf 128152926073696271925018760))))) (.fork (.fork (.fork (leaf 128154696997159993552978084) (leaf 128154696997156145060937864)) (.fork (leaf 128154696997159993552978056) (.fork (leaf 128154696997159993552961672) (leaf 90068884532266470469812234)))) (.fork (.fork (leaf 90068884532267569981440010) (.fork (leaf 128759233702949702855835786) (leaf 1417261))) (.fork (leaf 59927477723179) (.fork (leaf 59927477723173) (leaf 59926403915789)))))) (.fork (.fork (.fork (.fork (leaf 59927477723149) (leaf 90671650296583557193433100)) (.fork (leaf 90673421238059478307651620) (.fork (leaf 90673421184014633310388236) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647))))) (.fork (.fork (.fork (leaf 61026049777679) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102)))) (.fork (.fork (leaf 105015105904807) (.fork (leaf 96218744414351) (leaf 105015105904783))) (.fork (leaf 129966536164050399005032590) (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 129968307114532419996532878) (leaf 1450033)) (.fork (leaf 62126769446959) (.fork (leaf 62126769446957) (leaf 62126769446953)))) (.fork (.fork (leaf 62126769446929) (leaf 106114751783085)) (.fork (leaf 106114751783081) (.fork (leaf 106114751766697) (leaf 92487031319405306755432466))))) (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 1482805) (leaf 33538661834773)))) (.fork (.fork (leaf 93089501971846011145191444) (.fork (leaf 93091568025198314593337380) (leaf 93091568025198314593337364))) (.fork (leaf 93091568007182266614972436) (.fork (leaf 93091568025196665124454420) (leaf 93091568025198314593222676)))))) (.fork (.fork (.fork (.fork (leaf 103915996995733) (leaf 134702859460787)) (.fork (leaf 99517816152213) (.fork (leaf 134702322573477) (leaf 134702322573461)))) (.fork (.fork (leaf 134702859460757) (.fork (leaf 134702322458773) (leaf 131779851142528144019587220))) (.fork (leaf 131781917195880447467733156) (.fork (leaf 131781917195880447467733140) (leaf 131781917177864399489368212))))) (.fork (.fork (.fork (leaf 131781917195880447467618452) (leaf 1499191)) (.fork (leaf 34638307680295) (.fork (leaf 34638307680279) (leaf 65424633258007)))) (.fork (.fork (leaf 34638307581975) (.fork (leaf 93694038668630720082395158) (leaf 93696104730989123407855654))) (.fork (leaf 93696104730989123407855638) (.fork (leaf 93696104703966975552176150) (leaf 93696104730989123407757334))))))) (.fork (.fork (.fork (.fork (.fork (leaf 93696104730988573316399126) (leaf 105015642841255)) (.fork (leaf 105015642841239) (.fork (leaf 135802505322675) (leaf 100617327796375)))) (.fork (.fork (leaf 135801968418983) (leaf 135801968418967)) (.fork (leaf 135802505322663) (.fork (leaf 135802505322647) (leaf 135801968320663))))) (.fork (.fork (.fork (leaf 132384387839312852956790934) (leaf 132386453901671256282251430)) (.fork (leaf 132386453901671256282251414) (.fork (leaf 132386453874649108426571926) (leaf 132386453901671256282153110)))) (.fork (.fork (leaf 1515577) (.fork (leaf 35737953558581) (leaf 35737953558569))) (.fork (leaf 35737953558553) (.fork (leaf 66524816023607) (leaf 35737953542185)))))) (.fork (.fork (.fork (.fork (leaf 35737953542169) (leaf 66524816023605)) (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577)))) (.fork (.fork (leaf 94300641405253634983526424) (.fork (leaf 106115288719529) (leaf 106115288719513))) (.fork (leaf 136902151184567) (.fork (leaf 106115288703145) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 106115288604825)) (.fork (leaf 136902151184553) (.fork (leaf 136902151184537) (leaf 1531963)))) (.fork (.fork (leaf 67624059232283) (.fork (leaf 67624193450011) (leaf 67623924949019))) (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138001260044443) (leaf 1548349)) (.fork (leaf 35738221977645) (.fork (leaf 35738221977629) (leaf 68723839311925)))) (.fork (.fork (leaf 35738221912093) (leaf 68723839311917)) (.fork (leaf 95509714816837451367415836) (.fork (leaf 106115557138605) (leaf 106115557138589))))) (.fork (.fork (.fork (leaf 139101174472885) (leaf 106115557073053)) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 1564735)))) (.fork (.fork (leaf 35738356211759) (.fork (leaf 35738356211743) (leaf 69823350956087))) (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 69823350956063)))))) (.fork (.fork (.fork (.fork (leaf 106115691372719) (leaf 106115691372703)) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039)))) (.fork (.fork (leaf 140200686117023) (.fork (leaf 4362592317) (leaf 4362592313))) (.fork (leaf 4362592305) (.fork (leaf 4362592289) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575921) (leaf 4362575905)) (.fork (leaf 4362543153) (.fork (leaf 4362543137) (leaf 4362477601)))) (.fork (.fork (leaf 792320313167227029817276104736) (.fork (leaf 12953575613) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 17248559295) (leaf 12953559217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 17248559293)) (.fork (leaf 12953526449) (.fork (leaf 12953460897) (leaf 17248559281)))) (.fork (.fork (leaf 17248559265) (.fork (leaf 1109271653573455062324326301856) (leaf 1597507))) (.fork (leaf 54430456635395) (.fork (leaf 54430590853123) (leaf 54430859288579))))) (.fork (.fork (.fork (leaf 54431396159491) (leaf 124807791796355)) (.fork (leaf 124807926014083) (.fork (leaf 1613893) (leaf 46734412161093)))) (.fork (.fork (leaf 42336097181701) (.fork (leaf 55531042054213) (leaf 46734143692805))) (.fork (leaf 55530236715013) (.fork (leaf 55531042021381) (leaf 97926681079912863791333380)))))) (.fork (.fork (.fork (.fork (leaf 117111747322053) (leaf 125907840344261)) (.fork (leaf 112713432342661) (.fork (leaf 125907571875973) (leaf 125907840311429)))) (.fork (.fork (leaf 1630279) (.fork (leaf 47834058006599) (leaf 56630687899719))) (.fork (leaf 47833655336967) (.fork (leaf 56630687948871) (leaf 47834057990151))))) (.fork (.fork (.fork (leaf 98531217785703672605851654) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 127007083520135) (leaf 127007486173319))) (.fork (leaf 1646665) (.fork (leaf 57729259986953) (leaf 99135754527527676485877828))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 99135164195684672269221896) (leaf 99135754527527676485877768)) (.fork (leaf 99135754527527676485861384) (.fork (leaf 110514274869385) (leaf 119310502125705)))) (.fork (.fork (leaf 128107668906181) (leaf 119310502109321)) (.fork (leaf 119311039013001) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672))))) (.fork (.fork (.fork (leaf 137826103662177163849269384) (leaf 137826103698205960868233352)) (.fork (leaf 137826103698209809360273544) (.fork (leaf 137826103698209809360257160) (leaf 99740291233316286277107722)))) (.fork (.fork (leaf 138430640403999518663131274) (.fork (leaf 1679437) (leaf 51132458688525))) (.fork (leaf 59929625468997) (.fork (leaf 59928551661581) (leaf 59929625468941)))))) (.fork (.fork (.fork (.fork (leaf 114912724082829) (leaf 121509793849541)) (.fork (leaf 130305886871749) (.fork (leaf 112713566560397) (leaf 130305886871693)))) (.fork (.fork (leaf 130306155323589) (.fork (leaf 114912724033677) (leaf 130306155323533))) (.fork (leaf 130305886822541) (.fork (leaf 130306960629901) (leaf 139035177109791426989342916))))) (.fork (.fork (.fork (leaf 139034586759936223286427788) (leaf 139035177055746581992079500)) (.fork (leaf 139035177109791426989342860) (.fork (leaf 139035177109789777520525452) (leaf 139035177109791426989293708)))) (.fork (.fork (leaf 1695823) (.fork (leaf 61028197523471) (leaf 61029271330831))) (.fork (leaf 100949364644900102929465414) (.fork (leaf 100948774286038799349235726) (leaf 100949364581849158054887438))))))) (.fork (.fork (.fork (.fork (.fork (leaf 100949364644900102929465358) (leaf 122609439695047)) (.fork (leaf 131405532717255) (.fork (leaf 131406606491791) (leaf 139639713815582235803861190)))) (.fork (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214)) (.fork (leaf 139639713815582235803828366) (.fork (leaf 139639713815581685712470158) (leaf 1712209))))) (.fork (.fork (.fork (leaf 62128917192783) (leaf 62128917192781)) (.fork (leaf 62128917192777) (.fork (leaf 62128917192721) (leaf 114912858317001)))) (.fork (.fork (leaf 140244250521373594172850320) (.fork (leaf 140848787191137255437123730) (leaf 140848787191138354948751506))) (.fork (leaf 1744981) (.fork (leaf 51132995625029) (leaf 51132995624981)))))) (.fork (.fork (.fork (.fork (leaf 46734814781461) (leaf 51132995510293)) (.fork (leaf 102762974708232082422267924) (.fork (leaf 134705007239381) (leaf 121510599237781)))) (.fork (.fork (leaf 141453323896928613806145684) (.fork (leaf 1761367) (leaf 52232641470535))) (.fork (leaf 65427317907539) (.fork (leaf 52232641470487) (leaf 65426781003847))))) (.fork (.fork (.fork (leaf 65427317907527) (leaf 52232641372183)) (.fork (leaf 103367511432038939215151174) (.fork (leaf 103366625961301253300994070) (leaf 103367511432038939215151126)))) (.fork (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038939215052822) (leaf 135804653084887))) (.fork (leaf 122610110881943) (.fork (leaf 135804250415255) (leaf 135804653068439)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 142057860602720521998090390) (leaf 119311441764553)) (.fork (leaf 136903762043081) (.fork (leaf 119311441666201) (leaf 136903762043033)))) (.fork (.fork (leaf 136903762026697) (leaf 119311307448473)) (.fork (leaf 136903762026649) (.fork (leaf 136903761928345) (leaf 142662397308512430458568904))))) (.fork (.fork (.fork (leaf 142661511833270045606740120) (leaf 142662397308512430458568856)) (.fork (leaf 1794139) (.fork (leaf 67626206978075) (leaf 1810525)))) (.fork (.fork (leaf 53332555767885) (.fork (leaf 68725987057749) (leaf 53332555767837))) (.fork (leaf 68725987057741) (.fork (leaf 53332555702301) (leaf 68725987057693)))))) (.fork (.fork (.fork (.fork (leaf 139103053717709) (leaf 139103053652125)) (.fork (leaf 143871470702081848601378972) (.fork (leaf 1826911) (leaf 53332690001999)))) (.fork (.fork (leaf 69825498701911) (.fork (leaf 53332690001951) (leaf 69825498701903))) (.fork (leaf 53332689936415) (.fork (leaf 69825498701855) (leaf 140202699514015))))) (.fork (.fork (.fork (leaf 144476007398866557538582734) (leaf 144476007398866557538582686)) (.fork (leaf 1843297) (.fork (leaf 53332690051153) (leaf 53332690051105)))) (.fork (.fork (leaf 53332555735073) (.fork (leaf 106390194929471083827036192) (leaf 98))) (.fork (leaf 226) (.fork (leaf 6913040483) (leaf 7718346851))))))) (.fork (.fork (.fork (.fork (.fork (leaf 6778806339) (leaf 6778806307)) (.fork (leaf 7718363235) (.fork (leaf 6913024067) (leaf 6913024035)))) (.fork (.fork (leaf 7718330435) (.fork (leaf 7718330403) (leaf 6644326435))) (.fork (leaf 876496006111077417330701516834) (.fork (leaf 15504023779) (leaf 15772459235))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15772442819)) (.fork (leaf 15772442787) (.fork (leaf 16309313731) (leaf 16309313699)))) (.fork (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003))) (.fork (leaf 64328477483107) (.fork (leaf 57731139264549) (leaf 64328745918563)))))) (.fork (.fork (.fork (.fork (leaf 59930162520133) (leaf 59930162520101)) (.fork (leaf 64328209031205) (.fork (leaf 107598678076773038304034852) (leaf 134705812644067)))) (.fork (.fork (leaf 128108474425509) (.fork (leaf 134706081079523) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 146289027247455171178430628) (leaf 1892455))))) (.fork (.fork (.fork (leaf 61029942616163) (leaf 65427989127267)) (.fork (leaf 57731273482311) (.fork (leaf 57731273482279) (leaf 65428391780451)))) (.fork (.fork (leaf 61029808365639) (.fork (leaf 61029808365607) (leaf 65427854876711))) (.fork (leaf 56631493189671) (.fork (leaf 108203214782563847118569510) (leaf 135805726941411))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135805190037703) (leaf 135805190037671)) (.fork (leaf 146893563953245979992965286) (.fork (leaf 1908841) (leaf 66528037642343)))) (.fork (.fork (leaf 62129454243913) (leaf 62129454243881)) (.fork (leaf 66528037642341) (.fork (leaf 62129454227529) (leaf 62129454227497))))) (.fork (.fork (.fork (leaf 66528037642313) (leaf 66528037642281)) (.fork (leaf 62129453998121) (.fork (leaf 108807751456828358694338600) (leaf 136904835915977)))) (.fork (.fork (leaf 136904835915945) (.fork (leaf 128108608430249) (leaf 136904835899593))) (.fork (leaf 136904835899561) (.fork (leaf 128108474212521) (leaf 136904835670185)))))) (.fork (.fork (.fork (.fork (leaf 138004616012003) (leaf 138004750229731)) (.fork (leaf 138004481728715) (.fork (leaf 138004481728683) (leaf 1941613)))) (.fork (.fork (leaf 68727060930661) (.fork (leaf 62129722662989) (leaf 62129722662957))) (.fork (leaf 68727060930637) (.fork (leaf 68727060930605) (leaf 62129722466349))))) (.fork (.fork (.fork (leaf 110016824868412175078228012) (leaf 139104127590605)) (.fork (leaf 139104127590573) (.fork (leaf 130307497500845) (leaf 139104127393965)))) (.fork (.fork (leaf 1957999) (.fork (leaf 69826572574823) (leaf 62129856897103))) (.fork (leaf 62129856897071) (.fork (leaf 69826572574799) (leaf 69826572574767))))))) (.fork (.fork (.fork (.fork (.fork (leaf 62129856700463) (leaf 110621361574202983892762670)) (.fork (leaf 140203773452495) (.fork (leaf 140203773452463) (leaf 131407143362735)))) (.fork (.fork (leaf 140203773255855) (leaf 149311710749391465442230446)) (.fork (leaf 1974385) (.fork (leaf 62129856946281) (leaf 62129856946257))))) (.fork (.fork (.fork (leaf 62129856946225) (leaf 62129856913489)) (.fork (leaf 62129454063665) (.fork (leaf 111225898279995991999184976) (leaf 111225898279995991999184944)))) (.fork (.fork (leaf 111225898279995991998988336) (.fork (leaf 111225898279995991730552880) (leaf 111225898279994892218925104))) (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219)))))) (.fork (.fork (.fork (.fork (leaf 67627683438675) (leaf 67627683438643)) (.fork (leaf 138005152948451) (.fork (leaf 138005287166179) (leaf 2007157)))) (.fork (.fork (leaf 68727597867109) (.fork (leaf 68727597867093) (leaf 68727597867061))) (.fork (leaf 66528306045013) (.fork (leaf 66528306044981) (leaf 66528305913909))))) (.fork (.fork (.fork (leaf 68727329169461) (leaf 64328208916533)) (.fork (leaf 112434676557187077582389300) (.fork (leaf 139104933028069) (leaf 139104933028053)))) (.fork (.fork (leaf 139104933028021) (.fork (leaf 136905641205973) (leaf 136905641205941))) (.fork (leaf 136905641074869) (.fork (leaf 139104664461525) (leaf 139104664461493)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 139104664330421) (leaf 134705544077493)) (.fork (leaf 151125025727869210456785108) (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)))) (.fork (.fork (leaf 2023543) (leaf 69827109511271)) (.fork (leaf 69827109511255) (.fork (leaf 69827109511223) (leaf 66528440279127))))) (.fork (.fork (.fork (leaf 66528440279095) (leaf 66528440148023)) (.fork (leaf 69826975162455) (.fork (leaf 69826975031351) (leaf 65427854778423)))) (.fork (.fork (leaf 113039213253971786519593014) (.fork (leaf 140204444672231) (leaf 140204444672215))) (.fork (leaf 140204444672183) (.fork (leaf 136905775440087) (leaf 136905775440055)))))) (.fork (.fork (.fork (.fork (leaf 136905775308983) (leaf 140204310323383)) (.fork (leaf 140204310192311) (.fork (leaf 135805189939383) (leaf 151729562424653919393988822)))) (.fork (.fork (leaf 151729562424653919393857718) (.fork (leaf 151729341059218685667492022) (leaf 2039929))) (.fork (leaf 66528440393833) (.fork (leaf 113643749955258445950943320) (leaf 113643749955258445950943288))))) (.fork (.fork (.fork (leaf 113643749955258445950812216) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554793) (leaf 136905775554777)))) (.fork (.fork (leaf 136905775456473) (.fork (leaf 141303956283609) (leaf 136905641238745))) (.fork (leaf 141303956185305) (.fork (leaf 152334099125940578825339064) (leaf 152334099125940578825207992))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152333840858011647692439736) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8523849851) (leaf 8389615731)) (.fork (leaf 8389615675) (.fork (leaf 8523833459) (leaf 8523833403))))) (.fork (.fork (.fork (leaf 8255332443) (leaf 8255332411)) (.fork (leaf 935920755438411884356153589818) (.fork (leaf 17114833147) (leaf 16980599019)))) (.fork (.fork (leaf 16980599003) (.fork (leaf 16980598971) (leaf 17114816747))) (.fork (leaf 16846315739) (.fork (leaf 16846315707) (leaf 16846250203)))))) (.fork (.fork (.fork (.fork (leaf 16846250171) (leaf 1252872095844639916863203786938)) (.fork (leaf 2072701) (.fork (leaf 68727732084845) (leaf 68727732084829)))) (.fork (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))) (.fork (leaf 141304224768245) (.fork (leaf 141304224768237) (leaf 139105067245805))))) (.fork (.fork (.fork (leaf 139105067245789) (leaf 139105067180221)) (.fork (leaf 153543024963568506460930236) (.fork (leaf 2089087) (leaf 69827243729007)))) (.fork (.fork (leaf 69827243728991) (.fork (leaf 69827243728959) (leaf 69827243663455))) (.fork (leaf 69827243663423) (.fork (leaf 69827243532351) (leaf 115457138711701987074490430))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 141304358985975) (leaf 140204578889967)) (.fork (leaf 140204578889951) (.fork (leaf 140204578889919) (leaf 140204578824383)))) (.fork (.fork (leaf 154147487882384119948886206) (leaf 141304358969537)) (.fork (leaf 141304224751809) (.fork (leaf 154751987681179281534091488) (leaf 4210947))))) (.fork (.fork (.fork (leaf 4235779) (leaf 4243715)) (.fork (leaf 4268551) (.fork (leaf 4276483) (leaf 4301323)))) (.fork (.fork (leaf 4309251) (.fork (leaf 4334095) (leaf 4342019))) (.fork (leaf 4366867) (.fork (leaf 4243717) (leaf 4227337)))))) (.fork (.fork (.fork (.fork (leaf 4276489) (leaf 4309257)) (.fork (leaf 4227341) (.fork (leaf 4243725) (leaf 4210959)))) (.fork (.fork (leaf 4260111) (.fork (leaf 4292879) (leaf 4227345))) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))))) (.fork (.fork (.fork (leaf 4342033) (leaf 4227349)) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119)))) (.fork (.fork (leaf 4227353) (.fork (leaf 4260121) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4342041) (leaf 4210971))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243739) (leaf 4292891)) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4210975)))) (.fork (.fork (leaf 4292895) (leaf 4243749)) (.fork (leaf 4210983) (.fork (leaf 4260135) (leaf 4276519))))) (.fork (.fork (.fork (leaf 4227369) (leaf 4260137)) (.fork (leaf 4276521) (.fork (leaf 4309289) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4243755) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4210991)))))) (.fork (.fork (.fork (.fork (leaf 4260143) (leaf 4292911)) (.fork (leaf 4210995) (.fork (leaf 4276531) (leaf 4325683)))) (.fork (.fork (leaf 4227381) (.fork (leaf 4243765) (leaf 4210999))) (.fork (leaf 4260151) (.fork (leaf 4276535) (leaf 4358455))))) (.fork (.fork (.fork (leaf 4227385) (leaf 4276537)) (.fork (leaf 4325689) (.fork (leaf 4227389) (leaf 4243773)))) (.fork (.fork (leaf 4292925) (.fork (leaf 4227393) (leaf 4260161))) (.fork (leaf 4292929) (.fork (leaf 4325697) (leaf 4358465)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227397) (leaf 4243781)) (.fork (leaf 4211015) (.fork (leaf 4260167) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (leaf 4276553)) (.fork (leaf 4309321) (.fork (leaf 4342089) (leaf 4211019))))) (.fork (.fork (.fork (leaf 4243787) (leaf 4292939)) (.fork (leaf 4309323) (.fork (leaf 4211023) (leaf 4260175)))) (.fork (.fork (leaf 4309327) (.fork (leaf 4227413) (leaf 4243797))) (.fork (leaf 4211031) (.fork (leaf 4260183) (leaf 4342103)))))) (.fork (.fork (.fork (.fork (leaf 4227425) (leaf 4260193)) (.fork (leaf 4292961) (.fork (leaf 4325729) (leaf 4342113)))) (.fork (.fork (leaf 4211043) (.fork (leaf 4243811) (leaf 4276579))) (.fork (leaf 4358499) (.fork (leaf 4243813) (leaf 4211047))))) (.fork (.fork (.fork (leaf 4227433) (leaf 4276585)) (.fork (leaf 4309353) (.fork (leaf 4227437) (leaf 4243821)))) (.fork (.fork (leaf 4211055) (.fork (leaf 4260207) (leaf 4292975))) (.fork (leaf 4227441) (.fork (leaf 4260209) (leaf 4292977))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4309361) (leaf 4358513)) (.fork (leaf 4227445) (.fork (leaf 4260215) (leaf 4227449)))) (.fork (.fork (leaf 4260217) (.fork (leaf 4276601) (leaf 4325753))) (.fork (leaf 4358521) (.fork (leaf 4211067) (leaf 4243835))))) (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4211071) (.fork (leaf 4260223) (leaf 4325759)))) (.fork (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))) (.fork (leaf 4465183) (.fork (leaf 4473219) (leaf 4497955)))))) (.fork (.fork (.fork (.fork (leaf 4505987) (leaf 4530727)) (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4424069)))) (.fork (.fork (leaf 4440453) (.fork (leaf 4505989) (leaf 4407687))) (.fork (leaf 4456839) (.fork (leaf 4505991) (leaf 4424073))))) (.fork (.fork (.fork (leaf 4489613) (leaf 4456847)) (.fork (leaf 4424085) (.fork (leaf 4440469) (leaf 4473237)))) (.fork (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4424089))) (.fork (leaf 4456857) (.fork (leaf 4522393) (leaf 4538777)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (leaf 4538781)) (.fork (leaf 4407711) (.fork (leaf 4456863) (leaf 4456865))))) (.fork (.fork (.fork (leaf 4424101) (leaf 4440485)) (.fork (leaf 4473253) (.fork (leaf 4407719) (leaf 4456871)))) (.fork (.fork (leaf 4424105) (.fork (leaf 4456873) (leaf 4473257))) (.fork (leaf 4506025) (.fork (leaf 4555177) (leaf 4407723)))))) (.fork (.fork (.fork (.fork (leaf 4489643) (leaf 4424109)) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4555181)))) (.fork (.fork (leaf 4407727) (.fork (leaf 4456879) (leaf 4407731))) (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))))) (.fork (.fork (.fork (leaf 4473269) (leaf 4522421)) (.fork (leaf 4555189) (.fork (leaf 4407735) (leaf 4456887)))) (.fork (.fork (leaf 4522423) (.fork (leaf 4555191) (leaf 4424129))) (.fork (leaf 4456897) (.fork (leaf 4489665) (leaf 4424137))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456905) (leaf 4473289)) (.fork (leaf 4506057) (.fork (leaf 4538825) (leaf 4407755)))) (.fork (.fork (leaf 4424141) (leaf 4440525)) (.fork (leaf 4489677) (.fork (leaf 4538829) (leaf 4407759))))) (.fork (.fork (.fork (leaf 4456911) (leaf 4489681)) (.fork (leaf 4407763) (.fork (leaf 4440531) (leaf 4522451)))) (.fork (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4538837))) (.fork (leaf 4407767) (.fork (leaf 4538839) (leaf 4424153)))))) (.fork (.fork (.fork (.fork (leaf 4522457) (leaf 4424157)) (.fork (leaf 4440541) (.fork (leaf 4407775) (leaf 4456927)))) (.fork (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4424165))))) (.fork (.fork (.fork (leaf 4440549) (leaf 4506085)) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4506087)))) (.fork (.fork (leaf 4456943) (.fork (leaf 4424181) (leaf 4440565))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4424185)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4456953) (leaf 4522489)) (.fork (leaf 4555257) (.fork (leaf 4407803) (leaf 4440571)))) (.fork (.fork (leaf 4489723) (leaf 4555259)) (.fork (leaf 4424189) (.fork (leaf 4440573) (leaf 4555261))))) (.fork (.fork (.fork (leaf 4407807) (leaf 4456959)) (.fork (leaf 4424193) (.fork (leaf 9663807499) (leaf 9664815120)))) (.fork (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947))) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))))) (.fork (.fork (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11274616843) (.fork (leaf 11275427880) (leaf 12080021515)))) (.fork (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 483339))) (.fork (leaf 1531915) (.fork (leaf 1138747) (leaf 1532043))))) (.fork (.fork (.fork (leaf 548875) (leaf 1597451)) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13422362635)))) (.fork (.fork (leaf 13422911560) (.fork (leaf 13690830859) (leaf 1794059))) (.fork (leaf 1138779) (.fork (leaf 1925131) (leaf 1925259))))))) (.fork (.fork (.fork (.fork (.fork (leaf 942091) (leaf 1990667)) (.fork (leaf 1138803) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 9663832080) (.fork (leaf 9866182672) (leaf 83572547584016))) (.fork (leaf 9663963152) (.fork (leaf 10939924496) (leaf 92368640737296))))) (.fork (.fork (.fork (leaf 95667175669776) (leaf 98965710602256)) (.fork (leaf 100065222246416) (.fork (leaf 9664159760) (leaf 12550537232)))) (.fork (.fork (leaf 9664225296) (.fork (leaf 13087408144) (leaf 109960827043856))) (.fork (leaf 112159850332176) (.fork (leaf 113259361976336) (leaf 9664421904)))))) (.fork (.fork (.fork (.fork (leaf 14698020880) (leaf 15771762704)) (.fork (leaf 9664618512) (.fork (leaf 16308633616) (leaf 136349106503696)))) (.fork (.fork (leaf 10200743955) (.fork (leaf 10201751576) (leaf 286739))) (.fork (leaf 1335315) (.fork (leaf 1204259) (leaf 1335443))))) (.fork (.fork (.fork (leaf 11274616851) (leaf 11275493416)) (.fork (leaf 11678146606) (.fork (leaf 12080021523) (leaf 12080799796)))) (.fork (.fork (leaf 12214255635) (.fork (leaf 12215017526) (leaf 483347))) (.fork (leaf 1531923) (.fork (leaf 1204283) (leaf 1532051))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 548883) (leaf 1597459)) (.fork (leaf 1204291) (.fork (leaf 1597587) (leaf 13422362643)))) (.fork (.fork (leaf 13422977096) (leaf 13690830867)) (.fork (leaf 13825064979) (.fork (leaf 1794067) (leaf 1204315))))) (.fork (.fork (.fork (leaf 1925139) (leaf 1925267)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (.fork (leaf 16643981331) (leaf 16644202616))) (.fork (leaf 10200834072) (.fork (leaf 10939990040) (leaf 92369177608216)))))) (.fork (.fork (.fork (.fork (leaf 95667712540696) (leaf 98966247473176)) (.fork (leaf 100065759117336) (.fork (leaf 10201030680) (leaf 12550602776)))) (.fork (.fork (leaf 10201096216) (.fork (leaf 13087473688) (leaf 109961363914776))) (.fork (leaf 112160387203096) (.fork (leaf 113259898847256) (leaf 10201292824))))) (.fork (.fork (.fork (leaf 14698086424) (leaf 15771828248)) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11274616867) (.fork (leaf 11275624488) (leaf 11677319203))) (.fork (leaf 12080021539) (.fork (leaf 12080930868) (leaf 12214255651))))))) (.fork (.fork (.fork (.fork (.fork (leaf 483363) (leaf 1531939)) (.fork (leaf 1335355) (.fork (leaf 1532067) (leaf 1597475)))) (.fork (.fork (leaf 1335363) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 13690830883) (leaf 13691543628))))) (.fork (.fork (.fork (leaf 13825064995) (leaf 745507)) (.fork (leaf 1794083) (.fork (leaf 1335387) (leaf 1794211)))) (.fork (.fork (leaf 1925155) (.fork (leaf 1925283) (leaf 942115))) (.fork (leaf 1990691) (.fork (leaf 1335411) (leaf 1990819)))))) (.fork (.fork (.fork (.fork (leaf 16643981347) (leaf 16644333688)) (.fork (leaf 95668786282536) (.fork (leaf 98967321215016) (leaf 11274772520)))) (.fork (.fork (leaf 12550733864) (.fork (leaf 11274838056) (leaf 13087604776))) (.fork (leaf 109962437656616) (.fork (leaf 112161460944936) (leaf 11275034664))))) (.fork (.fork (.fork (leaf 14698217512) (leaf 15771959336)) (.fork (leaf 11275231272) (.fork (leaf 16308830248) (leaf 136350717116456)))) (.fork (.fork (leaf 98967723868206) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698266670) (leaf 15772008494)) (.fork (leaf 11677884462) (.fork (leaf 16308879406) (leaf 136351119769646)))) (.fork (.fork (leaf 100067638165556) (leaf 12080078900)) (.fork (leaf 12550832180) (.fork (leaf 12080144436) (leaf 13087703092))))) (.fork (.fork (.fork (leaf 109963242962996) (leaf 112162266251316)) (.fork (leaf 113261777895476) (.fork (leaf 14698315828) (leaf 15772057652)))) (.fork (.fork (leaf 12080537652) (.fork (leaf 16308928564) (leaf 136351522422836))) (.fork (leaf 12214296630) (.fork (leaf 12214362166) (leaf 13087719478)))))) (.fork (.fork (.fork (.fork (leaf 109963377180726) (leaf 15772074038)) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 136351656640566)))) (.fork (.fork (leaf 548923) (.fork (leaf 1597499) (leaf 1531971))) (.fork (leaf 1597627) (.fork (leaf 13422362683) (leaf 13423304776))))) (.fork (.fork (.fork (leaf 13690830907) (leaf 13691740236)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 1794107)))) (.fork (.fork (leaf 1531995) (.fork (leaf 1925179) (leaf 1925307))) (.fork (leaf 942139) (.fork (leaf 1990715) (leaf 1532019))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990843) (leaf 16643981371)) (.fork (leaf 16644530296) (.fork (leaf 13422362691) (leaf 13423370312)))) (.fork (.fork (leaf 13690830915) (.fork (leaf 13825065027) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 1925187) (leaf 1925315)) (.fork (leaf 1990723) (.fork (leaf 1597555) (leaf 1990851)))) (.fork (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 112163608428616))) (.fork (leaf 113263120072776) (.fork (leaf 13422518344) (leaf 14698479688)))))) (.fork (.fork (.fork (.fork (leaf 15772221512) (leaf 13422714952)) (.fork (leaf 16309092424) (.fork (leaf 136352864600136) (leaf 14698512460)))) (.fork (.fork (leaf 15772254284) (.fork (leaf 13691150412) (leaf 136353133035596))) (.fork (leaf 14698528846) (.fork (leaf 15772270670) (leaf 13825368142))))) (.fork (.fork (.fork (leaf 136353267253326) (leaf 1925211)) (.fork (leaf 1925339) (.fork (leaf 1990747) (leaf 1794163)))) (.fork (.fork (leaf 16643981403) (.fork (leaf 16644792440) (leaf 1925235))) (.fork (leaf 16644923512) (.fork (leaf 16643981427) (leaf 16644989048))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def code : Nat :=
  0xbd88defa42820ed7af62229dc0eac077e03d083eac0fb80fbf2f6317b5116ac5b186f7301ed1271aded12a8e05e38283639f81e4f092a4663b6e7cbd888a7703ab03abc0efc0eff03d083d181f5607d603ee03efc0fc0093f066d5ed3876bdec4ae36232aecac57b1114ee075603bf01e841f5607dc07df8ebed0c125c6b0fc55ec444bb8ed7af5f23d581ebc5d942e7ca25dc76757ab9088a0e9a03a803ab80eb4075e03b1176501d2e897705ab164991956598644dfd980af52a1d641e8e0faa07e703f58bb28599745ab0eda85dda3319b73e5e9342f202f280c5c066803b017a500ee4897705ab16c61085c52634655db7e82820772af1597718bcc485aa05ab15a881d2c0edf076b01d90bd0e89761d975e722931a10b80ee04e936f3ca14b00ed80ecb6ec2146f41d9e8a6a053727f683b6179d9137f79ce1d940ee62f320edba8ed5d0b865581db01dcc0eca0765a1dc01db6de672f32226fc0a6575f20a58053a2ec128d4adcf936cc767d6fc4bb0a5e52420022eedb73e081604bf025fc098004c1074f03bac1ddc07a003d4dbbaaf23b6c61085c52636f22a32ac0eb0078003ea03f2cb8d61e521dbe0ed6b8b952634655978c0bc80104dbc715b9f03b083a591d368eb76d8c35f3010de1d4abc6a8fbe2e370ed6af19374491e2d76921d968764b8d7046203a603bf81e1e5c6b1dd504882f0fa1d301ddc0782078781e30bb280eca44bb82d58bb076a4ebbb8526342171771808008bbb6dcf97815102c097e04bf8130009820e9e077581e800f5207aa03d70201c080c05e105e395a88af5c89770ecd5dff43ac01f501f9651ef2cebdc23aefc01ff00fc20f1a076313a4cb3af649abbecddde1dbf5dea42d502d5879aa95bd118723b580ec80e9603b817630a2c9760abbbe0ed603b203a580ee05d8c2835b675c0afc08872ec1198084bbdb1884bb82d5ad8c4331d19560a762ee6a19b80ec20f1603d703ef80fd40ff62eca03b9912ee0b56b3155dc62ee3a1ea40ecc897705ab5c70aeceddc4828203b7eeca57644209a5b9f2ed8a16a816ac3cd5476b01d901d2c0b8e2e3d249552b7a230e555d81da514be05dcbaf904946ed4212701d2c89772d8c210b8b8f4580c1d6f5da4076b1768cbb263b3e12ef765ab3ae5c776e3d210b8b6300764b05705ca075d81f980ee0dd9404bb82d58b502842eb8dd0ab7b9e55b9f2184d9deadcf81d600f0007d407e5d9d986558299814ce52636ec3215fa6eec8c3acd0416aadf941826e83c10bae39d4768ba16dd362ebe22d58aa3965a2b73e0eda077303b28aaa0842e2ea222e3824aa8dde43792aaecb09e8ddf06f301da50b500744073704378207c11056baf0a1200c88076a55e5a1aa10d548d5643440345c1a340d0f0693834fc1a8e0d6b0367037380dd406be034f02e6c0928db9f049da2a68175408fa0f4881571791ea7a05e5ba13e13d4c3b2db8e251ad468b81a840d7806be1e1902e6c0928893b423d02ea81734f11a14ec0538029b174481db40ee6076501da91d9687696e89a10b8b8e204005e270af2d0d5086aa46ab21a201a2e0d1a0687835ac0d7c069e1e3834f7c08f2055c42452235c142e081744d50a3aadcfd846adcf82d58b32e5a816e35810b81e6d6dc61dced26345ab010bad40c1001a35ad1bd28e6946a01a2e091a424621391139486e8041781094a368205e097c0e9f03bb01e880f480ece45ab5911828081408140e050402ab015681d9c0eca076b1739dad457176b9c8875828f7dc63874b83a58b922842e28be21dc01db40ee603b421d90b9b03cd5b1fb05de6dcf815f84fa8998013f5a1100648c06ec46eda37790de086f246ed01bb81bbe06f106f301c300e220e2e0737837e81c6e071003a201c581cdc5c942c7ea16a40c54076e6e4b83b9d21bc5c9d42c2972b40ed284cc129a8427827441251142c08da0284824690d388688069f82e6c127684ae023d157e00ed48550026d3c28adcf8aaecaebc076943b5223deafc56e7c4a7846950ed30a6a146a317403b556e7ca4c68cab2e42214e814ec28d603bc03dd81ed65c6a42d5161183db43b981db45b9f2e3da3c380f70d7cc076da16aac7ed36f5b73e057e2be655e5adea81d701d6e0f07b24752634655dc6eaa081176874f01e82be1d6e7cb6fd6a06b1fb649a09105c662e31971811e8d717ab7e4dbe007d5dc5e856581e901f57708eb8b8d8fdb22358fdb2ef0e9eaf8704006e1ea1020088a074c03ac83aec0ec20e9b475baf6c4b73e5c4a03a93712ca4c6cff6af99042eb88109bf0299171187a703b1ab73e0cab2c23210b826645c3f17755b181d2d0b9a02ea28b6820021251b83c89bf05039665cb8465c254463811940ee885321f15a1a711a768688068b81b380da806dc06e701b481b7e117677f559214655d980adcf81d680f00078203f359f6adcf970551596075a03c001e080fcc07ea2c0d0f6aadd09665cb7e8dc0f474d168bac92410010928db9f2dfab6ffd08c408c6046383c381e2c077462c4a14b00a7451bf68de8f1aac89b6469195652882dcf96fdcafeac3ad1dcd0eca6d93db1883bc58e183ae03c1ec77c15fadf4c25d8156e0e9b079501e381e4c0f2f078f59d7882696f74b7c05bb907b501e700ef0075207b3d850825f01e880f496032140e5bd5425f03a7c0eec07a203d2148b078f410011776dbc842b302b380ad00bcb03ac01e000fa80404040702f1ac29410011776db9f2c46225f812fe04c0026083a780ea00eeb077701e801e8e07aab50509bf2dd582eedb73e5ba5456582f2c0eb0075a03c001e080fcc07ea2bea59d9875583bf81f540fb7076b21412184c1001b744880f9b7357c39b73050403b258fd82ef2331d0bd205ea03080337c0ce00ebe075f81e200f1207ac07dd01fa00ff20ffb05e78336c23745b8a455bd8fdaceb960300fe0d92443b8b68f1b702938d4bc75b80ad0287b99d8a8ec1a7edd6d38b6e28462078716ddcb67e8438b69709bf0437810e40ee88f07453b55e5ada7a26fc10de043909c6a343d1a3686880347035e80dac5b62477f03c5c22ed0c3a17768cc66dab2317818be0630031883fdc0bc40cce03f8a668aac0c45d8b6a68fb7b091430e47d7265e90a595796b6896cfe0f020faa07eb5992824a36d1108c40936078701e28b4881dd252568d1b434701b58533d6c5eb6725b35478b83f580fe2d7cc0f75046203c083c1daf981de2b6668faab325092a6d8f225181dfc078443bca14e8b64e0eea45c706535141cdc9a09288b9b09bca343d1a2c8688068b81b400d424f56b6388fb7b4eb58e1429d14e401fbf677a209b6c5a340163a20928db12424e01d81f5142eed198cda9342f202f280c5c0c5e062f818c00c62066903b101e281e2e0f5e07df83f581fee0ffb05df81788199c2a40460316b15137e060a030481fc51ffcdac84244029d8171c559a492aa37795576299e06ef81f310e880a5f086f15d780fa48b9b2d7022ea811f46d3a09289ab114c9824ed370a0d3f435021a200d140d2b035401b401a6e0d8606cf036e808c093f30d2ea17302eeea7990310a13e051dc1e691736053251fb07ba6d5e83ff9a4c6ce20444381e6914cecd7219565aaf03cd36ac0182c86d8436ca1b690d100d17068d0343c1a7ed51e74da9afeb52aa99e2d54a2ea81774d56b369d04006d4f8205d35600d2b06c3836680da0046160f18bba82bb06ab908008d3f435021a200d140d2b06cf0439823041fc5110f4e4208008bbb6d40a2058097c097e04bf8130009820750077583bb80f4007a107a381ea80f5807aeb3bb5a66453b83ab81df60efe03d101f501f540fb707dd03ef8b4e84dfd1ecf332e19ad2ae791f5c86d4430481a200fc28d7a0cbd214b00a640a5b052fd49a820021251b478840a0231023181d34077603bf01e041e1c0788078b02018092c5a4203ba36911137e5a511e9c0f1a8655829d8b49a8b8eb373588c0783b579524aaaabb100e83bd922ec3d6570d10778429cd9de8244113241e34da3d2cef8778ab28283eacfe968cdb2225a342c93229d8a4f459e51e3f053ab24d04016d16a1038b3ca59264655d986ad0eb6444b32e59264655965dcb43e580c2c77a2e38b4005a032c3f349e87754331d0cdd67c60bbc8cc76cfa968611e8d67b6b22259972d0016794b24c8cab2d0721e240ef2d80cb3d705de4663b61f90c200bcf066d81ee5b01859a6460f81732d01549e83ccca28074dce492b3ca59264655d288856581d680f0407a407d581f980fd007eab0fd0bd605eb819b819bc078c2cf721222cc5549e879b56499195765deb3cc84882cf3b67903c2536cecd3549eac89c80759ad41de551b4237e0ca6a28394db414e89b67376e100e040602f082f1ebd7547bcb0fc897604bb82ad80ed859b844df81dc01dae076408cf234fd0d428688068b81aa00dbc0d1606d5845d879e40c5b5abd210b838500e972931a3b281d96b5cf45c71fe9ac460f0783b203b5c0ee0580c2cd028c38b3600e97a4c70cab053b03b981d940e972cd2a2c68b34c8771295d55e583f84ddb83b896689171d36ee6b9ed7cc9bb7074e077503cd80f320f1f4795a9f18a57a853aa4c70acb03c081f58b32489771db55926465596601137e0eda693d103d4b2150c3a0bbc8cc743190319ac56d6611a4f43a5e1d2ed90b2ca58ebda06b53749aa0e580c075303dd81ed607b903bc81ee2c26424a9198e8eaf077f81f581f7607e0049f83368b2b007b4691603c9db118551a1f5f394d48bb25e380da88dab517d2472c0d100d170bbba1a481a5606d0035081ba050c6f572137e053a2c0603ebd183e595044439653c793d6539a4f43b5e1e4e8b8e2ca43b228f718dc40864937de0bbc85ae02e603b5d0fb2a51f450b164a41f6c8b572c93a1c810e448e46437701bc41bcc0df6073d81d041c3c592d42b202b180cc489d642fb0c878200af41111dc883a91853d7f21efbb3785abd42dac92341cc3f15646ac90c1e101f8f63aa7a700ec707ff83c6c0ffc0ffa07ed5851ac89141cc1ffe0f1b03ff03fe81fb5606a1e55639ea0e63b1eb20a89bf0767349e8b20c8caba4d91ec802e605081466e201dab5d4f000f630f3a691603c791d9cd51c2a838e7e12838ae7a0a0205020503814100aac055a07671638c1db40e97076b96385b0a058eeb1cf0784b1d504944a103571c26161b420fe007f2b181057e83a50f36077501e640f31606a09105850b1bb0f7603dc81de40f716146461c0e972c63232ac14ec58c92c6716344b1848f7643f92307ec5ac3f3c1ed6d8ca1f8f092a44a301de50f088c1fb1770eff03eb01f82c625498d8a481f8a19560ed72c5f81fc01fbf61faa51058bb6c3f2307c3dcd498d14ec58b5076d03b280ee361fa0bbc8cc745eb031980f180f7643f922e38c8f5620d19560a762c45154741eecd80c03f922e38183e0660552f839fd0e848dda06f301bb00e000dff28eb0a4b01f348fa666e927b48284086d0434401b501dcc85cc21ef912e2230415f80c15074a085c587f59ac0ae790fe48c0605c72590a92b23ffd7a7089bf2c06237c820022eedb034585142b302b38159e0568020202038178c0f6a4503961481f8cd8684533018243a3e1420436834d7e7cc41fb1b08c842e2a90229d824aa8b8e037921db11bcc3d210a10239b808c086d0481f01a20220a86ce03220eebc3f8c857aafc4331ab09e857ea0d9517c2c26232ade9c560a9b08258462a8e87b6aa8e05071cafd57950a580538053b014dab33c10b8b05607b666e923018b05cd27a0f6905081403a06d043440349c1a7e0d47036701b701b9c06eaab8b0f1f505a029d942c5541d5cf549591eee842e15cf245d90da88dab436b28be90d100d17034703b9d1a5606a1068db33484df95f50afea525642171602cb0184f002701b1625110e052c146a3459879bc15fa6dcc1001177685660567015a00808080e02f002f180fd8d7fe42bf15f5671a43f19110e076c43ca2299c51e2049459402a1d5383432ac0a7457ed42bf11625af988887299b8794820022eed198ccddb42b302b380ad00404040702f181f8cd7d51a0aa361d0d8a8688068b837380da40dbf05dd2316d18b48cfb2af90c06770d050402ad15f15195657cb2be601db0af8e3b6e0afd4e42085c076c2be3215f84d1302d63bb656f60ed845241dcf040045dda2058097c097e04bf8130009820750077583bb80f420f4703d501eb00f5c0807020301784178e20de2b5281e71aeba842e2bc881ec10ecc8b9b2bd12221c0f4a8a0eaf41078e4533b3a183040ae583d900c5b553521b491b4c8d17068d01b141a5e09db02c121185163ceb260a7420de05070886c76b01ec805cd95e180f1cb40a6b6356a88cb0a21f8088207664376237791bb40ddf071d81c080e8819d6086f0508109288cc7436821b451b4c86880345034681a7e0d6b036e037381a4c0d2f049da118508c084ae0457012c408ac2bcd5389b5bc41e768cf6ae5d1964220b52634655814e8ad4ca0de2b6381e390ecc8a0e110d87b20724a0494449523319198ed7224603066b1572c0c5a462db5a9c0e688e6b46ed0377c1c76070203a204378ae56142043682d4f40d100f3b469f835ac1b9c093b4335212b8153e0cf604a3b5bc40ce28f3f454b334f824a224ac4418391b1c7f8e85d113415b3538408bf9e90850810da086d1436921a200d140d17069f8357c1ad606ce06e7034980d540b9b024a224a9198c8cc7449da12b8175405cc07a735b200f50d6ef5a14019a919ec5205054f83cedade20f3f4cb12bdc80aa0070c470da251d1bb40ddf0743038f821bc0671454b0aca864b023e8290412511254ba031c73aeb25113c1a36079da12c412bc046144a3b127433568afe022901c311c348e1b45bd237680ddc0ddf032201bb01c3e0e2b039a01ce81d0c07120717838f8324090de1e4c0f2d01e7e90b30f3d0aeaa4f30488ad550494436821b450da48da6434401a281a2e0d1a0693834fc1abe0d6b036101b381b9c06ea0693035a81aee0690069d81b140db20dca0697824ed1754d4260ecc843874bd351d39854e37198d53900f4b09bf050395a8516ac1d9aacea078e6b3fa14b0155e0a66052d8297c0f608f3f43cf2e7e40f4a860a19972ae589c0e0439110d87b2018b6d6854368a1a281a4c568602e63aed85cda220824a22ee954d49c801d08212a0278d52ad0c1219aa030501ec10f4ad5e542170cde577101aaa77b8053203d2b52ad0c1207b06b36210b866e6cde6ab348538029b01e79a1063cfeacb60f2f078fa66881e4c077403ca03a6c140e565c0df18ecb85ab0ecb824a23319acae0b96ac990eab077d81f500fbc0f67450395210cbd552a8aa5c869c6a09bd64820022eedac7e8ace02b401d600f000404040703e391f3ccc346a07069cab112141016ac56282b1ba1e280f74886f66b90400424a233196a3888c70403012580ef0be2b443781a71a9541bb843440f012a9741d497a4a8eaa4437834b911ee4cba51a88a0705dda3319ac328c5f031801d800f15562eac2e0e96ac050400424a23319118c08c70232011941decbe2b43be21a711a748688034501b381b9c0d6a0cba819a90ba80c9616ef331b2a080f0c822ec076943b5223685796bc7b45433c638200212519868869c469da77510d100d1702d4034fc1a8e0d6b06e702e6c12768baa04b3af2dd108f5066209a559a07b501e700ea4077807b381ee8ab82a0b444bb156907d5a527a100e850810da086880693834fc1a8e06ce036e037380dd455c542ab01568ab8e0b9b83ad0baa023d55a39d7da1730a4f88b9a89ed55bf44bb8ecfaad2145f02840a01d110d87b200da08688069f837380dd455ab2ad610c391d9ed5ad458d10f7e230417307b7549e8767c464987bc0c0611f183c7d0b98527a9b990b561d9f06d043692a3990d100d1706a381a401a764eaaa37f0bbb46632281caaa085e405e50317818be0630031881d800f1405e206671403eac0ccc6c355c8baa0ceea1b391b3c8688034501a700d12cbe6aaf68b8e03cd225d80a640b9baaa705cc2aa88a901180c2a0605cd8a678aaa6079a6a5181f31aad28baa05dd26d390ee48da64d1b9f5982002411535620d3f435026e140d10068a0bbba1a481a5606a80368036e827e607724310a4e3408c28460427c09e4c44f4cc6c51be411612ee1dcaa91609db2a831550112ec0977076b14ab41d2c076c2aa121d90233cb57779e50ecb43b235cf820021251aa2055182a92a1028118c08c7023281268aa608b8e1010a17301734451e89e9201d08bb386883ba221bc507c8d3a469da1a281a2e0d2606973b099f4802eedaa3a85e005e3551f9ddf879482e613e85d03d48b2a49d48d5a47c45da171c35d076450eab077d81f5032f48d7a434401b5022ecc9520a640a5b052f95238a92e54922a49a3c99a9e81f16781245da08008bbb440b025f812fe04c1074f03bac0f400807020302f1ca96a54f342990297c0f1c879e45c754a3aa78b52b03b341e39171c54a303cf352b409288cc65e908508176b006d04368a1b490d10068a068b834fc0d8406ce06e701ba81a4c0d6a034801aa809c488776a5e22aa8150e0a8609c9019a91276d4c8067fa30f80af00b7a44af01731c73c1910192c1105079fa6a40575810de0330a39fd1bb407000ceb2f2d824a233190ab88a1a4286218e011b6f3a612ec0977055b046791a7e8688068f81aa0cb74301aa55c21bd9d0cae584e341a711a768688068b81b501b9c0dbf23792531555d840f90e688e6b46ed0377c1bf607024a6507ce47932e7e43e2c82c81d368eaa55630ea79ae8430e83ba23bd90ef8a021558d079447c72e7e47cf42d3c0b5005a905ab03a58a8140ed6a8fd0d7a435f21a201a2e06d408bb51ad84ed81d981dbc876e43b2150300bb80cc66a1503b2da8248b8e12988297ca85a8e3f439021c850e448e4646ed01bb81bbe06f106f301bb00e000e1f0743037d80e080709038903a381c7c0dfe03a08675821bc09265e822bcb40cc288ef1b0b01da90c88543d03b421530134e0a3f46b5a1ad91adc868803450345c1af40d5a06e781ac40ab889d7054395ec8282950e515743c876e2f040144952331d1594854902a5050dd128e99d40338a103008bcf222162c858a42b8cc3a829901db07864541008bb146b51a2e06a1035e01af80dd0523302ae34f4c78f688da1de52c01824a234a80d4206a4045b0592049dc43048bb43b2d59081da60dacbbfe8d8f068805cdd3d282e210e78984c301818360c17081f21cd11cd48e6b4737237680ddc0ddf06f301be81bf607080388838ec1c7e0e7a073f81c080e2007440379043780ecc53d103b603b580ec80ecb44bb014c8a7bcd1ad468b81a840d7c06e8291981571150c3c3279130a9a78e151ad468b81a840d7806be03740276ca466055c69e98ef282a3412a424a41b39dddc1220171c19d628eb02499124ea92c1af3823bc379e076c03b4a1da91dbc876e43b203b5836b405dc04952331d6c2c53ae42828dc5d1574054902a50251d190e0671422f023f8574c8681378d076844ed01530134e1186461b8321c574c8644051fa35ad0d6c8d6e46b7a1a200d140d1703470347c0d500d5a069501a900d620d9f28d62af2d34400baa0f488877824a23319137e053a060f94a20a5748b1a05cb14ba0141c049469bf212700ec00e9644bb81411f50c2eeda65a43092998225dca6da878a05df8178854808c16436c21b650d100d17069f81b489ed410011776d34629af11625159c056803c001010101c53604244084c508f54cde94dc1a229024100117768816077581784178e1ed229a4337444a62079e4a1021b491a2e06aa036c8305875dabb45225c14afd89503cfea5368b9ba67b0bbb45c714a6da66e8eeb02f082f1c17361ec81de1030582840cfbf462da30b9d1e410011776c589456701e000808529c2841077203b301db22c4c14080a080ab702ab015680ec8077203b301db01dac07686261066ad0e188e1a46ed01bb80e740e86037a037d80e2452ee076f22e9ca60c8b8e05dd23b2d0da093760eea0cd910d100d27069f8351c1b1e0b17a5ef0cc64c90219102840bd7f036821a201b1e06ea058b82e6833f0d270433522ce867fc100109288ba728408205d1734046c0cfc2cd528dfc331d0b380b57295624c24a56f4b3e198e8b4f02d402d580ee40e962960214040a040ede43b434ab10b5c44c20cd5a2e380e188e1a46ed01bb80e740e86037a037d80e2452c8466b030dc8c5e85710bf12311dd4d4331d0ce2c6414312030d82fc48c9a02bd4ddca184d2a683d403f2a6d9c3a6c1e5e0f26a53752b247558be266fec1779171c4d9442c52180295241251198c8b96281694aa6950c2e38765c1da1a548c4c279b90977055b83a580ed807669b67076861d61160c58b54a28a52428cf26d9a17303f2466ee94cc1e500f1d36ce08008bbb66d9a15a00f00080e1ddd3380820021251088c088e075d23a590b523d21117f050402e6076e82e503aec1e1c07aa07db81f981fee527303cc225d8a4ae527a0ee13afb61e334e9828243ad824a234fc1b1e0d96049da2c5ce3241220a4c85259a4dd0d8f058bbbc683b822d580b985266100e90c397d5a1fc488c144c461ef942084bb8770a92b217281d760f0e03d503edc0fcc0ff707fd3459292c414103b85149116ac1dc209288cc668bc82e58a48e8eab077d81e800fa807de07b3a1f85140e060905333254a91581ec00fd80ffe078d03b181eee8a072187d231836a236ad0dac8688068b81a381a5606a1068d9c7e95cf2ec189c6c125179d6331a9d26522e5e0498f1a18b2ebedd984f009d7dc2eed198cd21042f20317818be063003b001e280bc407ba45038182414cc0caf46e3a1a201a7e06c203670467877b4aa4042bf016a008008bb6445d040045ddb47a91796075803c001010101c0f6a43048299a900c1158b23c33191b9c1656778d51f7425c812e8233c900546a321a200d1c0dc70374d07785cd03319a3dc066a46e721a200da0142045ab076c83230175042bca1700cb3040045ddb476912fc097f03ce2281c0c120a661e79a1aa11aac8688068d037381b9741dea3aa8752430494015f13429bd1a3410010928d1be4463811940ef08609053351c285dda36fd1a2e06aa06e50272909c8865a432ca17c817f66eaa198ca1741e7894fb84bb0917a8b251a2834e234ed1a7c8688068b81a380da80dce06dfd1ae8687a346d0d10068e06e381b5a6c7c1b9a6c7c3459928545e80a9809a704ebbc268354235590d100d1a036a0373a6ef514910b500b560767a281c0c120a6626f4010010928bcf1283ba371d1b968688068d0343c1a4e0d47035301b380db806ea06ab145f50ba8064605cd824ed153e0cff55e787a44187e0817667601364d10453ec6634281c0a083b3e7816f3520802892a44df9450d08c40466046781d301ddc0efe03c103c3c1e2e0f1b68b4937743c2415f8141c05aea2c3050405ab351c855b02adc9bd0467aa2a6852c029c829b814d40eea477ba3be912ec5073446d02d58999c8b9a976f514628a503bdd0a62514d42820ecaa6f404678a2893c0209980a8e0515a658c4eb430187c448b561d9504004200b41a50a020502028202adc0ab0055a2842a2d3c0b5005a902d5018a81db40ee743b301db00ee20edf076b01d901dcc077203b423b6d1d2c076e476f216b8a19c0ecb429c8cd1433ac50f9484521cd11cdc8dda06f30379c0e1806f2288381045107c09b604e7a131009983cf103b4b41dd18de0dc75eb7a1a2008dc457e0928892a44cd015c808a2041e42388237c0ed289474637812b80cb4930b1b8f092a42ef266ad8758070c470d237680ddc06ec06f581c180e6806f4038901c940e6450db44cd015c808a2041e42c422c59123608df02bd0251d0bd8cdcd42d09bf68200a331d0822c61644db022ec15ec085b4241015c440748cd60312167d8200a1220a11a0769453701330151c50ab0cd5b0eb00e18870e46ed01bc40dd80deb072781cc0a15e857202b8810452fc489b6045d82bd810b68c472519a169916fee4260bb40588458b215e42e4c1005198e908a460f030680e688e6b439b239b91bb40ddf0378837980e1807110717039e80e20071603790273d9a6a09b60806a14280822883712a2a27b919de190a11b40c6f24838436d0cb4891763f8a28de66741dc8a0f63b9e11b41dd433fb0400424a21080107e091744b39cdd83b6041340ecc0ed68a490cc6432ca19690c8cf5e67c4c905246d5a8be91a2e06a10374267f9344c1d283b31377476dc2eed198cce6a42bf140390bc80bca03170317818be06300334019a40ec0078a07eb03fec177e0ffe68079405d091005391e888a901180c07726823229780fa48a0e28198bdc81fde99d6a059065846e3a1b911b94868803450345c1a7e0d26034d01b041b360d2e036902ee90b980b9b1eae2cbc1e86c29780a6207d243e62bc958f8405cc1fd5092a5eb70196114bc053103e921f315ee4217a09f9a2e9c0da09b4e4344023bc1a6c06ce0248265fc08e0191508fd079a44bb0299c0cb08dc759b321a201a1ea47e16ac1dca0800cea6482693f949ff84ffe2802210209ff48b561d2d040066fe93f8d08140f1627f64db3874f03bae7f1c1d640f033f8e0928cff0424e0f8d629243a6d12ec456446038181865b03a5a9bfa4fe3478b116250a580539053701dd11dec89762483be2b875f01e209bfa4fdc44bb82ad8233c876c03b34de8a77e4fd882ef2331d0c20f6629f26cfc905dda5f049f9885e005e313e8418b48c3e06632f5fca7dcd5a00b98357189890bbb42f082e680b9813f34368a670d0d140db704ed8618836821b450da48da646d3a1a200d140d17068d01a381a4e0d3f06af835ac0d8406ce06e701ba827240d2606af035a81aee0690069d81b140db20dca0697835fda84c100117768acb0567015a00fd007ea02020203a7b6c36996a7a0d1a26fc01b8062d47b480b98040045ddb3c1d9ed88acb0567015a0179607e803f501010101c05e005e302e689eda0c5b462d33df09e5ca131741b049445338502087644df85a9e8d51417748b9b0e0fa24ed12cc04b202ae213c045fc3019de2c10011776cf0044bf025fc098004c107a381eb00f5c0807020301784178e0f4e43d4228389e58078e429c82e689e5ccf4d452f014c41e7e879e63e10bc95180c2b969c6b4f2d4603050810da086d14369236991b4e868803450345c1a34068e06938357c1ad60d7706db81a401a5e0d7f043d0d36008c2a79a43162d2fc0c3084f0045ba2a7c2ae4d47866353c806634331909100a671de10502087640b9b278293c600f3c8a6e278c8316d18b4ab961d76a30b89bf0b49e6a3d0c069e2d0c6f046d050e85cd087901a4e0d3f06b5837380dd4140349c901b450da4868a068b835dc1a76d3a20ed807669e0106b446b521a200d1406d12807049446632f6c1882e414a169e05a802d482d580ed8077103b313bcd0a593bc69d724de89ddf0eda07734d7e824a233199d8686642772a18a420a48daa43450375a757cd1491b8e86e4434401a281a4e0d47036701b500db806ea06bb836b81736049445dda24ed27240a9f02ae2af3c0bcc863627652323819fe8c3f99d948272410b33ac19fe8ade02a32313cca9433191734066a46e721ba10d100d1706e3836ac904ecd6e1af486be46bf21a201a2e0d1a036a037381b9406e09b1f0b9b049da2a7c175c482719ff0400423601224762c10f20f6007ec03f083c680ff80ec607ed01ff81ffe4db34296014e414dc0a6a079ba3e6d1f4e8976274922d58773d0c593da443b202e602e6817768cc6673d064a917b6062c673da1a201a7e0d470353035ac1b9c066a454d8175019ee0c3f7549069c9869049445dda17e09ce28688034e05ddd65ee3b2e9cd70cc646e701ba80cd485d4054da25f9da7893ba710137e89bf84e0126fe9398c0f61380e1776ce57592b01820180e060603d2817991b568d17035081ba27025394c0f4a0fc61e6abe268200216a89c68881607a38201c080c3ead062db38e10974097604bb81564156c119e469fa1a201a3e069203570361c1b8e087611100160915aed64e572d38da19d5381e0b9809db75db040045dda33199bba8566056701010101c34155da80361d0d8a8688068b837380da40dbf05dd2316d0ce8f62217768cc642f202f280c5c0c5e062f818c00c620668033481d800f140fd607fd82efc0bc40665066703ff90fe285aa03040a801861432ba3dc63aed461710b09e6abbfd87f3216aa6f741ea41f960fde66ee87fc87d543098200210266f941001101f37d69bda331a17748b9e8af90408075bb37747634100108140f0766ee8f1a83f64dbaa6f4a33ec19ee116d1775162c198d0d3f4350a35190d100d17034701b781b8e0dab0374cd8f86e5cd8f82d5425b84db8602a6dea25dc16ac4db9078393749180c25a921d68f2b9d7dc30e8ceb28fc90e0490d533590aa638b71420500e88eb80da086880693834fc1a8e06ce036e037380dd434e961e322e6a20a4f3549b723b6e9b727fa61fcccdb702d541d28d00236ad1a2e06a183bd057e22c4a2d3c0b5005a905ab01d909afc84b804bb02ad8233c95bc069fa1a851a8c8688068b81a380dbc0dc706d581ba49b1e0ecb43b723b791dce8c1f198f91fca63d43b9d0ed08c1f05c706480cd5c2eed198cb35b4829019699b08066a4322833dc0bcc8bdf18af0bbb4663218d019cc05e645fb8c57a66ba3018183e0c1e08452c9180e688e6a4735a1cd91cdc8dda03770377c0de20de606fd81c300e220e2e071f839e80dec0702038801c580de4076e476f23b9d9ab28a5e0533814c40ed48ecb669a0769a68e01da59a7204944663335141d96cd3403b52f3c4904e066a432ca2a6c1b8e868805cd834fc97a088fa12774d3b43230196596940dc7434401ac81ad60a0f2691cd3786632f3c4335419c89a62076a450710c6c200c67585258aefb8f6b05190285019249694065946e3a1a200d640d6b05079348c1d969b5a032125458200223dc8ba099fd4dbf028f90843178e141c0cc6668221990150e0c6b032d2371d1b948688068b81ac80d7c055c668622a68a62c1da90a1010bf42620273d09b4076842a714c5824a2331999d686492124019651b8e86880693834fc1a8e06ce036e037380dd4066a42ea02a6c0ab8abcf067fa2a18187e093b447d43bc824a22eed198c8c6f1e789209c0cb4866a46e3a1b910ba806880345034fc0d6406d40375035a817360508905d0b9a03b723b798e2447e725a281da998664cb80ed30400424a231bc920e065863132245d12348dc743722345c08400479034401a280d4249c6449da1ac81ad404140543448aa62802eed198ccc920765b31e81dce8c6f032c2371d0dc88dca46e5a1a200d140d17068d01b501b9c06ea068f034980d7c069103352f870153605d40cdb81571579e0a8602f332085089c04ca056f011b820cc100117768cc6447b930d10d388d3b43440345c1a7e0d4706b581b080d9c0dce035f019a9153605d41e47b122116f4884702ff05788200a2e3847e43d046634a15e815ec4869058b238fd1c8c8dda06f301bb01c2c0e1e1da884118200a17790b148e3f4391239191bb406f106f301cd01d0c0dfe03a08387821bc092643312198598a68bce02fb08d025dfc17790bd886018fe90cc6432201924192e0c960773a19a937768dce45ed01a200d384c340765a2e389874058a4391261d10de2068603a0866182ef215e815ec05ec64348458839a42368cfec100109288cc6450b12f0516d425200765a23dc8dc4cc14464b019a91b9c8dcf437421ba50d10068a068b81a380d384bcd435b035981a8c19fd42108283c11ac458a14754bf00244023dc8dc4cbde03b4330210af40af61e6d921a4512a275a080285de65f8a1c311c3c8dda06f301bb00df80714039a039180b10857202b8810450bd889b6045d8311c6a6685004553090ea5f509d68563115f5663e0ecb447b92f7a3714267897928b8e0765a23dc8dc4cbde03b4315f4978604ea44db3cdb82002153097a08688034e12f3533fab54a4211023581ade964503470367c5bd41ac81ad60a0f0a3d0d1f034e010f108d867f60b1487224c3a21bc40c7806863273076862be99408773a2daa5d7d21a40b108e3f4723237681bcc0e16070f11738663232380c90066a4ddda1ba10c6c0d178c4d064902d712d2896ea0a0e0266010050bbc89d64386237680e6805ec42b891859081805de42ed01bf00e000e16071581cd00e7c074808b9a14280bd88caa070d21c391c3c86ee0378837981c5e07250399037f80e600e4602c422c590b9284710ceb028ad145e849042b082ae80a900a8f15e2a2fa8121e85d223ec0b2f82ef22f380af404cc0507027590e188e1e46ed0379896d08e4602b905888200a1bb00e000e2b0208a1428137604e9470d21c39946686ee0378867581c5e0e7b06ff12d4c14568a2f42a406428495211a033fa0ecb51a32246c08e03533445d0947869f317790d1c06060373065982ef217680a3249d7655c92ca109b848691e6d91e908f46870c4387238798f84461646ed01bc41bcc07340398039180bd88588458b215e40b9284740320c60da58431e8032c404ea4274a16b8158c0ac7055d82afc79b6c72423c022bd816d407344735239ad1bb406ee06ef8381c1c7e0e7f03a301bd81c6e0e670381016298f448cb78f0305de4663a176895b8899e1e6db2b200bd88af6039a239a91cd68e6e46ed01bb81bbe0de606fd8381c0e180e2e071f8397c0e8c06f6071b81c080e8806f20275216210b148ac6056382aec157e0570052ba14a18fae05c94329028988f0e19c60bbc85da0274a1c310e1c8e1e63e1037680de20de6039a01cc01c8c05ec42b881621162c857902e4a1906311c17790bb4099e1e6da17b115ec0485024081cd11bb40e3f072f816210b1485700b9304014495217790bb40bce02bd026e893d24a7902c4238fd0e408e4646ed01bb81bcc06ec06f581c001c6c0e4f073301ce88c3a8704070f117540a9004ea4274a2b18158e0abb0267010459512848502150241c0bb2094742d3216910ba20bff0294b1e040a2529ea125485de42ed0216d14ae8528445d0329817fe0a2602890251d0bb20b4742e891f0da98410051254857002b9128751bb406ec06f581c001c6c0e4f039501cb81ccc0734039d1187508228b5a22ea81520948e085b445d0251d0ba24a58455d8cc798f844a334653127a8cb9c17790bb40a5764fe014a117fe05d905a3a1648164c4a4c63e14a338275213a5158c0ac705134a228200a24a90bbc85da0242812040854090702ec8251d0b4c85a442e882ffc0b240b262519813a915764a2c0a5305da0387238790de20de603980391a426c2b18158e4a24470d21bb80e083dc04513916e8274b1e040a24067a44ada3a3d1bcc1c1608028e070386038fc1cbe19620275213a50b148ac6055d82afc93fc8ca624fe21214090805be0208aaf351bb686ee037c838dc0e5008be0294a16910a2405910593095b82ed11f642e4c1005194c0a57471ba1c711c7486ee0378837981bb60e5606f7039dc1cbc041145ad0216d0c048b460b8147a00275216b8158c0ac7055d82afc8e484780439a239a91cd68dda03770377c1cfe0e7603a2471383b4b211c1d96c95d0773a2368934488ef047b12719082449c844dd0327c64a71fd60bbcc93193810400440ba343d0d100d1f034e19fea30b124a4080285de4663a10450dd88ddb46ef21bc10de48dda03770377c0de20de6071f839bc1c6e0744038b039b8162c850902f62433c13ac8abb0295232de3654125112548bbb46632245d0d388d3a469da1a200d140d17069f81ac80d9c06d406e7035a80d7c05080335217501736093b425702a7c0ab8854105070bdc8875809474229125d892f4058842ba02bd816f495f74325105582ef215c48b0c492d0bd90bbb45f7815e813740c9f02f32162909d4a89c431c832e80e188e1a470da14391bb406ee06ef813101c3e0e860cee21c481c7c055e6e2f05de46559227c920e493845e7015e8137449080200a24a9927247f546ed01bb00e000e2b071b01ce86a66c61d4208a142414acc5d5045d014a1194c0947455d02aec157c05d10275320490ae1185a926a10060802c9082499a10300ae523f60bbcc92b42b8921a50bd884dc039a2376a3fad185892408af6026e0162109d48e3f455d837681c560e368fe7040142ef210450dd88ddb437821bc91bb406ee0378837981c7e0e37073f01c581cdc05884284817b10af20bda2453814a9157721ae11decbe20d388d3e434401a380da80dce03730414857ecbe320cb305de42ed123411bb40e070386038fc1cbe0b1642c4215e40af405c9646f92311198c8e6a439b21bb80de20e37073f01c580a12052a6453a329d18dc0cf609af46268200a24a9198e8aba055d815480aa22f7204eb2c7540ce28947441d010700ba0256e1c560e36039a01cf81d0c0509246092315137404ea455d852882ef217b1133e0a0e13ad05de4663a17681c34870e470f21bb80de20de6074701cc01c8c0b1642c4215e40af405c942f622f68914e052a455d02af80aa40671463f28a2866321910194e8cf6033526eed1b9c8c078dc905de466321578158c486744d3026e809b404dc03b4321a490d6c86e46ed01bf01c560e36039a01cf80a1205ec45ed0267c234c09d6470d238790ddc0de6039c039180b10857402bc921b40a5486440653b1fbd19ec0c67033526eed17dc8dce46038309c0d1006de18af070c90d5092a425a0486a30b0433c4eb410058f56177a0802892a42ed013a90e18870e470f237680de20de6037601bf01c560e360cee21cc01c8c05090294212d09098857002b90104515ec048502e4858a8200b1859162c840c05bf0486a42222b185ee4675a09288bbb466331fc81dce8c6f2413819611b8e86e4434401a281a7e06b2036a037380dd40d6a0284019a90ba80b9b2410a24ed08dc0a9f02872af3c0994179a198c86460647819a93776860679e30400424a233190cb08dc743440343c1a7e0d47036703738102e893b433522a7cf48c10050bbc8cc742ed01bb01c560e4f073301cf81d0c04114284817640ce28af6026e013a914ac8e1a630b2329d0ddc057105ff839ec1d1c0c8605a3a164833d41c30141c13aa0a1214a2171d12a21b8ea8ce0dc90bbb432c2371d0d1006d406d78414817fc179a8f520ecb63ee81da50a620a5a0773a1da9171c23f2895147d903b52297859083b9e8f851e8e175f16de0bbcc7d223da8124121f6f362080285de4238811c00822bb24057b013700b1084e942b8814480bd8852855db8e6a8593895b8386238690e1cb91246ed01bb80de206ec06f581c000de80dfe0ceb4643839a239ad1cdc8dda06ef837981bce0dfb038101bca321415c80ae2432e778e8530029701da50ed4c7a005072f258200a176a3ca417790e188e1a4387316611bb406ee037881a180e68073a07434767865f316d90c9c47820274af36d15ec058863c3814a10854090702ecbdbe8495214480a4a085b445d474284e5c59c90c604e982ef31dc11d0c8e8746ed01bb81cfe0e3723b8817b113740c9f0274a14a5144c32fa18f716ae0bbcc765471fa1c810e448dda037701bc40e74073803a0c7168200a1779198ec73e02f6215e813740c9f02c4213a50ae4041163a8a18f0144c06714294b17550e3886f11cef092a465f239fd0e808dda037701c001c6c461d438203a380a528a5742890241c128e85d104ada165833d4331d0ae20c7b04cf013a58b388dda038001d208e5446ce45f721d010c3206ee0338b16a90e4a0732032745c3839c21ce50ddc06f103a001c662cd417790dd88ddb46ef21bc91bb406ee06ef837981cde0e7f073b01d101cdc471302f6215c636751b40663c1779198e842e044386765110c04400ade21bb11bb68dde437821bc91bb406ee06ef81bc41bcc06fa038601c441c5c0e3b071f81c900e580e6f073f81d181c6e07280733839d80e04071003a201c581cae0e6e2372a14c00a5c0a6703b4b1b583b54283a35f41a201b8eafde198c88f7024621a710d1006b206b583738141e066a454d8325828f43b9d21bc23b542c291b380bd8c5d5064fb36a8663a31ec133c0cbe45f7219380c3219c60da88dab436b21a201a2e068e034e01a841a36737e12548cc7634d215c08ba2332f05ad83b9d8ba0076a62e60142464ea46a162ea826e80ce2854a061b81740166e845204a3a23a80aa205b44294219d809682b2a0bbc85ec486782f68186c464d46338beea345a32ac8d2a0769593aa53ca2e602a380998050a028b2772918ce0468232bb131848d424a91dce90de05b5119f40ed2c5cc0547013300a141dca4475a12a812aedc5e0928892a42ef23319198e85da046d024690d388d3b43440345c1a7e0d4706e701af80cd48cf60338a1528186e0b9705cd819e912768c76025702a7c08f405ec44a3a1764791e857a02290229c38e28c470b4d2bf663132371d0dcc8d17034401a380d420d0f069f1cdf999783b9d8bbc11b615fb2246909188dc7423d01a222f1cbbec5e0412420bbc8cc74386238691bb406ee039a03a180de80df60389019c58c5e857202b8817b10c440c9a72130588630b215e813340451144a827b9083c854908ed0dab06e5041495fb438798c2c8de6023a039188ba318360bbc8cc7439a01ce81d0c05ec62ea86718200a1c311c3c8dda06f301bb01c8c0411457b05888200b17e50e188e1a470f237680ddc0de6037601ca80de80e5a039c0391816b605b445f721621165c0af6441b04015792a13a5157e04dc028c238b90e32871a46ed01bc41bcc06ec0395037a80e720e5b0208a2d6c083c8bee459705b48200212511a1e0d3f1e06081785dda1a711a7c8688034701b500dcc05e64647b35b82bd01888137406510c0505c150872540447b8414943e412320bbc8a0e0caf01330151c09da0274213d11374714a0802892a42ed0162115ec04114473820dc128e85d205d7816610b441a120bbc8cc7473f832f9193e064e0338a1d111bbe0e6b02f62267a2cec1779198e8e860338a1938197c87404377038bc0a30899e0267116102f6413a51c5c0e7f028b2149065f41779198e870c46ed01cd00e740e860338a193851388c7b02f6215e80c44f366153424ee8650439702e64574826e026e8afbc1889c84c1779335697e2438621c3917d6d5d60a0c1da20928893b5c5384e4909640c5b434402c7ca69410010928c4c544630231c08ca08060202812580930078562691149c8ac638684992bdc18533bd55a299212200ec8c555078d241490da88688068f81a481a56087a0230a276c44f433194a6223f2077b22e687a4245444368314c00d10078646e7112a00cd4877c42ea03258da744fcc42de878646e72373d89500688034501df11a3e069206bd01a5010f404604230a22dd7666227a0ee8c52a8a570cc64368312490d100bab2c650b9a8a3d0a6703030301d10542e688a440f1a5f1328074829432ac171c20215e90c4fa85ddb13d88a100bba50b7a17501b9c8dcf434401a280d380d8606cf037187c5689164297114280b7885fa7a4d0bbb42fc864c866321b410da48688068b81b080d9c0dce069d819a9122c85d405bb27d69e934276c0ec8c4f46276a4fcd174f124a6fb4b7c04344036991b9c0d1a037037f9a272a1b410da2b55a034401a281a4e0d267abb0bba50b7a17501b9c8dcf434401a280d383b084bbba1a501b0c0d9e06e30f8ad116e861e02bc014b8e1c410b8331a8916434e234ed0d100d1706e701b490b7c299c1234bd554cbe069ca25dc4c39e483e8f9d7b3e8f871fa39191bb40de6037601cd01c3c679a883084880443c496824a21b411b4c8da74344034680d1c0d27069f834bc1afe19b7454d015301276844c71f139120d480aeb0124c90de024091281157708de5ee404ea44dd318186fda37f91bb406f1037601cd00e1c679a890e8ba705cd05081177686d04ce1a1a20189c0bdb06c782c5cad7c287971ca287e14b428fe7d5a44240fac0414888c00a0e0a1021b410da2868803450349c1a7e0d47036701b701b9c06ea06db8125117768cc645cd82e681276939203352d568407c8a9f112f8cd1417b619d6031627fac1dcec3bc5b9310aa824a22eed198cc42e2219a1b410da286d246d32369d0d10068a068b834680d1c0d0f0693834fc0d4c06b206b581ba81a4c0d6a06bb836dc0d720d2f06bf82e6c1276ba031eae0e39d08a804b11c3682e680cd4a03e512f82f6c17bc05ee1de038f485dd2730817360b9a0b14177786e721ba50d10068e0349034ac0da00d4605dd22e6deae4d474284086d04368a4fc80d10068a1298234fc0da806ea06af43dea1ee441086d5a8be91a2ef5e2198c866a461f02a7d4524125117768cc64a10280740da086d14369241487d5a3b58110d8f4840d10068a068b894c11a1e0d27069f81a980d640d6b06e701ba81a4c0d6a06bb836dc0d7243de0765a82d487be0b9a03352d568407c8bbe05ed82f780bdc333e433f033dc1736093b5c7a2e359c73c2e6e1d3c8eb845768a4a17769ed221d690ed82840a01d036821a201a4e0d3f06a381b380db80dce03750d3a51754047a21e327d6832548bdb3e890bbb45d5011e83eb4192a45ed8ccf98778a01f05cd355a8663218850cfc0cf704b3a7a4445b441493eb08b9a09f9355e86bd235fd0d10068e06d394039d369420871fa39191bb40de603763b0f824a21b411b4c8688068d034fc1a5e093b44571875871fa1c891bb406f1074301d0421bcef32092884b8025c812e812ec0977055701564156c15bc21b021d9012768d3f435021a851a8c868803450345c0d1c06b406db01b780d6c0d6606d581ba420a40ecb42e60805049828a0e05dda3b9d6e4c092744932895408d008ef21b40a22c32548bde031c8a1f85dda313817b606184b00a65d50bf20bf67d250764024a224ed79e41608469fa1a810d428d4648cd818700d10068a068b81a38141c06de06e381ad81b5606e9062da534457a433450765ad64c3fd60ee75db78dc981dbc876843b72249916ae19ab447781c311c368e1e5c89037681bbe0de603b521bf00e280e8603a4038f81c8c10de1b990162915ec243e180c0c1f21898f89a18b434fd0d428d4643440345c0d1c06de06d581ba5d7ec1330151c09cf426d01371c9443cdd1e34097675f704881f1303c68861c89771dcf142055cb01730264af8e67a1c467a09288cc6453b814f014f40a7b029f03ab81df607a003d101f501f7407de07df024b809320666066783b5912ee0b56212c10969085c425f03f0b0ab50afc08871923067651e4c86ec46eda37790de4b32f06ed01bb81bbe0de60386039bc0e500e7603a2039b87bfeb018562584378591607c543e728cfd0b0c0b07050710b1c0fb493f3436821a208570195e1ef5195e07bd30ae10d1005cc069581b401b6c06de17e6811811774862c445382e9946e42eed0bbc86a606af843e9177c0bda1e95217b10c380c9f79b3040047d7307490c080c0e0aab230183400a792445381b511b5486d6434401a280d1c0d2b034e035e81b0e0d9a036801b780dc40dba068d811850ab893f305dd2283808920b970d2202e980fb0c2820793214c04d56063a20ebb078d42fc24a932c2848e048f0247c0dd88ddb46ef237680ddc0ddf070381c441c760e0e038101c400e8810de2135229680f9cbc9815c689478200224a90f8a863a08b71078c128e881744b7a22a8154c3dea648e0f26444383eb90c11074a843a42541f5d0539029d03c99648e1f8684a08c06060f8f8983f0d09080fc28a0e1ef381f3914bc064902ae235e90d7c8688068b81b501b94cd6e84780f26580c2b22c0f9c8a0e7bcf0b8e129888fc80f8a8a0e84550b572118215e8193e09ba02c524584cee41005228e31814208a1c010ae4458a7bce372603e72249914b408ef02ae235e90d100d6b051d21479134c656e0800857e20e9230180c101a004607055590fc286d446d521b59114e053a034401a280d1c0d2b06bd0361c1b3406d0037101ad81a36055c49f982ee983a6a92b03ed21124141c3de703e7214b814b40f2643e2a18e883c60817441f02118115404240423814811ef48580432202b58828889b70623859f509d4863c51390400456d820ac0b008b6b0b650494500ea12e409740977074b01d9049dc10e048b412510ea407781277292b08c30494605aa14b00ab40ab6055582abc8390849c049d3e90820021251835a88c6046381194126c09371e02906d4835e0c5a45dda80740bcc8bf71f42a1a200da0f6ee835e0c5b4615818506fca9b886ff306de5e8f86e0a0908413409288cc66092210b8827a8a77053d814f81d5c0efe03d103ea81f6e0fba07df024b80932066606679062417768ed65495a343d1a368688034701b780dac0c5b42f322bac341241810fb104881842014c80a5c3bec43f0a1f39141d04fa17768cc7479323b590872292b421803d9d1a1e8689468da1a200d14068e0695835e81b0e06d006db01b780d280d3706cf01b5827e60c5b462d228380bcc8b9703ed2309c0c30861c02fe0187817de2ea342d70f80c15fe8f7a5c7c211f97b9e07e1456b01124336e07c560a2226d81176167d53ce813a919ac063c02a4038690ddcf7020802bcdb081382759082299981c3532437bcf040045dda331981e2941b099282ee93da40c5b462d272800ce80cfb0e4aa17f07cc0066a457fa373910540688040ba10800b620b5e7b770494466330460f38c2eed177c4109152a041341774849446632796d14ee0a7b029f03ab81dfc07a207d503edc1f740fbe0497012640ccc0ccf02d73dff8663210b881fa8a7703ee103f87d1e9ca05b880589d2c5c58d21856d4fa81e88c2b062da1b790d100d0f08268ba6cf6943ea8f64503c11f540fce1d993e8fa072a1b790dc08688068d0343c1b4c104d05dd2ba6c6802fa3e17768c5b462d258b4184e061402f81035881b6104d7d1f0efe03d103edc81a884391dad0eae03af3e8f820021251198c904d1f47a29ec0a7c0fba07df024b809320ccf07b3a1f61141c2e9b4687a1a200d320d87036802bfd17748b9702d70f73c16d63de71bf2a1f39104ee1be09288cc65f1302e5809288cc6604fa14f014f40eab077d8bdcc1dac850402ae235e90d7c8688068b8343c0da806c564890bbb5f99214040a040a06050381410156e055602ac100a1177c0bda076b83b3d0bbcc02f42440934c1d9c0eca074b83b680ee00e960773a1dc41dcc076403b42e4943d9040704cb0a1bb10de48dda06f301c301cdc05ec4cd6026dc09d08ada0266101083b4c1001198c8ada100e85081808406d04368a1b490ed2868803450345c09980d0f035301ac81ad60dce03750366c0d8a2db8450782e6815fe866a4211033d80ba810bb44d78209c808e0c56467b828ec0ed48550026d07bdc4e7c2eed0c500bdf067fa2dbc2d941001403a1420431c81b410da286d2434401a281a2e0d0f06b501b145b708aff4211042ed08280827143f0764074b03b2d77a63bf805dd21751fc3c33197f068664033903b5c1d2c05ce200d210b87f123fbc0767a3b281d2efed2802840150767a3a5c1d95004277f0fef208c40e9a03bc2ff181d96a4d303b20100108028bbb476d03b9d1d9c0771077301db90ed0a01d0a10217990da086d25fe22ff8817de0aeb03440345c0ed286b206b581b1409980a0f057fa409c15ac082a085da20f8084004210208a28e808a2047103b52107909b4165c0de9040045dda1b410da286d25fe221a200d140d17068781ac81ad606d40352835a80d8a05e6597982bac15fe882a031c0205d14348420021081421192e28fe7f78876477f10bbb436821b490d100d17036a01b142036179a09103f875f15a88290d3c8aeb068d01b182c0c24a9198e8eda03b803b9d1d9c0771077301d900ed0a8d40765a3b79346c39250cb0a1bb11bb68dde46ed01bb81bbe0e3b0707038a80e920744086f019c5154e062405652152473268947434101938095c045e04b7a1da911de29936e6513f34575334c9de987725177493933bc73f78474b01d9017769c8005dd28be80da485e6468b82bacb064fd147ee286de437021a201a340da67d41040045dda33197e9e1bbb4335271841b9c86e84374a31590d100d170347017f01a3e069c06c381b401a2c0d46074b02bfd0b028bba441502e6c7ea63e2b19910ecb82002122010ec84052c8b3f4a434401b401b6c3e2e17750bbb436a01ba80bcc8c3a7c750cc65f950fcec18ac86184e30a36dd0cf8068a03688bba866321b790dc08688068d037381b4c066a433e0bba9f75afa44080084945f862231808ca37e67e510bbb5f1a0cc685dda33197e2a0c5b462d2728019ee0bf71f8da1850185c05e64860ba6a8663219a937768dce461581a21bed433190dbc86e04344034681b9c0da605dd219f0a7dcfbe87e0886de437021a201a341d1f0ef7916385dda316d18b49ca005fb8fa3d264a0c2b06170ec6c5dd42eed198c84b908cf258210d428d46467b82fdc1a2e068e0b2c836ac0dd213c218b70bbb42d70fa307d4c8ada1f48817307d283eab42170fab418b68c5a46138185017be0c2b02f8818707d600eca076b83a5c0ee00400476d03b9d1d9c0771077301db91dbcbe935bf8212e012ec055908cf23b2d1a7e86a15aa2829d80d100d1703b421ad01b0e0d1619908141415fe8ecf4211068d8102eb98b04138287c3b4cd77432b2119e768d06de5f4a9ed28e66016091b0e8688069fbe9685cd017307d2e3e9b7d4109771e90bd2585dda33190da80dce03753e76834401b7818b689db7ab513253875119e28411a04233d09777aed2b9675e50a3f0a113e351e90be8d95cb0ebedf1ccf49474b41001092888c60463811947caa0b9a7d030bbb436701b50210816f217768cc65f3821b790dc08688068d01b501b9c06ea06d3017990cd48c3a02ea02ee9155c33fe198c8c5a5f3406eed0cd48dcf434503679f1ec2eed198c8cfb061d017991b54868a06cf0b7785dda33191b0e86c543440345c0da80dce06df8179957a019aa17340cc65f248316d18b4962d06158df950d1006ce06e70df90335433190dbc86e04344034680d9c0dce0375036980cd4b7e41f1e216f90af8bbb855702edc67fc175067fce7e01e540f1e07753aed84bb8e96867b82fdcdddc2eed198c8c6b0637336c86632199019f6426a0800849444630231c122e1dd209288cc642d702e587c368977055b83a581dac07647ad115780801049446632f72914ee053c053d029ec0a7c0eab075703bec1dfc07a207d503edc1f740fbe0497012640ccc0ccf1f0183c995f12c2127bfc3def42170be2416d4b9760a5805390537829ac1ece87c543e72281c573cb24f0860265e909c00d7a434410d482e602e5c0fb0af891ef403d9d14ccb9c6137ef79a0a32f4627bb88b6a1738ab97514bc053103e721f15141c2ef25e570fae5ee6a1a201af406de02ae2316918b68a5e061381f39141c3d1845b50bbc96dbc343c16d42e9b5cbb0400424a2f6d9118c08c702328f6dc0b983db31e6bbdbb8663a3a1da95418980e50073c514306de1bf2a316942dc730a0a081d927b60bdb11e968e9686d32e84d5f04141074b42e683da405cc1ed1a1b410da286d255f021a200d140d1702ad01b51eca42ee917363d8849c921ba10d100d1706db0371c1b563d916ba705de4663a2f3c19b6e4921b9c0db706e53d7585dda28180ab4065a59ada18d80bcc861805fb8c568663219a90cf80cfb062d215680cb28dc743443b5286e721ba50d10068e036803519da3431a833541a840dd099f60a08de6e198cb35b432d231a80c6c34270cd51c5c0cb50dc746e521a201a2e0d3f03693b46825c812e8156cf44e14beaf1e0d388d3b43440345c0da80dce06dfbafd844f38f8824a2e86049dc186157449c6146dba30e9d8fc2eed198cbd4005dd2701c7a8a8688036f0371c18b68c5a432ca196919cc0bf705efaa4d8663237380cd48ce708be1ee4866321b411b4ca8c90344034681b9c06e051793d344304863c51ede8076209a201d02e60f46d14cc075203bc35d49e90817307a4ad74e080084fa44fb2211c26c4a3802004100109288446044708bf8695a34bd0d100d1a06e7036990b7c414879ce3cf142df04944663229ec0a7c0efb79f104944df7893b855b046790cb090a91a7f04005e84016c915be88962b690400446f22258104e1186080289274a07237ed1bfc857206ed01bc40dd807220208a2bd82c5424b80932066606678c8187b3c2999468cf3948cf437390dd08688068b8371c1b56424217340b9b033522a7c49dc1b415cdc1b4a1a7e86a146a321a201a2e068e036f036ac0dd2f0de0af4162a080290d80bbd09ba0c05396d09d3068806e7216f82d5279b824a233190a9809a71e198f2ed0d100d0f06af81ac81ad60dce1e0ca283c782e86aa468b81af80ab8854402a2824ed0cd4895e061f89f78354035e80dbc3c35138d0cc6447d0888451fc10050bbc8cc7454702b296e2e84d00268810450bd88afb1e4eaf26008e0050a0517212410c780cbb065b8215c0ce28d070c05092a44a3af045154c0c37370f0cc742a482b290aa0055204ed019c5186e45922f82ecae0928855c454302a1c1276939212cf08da78f706243789040144952331d154c0aa704a3a19c50ba20c37033d2256d18ecd7560928893b59848cc4408f40baa048ba1a7117340688198e3c46824a224ed08d40a861e318f165131e04c808a881391225686a8454d957a866324f811a1e8d1643440345c1af406e802ae22e7dda3c27290d5286aa46ab21a281a2e0d1a06b501af80d3c28aa0a190d3f4350a1a201a2e06a8068b0653927c0af2a08008cc64272227290918869c43440343c1a8e0dce033522a7c0ab889674cdc9a3c82d48f00cb04415710a8af0ae134ef0920d508d564344034681a1e0d3f034f32f984c702778234c315e779604860a5104e45d9884f9869fa1a810d42868803450345c0d5006b6068b03598141ef05e0d640d6b666b040042722688014749c2802103b1e84952331d0e000e860e3109478234893b82a60269c8c4c36ad1a2e06a103743bfd9dec0cc682ea153f9bb48c5b88bb214c866d086d648a513e0824a233194d028bea177485d46fc30494546ea343d1a2cb42143440345c0da006a1037404e4c50c624ee0ab4053207b503d9c0f74079c07b781ed90b543afb42d5018281ece07ba03ce03dbd344c16a80874cd620fe285aa548137100e5022ee90dbc85d42a8106d0436921a201a2e0d0f036a01b15aa64ef0c33141940294c33190d7c0ceb0ab90a671dcf19c2198d3bb544bb3bbf863bb572836c2774836cc33dc316450810da0868803673bb98802a2ea9dacc2e681736100549c93b5983ca26698776289770ed93bad1dd707ec90900494909c9420865582e384a620f8e5dc583da9140e0a5f024a2331976b01420436821b451b4c86880345034680d9c0dce0693034bc0b980b9b05cd040150cd49645054f82dd90ed8855c44af01509c73c26fc182c86d9468b81b48a10433190afc060a192b23da90a743b501db68edb876a61420436821b490d100d17069b01a981abe06ce06e701b1466a6bb6929f70b876dd905040ed9042e19a9a361d65181b1609288cc642ea016e916ec8644067b8325819f408ef174f23e7909b0095e04fb8cd5c3df411e85bb435e91afe868803470369cf61cd4d43b642e6c9c9420e88b9c25dcb1e433191a7e8d46434401a381af406e90cdba2a6c3354ece424a41251198c9ed2062da3169766a0c2e061f019a91b9c8688036802ee9173645e617748b9a33ab0c5b4617195982a619b78f641ca09aa404009d7b0dc45cfc43e6d1f4e854233410c5b46158316d18b48c2e061f030ecdddc120411feaf36284093251b88396f88568c5a82002205d217021de17768cc642f326eed54841b52107e259e1a1e8d16468da1a201a2e068e723d0734070f010050bbc84ea546909d6844f04618349034adc73c343d1a2c8d1b43440345c0d1c06de037401b5818b6b76918b52b961d7badc403dc6d05a75ea93252841379e076703b2875da8f471d770e7e07954de7876d4eba10ea03ae95bcf0e979cfc074e820022eed7592856205070eb3972be897e04bf81e840f5407ac03d701e71138ca8db15cf210e414cc0a5b052f81e390f4a87b0479fae7e43cf43b3d0ecc3aca1cfc0ecb89bb354b85ddae85c74d23a0045df02f6874d6b7a51bcf016b83da41376062da31696f2a0c27030a018700ee23a6e1d37a26fc28408ed71d3801dc00da0b53d034401b700c428cf615fdad04474f88ee61d4d0edb824a214b00a740a6e0535015711f4e8f9b4543064f049dc1005198e8ede43b723b9d51a8076845ab85f893df089b702bd01c311c348e1e46ed01bb81bcc06ec072781ce81d0c0e8e07230180921bc067142c4232dc0a9481566fe0ba75076f21db951a8076845aba3f782ef2331d18cc0fff546a191e82172bf59aa58ecf9aee93eb836826811a944e57c765c1b79d08410011776897e04bf81e840f5407ac02f081e3951b63a3c0f391420424a21b410da286d246d32369d0d10068a068b834680d1c0d27069f8357c1ad606c20367037380dd40d2606af035a81aee0690069d81b140db20dca069781b801afe34e94e8eb5098e1da12510da086d14369236991b4e868803450345c1a34068e0693834fc1abe0d6b036101b381b9c06ea0693035781ad40d770348034ec0d8a06d906e5034bc0dc00d7f1a84a1d9969d2892b025938e785dda122073f085e174230d1a03701ee48f690316d18b4ba0946632199019f61c3a17750cc6433a1c618f690508118b6b9fa38750494449da1159c73c7b2018b6b9fa0e1d071850ba82eea0ce8331a171cab1a72deabf542170e7b90a580a7615fd07b2018b4b9621dcf1ed2062da3169184e061c1ae98e58857d2b5e50a1021b416bba0688069f81b501b9c2bd2076503b381db40e970767a28381dce8ee603b803b5c0ee2076e424a224a9346c3925076f21da173528dda0376037ac0e680e860cd60437833cc8e1a470da1bb81bbe07040389038f823d0840142290152422c889ee4565213f013f6099b04cd059f52fc4841142e882bec10b6891b12b7092a4663a1c301c7607460cd5a66b10cb80cbb032f039a91cd686ee06ef81d240e883993056522a98154e09475914067184952331d1574054902a50251d0ce28baf0d09092a45470133072ec09ee422901144128e845e05530e5ed1bb4070c071d827590cbc2b2a080286ec038a01045136c14020e22871246ed01bb80e680e1a0cd609d69cb48e5b1cb44291c515c7b4818b4b9621d2f395f1d9539651cb0ae57c3b847b4818b48ed75bcdb8dd9cae23b693da4379b1c6e8c5a8200a177971c884c204c30261c1e9eb92e1ca8214b014ec2bfa0f630ece5ca183ce9573c938d4687a34590d100d17036801b780dd01cc218b50a0e04e7a1c311c34870e46ed01bb80de2070006fb01c481bfc19d60493a16b83da40c5b4613813d1230c8a8e6c2d042e15cf03ce9110e07a65bcd8ece8208a276808a2279e346c675a0bbc8cc7430881848184c0cd7721706de037401b58a68c34ad1a5e86984344034680d1c0dce06d301b8552ac1c310e1c8dda037881bb00e000dfe557907f44de38fee8200a17790dd80734039d010450bd8908a057d026ec3014349d0d288688034501b400dbc0dcf54ab0400445fa1185107e22de0928893b5c73a7d6408a809af1c7501571147e32d00a8d0aaf1c732e39450f4e1c42004283ccbdc2968284416b86f4e857e0f69031696ba638d5466322e681736351d0e61219a90cfce22608a8e1b60ee238cf062da316917340b9b719d0a761dcf351d024a22eed198c866a4e61230f819f60cf7061d019f80da086d146d3a70e90d10068a0347017c417be0d0f069f8351c0d6406c20367035a81aee0d7f049dae28c0ab885465c55014393dce14220800846e0f488817836f21b810d100d1a39810cc6462da316939848cfb067b81b410da48688068b834fc1a8e06ce03480125117362bff449da7a4410f68a5f052d83b9d1dcc076a55630769824a22eed198c86d046d32d77438748688068d02ef81a1e0d3f06a381b080d9c1392069781b8012768c5a4fac833dc16f49e910af108bf596c846082970296846f41001102e88b64413820ac230c1001092888c604638119008ca0788078b02018080a0496024c0e1140ee889761bd9817301e34b7e5434402e681b9c37f946dfa345c1a7609174296014c80a5c053003bc21df11dec8a0e667b04881c1322ad80b9837e5434402e681a4e0dce1bfca36f91b7e86e04370a1a281a2e0d1a0347034980d200da6034c02278177499d503b2222fd08c288b7443d21384ee741d9117768cc644bb817306fca8688069381ab00da80dce04eb82e680cd4b7f946df236fd0dc086e143450345c1a34068e0693035a81aee069006bf036980d30089e05dd222fd08c299d5067f022dd10f4855c4ee7245780a8c84e002f3218e428742eed18b68c5a4e6121b453874868a02f802f7d53fc10010928b7a7446301194100c0405024b012606fb689770ec90b9a6fb50cc6467d833dc5bbc2eed18b68c5a4a688af4842c018860b98df5217768d9a06db01b7818b6b7b50c310764500e8df010da086d146d32d7740d10068a068d0349c1b9c0d26069781b80113c0c5b462d222fd57a422de17768bba50b7a2e680ba80dce4344036680dbc0c5b4e30a2f7c0be016ca14ce0917434e234ed1a7c8688068b81a380da80dce06df81b989a1cde500b98de9214ceafea6f42897604bb8ecb9bcc2de6c1e56937605cd84de4f43c79c528409a3b52570ecb476da4dd851ba79c609103724425c025dc155c0559055b046792c108d3f435021a851a8c861c034401a281a2e068e068f81ad01b0e0db6036f0371c1a9c06b6068b036ac0dd20c5b49a18af481dce8a761bb48d73d141c376c077301dc5bb5410b820b456f66ece3b6e17769c82198d040045dda4169664205cc1ae7a68d80ed0b6ec1b9302499124e88ef02340dd38335819ab4386264811bb4064403760a4b00ed4b61b147f040045dda1cd11cd48e6b4737237680ddc0ddf06f3038ec1bf40e2a03a481d100de410de149608d180ed487695b990243d107c0876420a0287d17344fd212548cc74553025a8096c0aca428021528134c0671451fa1910342437ed65eaa6da6e44842e57e9366003f801fc86e0a07b655cf250810da08688068784e35af44331d13ce89ee456522769186e59da28408bbb466321b411b4c8688068d01b501b9c06e0062da720862d414e4141c37004ceb268d9b7fcdbf01fcc8b9a02e62bf885dda3319346c201d0a1027b200da0b5dd062da31690d100dce1b76a7b8c185446326dce3f6e36fa19ac14db024996d4a249e125487ee5b58a66b10e688e6b4737237681bbe0de606fd838ec0e8806f20a1027b20468c10de149601b411b4e8c5a43e421f410d10068e1aef029681a7e0d47036101b381b9c0d7f07bfadb00128e84ae05cd9041824a22eed198c84a402a4824ed15948a9a05d501571150e1c3a433522ef819ee7bbe4a6229b604932249d2840b5de07bfada813356b616470d21bb86fb4100512548480024105798db7410051efe99ab4386238690e1c992046ed01bb80de20644037601bf00e2807340743037d80e240e7b03a08a4b021bc06625b3c8d9f5081808df0ccb8243d095c0aa60a1027bdd0da08cf62af508ee42a4827b93d90596e080285de44cd0266c082288ee42f62321d136c042a025202fbc19340c4703390140128409645054b81b410d100d3f06a381b080d9c7bfa08008bbb5af281730284086d04368a36991b4eb5dd0e6621a200d140d1a03470343c1a4e0d3f06a381a981ad606d406e7035a80dc00d7f14958316d18b48c27030e0af4857cc0ecf429c828381dcc076843b881db91dce9a360ceb0d8504a6229b60cd5a1da5124c8927438621c39324088ef0234037680de20644037603a180e82292c086f019890ed48c67052d0d8652b56842105fd09af85dda287d0be2cd0608a4045111dd19ac430601cd11cd48e6e46ed01bb81bcc06fa06fd81c441c5406f204932249d52582346047781da90ed28a5a1afe040e508a2d7ba0802849444cd02738219e88ee441f010a8094808b60280224ed152e0baa12cf0cc644f7215040ab88a9a033f14c59af28edb8200ad7582ef4ccfd1a1e8d165a10a1a201a2e06d03ea50b9a6a7b06d046d321a201a3406d406e701b80a68c17d01074134a1eee94204f6407b915f0480748bb412e012ee0aae02ac82ad8233c8d3f435021a851a8c868803450345c0d1c06a8035a036d80dbc0dc7035b034581b5606e91ac92301818b48c5b5ad8a10b86af43b3e17768ee603b883b3d6af49c28076da4d0c1dce8a76081f21cd11cd68e6e46ed0377c1bcc0dfb038101bc85258092651a301da911de07695ac08179917ee0bfa147f3591198d358f1d9f1c124673065a88bb0316d2324357a421701dc426860ee60773a29d847a407695ac082e6830c4100117768bdf02f886814143e846e102f0bbb44e5271048fd41a85377245da1bb406f103a0aa62863d1874824a24149180e0606117d217581756093b45cf9bbb869fa1a851a8c8688068b81a380dbc0dab037484148a68c301c0c0c0bba42ea1bbb85dda33190da08da64344034680da80dce0ee721b800cd48bf6061f89fa02f34a3756dc44f815cf414b8135c28fe107e116a1a5c069e67570cc6469fa35190d10068e036f01ba5a9b47b2062dc33190da08da64344034681b9c06e01a4f066a87e3210e19ff410050dd80deb340d0cc7471fa1c811bb406ee074303a380cf419c60da086d246d321a201a2e0d1a0687834ec1a5e13796757066a50f20dce824a2331966b893794687a34590d100d1706bd01b400d4206e805dd2d4300cd48bae23cd0494466322e7ce3a410011776881604bf025fc098004c103a801eb8100e040602f082f1c68b434b05a788d3a90a02050603b32d3a51e76854e022b04f98296029a814dc0f3f43cf267e5150c67f21734d3a223cc1252198c866a5a5f01d99685433a1428203059085c0cab1a6c0680509288aaa054f8a20049dc24a9198c861c067b819f8187c0c3f051d815710f508f3b479fa154009b42f720cb12cb3d0e188a1606ed01c500a0089db022f046d02a342a7827d4156814ce0c1643b321251198c843802302d0294e10895e067b8a37d16be245a09288cc645070d2596938066a5a152156818b48cf703b3210e008c0858253842257851be85b0122d0502061f8c5a9a140d0a90ab41ee303b3210e1088c331968c6861c1a30019a90ce4348d4533831a832d4331951b0348942ad1c1a824a2d2041e9c9ee34282010f01234b38109190401466321d996742850402170316d184e0ce60675028680f3c8a8e0266027590e188e1a46ed01bb80dd80e1f0389027b909e88449022882769117e84114453a8689a05231690a0810f209288cc6467b830f80af033ad23cd0cc64603028381734066a5a288d00114ce06460cb3057e1a268d02908701d9a08028cc6430e033dc187e2bf7079da1ec151b019ac439a239a91bb406ee06f781c300e220e2a1a15215680a60052e062da1e791e7e8c270547013300aa004da04f72273d0a00841a0427844483b3210e19d0c281906fc33190cc80cf7062d23159140c1862198c8d0f468b21a201a2e06d0036f01ba017748c56433a28d08e400bba820022eed0acc0ace15ff34001a0681fb026f23b9e183e0fc609bc8edb99d2214b00ab40aab02990299c0a60052e19fe142082e7160d83d82307c3d2c1db14e003f1a177686d04368a1b491b4c868803450345c1a340d3f06af81b500db80dce0375034981abc06c5036c834bc0dc00c5a43162301817b633e045e30cd4c60b4100109288bbb42ed0cec5097c097e04bf813000ea00eee03d083d1c0f5407ac03d70201c178e079c43d823cfd0f3c84fa060b23ced0afc04da028301d994f34846145b5016b8676805c813b802e6c5e4a893b4c90222b817540644067fa713839821bc40e1c6576177685e646632ce94abe411e817542dea0800849453c309e6908c2a773127705d444bf332c19c98776d0800849445dda25f80980080703b32141051e20b9b049da34fd65128688438f0400424a22eed17960404040701db10a0828f103162cdf50da086d246d321a201a2e0d1a14389005823d1cdd836821a20173640163d86aa6a434401a70a65410011776897e04bf81e71140e138a0d5086aa46ab21a201a2e0d1a069fb34e82f321914335419c50c7832fa66b4b36345f50dc74d02334b947313eb99ad21b511b568688068b81a700d42af520a08c9da20a41966140e1176573d0a07665b0550026d05c9ccb14257822cc1001177685660567058082a80aca836901a79991c46c0369437290dcc8d17034701b481a7ccc8e0e0496af46ef839ac84541a941ad4cbda3850ccba66781252183eb0320c5886de437021a201a340d3f06d313d685078a3a824a26665271a04b2090a046182e219d182d5018295cf41b791b7e86e043440345c1a340d3f069d8369857a82eea51baaf520c141c2854330b8e47a504ea54ca89d6868793e08200234fd0d42b30043440345c08d8069c068b04f808dbc12511aec8d77434401a281a1e0d3f069d3301824a235e90d7c8688068b8343c1a7e0d3b09f013f7869fa1a850d100d17034e0345827c0246a27c0737e11b4245e08d467f63460287e1bb407343359040044cb268c0e06410010928865846e3a1b911b94868803450345c1a7e0d26069701af80da4104545dd22598096405cc02ae29e69117e85420413089e820021251177684080223022380bcc9c76117f05080a1d0400424a22eed198c897e04bf8130009820e9e077581ea41eb6079c43d821e790a620b9b194e82ee90da086d146d3a1a200d14068e069f8357c1b9c0d6a06bf824ed65428aaa0543819a965540c6f342d0cc64322033dc09f40f3b42a80136832c490b133b90cc642ae22869153eca3a09288cc645d5024ed1a7e8d46434401a380d680d7a03748ca340ab88a1a467f031ac33542a1cb22c1a201a2e06d23d870d3f434401a481a5606d00230a2ee9113c85ce2c8b1005434401a481a5606d00230a2ee9440205d40ad9889e942f28fd8200212510ec80e9603b901d981d9e8edf03b4a1db01dce90524298818200da88dab436b256f50d100d17034701a700d420d1b04bb01231123488d702350205d08f024ee0fd886081f8d2f8b649d0dda0715838d8dc344f81507413208624bdcc32f4ab9e46bd21a201a1e138d1dad09766109108a486499d99495adb8860f866b11f5c87344735239ad1cdc85aa06ed01bb81bbe0de60386038b81c760e5f073f81d240e8806f2086f0c8a80f8a8ed6428230a39913813304e7c174433d41768134c09ce026d03de90a04320d42af015801dac8438085121870642828a8028b21490197e8b6a0b910cc7465b018f00ce286844e6602e985dd42a38198e8aca42a9014840ce2863c0a2d040142ef2bdc860c00fae42d50c4f5134c04dc04dd013681ef4850218ea8c7701e4c897618420be450fc2870c470d21c391bb406ee037881bb00e680e2f039801d04082285ec45ed0267c5e9c8688035c035e832f4853018a487c58ceb03b5912ee317103e2ac74462f61f86080285de47432571c3a241779198e90de18c0a1718637a10cf04eb21c311c368dda06ef81cd01c7c05ec4565215480a4c0671463b289c8200a2ae8637004114867902784952177963448a4f047f8251d152c31a944cf817b10e688dda073d039fc190e32fa0bbc89d643862c60151388dda05f595bf8663ac65813ac870c46ed038ac1c6c0509029527939196e06796321040142ef2267c107405ec485384908200a177913ac870c470d21c391bb406ee037881cd00e700dfe02f622fb910761242228ebcb212548a4f048d823fc6294885a0c1005310cbd235e90d7c8688068b8bd391b940c6e0cb50401449521779142c28b810bd0bc950e188e1a4387237680ddc06f1037601cd01d0c0704071781cc0532a041142f622f685e9c8688035c035e832f4b14903f0ac2101e4c8b971496211c40920a18b447f8c3c512b4251e0bb40cab086f0455d18f60534465f212200a48065002e4211d0517c1779198e84ea4386238691c36870e46ed01bb81bbe06f1037601bf00e0c0e1f0715838d80e680e8603a4037d80e080712071783a381c7c0dfe039801d04612e0ed644bb8141061acb113486f0bf510c9c0c9f0338a17b1578abf6e125487e1584203c995258b0e41883a2a3c128e88ff0294214402484100512548cc742ed02b2961e20a574294212410d0008e60289011c408e0067145c7a1045128e8cee05bd825bd08b8a19e0802892a42ed0246c120c08ff024082e3d128e841142670146116ccc2e212548cc742ed02ae80aa405510338a251d08e00490429102418145c8640171f07c542848c28c1e4ca92c586481f850a6206080cbd21af91a2e0dca57a7040144952331d21bc30b70cee2295951388aba02a901544123604810338a251d08228678044f895b849521779198e864e064f832dc0ce285ec5853a2ae8149c055102482251d0958061a0cf5092a4565214a1152c8636087005300cbd235e90d7c8d7e43440345c1a340d0f069d834bd479c12e00ac8055e02b0067581dac8f264282010e0610807e1584181f150a1205300294265e911de132e0d7d2fd75f6b05de4663a133060e8865003270327c6078867142f62af140c341157428c22d9c33d424a90bbc8cc742ed0198514aea89c425a018f818f6063c04a3a17210bd8867144ab016f80d0889e7462309da82bf0be341e4c8976180aa15900abc0560076b2141016ac2f914386238690e1c8dda037701bc40dd806fc070f838d80e680e8606fb01c481c5e073803a08beac6006afc857eb81f855fec291e0495217790998303002f62327c60480a5744ed012d013ce8956128f040144952331d18f60cbe428c21938095406714475a1868106e27ba0802892a4663a327c14aea89c425a012190c78042a0338a3118b3ec65e958aca8661af52f8b17c8a1c311c348e1b46ed01bb81bbe06ec071b01cd01d0c0e2f039c038f85f122fab17f481f150a60197a46bd235ed0d7c868803450345c1a1e0d6a0348034ed7fac43797f74100111b42c4b42862245d26f20414519505c408ab8198932408c77576505de4663a3b595f90afd703f0a43785818afd4465b81938193e067142f621520133c051645230aca85338414922f465ea198ea89c431e019c50aa40aca4288852985dda177917b60618487e992a97da81f855818a91e02e20b97526f28d0f4344035e80da006de0cbd24fcc0b980c5b43ed21f61184eb1a217768a670cbd244510d7c8d7e468b834681b9406e02159040142ef2269809b809ba026d010450bd88f7a45ed0267c15cc2f4e4344035e80dbc197a4533814c00fc287c5463d82fb9184e0c5b5445992a84eb213a909b809ba219f19d617c522d5876b4be210a083b5a5f0286ec46ed01c305e4a07c557b9af6897bb21c390de20dfe089683b5912ee2f4b03e2abcac0b981f62260807c557a5a25dc76b410050bbc87004381237681bbe070c06ef039ac5176275a0bbcaf4b4376237790de48dda06ef837980e180e7f03a2039b832c404ea47bd22698137405ec45ed0bd390d100d7a0cbd214c40fc28b8e22af0bbb436a043e885242eed5e5a07e14298865e91af48d7b435f235f90d10068a068b834680da80d6a06e501b8020a40c5a4d018a4b11bfc86f103870275932c404c407bd228690c3c42a2171c1a905259217a1792a1c311bb407000ceb2f1f82ef2275909d4930444cf026e886541005125486ec06f581c000e0c0e36073304c1152588e1a437701bd05e0404904238811c05df6041144a3a1f6909b813f348aea1b41114e045c0344043147bd41005125488ff02408251d08228450260f04014495211c4123604700208a251d09b808ba577f2e8207d72ba6d1a1e8689468da1a200d14068e06bd0361c1b3406d0036f0371c1a6e0d4e0358036781b7406d60cbd22ee927e60c5a462da1730174c07da430e0309c0fb0ae9c428c8bb341e4c84381dad0400449522eed09102e9e1751817990c428bdf056d027bc15fe8574021102dac0b7004d802d9232b809f2846803f0a229c33589a36039a239a91cd699d606ed01bb81bbe0dfb038881ca00e20049042d322d3913b408ff02c8116985dda2bac17ee0aff45af05bc82002108023f4ba683e74a4ac76b429780a5c0a5a03f0a3c990f8a99ac439a239ad0e6c8e6e46ed0377c0de20de606fd838b80e0407160379067580a142346465da545860f842290fc287344735a39b91bb40ddf06f3037ec0e180e2e038101bc85ce28a5e173507ce8cbd235e90d7c8688068b81b501b94424214ce0531079321f1533ac040142660273d09b80411423886fe5148e1242573c0f6745cb817300fb0addf062da1b791b7c8dbf437021b850d10068a068b834680d1c0d0f069381b501a4c0d9b069d81b141afc0da6034c0b6e032f48bba49f983eb90a580ba603ed228385c448c1f084523b590fc287344735a118514ce0a5e0298837681bbe0449079321f390f8a87020443867584324847102382b32964581f3913b62c0d170501f8514ce0531161423c990f8a8c3704438133042f416af04eb267580e18a18b46ed011c408e02bb6389b05de570103c99110e0b8e0d1b08fc83520b23e0800ac4b03e2ab031151c04cc076b2b05908c2a79a461b030dc113c84020415820b8116e891644f782db84e1c05b246338b7851bb4070c03888275913ce99d944ed237791bbe1c421d0c2bb2512d0c2716db831690dbc8dbe46dfa1b810dc2868803450345c1a34068e068781b501b6e06c506bf036980d30197a49f9814b00fb4adb807d722d5c5a1c2c8b03e722838581a2c2803f0ab05858182ce603e2a14c079347974200418705a380fae4e6602ee927e60a0e1694041691b0e86c44362a1b190d10068a068b834681a4e06a606af81b701a4c069a06b50366c1b6e0d2e035f01ae81b96197a42960b5b15aec0f2645dda276c581a061845df02f7c0be005f10310ab60d14bc0a5a03f0a1f1533588a8e0266288c82002b5dc0fc285310657216d80b6488de4201020ac09b0046121ad0cab5a892c4b053381f150fc299ac439a237680e222c0d054718c0969fa32ac177689db16068186117b40bdf02f88b54c0f9c852e052d03c990f8a8a8e0266027b90e22871246ed01bb80dd80e1a0cb089d682ef214645a880f26562581f15151c04cc04f721c450e248dda037701cd01c349b8609100534450f211b8113caa3e0bb407e14533829780a620f2643e721f155a460b8f160682a38099809ee4e2881c450e248dda037701bb00e0006fe0cb0a92c836a2420d0d10057606c38581872fa1cc11bb406f1037601c3832c24c1259c686d44344034ac1af406d006db065e927e6052c03ed22d5c5a1c0a0e59ed0c1f084523b590fc287344735a39b908c28a67052f037681bbe0de6022483c990f9c8dfb039201c080de40887059ba67580b08a4b2591607ce567781f851dac84614224ac28967383c99589607c5560623b5908c28449582d0b8e04ed8b0c117b41862588c0bba49f982e980fb48b5705070b2f432f4ac5606bda1af91afc8f2643450345c1a3405390443835a81b940d2f08480680c0fc28c1f12988a6d847e407c5476b2249d08c28468050da14310c7209df37a9052c1656a307c211487e14735a299c14bc2c2846ef83c990f9c8451022901c0833acacca1254ac8b03e72b2640fc28a6702988b0a11e4c87c5422881148110e04cc0b578275933ac09474386215455134177959062c7c0d4801f150a600f26444388fc8346c2c30549622f381336409e0a5c0a5e052d03c990fc287c5444382e39298c307c171c0f265625814b80f8a87ce56062b1a133b28b0703762376d1bbc8dda03770377c0e180711039401c400b4c8a8e0266013d109d089fa13b50401449521330582c96af04eb2114808a2070c44a3a37680dd80deb0208a137015ec08ba0483885b8200265e91af486be43440345c1a1e0d3b048d246d808d8205e0a6008da0cbd22469265a1afa1b4c8da7468d01a381a5e0d7f0cbd214b058048bda05070b034585007e1460f8b05858600f264297014c00f9cac0c0f8b08871298868d847e4193814db01f155258447e14ce0a5e029883c990f9c87c5444382a38099809ee4388a1c491bb406ee037601cd01c34108a26090c1f05c703c990a5c053003e721f15151c04cc51110449551f2abb0cec84c115170070c4c90237680c9c0c9f15e2aa6284ed9c3a824a212982a3433193d808674033f066a9531a8e68663274795eccaf80a104299c32cc299c32d44134475a0cc645dd21b411b4c8688068d037380dc00c5a55f414fb8ff51fe98663219f8f60433193dc81edf4335230a81874a9360da08da64344034680dc00c5a4f6f8c5b8663277b927e41c1254649c3c92a184948637865a85dda4f10663430e862d430e80c8a33fe0802901a125509ca427221320131e4546098a2bbe139505de4663a1cd01d0c05ec463f8671857b085b835421aa90d100d17036a037381b7e464a0ddc38de12548cc742a881548cfdc1779198e87340743017b10ca219c60e88874546ef837981bbc0e0655790cbf4330243793c9440fa1776861842f3243046db410011776ab9544bf025fc0f4007a904e3aa971582c33195714104d15c621998199e07e145332a8c82a8896f95318a92153a4a99c5708852c053b041345702a9d2561c2b2455be2a7e866321998199e0f2642992a8c866322e38209a2a6e43330333c1f5c9ccc09f98173056c08bbb45df02b680b048d874362a36390d100d17034701b500db80d2e06df8355c18b4aacd18b7040045ddaad25080411b246c3a1b110d8a8d8e434401a281a2e068e036a01a941a5c0dbf06ab8179918b48c5b426b0aa44825c10011776909902f3240a91b0e86c44362a36390d10068a068b81a381a1e0db706df8355c102e8c5a462da2fe80c3084c6138f04014495239a91cd68e6e43770377c1bcc0e0e038101bc8128e841142a89b2b959123f3d58d41005563e841056352b1c1585a1f5958d4177917ac2b1742e503edd5374ac511f7c0ff654dd2b1143d103d595374ac2114ee07dc54dd0efe07878792553a4ac211f540fce54dd2a7e48268abf1537433190d5086aa43440345c0da40dbf05dd29e1c62dc100109288cc6429e014f81d5c0fba03330333c55188a5f052d81f150f9caac607d72ab890dbc8dbf43440345c1a1e06d40362846c82136205e17768c5a462daaae5551c9ccc034401b110d8a8d8e49f981b500db8068a068b81a380b980db706970355c55280bbb42f3218850be209c7427c09e6876b4aaec24aa2531481f21cd11cd68dda06ef837ec0e0419d6525906f24ce2a3b5820022eed0d240d2b035401b401b6c13f302e60aa541dac846153cd2aa8023ac05e6444f217c4080409c7427c0188509b28dbb468b8d4f85dda36a90dac868a0347036e81a3606215482a13e00be2271e17768bbe05fd01861138e89df02308ed6882d246c8841c2eed32f48d7a435f235f90d100d17068d01b50372606aa03700710c2f34366c2d94413454dc8f264299065e91af486be43440345c1a1ea83a26640bba46632747c516caa4227251ec8062daa9a954c64cca198c8bba433a1645824a224b8125e2a4845559ec0839a03a18207c43fa0ac819d64b050cbf835421aa90d100d1706e701b481b7e286318b50bbb4369236991a2e0d1a036281b80f1cc2eed392a05e6462d244bc36a4331926640bba45cf877bd516c8688067d905b85dda33190bc80bca03170317818be06300318819a00cd2076203c503c5c1ebc0fbf07eb03fdc1ff60bbf02f101994199c2a0055128a88d48cc3768e26ca844536868e60ee4939343682369926580688068d070e91a1e06dc542b06aa036282729542413921a5e06e00d121a448e1604008b17a1a201a1e68e608008d3b035502469091889ca4272220bcd03c29980a640a5f07ff21e694a621f320f74a92703cd214e45390842e03b92221c32c287f14376237790de48dda06ef837981cfe074407370a76c1ffc99ac086f0a7950b98295d45d5291b91da8198532c807cc43e921730337e0a5a1498aa46931d466d5195c8dc74372237290d10068a068b8343c1a7e06dc06db834b81b7e279a4230a316929da29050c43295914c42a570531e0cae07ff2a688141c07724d788a6d0525629b60493223bc369c8ba702e61b5986fda431d4d8c12511a2c8d17261d05de46fda37f91bfe999f46ed01bc41bcc0e86038701d0821bc09d642752730c330c2e380fe2a99e149587728687a34590d100d17036801a8417748b9b05d510458200a446c2ef412510d6c868a035011e6824a2371d1b948688068b834fc0da44f5a52b8297754a8a100135e28b8e03f8a2ea817749b4e436821b4908f80688068b8343c0d8a424a52780cae07ff2a5744a621b8243e622abc14b41ab103e926a40124c89274234028790988295f46ed01c301cfe09d64274a2b1c89741bb00e00a4e6171ca56a158c16af33ad29310fe3293f54a5058bd0d100d0f069f81b70529e0ffe54a10cae860f81fc50ee485cc136f939394a1032b81ffc8c1f03f8a1dc9525696301a1f0dca468b81b489c9ca4ec1ffc8cae4d580dc7860f8a4d43f8c8d1852581b82549907cc83b92a4a85256a4c614b41f4a09288b9b049da34fd0d106c32375a1006394610021a2c8d1703509aae948e2a37c09288b9b049da1a851a2e0d1609bc877282e108ed52864a37d48cc2ee9265870ea0928a8ff45cd824ed1a7e86a04350a1a200d140d170695836d80dbc0dba068b0316918b68ba70310a1dc90800846153cd26910115411dd0c310bba4d5806d0824a2a3c412768d3f4350a1a201a2e0d2b034e0345808c2a7f34f350494547482ee937708da644af034681a5e9e6a092884b0025927e1836821b490d100d170687834fceef410882bc42ea808f46d3a21ca10020c38169a0a64271a0ef28c1f1e3707b0429d079c87fd214e83dc43b3d0a743b9e1336447a0c12271a0ba819aa0b983d3a0d10068a0359035a94324108021e433190da086d246d321a201a2e0d1a036a037280dc01052032ca33dc62d47b90335413a9137404dc2b830e7f50bc07418663219a91b9c86e843440345c0dbc0dab08bb0711818b69bc13777048a451b055c8200a273809b828a30a3123080c590474082306192cc906250b4d05de42f4817a81d7ea2360e18870e46ed01bc41d0c0741086f0cbe82ef21c311c348dda037701cd00e7025350bd90789483728600e690bbb4316217e062dc27b90e22871246ed01bb80dd80e1a0cec93048368a36991b4e868a068d01a381abc0db70370035fc4418a1b60da48da6468b834681a760d2f048d21294230c33190ab8867e031622e7830c426d8b3ec276827a41a201a1e4de60a10286e198c8bba45cf93488de409ee84230817824a2532909500d3b4230a345c6974a129080084945424a22380ea499d9474b28ed44f348ea74697223680a607776331e0b9b507911765422a2d5900ec2e6c1d2ca0f2169e05a802d483b794a8e1dba0ee8853237650400424a2a01d0da086d246d321a201a2e0d1a0687834fc1a8e06c2036701b501a760d2f049da45d8501c8b5613cd2118529da04b204af01150102e882b140c8a070122c3c7e24aa9105432226978443867651bbc910546ef819100e8810de0cb2024584d341e4a330027c653f5a11e8476a048c42980769824a29f144faca7ef049da34fd0d10069c13ea89fad1bbc910551da8377c0e8810de0cb201da50ed485304a6d0400424622469108c74724fc8853013f509eb033b23b3e16ac27e717750bdb0c5904944259050213cd49f7833b227c71d9f279a424624cb469743779220a8ddf032201d1021bc196413e989f5116ac508233009f1a4f8e0baa023d02ee9091885a8034e21a201a8e06c2036709a683b542d589c9c56f478fc125122ec86d446d5236ad0dac868803450345c0d1c069c06bd037580d4206e8068d824ed403a8b56031482ed84f568a5f029909e85476a1da6198ca79f466322aa819d6066a467fa737c0c881105092a8ecb845b157b82ae22a7ca7dc2af838cc437a16ac3b6e16ac118208008846040ba11f9131e051c09c5041609c5267c5353a2d584ee007f1075b83eb81f8c0fde03d283c1d3c2419d09c941251095011860800849449bb050810da086d246d321a201a2e0d1a069f834ec1a5e04604230a79902082895e022a0747048b410010928860813b42203c0810044603b0260c8200212514dd6104d13aea1024081408c604638245943e468020800a70005cd89d1d0f401a00436a21b590d10068e069581a701b0e06d0068d811851774a6ab048b223d80b7210e3102f049452d0212f80f4207ac03ce21ec12840853a036821b491b4c8688068b834681a7e0d6b0367034ec1a5e093b4cfc811811754095e022b03cfd37708916479da14c00a0c0550026d01e79476a2720432202d7c5bbc1005324004e8441b0104508500a57471b238dd1bb406ee073f83a1c87fc33190cd48621106f856ec44f439fd0e808dda03770387c0e24723e187c0c3f116f049445dd21750095004614abd0d2b82002125117768566056702f2c0fa804040407016011b0e86c543440345c1a5c06d2023021185177484b20254100585dda33190bc80bca062f0317c0c600668033481e29369417b1137413a20da28da6499601a281a340db7069781b800c30046043162569c08ac18864d7e8494436821b491b4c8688068b834681a1e0d3f0367034ec1a5e04604230a7a34208a847a02590b77820022ee917360baa0822a4c341a7e86a14230a1a201a2e069c06c3836681a2c26ab02d922459105c08f6102f040042d8811b0352216020ee40400424a29a71101e0408024e024e81d6e9a0042d5201d83b309a5476dc2ea815341e9105bd27d682bc416a8209a0764076b010011776a68942b302b380b008d874ee906c5824a2331934008dab517d2345c0d4206e805d501750a60c1251198c8b9b26d7267103db21ee81ece0f6f03a901de00f38259242d50879036a4125117768cc65310a179017940c5e062f818c00c62076003c503d781f7e0ffb05df81e690fe28772429c865850b54060806ef23ff91bbe23b50882a1d100f9890de0cdf865900fa48a5a131d21b410da28da6434401a281a340d3f06b581a941ad40d2f0230211854c7a104544af1b7e822601128132c972a08008bba45d502e6c35621045469fa1a810d42868803450345c1a560d87034a01ad81a2c04604d4222aa80a980a1a445ba6ed8108c28fa4c2807660adea3a580b54104d03b6068010da88688036803b580ec850820800849445ab0982d101e0408022303add38ee68024c080f26079781e380f28077412d00f2b8200212510a7225fa420481028126c09370783a8074d004100109288bbb52e3a12f812fc097f026081e800f4207a903d601e9532c286080376237790f608dda06ef88ed4220a8e7f03a201e790c8810de0a10219890da086d146d32319c0d10068a068d034fc1ad60d6a06978118108c2a5ca049da12c412bc05200cb20f3f824a21294129e287a209a25af453b81e880fa80fba07d7265850c101a0046ef21f850da88ddf11da844150d10074403e2a35e821bc197a452d065903e7496b10f4825a00f4d25a807e301fc00b988ece08008bbb52d021598159c142042c024308369412512aac9a00436a236ad0d100d17069581b400d42046152c9a12c85dd4485024a41ed91ed468020928a57503f9218280c101a0047bb23ffd0da88dab436b219810d100d170347039fd1a56069c03508346c1bb406ec0cb083cd945f48ee652ab155682bf095c84ada3cda46f89255430481bb132ec3ffe0928a55407bb267651dcc86ec46ed039fc0cc00fff482928be90da88dab436b21a201a2e068e069581a700d420d1b0230211853d1a6f9622ec86d446d5a1b590d100d170347034ac0d420d1b07732472c38fc7d620ae00579161d0a8e02660516824625328096024ee0c9208f7032ca94e0246431bc11b4065a448d21b990d1c34fa11ee123218f604d1061b0bee8ceb234691ee85de928fa11881d34077603bf01e041e1c0788078b03c690ef087744783a3bd9331a053a05c724c2926a03a6c1e6e8f1e079b01e641e5407980795a3c7d1dd40f2703a701e450a74250d127f28ed4cecc170906ec10050bbca50211bd243790d0c0e864b6f037680e188c32080285de473fa8cc83a0c93a1097005640563050810da0868806e703319198e84cc04eb21c310e1c8dda037883a180e820b9a0331219a90c7857e2198e8a0e026602a3813ac870c470da1c3932408dda06ef81bc41d0c0e3e03a0843780cc48aca431e03418338c934514ec05391eef24c1422281d301d3e075603ac83aec1d7c0761075ba3b190ea48ea750590221c47e48f4a0802892a42ef292650984098603a883bbc1e8c0f5707ad03d7c1e7487a643d8a3cf93fda08870274a1c311c36870e46ed0377c0de207000743038f81bfc07410ceb04378124c89274331211c00a28094744b58283856541779198e8b6a114b08ec8478424271242892190c640c6607bb23e691ffe86604507013300e82902b13ad235b48f9040144952223c08900ea643aa2283809980a8e324b05de5225a1fe81fce8fdf47fd21ee11f2c8a0e0b578133013ac870c4387238791bb406f106f301bb00e680dfe03a08391848aa84b802b2050810cc2866243b82369918f60d1a02f6234bc0c00202402c522d5c3fb41005124c89274238810450858042a02c522d5c32281fda0802892a42ef2331d47c6a42a453f015001f7607d947d7a1f19141c04cc0c4e82759324a870c470d2387908a20dda0377037980dd80734038903918082285ec427a22be81656162a4836241912130f9b91d72384850705abc0998236c04eb21c310e1c8dda037881bb01bfc8d1a0ee2897746f123f211e901f210f92876945dda331912ee1ec8100e850810da086d146d321a200d140d1a06e7036dc1a5e23370507068d840480b9a03e5219a9407c8b5705ed02f6c0c588c3f03de25f893df0857a070f250242c5417790ac80ac60ceb21c010e048dda06ef81c301cfe0e6b04eb213a90cc29cc30cc505de43da03a981eee87b907b328f490ac819d6438021c091c0c8dda06ef837981cfe0e6b46712353086f08cfc469405de46fd839fc468c866243812381918f6063c06ef837981cd66916461ca37c11bf08e004704097711bc08ecd110e125543da03ddd1ecc8dde48a4a33f87d79fd987e3a3f5c1ed68887475722bd0a102771836841005125485de42b4815a81d6c0f0603eb03f1d1f9e07e907ed2206c0bd00f6b47c7a82e00b128e3f4391239191bb406f106f301c001c2c0e8606ff01d041c3c19d6086f02499124e86624238028a8128e88ff22e7232e44bba33787efa221c3dc41d71110e3a9a0ef288870f090f76444387f28331273691ae41779198e8610030881848184c067005e78335c19b607f451ac07b98200a17791eee87fe076383fe80fc40f9b4ceb21c010e048dda06ef81c301bbc0e6b461923350bbd092a42510251915ac1fc129808b5707f7256a4abb43a190e88874546ed0377c1bcc0dfb06ef038191a3437680e000734118501005125489264493a11c408e04df210ae13a60bbc86ec4379237681bcc0e7f0737078d433147b20403a7f120cc28662464f1a4b86ed01bc40e68070e4619230e076b81dc0125485de517a21590158c04bc04bd03a5c1d9407710773a3b681d9e8edb43b4a3b98128e8b8e038021c091bb40ddf0386039fc1cd609d6427521985133c64be2b7a19800f6d09d6488d84ea86ffa3798f1bc2eed198c8c2e0615819a9325485fa112fa37591bae868a068d01b200d98568a0da88dab43440345c0da006a12c63040045dda331916d42296115e87b204436201d05dd21b410da286d246d3a8aec0d10068a068b81a381a7e0d47035301ac81ad606c20367037380dd40d26035c835fc141e201f114a864a917b60bde1118a18b113cca0df055782aa80a88089b4ce1819a908040cf704d7815e014760b7a447783b991564467927c489560da086880356037380dd4201f09d90789077ba3c6d329a8dfb46ffa37681bcc07343c6f092646fda37f91bfe8dda0378837980dd80734038708a613316229b114321e241dee9e371e370ebf0763a78dc3aa43f1c0f087b4242b47fa609288bbb51460cc6824a22eed198c85421118817990bf0062c4617019a944be8a9f23cd0a0f05cd8125112548bbb4663224ed095c225d42a082abc1554054503352897c0bcc8bdb05ef018b113cc8cf7022487a44135e0578051d82de9172e08ef049326e811bf68dda03800251d08e00f9b43e223e5cd4842eed0bf055e609288bbb5118817993eb4895f047d014d02ae412e40974097604bb82ab80ab2119e469fa1a810d4286a2434401a281a2e0d1a034901ab80dbc0d3706cf037581b560d5b1110088ac23248bb705dda33191734066a500f813b0446205e642fc1c7f85dda2f6c17bc13ca0b748b7742130578820022eed198c8ace02b402038176e0b7650af211f9192c53ee08008bbb44bf01300100e42da0d5c8d5e434401a280da27b0e0802870c470d237680ddc06ec0cee21bd009b8041e08230544022604f182002125117768409020502318118e05e650f909178200212511776842e10d1086cd43ba21f1420481028118c08c703ba21799122c96050da9040045dda876917960404040701e5114ce1dc943b6211e843c41005434401b40a104113008c28d2e468b834eca65425d812ee15bc1e570400424a22eed4384897e026001e3914ce07664ee4a11e8438e8688069f824ed0a88044c0230a45e0278c1a700d5c06d00a650837cee7c1251177685e649f901b511b5691cb05dd21a201a2e15bd45d501a700d420a672997049445dda3c7d0ef0079c07b5025d814ce05e64ee4a1b511b56847a03440345c0d3806a129970bbb4244086680f6c877803ce03da843286602177688870adea3f180f4a0f0704bb8472c2f3424a91bf60e070248245b811fe251e144c14a612548490447f885fd1bb406ec038004c11128e8e1a45478595c4adc24a91c0e070c08b704064982437ed1bfc8dda037881bb00e1c4c120ba80646032ca2ddd3374371e402c331a17768dce46e7a1ba10d10068a068b81b781b3c0dab062da3169185605e645fb817f02de4100117768ace02b405ba820022eed180c21104567015a01796075803c001010101c079445c701fb142721420425c812e8156c119e4802a1a811a8c8688034501a381b8e0d9e0374884cc0b74865846351645836821a200d9c0dce109987b082dd433190c8c53ee092889770a1021b410da48da643440345c1a3406ce0348034bc10f404604230a1130200a8baa04af0b7683b6225dc284086d14369236990d140d17068d034980d200d2f043d083a8230c10011776a0dd44bf013001d3c0eeb040381018178e078e45c701ec10c1220de03b3225dc284086d04368a1b491b4c868803450345c1a340d3f036101b381b9c0d2606af01a401a5e087a02302118541d20b9b113d049446632113041be093b43352591412bc08ae03231e72861714fe82820766900a0807422ec10520ff688084416414204f6401b410da28da6434401a281a340d0f069f837381b6e0d2f105a282e0418a85043fd720be079b01e641dd40f3743a7014e905b42e380a7207fe07ff83c6c1d8e82da1fb48b8e1e550a0e41612015198d0f1f45c70f77874da2e38763424a917768cc64663a17683fd69fc4102803cdd1e4e079803cb281f9085c19d942c302c1c08c0846143762376d1bbc88a70224853b41bb406ee06ef83cb917340711071501ca01cce07440335280f919ec0bdb0338a18b10a940c37030e027b938e285a642730176512dc140208028bbb46632331d2d5e2024079722e6816ae066a501f233d817b40bdb031621870187e07904f7c25f890e188e1a470f226dc0af40dda0377037980dd80e4f039d03a181d1c0e460301219c521bc0588465b81528186e0572033d210450b2208bb23730bbb466322e38110e0feb4b57880900ff08b9a05ab819a919ec203e45ed02f6c4074062c461f8f8785dda17990c3005f80c5904014f7c25f890e188e1e4623826dc0af40dda06f301bb00e28073a039f039180c048588432a215c80aa00411445d850082ce061d5114e64520ee88b8e1e350bbb4fe78cc6866321b511b568688068b81b400dd00bba42ea14fb82002125112ee0ab6055b83a583ff288c6046381194100c077445c703c6920a48606036a236a90d10068a0360036681b3c0adf02d921958176e2dde233c8d3f4350a35190d100d17034701b781b8e0dab037484d0cff5c3c79171c1ec61d968b8e1dcf0eb707e383f180fe007a607ef81d701e568faf03d283c1c0fe407840fa1a30182d321ec80fa8850810da08688036a045d80f6c85390f929fc58fe4018b1185c0bdb033521799153c55e6198c8c3f29f705d4298b0a0e3f230400424a22eed198c8b9a0f72a1b410da28da6434401a281a340d0f069b034fc1a8e06ac0367037380dd40d5e0697819a90ba81fa04627017e0187e0cf7033f0179909d80bde04f32225808987b2a0800849445dda18b117b605e642fc87d6919fe9f59054d824ed08fc844c0210046185dda331913b61f5808bb041480f6c8fe64d1b067581db68b9a0f72a1b410da28da6434401a281a340d3f06a381b080d9c0dce06db834bc0cd48cf602ea05979177685de4663218700bf00c3f067b819f80bcc8f7f4f7782f683dee1ef842170658508c08ddb43792229c0ddc0de60715039b8213c140226682eee3e8012520da88dab43440345c0da0177743741cc285dda4fcd174e06d043440363c1b2c06d4058b87d080bcc8bdb0f9282e68ce1c2e68f9ec30ec15dc167a12bc095f0d1704608b4c833193d901ee5436821b491b4c8688068b834681a1e0d3f06a381a980d8406ce036a037380d540d2f0335233d80ba81f2442820edb85dda3319198e8c5b462d24c9438749edf0a68819f8187e0cf7061d06f8017b405f107f323dfd14ec0edb4f8101ed9346c1efe4ceb07bbc0cbc19ac439a239ad1bb40ddf071d81d10d25410013332938d0efe9be28d1b067583dde1ef70f7c210b8f6046500bf14331d0e188e1b46ed0377c1d0c0e3e086f1a4a824a224a90aa00aa603e82251d0948093b4f48823e8f3946f245dd47068663433190cc806160b1a0c5b85dda33190da80dce0e61246480cd486d24e1d233dc1a2e0bdf06e50cae836f2501837041d701e568f7f43e821ed932c2658a102e9e91127706de437021a201a340da605dd21750175453160800849445dda331917340b9b02e6079c42c8a0bba436821b451b4c9325034401a281a341c3a4687834fc1a8e06c2036701b501b9c0d1e0693034bc0dc00bbe049da53440cd48c5b462d233dc0be005f10f488205d0af005ba45bd22d7c12bc04194230044e8200211f012ce842416f50400424a21128094a081744230916820021251397e1420436821b450da48da6434401a281a2e0d1a069f834981a760d2f049da118508c0895e0f32889e82bc0b7a8f2d82ee90da086d246d321a201a2e0d1a036a01b140dc01e5e18b5082b122d0400424a21128094a0817447b091688d89071884d86a442c0c2eed198c85d405d506f542cb2058142c12316d18b485fc02f8019d0e4ac331d1c6c0e8608a9052a886a87448200a24a9103c081f023302338119e04a10251025180f12078c040d024f809401e332841058242f80c5b82ef2667d0c780c7b348b0bbb436821b491b4c8688068b834680d4c06d406e701aa80d8a0dca069781b8018b68c5a4f0fa1850394e179a17768cc64335230fc19ee0c3a03bd272550a0a05f102f802f7c0b040cae03c223c6d3c0a9de10775214c00a640ef743bca2a38183e1dc41d9504004efa83ba91d9484604efd2307c0ef289c7452d8211c26cc77113a7e0a8e03bca297c77bc14c00a640ef743bca2a38183e74ea1b9c709e17769c19434401b781b8e0c5b462d219690cb28bdf05fb9c958dea816e42c0c2e380f089ccc28410d3b39bf0d17069d891a82002772526ec08f6040ba11b01234869c469da1a201a2e06d22807164517750cc646e7057c5153c19aa099828ae09189bb8434e22ea80ba855ea0bbc85da0e5f8746d3b029da0078da760c1dd4852e0298014c81df48ef743bca283809980a2b4717238bd1bb406ee039a03a181c1e0e1a038f01d0021bc097b027422b291374052602f6231ec65f4177914cc0531052f01de51dee8efa45070133014568e2e4717a1c611bb406ee06ef8387c0e680e1a037c0389809d089ba026d017b113b409e7427a230d845342e3839b21e123a740eea4ebb22b18141c049143bca299814b60f1b4d480efa820022eed39b2142043c221b410da286d246d3272380d10068a068b834681e3686a6035281aa81a5e06e002302118518b68c5a42248309c3a7e0779452f8296c1df49a900248a15783a968dda0388827b9098809c745fd0211c09f01366080085de471b01cd00a548528464f826980bd889c745ed010584cbc221c329a9ca24d4801330e54c17680910052e0298014c814ce0efa477ba1de51e3684cc0507028ad1c5c8e2f46ed01bb81d0c0e0f070d01c780e8010de04bd813a10cc2852615950cc643321c3782590460841588178e6c81e113a0c9420436821b491b4c8688068b834681a1e0d3f036a037381a760dca03700737c26860eea45c70f1b82ef273700ef28a0e0a1021b410da48da643440345c1a340d0f069f81b501b9c0d3b06e5034bc0dc013430230a316d1e36844906138737c1dd488870ca6a72891bf686fe4ccfa17d81bb406ee0ca40387c0e246e1e0928933b268d08d612771be20e431c0d831e16de8e6602ee90b980b9a05cd84e490d10069206958361c08c28582456d889e836821b491b4c8688068b834680da806c50370105c82fb192f866324d245dd436989fac1001092891cb0e58846491b9c86e84374a1a201a2e068e0695834581a8c470208008494436f21b850d10068e0687834fc8ebc3be914b43bde198c8c5b462d230e8abe421a8aa4465352058275a17768cc6462da31692c5a06160e4aa30e80bf8066a4dc41a0985dda33190bcc9bbb436a233ecaf9427684f3c29980a620779477ba221c0998194d4cc80a2b8def8716808c28b1f18b70c2a030b118c85cf164583250cff8200212512f1c19994230a6740113445c208c286d443440d2b849da33ac12cc1572198e86ec46ef237681bbe0711038801d1013b40671461b89eb828024294743c1758115c2cfa0aa819c6198c866a430c237390d1036da217a287e08bc25be0dbc8dbf43440345c1a1e06aa04e526ed8272430d82f641580158c19d64df209ee8200a24a90dd807000383010453656251e177686a8036f0139117f4316a1776919e4b04234fd17f46f36371019aa38002eea0da29a1b1b4d064c0b7904944663219d019d60c5b4370259651a340d7e06d306e0c2ae416090b02884e020c08178d1c0400824a233190cd49392467d833f8095210e218b50cc64e0ca1a200dbc1c12433a0c5b86e701251198c8bba4e03819a93816531617768db6036f0371c2cb4316e38042eea0830160a12cc0ce70dcc245ac32d4331919f6067c062d245ec32cc175017546f76198c85d405d5053152cb206880b6f8c5b8547029bc09a028ae0bb40451061b02b9c13dc8b3642a5169f869fa1a851a8c8688068b81a380dbc0dc706d581ba49a1c12c849dc6f20380450810da09bcb266505051eff0d2b48609206866325964298a8c5b4344019d037820db60c31157a1b0f0cc6433303b59343a097732f50a5f052d87c4834401aa027241a201a1e4e36173659161bb41c4616ae53021c2e0e2a37850e16038a0137828042eed0be2061404e526e4d0d101aa2177691a2198d0d171b57048c4cff8bba82002118508c0841634790400424a22318118e048a0ee90926489a01204208c1001177686de46dfa1a201a2e06d403550179912fc272a1254849146fda1bf91bb406ee038001c108c2c33190d7c0dbf02ae233a862dc2eed198c86d406e7019a932f499e8435f217c41a2e06aa139506881b9d09da13d7050914ad04c502a10a1a84b30bba82e603fa935ea8c0636db0a9a0a3d0401449521cd11cd68e6e46ed0377c1bcc0dfb038101bc8124e892642400120834b2251e36c68ba70cdf81fc5207c873446ed037ec124c88ef369d1b4d03f8a40f90e688dda06fd8249911de1b4f36b3057026d50b9b0822a34fd0d408688034501b001b340d8606cf1a6685d50677c5dd4100109289b2945d502ee90da086d146d32369d0d10068a068d01a380d4c0d5f036701b701b6e06e006bf82ddd0b748c5b462d2257c11f4042604af018610c42855c4d0a813b809b013e611fc08ba12df04004200a24a9360607ba4cd621cd11cd68e6e46ed0377c1bcc0dfb038101bc8124c88ef0d8621a201a1e0d3f0367041150b7884a402bb0251d102e88fe22c1040046c3816050b048576056d82e6c102e900f208b040045cd841151a7e86a143440345c0d500d87068b027290b028582420c1a918d2c03fbd35e21ae734fd0baa05dd21b410d1006ce05bba23bc11f409264d4807d28d55a2aa835621ab903e9215300f849acc46fda37f91bb406f1037601cd00e1c19e603dd2182817361045469fa1a810d10068a036f036e80c42316a080089274493211a011de1aaf4344036680b648b9b056d841150d4086a143450345c1b3c0d160d4885bc8d480249d124c84680240823fc14361aad0f9906b44344034fc17364116080291421255040045cd841151a7e86a04350a1a200d140d1706c3836680da006b606cf0345817749a8403e926a40124e89264234023bc0b6485bc456d815d840bc17791bf68dff46ed037980e680e8603a1043780cc29157064f85ec82002147911f605b9040ba2b6c2c0417790fe28b5705cd841151a7e86a0434401a280d800d9a06c30367834cc8dfb46ff237680de20734039101629162c857a02b885ec82002249d124c84680477816c90b788adf420105788200216f1147c884e0af108df08231a4842eb0125127e686d046d321a201a3406ce069782ddd12bc04600ee50c7b0bd90aca42a5067185cd841152c0634fe33a817b2080084614ce801181163e08174455018843164211c40bc1b410d10343e271a1dca10cc653e1a3434be0e048ddf06ef039ac32c219ac2d5f0400420a0996820021b411b4c8688068d0351c1a5e0967445fa10809ecc1001271a19994ce811748200213910828271a1af68d7e4345034681b6e06e0030c0c5b8b2f86588369236991b4e8d17068d01a380d5406e006bf8272918b689de0ab90d8702c70aff82128817842d841188b3040083440d3f85c7042403f0c191867fc5e7c5ddc459c69dc10f048d423dc48bc11a82864251d324419c60a5c67ca198c8d9606e7019a9187c0bab0b410400424a22eed12fe04c103d001ea412768a9a023c8a3a8cbd245d888bc10050bbc850604eb213a9136e09b62b8306d04cdd0b77823d0b778715838d80a1214a6080288860220041189b3092a8b2b0cc68663a1d080e8a61aa339e177a112e11860dd886f24cb6a44151bb40de60342832681cfe0e6e2d430de60737103e8cd90cc686cb0373832a0167a174e0aea09f9a16e90da086880d9d04c604c78546852d015082ae4182018b6917b195d06d046d321a201a340dce0370197d881d85de882995e9853b014e40f6086090f390a76029c81fb10c123daa0f348a761ffd0a9a0ab90dfb46ffa37681bcc0e8603a110fe89c684608238904f849525abc2bd289474387212f0090064fe268838be1d3688870ea50774444387788200a17790ad2056a07b5a3df91f3e85894cb1239191bcc387a110e3b3e174e0aef0b7519500c5910c120a505200a6904944663214f014f415722b7c19820c700a87143705de439a01ce80bd88af70c05087709c50cc74376237791bb40ddf073f81d100ce290de32470c9f228f195c1c350506327b04014220821f8208c1368099813a20ddc38be09d4864432410cc6469fa35190d10068e036f01ba4ca8c13245f343169187c19aa10dc205e27c0272a0802892a42330233809243baa0bbc8dfb46ff237680de207340387017b1136e13aa0de20dfe124d04da09d50400454d014b8c9741d04331417790dd886f24882a37681bcc070c0737013a90c0217b208f20a3f44b3a211c4d7c2eed0bcc8c16436a21a2036c42759266c279e18ee198a0e8a8de61c0d070c4b3a070e82ef2331d0c6415d447c321981136c0741481584ea82570947858d05e952f6a18ef44bb846791a7e86a04350a1a891a8c868803450345c1a34068e036f0365c1b5606ca0374845d8162e0ecf45dda3b5c0ee018f60b00a17e8c15c2eed198c861c061f030ecb424414822ec3dde177685de4663a62a0312e866c07efa1dc13118189903dc23fe9317e18b4430e030ec30ce05e645ed05f89136e04ea4386238690e1c8e1e46ed01bb80de20de6038a01c481cf6074107230140115740abe0331219850c00058942c5215c00b280b2a0643a13304f742e382ca68798445704fad26ec1379098681b4108c2868829dd0bbb45d382ee90da08da64344034681b1e06e0058b818b117b656be12548cc7453f029fc0a800ed74c4601ed1313a17e244db97a7861b0266c13ac933609e910524c33979d86632616c31220ecf48bb2303cbd8462042f2888ae024a24c2cbbbc45d92f1c06d446d5a1b590d100d170347034ac0d420d1b2f050c3e024a233191734066a46e721ba50d10068e0b6623518115c479a2ad422fe0bbc8cc7471fa1c891bb406f1039a03a180e8205ec4338a437819341986092886d446d5a1a201a2e0692069581a840dd0168f44570538449dc1005198c862602ed026fc3002983646d5a345c0dd0179d430e030f80cd497de0339059f5136e09b60bf1257a5186c070c470d2386d1bb406ee06ef81bb01c8e07250394810450b1805ac022882b9c2ccc2eed198c90520c13860a80bcc85fa0be28363c1b2c0b1705d3859e85dda2f6c2f8218b2198c861c061f030ec303486d446d5a1a201a2e06d80374030592d0419aa0928892a45dda33190bcc8bda0bf1226dc09d4967d4386219c81bb4066a438a037390dd28500434401a38154c16cc46a30251d115c46d60928892a45dda33191db697c2430e030f8187617de02f322f682fc489b70275259f50e18867206ed019a90e280dce4374a14010d10068e055301b401a8c09474252165582ef217b12bee96a30e6904014663236ad1a2e06e80335219c82cfa89b704db057a52bee870c470d230d80ae20dda037701bb01c8e07250208a163008a20b97166d068806db01b78bd445ef90dc08d1a06d3166385dda18b117b617b643440363c162e15922b5f16df198d0bbb4663230380c0805e6436a236ad0d100d1706db01b780dd014fd0b48062c82752535c27f45e642f228f7b431005dd42f2a3b5e181c06040bcd0bbb466321b510d105bd20f8086200bba81dc1115e16cc4344059c0ab745b282d80976f2f19117648a5938d8bc081ec922ec86d446d5a1a201a2e06d00350846789f5c5a90230418802eee868806c7836580da80b1708bb0537d115e3b3e177696f4198d0bbb4557046791a7e86a04bb206a285dda5bc92eb889770557046790ed08d3f435021a890c4006880345034680dbc06b006ad8580513ae43d6092897380ba481da11f0e88ae0829218180da88dab43440345c1b6c06de035081ba0127694e10b9c862c824a21880115e04580773a41490c0c06d446d5a1a201a2e0db6036f01a840c58893b45cf861885dda4fcd0da08da64344034681a1e0d3f06c781b501a5e06e0058b85c950c40062c45ed9712852ba596038642eed0ed088ae0a768118526f2079045c705c5d17de05e645ed818b1187c53161776971145ed0179918760ba72b5f040142ef217b12bee87344735a37681bbe070c0388838fc1cf40e7f038801d1013ac84ea44ed043780998085a0331216250b14857002ca02ca8190e854a13d70db6036f16928b7421b790d100d3f06c783658233c0b170b380537c3b442eed198c96dd03b4218800c58956e45ed81a201b6c5a422da6331e12ee16cc4344055b9187c16cd46d3255a81a340d2f117f07344735a37681bbe0e7f03a216bf8aab8bba8349034acb47c2eed181c060402f321b511b568688068b81b400d4259822d783dfe21bc0671464d86618b59a36a91b56868a068b8365c0d920b170b5814df882903f992d3c88af1db705de438021c092c868dda06ef81c301cd609d642752266c845c53b4230c3768136c42ca0cc48c7a0bd905490ba50c0608bb01ed90a74169844bb8edb8b3a85a350d100692069585a3c76dc18b117b606740c3104004b34049485dda33191b9c156e430e01880187c0c3b07bfa19a90bcc867205ed059f5136c09b72bef0cc7427521c311bb40714074301401154e19c62ce03b6e1bb406f1074301d0487fc100109288dbe4370a1a280d1c0d26034c01181117e88260254089e82e8067a85dd22eac0bac5966233c4fce22d02eea0c588bdb0c311335139f0c2718b710ab0c31157a0dbd0dda1c6d06ee0e090bab0cd5093b42eb0bba866321f9827d68ba7036821a201b1e0d9606e702c5c29f8168208f4259e187e0a9e13ed04944a080cc68200a1c010e048dda06ef81c301bbc5722097204ba04bb040150d100d1f06c3821d82c0433192a801b7a1b9c19aa233c2eea0d1006d027270cfb17750c2a2c1306214335236e90d14373e0d104e4a2c460bba45cf01738b0dc2eed0da08da64344034680da806e00b0785e6824a22eed198c9392434401b782c1e05e646d5a345c0d4206e8271d0c0e06150c5685cf1392836282b5c57fc56f83804303862dc2adc233c960418b506880d39112f1a7f0688036813f385dda2adc233c862c462d21a8517b60d1706d585e6867b067182ef2433c0bd889d648588734834415ea866321ab01abe0dce04eb819a9187e13ea0da02eea13ac84ea44db90cf8376237790de48dda06ef837981cfe0744073701779198e9105486f032781936066242f6231d8338c10050bbc8cc74319031980cc08e7f43a0a37680de206ec0387046cc208c37681bbe070c06ef039ac13ac841144cf85ec839a05ec86ed0e7f876da221c765c33190da08da64344034681b9c06e02a39082a08c30494466321738173c4f9217768d96036a053e42cf42abc155428fe2b2215a127d704004455853b4102e886a08c30b170b3d0bbb4368236990d100d1a06c7836580da806e0058b818b117b605e642fd016791756555e17768620061d82cec0f82850605dd21b410d1006d40829017990ffc8c0e029d01fc10ee288ab0457053e1088053760ce819aa11f4259e0d1053160bf233fe087c840210f715560ab8022fd1a5e8d1a06d313eb8aa3855a89f5c363c1b2c06d4058b94fa820021b411b4c8688068d0343c1b1e0d96036a034bc0dc00b170230253e9104c0c3e040ba1088167c85d6298b040045dda1810181c05e6436a21b590d10068e06958346c117e84604413010c040bc3319112e089a0a8c054a1187c153e434403738a94c1001198c8d1f06958118110f484220a98017381636066a459f2373d0d14365e09288cc642eb024ed1a8c868e03748173833541251198c951a45d58175812768d3f46a321a200d1c06de0374818b10c2c19aa163e0b1b2a1f0cc64a82854310bac05ce058f82c6c0cd48c3e03162168128701b7a0928893b480b234fd10bc06880695846086e721ba10d100d1706958345826f211820a8a13ca198c8c3e05cd066a8a6b0bbb82fd05e68200210050928892a4687834fc102e893b420901290a74c34fc080084944455822b893d410451bb68dde43770377c1c540702086314c88663230f88dc41880174e1682114e08af03e0a26d813fc84ea48588714859fa18b10bf40bdb0bcd0d2b117f0bbb46632316918b68c3b061f13c2849da1251129c246a114e08af04ff87c1824a233191a7e0dce08dc093b893c04f7d089214b84296052e428141e6623144d722814079948c501001284086d04369236990d100d17068d0343c1a7e0d8f06cb01b501b9c0dca069781b80162e149e42090205d0ee2941208c304014495251e8082286ec46ef237681bbe0dfb071d81d280e04148f44ab012f04a3c12511254948a0493a255c8f4424a90c4c05da05c701ff91a1c13434533029780a62045203dca1f451f2e89474507116a8200220f8102e94440a3322e380ffc93434533029780a6207b943e8a3e5d141c04dc05470133009e89336139f04520200a24a9286e145242ba0215808580af6049323fb91bf68ba706ed016790e00142d43100251d154c1f060b1487714230a10d00f728a0e060f81ff926868a5e029881f451f2e84cc2061092a44ab01578158c04bc03b8a251d117e87014377038a80e504aba0d10365a0802892a471fa1c891bb406f1037601c001bfc109d082304014495217680dd80700038303998082289474216015f015ec05d812df0494466322ee917365046271a8d0f468b2346d0d100d17034701b780dd006d62325083f117f0b9a05d5017509f242c59124e872243788dfe84bb140286f30e468695a34bd0d100d1a06d302e6c9fb4125126f607714230a34ad1a5e930d43440346812560da627ed133b12770b9a09c90bba85ef861885d38bba8368236990d100d1a036a037380dc04d7e09288cc645cd82ee9173405d605d5824ed0cd48d46434706e98890840088c504d1d278093d8050707b989eb04948413081789ea04e343b8c2e6c272624ee17768cc64687a34591a368688068b81a380dbc06e8036b045d818b68c5a428281f050c3c0c3f02f321850335424a926f6079943b8a4e500f72885f021a04e351a1e868c468da1a201a34068e035401ad01af40d67036b046ed22ec07244727237681bcc070007138461922c809eb42620251d0a820a8e025703e5d202c88db052f815710a1889c6428d050889c511bb85d50bba824a233191a7e0dce08ed893b82002217c0868205e0e4887254393239391bb406ee06ef837980dd80700037f037dc1c4e12d2230d109c0823137603b8a100110ce085e102f049446632343d1a2c8688068b81b400d4206e805cd82ee923b824ee125485c50587a4d910978097a128f040144932249d085804720823105223250d170374066a8663214e414de0a7603dca3e5d0ffc86090637819691b8e8dca43440345c1b9c06d206df82ee918b48b9a067d866a898f11bb849da235848d41bb837f4331920a40c5b462d219690cb28ce6067b866a8200224690918846c023c0817838921bb870d417e80bf22dea0da08688036a045d8906c12311a2e34ee080086d046d321a201a340d0f069791e08368236990d100d1a036a037380dc0464a0e4887254393239391bb406ee06ef837980dd80700038a0393c0dfc0df7071384bfc3b8c1a848f3412511a568688069f91e682b80171058b415c8099c08e7083d040144eb213a9099c04dc0823040148c32131025860799496901ee525d2852c052f8296c14cc0f9743e8a1ff909a00a8e05c70104513d6848105630926824a24a2c22ec09ca490301aa10d5484604230a1a201a2e08a70909834fc0d7c093b44a7811280ab891af054b81f050a0a27fe0802892a4507013301334053904f5a45900822856004a3a23f8124c849042e288ee8200a24a9252407b9450701330133409eb48b203e5d08228541055d0251d0a60083e025704aa50d100d2b02302229c13fe07c14457846e47f74100109288d0f069f81ac8102e893b42348112808c286964697234bd0d140d17068d035a81a760d7e0286212290ab88a360a1105320945845d8139486a84344034fc91141001092886d446d5a1b590d100d170347034ac0d5006a1068d8118108c284e249098211c1276844a102f0401421701dc512ee09db092921a201a5604604230a229c089211da439221c991c9c8dda06ef837980dd80e4f03850389c230c88360208a1100085204d242d282a381fdc89eb4457814143e0c10050884087f08230401424a224a91a7e06ac06af81b5013ae11f903dca45d8244407994221021fc082286ec46eda37791bb406ee06ef81c440e480731037c81ca00e0411e9024a224a90bb4059942cd247950ae00b060282817490f82849e0252022f8127685a5022b0153820a83fba0928853209030118108c2844908dda1c911c9c8dda06f301c001c4e12130254093b8495212b808ac094743e0a14148b242eed0da48da6468b834680d5406e023ff0bbb469721a611a2e068e035501b8409c889ca462da316917f405f10bcd0401424a224a9088008860507010450dd88dde46ed0377c0e220724039881c0823ca845204a3a12b8173624ee0bb4059942cd245900ae0174a08c08461422a0225840bc2e68175c19aa1a560461422491bb834c11c085dda34ac0d5006de0230a316d18b48c2b04ef8179917f4271e08008494436a236ad0dac8688068b81a381a5606a1068d8118108c288960226117088bb119285cb859a85ab0771857b05a585cf866a840ba23d82464129049dc12904a3c26684eb421980aec160621841606080086a8435521a201a2e0d0f06970205d1154118217768cc6430f030fc0bcc866a46d5a345c37441251097204ba12770d3f4350a35190d100d17034701b781b5606e905dda331918b68c5a4615830b80bcc8c3a0cd509770ee305420262846102ae445f44f54256c4a3c35e90d7c8688068b81b500d541176138d0abf09ed065a48b58dbf88608d7a82eb093b86af21a2834b42eed0c0a44d61156205e13ac84e9428309be849da115040bc2a3c4adc1b490cb28d171b95055121bf1164128f0dca468b86d284e3210844e5415244f5c36985dd42c591bb438fe082410461a1e205e09a8428e198e85da02a8825bd14ae86820bb10cc7486f019890cc28c7603270671820022eed135609aa02f32205d0dac868e1a370ddf03a210de82ef21bc922800de6073705ec8238011c480d4331d0dd88dde4882a37681bbe064e073f81d100ce28c760cc50c0f0bcd092a44932249d11fe08df128f06880dbd0a4f0cc3090605c309268200225d80ab88d7a435f21a201a2e0d0f0355013910862086b102f0a5a0f9d05ec44dd82668208c2678099c05ec44dd841186bf2316d1a341b821776897602ae235e90d7c8d7e43440345c1a3406d406e501b800bcc865945fb8c5a8376237791bb40ddf073f81d1021bc198621bc198a17de10f444cf05ec85dda357c0da805e642fc02fd827d42eed0bbc86d8036f0305917de05f802f6218b118f60c27061782fb90ae21f62108c16f208640436102f082e0b0106e042ae234686bf42a385654331d0d0c06850ce30c6f050da42f432d41338133c432e08b413e61bbe39ae17768d6b036a028ed0c90179a080285de44cd0266c082285ec4379237987374376839a42a984a3c357c82a414c418dc42fe1a2e1b160d101b5218de065a450d21b910d1435aa08008817443b2343d0d10347e09e284f24617889b852d0a3a838604ea86ed070c82792316d1abc868a1b7d0c5b45ef865a8477892683440dc7863705e6839a237686fdc1bb8715417990c3c0c5a427d21b790d10357e136e17b2124c88fe128f10871777061818ad0400436a21b590d10068e06c38346c0b048adb102f0bbb432d219650c6c0c8f0bcd09bb0bd905de460f030682f6416090b02856e057585e6820021b510dac8688034701ab81b0e0db6036f0346c0b048c5b440ba10600ad8056e0417013c430c410011776858242c0a41a40bf8081742b705e685dda343d1a36868803470361c0dbc06d602c0a316918b685fc02f805e6882d0c5a836f0c5a85dda16090b028ada02fe05e685ed05e6831009f684db04ea85dda301c0c0c179a0ddc06f4083d049445cb0cc685dda179917f409c742722297c4cbc1251198c86680334893b824a23f781f5c24ee0bbc8c1b060b85ec8307018302f6410051bf6070c049322759139e860c042b8409c208c120409b8092644e7a37f90de21c3a171c101e43020fae82ef21bb10de48dda06f301c301cdc09d6430705ec85c703eb90b540aeb0b03041144a3a37791bbe1c0a0800849447dd01fa00ff20817449da34591a2e1a860bbc85184515a2f9c0a1485ec438b21bc439b4100109288d0f069f8205d1f9624ee

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem check : Replay.Compact.run s0 4096 code 20222 24317 == neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96) := by
  have hr := Replay.Compact.run_sound f s0 4096 code 20222 24317 h0
  rw [beq_iff_eq.mp check] at hr
  exact hr

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (pos 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (pos 48)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 8] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 5] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 3, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 3, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 5, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), (sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [3, 0, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [3, 0, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [2, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 11, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))), (sz.lift (by decide) (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 19] (by decide))), (sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [1, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [11, 19, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.sepC 5 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 21] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 37] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 21, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 5 1 [13, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.sepC 6 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [14, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.sepC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 26, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [14, 26, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.upC 11 0 [10, 9, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 43] (by decide))), (sz.lift (by decide) (m.upC 11 1 [15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [13, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 9, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 5, 29] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 0 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 29] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 15 (by decide))), (sz.lift (by decide) (m.upC 15 0 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [13, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 0 [7, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [24, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [19, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [19, 1, 49] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 22, 2] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 22, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 1 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [19, 2, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.sepC 19 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.upC 19 1 [18, 17, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 1 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.sepC 21 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [17, 29, 53] (by decide))), (sz.lift (by decide) (m.upC 21 0 [17, 5, 53] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 21 0 [29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 30, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [31, 7, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 19, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [21, 19, 31] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.sepC 25 (by decide))), (sz.lift (by decide) (m.upC 25 0 [24, 29, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 29, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 17, 57] (by decide))), (sz.lift (by decide) (m.upC 25 1 [24, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.sepC 26 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 0 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 0 [30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [24, 18, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.upC 26 1 [18, 10, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 27 (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 25, 31] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 19] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 19, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [31, 19, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide))), (sz.lift (by decide) (m.sepC 28 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.sepC 30 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 14, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 23] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.sepC 32 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 41, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [41, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 41] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 37, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 1 [35, 37, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [37, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 34 (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [38, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), ⟨(sz.lift (by decide) (m.upC 35 0 [34, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 43, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [33, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 45, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [45, 53, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 1 [36, 39, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 33, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [36, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [36, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [39, 33, 5] (by decide))), (sz.lift (by decide) (m.upC 37 1 [39, 53, 5] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 37 1 [33, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 1 [45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 38 (by decide))), ⟨(sz.lift (by decide) (m.upC 38 0 [34, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 0 [46, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 34, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [36, 34, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [46, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 0 [37, 47, 55] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [35, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 0 [47, 55, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 37, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 45, 9] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [45, 33, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [43, 45, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [43, 45, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 46, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [40, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [40, 34, 58] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 42 0 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 0 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [43, 46, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [43, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 59, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), (sz.lift (by decide) (m.sepC 45 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 41, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 41, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [47, 37, 13] (by decide))), (sz.lift (by decide) (m.upC 45 0 [47, 61, 13] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 1 [37, 61, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 42, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 42, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [47, 38, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 0 [47, 38, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 47 (by decide))), ⟨(sz.lift (by decide) (m.upC 47 0 [46, 45, 39] (by decide))), (sz.lift (by decide) (m.upC 47 0 [46, 45, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 47 0 [45, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.pinC 48 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 57] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))), (sz.lift (by decide) (m.sepC 50 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 58, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.sepC 51 (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [50, 55, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [49, 55, 19] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 0 [55, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 0 [55, 59, 19] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 0 [55, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [49, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 35, 19] (by decide))), (sz.lift (by decide) (m.upC 51 1 [59, 35, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide))), (sz.lift (by decide) (m.sepC 53 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 49, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 49, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 0 [55, 37, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [49, 61, 37] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [49, 61, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [49, 37, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [61, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 62] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 50, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [55, 50, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [55, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [55, 62, 22] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 0 [55, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 55 (by decide))), ⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 51] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 53, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 0 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 0 [54, 51, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 0 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.sepC 57 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 57 1 [61, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [62, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [62, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.sepC 59 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), (sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 59 1 [58, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 63, 43] (by decide))), (sz.lift (by decide) (m.upC 59 1 [57, 51, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [63, 60, 58] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 59, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 0 (by decide))), (sz.lift (by decide) (m.bitC 0 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), (sz.lift (by decide) (m.conC 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 3 (by decide))), ⟨(sz.lift (by decide) (m.conC 3 (by decide))), (sz.lift (by decide) (m.bitC 0 0 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 0 1 (by decide))), (sz.lift (by decide) (m.bitC 3 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 3 0 2 (by decide))), (sz.lift (by decide) (m.bitC 3 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 7 0 4 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 4 (by decide))), (sz.lift (by decide) (m.bitC 12 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 14 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 2 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), (sz.lift (by decide) (m.bitC 19 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 1 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 2 (by decide))), (sz.lift (by decide) (m.bitC 24 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 25 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 2 (by decide))), (sz.lift (by decide) (m.bitC 26 0 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 27 0 0 (by decide))), (sz.lift (by decide) (m.bitC 27 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 27 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 0 0 (by decide))), (sz.lift (by decide) (m.bitC 29 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 29 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), (sz.lift (by decide) (m.bitC 31 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), (sz.lift (by decide) (m.bitC 31 0 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 1 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 0 0 (by decide))), (sz.lift (by decide) (m.bitC 38 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 0 0 (by decide))), (sz.lift (by decide) (m.bitC 47 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 0 3 (by decide))), (sz.lift (by decide) (m.bitC 47 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 1 (by decide))), (sz.lift (by decide) (m.bitC 48 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), (sz.lift (by decide) (m.bitC 50 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 0 (by decide))), (sz.lift (by decide) (m.bitC 51 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 51 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 0 1 (by decide))), (sz.lift (by decide) (m.bitC 55 0 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 0 3 (by decide))), (sz.lift (by decide) (m.bitC 55 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), (sz.lift (by decide) (m.bitC 59 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 2 (by decide))), (sz.lift (by decide) (m.bitC 59 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 7 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 2 (by decide))), (sz.lift (by decide) (m.conC 8 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 1 1 3 (by decide))), (sz.lift (by decide) (m.bitC 2 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 2 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 1 3 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), (sz.lift (by decide) (m.bitC 13 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), (sz.lift (by decide) (m.bitC 15 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), (sz.lift (by decide) (m.bitC 17 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), (sz.lift (by decide) (m.bitC 18 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 1 (by decide))), (sz.lift (by decide) (m.bitC 19 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 1 4 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 21 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 24 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), (sz.lift (by decide) (m.bitC 25 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 4 (by decide))), (sz.lift (by decide) (m.bitC 31 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), (sz.lift (by decide) (m.bitC 35 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 1 (by decide))), (sz.lift (by decide) (m.bitC 35 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 4 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 1 0 (by decide))), (sz.lift (by decide) (m.bitC 37 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 1 4 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 1 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 4 (by decide))), (sz.lift (by decide) (m.bitC 43 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 1 3 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 50 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), (sz.lift (by decide) (m.bitC 57 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), (sz.lift (by decide) (m.bitC 60 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 2 (by decide))), (sz.lift (by decide) (m.bitC 60 1 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), (sz.lift (by decide) (m.bitC 61 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 62 1 0 (by decide))), (sz.lift (by decide) (m.bitC 62 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 63 1 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 7 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 7 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 8 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 8 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 11 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 19 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 7 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 7 0 44 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 7 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 7 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 7 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 7 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 19 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 19 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 19 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 19 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 19 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 26 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 37 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 25 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 19 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 19 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 19 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 19 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 19 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 19 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 37 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 37 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 37 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 37 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 37 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 37 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 37 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 56 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 1 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96)) (b32 : f 32 = true) (b42 : f 42 = true) (b43 : f 43 = true) (b44 : f 44 = false) (b46 : f 46 = true) (b48 : f 48 = true) (b53 : f 53 = false) (b56 : f 56 = true) (b64 : f 64 = false) (b72 : f 72 = false) (b86 : f 86 = true) (b96 : f 96 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [65, 85, 87, 88, 93, 97, 106, 113, 128, 144, 173, 193] := by
    by_contra hno
    have : (neg 32 ||| neg 42 ||| neg 43 ||| pos 44 ||| neg 46 ||| neg 48 ||| pos 53 ||| neg 56 ||| pos 64 ||| pos 72 ||| neg 86 ||| neg 96).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      simp [pos, neg, Nat.testBit_or, Nat.testBit_shiftLeft]
      omega
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 85/2=42 by decide, show 85%2=1 by decide] at ek; simp [b42] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 88/2=44 by decide, show 88%2=0 by decide] at ek; simp [b44] at ek
  · rw [show 93/2=46 by decide, show 93%2=1 by decide] at ek; simp [b46] at ek
  · rw [show 97/2=48 by decide, show 97%2=1 by decide] at ek; simp [b48] at ek
  · rw [show 106/2=53 by decide, show 106%2=0 by decide] at ek; simp [b53] at ek
  · rw [show 113/2=56 by decide, show 113%2=1 by decide] at ek; simp [b56] at ek
  · rw [show 128/2=64 by decide, show 128%2=0 by decide] at ek; simp [b64] at ek
  · rw [show 144/2=72 by decide, show 144%2=0 by decide] at ek; simp [b72] at ek
  · rw [show 173/2=86 by decide, show 173%2=1 by decide] at ek; simp [b86] at ek
  · rw [show 193/2=96 by decide, show 193%2=1 by decide] at ek; simp [b96] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have b42 : CertH5.Sinz.extAssign p w 42 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (42 : Nat) = CertH5.slot 41 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (41, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 41 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b44 : CertH5.Sinz.extAssign p w 44 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (44 : Nat) = CertH5.slot 43 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (43, true, false) (by decide)).mp ⟨i, (coord (q i) 43 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b46 : CertH5.Sinz.extAssign p w 46 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (46 : Nat) = CertH5.slot 45 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (45, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 45 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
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
  have b64 : CertH5.Sinz.extAssign p w 64 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (64 : Nat) = CertH5.slot 63 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (63, true, false) (by decide)).mp ⟨i, (coord (q i) 63 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b72 : CertH5.Sinz.extAssign p w 72 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (72 : Nat) = CertH5.slot 7 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (7, false, false) (by decide)).mp ⟨i, (coord (q i) 7 (by decide)).mp hq, by by_cases hs : s i = s 0 <;> simp [Q7.OrbitH5.layer, p, hs] at hl ⊢⟩
    cases hf
  have b86 : CertH5.Sinz.extAssign p w 86 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (86 : Nat) = CertH5.slot 21 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (21, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 21 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  have b96 : CertH5.Sinz.extAssign p w 96 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (96 : Nat) = CertH5.slot 31 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, by unfold Q7.OrbitH5.layer; simp [p]; cases h1 : s i <;> cases h2 : s 0 <;> simp_all⟩
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b32 b42 b43 b44 b46 b48 b53 b56 b64 b72 b86 b96
