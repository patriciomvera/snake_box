import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem Sheet.split (h : Sheet p k w d) (f : Nat → Bool) :
    w.countP f + (emptyCols w).countP f = cube.countP f := by
  have a := partition cube w f
  have eq : (cube.filter w.contains).countP f = w.countP f := by
    apply Nat.le_antisymm (C5FormatShared.subsetCount cube w f List.nodup_range)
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
    Nat.le_trans (C5FormatShared.subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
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
    Nat.le_trans (C5FormatShared.subsetCount _ _ _ (by decide)) (h.degree 31 hp0)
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


namespace C5SharedInput
def rootMap (g : Nat → Nat) : Replay.Store → Replay.Store
  | .tip i => .tip (g i)
  | .fork l r => .fork (rootMap g l) (rootMap g r)

theorem rootMap_claims {f : Nat → Bool} {bank : Replay.Store}
    (h : Replay.Good f bank) (s : Replay.Store) :
    Replay.Claims f (rootMap (Replay.get bank) s) := by
  induction s with
  | tip i => exact h i
  | fork a b ha hb => exact ⟨ha, hb⟩

def unpackIndex : Nat → Nat → Replay.Store × Nat
  | 0, _ => (.tip 0, 0)
  | d+1, x =>
    if x % 2 = 0 then (.tip ((x >>> 1) &&& 32767), x >>> 16)
    else
      let a := unpackIndex d (x >>> 1)
      let b := unpackIndex d a.2
      (.fork a.1 b.1, b.2)
end C5SharedInput


namespace Packed314Bank.R0

def H1 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(35,false,true),(35,true,false),(5,true,false),(27,true,false),(22,true,true),(31,true,true),(37,true,true),(7,true,true),(19,true,true),(19,false,false),(42,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

def H2 : Prop :=
let edge := fun x y : Fin 6 → Bool =>
    ∃ i : Fin 6, x i ≠ y i ∧ ∀ j, j ≠ i → x j = y j
  ∀ (s : Fin 52 → Bool) (q : Fin 52 → Fin 6 → Bool),
    (∀ i j, s i = s j → q i = q j → i = j) →
    (∀ i j, ((s i = s j ∧ edge (q i) (q j)) ∨ (s i ≠ s j ∧ q i = q j)) ↔
       i.val+1=j.val ∨ j.val+1=i.val) →
    ∀ a b c d e f : Nat, a+b+c+d+e+f = 46 → 2 ≤ b → 2 ≤ c → 2 ≤ d → 2 ≤ e →
    List.ofFn s = List.replicate (a+1) false ++ List.replicate (b+1) true ++ List.replicate (c+1) false ++ List.replicate (d+1) true ++ List.replicate (e+1) false ++ List.replicate (f+1) true →
  (∀ n ∈ ([0,12,48,60,31]:List Nat), ∃ i j, s i ≠ s j ∧
     q i = (fun h => n.testBit h.val) ∧ q j = (fun h => n.testBit h.val)) → ((∃ i, q i = (fun h : Fin 6 => (55 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (47 : Nat).testBit h.val) ∧ s i = s 0) ↔ False) →
((∃ i, q i = (fun h : Fin 6 => (37 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
((∃ i, q i = (fun h : Fin 6 => (7 : Nat).testBit h.val) ∧ s i = s 0) ↔ True) →
  (∀ z ∈ ([(35,false,false),(35,true,false),(5,true,false),(27,true,false),(22,true,true),(31,true,true),(37,true,true),(7,true,true),(19,true,true),(19,false,false),(42,true,false)] : List (Nat × Bool × Bool)), (∃ i, q i = (fun h : Fin 6 => z.1.testBit h.val) ∧ (s i == s 0) = z.2.1) ↔ z.2.2 = true) → False

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro A B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 jall
  by_cases en : ∃ i, q i = (fun h : Fin 6 => (35 : Nat).testBit h.val) ∧ (s i == s 0) = false
  · exact A s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun _ => rfl, fun _ => en⟩
      · exact jall z hmem)
  · exact B s q inj adj a b c d e f l b2 c2 d2 e2 sh has u0 u1 u2 u3 (fun z hz => by
      rcases List.mem_cons.mp hz with rfl | hmem
      · exact ⟨fun h => False.elim (en h), fun h => by cases h⟩
      · exact jall z hmem)

end Packed314Bank.R0

namespace Packed314Bank.Shared0
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def bank : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 2348851203) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (.fork (leaf 2348867587) (leaf 4496351235))) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 638797008801739530532833755139))))) (.fork (.fork (.fork (leaf 9060786307) (leaf 9329221763)) (.fork (leaf 9866092675) (.fork (leaf 10939834499) (leaf 13087318147)))) (.fork (.fork (leaf 9329238147) (.fork (leaf 9866109059) (leaf 10939850883))) (.fork (leaf 13087334531) (.fork (leaf 9866141827) (leaf 10939883651)))))) (.fork (.fork (.fork (.fork (leaf 13087367299) (leaf 10939949187)) (.fork (leaf 13087432835) (.fork (leaf 13087563907) (leaf 955748349207967563039883952259)))) (.fork (.fork (leaf 1089541) (.fork (leaf 20342374440963) (leaf 37934560485379))) (.fork (leaf 37935634227203) (.fork (leaf 78582687194285503361908741) (leaf 77524764762243))))) (.fork (.fork (.fork (leaf 81922811273347) (leaf 90718904295555)) (.fork (leaf 108311090339971) (.fork (leaf 81923079708803) (leaf 90719172731011)))) (.fork (.fork (leaf 108311358775427) (.fork (leaf 108311895646339) (leaf 108312969388163))) (.fork (leaf 117273036364967636236304517) (.fork (leaf 1105927) (leaf 12645390409731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21442020302851) (leaf 39034206347267)) (.fork (leaf 21442020368391) (.fork (leaf 79187223900077411688054791) (leaf 78624276406403)))) (.fork (.fork (leaf 83022322917507) (.fork (leaf 91818415939715) (leaf 109410601984131))) (.fork (leaf 83022725570691) (.fork (leaf 91818818592899) (leaf 109411004637315))))) (.fork (.fork (.fork (leaf 91819355463811) (leaf 109411541508227)) (.fork (leaf 109412615250051) (.fork (leaf 1122313) (leaf 13745036271623)))) (.fork (.fork (leaf 22541129293831) (.fork (leaf 13745036271621) (leaf 22541129293829))) (.fork (leaf 22541666230281) (.fork (leaf 110511187370119) (leaf 110511187370117)))))) (.fork (.fork (.fork (.fork (leaf 118480929112868742923075716) (leaf 1138699)) (.fork (leaf 14844413698051) (.fork (leaf 23641312026627) (leaf 41233498071043)))) (.fork (.fork (leaf 85221614641283) (.fork (leaf 85221748859011) (leaf 94018647187587))) (.fork (leaf 111610833232003) (.fork (leaf 119691183116071077963448452) (leaf 119691183188128672001376388))))) (.fork (.fork (.fork (leaf 1171471) (.fork (leaf 17043571204103) (leaf 25839664226311))) (.fork (leaf 43431850270727) (.fork (leaf 25840603766799) (leaf 43432789811215)))) (.fork (.fork (leaf 43433863553039) (.fork (leaf 113810124955783) (leaf 113811198697607))) (.fork (leaf 113811198828687) (.fork (leaf 120294539230241169366663302) (leaf 120295719821861886777966726)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 120295719893919480815894662) (leaf 1187857)) (.fork (leaf 44531361898505) (.fork (leaf 44532435656719) (leaf 44532435656713)))) (.fork (.fork (leaf 82208726765350394861289480) (.fork (leaf 82209907356971112272592904) (leaf 82209907429028706310520840))) (.fork (leaf 82209907429036952849072140) (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752))))) (.fork (.fork (.fork (leaf 1204243) (leaf 14844816416771)) (.fork (leaf 14844950634499) (.fork (leaf 28039358603267) (leaf 85222151577731)))) (.fork (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))) (.fork (leaf 1220629) (.fork (leaf 15944596496389) (leaf 29139004497941)))))) (.fork (.fork (.fork (.fork (leaf 46731190542357) (leaf 29138736029701)) (.fork (leaf 46730922074117) (.fork (leaf 46732801155093) (leaf 29139004465157)))) (.fork (.fork (leaf 46731190509573) (.fork (leaf 46732801187861) (leaf 46732801122309))) (.fork (leaf 83418980840614172431630340) (.fork (leaf 83418980840616371454885892) (leaf 86321931657349))))) (.fork (.fork (.fork (leaf 99516339658901) (leaf 117108525703317)) (.fork (leaf 99516071190661) (.fork (leaf 117108257235077) (leaf 117110136316053)))) (.fork (.fork (leaf 122108149311589196837830788) (.fork (leaf 122109329903209914249134212) (leaf 122109330011298504329281668))) (.fork (leaf 1237015) (.fork (leaf 17044108140551) (leaf 30238650343447))))))) (.fork (.fork (.fork (.fork (.fork (leaf 30238247673863) (leaf 84023517546404981246148614)) (.fork (leaf 84023517546408279781031942) (.fork (leaf 87421443301511) (leaf 100615985504407)))) (.fork (.fork (leaf 118208171548823) (.fork (leaf 100615582834823) (leaf 118207768879239))) (.fork (leaf 118209782161559) (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390))))) (.fork (.fork (.fork (leaf 122713866717090412655427718) (leaf 1253401)) (.fork (leaf 84626873552489231146975240) (.fork (leaf 84628054252200188107210772) (leaf 84628054252200188107210760)))) (.fork (.fork (leaf 84628054252200188107194376) (.fork (leaf 84122774184073) (leaf 101715094462613))) (.fork (leaf 101715094462601) (.fork (leaf 101715094446217) (leaf 123318403314792081432674440)))))) (.fork (.fork (.fork (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536)) (.fork (leaf 123318403422882320981590152) (.fork (leaf 26) (leaf 154)))) (.fork (.fork (leaf 3959660571) (.fork (leaf 2080595979) (leaf 3959676955))) (.fork (leaf 6107160603) (.fork (leaf 3959644179) (leaf 3959644171))))) (.fork (.fork (.fork (leaf 6107127819) (.fork (leaf 6107389979) (leaf 698225385127853240133640929290))) (.fork (leaf 10671595675) (.fork (leaf 10537361555) (leaf 10537361547)))) (.fork (.fork (leaf 12550643867) (.fork (leaf 10671579283) (leaf 10671579275))) (.fork (leaf 12550660251) (.fork (leaf 14698143899) (leaf 12550627475))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 14698111123) (leaf 12550627467)) (.fork (leaf 14698111115) (.fork (leaf 14698373275) (leaf 1015176725534081272640691126410)))) (.fork (.fork (leaf 1286173) (.fork (leaf 51129237069845) (leaf 51131384569883))) (.fork (leaf 85837127663781805736230924) (.fork (leaf 88521223397517) (leaf 86322065875085))))) (.fork (.fork (.fork (leaf 103914386186389) (leaf 121506572230805)) (.fork (leaf 121506572230797) (.fork (leaf 121508719730843) (leaf 124527476834463938610626700)))) (.fork (.fork (leaf 1302559) (.fork (leaf 17044242358287) (leaf 52228882915351))) (.fork (leaf 34636696870927) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582)))))) (.fork (.fork (.fork (.fork (leaf 87421577519247) (leaf 105014032031895)) (.fork (leaf 122606218076311) (.fork (leaf 105014032031887) (leaf 122606218076303)))) (.fork (.fork (leaf 122608365592731) (.fork (leaf 125132013540254747425161358) (leaf 1318945))) (.fork (leaf 35736342749201) (.fork (leaf 35736342732817) (leaf 35736342700049))))) (.fork (.fork (.fork (leaf 106113677910169) (leaf 123708011454623)) (.fork (leaf 106113677893785) (.fork (leaf 123708011454621) (leaf 123708011454617)))) (.fork (.fork (leaf 1335331) (.fork (leaf 21442960056323) (leaf 54428308889603))) (.fork (leaf 54428443107331) (.fork (leaf 54428711542787) (leaf 124805644050563))))))) (.fork (.fork (.fork (.fork (.fork (leaf 124805778268291) (leaf 124806046703747)) (.fork (leaf 124806583574659) (.fork (leaf 1351717) (leaf 29140078370853)))) (.fork (.fork (leaf 24741763391493) (.fork (leaf 55528357437477) (leaf 29139809902597))) (.fork (leaf 55528894308389) (.fork (leaf 55528088969221) (leaf 55528357404677))))) (.fork (.fork (.fork (leaf 88255274414894044026257412) (leaf 125905692565637)) (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668)))) (.fork (.fork (leaf 126945623585573977877397636) (.fork (leaf 1368103) (leaf 30239724216359))) (.fork (leaf 25841275035655) (.fork (leaf 56628003282983) (leaf 30239321546759)))))) (.fork (.fork (.fork (.fork (leaf 56628540153895) (leaf 56627600613383)) (.fork (leaf 30239724199943) (.fork (leaf 56628003266567) (leaf 127550160255335989672951942)))) (.fork (.fork (leaf 127550160291364786691915910) (.fork (leaf 57727112241189) (leaf 57727112241161))) (.fork (leaf 57727112224777) (.fork (leaf 89462576903014139050622984) (leaf 89464347826477860678582308))))) (.fork (.fork (.fork (leaf 89464347790445215167578120) (.fork (leaf 89464347826477860678582280) (leaf 89464347826477860678565896))) (.fork (leaf 1400875) (.fork (leaf 90068884532266470469812234) (leaf 128759233702948603344208010)))) (.fork (.fork (leaf 128759233702949702855835786) (.fork (leaf 1417261) (leaf 33538124898341))) (.fork (leaf 59926403964965) (.fork (leaf 59927477723179) (leaf 90671650296583557193433100)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 129361999467265690067828876) (leaf 129363770408741611182047396)))) (.fork (.fork (leaf 129363770354696766184784012) (.fork (leaf 129363770408741611182047372) (leaf 129363770408741611181998220))) (.fork (leaf 1433647) (.fork (leaf 25841409253391) (leaf 61026049810471))))) (.fork (.fork (.fork (leaf 34637770743823) (leaf 61027123585067)) (.fork (leaf 34637770711055) (.fork (leaf 91276186993368266130636814) (leaf 91277957943850287122169894)))) (.fork (.fork (leaf 91277957880799342247591950) (.fork (leaf 91277957943850287122169870) (leaf 91277957943850287122137102))) (.fork (leaf 131403384971407) (.fork (leaf 129966536164050399005032590) (leaf 129968307114532419996565670)))))) (.fork (.fork (.fork (.fork (leaf 129968307051481475121987726) (leaf 129968307114532419996565646)) (.fork (leaf 129968307114532419996532878) (.fork (leaf 1450033) (leaf 35737416622097)))) (.fork (.fork (leaf 35737416605713) (.fork (leaf 35737416572945) (leaf 132504104607919))) (.fork (leaf 132504104607917) (.fork (leaf 92487031319405306755432466) (leaf 92487031319406406267060242))))) (.fork (.fork (.fork (leaf 131177380490087439629828242) (.fork (leaf 131177380490088539141456018) (leaf 1482805))) (.fork (leaf 64325524299827) (.fork (leaf 93089501971846011145191444) (leaf 93091568025198314593337380)))) (.fork (.fork (leaf 93091568025198314593337364) (.fork (leaf 93091568007182266614972436) (leaf 93091568025198314593222676))) (.fork (leaf 131779851142528144019587220) (.fork (leaf 131781917195880447467733156) (leaf 131781917195880447467733140))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131781917177864399489368212) (leaf 131781917195878797998850196)) (.fork (leaf 131781917195880447467618452) (.fork (leaf 1499191) (leaf 65425170161715)))) (.fork (.fork (leaf 93694038668630720082395158) (.fork (leaf 93696104730989123407855654) (leaf 93696104730989123407855638))) (.fork (leaf 93696104730989123407757334) (.fork (leaf 105015642841239) (leaf 132384387839312852956790934))))) (.fork (.fork (.fork (leaf 132386453901671256282251430) (leaf 132386453901671256282251414)) (.fork (leaf 132386453874649108426571926) (.fork (leaf 132386453901671256282153110) (leaf 132386453901670706190794902)))) (.fork (.fork (leaf 106115288719541) (.fork (leaf 106115288719513) (leaf 136902151184567))) (.fork (leaf 106115288703129) (.fork (leaf 136902151184565) (leaf 136902151184537)))))) (.fork (.fork (.fork (.fork (leaf 1531963) (leaf 67624059232283)) (.fork (leaf 67624193450011) (.fork (leaf 67623924949019) (leaf 67623924883483)))) (.fork (.fork (leaf 138001394393243) (.fork (leaf 138001528610971) (leaf 138001260109979))) (.fork (leaf 138001260044443) (.fork (leaf 1548349) (leaf 35738221977645))))) (.fork (.fork (.fork (leaf 35738221977629) (.fork (leaf 68723839311925) (leaf 35738221912093))) (.fork (leaf 68723839311917) (.fork (leaf 68723839311901) (leaf 106115557138605)))) (.fork (.fork (leaf 106115557138589) (.fork (leaf 139101174472885) (leaf 106115557073053))) (.fork (leaf 139101174472877) (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1564735) (leaf 35738356211759)) (.fork (leaf 35738356211743) (.fork (leaf 69823350956087) (leaf 35738356146207)))) (.fork (.fork (leaf 69823350956079) (.fork (leaf 106115691372719) (leaf 106115691372703))) (.fork (leaf 140200686117047) (.fork (leaf 106115691307167) (leaf 140200686117039))))) (.fork (.fork (.fork (leaf 140200686117023) (leaf 134804600693310393056346270)) (.fork (leaf 192) (.fork (leaf 4362592317) (leaf 4362592289)))) (.fork (.fork (leaf 8657575999) (.fork (leaf 4362575905) (leaf 8657575997))) (.fork (leaf 4362477601) (.fork (leaf 792320313167227029817276104736) (leaf 12953575613)))))) (.fork (.fork (.fork (.fork (leaf 12953575609) (leaf 12953575601)) (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559217)))) (.fork (.fork (leaf 12953559201) (.fork (leaf 17248559293) (leaf 12953526449))) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897))))) (.fork (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395)))) (.fork (.fork (leaf 54430590853123) (.fork (leaf 54430859288579) (leaf 124807791796355))) (.fork (leaf 124807926014083) (.fork (leaf 124808194449539) (leaf 124808731320451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1613893) (leaf 55531042086981)) (.fork (leaf 46734412128261) (.fork (leaf 55530505150469) (leaf 97926681115941660810297348)))) (.fork (.fork (leaf 125908377215173) (.fork (leaf 117111478853765) (leaf 125907571875973))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 56630151012359))))) (.fork (.fork (.fork (leaf 98531217821732469624815622) (leaf 118211393167559)) (.fork (leaf 127007486189767) (.fork (leaf 113812943986823) (leaf 127008023060679)))) (.fork (.fork (leaf 118210990497927) (.fork (leaf 118211393151111) (leaf 137221566992417901034094726))) (.fork (leaf 128106595147973) (.fork (leaf 110514274869385) (leaf 128106595147913)))))) (.fork (.fork (.fork (.fork (leaf 128106595131529) (leaf 137826103698209809360273604)) (.fork (leaf 137825513366366805143617672) (.fork (leaf 137826103662177163849269384) (leaf 137826103698209809360273544)))) (.fork (.fork (leaf 137826103698209809360257160) (.fork (leaf 99740291233317385788735498) (leaf 138430640403998419151503498))) (.fork (leaf 1679437) (.fork (leaf 59929625469003) (leaf 51132727140421))))) (.fork (.fork (.fork (leaf 59928820162629) (.fork (leaf 59929625501773) (leaf 59929625468997))) (.fork (leaf 100344237589254090412032012) (.fork (leaf 100344827885064449117683724) (leaf 100344827939109294114947084)))) (.fork (.fork (leaf 100344827939107644646129676) (.fork (leaf 100344827939109294114897932) (leaf 1695823))) (.fork (leaf 61029271330891) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 100949364581849158054887438) (leaf 100949364644900102929465358)) (.fork (leaf 100949364644900102929432590) (.fork (leaf 131406606491851) (leaf 131405532717199)))) (.fork (.fork (leaf 131406606491847) (.fork (leaf 122609439662223) (leaf 131405532684431))) (.fork (leaf 139639713815582235803861190) (.fork (leaf 139639123456720932223631502) (leaf 139639713752531290929283214))))) (.fork (.fork (.fork (leaf 139639713815582235803861134) (leaf 1712209)) (.fork (leaf 44535523155985) (.fork (leaf 123709085573321) (leaf 132505178595529)))) (.fork (.fork (leaf 132506252353743) (.fork (leaf 132506252353737) (leaf 102158438020456222074355730))) (.fork (leaf 140848787191137255437123730) (.fork (leaf 140848787191138354948751506) (leaf 1744981)))))) (.fork (.fork (.fork (.fork (leaf 51133264076883) (leaf 48933972369477)) (.fork (leaf 51133264076821) (.fork (leaf 48933972254741) (leaf 64327135043605)))) (.fork (.fork (leaf 102762089264516544363790356) (.fork (leaf 102762974708232082422267924) (leaf 102762974726246480931749908))) (.fork (leaf 102762974726248130400518164) (.fork (leaf 121510330785989) (leaf 134705007206597))))) (.fork (.fork (.fork (leaf 121510330671253) (.fork (leaf 134705007206549) (leaf 134704470204565))) (.fork (leaf 141453323896930263275028676) (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)))) (.fork (.fork (leaf 141453323896930263274913940) (.fork (leaf 135804653068487) (leaf 122609976533143))) (.fork (leaf 135804116066455) (.fork (leaf 142057860602721072089546950) (leaf 142056975131983386175389846))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860575698924233867414) (leaf 142057860602721072089448598)) (.fork (leaf 1777753) (.fork (leaf 66526426865689) (leaf 103972048137830297584173128)))) (.fork (.fork (leaf 103971162662587912732344344) (.fork (leaf 123709622509781) (leaf 119311441764553))) (.fork (leaf 123709622509769) (.fork (leaf 136904298930391) (leaf 123709622509721))))) (.fork (.fork (.fork (leaf 119311441666201) (leaf 123709622493385)) (.fork (leaf 136904298930389) (.fork (leaf 136903762026697) (leaf 119311307448473)))) (.fork (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329))) (.fork (leaf 136903761928345) (.fork (leaf 1794139) (leaf 67626206978075)))))) (.fork (.fork (.fork (.fork (leaf 67626341195803) (leaf 67626072629275)) (.fork (leaf 138003542139035) (.fork (leaf 138003676356763) (leaf 138003407790235)))) (.fork (.fork (leaf 1810525) (.fork (leaf 68725718556749) (leaf 51132995575837))) (.fork (leaf 68725718491165) (.fork (leaf 105181121531399715726983196) (leaf 139103322218709))))) (.fork (.fork (.fork (leaf 123709890928797) (.fork (leaf 139103322218653) (leaf 143871470688569400049107100))) (.fork (leaf 1826911) (.fork (leaf 69825364353055) (leaf 105784551419033653416149022)))) (.fork (.fork (leaf 105785658228184424664186910) (.fork (leaf 123710025162959) (leaf 140202833862871))) (.fork (leaf 123710025162911) (.fork (leaf 140202833862863) (leaf 123710025097375))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140202833862815) (leaf 140202699514015)) (.fork (leaf 144476007398866557538582686) (.fork (leaf 144476007394360208863641758) (leaf 145080544100153216969933008)))) (.fork (.fork (leaf 145079400388508748315492512) (.fork (leaf 145080544100153216969932960) (leaf 145080544100153216701431968))) (.fork (leaf 145080544100152117189804192) (.fork (leaf 98) (leaf 226))))) (.fork (.fork (.fork (leaf 6913040483) (leaf 7718346851)) (.fork (leaf 7718363235) (.fork (leaf 6913024035) (leaf 7718396003)))) (.fork (.fork (leaf 7181459523) (.fork (leaf 7181459491) (leaf 7718330435))) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))))) (.fork (.fork (.fork (.fork (leaf 15504023779) (leaf 15772459235)) (.fork (leaf 16309330147) (.fork (leaf 15369789635) (leaf 15369789603)))) (.fork (.fork (leaf 15772475619) (.fork (leaf 16309346531) (leaf 15504007331))) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787))))) (.fork (.fork (.fork (leaf 16309313731) (leaf 16309313699)) (.fork (leaf 1193447346517305449837751713954) (.fork (leaf 1876069) (leaf 59930430972003)))) (.fork (.fork (leaf 64328477483107) (.fork (leaf 57731139264581) (leaf 57731139264549))) (.fork (leaf 59930162520101) (.fork (leaf 64328209031237) (leaf 64328209031205))))))) (.fork (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 128108474425541) (leaf 134706081079523)))) (.fork (.fork (leaf 130307497681093) (.fork (leaf 130307497681061) (leaf 134705544192197))) (.fork (leaf 134705544192165) (.fork (leaf 125909316706469) (leaf 146289027247455171178430628))))) (.fork (.fork (.fork (leaf 1892455) (leaf 61029942616163)) (.fork (leaf 65427989127267) (.fork (leaf 57731273482311) (leaf 57731273482279)))) (.fork (.fork (leaf 61029808365607) (.fork (leaf 65427854876743) (leaf 56631493189671))) (.fork (leaf 131407277777123) (.fork (leaf 135805726941411) (leaf 131407143526599)))))) (.fork (.fork (.fork (.fork (leaf 131407143526567) (leaf 135805190037703)) (.fork (leaf 127008828350631) (.fork (leaf 146893563953245979992965286) (leaf 1908841)))) (.fork (.fork (leaf 66527500754985) (.fork (leaf 66527500738601) (leaf 108807751488355205487820872))) (.fork (leaf 136905372803303) (.fork (leaf 132506789404873) (leaf 136904835915977))))) (.fork (.fork (.fork (leaf 136905372803301) (.fork (leaf 132506789388489) (leaf 136904835899593))) (.fork (leaf 136905372803273) (.fork (leaf 147498100659037338362216616) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (.fork (leaf 110016824881924623630630956) (leaf 139104396091621))) (.fork (leaf 132507057823917) (.fork (leaf 139104396091565) (leaf 148707174052606756505026764))))) (.fork (.fork (.fork (leaf 148707174039094307952623788) (leaf 1957999)) (.fork (leaf 69826438291535) (.fork (leaf 69826438291503) (leaf 61029808201775)))) (.fork (.fork (leaf 69826438094895) (.fork (leaf 110621361578709332567834702) (leaf 140203907735783))) (.fork (leaf 132507192058063) (.fork (leaf 132507192058031) (leaf 140203907735759)))))) (.fork (.fork (.fork (.fork (leaf 140203907735727) (leaf 132507191861423)) (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855)))) (.fork (.fork (leaf 149311710749391465442230446) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241))) (.fork (leaf 141303419363565) (.fork (leaf 132507192107185) (leaf 132507192074417))))) (.fork (.fork (.fork (leaf 132507057856689) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880)))) (.fork (.fork (leaf 1990771) (.fork (leaf 67627817787491) (leaf 67627952005219))) (.fork (leaf 67627683438675) (.fork (leaf 67627683438643) (leaf 138005152948451))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138005287166179) (leaf 138005018599635)) (.fork (leaf 138005018599603) (.fork (leaf 2007157) (leaf 68727597867109)))) (.fork (.fork (leaf 68727597867093) (.fork (leaf 68727597867061) (leaf 66528306045013))) (.fork (leaf 66528306044981) (.fork (leaf 66528305913909) (leaf 112434676557187077582389332))))) (.fork (.fork (.fork (leaf 112434528969722038816768052) (leaf 139104933028069)) (.fork (leaf 139104933028053) (.fork (leaf 139104933028021) (leaf 136905641205973)))) (.fork (.fork (leaf 136905641205941) (.fork (leaf 136905641074869) (leaf 139104664461525))) (.fork (leaf 139104664461493) (.fork (leaf 151125025727869210456785108) (leaf 151125025727869210456785076)))))) (.fork (.fork (.fork (.fork (leaf 151124878140404171691163828) (leaf 151125025714356761367576756)) (.fork (leaf 2023543) (.fork (leaf 69827109511271) (leaf 69827109511223)))) (.fork (.fork (leaf 66528440279095) (.fork (leaf 113039213249465437307715638) (leaf 140204444672231))) (.fork (leaf 140204444672215) (.fork (leaf 140204444672183) (leaf 136905775440087))))) (.fork (.fork (.fork (leaf 136905775440055) (.fork (leaf 136905775308983) (leaf 135805189939383))) (.fork (leaf 151729562424653919393988822) (.fork (leaf 151729562424653919393988790) (leaf 151729341059218685667492022)))) (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393833))) (.fork (leaf 70926621024345) (.fork (leaf 113643749955258445950943288) (leaf 113643749955258445950812216))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113643491687329514818043960) (leaf 113643749955258445145505848)) (.fork (leaf 113643749955257345633878072) (.fork (leaf 136905775554777) (leaf 152334099125940578825339096)))) (.fork (.fork (leaf 152334099125940578825207992) (.fork (leaf 152334099125940578019901624) (leaf 152334099125939478508273848))) (.fork (leaf 122) (.fork (leaf 250) (leaf 8523849851))))) (.fork (.fork (.fork (leaf 8389615731) (leaf 8389615723)) (.fork (leaf 8389615707) (.fork (leaf 8389615675) (leaf 8523833459)))) (.fork (.fork (leaf 8523833451) (.fork (leaf 8523833435) (leaf 8523833403))) (.fork (leaf 8255266907) (.fork (leaf 8255266875) (leaf 935920755438411884356153589818)))))) (.fork (.fork (.fork (.fork (leaf 17114833147) (leaf 16980599027)) (.fork (leaf 16980599019) (.fork (leaf 16980599003) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816731))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739))))) (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 70926889607277) (leaf 70926889607261))) (.fork (leaf 68727732019293) (.fork (leaf 68727732019261) (leaf 68727731888189))))))) (.fork (.fork (.fork (.fork (.fork (leaf 114852675792886373586534460) (leaf 139105067245805)) (.fork (leaf 139105067245789) (.fork (leaf 139105067245757) (leaf 139105067180253)))) (.fork (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236))) (.fork (leaf 2089087) (.fork (leaf 70927023825007) (leaf 70927023824991))))) (.fork (.fork (.fork (leaf 69827243728991) (leaf 69827243728959)) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 69827243532351)))) (.fork (.fork (leaf 115457138711701987074490430) (.fork (leaf 140204578889967) (leaf 140204578889951))) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))))) (.fork (.fork (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 2105473) (.fork (leaf 70927023808577) (leaf 70926889590849)))) (.fork (.fork (leaf 116061638510497148659695712) (.fork (leaf 141304358904001) (leaf 141304358772929))) (.fork (leaf 141304224686273) (.fork (leaf 141304224555201) (leaf 141303956250817))))) (.fork (.fork (.fork (leaf 141303956119745) (.fork (leaf 141303419248833) (leaf 4210947))) (.fork (leaf 4235779) (.fork (leaf 4243715) (leaf 4268551)))) (.fork (.fork (leaf 4276483) (.fork (leaf 4301323) (leaf 4309251))) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4276485) (.fork (leaf 4210951) (leaf 4227345)))) (.fork (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4309265))) (.fork (leaf 4243733) (.fork (leaf 4210967) (leaf 4260119))))) (.fork (.fork (.fork (leaf 4227353) (leaf 4260121)) (.fork (leaf 4276505) (.fork (leaf 4325657) (leaf 4342041)))) (.fork (.fork (leaf 4210971) (.fork (leaf 4243739) (leaf 4292891))) (.fork (leaf 4325659) (.fork (leaf 4342043) (leaf 4227357)))))) (.fork (.fork (.fork (.fork (leaf 4243741) (leaf 4292893)) (.fork (leaf 4210975) (.fork (leaf 4260127) (leaf 4243749)))) (.fork (.fork (leaf 4227369) (.fork (leaf 4260137) (leaf 4276521))) (.fork (leaf 4309289) (.fork (leaf 4210987) (leaf 4292907))))) (.fork (.fork (.fork (leaf 4309291) (leaf 4227373)) (.fork (leaf 4243757) (.fork (leaf 4292909) (leaf 4358445)))) (.fork (.fork (leaf 4210991) (.fork (leaf 4260143) (leaf 4292911))) (.fork (leaf 4210995) (.fork (leaf 4325683) (leaf 4227381))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4243765) (leaf 4276533)) (.fork (leaf 4210999) (.fork (leaf 4260151) (leaf 4276535)))) (.fork (.fork (leaf 4227393) (.fork (leaf 4260161) (leaf 4292929))) (.fork (leaf 4325697) (.fork (leaf 4227397) (leaf 4243781))))) (.fork (.fork (.fork (leaf 4211015) (leaf 4211019)) (.fork (leaf 4292939) (.fork (leaf 4309323) (leaf 4227405)))) (.fork (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4211023))) (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4243797)))))) (.fork (.fork (.fork (.fork (leaf 4227417) (leaf 4276569)) (.fork (leaf 4227421) (.fork (leaf 4243805) (leaf 4211039)))) (.fork (.fork (leaf 4260191) (.fork (leaf 4211043) (leaf 4243811))) (.fork (leaf 4276579) (.fork (leaf 4358499) (leaf 4227429))))) (.fork (.fork (.fork (leaf 4276585) (.fork (leaf 4227437) (leaf 4243821))) (.fork (leaf 4211055) (.fork (leaf 4227445) (leaf 4243829)))) (.fork (.fork (leaf 4260215) (.fork (leaf 4227449) (leaf 4276601))) (.fork (leaf 4325753) (.fork (leaf 4358521) (leaf 4211067))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4292987) (leaf 4358523)) (.fork (leaf 4227453) (.fork (leaf 4243837) (leaf 4211071)))) (.fork (.fork (leaf 4260223) (.fork (leaf 4227457) (leaf 4325761))) (.fork (leaf 4407683) (.fork (leaf 4432411) (leaf 4440451))))) (.fork (.fork (.fork (leaf 4465183) (leaf 4473219)) (.fork (leaf 4497955) (.fork (leaf 4505987) (leaf 4530727)))) (.fork (.fork (leaf 4538755) (.fork (leaf 4563499) (leaf 4440453))) (.fork (leaf 4424073) (.fork (leaf 4473225) (leaf 4505993)))))) (.fork (.fork (.fork (.fork (leaf 4424077) (leaf 4440461)) (.fork (leaf 4489613) (.fork (leaf 4505997) (leaf 4407695)))) (.fork (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424085))) (.fork (leaf 4440469) (.fork (leaf 4473237) (leaf 4407703))))) (.fork (.fork (.fork (leaf 4456855) (leaf 4473239)) (.fork (leaf 4424089) (.fork (leaf 4456857) (leaf 4473241)))) (.fork (.fork (leaf 4522393) (.fork (leaf 4538777) (leaf 4407707))) (.fork (leaf 4440475) (.fork (leaf 4489627) (leaf 4522395))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4538779) (leaf 4440477)) (.fork (leaf 4489629) (.fork (leaf 4407711) (leaf 4489631)))) (.fork (.fork (leaf 4424101) (.fork (leaf 4440485) (leaf 4473253))) (.fork (leaf 4407719) (.fork (leaf 4456871) (leaf 4473255))))) (.fork (.fork (.fork (leaf 4407723) (leaf 4489643)) (.fork (leaf 4506027) (.fork (leaf 4424109) (leaf 4440493)))) (.fork (.fork (leaf 4489645) (.fork (leaf 4506029) (leaf 4407727))) (.fork (leaf 4456879) (.fork (leaf 4489647) (leaf 4506031)))))) (.fork (.fork (.fork (.fork (leaf 4407731) (leaf 4473267)) (.fork (leaf 4424117) (.fork (leaf 4440501) (leaf 4473269)))) (.fork (.fork (leaf 4407735) (.fork (leaf 4456887) (leaf 4473271))) (.fork (leaf 4424125) (.fork (leaf 4440509) (leaf 4407743))))) (.fork (.fork (.fork (leaf 4489663) (.fork (leaf 4424129) (leaf 4456897))) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201)))) (.fork (.fork (leaf 4424133) (.fork (leaf 4440517) (leaf 4473285))) (.fork (leaf 4407751) (.fork (leaf 4456903) (leaf 4473287)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4424137) (leaf 4456905)) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))) (.fork (.fork (leaf 4489675) (.fork (leaf 4506059) (leaf 4407759))) (.fork (leaf 4456911) (.fork (leaf 4489679) (leaf 4407763))))) (.fork (.fork (.fork (leaf 4473299) (leaf 4522451)) (.fork (leaf 4424149) (.fork (leaf 4440533) (leaf 4473301)))) (.fork (.fork (leaf 4407767) (.fork (leaf 4456919) (leaf 4473303))) (.fork (leaf 4424157) (.fork (leaf 4440541) (leaf 4489693)))))) (.fork (.fork (.fork (.fork (leaf 4407775) (leaf 4456927)) (.fork (leaf 4489695) (.fork (leaf 4424161) (leaf 4456929)))) (.fork (.fork (leaf 4489697) (.fork (leaf 4522465) (leaf 4538849))) (.fork (leaf 4407779) (.fork (leaf 4440547) (leaf 4473315))))) (.fork (.fork (.fork (leaf 4555235) (.fork (leaf 4440549) (leaf 4473317))) (.fork (leaf 4407783) (.fork (leaf 4456935) (leaf 4424169)))) (.fork (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709))) (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4506095) (leaf 4424177)) (.fork (leaf 4456945) (.fork (leaf 4489713) (leaf 4506097)))) (.fork (.fork (leaf 4424181) (.fork (leaf 4440565) (leaf 4473333))) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335))))) (.fork (.fork (.fork (leaf 4424185) (leaf 4456953)) (.fork (leaf 4473337) (.fork (leaf 4522489) (leaf 4555257)))) (.fork (.fork (leaf 4407803) (.fork (leaf 4440571) (leaf 4489723))) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4440573)))))) (.fork (.fork (.fork (.fork (leaf 4489725) (leaf 4407807)) (.fork (leaf 1204235) (.fork (leaf 1138707) (leaf 10200743947)))) (.fork (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307))) (.fork (leaf 1138723) (.fork (leaf 1335435) (leaf 11543085067))))) (.fork (.fork (.fork (leaf 11543863340) (.fork (leaf 12080734260) (leaf 12214951990))) (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747)))) (.fork (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451))) (.fork (leaf 1138755) (.fork (leaf 1597579) (leaf 13825064971)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 14362001419) (leaf 14362435670)))) (.fork (.fork (leaf 745483) (.fork (leaf 1794059) (leaf 1138779))) (.fork (leaf 1794187) (.fork (leaf 15033171979) (leaf 15033524320))))) (.fork (.fork (.fork (leaf 876555) (leaf 1925131)) (.fork (leaf 1138795) (.fork (leaf 1925259) (leaf 16107044875)))) (.fork (.fork (leaf 16107266160) (.fork (leaf 942091) (leaf 1990667))) (.fork (leaf 1138803) (.fork (leaf 1990795) (leaf 16643981323)))))) (.fork (.fork (.fork (.fork (leaf 16644137080) (leaf 10200743955)) (.fork (leaf 10201751576) (.fork (leaf 286739) (leaf 1335315)))) (.fork (.fork (leaf 1204259) (.fork (leaf 1335443) (leaf 11543085075))) (.fork (leaf 11543928876) (.fork (leaf 12080799796) (leaf 12214255635))))) (.fork (.fork (.fork (leaf 12215017526) (leaf 1531923)) (.fork (leaf 1204283) (.fork (leaf 1532051) (leaf 548883)))) (.fork (.fork (leaf 1597459) (.fork (leaf 1204291) (leaf 1597587))) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14228283476))))))) (.fork (.fork (.fork (.fork (.fork (leaf 14362001427) (leaf 14362501206)) (.fork (leaf 745491) (.fork (leaf 1794067) (leaf 1204315)))) (.fork (.fork (leaf 1794195) (.fork (leaf 15033171987) (leaf 15033589856))) (.fork (leaf 876563) (.fork (leaf 1925139) (leaf 1204331))))) (.fork (.fork (.fork (leaf 1925267) (leaf 16107044883)) (.fork (leaf 16107331696) (.fork (leaf 942099) (leaf 1990675)))) (.fork (.fork (leaf 1204339) (.fork (leaf 1990803) (leaf 16643981331))) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040)))))) (.fork (.fork (.fork (.fork (leaf 94568200896536) (leaf 10201030680)) (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688)))) (.fork (.fork (leaf 113259898847256) (.fork (leaf 116558433779736) (leaf 117657945423896))) (.fork (leaf 10201292824) (.fork (leaf 14698086424) (leaf 123155503644696))))) (.fork (.fork (.fork (leaf 10201423896) (.fork (leaf 15771828248) (leaf 131951596797976))) (.fork (leaf 10201489432) (.fork (leaf 16308699160) (leaf 136349643374616)))) (.fork (.fork (leaf 11543085091) (.fork (leaf 11544059948) (leaf 12080930868))) (.fork (leaf 12215148598) (.fork (leaf 483363) (leaf 1531939)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1335355) (leaf 1532067)) (.fork (leaf 1597475) (.fork (leaf 1335363) (leaf 13825064995)))) (.fork (.fork (leaf 13825761358) (.fork (leaf 14228414548) (leaf 14362001443))) (.fork (leaf 14362632278) (.fork (leaf 745507) (leaf 1794083))))) (.fork (.fork (.fork (leaf 1335387) (leaf 1794211)) (.fork (leaf 15033172003) (.fork (leaf 15033720928) (leaf 1925155)))) (.fork (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899))) (.fork (leaf 16107462768) (.fork (leaf 1990691) (leaf 1335411)))))) (.fork (.fork (.fork (.fork (leaf 1990819) (leaf 16644333688)) (.fork (leaf 11543207980) (.fork (leaf 12550766636) (leaf 11543273516)))) (.fork (.fork (leaf 13087637548) (.fork (leaf 113261241024556) (leaf 117659287601196))) (.fork (leaf 11543470124) (.fork (leaf 14698250284) (leaf 123156845821996))))) (.fork (.fork (.fork (leaf 11543601196) (.fork (leaf 15771992108) (leaf 131952938975276))) (.fork (leaf 11543666732) (.fork (leaf 16308863020) (leaf 136350985551916)))) (.fork (.fork (leaf 100067638165556) (.fork (leaf 12080078900) (leaf 12550832180))) (.fork (leaf 12080144436) (.fork (leaf 13087703092) (leaf 113261777895476))))))) (.fork (.fork (.fork (.fork (.fork (leaf 117659824472116) (leaf 12080341044)) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 12080472116)))) (.fork (.fork (leaf 15772057652) (.fork (leaf 131953475846196) (leaf 12080537652))) (.fork (leaf 16308928564) (.fork (leaf 12214296630) (leaf 12550848566))))) (.fork (.fork (.fork (leaf 13087719478) (leaf 113261912113206)) (.fork (leaf 12214558774) (.fork (leaf 14698332214) (leaf 123157516910646)))) (.fork (.fork (leaf 12214689846) (.fork (leaf 15772074038) (leaf 131953610063926))) (.fork (leaf 12214755382) (.fork (leaf 16308944950) (leaf 548923)))))) (.fork (.fork (.fork (.fork (leaf 1597499) (leaf 1531971)) (.fork (leaf 1597627) (.fork (leaf 13825065019) (leaf 13825957966)))) (.fork (.fork (leaf 14227767355) (.fork (leaf 14228611156) (leaf 14362001467))) (.fork (leaf 14362828886) (.fork (leaf 1794107) (leaf 1531995))))) (.fork (.fork (.fork (leaf 15033172027) (.fork (leaf 15033917536) (leaf 876603))) (.fork (leaf 1925179) (.fork (leaf 1532011) (leaf 1925307)))) (.fork (.fork (leaf 16107044923) (.fork (leaf 16107659376) (leaf 942139))) (.fork (leaf 1990715) (.fork (leaf 1532019) (leaf 1990843))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16643981371) (leaf 16644530296)) (.fork (leaf 13825065027) (.fork (leaf 13826023502) (leaf 14227767363)))) (.fork (.fork (leaf 14228676692) (.fork (leaf 14362001475) (leaf 14362894422))) (.fork (leaf 745539) (.fork (leaf 1794115) (leaf 1597531))))) (.fork (.fork (.fork (leaf 1794243) (leaf 15033172035)) (.fork (leaf 15033983072) (.fork (leaf 876611) (leaf 1925187)))) (.fork (.fork (leaf 1597547) (.fork (leaf 1925315) (leaf 16107044931))) (.fork (leaf 16107724912) (.fork (leaf 942147) (leaf 1990723)))))) (.fork (.fork (.fork (.fork (leaf 1597555) (leaf 1990851)) (.fork (leaf 16643981379) (.fork (leaf 16644595832) (leaf 116562057658446)))) (.fork (.fork (leaf 117661569302606) (.fork (leaf 13825171534) (leaf 14698528846))) (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))))) (.fork (.fork (.fork (leaf 131955220676686) (leaf 13825368142)) (.fork (leaf 16309141582) (.fork (leaf 136353267253326) (leaf 117661971955796)))) (.fork (.fork (leaf 14227824724) (.fork (leaf 123159530176596) (leaf 14227955796))) (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16309190740) (leaf 14362042454)) (.fork (leaf 14698594390) (.fork (leaf 123159664394326) (leaf 14362173526)))) (.fork (.fork (leaf 15772336214) (.fork (leaf 131955757547606) (leaf 14362239062))) (.fork (leaf 16309207126) (.fork (leaf 136353804124246) (leaf 15033172059))))) (.fork (.fork (.fork (leaf 15034179680) (leaf 1925211)) (.fork (leaf 1794155) (.fork (leaf 1925339) (leaf 16107044955)))) (.fork (.fork (leaf 16107921520) (.fork (leaf 942171) (leaf 1990747))) (.fork (leaf 1794163) (.fork (leaf 1990875) (leaf 16643981403)))))) (.fork (.fork (.fork (.fork (leaf 16644792440) (leaf 15033262176)) (.fork (leaf 15772418144) (.fork (leaf 131956428636256) (leaf 15033327712)))) (.fork (.fork (leaf 16309289056) (.fork (leaf 136354475212896) (leaf 16107044971))) (.fork (leaf 16108052592) (.fork (leaf 1990763) (leaf 1925235))))) (.fork (.fork (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552))) (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427)))) (.fork (.fork (leaf 16644989048) (.fork (leaf 37850546188) (leaf 37984780302))) (.fork (leaf 38387613732) (.fork (leaf 38521847846) (leaf 38790381618)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 39193231434) (leaf 39327498320)) (.fork (leaf 39461732434) (.fork (leaf 39595999320) (leaf 39864483934)))) (.fork (.fork (leaf 5046837) (.fork (leaf 5128809) (leaf 42149421623))) (.fork (leaf 5210739) (.fork (leaf 5227125) (leaf 5292669))))) (.fork (.fork (.fork (leaf 5309055) (leaf 44162933309)) (.fork (leaf 5390985) (.fork (leaf 44968337983) (leaf 5571231)))) (.fork (.fork (leaf 5653161) (.fork (leaf 46444913219) (leaf 5735091))) (.fork (leaf 5751477) (.fork (leaf 5817021) (leaf 5833407)))))) (.fork (.fork (.fork (.fork (leaf 48458424905) (leaf 48592659017)) (.fork (leaf 49263829579) (.fork (leaf 6013653) (leaf 6095583)))) (.fork (.fork (leaf 6021709) (.fork (leaf 6177513) (leaf 6103631))) (.fork (leaf 6259443) (.fork (leaf 6267475) (leaf 113))))) (.fork (.fork (.fork (leaf 97) (.fork (leaf 118482109776547054372307076) (leaf 95118293049477))) (.fork (leaf 130304812884139) (.fork (leaf 131404458746027) (leaf 131404458745999)))) (.fork (.fork (leaf 135802505322647) (.fork (leaf 8657575969) (leaf 136617030250594996665729156))) (.fork (leaf 127008023109831) (.fork (leaf 137221566992414602499211398) (leaf 135804653068439))))))) (.fork (.fork (.fork (.fork (.fork (leaf 142057860602721072089546902) (leaf 123709622493337)) (.fork (leaf 123710025212113) (.fork (leaf 123709622460577) (leaf 134705812644067)))) (.fork (.fork (leaf 147498100627510491568734376) (.fork (leaf 132507192074449) (leaf 132507057856721))) (.fork (leaf 136905775554793) (.fork (leaf 136905641238713) (leaf 4260217))))) (.fork (.fork (.fork (leaf 4424093) (leaf 4456863)) (.fork (leaf 4522419) (.fork (leaf 4456895) (leaf 4506083)))) (.fork (.fork (leaf 4424189) (.fork (leaf 4456959) (leaf 13422362635))) (.fork (leaf 13422911560) (.fork (leaf 13422362643) (leaf 13422977096)))))) (.fork (.fork (.fork (.fork (leaf 109961363914776) (leaf 13422362659)) (.fork (leaf 13423108168) (.fork (leaf 109962706092076) (leaf 116559775957036)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 109963377180726) (leaf 13422362683))) (.fork (leaf 13423304776) (.fork (leaf 13422362691) (leaf 13423370312))))) (.fork (.fork (.fork (leaf 113263120072776) (.fork (leaf 116561655005256) (leaf 117661166649416))) (.fork (leaf 13422518344) (.fork (leaf 14698479688) (leaf 123158724870216)))) (.fork (.fork (leaf 13422649416) (.fork (leaf 15772221512) (leaf 131954818023496))) (.fork (leaf 13422714952) (.fork (leaf 16309092424) (leaf 136352864600136))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem bankLink {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) bank :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [8, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 9] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.sepC 2 (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [6, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 34] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 18, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 11] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 6 (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide))), ⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))), (sz.lift (by decide) (m.sepC 7 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 15, 39] (by decide))), (sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 8 (by decide))), (sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 9 (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))), (sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 26] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), (sz.lift (by decide) (m.sepC 11 (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), (sz.lift (by decide) (m.upC 11 1 [10, 9, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [9, 3, 27] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), ⟨(sz.lift (by decide) (m.pinC 12 0 (by decide))), (sz.lift (by decide) (m.pinC 12 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), (sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 13 (by decide))), ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), (sz.lift (by decide) (m.upC 13 0 [12, 29, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide))), (sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 14 (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 0 [12, 10, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), ⟨(sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))), (sz.lift (by decide) (m.sepC 15 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide))), (sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 16 (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [17, 18, 0] (by decide))), (sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.sepC 17 (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.sepC 18 (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), (sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 19 0 [18, 17, 51] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 19 0 [17, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))), (sz.lift (by decide) (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 20 (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))), ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), (sz.lift (by decide) (m.upC 21 0 [20, 17, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 22 (by decide))), ⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 18, 54] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 30, 6] (by decide))), (sz.lift (by decide) (m.upC 22 0 [20, 30, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 0 [18, 30, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.sepC 23 (by decide))), (sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.sepC 25 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 25 0 [24, 29, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 0 [24, 30, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 1 [26, 25, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 28 (by decide))), (sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [24, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.sepC 29 (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 30 (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide))), (sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 31 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 63] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 33 (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 2] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [33, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 37 (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [36, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [39, 33, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.sepC 38 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [36, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [36, 54, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.sepC 39 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide))), (sz.lift (by decide) (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.sepC 41 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 43, 45] (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 43, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 0 [43, 33, 9] (by decide))), (sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [40, 45, 33] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), (sz.lift (by decide) (m.upC 41 1 [33, 57, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 43 (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [41, 59, 11] (by decide))), (sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 47] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 47, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [42, 47, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 35, 59] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 35, 11] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), ⟨(sz.lift (by decide) (m.sepC 44 (by decide))), (sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), ⟨(sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), (sz.lift (by decide) (m.pinC 48 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [50, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [50, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [52, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [52, 16] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))), ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 57] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 51, 17] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 17] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 50 (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [51, 48, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [51, 48, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 34, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.sepC 51 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 51 0 [50, 59, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 0 [49, 59, 19] (by decide))), (sz.lift (by decide) (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), ⟨(sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))), (sz.lift (by decide) (m.sepC 54 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 63] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [53, 51, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 0 [58, 60, 48] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 24] (by decide))), (sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide))), ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), ⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 58 (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 50] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), (sz.lift (by decide) (m.upC 58 1 [50, 42, 26] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 51] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 0 [63, 51, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 1 (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 62] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 56] (by decide))), (sz.lift (by decide) (m.upC 60 0 [61, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [61, 28] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 56] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [62, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [62, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [62, 28] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 63, 53] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 63, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 53, 29] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 45, 29] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [63, 60, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [63, 60, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 46, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 63 (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), (sz.lift (by decide) (m.bitC 0 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), (sz.lift (by decide) (m.conC 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 0 2 (by decide))), ⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 1 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 7 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 0 (by decide))), (sz.lift (by decide) (m.bitC 10 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 11 0 0 (by decide))), (sz.lift (by decide) (m.bitC 11 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), (sz.lift (by decide) (m.bitC 11 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 1 (by decide))), (sz.lift (by decide) (m.bitC 12 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), (sz.lift (by decide) (m.bitC 13 0 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 13 0 1 (by decide))), (sz.lift (by decide) (m.bitC 13 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 0 1 (by decide))), (sz.lift (by decide) (m.bitC 17 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 19 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), (sz.lift (by decide) (m.bitC 20 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 0 3 (by decide))), (sz.lift (by decide) (m.bitC 21 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 2 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 0 1 (by decide))), (sz.lift (by decide) (m.bitC 22 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), (sz.lift (by decide) (m.bitC 25 0 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 25 0 1 (by decide))), (sz.lift (by decide) (m.bitC 25 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 26 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 0 1 (by decide))), (sz.lift (by decide) (m.bitC 26 0 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 0 1 (by decide))), (sz.lift (by decide) (m.bitC 31 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 0 (by decide))), (sz.lift (by decide) (m.bitC 33 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 34 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 41 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 43 0 0 (by decide))), (sz.lift (by decide) (m.bitC 43 0 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), (sz.lift (by decide) (m.bitC 46 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 46 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 4 (by decide))), (sz.lift (by decide) (m.bitC 49 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 51 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 57 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 58 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 0 (by decide))), (sz.lift (by decide) (m.bitC 59 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 0 4 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), (sz.lift (by decide) (m.bitC 60 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), (sz.lift (by decide) (m.bitC 62 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 62 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 63 0 0 (by decide))), (sz.lift (by decide) (m.bitC 63 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), ⟨(sz.lift (by decide) (m.conC 6 (by decide))), (sz.lift (by decide) (m.bitC 0 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 8 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 3 (by decide))), (sz.lift (by decide) (m.conC 9 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), ⟨(sz.lift (by decide) (m.conC 10 (by decide))), (sz.lift (by decide) (m.bitC 1 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), (sz.lift (by decide) (m.bitC 3 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 5 1 0 (by decide))), (sz.lift (by decide) (m.bitC 5 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 3 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 9 1 2 (by decide))), (sz.lift (by decide) (m.bitC 10 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 1 (by decide))), (sz.lift (by decide) (m.bitC 11 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 4 (by decide))), (sz.lift (by decide) (m.bitC 12 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), (sz.lift (by decide) (m.bitC 12 1 3 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 17 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 17 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 20 1 0 (by decide))), (sz.lift (by decide) (m.bitC 20 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 0 (by decide))), (sz.lift (by decide) (m.bitC 21 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 3 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 22 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 3 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 1 (by decide))), (sz.lift (by decide) (m.bitC 25 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 1 (by decide))), (sz.lift (by decide) (m.bitC 26 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 29 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 29 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 30 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 1 1 (by decide))), (sz.lift (by decide) (m.bitC 33 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 1 (by decide))), (sz.lift (by decide) (m.bitC 34 1 2 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 36 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), (sz.lift (by decide) (m.bitC 38 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 38 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 1 1 (by decide))), (sz.lift (by decide) (m.bitC 41 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 42 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 42 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 45 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 46 1 0 (by decide))), (sz.lift (by decide) (m.bitC 46 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 0 (by decide))), (sz.lift (by decide) (m.bitC 47 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 47 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), (sz.lift (by decide) (m.bitC 47 1 4 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 49 1 1 (by decide))), (sz.lift (by decide) (m.bitC 49 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 1 1 (by decide))), (sz.lift (by decide) (m.bitC 51 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 54 1 3 (by decide))), (sz.lift (by decide) (m.bitC 55 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 2 (by decide))), (sz.lift (by decide) (m.bitC 55 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 57 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 1 1 (by decide))), (sz.lift (by decide) (m.bitC 57 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), (sz.lift (by decide) (m.bitC 59 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), (sz.lift (by decide) (m.bitC 59 1 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 8 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 32 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 28 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 41 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 42 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 47 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 56 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 11 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 25 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 28 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 21 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 38 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 28 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 42 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 42 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 42 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 42 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 42 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 42 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 42 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 42 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 44 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 52 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 52 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩, ⟨(sz.holeEC 5 (by decide)), ⟨(sz.holeEC 6 (by decide)), (sz.holeEC 8 (by decide))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.holeEC 11 (by decide)), (sz.holeEC 12 (by decide))⟩, ⟨(sz.holeEC 13 (by decide)), ⟨(sz.holeEC 14 (by decide)), (sz.holeEC 16 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 1 (by decide)), ⟨(sz.scPropC 2 0 (by decide)), (sz.scIncC 2 1 (by decide))⟩⟩, ⟨(sz.scPropC 3 0 (by decide)), ⟨(sz.scPropC 3 1 (by decide)), (sz.scPropC 4 0 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 4 1 (by decide)), (sz.scIncC 5 1 (by decide))⟩, ⟨(sz.scPropC 5 1 (by decide)), ⟨(sz.scIncC 6 2 (by decide)), (sz.scPropC 7 2 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 8 2 (by decide)), ⟨(sz.scIncC 8 3 (by decide)), (sz.scPropC 9 2 (by decide))⟩⟩, ⟨(sz.scPropC 9 3 (by decide)), ⟨(sz.scPropC 10 2 (by decide)), (sz.scPropC 10 3 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.scIncC 11 3 (by decide)), (sz.scIncC 11 4 (by decide))⟩, ⟨(sz.scIncC 12 4 (by decide)), ⟨(sz.scPropC 12 4 (by decide)), (sz.scPropC 13 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scCapC 13 (by decide)), ⟨(sz.scPropC 14 4 (by decide)), (sz.scCapC 14 (by decide))⟩⟩, ⟨(sz.scPropC 15 4 (by decide)), ⟨(sz.scCapC 16 (by decide)), extraU0⟩⟩⟩⟩, ⟨⟨⟨extraU1, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [15, 63] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [38, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 47 1 [43, 39, 15] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.upC 59 1 [57, 51, 27] (by decide))), (sz.lift (by decide) (m.bitC 59 0 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 13 1 0 (by decide))), (sz.lift (by decide) (m.bitC 14 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 3 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), (sz.lift (by decide) (m.pairC 4 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 35 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 42 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 55 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
end Packed314Bank.Shared0


namespace Packed314Bank.L0Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed314Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x1bc1ebd075e81af06af4157b015e0e5e832f40978117b802f07cf41e7a073c1b3d059ec06783a7a0d3d029e049ef009e0f1e838f40c78347a0a3d808f070f4187a043c083dc00783fba0fdd03ee0deec17b807ba1ddd06ee02eef86770277403ba1edc0edd036ec35b815ba02dd0e6e066ee04dc08dd006e87d703d740ebb0dae05ae80d743ab81abbc0ab812ba015d0f2e072e819761a5c0a5d012e871703177022e042e801743f381f3b03ce0dce82e7407383b3bf06ce02ce8267403383d3a0e9d81a706a74153a029c1c9dc1938093a089d004e0f8e83c76071c1b1d058e80c707477834701474123a011c1e1d070ec0c38343a0a1d010e0e0ee0c1c041d040e800707fb60fec07ed0df682fb00fb7c3bd81bda05ed0cf604f6807b61eec0eed037686bb02bb701760e76833b409d811da00ed87db03db40eda1b6c0b6de036c1d6d06b6815b025b402db0f360736819b434d814db809b071b418da046c086d801b07eb41f5a07ac1badfc1758075a1dad06d602d6866b609ac01ad0f5683ab01ab70d56055680ab43958195a04ad822b002b43e5a0f2c072de1b2c0b2d0196874b034b40a5b04960096878b41c580c5b868b028b4045a1c2c0c2d810b020b4005a1fcc0fcdf03e60de682f3407983b9a0dcd817306734139a01cc1ecdc1d980d9a1acd05660166873360ccc04cd0466803307d3783d301d34369a0b4c034d0ea6c1a980a9a094d00a60f26e0e4c064d0d268293009361c4c0c4d0226821300137e1f8c0f8d03c686e302e34071b0ec606c6816341318031b87a303a340d1a1a8c0a8d0146c3918191a048d04460046f0f86078681c343618161a030d8743034340a1a090c010dc3c181c1a060d0d060506c0418381a0c0d02060406f800307fd41fea07f41bf505fac07e83bea0df502fa0cfae09f401f50f7a83bd01bd435eb057a017a873d419e809ebc11e801ea1f7507ba03ba86dd60b7403750eba835d015d704ba00ba879d41ce80ceb0d3a053a809d438e818ebfc08e810ea00750fda07da81ed61bb40bb501da876d036d702da0cda826d403683d6a0eb581ad06ad4156a02b41cb5e0cb404b5045a802d07cd41e6b039a0d9a82cd406683a6b834d014d4126a01341e35838d018d4346a0a340235f0e1a061a810d41068006a1fd583f501f5437aa0bd403d5c3ba81baa05d50cea04ea807561ed40ed5036a86b502b5780b50735419aa04d408d5006ac3ea81eaa07550daa05aae03541d5506aa81550255601541e55072a819506957e0a5402550e2a83150115410ab002a0fca83e540f28372b82e500e543b2a0d94059504cac03283d2a0e95034a0d4af054a014a872541928092a0895802507c541e2a07141b15c1628062a1d15068a028ac1228022a1e15070a030af868502854042a1c140c15020ac1028002a1fe507f203f2e1be40be501f28779037940bcb0cf204f2807943dc81dcbc0dc835ca0ae501720e728339604e408e5007287d903d9703b20db282d9406c83acb06b202b28259402c83ccbf83990199434ca0a6402650e32c18c808ca086500320fd2e0fa407a50dd282e900e943b4b06d202d28269403483d4bc1d480d4a1aa505520152872960ca404a50452802907c970792039286c941648064b0e920692814941248024be1e240e250312868902894044b0e120612810941048004b87f103f140f8a1bc40bc501e2c3b881b8a05c50ce204e2f00e20f6283b140d88358a0ac580b107314198a04c408c5c01883e8a0f4503a20da2c1688068a1d4506a202a2fc1288028a1e4507220322869160a4402450e228311011170422002287e141f080f0a1b8582e100e143b0a0d840585e098401850f4283a101a14350b05420142872141908090b8221002143e0a0f04070586c102c14060a1d040d05f02820482804143c081c0a0605868102814040a1c040c05c0808100a00050ffc07fcc0ff037f20bf901fc0efcf06fc02fc867e413f003f21ef983be01be435f20af802f9c39f019f204f9047c007cc3ef01ef207790dbc05bcff80de075e41af20578097900bcc3cf01cf206790d3c053ce02781c79063c811e021e400f30fdc07dc81ee437701773c07703b720db902dc0cdc826e601b81eb9075c81ae06ae7055c015c872e419700973045c005c87ce41e700e73e1b380b39019c874e034e40a73049c009c878e41c700c73868e028e404721c380c39021cc107000721fd907ec03ecf0dec05ec80f643bb01bb205d986760276403b21ed80ed9c0db035b20ad9016c0e6cc19b009b208d9006c0facfc1eb00eb21b5905ac01ac875660d58055904ac805607967072c032c8696414b004b21c5983160116410b200581f99e0f9807990dcc82e600e643b3306cc02cc8266403303d3383a601a6435320a980299872603264093208980099f0f8c078c81c643630163203198746034640a3209180119c3c301c3206190d0c050c808661c180c19020c82060006787fa03fa40fd21be80be901f4c3bd01bd205e90cf404f4e01e81ee9077481ba06ba60ae802e90e74833a013a7f0474007487da41ed00ed21b6982da00da43ad20d680569c12d002d21e6907340334869a60a6802690e34831a011a7821a001a43f520fa807a90dd4c175007521da906d402d4e19a809a900d487aa03aa606a81aa9055480aa072a7c1950095208a900540f9483ca607281b29059480ca074a706940294824a402503c520e29818a068a4145202281c29e0c2804290414800a07f241f9303e40de482f2407903b93837201724339209c801c987b203b240d921ac80ac9f80b207324199204c808c90064c3e901e9207490da405a4e03481d4906a481520252402930f2407248192434901493c049038920c4902240424801261f880f8903c486e202e2701c40ec4836240b10131300c40f4483a240d103513e0a8802890e44832201224111300440f8483c240e10361382c200c243a120d0805090484c02103c120e0903040d04f0504010487024181008120809800207fc41fe207f01bf1c17e007e21df106f802f8c33e013e201f10f780778ff03780d7882bc405e039e20cf1813c023c401e21f700f71c0ee036e20b7101b80eb8835c60570097100b8879c039c7819c069c414e202701c710638c08e010e200710fd807d8e07b01bb105d880ec076c60db005b10cd8826c006c7c3d601d6206b10d58055880ac61cb00cb10258822c002c70f98079881cc4366016620331874c034c40a6209300131e1e300e310318868c028c404630e180618810c41060006387f403f440fa21bd00bd180f4077441ba205d019d1f8274007443da20ed006d10d68c15a005a21cd106680268e08d000d10fa883d401d4436a305a801a8875441aa00aa3c12a002a21e5107280328869460a5002510e288314011470428002887e441f200f230dc805c880e443b201b23e0590099100c887a403a440d230d48054880a443920192381240224401221f100f110388c3620162203110e880688f02880488804443c201c22061186840284404221c100c11c0820102200110ff007f0c0fc037c20be101f00ef0fe0de005e10cf08278007843dc30770037086b8415c005c387380338409c208e000e10fb0c1ec00ec21b6105b001b0f0eb006b08158412c002c21e6183980198434c20a600261c38c018c2046104300030c3f401f4207a10dd005d0f80e8076841b4205a009a100d0c3d401d4206a10d500550e02a01ca1065081280228401430f90079081c8436401643c06403a420d2102900490804861e200e21031086880288701100e10830840840104300100fe083f040f803783f05e001e0877041b800b8219c18270007043d820ec006c1c3580158202c10e6006608130608c000c10fa083d001d0786d002d0406821d400d4102a0c128002821e4107200320e1a400a41012087100310604400841002087e003e07c0f0037020b8101c00ec0836060580098100c087a003a0703400d4082a0405003903064002408220401003e03c1e000e021b0105800180874060d00050104808040078070700030086804140004030e0006008100410000003ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1fbd1178c769c79e309971678c58bc69e3156f1278c797c71e315df1478c7c8c61e315d91078c7c447ee31ed317b8c274c6ee315d313b8c294c76e31e5315b8c554c66e30c5311b8c24cc7ae30b8b16b8c2f4c6ae30cb312b8c2ecc72e30bf114b8c206462e31fe910b8cb1c47ce3092b1738c78ac6ce33a611338c7cc474e317311538c593c64e309411138c2da478e30d4104404b1c6100234718fb8891c62a8a38718ba68a1c6142a307185ad881c62b763fb1863d8bec63a9a37b185a689ec615923bb18b068aec6191a33b1869288ec62baa3db184028b6c6131235b185a0896c6110239b185688a6c63ed231b18ad487f32436308011f58c5dc45d631f711b58c55144d631f4d1d58c570c556331d11958c24ac45630aeb1e58c2d6c59630c7b1a58c201c496309871c58c8e8451631d4d1858c2d3441630c0d1f98c2a345e630c891b98c2a244e63088d1d98c5e24566308491998c349446631e851e98c7c4c5a6335d11a98c298c4a631e7d1c98c75f452631da71898c265c4263162f1f18c55bc5c631e5f1b18c57644c631f111d18c7b4c546315d31918c294c446315531e18c314c586309331a18c5acc48630bb31c18c2fc450631d491818c206440631fe91fe8c28c45fa30a211be8c32a44fa315711de8c220457a31d6b19e8c26a447a3162b1ee8c2a3c5ba30b9b0b5c4d7463e9a25d18ae18e74618ba29d1852e876f263a31f7110e8c7d347da315c31768c78ac6da30b6b1368c2b6c75a30bdb1568c55ec65a33a611168cad0479a30b711668cc54469a33b511268c5ab471a30c5d1468c297461a31fa31068c218c7ea31dbd17a8c32246ea317fb13a8c30ac11d53b518fb88ad462b86335185d188d462f463d518f918b5464ca23551864489546169a395184758a54618561fba98a8c300442a30a151f28c57445ca31ed11b28c299460a1265186008e9463ee22a51850a8c9462f12225186448f14611d62c5186158d1463d76245186468e146166a285185e88c14673221de49028c30047f23361117c8ca6446f23092b13c8c78ac77230b6b15c8c2f6c67233a6111c8cad047b231fe516c8c5f946b230b7112c8c2f0473231ea104a04a6463ee231918aa2886463e9a3e918ae18ba46142a3691857589a4616b63a91863d8aa463df63291840388a4647423c918ea68b246169a349185de892462f7a389186068a24614ba30918f6e8824615c63f119d908bc46191237118ed389c462c5e3b118aef8ac46145a3311842488c462dba3d118aec8b4461a4a3511848c894463e2239118f428a4463da631118529884463f663e118ab98b846143215589b08c20044c2317711d08c7dc4542315451908c7d34442315c31e08c7824582309091a08c2924482330e11c08c753450230b4d1808c7d2440230ac91ff0c21345fc33a611bf0c24ac4fc30b5b1df0c201c57c3098719f0c349447c30bbd1ef0c7b8c5bc30a5d1af0ce6844bc30a631cf0c5d5453c31da718f0c265c43c3162f1f70c55bc5dc31e5f1b70c22444dc31ed31d70c274c55c30a531970c794c45c30c531e70c24cc59c30cb31a70c342c49c30bf11c70ca98451c3376104404c38618f620e19e308fd8612562f618b988e9826ec3080113b0c7dc476c3154515b0c7d2466c30ac911b0ce9847ac3092b16b0c2d6c6ac30c7b12b0c201c72c30d2514b0c2d3462c317bd10b0c20147cc3160d1730c25746cc309891330c5d0415293a618f158ae8254c308211930cf18444c33ba10ea64f18618022c618fdd8d18618f6246186158e1861256286184158c18616d6206185ed8fe8656822fa184a08de8616e227a185e087f9277430b8d04cf4ae8616d633a195a0875c247431f711ed0c55145b4315c31ad0c77e44b430bf906924e6863ee229a18ae18c6863c1221a18fc68fa862fde0a629750c57646d431f111350c574c754315531550c2ecc3bd132a1840088a862ffe3ca18fdb8b2862cde08809a50c200449430a291c50c24dc110128a184e18c2862eaa20a18b8a8fc863e2a2f218aca8dc862ac627218b4682c8a76431f711590c570c66430aeb1190c31ec7a4308071690c261c6a430c891290c753472430b4d1490c2ef46243088d1090c2c4c14c53e218fa68b886113a36218b4e85ab24c431f711d10c9d042b852a218bb88c886113a22218b4e8f0867f822c2194108d08677822421851b8e086126e27c09410c5dc4604316c71010c771c4f813fc18bb88bf0615ce37c18af389f065d820bf09de0c5dc457831f7119e0c7d34478315c31ee0cfb045b830bf11ae0cbb044b830b251ce0c553c538309af18e0c21bc4383156f1ba04fb06129e24c09760c20046d8309331360c2ccc75830a531560c554c658315b31160c254c798308191660c7fa4698316290440493063ee238c18fa68a3062b8630c1857c883062d9e3f4185e78bd062c5e37418b5689d063cf63b419ca0855ea56830c0119a0c318446830a6104a04f5063ee22d418ae18d506105625418f158e5061856294184958c5063f76214185758f906130e2e418ea68d906169a26418bc68e9063f1a2a4185318c906111a0c889120c200478831fff1620c26dc68830baf044049106180238418fa68a1062fca30418ff2881063aca3f8185b28be066d023781849589e063c563b818abd8ae0612823381863285ab247030c011ec0ce2045b0317e51ac0c7f944b030b651cc0cda045303092b18c0c78ac43030b6b1f40c25045d030bc105b84da062b862681863d8ea06100e2a8184c38ca063a9a228185a68f2062f1a2c81862a8d20614c624818571826f271031f711440c576c61030bdb1040c5f6c7e030c2b1780c24ac6e030b2b1380c23ac76030c7b1580c5dac66031d4d1180c2d347a030b711680c7e346a03178906444940617e2390184408a406166631018aa98254a420317711f00c5ffc5c03082f1b00c317c17e126018aa28e80610a62a0185de8c806169a220186038f00616560a7a9600c2004680317711200c314c700309331400c220460031e4f1000c7abc17e1) (ReplayFast.packedGroup 6 0x23799a8c8b5e27af30a650ef24b5e62e9a35798aec895e63e2239798f698a5e62ba631798529885e62aa63e7986298b9e61716367985d9899e679b23a799d1c8a9e650f232798fde889e63b4e3c7984cb8b1e62ade34798aef891e62c7e3879920c82a3a50f30c01183cc7dc440f315c31fdcc28545f7309111bdccca644f731d4d1ddcc2d3457730c0d19dcce0e4477317f11edcc7d245b731f8d1adcc33244b73084d1cdcca4e45373092b18dcc56ac4373091b1f5cc7c6c5d73169b1b5cc77ec4d7308071d5cc261c55730a63195cc2b8c457317bd1e5cc76f45973091d1a5cc227449733e211c5cc7cf451730819185cc7fa441731e7b1f9cc75ec5e730ca91b9cc79a44e730c2b1d9cc7cac56731759199cc55ac4673172b1e9cc58645a732b411a9cc76644a7309711c9cc270419c1293986008c4e63c56213985358f8e617b62e398abd8d8e64d32263995a08d7627473174d151cc2b1c64730ce7111cc553c787317cf161cc78bc68730b2f121cc9064101d383986008a0e63ee2303998ec880e65b323fd98bc48bf663ce237d9864489f6611d63bd985758af66185633d9849588f6610d63dd98aed8b7662af635d99f10897663fca39d9859a8a76617820c3098ecc7dc443b30a711f6cc59c45db322d91b6cc24ac4db30aeb1d6cc322455b3088d196cc7e247eb122d995ac8300279b3174d166cc767469b30ca7126cc7c5c71b3086f146cc777c61b317df106cc90643e1d3f5986008bd665b3237598b3889d6672b23b5984958ad6612d6335985ed88d662af63d599f108b5662fca35598f5089566136a15b09cacc300452b315c318acc285442b3091b1f2cc7c6c5cb3169b1b2cc7bec4cb308071d2cc261c54b33b21192cc298c44b3091d1e2cc5a7458b33e211a2cc763448b30b131c2cc206450b31fe9182cc25ec40b31dbd1fccc32a45f331e691bccc58ac4f3316dd1dccc79ac5733169919ccc56c447331e191eccc228415b12d99934c8d666125625999d908e6667c4229998f3d8c6663af6219986158fa663e562e998ab58da662e562a98934cc78ac75330b6b154ccad0412e132998fa688a663f763c99863d8b26614f634998615892661256389985958a266105630998f3d8826617b63f1986038bc66568237199ae889c667c423b1985de8ac662f7a33198ff288c662fca3d19840e8b4662ada35f09a8cc5d344a330b251c8cc571c523309e7188cc31bc42331d6f1f0cc283c5c331f6f1b0cc57644c331f111d0cc7b4c543315d3190cc294c443315531e0cc314c58330b8b1a0cc2ecc483330191c0cc347450330b1d0fe64c06610322019996487fa27fd30c0117f4c7dc46fd3154513f4c7d3477d315c315f4c842467d30b2511f4c32947bd30aa516f4c7a946bd315c712f4c279c73d3094f14f4c753c63d315af10f4c76bc7dd30c6f1774c29bc6dd31d6f1374c2dbc75d309811574c58b465d315d91174c7c4479d31ed31674c274c69d315d31274c774c71d30a531474c794c61d315531074c2d4c7ed30c5317b4c24cc6ed30b8b13b4c2b2c76d31dcb15b4c32cc66d30bb311b4c7d2c7ad317f316b4cdd246ad3226912b4c24ac72d30aeb14b4c2d6c62d30c7b10b4c261c7cd30c891734c75346cd30b4d1334c223474d308491534c298c64d31f130692489a63ee23c698aa28b1a62e9a346984e1891a62b863869850a8a1a61222306985b5881a62b363fa98bcd8bea617b637a98f0389ea63bca3ba98af28aea6123a33a984ce88ea63ede3da9840c8b6a63fd235a98654896a6659239a985078a6a6525231a98ab8886a613a23ea98be88baa6191236a9847589aa618563aa98f558aaa6163632a98aad88aa63d763ca98fdd8b2a62ff634a98670892a63a9a38a985a68a2a6151a30a98646882a62cc63f298f718bca615c63729859189ca61a4a3b298ede8aca63b323329854988ca63d0a3d298f6e8b4a616ee35298b09894a63d5239298b8187f3252531f711894c5514425315c31f14c28545c530c711b14cd7244c531d4d1d14c2d34545333c91914c3224445308eb1e14c7bac58530c2b1a14c7cac4853155b1c14c2bec505317fb1814c761c40532bc91fe4c2c145f931f051be4c5b744f930a631de4c2c4c3b792bc99d6485512679328c911e4c22347b931f0d16e4c580c3d7135c98fb8897262a8a39c98fdd8a7262cf631c98615887263e563ec984758bb263eb636c9864489b2651923ac986928ab2671921f389964c20044593174d1e64c26a4599315a91a64c220449931f690fe64e32610f20c389464c5514619308851064c5c147e930b7717a4c2aa4141d3749840089d262ee23b498fb88ad262e9a3349852488d262fe23d4985f88b526589235498fa4895263e6239498ea68a526131e3149863d8852612563e4985ed8b9262bca3649848e8992610323a498ff48a9262ed2324985b4889263f9a3c498ed482202589309c31a24c2854489309111c24cf42450931fbb1824c21ec40930c7b1fc4c59ec5f130c2b1bc4c58ac4f13092b1dc4c7cac57131e1b19c4c26ac4713171b1ec4c7cec5b130b6b1ac4c2f6c4b131f5b1cc4c33845313157118c4c579443130a511f44c24745d13099d1b44c7dbc4d1308191d44c32a455132f091944c26244513160d1e44c243459130d0d1a44c32bc49130b231c44c22d451130a931844c2df441130ac51f84c7f8c12852f098aa28dc26100a27098f028ec261a4a2b0985bb8cc26148a23098f0c85a627a131d4d1684c2e342d5d35098aa2894262b86390985ad8a426130e310996f88349242131f711f04c55145c1315c31b04c81444c13091d1d04c22745413169d1904c86c444131e091e04c242458130a491a04c5fc4481336f11c04cd7c450131d4d1804c2d3440131f491ff8c2b245fe3084d1bf8ce9844fe3092b1df8c2d6c57e3080719f8c261c47e30d251ef8cd7445be31ee305314d7c63e9a25f18fdd8e7c614f629f186158c7c6165621f18f3d8fbc6180e2ef19ae885ab26de308011378c300475e317711578c570c65e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x22758ae88f1d63b122c7585c48d1d614ca2475981a8e1d63bca28758eec8c1d6138a20758b5e8fed614222fb584498ded63aaa27b58ada83392776b154515dac570c676b0a1511dac2dc47b6b09e516dac7b946b6b32b512dac2f14736b16c514dac5c14636b088510dac780c7d6b16dd175ac5ad46d6b1dbd135ac7b54756b1e13155ac29e4766932b58aa288ad62b863cb5850a8b2d6122234b58f9c892d6189238b58f018a2d615c230b58b5a882d617b23f358f6a8bcd61a4a3735862289cd61a263b358eda856c2566b1f71199ac5514466b09111e9ac5e245a6b08491a9ac7e244a6b0b711c9ac7ce4526b15a1189ac5f5c426b30351f1ac77645c6b0bd91b1ac5af44c6b0a111d1ac2f5c546b1d55191ac2aa4446b0b371e1ac2064586b17551a1ac5f84486b0bb31c1ac3244506b15530ae94c0d62a8a20358ae18ff56142a2fd586928df562d3227d58b898ef562dba1dbc95eac22c4116d33d58fdc88f563ab23dd584f98b7562aa60b729aeac55144bab0bd91ceac3374133129d586008c7562a8a21d58ba68fb563e9a2ed59fbc8db562db226d58eec8eb5617b22ad584128cb563e2222d58f698f35613a62cd58ae98d35614a624d58f298e3562aa628d586298c356126620d58b598fd5617162f5586598dd562ce6275586798ed563a962b5585d98cd56632a235585928f556194a2d5585528d5562b8e255584f38e556129e29558ea78c5562b5e21558ed78f95618de2e558eb78d95616ee2655952a8e9566fca15e4952ac5dc464ab1f71112ac576c78ab0bdb162ac5f6c68ab0c2b122ac24ac70ab0b2b142ac23ac60ab0c7b102ac5dac7f2b1d4d17cac2d346f2b160d13cac9654772b157115cac2944672b178911cac32247b2b0a4916cac2fc46b2b1e0504c4496563ee2399585188a6563e9232f898cac3004432b1f4d1f4ac570c5d2b2e151b4ac8b944d2b1fbd1d4ac2e8c552b17a3194ac55bc452b15df1e4ac28b4592b0d2d1a4ac7c8c492b16a31c4ac77dc512b2fe5184acde44412b0a151f8ac2bac5e2b0c7b1b8ac7bec4e2b1dfb1d8ac201c562b1d4d198ac2d34462b16dd1e8ac7dc45a2b09bd1a8ac7cf44a2b1f8d1c8ac3154522b0c89188ac7c34422b35451f0ace2042fc92e158fa68d8562b8626158ece8e85618ba2a15852e8c8563f46221584318f05610de2c158eef8d056114624158f7b8e0565fca281584de8c056100e201591f28ff9612563a6097f2c5d346fcb091d13f2c206477cb1fe915f2c7aa467cb1d690fe648f963ee23de58bfd8b796100e35e5860389796185639e584958a796165631e584158879616d63ee585ed8bb9614f636e595a089b9616e23ae58ea68ab96169a32e58fa48994245cb1f711e72c570c59cb0a151a72cc71449cb08891c72c5fe451cb1e2f1872c302441cb1e091fb2c2a8c5ecb15a31bb2c55dc4ecb29251db2c87e456cb092b19b2c56ec46cb17bb1eb2c31ec5acb1efb1ab2c201c4acb1d4d1cb2c2d3452cb0c8d18b2c575442cb29a51f32cc9945ccb0b711b32c55ac4ccb0c2b1d32c79ec54cb3e2117d24c99614a222658be88f196101e2c6585548d196180a24659d1c8e196153228658b9c8c196148620658eae8fe9616ba1efc97d2c7d346f4b0a1513d2c2dc4774b250515d2c5dac674b1fa511d2c2cac7b4b16dd16d2c5ab46b4b17db12d2c26f4734b081d0bf24a696568231a585308869618e23ea584158ba961a5636a58b9589a9618563aa585958aa963e5632a58bf588a963b363ca58aed8b2962e7634a58b8389296167638a58ebd8a2967c4230a59392882963f4a3f25869a8bc9614d23725855c8bf124e4b1f4d1d92c5794564b09b51992c5934464b09d51e92c31545a4b1d651a92c2ad44a4b09bd1c92c25b42d592925850a8c49674c221259b228f89612562e259f108d8962b762625863d8e8963df62a2584038c896169a222586468f0966f8a2c2595a08d0961056242586158e0962ad628258b838c0962ae220258be88ff162e6a2fc58f618e8e26f8b1f4d13e2c2854778b1d7115e2c5dac678b0b2b11e2c5f6c7b8b1fe516e2c5f946b8b1fa512e2c5b74738b16ad14e2c2074137931c58fb8887163e9a3ec58ae18bb16508a36c5848489b16788a3ac59d308ab16125632c5863d88b163bf63cc584038b316130e34c58ea689316169a38c58fc68a316109a30c58531883162e1a3f4585718bd166c8a37459f1089d16137a3b458f9e8ad16103a3345841688d166a8a3d458bf28b516520a1d709aa2c28544a8b2b411ca2c2984528b082b18a2c30ac428b08db1f22c576c5c8b0a650af24d9163cf626458ebd8e91618562a458f958c9162ad622458b958ce82788b1f711622c87e4688b1f491222c24ac708b0c7b0ea64a1163ee230458ae188116420a3f8590fc8be1612563785857589e1618f63b858f7d8ae16100e338584c388e163a9a3d8585a68b616181a35858644896162f12398584468a61614c631858bc6886163b1a3e8585898ba16690a36859f1089a163cf63a858ebd8aa16185632858f9588a162ad63c858b958b21656820b709a42c3004490b1f4d1c42c2854510b09bd1842c5b74410b082d1f82c55b45e0b25051b82cad044e0b0b211d82c20ac560b0a2b1982c30ac460b162b1e82c576c5a0b1edb1a82c33942bc9250585b88e4163fca29058bb58c416165617da9082c7dc47c0b1f4d1702c570c6c0b0a151302ce984740b092b1502c2bac640b0c7b1102c7bec780b08071602c261c680b1d4d1202c2d34700b0c0d1402c3224600b17891002c22347ff3157117fcc298c6ff3156b13fcc5dac77f30b1315fcc30ac67f30b2b11fcc20ac7bf31e7b16fcc5f6c6bf32b4112fccf88473f31fe514fcc26f463f3156d0b6e487e618023ef98f158bbe616d636f985ed89be62af63af995a08abe67c423d90997cc5dc445f31f711e7cc2bac59f30c7b1a7cc322449f31d4d1c7cc2a2451f30a8d187cc2fc441f30b850ea44fde62a8a2f799ff48dde616f227798fbc8ede619f22b798f628cde63b8a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x163d13dec28f43c213bbd8fac8e972577b1f7119dec5514477b15c31edec28545b7b2e3d1adec2d344b7b1fbb1cdec21ec537b0c7b18dec29ec437b167b1f5ec30ac5d7b162b1b5ec24ac4d7b0b2b1d5ec7cac557b0bab195ec23ac457b1fdb1e5ec28ec597b16871a5ec5c6c497b16fb1c5ec2dac517b0c07185ec7d6c417b0c151f9ec298c5e7b1d711b9ec56844e7b1ee51d9ec94f4567b17f1199ec2134467b1e451e9ecaf745a7b1dd91a9ec5af474b9253d8fb88e4f61912293d84e88c4f63b12213d8beb8f8f66bea3034971ec7dc46c7b15c3131ec2854747b0911151ec5e24647b2f5d111ecaf74787b1d4d161ecf374687b0c89121ec23ac707b1eeb141ec30ac607b1f2b101ec7aac7fbb0b1b17eec556c6fbb0afb13eec5fec77bb1d87196e4af762b8633dd850a88f7612223ddd8fdd8b77610f635dd853d897762cf639dd86158a7762c5631dd8595887763e563edd8b438bb76135636dd8b8d89b762df63add86038ab763eb632dd853188b7619c230349e6ec7dc459bb15451a6ec570c49bb084d1c6ec2b2451bb0a63186ec349441bb16871faec30ac2ab52f5d8aa28dd762b86275d850a8ed763bb22b5d85ec8cd76138a235d8b5e8f57617ae2d5d934e8d57674ba255d84268e576573a295d85318c5761552215d8b438f9762fae2e5d86158d9762fa2265d8f5d8323274bb0a15152ec244464bb1d4d112ec7eec78bb0c7b162ec30ac68bb092b122ec2eac70bb1deb142ec7f6c60bb0a3b102ec2dac7f3b16c917cec30546f3b1d7113cec7844773b1ee50f2a4ae762b86339d8fc688e76109a3d9d859b8b67614c6359d8baa896762fc2399d8b438a6761856319d8ab5886763ae23e9d8ad08ba76486a08189b4eca0d41765269d8fb88ea76142a2a9d86448ca7611d6229d86758f2762dd62c9d86158d2762c56249d85958e2762ad6289d8f5d8c2762f56209d8b1d8fc7618762f1d8eb88dc76191a271d860a8ec762b422b1d8f728cc762fa2231d9afa85f5a7a3b1f71168ec570c6a3b0a15128ec55c4723b156b148ec75ac623b0b6b108ec5dac7c3b0c2b170ec58ac6c3b092b130ec2cac743b0bab150ec23ac643b16db110ec7f6c783b0a3b160ec5a1c683b171b120ec2e6c703b0cdb140ec5bec603b0b5b100ec31ec7fdb080717f6c5f6c6fdb0c1513f6c298c77db1d4d15f6c2d3467db084d11f6c5e347bdb1d8d16f6c32246bdb0ce512f6c212473db1f0d14f6c7e2463db1f3910f6cc0d47ddb0a651776c5f5c6ddb35f51376c56843bc93aed8fb88abb62b8632ed851888bb64eda3ced84958b3b615d634ed863d893b6130e38ed8ea68a3b6169a30ed8fa4883b619123f6d84468bdb614c6376d8ec6822da4edb1f711db6c551456db0a1519b6c244446db0a6b1eb6c25ac5adb0b6b1ab6c5e6c4adb0c5b1cb6c2b6c52db09db18b6c2f6c42db0d3b1f36c22ec5cdb16bb1b36c781c4cdb2bd51d36cf23454db16631936c8ab444db27cd1e36c2a3458db1d4d1a36c7eec48db087b1c36c30ac50db162b1836c23ac40db09ab1fd6c27ac5f5b171b1bd6c32244f5b088d1dd6c2a14575b234d19d6c2f5c475b0ae11ed6cb8b45b5b0c491ad6c25744b5b0a511cd6c2744535b15d118d6c5f5c435b17371f56c2aa45d5b0c051b56c5bf44d5b0a991d56c5ce4555b1e731956c554c15e522ad8fb88f2b62a8a2cad8ae18d2b6142a24ad85ec8e2b6178a28ad8f5e8c2b65c5a20ad84468fcb611c62f2d8b868dcb61912272d845c8ecb619d62b2d8b758ccb61862232d8beb8f4b62c562d2d85958d4b616e2252d8bd58e4b62c76292d861d8c4b62b42212d8f728f8b6182a35f49716c7dc46c5b0a151316c2444745b0b4d1516c7eec645b087b1116c30ac785b162b1616c23ac685b09ab1216c27ac705b0b871416c3224605b0ae11016c278c7f9b0c4917e6c27446f9b15d1048149f363ee23bcd8aa28af36142a33cd848888f367a9a3dcd85a68b7363f7635cd843d89736185639cd8b158a73611d631cd84d58873613d63ecd8b8d8bb36170e36cd864489b36150a3acd91a68ab3617ae32cd857088b3618923ccd85288b33613a234cd8ae8893362fae38cd8b9b8a336120630cd855488336180a3f4d8b7e8bd3613c6374d8b9c89d3612ba3b4d85798ad361532334d8aa9879ca469b0cdd0f4c4f5363ee22d4d8aa28d5361386254d8ae18e536142a294d84888c536111a214d84718f9362e1a2e4d8f718d93615c6264d86448e93611722a4d8b9b8c93611d6224d86188f1362fae2c4d8b7e8d1361856244d85b88e1363d56284d858d8c1362ab6204d8bfd8fe362b422f8d86708de366baa278d86928ee363b7a2b8d85eb8ce363d0a238d8f6e8f63615522d8d86028d6361032258d8ad98e6363b66298d85298c6363ca6218d8bb98fa3615962e8d8ee58da3619e6268d85918ea3612722a8d85498ca363fb2228d8f818584a791b17711646c7dc4691b15451246c570c711b0a151446c8bd4611b0a8d1046cdbd47e1b0a631786c5a1c6e1b1e871386c561c761b1d871586c30ac661b162b1186c2cac7a1b1f2b1686c2c6c6a1b155b1286c7eec721b17ab1486c58ec621b0c3b1086c7bac7c1b0b4d1706c30546c1b0c891306c5e24741b08491506c7e24641b0a891106c2dc4781b1f391606c5684681b1ee51206c5f5c701b35f51406c5a64601b0d251006c2f5c7feb1e8517fac2aa46feb081913fac56cc77eb0a5315fac24cc67eb16b311fac2fc47beb09c916fac77843a9135f58aa2897d6122239f58eec8a7d617b231f58b5e887d614223ef585eb8bbd62aaa32349b7ac570c4deb1f131d7ac763455eb0913197ac29e42b6122f58fb88f3d62a8a2cf58ae18d3d6142a24f584888e3d63a9a28f58fdd8c3d610f620f5853d8fdd62cf62f7586158ddd62c56277585958edd63e562b7585d58cdd611d623758fed8f5d614762d758b438d5d63f0e257584d58e5d613d629758b8d8c5d62df6217586038f9d63eb62e7586448d9d6182a267585318e9d6566a2a759dda8c9d618e2) (ReplayFast.packedGroup 6 0x2eb38af28dace155226b394598eace137a2ab38bde8cace608622b38eec8f2ce138a2cb38b618d2ce3e7a24b3863c8e2ce2aca0c429459c570c6167095d1059c7d8c7e670a991799c7b0c6e671e731399c79dc766715531599c5bf466670af30b9c48cce2a8a3d3385ec88d325a670a151a99c31c44a6715d11c99c29943fc929338fb88c4ce2b862133850a8f8ce19122e3384758d8ce19d6263386158e8ce2c562a33846d8c8ce2bb622338fdd8f0ce2ff62c3395a18d0ce177624338ea68e0ce169a28338b868c0ce15c6203385328ff4e137a2fd38af28df4e18aa27d384da8593277a71f7115e9c551467a70a1511e9c29247ba717f116e9caf8c6ba716d912e9c776473a70bd914e9c271463a70bc510e9c2f5c7da724931769c2d346da71fbb1369c21ec75a70c7b1569c29ec65a70c2b1169c58ac79a7092b1669c2cac69a70bab1269c77ac71a71f9b1469c5b6c61a709fb1069c31ac7ea70b9b17a9c336c6ea70b6b13a9c2f6c76a70c0715a9caf5466a70c7911a9c55c47aa71d7116a9c7f5c6aa715a112a9c25a472a72f9314a9c5b2462a71f8d10a9c2e347ca70b371729c33946ca71f3d1329c5d5474a717e11529c579464a709bd1129c324478a70a651629c257468a709d31229c5f4470a71e531429c5f5c60a716731029c30147f270aa9054c4be4e2ee23793848889e4e2dc23b938f088ae4e6d2633938be888e4e2fae3d9385548b64e3bd235938ad98964e1766399385298a64e2aa6319384998864e2ba63e9385f88ba4e2b921f109b49c570c4d270a151d49c299455270c311949c5794452708b91e49c595459271f6304de4d24e15260ac49249c570c71270a151449c5c3461270ae31049c984c7e271d4d1789c7eec6e27087b1389c31ec76270a7b1589c30ac6627162b1189c24ac7a270b2b1689c27ec6a270cdb1289c2f6c72270c071489c2994622709bd1089c57947c271f3d1709c5594116d36138529856ca4c271f711d09c285454271f491909c7e3444270b8d1e09cad0c58270c2b1a09c5b6c482709fb1c09c339450271f3d1809c26f440271ffb1ff1c201c5fc7162b1bf1c24ac4fc70cdb1df1c2f6c5c892be38fb88cf8e2a8a23e38ae18f78e50c62de39b718d78e15c625e38bde8e78e180e29e385958c78e2eb621e3853d8fb8e1a4a2ee38564875326dc71f711371c551475c715c31571c285465c70b4d1171c980479c71fbb1671c21ec69c70c7b1271c29ec71c7167b1471c30ac61c7162b1071c24ac7ec70b2b17b1c7cac6ec71fdb13b1c28ec76c7093b15b1c27ec66c70c6b11b1c2e6c7ac71f3b16b1c2dac6ac70c0712b1c7d6c72c70c1514b1c5ef462c70d2510b1c7d8c7cc717491731c2b246cc708c91331c291474c708b91531c55c464c71d711131c7cf478c70c311631c255468c716e51231c559470c709d5045a4a18e2b8630638f718818e2dc63fa385a68be8e440217bc9bd1c7dc44f4715c31dd1c24745747099d19d1c79dc474715d91ed1cebb45b4732031ad1c5c8c4b4716631cd1c850c534717f118d1ca30c43473aa31f51c30ac5d471fbb1b51cad0c4d471ee305a64ea8e2a8a2aa38ae18ca8e142a22a3864d8f28e3f362ca38fed8d28e147624a3849d8e28e197628a384fd8c28e120e20a3860a8fc8e44462f238b628dc8e3dc627238f828ec8e19c62b23863c8cc8e169a23238fc18f48e10f62d23863d8d48e2c56252384958e48e18d629238f9d8c48e16d621238ab88f88e3ae22e2386188d88e13ca26238f728e88e116a2a2384ea8c88e171a1fb49111c7dc4784715451611c570c684723c31211c753470470b4d1411c7e3460470cc91011c2b247f870ae317e1c5d646f870d2513e1c7cf47787175b15e1c76f467870b2b060348f0e3ee23dc38aa28b70e18f635c38b3d8970e125639c38f958a70e16d631c38fad8870e3ae23ec386928bb0e2b4236c38f7289b0e15923ac384648ab0e108a32c384aa88b0e3fae3cc3859b8b30e12d234c38baa8930e2fc238c3921a87fa2518715451861c7764418709c51fa1c5af45e873a5d1ba1c2e34116d274384e98ed0e3ca60cf295a1c570c6687086b11a1c55ac7a871d9b16a1c7eec6a87157112a1c2d34728708e314a1c5c34628708b906184850e3ee23e438aa28b90e6f06364385ec8990e178a3a438f5e8a90e6086324384468890e19123c4384758b10e1856344384358910e2ad638438ecd8a10e140e22ac9821c2d3440872e2d1fc1c21ec5f07162b0b034de0e3ee227838aa28ee0e4e062b8385468ce0e3a9a23838fdd8f60e10f62d83863d8d60e185625838b158e60e1256298384758c60e2e36218385b58fa0e19122e838ab88da0e3ae2268385428ea0e14a22a8384e88ca0e2ba222838ad08f20e469a2c838beb8d20e2e6e248385eb8e20e2dfa288385548c20e180a20838b9c8fc0e10322f0386798dc0e3ca61db29381c7dc4760736031581c30ac660708eb1181c32247a07088d1681c2d346a07087b1281c31ec7207162b1481c24ac62070c6b1081c2e6c7c0716071701c2dac4f99360384358980e2ad63a038ecd8a80e140e27cc9901c7dc4440715451e01c570c58070a151a01cf47448072bbd1c01c2f14500716c51801c2e24400732fd1ffec32245ffb08eb1bfec33ac4ffb1eeb1dfec30ac57fb162b19fec7cac47fb156b1efec296c5bfb1ebb1afec7eec4bfb085b1cfec761c53fb1d7118fec753443fb0b4d1f7ec31e45dfb0a631b7ec56844dfb0c8d1d7ec7f5c55fb178d12be4cbf62b8622fd850a8f3f678fa2cfd85318d3f62d0e24fd8f438e3f6185628fd8b158c3f62ad620fd852d8fdf63d762f7d8fdd8ddf610b6277d8eb88edf63a9a2b7d85a68cdf618f2237d8ad08f5f63f1a2d7d86468d5f63fae257d859b8e5f62fa2297d8b428c5f62fc2217d84b48f9f6130a2e7d848c8d9f63fd2267d8ad98e9f614a62a7d8fd98c9f62ae6227d850c8596278fb0911163ec213468fb1d4d123ec7eec70fb0c2b143ec2eac60fb1deb103ec326c7f7b16c917deceef46f7b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2f3b860a8dcee3aaa273b8b708ecee16922b3b8f888ccee18f2233b8ae98f4ee3fae2d3b8aa98d4ee12d2253b85d987fa272772b5b10ed4a4ee2b1a08b6989dc20044277174d1f1dc270c5c771fff1b1dc5d544c7717e11d1dc7a4454771ed3191dc274c44770a531e1dc794c58770c531a1dc55cc48770b8b1c1dc2b2c50770cd3181dc342c4077098b1fedc2c8c5fb717851bedc2f744fb71d591dedc55a457b71d6919edc220447b71fcd1eedc5aa45bb71d5d1aedc2e944bb708c11cedc2a5453b7165118edc7544161921db8fb88fb6e142a2edb84888db6e61b626db8ea68eb6e169a2adb8fc68cb6e2e1a22db86448f36e11d62cdb86158d36e195624db846d8e36e2bb628db8b308e4ca61b70911106dc31ec7eb7092b17adc2aac6eb70bdb13adc598476b72e130bf24ad6e2ee2335b8fff88d6e142a3d5b84888b56e1512355b84468956e169a395b8fdd8a56e10f6315b863d8856e18563e5b8b158b96e1256365b8fcd8996e13563a5b84f58a96e19b6325b85c38896e15563c5b85ed8b16e15c2345b8b308916e1892385b85288a16e4d36305b8f488816e3e223f9b8baa8be6e3bc2379b85f889e6e3fca3b9b84998ae6e2e66339b84d288e6e14ca3d9b8f9a8b66e14a6359b85a98966e2baa399b84f18a66e1216319b8f458866e3c163e9b85868ba6e12ba369b840a832524d3717711d4dc7b4c553715d3194dc294c453715531e4dc24cc59370a331a4dc2fc449370bb11c4dc28c451371e31184dc31e43fad209b86448fc6e6ea217bc978dc30ac2ff5371b8fb889c6e19923b1b8fc68ac6e1592331b930d88c6e62363d1b85958b46e3d36351b85fd8946e180e391b8bac8a46e3e7a1dbc988dc5514423715c31f0dc5d6c5c370a7b1b0dc9a8c1a49261b8aa28e86e2b862a1b8b718c86e15c6221b86928f06e169a2c1b8fad8d06e3e56167a920dc324470371ed3140dc274c60370a53100dc794c7fd70a0b17f5c342c6fd70815044a49fae3ae23beb85b88afae3e92350099f5c551447d715c31ef5c2ef45bd721f31ac54d7ae3fae25eb8f488e7ae2fc2366a94f5c551463d715c310f5c28547dd737a31775ccdcc6dd72f0b1375cf92c75d716d91575c776465d70bd91175c271479d72aab1675cbeac69d7226b1275c753471d71fbb1475c21ec61d70a7b1075ca72c7ed70c2b17b5c58ac6ed70b2b13b5c572476d71f9b15b5c5bec66d70c0711b5c5b747ad709bd16b5c7b746ad70a3d12b5c784c72d70b3714b5c29e462d7175510b5c5f847cd71fd71735c2a446cd709691335c261474d71ed31535c756464d70a530ab9489ae3ee23c6b8ae18b1ae142a346b8426891ae1626386b86448a1ae11d6306b8615881ae15f63fab8bfd8e72a5f571f711bd5c570c4f570a151dd5c298c5757168719d5c7a1c47571d871ed5c30ac5b57162b1ad5c7cac4b571fbb1cd5c2bec535717fb18d5c57ec43571eeb1f55c75345d5716dd1b55c32244d5709bd1d55c7e343e792aab8fb88caae2b8622ab850a8f2ae15122cab94e58d2ae3a9a24ab85a68e2ae151a28ab8f868c2ae2f1220ab9b158fcae14c62f2b8b438dcae3d0e272b86158ecae2c562b2b8ab58ccae11b6232b8aed8f4ae15f62d2b8bfd8d4ae3db6252b8ab88e4ae14ca292b8b6e8c4ae2bca212b84de8f8ae136a2e2b862a833926c5717711315c570c74570b131515c5e3464570b371115c5d54785717e11615caf2c685715711215c2dc470570a311415c568460570c911015c7b4c7f970a5317e5c24cc6f9716b313e5c2fc4779709c9107c4af2e142a33cb8eb588f2e16d63dcb8b158b72e125635cb8b7d8972e100e39cb8b6e826f25397177118e5c570c43970a151f65c7eec5d97087b1b65c29ec4d970c2b1d65c58ac55970b2b1965c7e6c459716871e65c5bec59970c071a65c298c499716dd1c65c26f451971edd1865c28f441971e131fa5c2cdc5e970a791ba5c5d544e9717e11da5c7f5c5697096919a5c261446971d591ea5c55cc5a971d731aa5c294c4a971e531ca5c7b4c52970d3318a5c2a44429709c905f84f92e3ee22e4b8aa28d92e2b86264b9c798e92e51162a4b9d908c92e1912224b84958f12e12d62c4b85b58d12e18b6244b856d8e12e13b6284b85ed8c12e4b16204b8fdd8fe2e14f62f8b8b3d8de2e1856278b85958ee2e3e562b8b8b438ce2e180e238b8fad8f62e14c62d8b85de8d62e2e260d2492c5c7dc4731715c314c5c285463171d4d10c5c2d347d171f0d1745c5e246d170a651345c55c4751715e51545cdbd4651709b51145c298c79170ce51645c5a1c69170c551245c30ac711717fb05de4a22e3ee2308b8bf88822e79ba3f0b95ee875325e171f711b85c55144e1715c31d85c285456170bc51985c5b14461738f31e85c87cc5a170c891a85cc02c4a171d4d1c85c2d3452171f491885c213442171f8d1f05c2e345c1735091b05c298c4c17092b1d05c5a1c54170b6b1905c276c44170bdb1e05c30ac581715711a05c339448171ebb1c05c579450170b3506464c02e2b86200b84888ffce3f762ff3853d8dfce185627f385958efce17562bf38ef58cfce2d0e23f386038f7ce14c62df385de8d7ce109a25f38b1e8e7ce147a29f38f088c7ce57aa16c890f9c7dc47de715451779c28546de708491379c221475e70b4d1579c21ec65e70a7b1179c58ac79e70b2b1679c5bec69e70c071279c5b742f7938f38ae18a3ce11d630f38f75883ce18563f738f958bdce3f7637738bfd89dce3b0e3b738ea68adce42420bbc99b9c551446e715c31eb9c5c8c5ae73bd31ab9ce5cc4ae70bc514314e5ce2a8a2973850a8c5ce1222217394998f9ce111a2e7385a68d9ce3f762673843d8e9ce18f62a73853d8c9ce185622738b158f1ce12562c7385958d1ce3f36247384fd8e1ce120e287384d58c1ce13d620738b8d8fece19b62fb385ed8dece110e27b386038eece46662bb385eb8cece15c223b384ec8f6ce18922db385288d6ce13a225b38ae88e6ce5a6629b38beb8c6ce2e6e21b385328face180a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x313785a6884de10920c889f1bc20045c6f174d1b1bc5f844c6f16911d1bc7b4c546f15d3191bc294c446f15531e1bc314c586f0b8b1a1bc2ecc486f08191c1bc7fa4506f1569181bc75a4449120378ed487f327faf154517ebc570c6faf1d4d13ebc7eec77af087b15ebc29ec67af167b11ebc30ac7baf162b16ebc2cac6baf1f2b12ebc7e6c73af168714ebc26ac63af171b10ebc5bec7daf0c07176bc7d6c6daf0a63136bc349475af0805156bcd15c65af091d116bce35c79af0885166bc5c1469af0bd7126bc991c2fad38d7850a8a35e122230d786708835e2b863f57850a8bd5e6aae37578b6e89d5e3b7a3b578f6e8ad5e147a33578f0988d5e166e3d57853c8b55e2eaa35ea9aabc55144aaf0b051cabc266452af17d718abc22f442af22bb1f2bc2cdc5caf17551b2bc7a444caf1ed31d2bc574c54af0a53192bc554c44af0c531e2bc2e2c58af0bb3180c4d15e2b86245785de8e15e3dba2857851e8c15e3c262057859b8fe5e14f22f978bf08de5e2eaa27978feb8ee5e6cd6169095cbc7dc4672f15c311cbc21347b2f0cc916cbc298c6b2f175912cbc7a1c732f162b054d4a65e2a8a31978b628865e138a3e9794458ba5e2bb236978fb889a5e2b863a97850a8aa5e542e32978f8988a5e14c63c978b438b25e3b0e349786158925e3e563897858d8a25e3b3630978fdd8825e15f63f178bfd8bc5e3dd6371785a689c5e19123b178bc48ac5e3f1233178f9c88c5e2d323d178beb8b45e17ae35178b6e8945e180a39178bde8a45e123a311785548845e10323e178ed98b85e714e36178f298985e16ba3a178b3982a62542f1545190bc570c442f0a151e0bc2444582f1d4d1a0bc7eec482f0a7b1c0bc59ec502f2bdd180bc30ac402f0b2b1ff3c7cac5fcf0bab1bf3c7f6c4fcf0a3b1df3c5a1c57cf0c0719f3c7d6c47cf0c151ef3c298c5bcf17131af3c59144bcf0c451cf3ccfac53cf0a1118f3c7f5c43cf091d1f73c75545dcf0b371b73c25a44dcf17551d73c7fa455cf369d0f484cb9e100222e78bb88f39e3ee22ce78aa28d39e2b8624e7850a8e39e122228e78b918c39e2cc620e79e3d8fd9e400e2f678f428dd9e2d8a276784308ed9e784e2b67848e8cd9e724e23678fdd8f59e10f62d6786158d59e2c56256785d58e59e3fb62967851d8c59e1356216784f58f99e2e362e67860a8d99e4666266785eb8e99e15c22a6784ec8c99e618e22678bf88f19e15122c6784468d19e1892246785288e19e614e286785298c19e18a6206784998fe9e2ae62fa785f88de9e714e27a7989d8ee9e166e2ba79b538ce9e142223a78ef08f69e3aaa2da78f888d69e3dba25a78ae98e69e3ab229a78aa98c69e2ad221a785d98fa9e11022ea78b54820626d4f15451353c7e14754f1e3d1553c7f5c654f1d551153c78c4794f16e11653c2ec4694f1f111253ca0d4146538a7949d8a29e62760b369853c5dc4414f1ed31f93c20cc5e4f15b31b93c7a444e4f1f111d93c2ec4564f08191993c7fa4464f17551e93c59245a4f1e211a93c5aa44a4f2a21059b4e49e3ee229278ea68c49e169a21279b8d8f89e111a2e2798638d89e1912262784ec8e89e11d62a2785eb8c89e18562227858d88d32784f1f711613c931c684f09c31213c570c704f179b1413c221c604f15d91013cc31c7f8f088d17e3c2d346f8f087b13e3c29ec778f162b15e3c2cac678f171b11e3c301c7b8f233316e3c5ef46b8f0bd712e3c2574738f1f6314e3c7b0c638f08b910e3c79dc7d8f17d71763c30146d8f0aa91363c2a64758f0a731563c59cc658f0a531163c794c798f0acb1663c77cc698f349305914931e125638c7863d8a31e5dc63b209863c7dc4418f15c31fa3cd11c5e8f1d4d1ba3c2d344e8f371b1da3c238c568f0ae319a3c3224468f08eb1ea3c30ac5a8f0b1b1aa3c766c4a8f17fb1ca3c8ccc528f08b918a3c5ef4428f0bd71f23c5f5c5c8f091d1b23c30144c8f0aa91d23c83ec548f08191923c2ecc448f15531e23c574c588f1de10f884d11e3ee224478aa28e11e2b862847850a8c11e3f762047843d8fe1e14f62f8786158de1e2c56278785958ee1e11d62b878fed8ce1e147623878b8d8f61e17362d8786038d61e19122587860a8e61e4666298785248c61e1592218784228fa1e11922e8785eb8da1e3fae26879f838ea1e2f7a2a8784ae8ca1e3ec6228784b48f21e11722c878beb8d21e180a248785548e21e3bd22887854c8c21e3b6620878f29859ca7e0f08011783c5dc46e0f091d1383c25a4760f313b1583c7fa4660f0b371183c56cc7a0f1db31683c2ecc6a0f1d551283c294c720f1e531483c554c620f1edd1083c314c7c0f09331703c55cc6c0f0cd31303c32cc740f15d31503c7564640f0bf11103c7a44780f09e11603c7814680f08811203c5aa4700f16511403c2304600f1e1504c44801e3ee23ffb8aa28bfee142a37fb848889fee4c363bfb988d8afee165633fb8ed588fee11363dfb86038b7ee2f7a35fb848e897ee54f639fb86708a7ee6baa31fb85eb887ee13b23efb973d8bbee185636fb847589bee19123afb85248abee6e3632fb8ea688bee2cf63cfb8f958b3ee3eb634fb8692893ee100a38fb8f828a3ee2fae30fb8430883ee2ee23f7b85548bdee1032377b8ad989dee3b663b7b85d98adee14a6337b8f2988dee2aa63d7b84998b5ee1966357b8b39895ee2ba6397b85f88a5ee1532317b8f48885ee3ca23e7b868a826225cf715451b3dc570c4cf7155b1d3dc7eec6c352a7b8aa28c9ee150a227b84468886a78f71f71163dc551468f70a15123dc244470f716d9143dc776460f70bd9103dc27147f770bc517ddc2f5c6f77086113ddcc4ec77770b3715ddce4ec6777091d11ddc5af47b773abb16ddc5fc46b77088d12ddc2d3473771fbb14ddc30ac63770bab10ddc7f6c7d770a3b175dc28446d770c15135dca4ec3aa93abb949d88aea557717b3195dc2d4c2c6522bb8fb88f2ee142a2cbb8ea68d2ee3f7624bb86158e2ee11d628bb8fcd8c2ee3fb620bb851d8fcee1912) (ReplayFast.packedGroup 6 0x329911efcad047bbf3e2116efc75346bbf244112efc7e3473bf0bdb14efc24ac764131df8fb88877e2b863edf84068bb7e164e36df8ed789b7e65320b4c9d6fc200455bf1ed3196fc574c45bf0a531e6fc554c59bf0c531a6fc2ecc49bf08811c6fc7da43fd128df9b578c37e493e20df9fcf8fd7e52be2f5f91af8dd7e3ad21fe893afc7a4476bf16a915afc274c66bf379f1ccf48d7e2b663d5f95738b57e14a6355f8f648957e2b92395f84998947a52bf154518afc5ffc42bf1fff1f2fc77d45cbf0d271b2fc785c4cbf16b71d2fc7b3c54bf15af192fc767c44bf179f1e2fc317c58bf1e5f1a2fc763c48bf0aef1c2fc5d5c50bf0853182fc2b5440bf0c2917574fe7e3b922f9f8eb48eb9a6f3f1e53068549e7e10023b9f95738ae7e3fd2339f8fb488e7e11023d9f86298b67e14a6359f8f6987a424b3f15531f974e67e1002299f84e18c67e2ffe219f8fa08fa7e3d222e9f8f698da7e13a6269f85298ea7e3ca62a9f85058ca7e3c96229f840a8f27e3e2a2c9f8b8a8d27e2ac6175c924fc2004713f27ef144fc7b4c613f09d3104fc574c7e3f0a53178fc794c6e3f1553138fc314c763f0b8b158fc342c663f0bb3118fc20647a3f1fe9168fcdbbc6a3f156904404947e2ee2391f90808a47e6c5e0bf0988fc5d34423f1fcd1f0fc20545c3f17ad1b0fc31b43e29261f8bb88e87e13862a1f8b7c8c87e3df20ac4910fc5dc4783f174d160fc270c683f1ea9120fc7f34703f0b9d140fc7e74603f085d100fc348c7fdf089517f7c32646fdf1e8905f849fbe7b5e3bef85298afbe2b6633ef848588fbe10323def8ff48b7be3d2235ef8ae4897be64de39ef9cd78a7be166631ef8aa9887be3f163eef9b77881ba5ddf162b0b8d4dbbe100226ef8ba68ebbe13862aef8ed48cbbe3e8222ef8fe68f3be173a2cef8fce87c5269df21f91d30493be2ff638ef8615879ea51df0c011877c551441df1f4d1fb7c7ffc5edf1e411bb7c7ca44edf08a91db7c751c56df156719b7c56dc46df0bb71eb7c7a045adf0b2d1ab7c215c4adf1fd71cb7c335452df1ef518b7c2de453d5216f86008f9be142a2e6f93008d9be2fca266f8af28e9be2e1a2a6f8f608299264df174d1137c5ffc78df1edf1637c840468df0b331237c554c70df1f8b1437c7f3460df1da91037c55a45d813faf8aa28bebe2b8637af8abd89ebe4c423baf84958aebe2b2633af85c988ebe130e0a629ed7c24cc5b5f1e911ad7c57244b5f21011cd7c5dc4535f154518d7c7ffc435f1ec91f57c77245e5d2eaf85bc884ba6d5f08011357c5dc4755f174d1557c78a4655f08371157c32dc795f16011657c3404695f08191257cbb04715f0bb31457c2fc4615f15531057c57247e5f15d30f484bcbe6c5e372f85f889cbe3bea3b2f86938acbe3c2e332f8b5b88cbe3d9e3d2f8ad78b4be3b3e352f8bcf894be3cbe392f8ec78a4be15de312f9fe785d5a425f1ef51f17cf5045c5f262119e74d8be2a8a262f8fff8e8be15f22a2f8b638c8be15ce222f851b8f0be129e2c2f8b678d0be139e242f85e78e0be2c5e282f852b8c0be169e202f8b478ff3e10a62fcf8f7a8df3e15aa27cf9ea08ef3e4c422bcf85bc8cf3e568223cf9f1088e027b9f1de10b484b73e3da60c909ae7c7dc44b9f15451ce7c5fec539f0c0718e7c30ac439f0b2b1f67c23ac5d9f175b1b67c29ec526d26cf8fb88eb3e15d62acf9a6783222659f15b31167c2fc4799f0a5304994b33e3ade3e209a67c7dc4499f15451c67c2d6c519f0c7b1867c3494419f084905a64fd3e3ee22f4f8aa28dd3e2b86274f8b518ed3e109a2b4f85898cd3e71e6234f86448f53e177a2d4f84248aada6a9f1ed312a7c294c18a5394f86008a53e3e9a314f8bff8853e3ffe3e4f8f208b93e1452364f85948993e2e523a4f8f948a93e1152324f84a38893e3a8e3c4f8f338b13e2ace344f851b8913e2c6e384f849b8a13e2d6e304f8f5b8813e2b6e3f8f85db8be3e2f6e378f843b89e3e14ee3b8f8b3b8ae3e3d02338f85c088e3e3c5a3d8f85968b63e53d6358f842b8963e3b92398f99738a63e10c2318f8aa28863e2b863e8f850a8ba3e532e368f9e3b89a3e2db23a8f8eec8aa3e17b2328f85e288a3e17ae3c8f96fb8b23e3a9a348f8fdd8923e10f6388f863d8a23e14f6308f86158823e2c563f0f84958bc3e1656370f85d589c3e3f363b0f8fed8ac3e1476330f8b4388c3e2df63d0f84438b43e180e350f860a8943e14c6390f8b6e8a43e7fee310f84de8843e53963e0f851e8b83e3c26360f8f028983e166e3a0f853c8a83e2d86320f8baa8883e62763c0f8feb8b03e3cee340f8f488903e2d26380f84c28a03e3ba6300f85628803e16a617f29ffbc7dc45fef09111bfbc24744fef16bd1dfbce4dc57ef0b3719fbc8aec47ef1d551efbc5fc414212df78fb88d7de2b8625f79ebb8e7de123a29f79c9b8c7de166e21f78bc68fbde3f1a2ef785318dbde2d0e26f78f438ebde3b0e2af786158cbde2c5622f78f958f3de3b362cf78fdd8d3de10b624f78f758e3de169a28f786448c3de3e1a20f78bc48fdde15122f778b9b8ddde3e7227778beb8edde180a2b7785a88cdde41f62377934d8b11a7aef376d16bbc570c6aef0a1512bbc244472ef0a6314bbcbeac62ef168710bbc2a247cef0c2b173bca72c6cef0cab133bc236c74ef15db153bc2d3464ef1661113bc7c3472653c778fb88b1de2a8a34778ae1891de2bb238779feb8a1de796e30779c79881de536e3fb785318bede2d0e37b78f4389ede18563bb78b158aede2ab633b78bfd88ede2bf63db786928b6de177a35b790f9896de191239b795cb8eaaa536f1f7118dbc5514436f15c31f5bc21345d6f0b131b5bc32244d6f0bbd1d5bc87cc556f0c07195bc3494456f0b2b0bad4f2de123a2cb78fb88d2de2a8a24b78ae18e2de6a6e28b785318c2de2d0e20b78ec38fcde18562f378f958dcde2ab627378fdd8ecde3dd62b3786928ccde169a233784248f4de19122d378fc6894da6a6f178d129bc2cdc726f17551f1b4a4de1a4a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f793750d9a849d4317f13b50c5e24ad4322d916cc59a863ee246a1949c9ea863e920c88ad50c3004d5431f712550c5514e543253f2950c2644c54317912150c7e44f94308472e50c259cd9430ae72650c579ce9431e172a50c225cc94315972250d1c84f14308072c50c24acd1430b6b2450c55c4e14309712850c2de4c1430cf92050c7de4fe4315a12f90c239cde4317972790c5d9cee4309692b90cf2fcce4333bf0f4851c86c6427b21849596c862af66b219f1092c86177a7321851e94c86107a6040b190c31ec86431d4d3e90c5634182d5d2186009b4863ee24d218fc09d486188255218f309948616c245218bb09e4863ec2592184709a4862e1249218f849c486188e51218aa3984863b8e412186939f886154e5e218b539b886174e4e218bd39d886150256218404998862c1246218fe39e886e3025a21bf609a886f8424a21851e9c886107a5221bfe098886c0824221849593202f84315c32e10cfefcd84315552610c7554e8431d652a10c5e34c8437fc12210c2ef4f0431dbd2c10c5a74d0433e212410cd7c4e043157b2810c2d34c043092b2010c2b8c475d7fc18fa697f062b866fc18bfd93f063ff677c1840395f06180e67c1861591f062c567bc1849596f0616566bc184cd92f063cf673c18b4394f0618d663c185cd90f0616d67dc185ed9770614f66dc19f10937062d5a75c185319570616e265c18eb891706169a79c18ff296706623669c18f719270611c671c18b8694706186261c19c64907063eda08b8bf60c2004bd83174d3760c7d349d8315c33b60c5684ad8369413360cfefc8d8315553d60c7554b5831d653560c5b9495831ee53960c5e34a5830bbd3160cda04858326013e60c5fecb9830c073660c24ac9983160d3a60c30aca9830b2b3260c55ec8983177b3c60c221cb1831e5b3460c5a1c918316ad3860c298ca1831ead3060c7d748183311b3fa0c238cbe83170d37a0c25149e8308ed3ba0c7b0cae830c2733a0c26e48e830ca93da0c219cb683654135a0c347496831fcd39a0c2e2ca683084b31a0d2e0486830a533ea0c7d4cba831da536a0c7b4c9a8317533aa0c2204aa8309e106485950610324541946f9e5061766594184e48967ad283174d24a0c570ce2831edd28a0c28f4c283083d20a0dee04fc8360412f20c24acdc831f1b2720c256cec830c7b2b20c261ccc830b4d2320c298cf483160d2d20cd424d4831ee32520c2b8ce4831e852920c2514c48315992120c5ef4f88309b92e20c5d1cd883091d2620ca37ce88309c92a20c7784c8831e912220c906cf0831ed32c20c7574d0830a532420c55cce0830b8b2820ccf943ab160418fa69010617b67f818abd97e067c426f818b5693e062f7a7781b54095e062ada67818ea691e0618aa15e4bdc0c301cb7030b2b35c0c29ece9014b8185c59ce063f165381852998e062aa6438184859f6062c165d81840a85c52db03174d26c0cf2fceb030c912ac0c7a44cb031de122c0c5724f30333bf2cc0ce6bcd3031d6924c0ceefc166571818aa2946063e9a618185bc906063b8a7e818fbc97a06c9026e81851e93a06107a7681a64095a06125666818abd91a067c427a818b5696a06e9026a818ae192a063f767281853d94a0618566281859590a062d0e7c8186039720614c66c818fae85ef299030c7b3a40c7534a903158d0b13592062b8644819fdf9e2062aaa58818eaa9a2063aca48818bc69c206a6025081b7809820612564081863d9fc06100e5f0184c38cbfade031f4d2780c29acee030b6b2b80c2f6cce03157b2380c8b64f60309712d80cf884d60316ad2580c30c4e6031fa50ff254c063e9a63018ae190c063dca7d018b72974064c026d019b4093406177a75018495954062ff665018ffd91406103679018abd964062ef669018615924062c5671018b56944062d0e61018b8d9040614c67e0185719780611c66e018acc9380610d208ecbb00c5514ac031f793300c32e48c031d9b3d00c2e6cb4030c2b3500c58ac9403082b3900c75ac590952018600988063ee24201850a9f00612825c018ad89b0064d324c018bc49d00617a20c8caa00c3004c8030a152200c326cf0031fdb2c00c28ecd0030ad92400c3054e00315552800c26842dd16001850a8dffa80030a151fffc7e345fff0c111bffc75344fff1fbb1dffc30ac57ff1fdb19ffc28ec47ff0c150eaa4f7fe3a9a2dff8ac68267a6bff1f0d12ffc320473ff0b651ebc4a7fe164631ff8f81887fe152609429f7fc29945dff09411b7fc2d943bc926ff84a08ebfe3da20c88957fc5594133d32ff85a688bfe5a7e1dbc9e7fc270c59ff15c31a7fc201c49ff09871c7fccdfc51ff1dbd187fc7b7441ff0b131fbfc298c5eff16631bbfc2c8c4eff1f031dbfc2a4c56ff1d850b094cdfe1386237f8ae18f5fe12ba2d7f85718d5fe14c6257f8af18e5fe1646297f8b498c5fe11fa217f8b0285d8a7cff22d9149c4b9fe122e367f8f5b8c77a4cff0a1b1d3fc586c54ff162b193fc24ac44ff097b1e3fcf8846d012c7f8fa68d1fe2b86247f8f968e1fe10c6287f84518c1fe602a35d0903fc56342d5d3fbf8ae18befe147637bf9f9f858ea4f7f092b1a774eefe2aa62bbf8fc587f32677f177111dfc27247b7f15c916dfc2fc46b7f093312dfc2ccc737f173314dfc294c637f155310dfc2d4c7d7f15b3175fc242c6d7f0953135fc7e2c757f1e0b155fcc064657f1de9115fc3474623d3cbf9d0c85d32597f0c9b1a5fc2a6c497f0c2b1c5fc58ac517f17fb185fc25ec417f3e2105de4fcfe18562f3f8b158dcfe3f76273f8bfd8ecfe3d0e2b3f85a68ccfe3a9a233f8ede8f4fe2f1a2d3f85718298a6a7f38af0bb8494fe7a82393f9fd78cf7a527f1771189fcd8fc7ef1213f916787b4a7c7f1771171fc88fc6c7f09c9131fc5724747f0bf1151fc24cc647f0a5316e7488fe2e9a3c3f93ef8b0fe2d22343f8f69890fe2ba6383f85298a0fe2aa6303f8629880fe17163fdf85d98bf7e3f9a37df858e8c0624fbf0d1d13cf4ef7e14a62bdf86298220267bf) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x74b184b6952c612ba64b1845c912c63d8678b1920d962c6101e68b18597922c63bc270b18554942c6db0260b1b9f0902c612d21de8bf98c7d34be631fa53798c5b949e6316ad3b98c20f42aa95731840099cc6180247318aa29ecc62e9a5b318fa69acc6e8a24b318f209ccc614525331859498cc62e5243318f949f4c6128e5d318ea39b4c63cce4d318ab39d4c6146e55318b1b994c6126e45318b5b9e4c63d6e593185db9a4c62f6e4931853b9c4c62cee51318f40984c6170241318f169f8c6166e5e319ca79b8c651de4e31acf09d8c616f25631867c998c63b8a46318fbc9e8c63cee5a318beb9a8c612d24a31859f9c8c6fea25231b9e8988c62b4242319e5f9f0c6e0225c31b9f09b0c63bd24c318ff49d0c62b52543184d4990c61a3a44319f1f9e0c63f9a583184f09a0c61096483184409c0c63ea61752a818c570cc0630a152018c2ef4ffa33b212fe8c28f4dfa3092b27e8c298cefa30adb2be8c2f6ccfa3168723e8c2994f7a315e52de8c30acd7a30c5525e8c7eec3a9973d18fb894f462b8663d1ba6890f46169a7dd18ea6977462b1a6dd18bc693746f5a275d1b4e895746191265d184469174614c679d18b4396746e3a21e86b4e8c23ac93a30ceb38e8c30aca3a3162b30e8c55ac83a31e6b39b05fb463ee25ed18ae19bb463e1a4ed18b869db46191256d1853199b463dd646d18f958761af5a31f712d68c570cd5a317892568c3224e5a308eb2968c7bacc5a30c2b2168c7cacf9a3086b2e68c761cd9a30c312668c5c3414c574d1850a95346122264d18fdd91346185678d185d5963463fb668d1851d92346142270d1860a94346116e60d18ac6903462aca0954bfa8c7dc4bea31fff37a8c28549ea309113ba8c2924aea317f133a8c7e348ea31d4d3da8c7eecb6a3087b35a8c30ac96a3162b39a8c7f6ca6a309ab31a8c5c6c86a30c153ea8c3384baa3169936a8c2f5c9aa30aa93aa8c3014aaa31e3f32a8c34fc8aa31ebf3ca8c26fcb2a31dbf34a8c5efc92a3087f38a8c29fca2a3167f30a8c79fc82a3157f3f28c2dfcbca362513728c294c9ca30a0b3b28c562caca308153328c7cfc8ca31f7f3d28c33fcb4a316ff3528c27fc94a31dff3928c2ffca4a31e8d0b5f589462b66425185399f14617d25c51854c9b146123a4c5184ae85ef2e8a30c012a28c7dc4c8a31f4d2228c570cf0a30a152c28d7484d0a350112428c32b4e0a31e7d2828c55f4c0a31da32028c2e8cff2317a32fc8c765cdf230a2d27c8c34b4ef231f232bc8c5fbccf23449123c8c2d34f7231fbb2dc8c21ecd7230c7b25c8c30ace723162b29c8c24acc723082b21c8c59acfb2308eb2ec8c7f6cdb230a3b26c8c27aceb230cdb2ac8c7ceccb230bdb22c8cad04f3230c152cc8dba44d3231f8d24c8cabfce3231de528c8c2554c3230b4920c8c7f84fd2326992f48c2f0412816e91860093a463ee276918aa295a461912669198e891a4616f27a918ee296a46c9226a91ae4892a463bca72918ab294a4616ca62918ad890a4612827c918f6889a62b9230c013648c285499230a653a48c7b44a9231dc10624592462ba20cb4a248c7dc4f1230a152c48da044d1230c2b2448c20ace1230bab2848c23acc1231e1b2048c7f6cfe230a3b2f88cad04de231e192788c3054ee236d112b88c5fc4ce2317892388cabfcb6217b118b4982c8ab6232dff3588c3004962309113988c7534a62309553188c31ec86230a113e88c24acba2308a1134c5b4463ee24d11850a9d446191255118fc6994463a9a4511843d9e44618f65911853d9a4462c56491184959c4461656511184d5984463fd641118b8d9f8463e765e1184dd9b8462df64e1185ed9d846180e5611864699846b8224611b9089e84612aa5a118ef29a84616924a11859a89a62e4230c012908c2b94c4230b652108c2ad4f8230bd104a0570462a8a6c11850a930462f7a74118ff29504661c264118b6e9104610ca78118ee2960463ef25360b408c7eec7bfd4811857583222e02309c91ee754046180260118fa6900465cfe7fe1a77097f86194a6fe1855293f862d4a77e18ae395f8613ce67e18ef391f863c6e7be184a796f862b5e6be18f9792f8640fe63e0b9f0c56cca7c33ccf1a9f58f863a9a43e18fdd9f78618f65de186159b78612564de1851d9d78617b655e184aa997863bca45e18b709e7862b42293eacf0c7dc4d3c315c324f0c5fece3c30c0728f0c30acc3c30b2b20f0c23acfdc316872f70c29ec5c816ee184468298a9dc30c013b70c7dc4adc315453370c7d348dc315c33d70c2854b5c367613570c218c95c30c973970c30b4a5c308a33170cd74485c315ef3e70cb1fcb9c332993670c5fec99c31ffb3a70c201ca9c30b793270c2d3489c31d4d3c70c30acb1c3162b3470c24ac91c3158d3870c7e34a1c3082b3070c59ac81c308eb3fb0c336cbec309bb37b0c2f6c9ec352013bb0c3224aec32b411aff59d86bac247618b739ed862e9e5b61994c9ad863a9a4b618ac682b3ae6c315b104b854d86142a6361848890d8619c27d618b3485a62bac315c336b0d6a849ac317e73ab0cca64aac30b4d32b0c75348ac365a13cb0dae84b2c3092b34b0c2bac92c3091b38b0c7c6ca2c31efb30b0c77ec82c309873f30c7864bcc377a13730c5a749cc3089d3b30cf884acc31e7b3330c25ec8cc30c2b3d30c58acb4c317eb3530c79ac94c362613930c76f4a4c30b130f9e58986180242618fb89f1862a8a5c618ae19b186142a4c6185719d18614c654618b6e991863e26446184269e1863b1a586193679a1861912486185bc9c1863b8a50618fbc981862f1240618fc49fe862d325fa196cc9be862cd24fa18640856c2ef4315c32bd0c2ef4cf4317bd23d0cec84f7430b132dd0c2b8c73416ba18fa692e863c5673a185ed94e862af663a195a090e867c427da18bf2976863fca6da185de936862f7a75a1840e956862ada16acb2d0c7dc48b4315453cd0c5fecb343080734d0c30ac9343092b38d0c20aca34308eb30d0cd3bc83432b413f50c2de4bd43) (ReplayFast.packedGroup 6 0x57298b5399ca6174e47298bd39eca63f8e5b29a4949aca62aca1626a594c7d34e65315c32994c7eecc6530a7b2194c30acfa530b2b2e94c28ecda531e7b2694c5a1cea530c072a94c7554ca533e212294c5ab4f253178d2c94c26f4d2531f5d0531524a6ac5271298b5e944a6ec5261298ad0904a62fca7e298aed978a618566e29851d938a6c1a21626bb14d6324985156298ae1998a62aaa4629851d9e8a62c765a2986159a8a62c564a298fdd9c8a62ff6522984bd988a63d0e422985a69f0a63a9a5c299f109b0a62f1a3480a614c7d34e85315c32a14c20f4c8530a3d2214c5af4f0530abd2c14d0724d05315e52414c2694e0535bc92814c5834c0530b4d2014c7eecff93087b2fe4c30acdf93162b27e4c79ecef9316872be4c2e1ccf9316ad23e4c298cf7930b6d04f156f262ee26bc9aae492f26e02273c98f4894f262b9263c985f890f2612667dc98b999772614a66dc985a993726121675c98f0597602ab931ed332e4c274c8b930a533ce4c794cb3930a0b34e4c342cbb0149c98ef09c726170a51c99d359c042c3930aa90ef4507262e9a7ec98fa697b262b866ec98aed93b2617b676c98bed95b26185666c9849591b2616567ac98f3d96b262d0e6ac9863d92b26190e72c98b5694b2614c662c985a690b263d5a7cc98b869732611c66cc98b0693326184e74c98f6195326a19264c98433913263f9a78c9868e8dd7ab1930bb33464dcf84919315533864c574ce02150c9b9a082002c1930c012064c7dc4fe931f4d2fa4c570cde93524927a4c3294ee930aa52ba4c5a94ce931d4f23a4c76bcf6930a6f2da4c2dbcd693178125a4c7cbce693694929a4c28f4c69316bd21a4c5794fa9315db2ea4c2f6cda930c2b26a4c24acea9308eb2aa4c5a1cca930c7b22a4c3224f2930a632ca4c2234169969498fb8925262b867149ad2494526185661498fdd90526169a7e498ea6979262f1a6e49b324939262c5676498675959263d0e2a40b324c24448c9317ab3d24c58ece4915a4984889a92617564a49851d9c92614221554a924db124c49364492124c5d3cf89317ef2e24c57bc63896c498ae19312618c67449842f951262abe31c4b224c7dc488931f4d3c24c570cb09360893424c79f490931d7d3824c768ca09317a33024c28b480930d2d3fc4c7c8cbf1316a337c4d0a249f1338813bc4d2dc4af1374f133c4da8248f1369893dc4c75acb7130b6b35c4c58ac9713092b39c4c22aca7131feb31c4c336c87130c7b3ec4c8254bb136cf136c4c2d349b1316bd3ac4c7b44ab131f8932c4dfa248b1376013cc4c2b94b3130c690fe05a6263ee2498985b89c6263ae251898bc49862662a24189bd0482d32fd130c012f44c2854dd1309112744c55aced131d6b2b44c30accd13162b2344c2eacf5131fdb2d44c28ecd5130cdb2544c3054e5136cf12944c5554c5130c81050850a26142a7c8984889722618c26c8995a093226145674898f15952262c5664898495912262f5678898b1d9622610766889904a9222614227089860a942262d7a5108b044c7d34811315c33f84c2444be1355713784c31749e130a5d3b84c5974ae1308633384c329c8e131f173d84c76dcb6130bcf3584c21bc9613179f3984c777ca6130c2d3184c24b4861308a33e84c7a8cba1361093684c31849a132b413a84c20acaa130a2b3284c30ac8a13162b3c84c5fecb21317ab3484c58ec921309bd3884c2844a2131ee50aaa584263ee241099c409f82696e25e09ba789b826d8124e09b5049d8262f1256098f6899826169a4609b6789e82610f65a098b158336ad4131f712504c2854e4130c892904c23acc4130c2b2104c7aecf8131fbb2e04c323416996c09840093026180274098bb8950263ee2640984889102616e278098ab5960263ad6680985b592026185670098b15940261256600985d59002611d67ff1860d97fc613366ff18fcd93fc6147677f1848395fc6115667f18ff591fc619b67bf18b0396fc618f66bf1840392fc6191273f185a694fc63a9a63f184de90fc615127df18fc4977c6151a6df18ac6937c6123a75f184ce957c62f0665f18b01917c6d9e279f18640967c61a8269f18508927c615d271f18aaa947c615ca61f18fe0907c619527ef1863497bc6ec026ef1861c93bc6137276f184bc95bc6ca8266f1851891bc617427af1844096bc62ca66af184a992bc63ca672f18aa994bc63d6662f1859990bc617e27cf184e4973c63bc220f8b678c300499e30a151f7f5d3c63ee254f1a078993c616e244f18ab59e3c616d658f186159a3c6125648f184759c3c618f650f18644983c63e1a0b4ca078c3004fee31f712fb8c2f44dee315d127b8c2504eee30c892bb8c2d94cee308eb23b8c7794f6e30c2b2db8c2cd4d6e31fbb05a652dc63ee27371841594dc63c566371861590dc612567d718ab5975c63f766d718575935c616e275719a8082d32aae30c0132b8c7dc48ae315c33cb8c2854b2e33e2f34b8cd3bc92e30af938b8c5fe4a2e30ac730b8c339c82e30c373f38c553cbce31ecf3738c5f3c9ce31e2f3b38c3024ace30aa33338c55dc8ce3092b3d38c7eacb4e3083b3538c78ec94e315bb3938c31eca4e31efb3138c201c84e30c153e38c2d34b8e31d4d3638c583498e30c8d3a38d46c4a8e367b13238c5b7488e36fb13c38c79ecb0e31d7b3438c30ac90e31f2b3838c55aca0e315db3038c5cac80e30b713fd8c2cd4bf630bd1177f5bec63e9a4fb19f109dec62d5a57b1841e826f2cf630c0123d8c5a74f7631fa52dd8c7f94d763250525d8c576ce7631ddb29d8c5f44c763173521d8c2f44fb630c2b2ed8c58acdb63082b26d8c79eceb631feb2ad8c2deccb63094122d8cdf14f36308692cd8c2d94d36308a124d8c23b4e3630abd0aaa546c63e9a61b18488906c62b427eb1863097ac656826eb1850893ac6105676b18b9595ac6185666b18f9591ac63b367ab18aed96ac62e0e6ab18ebd92ac67c4272b1bf9894ac62bca62b18eb290ac618aa7cb18b56972c6137a6cb18f56932c63ada))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69398bff924e6142a71398fef944e6152e61398b4b904e63f6e7e398417978e62cde6e39862f938e63dbe76399ea0958e693b26639848e918e6bdb27a39861f968e610c26a3985d0928e63f4272398b6b948e6654262398629908e612a67c398ba9970e614a66c398aa9930e63ea674398625950e62e9664398b65910e610967839a7cc960e63bca683984d2920e63cda70398b56940e619da60398bf6900e63f9a7fd9beec97f66b7b26fd9861593f662ad677d98f5d95f663f7667d9b4c491f6616e27bd9940582d32b7b315c335ecc285497b31fdb39ecc28eca7b3168731ecc305487b35b190f2a5f7662a8a5dd984e19b7662ffe4dd98fbc9d76616f255d9844799766189e45d98ad49e76615fa59d985369a7662aba29fea4ecc3004e3b31f4d28ecc7f94c3b317e520ecc2d94fdb31d6515c057b66c5b21f4cb76cc5ffc9db357993b6cc7f7cadb30a97336cc5a5c8db3082f3d6cc59bcb5b30c5f356cc7b7c95b33d41396cd9964a5b3091d3e6c58b66193a42d98f4e85ab2f9b347592e6cc7b4cd9b309d3266cc574ce9b30a532a6cc794cc9b31553226cc314cf1b30a0b2c6cc342cd1b31e4b246cc2ecce1b30815286cc2064c1b31fe9206cd7d64feb31569195057d6610026f5984e193d662ffe77598fa095d663b5267598b548f27a8eb358c93dacdc044b6b31fe935acc25a451bd4b5986009cd662f8253598b6087792c6b3154521acc5ffcfab31ed32eacc574cdab30a5326acc554ceab30c532aacc2e2ccab30bb322accca84f2b330192cacc7fa4d2b3088f24acc2da4e2b31d7906275456618f66159849582daa82b3174d3f2cc7b4cbcb33adf272c5b96610664e598fe69d96614a60b8aab2cc56342d3d665984e1919662b867a598bff969669f326a598bf2929662bca725995a094966134a62598b6b909663b927c598f48971663da66c5984e993166ab9274598529951663ca664598b0691166141678598565961661a16685985a692166102a70598f8a941663f7660598ab19016618567f99859197e662d0e6f998af18298a9f3317ff3bccc55942d3d57998aa299e667c424799a58c9ee663bb25b9984129ae6695324b99accc9ce66c732539984c89ac62c733080121ccc5dc4fb333e2f2eccdac64db33159126ccc7644eb330c672accc7724cb331e9122ccc929c176179998ea882302b333177134ccc270c93330bf538ccc7fd4a3331e1730cccf8bc833317573f4cc7724bd331e91374cc274c9d331e533b4cc342cad331715334cc22548d3309a53d4cc2574b53315e5354cd8ea413794a9984009ca662e9a52998ae198a662e4a429984529f2662bce5c999f179b2663cae4c998ee49d2663d22549984e9992663ca6449986859e2663e2a58998b8a9a26612ba48998b069c266137a509985a698266147a40998fdd9fc6614c65f19861585a1ade3315c3278cc79ecee33157b2b8cc30acce33092b238cc7eecf633098739d456c662f1a0a62b58cdb464f2314b198ae19cc66177a5319841e98c66147a431985319f466c0825d1984958261ada330801268cc5d34ea331e292a8cc24a4ca330837228cd63243bd179198600964663e9a6919aef49246697d271198bf2944662bca611984d2904663d827e19b70c97866105a5ee8b70cc30049c331f713b0cc2854ac330911330cd60648c330ae73d0cc7604b4330a09350cd6f249433160d390cc2d34a4331fbb310cc21ec84330c2b3e0cc58acb8330bab360cc7f6c98330a3b3a0cc79eca8330cdb320cc284488330c153c0cdfcc414c9581986009a0662a8a48198fa69c066142a50199fd7980667a82401984a09ffa62d5a5fe9b7d89bfa61a424fe9841e9dfa6177a57e9ab1499fa617b247e9860a9efa62dba5be98fed9afa618560afaa5f4c7d34e7d31d6529f4cda04c7d37b6921f4c24acfbd3157b0b56577a62e9a6de984e1937a6173a75e98fce957a6112e65e99f17917a619ae79e98ee4967a63d2269e984e9927a63ca671e98685947a63e2a61e984d2907a62bca7ee98ab28327abdd31f713774c55149dd31f4d3b74c570cadd30a153374deda48dd315e53d74c2694b5d3156d3574c7e9495d309bd3974c5ef4a5d30a3d3174c2f6485d309c53e74c2f14b9d30a633674c5a1c99d30c2b3a74c7aeca9d31fbb3274c2d3489d31d4d3c74c5834b1d30c8d3474c7e3491d35bc93874d5724a1d31ff13074d92a481d30a573fb4c77243d215f698ae19bda62bb64f6985ed9dda618565769849599da62d0e4769863d9cea2f6d30c012db4c7dc4d6d3154525b4c7d34e6d315c329b4c2854c6d3156521b4c2d94fad3267f2eb4cda04dad363a926b4c24acead30bbd2ab4c26f4cad31e2b22b4c2aacf2d30b6b2cb4c566cd2d3179b24b4c316ce2d30bdb28b4c34ecc2d308bb20b4c2c1cfcd308872f34c2714dcd30bc52734c55b4ecd31d6d2b34c25b4ccd30ae92334dd6a4f4d31fe52d34c7b0cd4d3160d2534d9aa4e4d30b4d2934c2504c4d309d52134c7eecf8d3087b2e34c2b04d8d30cc12634c32d4e8d30c2b2a34c58acc8d31eb92234c7f6cf0d316872c34c7e1cd0d309eb2434c20e4e0d30c152834c298cc0d30c492034d2ca4ff53178d2fd4c224cdf536a0927d4c2d24ef530c79042155ea62b8667a98bfd91ea6180e7ba9861596ea616566ba98b4392ea614f673a9853194ea62f1a1d4cb1d4c570c87530a3d3ed4c3154bb530a6336d4c75349b5329510b435d6a6100255a98600996a63e9a45a984ae9e6a62ada59a9920d9a6a63fca49a984f09c6a6cd5251a984a0986a61a8241a984409faa618a65ea984a99baa614a64ea98aa99daa6121656a98b058dfaacd530c012354c7dc4f55309112d54c5e44d5531f912554c5a04e55315710b3054aa6100262a9860090aa62ee27ca98fb8972a612826ca98644932a61a8274a9854489402a95315530599592a6180244a98fb89e2a6c19258a986209a2a63cc248a98bb09c2a611c250a98b84982a63e1240a986239fca62a8e5f298b639bca63b8e4f2986939dca6154e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x162b3112c2e1c13c5422584009f0962ee25c2584e19b0962ffe4c258b809d0963e02542584b0990962ac244258eb09e09613e258258af89a096108e482584a39c096114e50258f53980962b4e402586489ff167f5e5fc5acf09bf163da64fc584e99df167c4257c5852999f163ca647c58ab99ef1617165bc585659af162ce64bc586859cf16164653c5a6e298f163e9a43c585de9f7162f7a5dc5841e9b7163eba16aca6e2c5514eb8b0bd92ae2c2d1ccb8b534522e2c5e14f38b095d2ce2c5564d38b1edd04de52716100271c58bb8947162a8a61c58ba69071613867ec58bff97b16aa8a6ec58b8093b163e0276c584b095b162ac266c58eb091b1613e27ac58af896b16108e6ac584a392b16114e72c58f5394b162b4e62c58ed390b16af527cc5afb497316de326cc59ea0933167c4274c5a58c9531693b264c585ec913162b4278c585a396316192268c58f699231613a670c58529943163ca660c58ab99031617167f45856597d162ce66f45868593d16a68a774584ae95d163aba674585ae91d16137a7b458fe696d1616466b458f6e92d163ad273458bc287962a68b174d31a2c7c54868b08993ea2c3264ba8b0c6d36a2c75149a8b1fcd3aa2c75a42cb155458fa6995162b8645458bff9e5169b72594585569a5163f7a49458f3e9c51612fa51458ebe98516132e41458ecb9f91618ee5e458b179b9162ade4e458f2f9d9162bbe56458516999161a5a46458b519e916107e5a45a1429a916123a4a45b2c29c916bf0a52458f1e9891655fe6c44a122c574c2d217c458aa2971163f0a1678b622cb7fc988b0a153a22c7534a88b1fbb3222c30ac888b1fdb3c22c28ecb08b0c150f2a5a1163d2248458ae99c1162aa6504585d998116103240458f549fe162d524158afc2dde14df0b086127c2d5cc413ad7785840095e16b1926785840c91e163fd27b8584b496e162ad26b85946f92e16e02273858f6994e1613a66385852990e163ca67d8586299761614166d858685936163c967585844095616102a5f58b2c2c55148b0b1dd93cc2c2f64b30b09c534c2c2f14930b082538c2c5af4a30b1df730c2dda14830b09d73f42d4924bd0b6a853742c7e349d0b1fe130005da163b925685843099a16b19246858f489ea165fca5a85bb2c87b4ad50b1f712542d4924e50b1f8d2942d8004c50b0b491d2e50a1655fe4f04be42c314cb90b09333642c2204990b1ee105f85d21618025485ac42992163fca44858be09e2163b821698ac42c3004d10b16c12442c33042d3170858fdd942162ff660858ea69021618aa0bbcbf82c306cbe0b1f9b3782c2ba414f14f058aa29dc16b20a5705ad8299c16177a47058eec9ec16ff726778ad82c3004d60b0a152582c5fece60b08072982c30acc60b092b2182c20acfa0b1fdb2e82c28ecda0b0bdb2682c3054ea0b15552a82c5f94ca0b15e52282c3484f20b1ec104a0564163ee269058ba692416142a71058f6e944163c7a6105bfdc90416b1927e05b3bc978168ff26e058aed938163bb6760585ed958162fb666058615918162c567a0584959681616566a058475928163c3672058b8d948162df66205863d90816100e7c058643970163c326c0585a6930163a9a74058bde95016198664058b06910163f1a78058b6e960162c7e680586449201643e670058f86940163f1260058b4c90016163e7ff9865497fe63bd26ff9840c93fe63ad277f9858e95fe6a1921fccb3fcc5d4c110147f986009efe62fca5bf98af29afe6134a4bf98f609cfe6bbf253f9861598fe63f7643f985a69f7e62c1a5bc8aefcc2004dbf30c0126fcc5dc4ebf31f712afcc5514cbf3174d22fcc2854f3f3082b2cfcc23acd3f31f9b24fcc796ce3f31fdb28fcc28ecc3f32b4120fcc2504fdf30c152f7cc275cddf30821277cc3484edf30b212b7cc5c84cdf30955237cc7724f5f31f8d2d7cc3224d5f30a89257cc87cce5f368f9297cc7b14c5f31579217cc593cf9f309692e7cc7fa4d9f349c9267cc77a4e9f30bf12a7cc2eb4c9f30b33227cc9d7cf1f315532c7cc254c110168f98aa2923e6142a70f98f3c943e6128a60f99367903e61a4a7f79849597de63eb66f79856d93de63e567779853295de62cf660f0b3bcc30048ef315453dbcc2f64b6f30bc535bcc209496f3667939bcc5f94a6f315e531bcc269486f31ec13ebcd6f24baf3160d36bcc2d349af31fbb3abcc21ecaaf30c7b32bcc30ac8af3162b3cbcc24acb2f3082b34bcc7fac92f30b9b38bcc221ca2f32b4130bcc29a482f30cc33f3cc275cbcf308b9373cc58fc9cf31dc93b3cc2a3cacf33cbf0f48599e63ee246798aed9e9e63bb65a7985ed9a9e62fb64a7986159c9e62c5652798495989e61656427984759f1e617365c79863d9b1e6412a4c7986439d1e6169a54798ea6991e613ae447986619e1e63f1a58798ee49a1e62c7e487986449c1e63d2250798bc4981e6797e4079865c82a3aff7315452fdcc5684df73086127dcc5f94ef7309d72bdcce204cf7308252b9851ee62dfa7bb985a896ee610e26bb98f1a92ee6186673b98f298322aa7731f8d064458ee61a420940a1dcc2004fb7317712edcdc044db7309e11280536e6180275b98aa2956e62ffe65b9abd4916e6bed279b9b78c966e6a67269b98514926e63cce71b9849b946e62d6e61b985db906e610ee7eb9853b97ae63d026eb985c093ae6729e76b9841295ae6967266b98ed891ae63b927ab98ae196ae612226ab9843092ae65c2672b9b65c94ae62fca62b985de90ae62cc27cb9851e972e6fe320caab65cc24749973099d3a5cc79dca9731e91325cc551489731ed33c5cc274cb17315d3345ccf2fc91730a53385cc794ca1731553305cc5f5c81730c533f9cc282cbe730d0b379cc792c9e730bb33b9cc75e4ae730815339cc20648e731fe93d9cc7f5cb6735f59359cc2da469414b39842b9cce617325730a99cc7d34c6736ed9219cc5684fa7379392e9ccf884da731fe5269cc5f94ea731d652a9cd8ea4ca7316ad229cc55b4137979398ba6964e63e9a) (ReplayFast.packedGroup 6 0x5fd5281acf884c06b394f201ac2094ffab0861259c57f5618026fd58fb893f563cf677d59fd795f56185667d58bc891f563f227bd58ab596f5612e26bd584308299a97ab080139eac5514a7ab174d31eac5ffc87ab42253eeada354bbab172536eac22949bab15e73aeac24dcabab166f32eacfebc8bab3d413cead6784b3ab652534eacf88493ab63c538ead2764a3ab0bc530eacad0483ab1e573f6ac7724bdab1e91376ac274c9dab15d33b6ac794cadab1553336ac342c8dab0a333d6ac7c54b5ab1715356ac257495ab160d396adbec4a5ab0b4d316ac21ec85ab162b3e6ac2e1cb9ab09e3366ac300c99ab15fd3a6ac280ca9ab08af326ac5dbc89ab0c0f3c6ac31d4b1ab0b5104385a356180248d58bff9c356e52a50d5ab4a98356dcaa40d58f339fd562ace5f55851b9bd562d6e4f5585db9dd5610ee5755853b99d563d02475585c09ed5696725b55acf09ad56ca4a4b558ed89cd563b925355be8a98d562b86435584889f5562f7a5d5584ae9b55615c64d5585a69d55618f655558495995563d22455585559e5563da6595584e99a55614a649558f299c55614165155868598556102a41558f8a9f956134a5e558b3087f92dcab0c01272ac5ffcecab5d952b2ac2644ccab0ae7232ac785cf4ab08972d2ac5a5cd4ab1597252ac5a04e4ab1d81292adf454c4ab7395212ac30acf8ab0c1b2e2ac79ecd8ab63c5262ac201ce8ab0c072a2ac24acc8ab0b2b222ac2aacf0ab0b6b2c2ac2f6cd0ab0a7b242ac2d34e0ab1d4d282ac5834c0ab7f95202ac2694b7917f958aa297e5612226f958af293e563fca77958eb295e5618aa6795852a91e56cd527b958b3096e563d8a6b9585bc92e56a8026760b9cac570ca72b1fbb31cac5fec872b0b4d3ecac2b8c2f795d958bff9b6567f5e4d959ea09d656b3c25595b29299656c64a45958bff9e65693b25995b1e29a656568249958fef9c656152e519584179865618be41958f6f9fa562dae5e958ee49ba56f94a4e958ba69da562ffe5ea4ab4ac5ffccd2b0a29234ac259cf52b1fb72d4acfebcd52b59e1254acf884c78972958aa294a56178a6295841290a56729e7c95a64a972562cce6c95865b9b462992b0c013a4ac7dc4a92b1545324ac5ffc892b45e53c4ac2644b12b1791344ac2144912b0ae7384ac785ca12b0897304ac5a5c812b15973f8ac5a04be2b1d81378ac28249e2b1dd93b8ac2f64ae2b0b67338ad63248e2b58153d8ac7b4cb62b09d3358ac294c962b1e53398ac282ca62b0d0b318ac2054862b5d153e8ac2474ef095d15a48a9b4563cf64d158abd9d45618565515849599456195645158ab59e4562bb659159b409a456cd5217e4a48ac7d34e22b15c3288ac2854c22b0911208ad9f94fc2b65e52f0ac576cdc2b1ddb270ac2f6cec2b0c2b2b0ac58accc2b092b230ac2eacf42b1fdb2d0ac28ecd42b1feb250ac2e6ce42b0b7b290ac31ecc42b0807210ac2844f82b0c152e0ac5554d82b0b4d260ad4e94e82b083d2a0ac2af4c82b08e3220ac5ab4f02b0cb92700560562ee268158f4892056e02270158648940562b9260158fa29005617e27fe5a1dc97f9612666fe58b5493f9614a677e58ef495f9614e66a64b3f2c7b4c8fcb09d33df2c294cb7cb1e5335f2c282c97cb0d0b39f2c2054a7cb65e531f2c579487cb09a53ef2d4e94bbcb55c936f2c301c9bcb160d3af2c2cacabcb0a7b05a6597962aca0c16a2f2c2004f3cb17712cf2c5514d3cb3faf24f2cf504e3cb59e128f2d9494c3cb532520f2d2764fdcb2b412f72d1694ddcb0bd92772db664adc976e5925387a42adcb5de93372c5dc48dcb174d3d72c270cb5cb67653572c2fd495cb1ff53972c597ca5cb08f73172c5d5c85cb1dc93e72c7a44b9cb68453672c7b4c99cb09d33a72c294ca9cb1e533272c2e2c89cb0d0b3c72c5c54b1cb08953472c269491cb1dad3872c2574a1cb15e53072c7f3481cb6fb13fb2cda04becb0d1d37b2c24ac9ecb1d5f3bb2c221caecb15fd0f6159d969aca4765a9329ed963d225b658f699ad9613a64b6585299cd963ca65365850598d961a164365840a9f596a74a5d658af29b5962aca1e9ea6b2c5dc4eacb09c92ab2c5724cacb1dc922b2c7d14f2cb0a572cb2c315cd2cb58c924b2c2fc4e2cb093328b2c5cccc2cb0a5320b2c2d4cfccb1ed32f32c29ccdccb090b2732c592ceccb1e0b2b32c3244cccb08152332d0ee4f4cb5f592d32c77a4d4cb17990f8c5299614a672658b6982482a4cb08013132c300484cb17713e32c7d34b8cb09c33632c7a4498cb1ed33a32c274ca8cb0a533232c794c88cb0c533c32c55ccb0cb0a0b3432c2b2c90cb0d0b3832c2054a0cb53a53032c579480cb0b653fd2c7594bf4b094137d2c5ab49f4b0d413bd2c7d74af4b088133d2c26f48f4b09e13dd2c55a4b74b1edd35d2c7564974b1ef939d2c5e14164553a58fa698e96134a43a5aae49f6963e2a5da58b069b69612ba4da585a69d696df6255a5843d9969616da5224a2d2c5d34f34b17ff2cd2c7f7cd34b0a9724d2c20bce34b0c5f28d2c7b7cc34b16d720d2c7724fd4b7ca52f52dde14dd4b4f992752c5794ed4b09a52b52c7a44cd4b1ed32352c274cf54b0a532d52c794cd54b0a0b2552c342ce54b1e4b2952c2054c54b1f152152c26b42eb97ca584009729618026ca58ba693296d08a74a5a7cc952963d2264a58af2912963da678a584e9962962ba668a584d2922963d8270a58529942963ca660a58aa99029612827f25862997c9614166f2585c593c961a16772585d995c9610426725840a91c963e2a7b25844096c963aba6b258b5492c963f9a732584f6877a2a64b17ff3192c2474864b3e213e92c7f7cba4b0a973692c20bc9a4b0c5f3a92c7b7cef095525b9f08ba9aca4b1f712292c576cf24b0bdb2c92c30acd24b092b2492c23ace24b0c7b2892c2d34c24b1d4d2092c2234a7717e25860097896142a6e258fdd9389618f67625861595896125666258fed9189614767a2585ed96896182a6a258aaa9289693b2722586909a522a44b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x7dcd8ba697736b1926dcdac0a937363da675cd84e99573614a665cd8f2991736126679cd850596736171669cd8b3992736101671cd868594736102a61cd8fe690736112a7ecd8f8a97b363ad26ecda4e493b3617e276cd8ae495b363c0a66cd848691b3615327acd93af85e92b59b0c013566c5514959b0a153966c5feca59b1ffb3166c201c859b0c073e66c30acb99b162b3666c24ac999b0b2b3a66c20aca99b093b3266c79ec899b171b3c66c2e6cb19b1f3b3466c26ec919b0bdb3866c29eca19b09413066c2754819b49d93fa6c7534be9b1e4d37a6dd2149e9b0c653ba6c5684ae9b0ac133a6c5b048e9b0c253da6c3234b69b157735a6d6324969b1f3939a6c2ad4a69b581531a6c203c869b17fd3ea6cf2fc165d5d4d84009b53618024d4d8aa29d5362e9a554d8fa699536177a454dad829e5362ff6594d8ffd9a536100e494d85b29c5363aca514d8615985362c56414d84959f93610565e4d8f3d9b9362e364e4d85cd9d93617b6564d84a0999362d5a464da4ec9e9361a825a4dba429a9363d5a4a4d8ad09c9365682524d8560989362aee424d8b2b9f1363b925c4d8f489b136d08a4c4d8f699d1362ba6544d8529991362aa6444d86299e1361716584d85d99a1361102484d8fe69c1361a3a504d8fb498136165e404db0e49fe36101e5f8d8ffe9be3611f20cb8a7c6c3004ef1b0a152bc6c2474cf1b3e2123c6c2674f71b169d2dc6c2274d71b1e7b25c6c25ece71b157b29c6c75ecc71b35f121c6c30acfb1b162b2ec6c24acdb1b1f2b26c6c2c6ceb1b15db2ac6c2beccb1b17fb22c6c5eacf31b1e6b2cc6c286cd31b0a9b24c6c216ce31b163b28c6c341cc31b083b20c6c5cacfd1b0c152f46d0a34dd1b1e3d2746c3364ed1b1dbd2b46c2044cd1b16dd2346c2504f51b58852d46dca34d51b1de52546d2d64f109728d8ab294a3614aa628d8bc19d232851b15453e46dde14b91b08613646c595c991b0c293a285d2362a8a548d8488992363a9a448d8eaa9e236184a588d86149a2361422488d8f589c2363eb2508dbe2285ba2c11b0c012046c5514fe1b17ff2f86dbed4de1b1ec92786c5714ee1b17c52b86c3094ce1b16252386c5f24f61b0c292d86c20a4d61b57f52586c2904e61b16412986c2644c61b08472186c259cfa1b0ae72e86c579cda1b1e172686c225cea1b0c972a86c5a5cca1b15972286c765cf21b16812c86c7604d21b0a672486da034e21b7e0d2886de034c21b091d2086c2184ef097e0d8aed97836e01a0bdab706c7d349c1b15c33b06c7594ac1b16ad3306cd7c48c1b1e7b3d06c30acb41b17fb3506c2ef4941b17bd3906c3154a41b0ae30f2658836c1a20c16a106c2db42bc97c0d8fa6970362b866c0d851e93036107a740d8531950362d5a640d84c3910361256157abc06c2444b01b16612ffa5a0361956480d85559c0361856500d8495980363cf6400d8b439ffd6100e5074affad97942fc96ff5853193fd6191a77f58bc687932afeb0c0133fac7dc48feb1f4d3dfac5ffcb7eb0a1535fac244497eb0c8939fac23aca7eb0ceb31fac2bac87eb16eb3efac7bacbbeb0c2b36fac58ac9beb092b3afac2cacabeb1f2b32fac32ac8beb1eab3cfac2c6cb3eb08db34fac576c93eb1ebb38fac7eeca3eb17fb30fac216c83eb163b3f7ac2aecbdeb1e2b377ac55ec9deb0c3b3b7ac761cadeb6775337ad8dd48deb0a293d7ac2ca4b5eb1729357ac7ca495eb08a9397ac251ca5eb1e67317ac24dc85eb0bb73e7ac5edcb9eb0877367ac29dc99eb16773a7ac7a04a9eb0b81327ac78b489eb08573c7ac3384b1eb1699347ac2f5c91eb1661387ac2184a1eb6845307ac247481eb1fe53fbac5f94beeb0bbd37bacd15c9eeb0a653bbac3154aeeb7ed10f2659dd6180247758fa69edd612225b7586529add6154a4b7584c09cdd62f0253758b3087792c6eb17ff21bac2854faeb4c752ebac7f7cdaeb083f26bac7a9ceaeb0a972abac7edccaeb082f22bac59bcf2eb0c5f2cbac7b7cd2eb09df24bac5b5ce2eb0c1528bac2184c2eb7d1520bad2764fceb7ca52f3ad99d4dceb1663274a539d63eda767584a0959d616ca15e4b33ac7d348ceb15c33d3ac2854b4eb0a63353ac5e3494eb1e4d393ac3234a4eb5c75313ac5ab484eb1fa53e3ad3e642bc95c758eb29b1d6127a1e54a63ac7d34e8eb15c32a3acd744c8eb5075223ac25f4f0eb157d2c3ad21d4133d68759e5f85a4290eb158d383ac55943b6950758ae1981d67c42407585de9fed6c78a5fb5851e8298adf6b1f4d27dac570cef6b17ff2bdad82d4cf6b172d23dac7cb4f76b08ad2ddac7674d76b0c5d25dac2974e76b165d29dac329cc76b1f1721dac325cfb6b1db72edac2f3cdb6b086f26dac5e7ceb6b09df2adac777ccb6b51b522dac26f4f36b0c072cdac2cacd36b0a7b24dac7534e36b158d054f546d6100261b58bb8906d62a8a7eb5848e97ad6ef0a6eb5843093ad6174276b58fd095ad615ae66b5844091ad618a67ab584a996ad617326ab5ab9892ad614a672b58aa994ad6138a62b585e290ad6104a7cb585ec972d63da66cb58599932d6c11274b58524952d63f1a64b585f8912d63a9a78b58ae4962d63f7668b58548922d6185670b58b70942d614761d54b05ac3004816b1f4d3f9add4d4be6b0b25379ac32949e6b0aa53b9ac571cae6b09e7339ac779c8e6b1e373d9ac253cb66b15af359ac31bc966b1d6f399ac2dbca66b5d35319ac7794866b15e53e9ac2474da695d35b29297da2da6b15a13bc2534d62d0e0a62ba9ac570caa6b17ff329ad27148a6b1f233c9ac598cb26b4bd5349ac5684926b4a35389ac5a5ca26b0877309acfebc826b3d413f1ad9494bc6b49d9371ac5ffc9c6b6a353b1adde64ac6b1f4d331ac77948c6b4c453d1ac79b4b46b17ed0b565a8d62ffe5658a51ad20d4e46b6835291add0d4c46b7c35211ad949448817c358600970d63ee26c358bc8930d63f225bd4ba1ac2daca86b176b321ac24ac886b0b2b3c1acda04b06b17db0bf25a0d6c06a1544a41ac5514e06b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6eddab6e93b762c4a76dd84128e53aadbb1771336ec55148dbb15d93d6edee74b5bb091d356ed3e7495bb394f396ec7714a5bb0b99316ec5f8485bb64dd3e6ec2924b9bb7e5d366ec572499bb1dc93a6ec2d14a9bb60dd2aae593763ee244ddb72e9e376185658dd84759a376191248dd85449c376c1ba50ddb1ae82f5ac1bb1771206ec5514febb505d2faec2724debb1dc927aec2fc4eebb08572baec24cccebb0b7923aec7de4f6bb0a532daec7f5cd6bb17d725aec56cce6bb096929aec2aa417d1635d8bb890d762a8a7d5d848c97576fcba6d5d84e4935763b92755d85a29557617e2655d842b915761a66795d8b999657616f2695d8f299257616a6715d8feb945763ae6615d86399057612d2227cbf2ec2a44bcbb405d1c9b5b9763ee24e5d8ae19d9763d56565d858d999763f76465d857d9e9762ff65a5d85a69a9763a9a4a5dac2e9c9762d32525daa2e98976d8ba425d8ede9f1763e7a5c5da724857ead8bb15c3262ec2854e8bb0ae30b6e551762b86645d850a911762e46785d85898ef52b0bb1f71342ec285490bb0911382ec7e2419c1505db422981761522405d8fd09fe7617425f9d8f699be764a9e34a0a7cec5514ef3b1ec92bcec30a4cf3b085723cec2184726d7b9d8fb896e762a8a6b9dbf4e92e763d92739d8ae294e76184a639d8be490e7618527d9d84149767610ae6d9d86449367610c2759d84759567619d6659d8615916762c56799d8bfd966762f56699d854d9267610b6719d8afd94676177a619db7f69067668ae1f3cbf4ec7dc4bd3b1545374ec570c9d3b394f3b4ec7714ad3b0b99334ec5f848d3b641d3d4ec30acb53b08eb354ec5b6c953b09fb394ec5a1ca53b7b1d314ec2ef4853b26013e4ec7fecb93b0807364ec301c993b162b3a4ec24aca93b0b2b324ec336c893b0bdb3c4ec29ecb13b1d4d344edfc74913b0a63384ec2234a13b216f304ec3224813b0b8d06725fc763ee25f1d850a9bc763b1a4f1d84269dc7619ca571d864499c762bca471d8f8682992f63b17712d8ec570cd63b0a15258ec2444e63b1edd298ec7cf4c63b1723218ec2c4cfa3b1d4d2e8ec21ecda3b0a7b268ec58acea3b0b2b2a8ec26acca3b171b228ec5becf23b0c072c8ec5ef4d23b16dd248ec2464e23b1699288ec3384c23b0a89208ed6874fc3b0a912f0ec7b4cdc3b0a53270ec24ccec3b1fb32b0ec55cccc3b0bf1230ec2864f43b0b850aac568762ee26a1d8aa2928761392721d8ee494876168a621d85f89087610ae7c1d86999707616f26c1d8f29930763fae741d8eb99507612d21d58b20ec570c883b1fbb3c0ec5fecb03b7395340ec7534903b0bbd380ec2c4ca03b1f3d300ec298c803b15fb3ff6c58ac3d0d5fed85499ec42dfdb154527f6c2444efdb15c52bf6c5f24cfdb16110bac51fb62d2a7bed8aec9bbb2b7db1f7135f6c551497db15db39f6d87b4ba6953ed8fb898fb6abda1544a1f6c7d34fbdb15c32ef6c2cf4dbdb0d3d3a06537b619ba75ed846e9f032abdb157b32f6cfebc8bdb092b3cf6c5f24b3db082924085a7b63ee249ed8aa29c7b62ff651edacf0987b6185641ed8be49fbb610525eed847583222dddb1f712776c7d34eddb15c32b76c5ffccddb6e6d2376c77d4f5db080d2d76c3034d5db09272576c585ce5db09172976c2adcc5db1eb72176c5b3cf9db09af2e76c76bcd9db1f9f2676c217ce9db0a5f2a76c257cc9db155f2276c328cf1db1e4d2c76c7eecd1db087b2476c31ece1db0a7b2876c30acc1db162b2076c24acfedb0b2b2fb6c20acdedb1e7b27b6c5beceedb0bdb2bb6c301ccedb3e2123b6d2764f6db15a12db6d35b4d6db17bd25b6c2ef4e6db095d29b6c7b74c6db083d21b6c5ab4fadb1ead2eb6c2374dadb43cd067b535b62a8a756d850a955b617b2656d867b915b6b192796dbbc2965b6b02a696d8f69925b614a6716d8ab9945b61716616d8565905b6f35a7e6d8f56979b62dba6fb0b736c7dc49cdb15453b36c5d34acdb15c33336c5ffc8cdb608d3d36c2be4b4db1df93536c2fe494db17f93936c7fe4a4db0ac73136c339c84db16e73e36c30dcb8db16373636c553c98db1d4f3a36c7b3ca8db17cf3236c7f3c88db0c2f3c36c78bcb0db092f3436c302490db1e093836c2a8ca0db15a33036dbab480db16253fd6c2094bf5b1dd937d6c2f649f5b15773bd6d92a4af5b165733d6c77248f5b08613dd6d6324b75b1e9135d6dde14975b1ed339d6c274ca75b0a5331d6c794c875b15733ed6c282cbb5b0b8b36d6c2b2c9b5b0d0b3ad6c2054ab5b79ad32d6c76b48b5b1d5d0f8a5e6b62e9a59ad84e19a6b63f9a49ad85769c6b63ad251ada1e6986b63bd241ad85ae9fab616325eadb9a282c8add5b4f8d2756c3004ed5b15452b56c7d34cd5b0a152356c2444f55b5d4d2d56c7b74d55b1e3d2556c20f4e55b63cd2956c76c4c55b1dc92156c2184f95b58c92e56d74b4d95b16ad2656c79ece95b097b2a56c75ecc95b0c2b2256c58acf15b1f2b2c56c7aacd15b17eb2456c2c6ce15b15db2856c2becc15b17fb2056c216cfe5b172b2f96c5ef4de5b16dd2796dd214ee5b09412b96c3384ce5b53612396c2d94f65b16992d96c5f94d65b0ca92596c2c84e65b17212996c77a4c65b09692196c7a3cfa5b1d79063c574b610026d2d8600934b63e9a752d850a954b61222652d8f56914b6979a792d8bde964b62ff6692d8ffd924b6100e712d8615944b62c56612d8495904b610567e2d85d5978b63fb66e2d851d938b61356762d8635958b62e36662d85cd918b617b67a2d860a968b69f9a6a2d8410928b61902722d85b2948b619c2622d8af2908b63d227c2d8acc970b6134a6c2d8fd2930b616da742d8fb6950b63da6642d84e9910b62aee782d8418960b6119e682d8b5c920b614a6702d8f29940b6101e602d8629900b619a67fcd855497f3616a26fcd8460822029f9b0c013be6c2444af9b094133e6c28448f9b0c653de6d8344b79b15e535e6c3154b5994bcd84ae9cf3611ba53cda1e6855dac79b6c8d0aa250f362ee2) (ReplayFast.packedGroup 6 0x6cc385299330e3ca674c386299530e126664c38ab99130e2e1678c38ac59630e171668c385659230e19a670c386599430e2ce660c386859030e83067f43854c97d0e175a6f438fe693d0e15da7743a4e495d0ee9060bf0b3a1c5d348e870bef3da1c5ddcb68747ad0aab5ad0e10024b438bb89cd0e2e9a534384e198d0ea88643438bbb9f50e2bee5d43a7ee9b50e10c24d43ac649d50e2d2255439c9b9950e3da6454384e99e50e3ba6594385299a50e3ca6494385a99c50e18a6514384999850e3f6641438ab99f90e17165e4385659b90e19664e4384d99d90e1a1656438bf99990e14324643b89e9e90e3a8a5a4385c29a90e2f0a4a4385f89c90e1646524386869890e131242438f289f10e2ca25c4384409b10e2ad24c438ef49d10e175a17a8aa21c5dc4c8870a912221c7b4cf08709d32c21c574cd0871dd32421c294ce0871e532821c554cc0870b532021c314cff0717d32fc1c24ccdf0716b327c1c55ccef070c0b2bc1c282ccf07170b23c1c562cf7070b8b2dc1c2b2cd7070cd325c1c32cce707167329c1c202cc7070d0b21c1c322cfb0715cb2ec1c28ccdb070bb326c1c292ceb071f4b2ac1c5fcccb0767dd22c1da00cf307091d2cc1d7ff4d3070a4924c1c2fc4e3071e0528c1d7c0cc3076e8320c1c5d34fd071d692f41c7ba480056e838ba693a0e138676838ef495a0e2d5266838f5491a0e443e7a83857696a0e3ab26a8384ac92a0e2e8a72838bc294a0e16326283859190a0e1a1a7c83854a9720e2ec66c8384c49320e106a17a4ba41c5d34a90709c33241c7ffc89076c033c41c77a4b1071ea93441c887c910779ad3841c7bb4a1070aed3041cc4ec810717953f81c770c13195f0384009bc0e2ee24f038ba69dc0e138657038bff99c0e10fa4703863e9ec0e199a5b0385669ac0e18464b0385f79cc0e3dae53038b8e98c0ed806430397509f40e2d525d0384409b40ef4064d03864c9d40e9206550385629940e3c86450384389e40e2d12590384a89a40e2f4a0a94a481c2004e20717712881c7ffcc20717452081c3164fc070d432f01c31d4dc07098d2701c5e94ec0717952b01c2a54cc0716212301c5a2417617a0384ae9680e16326a0384ac9280e3dba720384de9480e180e62038f4f9080e16567c0385c69700e14f61d4cb601c2004980715693a01c7ba4a80708813201c2a64880716513c01c2304b0070b1504c45a00e100248038ff49c00e103250038ab49800e2d520880a001c7f34fffb1d5d054c57ff62e9a6ffd84e193ff62b8677fdb7be95ff62e4667fd8b3191ff6f3fa7bfd859196ff62f0a6bfdbad692ff62ee273fd8ba694ff617ba63fd8eac90ff63ad27dfd8ab4977f63dd26dfd8fe6937f63aba75fd854c957f63c0a65fd85f8917f62d1a6bbcbcfec7dc4b3fb174d34fec7d3493fb09c338fec570ca3fb17ff30fec21f483fb0c7d3f7ec29f4bdfb0ccd377ec2b349dfb0bef3b7ec7b5cadfb171d337ede9f48dfb0c893d7ec23acb5fb0ceb357ec2bac95fb0c2b397ec58aca5fb092b317ec7eec85fb17fb3e7ec2aecb9fb0bbb367ec57ec99fb0d3b3a7ec2d34a9fb1d4d327edfb4489fb0ae33c7ec5934b1fb0d1f347ec7b5491fb09bd387ec31d4a1fb1f3d307ec7fb481fb1fb13fbec2074befb0a310bda5bdf618024f7d8fb89ddf62e9a577d8fa699df61386477d8ae19edf62ffe5b7da8de9adf610fa4b7d863e9cdf614fa537d866698df6159a437d85f79f5f63dae5d7d8b8e9b5f6f4fa4d7d86449d5f6d412557dbc5e995f611d6457d86759e5f63dd6597d84169a5f63f4a497d86159c5f62c56517d8f95985f62bb6417d8fdd9f9f63db65e7d8ec39b9f63fca4e7d8af29d9f63a9a567d8531999f63e42467d8ec683392f4fb08012d3ec5dc4d4fb0a89253ec2fc4e4fb0b85293ed91f4c4fb1659213ec77a4f8fb16a92e3ec3464d8fb0881263ec2b14e8fb16312a3ec790c3f61647d8400911f62ee2787d850a961f61222687d8ab4921f63dd2707d8440941f61a82607dbede901f6977a7fbd85a697ef610f66fbd8b1593ef6135677bd84f595ef615c267bd862491ef614a27bbd85d896ef63c926bbd84b285e52977b160d39dec7c34a77b0d1f31dec7544877b1da50b1a5f6f63dba5dbd8fcc9b6f63e324dbd844c9d6f6118a55bd84ae996f61a8645bd84de9e6f618ea59bd86039a6f61a3e49bd85959c6f63e1a55e4a8dec5d34c37b75ad20dec5dc4fd7b09c32f5edaaf4dd7b0a89275ec2fc4ed7b0b852b5ed3cf4cd7b0969235ed8cf4f57b49c92d5ec2f7416456abd8fb892af62e9a72bd864494af6f17a62bd847590af63d5a7cbd8615972f63f9a6cbd8fdd932f63dda74bd8576952f63a9a64bd854685e52897b1d5d0fe65e2f63ee258bd8ae19a2f6191248bd84759c2f63dd650bd8615982f63e5640bd8fdd9fcf63b0e5f3d8ea69bcf644d60a62a79ec2004ee7b09c32b9ec2e14ce7b633d239ec2c8cf67b313b2d9ec5a34d67b0bdd259ec7524e67b1d59299ec28841a61633d8ba690cf62ffe7d3d8482974f616ba6d3d8562934f61532753d8b49954f63dd2653d85d6914f62e3a793d857692722b27b1f71349ece984927b2b411df55c4f62e9a513d84e1984f62cb2413d8aac9f8f62bda5e3d85ee9b8f63f9a4e3d85919d8f63b5a563d84d6998f6152a463d84b19e8f616c60ac4ad1ec5dc4d47b17ff251ec2724e47b15c9291ec7724c47b0bf1211ec24ccf87b0b332e1ec294cd87b1553261ec7b4ce87b15b32a1ec254cc87b483d221ec59bcf07b1def2c1ed9f74d07b17e10648520f62a8a703d85ec940f69fba603db7ee900f62bce7fdd8aa797f76638a1e56b7eed9f74b0294fdd8abb9df7616ce57dd98e28315acfbb080123eec7e84f7bb0ba1044056f7618026bdd8aa292f763e9a73dd8bff94f76145263dd859490f762e527ddd8f949777611526ddd84a3937763cce75dd8ab395776146e65dd8b1b91776126e79dd8b5b967763d6e69dd85db9277610ee71dd853b947763d0261dd85c0907763c5a7edd859697b76166e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x96d0b6e59d4e3ee247538fa69ed4e2b865b5385319ad4ed2a64b538afe9cd4e19c65353847198d4e3bfa435386449f54e2d5a5d538f3d9b54e3af64d5386159d54e3e565553846d9954e2bb645538b959e54eb922595395a087f92d2a71f4d24a9c570ce2a70a6328a9c57f4c2a716ad20a9c25ecfca736452f29c58acdca71f312729c22c4eca70d0706215594e17fa0a62b329c5c1c8ca70c873d29c30acb4a70b2b3529c20ac94a71e7b3929c5f6ca4a72b4124ec5894ef8a64253b9c99fc4af8a708012e29c5dc4d8a7174d2629c270ce8a709612a29c5584c8a71d612229c27c4f0a715f12c29c229cd0a70a912429c7b4ce0a709d32829c294cc0a71e532029c55ccff270b8b2fc9c2b2cdf27167327c9c342cef2753452bc9c2d74cf271d5d23c9c2c8cf7271fcd2dc9c5e14d7270aed25c9c75a43ab17393840094e4e2ee263938aa290e4e2ffe7d938fff9764e13226d938ac89364e3b22759385c89564e188e65938f339164e19ce799384f39664e1a2e69938b8b9264e3e2e7193854b9464e132e619384299064e2a8a7e93856a97a4e117e6e93a24993a4e8fda769385f395a4e2fc26693854891a4e3da67a938ae996a4e14a66a938aa992a4e2de67293851994a4ec9266293863390a4e18527c9398e29724e53aa6c9385bc9324e13d274938fb39524e130a1db8b249c2184176144938ba69e24e10ea58938b7a9a24e3dea489385cb9c24e18ce5093858e9824e1a3a4093b72c85ec2fe27174d2f89c270cde2772a32789c5684ee2708612b89d9f74ce2715e92389c314cf62709532d89c5d4cd6270a532589c554ce6271f532989c7b4cc62708b32189c29ccfa27090b2e89c2cccda27160b2689c5b2cea27084b2a89c2a44ca2716e12289c7784f22717e12c89dc44cd2270b9d2489c2174113171138ba69444e9c2661138eae9044e3b5a7e13858e9784e3e2a6e13bcd1820529c27174d3b09c7f34ac270d1d3309de68c8c2708153d09d878cb4274be33509de98c942708bf3909db04ca42742133109c295c98c542138aa29f04e18526412ae09c5ffcf0256c138aa29304e2ffe741384299504e3f260c3eb209c5ffc882768133c09c269cb0276eed0ef75a04e2a8a4813ab989c04e138a501385e29804e104a40139ca79ff8e8fc65fe3b7769bf8e2fce4fe38bf79df8e2bde57e385a799f8e3e5e5022a3f1c3004f7c71f712df1c7e04d7c71609325452f8e2ee273e38aa294f8e138663e38bff90f8e3ffe7de3846f9778e139e6de38b6f9378e17e275e38bc99578e151265e38f029178e153279e38f8c9678e12ba69e385ae9278e183271e3bb719478e2bc60b22b0f1c7ffc83c76ee33f71c235cbdc715f50b6f5bb8e3dea4ee38b7a8575aedc715452b71c5ffccdc76f632371c5714f5c717c52d71c3094d5c716252571d538ce5c717c92971c30a4c5c716472171c299cf9c716572e71c5b5cd9c71f572671d9d0ce9c70cd52bfa5538e3ee264e38aa29138e2ffe78e38fff9638e11be68e38f939238e162e70e38ae79438e173e60e3846b9038e3dde7f6385e497d8e11aa209ab7b1c55149ec715c33bb1c5ffcaec71fff33b1d198c8ec71f5f3db1c237cb6c70adf35b1c7c9c96c70b1739b1c56dca6c715cf31b1c5ebc86c70b9f3eb1c235cbac71eef36b1c5b7c9ac708d53ab1c33e4aac734ef32b1c24ac8ac708073cb1c261cb2c7178734b1c5ef492c70a6338b1c2f14a2c76e6330b1c5c5482c709893f31c2694bcc70a5112825b98e3ffe4e638b069d98e121a566384f19998e3bfa0a1ea331d298cf4c717ff2d31c2b54d4c71f550ef75298e2ffe7263845f9498e98c66263a2319098e134e7c6386179718e14be6c63b046877ba98c716473a31c595ca8c71f573231d8234ce85446386009e18e3ee258638aa29a18e974648638fc09c18e1082506386209818e16c2406384709fe8e2e125fa38f849be8e2d4e4fa38bd39de8e150257a38b0499e8e3f8e47a3bd109ee8e138a5ba385e29ae8e104a64a8a5d1c7dc4e7477da329d1c3424c7470b0921d1d82342fcd7da38aa29768e8fda6da38ff79368e2e9e75a38bf79568e2bde65a3859b9168e3e5e4aa2bcd1c5514b34717ff34d1c7ffc93470d2738d1c785ca34716b730d1c7b3c834715af3f51c767cbd47179f3751c317c9d471e5f3b51c2bbcad4717573351c757c8d4708533d51c2354b5470c293551c7bd495470cf918e25ca8e100252a38ba698a8e138642a38f489f28e3da65ca384e99b28e2ba64ca385299d28e3ca654a38aa99928e18a644a384999e28e2ae658a386059a28e141648a38b859c28e171650a385659828e196640a38b399fc8e10165f2386859bc8e2b964f2385d99dc8ea646572384f099c8e110247238b549ec8e3bd25b238eb49ac8e2f324b23844c9cc8e173a44bca991c5dc4c647174d2191c270cfa4749232e91db88cda470bf52691c7fd4ea4708952a91c7574ca471fcd2291c2bb4f2471d692c91c77a4d2470b1904ac5248e2e9a712384e19448e173a61238bce9048e10ba7e238aac9788e3a8a0c98b711c5dc49c47174d3b11c270cac475c233311c75a48c4741833d11c7f34b44716f93511c7514944709053911c7574a4471dad3111c2c8c84471f153e11d2ff410295c238bb89b08e2e9a4c2384e19d08e3bd2542385d69908e3f9a442385769e08e3ab25823a4e49a08e3df248238ea29c08edd060bf0a811c5dc4c047174d2011dfb0cff871e2f2fe1c5d3cdf87157727e1c5f84ef870a912be1c7b4ccf8709d323e1c574cf7870a532de1c794cd787155325e1c314ce787093329e1c55ccc787170b21e1c562cfb870b8b2ee1c2b2cdb870cd326e1c32cceb8716732ae1c33cccb870d0b22e1c752cf3870bb32ce1d9f74d387319524e1c595ce387680328e1cc4ecc387090520e1c2d7481857ec38bb897b0e2e9a6ec398e293b0ece8676c38bf095b0ed68666c384af91b0e19ee7ac38fab96b0e10c26ac3854892b0eb19272c3989d94b0ed08a62c38f6990b0e13a67cc384829730e16ba) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x754b86529552e154a654b85e39152e3b5e794b8f979652eb7da15e4b4a5c7dc49297154538a5c570ca2971df930a5c5fe48297080f3f25c2cbcbc9708cf3725c23e49c9708033b25c22e4ac971ec33325c2e6c8c97162b0f835e92e2a8a5a4b8bbc9a92e11f217f6a525c7dc4e49715452925c7d34c49769ed2125d4fb4f89716ad2e25d912cd89716252625c5f24e89750752a25d9b441911644b8fb89112e2a8a784b85a69612e3f76684bb5409212e1856704b84e29412e11d6604b8ef59012e19127f8b8fc685b22bf171fff37c5c254414e94f8b84009de2e2ee2578b8ba699e2e1386478bb3459ee2e14a65b8b8f699ae2e10664b8b8ad99ce2e14e6538b8ff998e2e1216438b8f889f62e10e25d8b84f09b62e2d124d8b8b289d62e12a2558b84409962e2f4a458b8b299e62e12a6598b8ba99a62e3ca6498b8aa99c62e3ea6518b8eb99862e2c16418b8b659fa2e10965e8b840a9ba2e3f9a4e8ba0c19da2e192a568b8576986b2cd1708012345c5d34f51709c32d45c314cd51715732545c282ce5170b8b2945c2b2cc51708152145decccf9171fcd2e45c2bb4d9171d692645dac2ce91708812a45c2784c9171f112245c7564f11709d32c45c574cd11717452445c5e14e1171e532845c554cc1170b232045c342cfe171d4b2f85c572cde170a332785c2eccee170b5d2b85c3434ce1717632385c21c4f61761c92d85ddecc19296b0b8b5492c2e2ca2730b8ef494c2e55760870b185c55148617174d3e85c5ffcba171fff3685c5d7c9a171f5f3a85c237caa170adf3285c5c9c8a171f273c85c345cb2170b173485c56dc921709cf3885c573ca21717af3085c767c82170b9f3f05c7bbcbc1741333705c21849c175b333b05decccac1716df3305c5e4c8c17440b3d05c7f34b41774f33505c7bb494171d693905c21d4a4170cf53105d6dcc84170a1f3e05c7814b81709513605c2434981708713a05c2624a8170c333205c794c1965440b8ba69e02e3d52580b8eae9a02e3b5a480bb0f99c02eefe6500b85299802e3da6400b8ad99ffce14e65ff38f889bfce3bd24ff38bcc82262efe708012bf9c5dc4cfe71fff23f9c314cf7e709332df9c282cd7e70bf125f9c2054e7e71de129f9c7c44c7e709d321f9c574cfbe71e532ef9c554cdbe70cd326f9c59ccebe70d0b2af9c262ccbe70bb322f9c2a64f3e70c952cf9c77a4d3e7090524f9c2c34e3e7156928f9de664110161f38400907ce2ee27ef38f0297bce15326ef3853993bce2ce676f38f3995bce12e666f3852991bce3ca67af38aa996bce3ea66af3862992bce141672f384e994bce15a662f3858590bce102a7cf38f88973ce192a6cf384f0933ce2d126fccba79c5514a9e7174d3279c7ffc89e71fcd3c79c33b4b1e71eed3479c2bb491e71d693879d6dcca1e71e053079dd9cc81e717793fb9c23e4bee7178f37b9c2c3c9ee70aa93bb9d8724aee750b333b9c56cc8ee709e13db9c24c494c95b738bb89adceeae64b738b549cdce3bd253738ad998dce1766437385299f5ce2aa65d7384999b5ce2ba64d73962382fc2eae708012ab9c5dc4cae7717322b9c294cf2e71ed32cb9c7c44d2e709e124b9c77844a0171738bb8945ce18a661738b69905ce12667e739120979ce17e26e7384f0939ce2c620920bb39c270cace71e053339d5ecc8ce709e13d39c7c44b4e71ed33539c274c94e715d33939c294ca4e71e533139c554c84e715733e39c282cb8e70acb3639c32cc98e70d0b3a39c752ca8e715cb3239c2ecc88e71d593c39c2564b0e708153439c77a490e761c93839c5d14a0e717853039c2c6480e70b233fd9c3434bf67176337d9c32549f6709893bd9c20d413f957b3840099ece138647b38ae19eece3ffe5bb3a8599aece19524bb385549cece2d5253b3858798ece110243b386299f6ce12a65db385299b6ce2aa64db384599d6ce3fe655b38485996ce2c1645b38b659e6ce102a59b3ba599a6ce9d6649b385319c6ce2bc651b38591986ce16ba41b386869face192a5eb384c49bace12a217a4a759c5514ed671f4d2b59c2ff4cd671f052359c7b0cf56717072d59c7c1cd5670c2b2559c58ace5671e7b2959c2e6cc5670b872159c5ab4f9671eb92e59c7d74d9670a512659db98c131174b38fa6952ce2d0e64b384c3912ce185678b38495962ce2e0e68b38abd922ce3d8670b38ffe85ab2a1671de93059c56cc81671db33f99c294cbe671e533799c314c9e670cb33b99c59ccae6722413399c2a648e6716511f3d5ecce7032174cad99c5dc4d6670b8b2599c7e2ce667084b2999c294cc66715532199c7d4cfa6708d32e99c7b4cda6708b32699c56ccea670a732a99c2cccca6717532299c7c44f26709e12c99c7784d26722412499c2fc4e26716a92899c7814c2676c030ef4504ce2a8a7e338ae1978ce3ffe6e33846b938ce94667633a3e9958ce144a66338492918ce13267a338ec9968ce69de6a33ae8c8298a946717713919c5d34a4671fff3119d878c84670af53e19c2c74b8670d1d3619c287c98671fcd3a19c2e2ca8671f8b3219c212c88670a533c19c554cb0671f533419c234c90671ed33819c2ccca06717533019d9f7480671f113fe9c2784bfa71de137e9c89049fa70bf13be9c5aa4afa71da533e9c7d44118147d38fb89ef4e2a8a5bd3b3299af4eeba64bd38b129cf4e3f9253d385e498f4e191243d384759f74e15d65dd386159b74e12564dd38bfd9ae82eba717712ae9c5d34cba71fff22e9d0b4cf3a716df2ce9c2c74d3a70d1d24e9c7f34e3a70b8b28e9c7e2cc3a7084b20e9c294cfda715532f69c7d4cdda71ed32769c56cceda70a732b69c2ccccda717532369d9f74f5a71f112d69c2784d5a71de12569c8904e5a70bf12969c5aa4c5a71e052d3250b4e2a8a7cd38ae19734e19f26cd38b619334e3d8674d39a779534e125664d385759134e2bd678d38f7d9634e100e68d384c39234e81a670d385319434ecea660d38fb195ec281a71f4d3fa9c570cbea70a1537a9c5c8c9ea70a3d3ba9c26f4aea7) (ReplayFast.packedGroup 6 0x725b8acf9496ef8b61e0eb12dc7dc484b776490ae15f16eaf365c5ba7ee9b16e3f2e4c5b866b9d16e148e545b8f2b9916e18ce445bbcb59e16e3aae585ba2b59a16e3dae485b85549c16e180a505b8b7e9816ee356405b8ae49fe6e11a25f9b8b9c9be6e13124f9b85799de6e2aa60ab2abcdc7724cf37081f23cdc31d48f717b9b8fb896e6e2b866b9bbecd92e6e111a739b8bc494e6e14c6639b8f5c90e6eba961686becdc7dc4bb370c8936cdc23ac9b370c2b3acdc21acab371d9b32cdc20c43d71459b8b839e66e3e0e599b86159a66e2c56499b84759c66e1476519b8b439866e16f6419b85c397faafd370c012f4dc7dc4dd371545274dc7d34ed3715c32b4dc26f4cd370bbd234dc2574f5370ae32d4dc5b64d5370bc5254dc2f64e5370a63294dda824c5371687214dc5e24f9370c2b2e4dc766cd9370afb264ddb174e9374deb2a4dc55b4c9371eb9224dc5794f1371f212c4dc2504d1370d41244dc783ce1370a27284dc7ddcc1370817204dc3014fe3708012f8dc5d34de370aa9278dc2a64ee370a732b8dc59ccce370a53238dc794cf6370c532d8dc76ccd6371de9258dc24a4e6371569298dc2abc1101631b860090c6e3ee27d1b8aa29746e3e9a6d1b8ae19346e142a751b84889546e3f76651b843d9146ef596791b86159646e2c56691b85d59246e11d6711b860d9446e1336611b8fcd9046e3fb67e1b851d9786e120e6e1b8b439386e3f0e761b85cd9586e16f6661b85c39186e182a7a1ba83a9686e138a6a1b85e29286e3bb2721baff59486e137a621bb1b59086e1a427c1b85089706e16926c1b84a09306e3f1a741b8b609506e1582641ba6229106e3d72781b8ab29606e3aca681b841c9206e2d5a701b85749406e18f2601b8fae9006e10867feb84498298abfd70c0137f5c7dc49fd71f4d3bf5c570cafd70a3d33f5c20f48fd70abd3df5c298cb7d716ad35f5db9ac97d7088d39f5c3224a7d71f8d31f5d37ac87d708ed3ef5c5b94bbd70c6536f5d8ee412a94deb86009d7ae3e9a55eb8b60939d2cbd7154522f5c570cf3d75aeb2cf5c7eecd3d7087b24f5c30ace3d7162b28f5c5a1cc3d70b8720f5d41d4fdd70bc52f75c7764ddd70bd92775debacedd70a3d2b75c2af4cdd70a632375d732c13c57aebb975826f2b5d70b4d3575c753495d7178d2e655cbae180252eb8fa698bae142a42eb8fdd9f3ae10f65cebbeb59b3ae18564ceb8b159d3ae2e1a54eb849d993ae3e7644eb8b7d9e3ae2dba58ebadec9a3ae2ada48eb8f909c3ae2aca50eb84a0983ae13aa40eb856082ad2fed71f712fb5c5514ded71f4d27b5c570ceed763c52bb5c5ab4ced70a6323b5daa04f6d71d872db5c2d34d6d71f2b25b5c5f24e6d7082929b5c7bac1911636b8aaa90dae3aca4b28beb5d35acbad71f8d36b5d55ac98894d6b92209d5aefc4a556b8ab2995ae2dca58caa2b5cf8bc14ad796b9f1785d5ab2d7080134b5c24cc92d70b3338b5c294ca2d7155330b5c7b4c82d709533f35c7c44bcd709e104405b9ae2b864e6b84de9d9ae13c65fb4ab35d13242e99666b8400919ae12a67a6b8fc5969ae11026a6bbd998ba9a94d70c013935c5514a4d71f4d3135c570c84d709113e35d0aacb8d74ecb3635c589498d709c53a35c2f14a8d708253235c776488d70bd93c35c2d34b0d71fbb3435c21ec90d70c7b3835c30aca0d7162b3035c24ac80d7166b3fd5c266cbf57090737d5c5a1c9f5709eb3bd5c5becaf570aab33d5d034c8f570a633dd5c7d8cb75709bd35d5c20f4975716ad39d5c280ca7570b6d31d5c20e487573e2f3ed5c9104bb5715e536d5c2d949b5716613ad5c5954ab57156532d5c33048b570ac13cd5c5e0cb3570c4934d5dfc14935709b125255c6ae2ee251ab9e5f986aebd5641ab85f89faae13922c46af55c24ccdd570b332755c294ced5715532b55c56cccd570a732355c7e2cf55761c92d55d060c10316aabac6496052955709333955d6054a5570a530f6958aaef6663018a155c5514f9574cab2e55c28f4d9574edd05de532ae2a8a74abb0558570aa9570c013255c551489571f4d3c55c570cb1574c2b3455d7f2c91570b293855c7ca4a157432b3055d9cac8157394f3f95c2d34be5708253795c7eec9e5717bd3b95c30acae571f63269a59cae3ee2472b8aa29ecae2b865b2b8b129acae2f924b2b84149ccae2f7a532b864498cae3ec656d0a195c7dc4fa5715452e95d5f2cda5715452695c570cea571fbb2a95c21ecca570c7b2295c30acf257162b2c95c24acd25716872495c5c6ce25708872895c298cc2571ec32095c2094fc571dc52f15c33e4dc5717792715c23e4ec5717bd2b15c8d34cc5708572315c7f5cf45717d72d15c2574d4570bd72515c3014e4570aa92915c5764c45708612115c2a64f85709692e15c59ccd857370330e4530ae2a8a742b851e950ae2f1a642b85de910ae3c9a782b8412960ae17b2682b843d920ae18f6702b8b15940ae1256602b8b7d900ae110e7fcba06987b0abf971f7137e5c55149f9745cb3be5dcf2caf970b4d33e5c30948f9717c93de5c20a4b7971ec335e5c3224979727510b835cf2e2a8a53cb8ae198f2e3f7643cb863d9f72e18565dcb84959b72e2d0e4dcb84439d72e14c655cb8f619972e104a63c4a2e5c5514f3971f4d2ce5c570cd3974ecb24e5c5894e3970b4d28e5c7eecc3970c2b20e5c5a1cfd970a632f65c7d8cdd9715fd3bd853b2e3e9a76cb85de95b2e2f7a66cbb1e291b2e12da7c0cbd65c5514b5971fbb3565c31ec95970c2b3965c24aca59716873165c221c859750753e65c20943d855ccb8b869b32e2a8a4ccb8ae19d32efda254cb85319932e2f9244cb8fc69b6a2f19729510ea65632e3f7668cba9a5821ea919708013865c7ffca1971ed33065c22cc819715b33fa5c2a2cbe971f1137a5c77a49e9709e13ba5c5aa4ae97088133a5c5d4c8e971f533da5c212cb6977b3335a5d7e2c9697098939a5c243414e9534b861598d2e2c56434b849d9f52e3e763862aea5c30ac3b356d4b86009352e3e9a))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x73878bef94e1e3e1e63878aec90e1e797e7d87bcc39761e19126d8785449361e3f1275878acc9561e3dee658786029161e155271aabcc3c7e34b30f15ef34c3c5d54d07949878ee49c61e81f651878fb89861e1912418785449fa1e3f125e878f869ba1e2b324e878f0f9da1e3dee568784ec99a1e130a7886a343c7dc4f50f46072d43dac1cd50f0ad72543c7724e50f40fb2943c3224c50f35cf2143c2a24f90f1f892e43c2124d90f1f0d2643c7a14e90f15992a43c787cc90f1ef72243c2764f10f68872c43c5d54fef568878bb89221e3d2270878f699421e2ba6608785299021e2aa67f07849997c1e2d666f07851993c1e17e277078f1895c1e3a9267078fd891c1e17627b0785f096c1e3faa55c8b583c7dc4960f15453983c2854a60f59073183c5fc4860f0ac93e83c7d24ba0f0c8d3683c34949a0f15713a83c5f44aa0f0bd13283c5a148a0f585d3c83c59a41331590786009a41e3ee2490784889c41e191251079ae79841e2f12410784a29f81e16e25e078ab89b81e16424e078ad89d81e2b1a56078b749981e2c2208d8a303c7dc4f40f15a12d03c2184d40f27eb056b5281e2a8a7207a4bd9481e3db26207af7d9081e2fbe7c078bbc9701ea80e6c078ad09301ecdf67407843082b5aa80f1f713203d03ec880f0c893c03cd73cb00f0a893403c7c34900f1e853803c787ca00f40073003cb1fc15ad40078ee49ffeed7f65ffb8f489bfee3e224ffb8baa9dfee2dc257fb84f099fee3bc247fb8af79efeea5525bfb85b285552d7f7080125fdc5dc4e7f71ed329fdc274cc7f70a5321fdc794cfbf70c532efdc24ccdbf716b326fdc222cebf70c8b2afdc2fc4cbf71de122fdc7524f3f716312cfdc2204d3f70a9f24fdc5b54e3f71da528fdc7544c3f71d8320fdc58d4fdf70b7d056157bee2a8a6efb852193beed5f676fb856b95bee16f22c7eb37dc7dc48df71d713d7dc2dc4b5f71f311a805abee3b924afbb9bd9cbee10c252fb8fb898beebef642fb8f879f3eee9f65cfb86449b3ee15124cfbad1d9476ae9f71f712a7dc5514c9f70ac9227dc7e34f1f70d252c7dc57bcd1f70b05247dc5d54e1f73937287dc7bdcc1f7091d3129503ee171a0a9ebfbddc6d42bdd5f7b8fb89bdee14724f7b841c9ddee8ef6577b864499dee3e1a4a7aa3bdc7dc4f6f70ac92dbdc7d24d6f70b8d25bdc5e0c2cf1737b8fb894dee2a8a637b8ebc90dee3e1e7d7b8430975ee797e6d7babad935eeeeb6757b8f0f955ee3e1a657b8644915ee3f1a797b8af7965ee2eaa697b8bf085a4292f71f7138bdc5514a2f71f8530bdc336482f7427b3f3dc3324bcf71d79373dc5de49cf70b793b3dc3224acf71f0f333dc5f7c8cf70ad73d3dc5764b4f71f0d353dc218494f71e1f393dd5d6ceeb5527b8fb8989eed0f61544a13dc7dc4f8f735cf2e3dc33243a996c7b8aa2931ee10ae747b86148e53aa8f71e650fe6591ee1766447bb9f09e1ee2aa6587b84e490912d0f717c938dd521ee3ffe707b856a85ebaa0f7092b05ad581ee2b86407b8b619feee3d865fbb8f419beee2b064fbbba599594aef7717712bddc314ccf77095323ddc294cf77715532dddc7b4cd7770b3325ddc2fc4e77709c929ddc2f842d2163bb8fff90eeef4c61eeebeddc2004bb77093336ddc2ccc9b770a533addc554cab771ed332ddc254c8b7716913cddc5784110159bb8bb89a6ee2bc249bb85f089f02e37708290644546ee11ba61bb854e85ef283771f713f5dc570cbd77080d375dc30343c994ebb8bb89daee171656bb8fc599aee14a646bb8aa99eaee3da65abb85999aaee3d224abb84e49caee2b920bf0a95dc7a44c5771ed3215dc274cf9770a532e5dc794cd9770a0b265dc2e2ce9770d0b2a5dc2054c977174d225dc7a44f17768452c5dc7b4cd17709d3245dc574ce1770a53285dc794cc1771553205dc314cfe770a0b2f9dc26ccde771e4b279dc2eccee7708192b9dcc064ce77311f239dd7d64f67708cd0bd456cee2a8a6b3bbe9d92cee104a733b9f1094ceec78a4b18b19dc337414c5433ba9b985dc2fa77735b2e9dc5514da771f4d269dc570cea773e212a9dd88ecca774ecb229dd52acf2774e3b2c9dc2f64d27708e3249dc7534e277178d289dc298cc2771687209dc30acfc770afb2f1dd00ecdc776c5d37d8538ee2a8a763b8ae1958ee9d96663baa55918ee17b27a3b847197f6ab4771f8b351dd52a4bbb54a3b84c49c8ee192a523b868285d72c4771545211dc7d34f87715c32e1dcf884d8774a6b261dd3b2ce87708e32a1dc2f64c8775fdb221dc7534f0775aeb2c1dc5e34d0770a63241dc5a1ce0770c2b281dc281cc0771603201dc25b4ffb70b6d2d4c57f6e2b866fdb8fdd93f6e10f677db861595f6e2c5667db8b4391f6e2df67bdba0698298ab7b7177135edc270c97b70d0d39edc7a24a7b70b2331edc5e14158943dba16d82002fbb74cdb30ed5776e2ee26ddb85f89376e13924cdabaedc5d34abb709c332edc7d0c8bb717433cedc33f4b3b71f7d34edc7f3493b7170305915c76ebfda09c2a8eddecccc3b756db20edc294cfdb71ed32f6dc56ccddb77f5b276dd59acedb71da9040c55b6e100266db8bb891b6e18a67adb849996b6e17e26adb8ef092b6e3e2272db8ae994b6e2aa662db85d990b6eacd67cdb840c9736e3fd26cdb8ed48d47a99b717713a6dc2e2ca9b71f8b326dc294c89b715533c6dc7b4cb1b70b3326b95a36e2eba0c94a46dc2864e1b715690b2c5436e140a60db84869036e11a20988bfadc5dc4beb71f1137add65ac9eb71de105f85dd6e3b9278d4abadc20ccceb7163323adc294cf6b70b532dadc314cd6b70b8b25adc5eccc555735b8aa294d6e3e9a635b9f1790d6e7c427d5b92209756e2b426d5bb2f59356ec636755b85a69556e3a9a655b8b069156e2f1a795b8ac69656e3f1a695bbf4d9256e107a715b8f1e9456e3f2a615b862a9056e2d5a7e5b8af29796e9bd66e5b84d29396e2ada765b86329596e2f7a665b8b6c9196e178a7a5b85ec9696e8b366a5b8f619296ef736) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16c2bd4bc7d34b52f0a15354bd659c952f0bbd394bc5ef4a52f1edd314bd945c852f0c2b3e4bc7aacb92f17eb364bc2c6c992f15db3a4bc2beca92f1707324bc7b0c892f096d28f35e25e180258978fa69a25e142a4897bd0b9c25e177a50978bde9825e3dba4097b28b9fc5e18565f17858d9bc5e11b64f178aed9dc5e15f657178b8399c5ec74e47178f619ec5e2d865b1784b69ac5e3fda4b178b6e9cc5e2d5a5317ba4298c5e12f6431785329f45e2c565d178ff29b45e2bca4d178f6d9d45e3e4255178f5a83392ca2f1f9b228bc27ec822d79178fa69645e103a69178ff69245e2fca71178b619445e2fb6611785958321a822f1f4d3f0bc5764bc2f4617370bc30749c2f1fed3b0bc29e4ac2f1e8f330bc5f84772d461785cc87cf2f42f1f4d2d0bc2854d42f17fb250bc7fece42f0807290bc301cc42f0c2b210bc58acf82f092b2e0bc2cacd82f1dbb260bc79ece82f09bb2a0bc2f6cc82f0887220bc29ecf02f0c8d2c0bc7b0cd02f16c3240bc7934e02f164d280bc260cc02f1eb5200bd08342d597fe7b93397f9ed1ce6fe784ce93f9e3ee277e78ae195f9eb9ce67e78ffc91f9e2dce7be7855196f9e119e6be78ba792f9e87ce73e7acb394f9e107a63e78eb296c1287cf0a153ef3c2ef4bbcf17bd36f3c20f49bcf7ee73af3c30acabcf1eab32f3c5fac8bcf0b1b3cf3c576cb3cf0afb34f3c5c1c93cf1ec338f3c5ff4a3cf080330f3c5b7483cf748529b05fb9e18025ee78fa69bb9e10564ee7849d9db9e3cf656e78b5699b9e3f4a46e78bfe9eb9e3d865ae78f839ab9e190e4ae78b159cb9e165652e78f9d98b9e2fb642e78ff29f39e91d615e4ae73c3004d9cf09112673dfc9ce9cf16812a73c7604c9cf17e72273c7f9cf1cf7e0d2c73da034aecd68e786009239e3ee270e784889439e2e1260e785409039e2b027f67861397d9e3f8e6f67bf0693d9ed01a776784ce95d9e2cc26e66b3b3c5ef48ecf63673db3d8f14b6cf1f6335b3c79ec96cf79670f615cd9e107a53678eb285552c6cf1f4d21b3c570cfacf0bbd2eb3c5ef4dacf0a3d26b3df034eacf096d2ab3c298ccacf1ec322b3c5a1cf2cf0c2b0b835659e3e9a69678bfd9259e100e716786159459e125661678f3d9059e110e7e678b569799e2ffa1ec2b733c7d349ccf1fe53b33c5f94accf1fa53333c75948ccf6e0d3d33c5ab4b4cf7c0d3533c922c3cf54a6784889869ae4cf0c012933c7dc4c4cf09112133c5754f8cf64672e33c5c24d8cf0a812633c5604e8cf16272a33d269c3f8d646786009119e3ee278678ae19619e142a686784889219eeb4e70678ffc9419e2dce606785519019e159e7fa78ba797e9e133a6fa7b65393e9e2aca77a78ac695e9ec74e67a7861591e9e17567ba78fed96e9e14766ba7aed392e9e182a73a7b06894e9e11420a10b1d3c2854874f1ebb3ed3c7eec814d5da7849d9b69e19764da78f6a82ed2eb4f0c012ad3c2444cb4f7f2722d3c5a04f34f1d812cd3c5f9cd34f0c1724d3c2674e34f7e0d28d3da034c34f156520d3c59842fc97ea78fa697a9e83766ea784ce93a9e3f7676a7863d95a9e14f666a7861591a9e12567aa7859596a9e3cf66aa7844392a9e180e72a78f6194a9e2d8662a785de90a9e2f7a7ca784b69729e3fda16acb653c2854994f1e3d3a53c2ef4a94f2cbf3253c3364894f1ffb3c53c301cb14f5b053453c2954914f162b3853c2caca14f09bb3053c29ec814f0c8d0f265fc9ea4f65f2784759bc9e18564f278bfd9dc9e2e0e572784ce99c9e2b86472785de9ec9e3d865b278b619ac9e3c26672aa593c5f9ca4f57327847594c9e15d663278f7590c9e18567d2784959749e3e566d278bfd9349e2af675278ec39549e177a6527b51385ef28a4f08eb3c93c2bacb24f1eeb3493c30ac924f092b3893c7caca24f17fb3093c55ec824f1d8737135f89e2bb25e27bb7287ec2dc4f1f4d2713c570cec4f51bb2b13c5ab4cc4f099d2313c2ef4f44f17bd2d13c7f74c6756a278fa69289e2b8672278b1e9489e187a6227b6e28298a844f090d3e13c7d4413115c278fb79b09e3aea16aea613c5ffcc78d74278b7a858faa84f0d2f3213c23d43e9d44278bb89e09e18a6582784a99a09e14a648278aa99c09e11665027859992f1ac04f082b2013c78acff8f172b2fe3c30acdf8f092b27e3c7cacef8f17fb2be3c261ccf8f1d7b283a51f1e2dea7bc78aba8567ab78f080135e3df2142ee14bc7b6a382fc2e78f17ff29e3c5bd4187d63c7861f90f1e3aea169ebee3c5ffcbb8f1fff36e3c57cc9b8f17cb3ae3c7a4c4c3d55c7851f9971e3aea1e9ea2e3c7f6cf38f0a3b2ce3c30542aa969c7a55d85dc2938f1f4d38e3c570ca38f1f2d30e3c22b4838f1d9d3f63c3174bd8f0a5d3763c59749d8f1e5d3b63c7e8cad8f08633363c329c8d8f16a73d63c7c5cb58f0c973563c76dc958f0bcf3963c21bca58f179f3163c777c858f0c2d3e63c24b4b98f08a33663c7a8c998f35d13a63cd7c4a98f17fb3263c7fec898f08073c63c301cb18f0c2b3463c58ac918f092b3863c2caca18f082b3063c2eac818f166b3fa3c23acbe8f0c1b37a3c326c9e8f099b3ba3c7e6cae8f1e5b33a3c28ec8e8f09073da3c26acb68f1feb35a3c5c6c968f165b39a3c26eca68f0b6b31a3c221c868f175b3ea3d49ecba8f76472b235b51e121a4d4784a882622ea8f60d1054f5551e100265478bb89151e3da679478ae99651e14a669478aa99251e18a6714784999451e1466614785f89051e3f627e4784389791e2c626e478ea8822029c8f095104385d91e2aea0a9eab23c5514cc8f0b4d2323c7534f48f160d2d23c2a34d48f4a072523c213ce48f46872923c7714c48f67872123d03ecf88f1f712e23c3224d88f1f892623c5664e88f1ef72a23c2764c88f74072223c5514f08f0cf92c23c7de4d08f17df2423c7c3ce08f0aa92823d9f74c08f09692023c314cff0f17532fc3c294cdf0f1f5327c3c56ccef0f084b2bc3deccc17d167878fb891e1e2a8a7b87a4c396e1e15ae6b87867c92e1e3ef2) (ReplayFast.packedGroup 6 0x4f0f85959dc3e180e6076ab87de7dcce1f1fb12387dd43c10e17b0f8ae196c3e3f766b0f8bfd92c3e3a9a730f85a694c3e177a630f858990c3e171a7ed0be87c5d34ba1f17a53687c31b49a1f1fad049c5d43ea01e550f851c9943e2fc2450fa8879e43e2da2590f85e99a43e3ca6490f84e99c43e3db21690a887c2004c21f174d2087c5ffcfc1f1fff2f07c2804dc1f17412707d303cec1f08912b07c274ccc1f1e532307c342cf41f098b2d07c792cd41f1ed92507c2c34e41f0a952907c5d74c41f09ad1c9b5083e3ffe7c0f86859703e13166c0f858685c52981f08013a07c2764a81f1e913207c7b4c881f09d33c07c294cb01f1e533407cb004901f16733807c2d043e31500f84009803e2e9a400f8ffb9ffde2aa25ff7aafb9bfde14a64ff784799dfde8bee57f78af099fde110247f78b299efde2ea65bf78f299afde3ea64bf78fe99cfde3de653f7842598fdefbee43f7b6fb87f32fbef0afd2efbc56a412716df78598937de110675f78bb482ee2abef2c0132fbc57848bef15d9343a5e7de146659f78aa99a7de2ba649f78aec87a42e3ef0839063c547de2bb261f78f48907de3da67ef78ae997bde14a66ef78aa993bde2ae676f7851995bde100266f78fd891bde10e27af78ea896bde58026af78af092bde14421658b97bc55d4199d52f7857598bdee64e42f784959f3de2af63e20ae7bc570cd9ef487b267bc2674e9ef15e52a7bc576cc9ef0bdb227bc30acf1ef092b2c7bc5a1cd1ef0c7b247bc201ce1ef3b21287bc7534c1ef0b4d207bc5ef4feef084d169f57dde16aa6f778baa93dde133a6d4abbbbc7944aeef098933bbc32cc8eef1e533dbbc274cb6ef0c3335bbc224496ef0bb139bbc5b84a6ef0a310b6458dde19aa4377b4f685ef2faef0bf12ebbc78c417616d778aa2935de2b8675778b83955de110e65778615915de125679778b43965de16b62a68b4bbc551492ef15c538bbc5f14a2ef0c2530bbc5f2482ef08293f3bd19dcbcef0bc7373bc779c9cef1d4f3b3bc76bcacef5c27333bd21ecfe4d4677856a9f8daf4ef15fd0531569de2dde4b26b53bc26ac94ef171b313b5c9de2bc25277849882482c4ef0c01213bc2854f8ef09112e3bc5664d8ef1e99263bc570419c174778fa6951de2b866477850a911de2d5a78778f3d961de18566877857d921de2e0e70778b6e941de3ec61ec2b03bc7d3480ef15c33fdbc2ef4bf6f17bd37dbc7f749f6f1fed3bdbc3374af6f16c333dbd159c14c547b78ae19eede142a5bb786519aede55e641baa5dbd49ece76f08eb29dbc30acc76f17fb21dbc5c1cce4d7db78fa6976de18f66db7853d936de125675b78595956de110e65b786039acda8b6f5eb73cdbc2854b36f091134dbd46ec936f08dd38dbc7feca36f162b30dbc26ac836f171b3f5bc33842b315eb7a8dd9bade11ba4eb78fd49dade3ff656b7977787a62cd6f0c01235bc2394f56f0bb52d5bc228412a96ab78fa692ade2b8672b7850a94adee16e62b78bfd90ade3ff67cb78403972deb2ce6cb78615932de2c5674b78495952de3cf664b78b43912de137678b78443962de2d5a68b78f61922de2bfa6ff4b85bd9d9c2b8550b78fa6982de3f7640b7863d9fcde14f65f3786159bcde12564f3785959dcde3cf65737844399cde180e4737b99b9ecde2d5a5b37854e9acde3d864b3784b685ef2e66f1f1d299bc20f417796337860090cde3e9a7d37850a974de12226d37841e934de177a75378bfd954de1856653785d5914de193679378fed964de14766937860a924de3aaa71378f2a944de154261378b0e904de3eb20a10bf1bc3004bc6f1f71371bd1f1c9c6f7ea73b1bc2674ac6f79d7331bc5c248c6f0a813d1bc5604b46f4a37351bc5a54ffcd4a378fa69c8de12225237a21b988de105a4237b62b9f0de177a5c378ff69b0def22e4c378b619d0de190e54378595990de2d561660a21bc7d34f06f09112c1bd1f5cd06f1707241bc221ce06f0c87281bc30acc06f092b201bc2cacffaf1e7b2febc201cdfaf16ab27ebc5f6cefaf16ad2bebc5ef4cfaf156d2f2a51f5e3e9a7bd78ae196f5e3d866bd78b6192f5ec7ae73d785de94f5e81ae17bcb1ebc7d3487af17fb3eebc201cbbaf596736ebc30ac9baf092b3aebc5b6cabaf1e7b32ebc2f6c8baf4cd70b565e75e180259d78fb89a75e3e9a49d7bff39c75e2d2a51d78baa9875ecf2e41d78bc89fb5e3f225ed786289bb5e1a124ed78b409db5e3b0256d7acab99b5ef1ae46d78bfd9eb5e100e5ad7acb39ab5e18564ad784959cb5e2db652d78f3d98b5e17b642d784439f35e2d5a5cd78f619b35e2d864cd785b69d35e2bfa54d78af29935ef42e44d78b4183392f1af1f4d2c6bc570cd1af0bbd246bc5ef4e1af6f57286bc7b0cc1af16c3206bc25b4feaf1f632fabc784ce8196f578fa693d5e2b867757850a95d5e2e0e67578f8391d5e110e7b57861596d5e2c566b57849592d5e3cf6735784fd94d5e2d0e63578f9d90d5e13767d57863d9755e2d5a6d57b5139355e3eba755784b69555e2ada65578f9e9155e156a795785899029ab2af1f4d34abc20b492af6c5738abc2ef4a2af17bd30abc7f7482af081d3f2bc7fb4bcaf16c3372bc5c1c9caf1f073b2bc221cacaf0c2b332bc58ac8caf092b3d2bc32ecb4af1dbb352bc79ec94af1687392bc5beca4af0c7b312bc5ed484af6e273e2bc5934b8af6c5d0f265b15e3e9a4c578ae19d15e142a54578bfd9915e3ff6445784039e15e185658578b159a15e125648578b439c15e19b6505785ed9815e110e40578f619fe5e2d865f9785419be5e143a4f9785319de5e2bca57978efe82992cf2f1f7123cbc7d34f72f15c32dcbdfc9cd72f17f925cbc7fe4e72f0aa329cbc568cc72f789721cbdea5cfb2f6e972ecbc5fecdb2f080726cbc301ceb2f0c2b2acbc24accb2f0b2b22cbc76ecf32f0bdb2ccbc221cd32f0a7b24cbc7b0ce32f16c328cbc2874c32f098320cbc5794fd2f164d2f4bc34d43c996e978fa693a5e177a76978f6e95a5e3fda6697b28b91a5ef2ce)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8013e0fc7b24b83f527b360fc23ac983f0aeb3a0fc7baca83f1e91320fc30ac883f092b3c0fc7cacb03f1ed3340fc274c903f1707380fc55eca03f1d87300fc294c803f1e533ff7c314cbfdf0cd337f7c22049fdf7def3bf7c2474afdf3e37295d59fbe2ab647ef85ad9efbe18565bef84959afbe3cf64bef8b439cfbe110e7deea9f7c5a54c7df7a6321f7d8234117d7def8fa6977be2b866def8bff937be3d8675ef8b61957be93de65ef8531917be150679ef8b56967bec6de69ef8ffe987ba93df17ff38f7c77f4a3df0bfd30f7c247c83df088f3f77c7694bddf0cd13777c26a411814eefaa5785a7aeddf17ff2b77c7ffccddf6c132377c237cf5df15452d77c7ffcd5df08532577c5e4c2dbd72ef840187b0aa5df0bf13177c5944110142ef8bb89f3be3be25cef852b9b3be3b92482ea677c21843cad74ef85b4953be13520880b277c7dc489df0a153c77c7534b1df0b4d3477c7d2491df0c8d3877c5f442ae150ef8600983be1a4240ef8450875c2fedf73e12fb7c2f84c8f56f6fb42293dbe2b927b6ebbb7c3004aedf157133b7c2dc48edf0b210ad85edbe82de5b6f85f09adbeaa4a59baa5b7c2b54e6df34ef29b7c24ace25d636f8fa690dbe2af64166beb7c3244badf0cc504485b5be16e24d6f84589d5be156226feaab7c5c2ccadf158b3957515bed38e1e90bcb7c314cb2df095334b7c294c92df155338b7c7b4ca2df0b3330b7da71c1521416fbd379f9bed38e5e6f84999b9be16664e6f85299d9be2aa6566f8f69999be12a6466fb3ee83242f4df0a912d37da114d4df1ed32537c953ccfb9726f8f0287c62a4df0b8b3137c7e2c84df084b3e37c294cb8df15533637c7d4c98df1ed33a37c2ccca8df17533237da71c88df67dd0f485e1be1002586f8ba69a1be2e4a486f8f929c1be114a506f8ebb981be13b2406fbad79febe13925fafb4e39bebe1a664faf8f299debe3e1657af8ec59cabacf5f1f7123d7c570cf75f0ad52dd7cf884d75f329925d7d4bdce75f1d4d29d7c2d34c75f157b21d7c7634fb5f0b8d2ed7c24acdb5f0c8926d7c261cddc175af8548956be3da665af84e9916be14a679af8f29966be2e1669af8ac5926be159671af8685946be995e72aeb0d7c5634835f1e3d3f57c3354bd5f3fbf3a175babe120a4eaf85ae83262ed5f1e05211355abe2ee266afa65791abe2e2a7aaf848682fc2b55f174d3557da114955f16a939925cabe138652af8fff98abe2b2a42af8eca9f2be1026098cae57c7574d95f361f044c532be17c228a0ba57c2b54b99d54af8fa6992be2b8644af8b619e2be3d8658af84c19a2be2d0648afbd3b85ab2e15f08b12857c2e34176960af8fba902be2aea081ebf97c5dc4be5f0c533797c254c9e5f0a533b97c554cae5f08333397c2ccc8e5f08713d97c794417e15b2f8f7a8299ad65f15750f8f52cbe2b86732f840394cbe130e632f85de90cbe2f7a7d2f8b1e98ceaba5f174d3697c7ffc9a5f175f3a97c337c3f99552f8ac282fc2ca5f08e30531514be3e9a792f8abd964be110e692f8b56924be130616c2b897d48bc2a89512f8400984be2e9a412f86299f8be17165e2f84409b8be174a1fcca717c7ffcec5f15b72b17c2b54729d662f8fff918be3b5e7a2f85cf968be16be6a2f856a9fa9a945f0bc73917d73dc3edd522f863d988be3a9a422f85a69f0be76425c2f852291d3ad85f155d2617c34341529742f8f1e950be19aa1e54b217c584c1645442f8615832eaf05f09c32c17c7c54d05f15630b8a520be2ee2702f8aa2940be1386602f8bff900be3ffe7fcf857c97f3e2df26fcf8f7c93f3e13f277cf8afc95f3e2d8e67cf857391f3e106e7bcf851b96f3e3c9e6bcf84a792f3e2d9e73cf84e794f3e3b9e63cf85e790f3e105e7dcf85179773e2c5e6dcf84789373e15e275cf84119573e3c4665cf84299173e8a9e79cf852b9673e185269cf856a9c73a939f095d0f8a5c73e2a8a51cfb7679873e104a41cfa6279fb3e2eaa5ecf909782d3add9f40cf2767d5b3ced9f0b75066755b3e2a8a66cfb16791b3e3ef27acf8ffb96b3e2bb26acf9e5f92b3e4a7e72cf85a794b3e2eaa1e90b167c7dc4859f5ccf3e67dcd3c69dd5ccf8fb89b33e2b864ccf9a779d33e653254cf9f109933e6c8a44cf84959e33e169a58cf8ea69a33e3e9248cf85759c33e130e50cf93679833e3e262a40a067c5514fe9f0d2f2fa7c33e4de9f09f527a7d353cee9f0b4f2ba7c5d54ce9f15d933c751d3e6a127b4f842689b3ab69f1f7135a7cd3bc969f099d39a7cca64a69f092b31a7c2d34869f1d4d3ea7cec84ba9f0ac936a7c21346a114d4fb4f69d53ee66e554fb85b9953e153a24c0a2a7c76c4f29f784f2ca7c2d3cd29f0cd524a7dcbdc8c9d714f84199453e2c66614f85299053e16a67e4f86299793e17166e4f8bd99393ef66643dabb27c3374ac9f16ad3327c93bc2f79464f8aa29e93ea7da5a4fadf69a93ed3da4a4fb6279c93e2c4a524fa93d9893ecda25074a127d4fb4f89f5bed2e27da7b4d89f3d412d9d5313e2a8a744f8b6c9513e17b2644f84bb9113ee5466844bc27c5d54b09f638f3427c5764809d484f8ea69c13e169a504f85c69813e3b1a7ed0a027d9e3cff1f1e912fc7c774cdf1f0b5327c7c5fccef1f0ac52bc7c790c726d678f8bff91e3e3ffe7b8f8f4896e3e3ba66b8f85a992e3e2fe6738f8fe594e3e3d260ac4b1c7d47dc871f1f4f3ec7c5514bb1f658f36c7c5b649b1f0bd93ac7c25dcab1f72a31c9b5963e1002458f8aa29e63eae1e598f86979a63ea84e498fb4bb9c63ec91e518f85009863ecd1e418f847c9fa3e3fee5e8f8aec9ba3e13524e8f8aa89da3e3d22568f93a1878e2cd1f15452347c2b54f51f099d2d47de7dcd51f08712547c5544e51f4c0f2947c7fdcc51f09772147c200cf91f0b052e47dfc3cd91f1ec32647c7534e91f0b4d2a47c5c34daed648fbf139123ed11e788f85299623e2bb27dc6b447c2004911f15733847cb004a11f15e13047c2884811f1ed90b2c5fc3e14f65f0fbedb9bc3e6be2) (ReplayFast.packedGroup 6 0x1f9b23ffc7f6cf7ff0a3b2dffc79ecd7ff090725ffc5a1ce7ff1f8729ffc5c6cc7ff0b7b21ffc3224fbff1e192effc20e4dbff0c1526ffc298cebff0c4d2affc7554cbff089322ffc7954f3ff5c752cffc7f84d3ff0b4924ffc5594e3ff16ad28ffc2504c3ff08dd20ffc7ea4fdff0c652f7fc2664ddff08ed277fc3304edff49d92b7fc2ba4cdff08c33bd451bfe18027aff8fb896bfe2e9a6aff8fa692bfe2b8672ff8fff94bfe142a62ffac6490bfe9d767cff846a973fefc1a6cffb013933fee2fe74ff85de953fe2ff664ff8ffd913fe185678ff8b15963fe11d668ff8f0d923fe3fb670ff851d943fe3cf660ff8b43903fe3f0e7f7f8b8d97dfe16f66f7f864493dfe3c32777f860a95dfe14c6677f862691dfe3aaa7b7f844996dfeb8ea6b7f8ff092dfe2d5a737f84a094dfe3d5a637f846e90dfe1a827d7f8fd4975fe18ca6d7f8fe6935feb4fe757f84cc955fe11da657f8674915fe1982797fa4ec965fe1186697f8ff4925fef66616deb8bfc570ca2ff0a3d30bfdf03482ff0a633f3fc2374bcff6bdf0b435b9fed0fe4e7fac649d9fe9d76567fb53f999fe11aa467fbf069e9fec04e55bead3fde27c44816a7fa6f6929fefa7e727f8ba6949fe3d5a627f8fe6909fea47e7c7f8615971fe3c366c7f8f0c931fef0fe747f8f4c951fe2e36647f8b15911fe3ff6623ebc3fc32a4b0ff1d690ef45a1fe3ee2487f8fa69c1fe2b86507f85aa981fefc1a407fb0139fefeab7e5fbf851e9befe8fbe4fbf846e9defe2f7a57bf8bfd99efe3ff647bf86159eefe2c565bbf8f0d9aefe2d0e4bbf84d59cefe2e3653bf85c398efe3c3243bf85319f6fe3d325dbfb13b9b6fe2b324dbf8bb69d6fe3f1209e2aadfc3004cb7f1f4d22dfc570cf37f0a152cdfc2ef4d37f17fb24dfc7fece37f0c0728dfc30acc37f162b20dfc2cacfd7f1e1b2f5fc7f6cdd7f0a3b275fc76eced7f1e7b2b5fc7deccd7f1687235fc5c6cf57f0cdb2d5fc5d6cd57f1e19255fc3054e57f78bf295fc3374c57f08dd215fc298cf97f16ad2e5fd71d4d97f0913265fc7594e97f73672a5fc7874c97f0c4d225fc3284b49178bf8600962fe3ee268bf8aa2922fe3e9a70bf8ae1942fe142a60bfb53b902fe3d327f3f8acc97cfe2fe26f3f8ae093cfe2b12773f84a095cfe1a4a673f85b291cfeb60a7b3f8f2a96cfe2aaa6b3f8f8992cfe149a733f869094cfe12ea633f85f290cfe3eda0a64be9fc23548fbd5d3f8bb89b4fe2e9a4d3f84e19d4fe2fc2553f8f48994fe3da6453f84e99e4fe14a6593f8f299a4fe1266493f8fd99c4fe2ae6513f8565984fe1a16413f850c9f8fe2ab25e3f84ac9b8fe170a4e3f8bc29d8fe3ad2563f8ab4998fe7c6e463f85f89e8fe16465a3f8fe69a8fea25e4a3f86869c8fe135a0a94a91fc5fecc47f08d50bde508fe3ee27c3f8aa2970fe17926c3f8fe483222987f1e193a1fc2a24c4ed543f85299837ac87f17e1221fc7a44f07f1ed32c1fc274cd07f1dd3241fc294ce07f1e53281fc2d4cc07f1fb3201fc55ccffbf0acb2fefc342cdfbf17f327efc7f2cefbf0a192befda77ccfbf71db39ef51f7e3e9a7bdf841e96f7eec9e7c0cb5efcbc6c2f794bdfb8ed82b12e7bf09c329efc5ffcc7bf1fff21efc2614fbbf69df2eefc5564dbbf165926efc778cebbf1e932aefc798ccbbf096322efc7774f3bf08e92cefd44bc152969df84e19277e130a71df8aac9477e158a61df8b2c9077e17ba7edf8eee97b7e11d26edf859193b7ea25e76df85b195b7e3ac60a94b36fc2bf43f9946dfa5979eb7e881a6adead6fc5594113d6adf8fa692b7e177a72df8bde94b7e11ba62df861e85ab285bf6b2f20dd5f37e2e9a5cdf84e19b37e3e064cdf84419d37e164654df8bbe87f32c9bf1771226fc7ffcf1bf08332c6fc242cd1bf1e8b246fc21c4e1bf0895286fc5a24161960df8ba69037e2da67f5f85c597d7ea8f60920b7afc2d0413114f5f84389dd7e2d121714abafdccdc2d59675f846e85ab28ebf15453dafc30a48ced5b5f8ba69ad7e3b5a4b5f863682062e6bf154529afc5ffcc6bf1fff21afc7f7cfabf083f2eafc7a9cdabf09a726afc2a5ceabf16972aafc21dccabf082f22afc30bcf2bf166f2cafc79bcd2bf0c5f24afc297ce2bf1edf28afc277cc2bf08df20afc30fcfcbf685f2f2fc33e4dcbf08f9272fc5b5cecbf088f2b2fc7724ccbf15d9232fc2004f4bf1fff2d2fc7a44d4bf1ed3252fc274ce4bf15d3292fc294cc4bf1e53212fc554cf8bf0c532e2fc334cd8bf0a33262fc5a2ce8bf08812a2fc5544c8bf09a9222fc21c4f0bf08c12c2fc769414e9685fbe4f9217e2db2705fa75d9417e984e405eb02fde27c1101405f8bff9fe7edf3e5f9fa9f7877badf3f7f6f27cfc2004ef3f174d2bcfde27ccf3f17e123cfc2204f73f7d6f2dcfc7b4cd73f09d325cfc774ce73f4a1f29cfc294cc73f1e5321cfc2d4cfb3f09332ecfc7eccdb3f157326cfc302ceb3f0a0b2acfc5c2ccb3f0acb22cfc32ccf33f16732ccfc202cd33f0d0b24cfc572ce33f17f328cfda71cc33f6e2320cfc2864fd3f713d2f4fc7514dd3f1745274fc2e14ed3f21012b4fd6f6ccd3f0989234fc2d04f53f17412d4fc77a4d53f0a95254fc75a4e53f09ad0fe654a7e3e9a629fa29790a7e105a636ebe4fc2004b93f1ed9364fd6324993f4ebb3a4fde27ca93f0881324fd309c893f421f304f5e27e18a6589f84a99a27e14a6489f8aa99c27e3da6509f8599915bac13f1545204fc5ffcfe3f6a1f2f8fd287cde3f53ef278fc77bcee3f17e12b8fdf5bcce3f1ed3238fc274cf63f1dd32d8fc294cd63f1e53258fc2d4ce63f0933298fc7eccc63f1573218fc302cfa3f0a0b2e8fc5c2cda3f0acb268fc334cea3f0cb32a8fc59ccca3f080b228fc342cf23f15cb2c8fc5fccd23f69c7248fd9fbce23f6e23288fc27dcc23f0a19208fdc4f4fc3f1e852f0fc7514dc3f1745270fc2e14ec3f0d252b0fc8404cc3f0b05230fd6f6cf43f088f2d0fc5d4413116a1f848e9287e2e9a721f8ff49487e1032621f8eb4880da843f)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb2b61e0c58ed07830bbb7ee0c23ed7b83157b6ee0c30ed3b830c1576e0c7dc55b83174d66e0c7d351b831fff7ae0ce4dd6b831d696ae0c25a52b839cc172e0c7bbd4b831fcd62e0c5e3d0b830b557ce0c7ab5738316ad6ce0df03533833e2174e0dcd9d53831d6564e0c787513831e5578e0c2e0d63830cc90526747063fd291c185d9b87062aa6a1c18ae987c4383831e1b40e0c246dfd830d1b5f60c30adbd83092b4f60c2caddd8317fb5760c55ed9d831587283a63b061002f6c18ba6adb062c26d6c18bcaa5b063bdae6c18b10825934d83174d6360c26b50d830bad044c7eb0618ea75dadd60c7c0db5831d854d60c2ee5d58309435560c2b15958316390bec62b061326f2c18ec98298b65831e05056274b063ffe92c1ec6082bdbc5830c8304a168b063d22c2c1bfb7a0b063da6fcc1840caf30614a6dcc18629be30339833e373bc27b306d38eacc18499b330616668cc18529bd3062aa6b4c18ad9b530612a694c18fc5a9303c9837cdf0fa1693063fd2c4c1a50fa13062ad22240fc60c200571832a490ba676307610298c18400ba3062a8aa8c18fffb2307ab0288c1cea0bc3061716b0c18bc5b43063f1690c18425b8306b476a0c1a75db030614a680c18f29bfd062aa6bf418fa9b7d062b929f418baabbd063da6af418459b3d062b668f418af9bdd063ae6b7418439b5d062d9697418ba9b9d063e22a7418f77b1d061432874184f0bed06c04ebb418440b6d07c6829b4184b4bad0614b2ab418bc7b2d062ef28b418ebcbcd062dbeb3418587b4d06e3b69341850282b13c683080151a0c77a58683844141a0c2d05fa831d455ea0c5d15ba835bdb04c4675062a8aed418fffab5079282cd41d2a0a35063fd2f541bd99ad5078082d5418b6fa55063b92e541867c8235b4a831fff62a0c56cd0a8358c97ca0c294d728317556ca0c24cd32831eef74a0da71d528360276d2072506100289418aa2bc5063ffeb1418ab4b45063ad2914184b4b8506ba5ea1418bc7b05062ef2814185bcbf9063af2be418b6fb790611ae9e418587bb906f666ae41857eb39062b528e41840cbd9062b66b6418ed9b590614a696418f29b990618a6a6418bb9b190619e686418440be9063fb2ba418aa882ce3b48317714d20c5515d48309c35520c7ffd9483c0414520c7fa5e48315b35920c76cda4830a534920c794dc4830c535120c24cd84831fb34120c55cdf8830acb5e20c32cdb8830a194e20e1105d8830b855620c5e15988309854620c2fc5e8830b235a20c5e3da88388814a20c2de5c8831d795220c235d88831e510587611061002f8418600ae106142ad8418b2ca61063cb2e8418b70aa10613c2c8418f6ea21061102f04185deac1061a82d0418bfda41061282e0418615a810616ca45c6e020c55150083174d7fc0c7ffd7f037b336fc0c5b7d3f030cf977c0c23e55f03177967c0c235d1f030b0f7bc0c5e3d6f0309856bc0fce052f031de973c0c76cd4f03433b63c0c794d0f031e517dc0c281577030cb36dc0c33cd37031d4b75c0e22055703173965c0db51d170315ad0f7e7ce061002b3818ba6b4e06175a938184d4b8e063f9aa3818576b0e062dda8381fac0bf6061102bd818b29b760612a69d818f29bb6062aa6ad818eb9b360610e68d81850c87963eb0309315ac0c278467a9d5818400a56062a8ae5818fffa960616aac581846aa16069d76f9818f77ae606feded981fd40a66063d22e9818f69aa60613a6c9818529a26063ca6f1818629ac6062da6d1818685a4607a502e181e740a8606f666c1819e5fa06061032fe818587afa063af2de818bc7a7a0616d2ee818bb4aba066dde0880e740c55151d031fff7b40c5b7d6d030cf96b40c23e52d0317797340c235d4d030b0f6340c5e3d0d030b69232f7ea062a8aba818fffb6a062b929a818ee4baa06ef76aa81846bb2a063ef28a81867cbca06161eb281b15585b7ba50315454940c5d35c5031fff5140c7fa585031de94140deccdf9030bad5e40c5b7db9031fcd4e40c33e5d90308f95640c5de59903e8814640c235de9030b0f5a40c5e3da90309a94a40dc9dc4481e48185b2a920610221554e240c7ffd090308757c40c2bd5710361e36c40c287d31037b333aed7a2062e9aa8818f76b220617da1fe8c440c3435e1030d0504c46c2063ffed08185cca42074802e0818f77a82062eaac0818bf0a02069d76ff01cf80afc07de02df018f6e974fb3e032a3f34e37bc061386af018f48b3c063da68f0184e9bdc063ba6b7018529b5c063ca6970185a9b9c061266a7018b59b1c063f6687018ab9bec062ee6bb018565b6c0619669b018679bac061016ab018685b2c062b968b018bf9bcc061432b301d180b4c06164693018bc2b8c0617ba1558d180c551586031fff4180e1805fa030b0f5e80c2c15ba0317714e80c270dda03e5015680c75159a030b634680c758dea030d055a80c5965aa0315594a80e080417e1e50184e1a9407fc02c501cc80a1406170af9018562ae4062cb2d901e10085563320308017480c5dc552030bf16480c3435120309897880c2a55620317416880d69fd2203c1017080c5d8d42031745386d704062e9a81018fd69320bfc0317715f00c270dbc03095d4f00c798ddc0315bd5700c2b159c0317fb4700c7fedec030b855b00c30adac03162b4b00c2fc5cc031e1b5300c26ad8c03171b261f618062ee2fa018ba6ae8062c0ada01f900a680617e2ea01e600aa8062abaca018fe6a28063bba5d3ef900c270d64030b856900c2b15240316597100c556544031e636100c258d04031ddd7e00c2005780308956e00c2a5538031e957600d44bd58030a210ea4730061a1a8c01a86dbd006c87eb40184c4b5006152a94018fecb90062ea27d0ed200c300588031f714200c5515f0031f4d5c00c570db0030a154c00db9fdd00316c55400c221590030b054400c3215e00346ff5800c2d55a003717f4800c2ef5c0037e0d5000d809d800317fb4000c7fecffff0c2b2fffc58acdfff08eb27ffc306cefff1e1b2bffc266ccfff) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb857cf0c5e1573c30bf16cf0c2c8d33c30d0d74f0c2d7553c3176364f0e220513c30a9978f0c325563c30b41608074786125691e18575949ebc3c3174d50f0e4b8583c31fcd40f0c5d35fdc396e15f70c75a5bdc33adf4f70c2bb43ab1eee18aa2abb862ffecee18bbca3b8611f2f6e18627adb86111ed6e184b4987232dc3174d7370c75a54dc316a96370c75650dc30aed0bf47eb862b86bae18b61b6b863d869ae18489994bbd5c31f4d5570d42dd95c370b74570daadde5c3082d362b6cb863ab2d2e1857687fa325c31d5d7170c7aa41531a2e18bffb0b863ffe82e18fafbf38611bebce1856fb73863e4e9ce1858bbb3862b6eace18ae7b33862f5e8ce185cfa5383e9c31775044f6d3862a8ad4e1c5608570b29c308017270c551549c31fff6270f298509c30b8b7c70c7e2d71c3084b6c70d3aed31c30a537470c554d51c31f536470c2d5511c317557870c7b4d61c308b36870c56cd21c30a737070c57cd41c3090b6070c592d01c30b337fb0c582d7ec316cb6fb0c5d4d3ec31eef77b0c20555ec3ee6167b0c2bdd1ec30bd97bb0c2e656ec35a3b6bb0c2a252ec31f1173b0c5b854ec309e163b0c89050ec30d417db0ff98576c35bdb6db0e2d8536c30ac575b0c262556c30a5965b0c2d043bd18b618600bcd862a8ab36184e1b4d862b869361850ab8d861222a3618402b0d861a0a83618591bf5862bc6bd61f0b0b758610329d61848ebb587b182ad618ec9b358614c68d618b43bd5863d0eb56184c3b55862b0e95618615b95862c56a5618495b1586165685618f55be5861636b9618b1db65863c569961868dba5861876a9618670b2586128289618f0cbc586182ab16185b2b45862b329161865e85553c2c3080150b0c5ffd82c31da940b0c7d04d1b5fe618fffaf9861926de61b8eda79877142d2c0f730c24655cc31f116730c5dc51cc31fff7b30c27856cc31de16b30e71852cc322417330c2fc54cc31e056330c2b150cc371db7d30c5b7d74c3099d6d30eb18534c3aa617530c5e643fd1aa61c5d08200394c30b994530f6285e4c309195930e3185a4c3091d7630649862ee2e2618ef0a89862fc2c2618bcca0986c3e6fc61d360af18617e2dc619e67829cb38c3d3a104e17b186e546ac6185aab31862eaa630ac630c5dc5e8c315455a30c270da8c31fff4a30e8e85c8c316255230c789588c39cc14230ce4ddf0c3a1a15c30c7fa5b0c30b554c30c7bbdd0c315b35430c76cd90c30bb34430c294de0c31e535830c554da0c30c534830c24cdc0c30acb5030c32cd80c316734030c574dff430bf35fd0c7c45bf4309e14fd0c7785df43224157d0c2fc59f4376af47d0c5aa5ef431e055bd0c287daf430a994bd0c7c65cf4350b353d0c2d758f43085943d0c235df7430b235dd0c2b15b7430af54dd0c2a4dd74316df55d0c267597436653216962e861932f3a18f8cace861a2a6f5ee9d0c5e152743085971d0dbabc1645a3a18bb8b0e863ffe83a19c9bbf686d08abda18f77b768616aa9da1d0d0bb6863fd2ada18ad9b36863b668da185d9bd68614a6b5a18f29b56862aa695a18629b96861266a5a18b39b16862ba685a185f9be6863e22b9a184f0b66863bc299a19120ba68617e2a9a18b54b26863c0a89a18f8cbc68610b2b1a18562b4686192691a1bf06b8686c04e96a0d0d0c5d3583431d6940d0c7f35fd431ea95f50c7575bd4308194f50c76cddd430bb35750c794d9d4315534750c59cded4315d35b50c2265ad4317990f8865a861802e6a18bb8a9a863ffec6a18ff4a1a862b66faa18ed9aea861766daa18529a6a863ca6eaa18aa9aaa8618a6caa18499a2a861596f2a18659aca862ce6d2a18ae9a4a8617e6e2a18f88a8a8613c2c2a18ef0a0a864482fca185f8af2861a82dca18b54a72863c0aeca1bb57ab2861282cca18f8ca3286a166f4a1850fad28616cad4a1842ca528611aee4a18562a92865682c4a1857aa1286e3b6f8a18bf2ae286133a16deec50c551531431fff7450c285551430af76450c2f6511438e217850e7305614339376850c2d5521431eef7050f0c854143d2c16050d809d0143c1c17f90cf8857e43099d6f90c5a753e431e197790c79ed5e43097b6790c55ed1e4316df7b90c30ad6e43162b6b90c24ad2e431eab7390c2c6d4e43163b6390c2bad0e43083b7d90c30557643eb216d90eac853643c4217be07ac863cd2d620d590c7fa5964315b34590c2ecde6430a535990c554da6430c534990c574dc64322415190c27843e21c3218600a0c863ee2fd218aa2af4863e9add218ae1a7486142aed218488ab4863f8acd21bd77a34861326f5218ec9ad48614c6d5218b43a54863d0ee52184c3a94862b0ec5218615a14862c56f9218495ae4861656d9218f55a64861636e9218bd5aa4862c76c9218abda24861a36f121861dac4863c32d121860aa44877042e121865ea848611bac1218b56a04863acafe21b9b3af8863caade218b70a78861992ee218508ab8861942ce21ede0b47031c43091d7b10f63056c437b333d77758862a8a96218ba6b98863ffea621850ab1887b7828621e960be8873982ba219c9bb68862ad29a218eb4ba88612d2aa2185aab28863dde8a218fe6bc8863d5ab2219f10b4886133a9221b013b88878382a2218f3db088612f682218abdbf0862dbebc218f0cb708618569c218b15bb0861256ac218f55b308616368c218bfdbd0862c76b4218575b50861076942184c3b9086182aa421cc10b1086f81a8421845ebe086190ab821b13bb6086151261dacc10c5d35d04315c35410c76f590430cdd4410c298de04315e35810fdf05a04322414810c314dc04316535010c254d80430a534010c794dff8315535fe0c56cdbf83174b4fe0c2d2ddf8316cb57e0c20659f8371db47e0c21b5c581f7c18600adf063ee2d7c186a0a5f061282e7c1b0eda9f0616cac7c18544a1f063caafbc18aaaaef0619920c88ede0c5515378315c375e0c28555783099365e0c764d17830a6379e0c7a1d6783098769e0c561d2783162b71e0c24ad4783) (ReplayFast.packedGroup 6 0x17677768c7f355da31d696768c77a51da30ca97b68c5aa56da31f396b68c22052da30b9b7368d109d4da3162b6368c7f9d0da31f0739777eb461802bad18fb8b6b462a8a9ad1d968bab461502aad18404b2b463f8e8ad1f570bcb463bb28cd0d968c2e65daa1d2d18f69a4b4613a6e2d18ee9a8b4614a6c2d18f29a0b4616a6fcd18629af3461266dcd18ab9a73461416ecd18565ab3461966ccd18b39a8a4319a3ed517a68c7f1d69a3c3916a68c7c4529a309e14268793461386a4d18565b13463b96642ec268c5d35f1a388d15c68c7f35b1a31d5d4c68c7aa5d1a35b5f5468c206591a392610ef4623461002f0d18ba6ac3463ad2d0d1b0e4a43463bd2e0d18ff4a83463e8ec0d18b54a034615daff518b76afd461102df518629a7d462ca6ef5184a9abd463aa6cf518529a3d463ca6f7518aa9add4616a6d7518539a5d461216e7518eb9a9d463de6c7518b05a1d462d96fb518fb9aed4738c2db51840aa6d462fb2eb5185dcaad463cb2cb518463a2d461632f351b03dacd46110ed3518643a4d461256e3518595a8d4618f6c3519b40a0d462fb6fd5185a6af5462bcadd518b06a7546134a0c94f6a8c20055aa3177166a8c5d351aa3424f7aa8f0e456aa331c56aa8c555d2aa31f1172a8c27854aa31de162a8f85450aa31fcd7ca8c75a572a31de96ca8c7fa532a316a974a8c220552a30c5364a8c254d12a30a5378a8c554d62a30b3368a8c2fc522a348cb27c5785463d52a151a2058206382a3174d40a8d8725fca320fb5f28c27b5bca3440b0fe6679461802ee518fb8ab9462a8ace518fa6a39462b86f6518606ad946141ad6518631a5946164ee651848ba99463b5ec6518484a19461346fa5185afae9468376da51b317a69478722ea518fddaa94618f6ca518b12a2946138af2518eecac946a59ed2518f88a49461856e2518495a8946508ac2518b77a09462dc2fc518415af1462cd6dc51860da71461336ec518fcdab1461476cc518f3da3146120ef45185edad146110ed451a4eca514612aae451b9b3a9146c1a2c4518b56a11462d86f8518f61ae1463e42d8518621a61463ffae8518574aa1463d6271f6e428c551510a3174d7828c209560a30c256828e7e4520a30b5f7028d1edd40a317796028c23e500a31ead7fc8c2e3d7f230d0f6fc8e9f843f999f918600bbe463e9aaf91ebc8b3e46194a8f918552bde463bceb7918ea7928bbaf23bb914bc8c5e5dcf230b2f53c8c219d8f23c39143c8d4b3df723424f0ff76ee462a8adb91867ca6e462ef2eb91847caae476722cb91c9c8a2e46101ef391eb7087a3b6723176769c8f5b8411cd9391fcc8b8e463e8ea391eb708231b87231ed341c8c274dfb231dd35ec8c294dbb231e534ec8c2d4ddb230c5356c8c24cd9b23157346c8c282deb230acb5ac8c32cdab2316734ac8c202dcb230d0b52c8c572d8b2317f342c8c7f2dca21f9918400ae6462e9ad991eb48a664614e6e9918b39aa6463ce6c9918529a26463ca6f1918aa9ac64618a6d19184e9a464615e6e191a967a8646849ec191cff0a06462aaefe918b07afa462b1ede918fe6a7a461552ee91980caba46c392ce918ad6a3a4616d2f6918b9cada462aa20880eb48c5d352d2392e17348c7f354d239fe16348c5d550d231e917d48d6abd75231ed36d48c274d35231dd37548df6ed55230a536548c794d15230b537948c314d652315736948c282d25230acb7148c32cd4523080b6148c342d052315cb7e48c5fcd79231fcb7648772462ee29c918ef8920bbd92315455648c5d35992347c74648f4245e923e5115a48c751da92315674a48c58ddc9231eb75248c5edd89231e774248c2675f12388915c48c23e5b12317d74c48e4b85d12330195448d8725912309ed0fe6622462a8af0919ca7ac2462c4a4bb6e848c300521231f717048c551541231f4d6048c570d01230a157f88c32b57e231e7d6f88c25f53e231da37788c2e8d5e2317a36788c5e9d1e231d977b88c28b56e230d2d6b88c7c8d2e2316a37388c58fd4e23099d6388c330d0e2317077d88c7c1d762308876d88c321d36230c2b7588c58ad5623092b6588c2cad162308eb7988c27ed66230cdb6988c5bed26230c7b7188c201d462317db6188d49ed062316dd7e88c2d357a231d4d6e88c5ef53a2309bd7688c77655a231f3d6688c7e351a230c557a88c32256a2315e56a88c5f952a231f0d1537794461002a5118ba6b1447422285118bcfbe4462fbeb91185ccb6446133a9911c970ba4463f9aa9118eb4b24463bd289118ff4bc4462d52b111b129b4446110291118baab844613c2abe0d088f784582231de74088c753dfc231f6f5f08d7ddc889dde118aa2a78461386ee118bffab8463ffece11cc08a38463beaf6118693ad8463c2ed6118f67a58463f86e6118b11a98463abec6118f49a1846133afa11f508ae8462ef2da118562a6846130a1d8ef508c55155423174d6508e4b8514231fcd7908c33b56423bc116908c589524231dd97108c75a544231fe96108d894d042317557e08d093c15ddbc118fa6b70462b869c11bf93bb047d022ac118495b30462af68c118443bd0462d5ab4118f61b5046158a9411bedbb90462bfaa41184b6b10463d0a841185a6be0463a9ab8119fa7b6046bcfe0a62cc08faf850021e8118fb8aa04618f6634ee408c5515102317977808c2cbd602308676808c575d20230c297008cc71540231dd96008d733c96dd80118ba6bff86102abfe1c970b7f878fc21fcccff0c5515dfc30c2557f0c5de59fc308f947f0e5f85efc3424f5bf0c231dafc3a7e10fa365f862c1ee7e18ac7a9f862ed261c8e3f0c20050fc395e17df0c75a577c3e1e16df0c77a537c309e130017af862eaa444ed5f0c7c4597c31ed345f0c274de7c315d359f0c294da7c31e5349f0c554dc7c3093351f0c55cd87c30a0b41f0c2e2dfbc30acb5ef0c32cdbbc316734ef0c202ddbc30d0b56f0c572d9bc30bb346f0c2055abc1f5e18ff7ad78610ce464eeaf0f87852bc3174572f0c20054bc3177162f0c270d0bc3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x69c6ee78da61d04e19cf18aa2bb3c7b922acf18f48b33c63e228cf185aabd3c62eaab4f1dd18b53c62dc294f1f478b93c62b8aa4f18be2b13c6184a84f18b12be3c62f92b8f18414b63c6cc5e98f1cde8a38c3d1e3c7b15478ed1c591e38e314478f7dc5e1e308015878c5dc5a1e31de14878c2785c1e30bf15078c220581e316a94078c5945fee30a995fb8c24541181df718400a7dc62ee2ef718fb8abdc62a8acf718ae1a3dc6142af77184ceaddc77ae2d7718f63a5dc62dcee7718604a9dc61546c7718ba7a1dc62caefb71b329aedc619f2db718f61a6dc669deeb718495aadc63bc2cb7184f0a2dc62b76f371863dacdc617e2d3718440a4dc6169ae3718b06a8dc6191ac37184c4a0dc61006fd718ba88203b7ae308016eb8c5dc53ae3154576b8c5d355ae315c366b8fa2c51ae30cf97ab8fa7456ae3fe716ab8ee2c52ae31fc772b8c77854ae309e162b8e4b850ae30bf17cb8c220572e31fcd6cb8ddabd32e316a974b8c33b552e30c2764b8c2a6512e3596778b8d8dbd62e3095d68b8c24ad22e309bd70b8c31ed42e3098760b8c28f502e34cd105a67f9c61802be71c03887dc3bce30ad56848679c7fb62ee7185c5ab9c63f16ce718425a39c614a6f6718aa9ad9c63ea6d6718f69a59c61166e6718539a99c61666c6718ba9a19c7c8e2fa718f64ae9c63b92da71b0f1a69c7c4e2ea71f938aa9c7a4e2ca718b17a29c63cbe69c6f938c28dd64e316b734e3749c6d30e9271bd31b09c3c4e30bcf5138c5e7cd38dc271de38a09c738e2fc71d45882d7b78e3094f6e38ee8c5a5619c71da38bb1c6d38eac71857cb31c62d8e8c718573bd1c6849e0b4eda38c349da8e31e174a38c7b3df821e471ee48a91c63d22c4718f88a11c616aaf8718baaae1c7c0e2d871dfd8a61c63beae8718693aa1c63c2ec8718b5ba21c63d9ef0718ad7ac1c62f3ed0718577a41c68f8e464ef038dd09da121a071856bb01c647ca3a60c038c5e45ff631f910ab86fec61002dfb184f0a7ec699b6efb18440abec754c2cfb18b54a3ec62f321de8fbd8c55156f630c256bd8c58952f630c2973d8e7cc54f630a6725db71ec6100287b18600beec63ee2bbb18ae1b6ec6181a9bb18506baec6164eabb1848bb2ec683768bb18b77bcec63f76b3b18615b4ec6105693b1851db8ec612aaa3b185b2b0ec6128283b184f08f1c3fb630ad55ed8c5515bb63f3314ed8c7b25db631dc956d8c2d159b6361e346d8f4245eb63e5b15ad8c79ddab636c7b4ad8c33e410ade5b1fd98a96c62a8ac5b1c8d8a16c63edef9b18bcbae6c616bed9b18597a66c610cee9b1e408aa6c62baec9b18412a26c63d8af1b18ee2ac6c63ef2d1b185bc8a1e32363154570d8c26754363eeb160d8c2be5036316c77f58c2b9d7d63094f6f58c5b3d3d639ab121777bac7c562aeb18baab3ac7a5628eb1d458bdac78d62b6b18f67b5ac6d38e96b18499b9ac614a6a6b18f699aaab8d6315454358f2ac5f5630d275d58c785db56317574d58c33e5d5635b4f5558c77646389cab1b4e3a2ac61266f2b18529acac63da6683ce958c56bd25634aab34e378ac70562a2b18ef3b0ac63a9e6d4ac158ea2c5f963dcb15e58c7b3d6961dcb18aa2a72c7d162ecb1867cab2c76962ccb18693a32c63c2ef4b1bcb582bbb696369c76a58c24cd29630d337258c294d49631e536258c7b4d09630a737c58c75cdee61b8b18aa2b62c6b69e98b18eecb1cc3d1630a675f986a2c63ee2c8b18aa2a22c62b86f0b18631ac2c6164ed0b1848ba42c61212e0b18faba82c619f22844e058c299d01630cf97f98fa7442ae1bf318b23b7cc6849e1556cf98c3005de631f715798c2a059e6308094798fab843f8df7318ba6adcc725c2d731ac0aa5cc63f9ae7318588a9cc63ad2b2e0e398d093d0e6331c50aab7ecc62a8abb318fa6b6cc63e5a9b318b53bacc6192eab31a4e3b2cc615ae8b3184128b853e663dc915998f4b45a6631e914998c7c45c66317555198c5b85866347c77e9860cc62dea1e76fe98f42457a63d5316e98e24c53a631df57698c349d5a631e176698c7b3d1a6315af7a98c5e7d6a63464f0577754c62a8a95318ea3b94c62acea5318b1bb14c63d6e85318bdbbe4c63ceeb93184ceb64c7112299318bbcba4c611f2a9318febb24c7adc217d6c498c7d35e26315c35898fb8c5a2630c5d4898c2975c263165d5098c5f7d826315ef4098c2675fc6309bd5f18c5fedbc630c2b4f18c28ecea8dee31dd18ab8c7ec62ce3185afa38c6165ec3d0fb18c7dc56c63a6316b18c22252c63099d7318f2145d461a631c318b18c6133ac850c318eaf45f463099d4f286e8c63bceda318ea7a68c6beee1f6ef518c7dc5546315c36518c28551463abd17918c77e564630bf96918c7b1d246316e77118c302544631e096118c2a8d04630b2f7e18c5d3d7863099d6e18e6f45386309e17618c77855863e0316618c595d186334ef7a18d994d6863092b6a18c7b0d2863083b7218c78ed486315bb6218c31ed086308077c18c3055706373676c18c2d3530631d4d7418c323550637ee76418c5ff510630d357818c30ad606374776818c576d2063478104de780c61002a0318ba6b00c7c2a28031e0a8bff463f9abfd18eb4b7f463bd29fd18654bbf462d52afd1b4a5b3f46884e0880c7e8c5515efa30a155be8c3495afa350b74be8c756dcfa3175b53e8c2d358fa3162b43e8c2cadf7a309bb5de8c301db7a343e7064666f462a8aebd18b1291d7b57a3154565e8e0f4517a315c579e8c5f1567a3162569e8c30a527a317c971e8c20a547a3467761e8c5e5debc183d1eee8bf7462f2ebdd18433bee43bba30c014ee8c7dc5dba3154556e8c26759ba3fad146e8c5e45eba31f915ae8c2145aba316814ae8c7fc5cba317e752e8fab858ba30bc542e8c2785f3a31de15ce8fa745b3a315714ce8e074414cde9d18ab5aa74616d6c9d18fb5a27461856f1d18495ac7463e56d1d18b43a474618f6e1d18543a8746169ac1d1fd708753303a308017f68c5d357da3c1516f68f85453da3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb0c98ffab43263c4e90c98693b83263c2ea0c98b5bb03263d9e80c98ad7bfd262f3ebf49862fb7d263cbe9f498b78bbd263abeaf498487b3d2707128f498b8abdd2615aab74984ceb5d2611f2974984aeb9d263abaa749e904b1d263f9a8749e404bed2619dabb498babb6d279a929b49c5a4bad261762ab498feab2d262e8217a4c5a4c5d35e693a34959a4c7995a6930bed49a4c77b5c6930bb9059868d261002c34984caa0d262b2afd498f6eaf5261842dd4984dea75261102ed49acb3ab5263b4a0c1ee6a4c20051a9308717aa4c7ec56a9317416aa4c22052a930c2172a4c58853b11a5498400b15262ee285498ba6be5261386b9498591b65272292994984b0ba5262ac2a9498eb0b2527a29289498fe6bc52613bab149f44087653a2935caf0ba6645262ee2e14985f8a85262d1ac14985f0a05263a92fe4985eea3b037c9308016f24c5dc53c9317ff7724c26455c9315916724c76451c930c477b24c799d6c930ce76b24c279d2c9316177324c7c5d4c930a976324c265d0c930b977d24c2ec574930ad56d24c267534930c677524f48259011aa4984e1b29263ffe8a49cdc4bc9261646b249fe24b4926188e92498673b89262c2ea249868bb0926172e8249e9c482f9bf8931fff5e24fb125b89347c74e24c5c9d45c1ec498bb8ab1262e9acc49d224a3126102af44985f8ad1272092d4498f8aa51263abae449e7c487f33489317ff6224c7ffd08931e617c24c211d709309476c24c2b1d309315c77424c249d509317276424c329d10931ea77824c769d609317c76824de98c8c9d90498bb8b812617e2a049e7c4b01262e9a80498fffbfe263f9abf89a897b7e263aba9f898ad2bbe263dc2af8985868906b9f13f789342263e263d8e6eecfbc4c20056f1317716bc4c5d352f131eed73c4c2bb54f1309ed63c4c5bb50f135aaf7dc4c584d771308816dc4d6f1d27119b898fffbae263beaab898693b2e263d9e8b898ecfbce263abeb3898577b4e262dea53eec9c4c79241241e3898aa2a8e263d92c3898ee4b02c3071317717ec4c270d7b130bf56ec4c7fd411299d898bb8bb6261386ad898bfab36263fea1594c6c4c5dc5eb1309c35ac4c2c8dab130bf14ac4c2625cb13161552c4fc8241329c5898aeea16262f0a1d58fcc4c5ffd73131fff6cc4fb4253313083f74c4c7a9d531309a764c4c2a5d1313169778c4c21dd6313082f68c4c30bd23131e6f70c4c317d43130a5f60c4c277d031308df7f44c30fd7d1373c76f44eba253d130b557744f2a24f4c5ae898aa2b3a262ffe8e89f544bda26184ab689a93db5a2611d696898575b9a263dd6a6898615b1a26125686898f95bea262e0eba898abdb6a263b0e9a89af6c93bbbd513a2895544c5d559513735f4544c5785e5137d6f5944c7b4da5130a534944c24cdc51369c7222768a262ffec2898ef7a0a26b7dafc89a9f6af226a7dedc899ea0a7226bdb2ec89a4ecab2265682cc898b6ba32263b92f489d5f0ad2261002d489c844a522613c2e489f444a92261102c4898b54a12263e32f8898bccae2271612d8898ef4a62266c260932f444c314d511309536444c294d111315537844c56cd61130b336844fbb856e1190898539b82262ce6a0898529b02263ca680898629bfc261716bf098ed9b7c2610029f098ba6bbc2613c2af09f0a8b3c2611028f098fe6bdc262d52587edb84c5d35ae1317ff4b84e4b85ce131de15384c27858e13c3094384c7f35f6130ced5d84c75a5b6138b094d84d109dd613091f5584d6bad961329513f7362c261002f309f878acc261102d3098669a4c262d52e3098f29a8c263b661de8e184c2e2d0613084b7e84c294d7a131f536e84c234d3a13175378787b4261002ad098bb8b34262e9a8d0984e1bd4263ffeb509c904b5427801295098f30b942612c2a5098ab0b14263ac2850984f8be4262be2b9098423b6426128e99098563ba4262b8ea9098493b24262e4e89098653bc4263b4eb1098fd3b442615aa91098b7ab8426133aa109e904b0427901281098523bf8263b92be098f88b78263da69e0984e9bb8263ba6ae098529b38263ca68e0985a9bd8262e16b60985c5b5826159696098b39b98262fe6a609b757b1826193286098591be8263ababa098fe6b6827d4129a09a32785f1bd41309c35504c5d55941309dd4504c2e55e4130a135904c2f8c1589d209dc0485513241308017104c5dc5441315456104c7ffd041309917e04c564578131d916e04c311d38131e677604c339d581309e76604c585d18130d177a04c7c5d681309976a04c2e5d28130ad57204c5bd54813099d6204e20250813e8097c04f602570130c2558487602790129809d4048319bd013464f05f36a0262eaa6598e404e40242a8988098aa2bc0263d92b0098ee4b402618ce9009867cb8026638aa0098eec92dbb80131fff4004f8fc5ffe31f5f5ff8c2b7dbfe31f274ff8c2c5ddfe315b757f8c273d9fe315cf47f8c5ebdefe31d9f5bf8c2e7dafe316df4bf8e8b85cfe3099d53f8c7b258fe31dc943f8da71df7e308d75df8d878db7e309334df8c294dd7e31ed355f8ecfc597e30b5545f8c2355e7e3683d31dd6cfc63ffed3f1e5d0a4fc6d30e1eeef1f8c551547e39e7161f8c56cd07e31db37ef8c2ecd7be30a536ef8c794d3be3155376f8c314d5be3093366f8c2e2d1be30cd37af8c32cd6be316736af8c574d2be3c1f172f8c751d4be3156762f8c28dd0be316377cf8c5add73e31eb76cf8c5edd33e3167774f8c79dd53e3833164f8fc9c513e30ad578f8c267563e31e9168f8c7c4523e3889170f8c33e543e3f0f1042b707c68f8e81f18aa2bfbc63e9abef18ae1b7bc7bce29ef1c978bbbc63e5aaef1862eb3bc614ba8ef18fd1bdbc610c6b6f18b53b5bc6192e96f185e7b9bc62f3ea6f18451b1bc62fbe86f1f138bebc615aabaf184ceb6bc63d229af18f88babc6938eaaf184deb2bc62c4a8af18412bcbc6100eb2f18495b4bc7e1e2a070c978e73c5c5e31ec95178c772585e3fcf14178c2b55b9e1fcf184a7af3c62b5e) (ReplayFast.packedGroup 6 0xd769af6ca5da77d52e7698b29a9da612a6c7698ea9a1da614a6fb698f29aeda62aa6db6985a9a6da63da6eb698f79aada61666cb698b65a2da63ee6f3698f88acda617e2d3698591a4da62fb2e3698b24a8da61492c3698af1a0da77552fd698b61af5a6c0f6dd698581a75a62f720c4ef6b4c55155ad31f4d66b4c570d1ad3aa697ab4c7cb56ad308ad6ab4c31752ad30a5d72b4c59754ad31fa362b4c218d0ad316a77cb4c325d72d3092d6cb4c7a8d32d317df74b4c57bd52d349c764b4c7c3d12d3099d78b4c589562d3082568b4c26f522d317fb70b4c201d42d30c0760b4c30ad02d3092b7f34c2cad7cd3082b6f34c23ad3cd30a3b7734c241d5cd30b6b6734c221d1cd30a7b7b34c5b0d6cd31ec36b34c2d352cd31d4d7334c200d4cd3160d6334d64f50cd30a8d7d34c7e3574d3158d6d34c787d34d30ad77534d001c1885aa698bb8b29a63ee28a698aa2bc9a61386b2698ae1b49a774629269e5d4b89a61112a26985fcb09a63d8e82698b73bf1a62c6ebc698604b71a63c129c698551bb1a6165eac698ba7b31a6101e8c6984cebd1a611f2b469cde8b51a757529469d3d4b91a62caea469fc94b11a63e2284698f69be1a613a6b8698ae9b61a614a698698f29ba1a62aa6a8698499b21a62d6688698ab9bc1a61416b06985c5b41a6159690698685b81a61466a0698b45b01a617e28069840abfea61646bfa984e1b7ea63ffe9fa9f614bbea61762afa98fd8b3ea63a928fa98409bdea62ab2b7a9853ab5ea62e3297a98beab9ea63faa0c94d3d4c28558f53665343d4cd3bdf7531ec35dd4c24adb75308034dd4c56edd7530c7b2e046aea75b521770e5d4c5515175383a979d4c751d6753156769d4c7add27531e7771d4c5f5d4753099d61d4c23e5112183a98bb8bf6a7bb52bda9f6d482d7bbb5317714ed4e38c5db5392a956d4c314d9b5364db04a9636a62ffef5a9e848820fb6b5315456ad4c5ffd2b5392a972d4c269d4b53169762d4c297d0b531def7cd4c223d735353ed6cd4d6fb5335308f974d4d7b655353bea964d4c294d13531ed378d4c56cd63531f1168d4f06a5235316d770d4c77854353a5290bb8706a62a8a81a98614bfaa67a825252df54c5dc5bd531f4d4f54c270ddd5317ff5754c24cd9d530acb4754c2fc5ed530b235b54c2925ad5315e34b54eeaa5cd5316c35354c7b0d8d531ffd4354c5ab5f55309830b4f6eaa62e0edaa98f83a6aa6110eeaa98615aaaa62c56caa98495a2aa611d6f2a9b12dacaa618f6d2a9a93d82d3325530c017154c551545530a156154c26750553b3c97e54fc2a579530b276e54c245d395316ef7654d06ed59530d0f6654e0f2519531fbb7a54c21ed69530c7b6a54c23e529530c2b7254c58ad4953092b6254c20ad09531e7b7c54c336d71530bdb6c54c221d315349d97454c7b0d51531ec16454c200d11531ffd05327c2a61802b0a98bb8b42a63ee290a984e1b82a78252a0a9ca94b02a63e2280a98f69bfca613a6bf298ae9b7ca614a69f298f29bbca62aa6af298499b3ca62d668f298ab9bdca62ee6b7298b79b5ca6141697298565b9ca61a16a7298519b1ca62d16872985f8beca62fb2bb29840ab6ca616469b298ea4baca61026ab298bf1b2ca62f728b29bd25bcca73a52b3298bb0b4ca611c293298fe3b8ca63e8ea3298463b0ca62c4e8329b03dbf4a6c1a2bd298b83b74a618560a3ace94c7ffdda53c3c95694c2ec59a531fb14694c29d5ea5317d55a94c3255aa5317190aac654a62ee2e529dc94ba4a34a530bf16294c2ccd0a53155370147e4a62ee2b929ad1db64a7be1299298ef08cb3bd25317715494c55159253f7b14494fa2c5e253c3c95894c33e5a2531fc74894c2785c2531de15094d68ed7451c1298400a04a62ee2fe298aa2af8a61462de29ec14a78a63f8eee298fa3ab8a611f2ce29cf98a38a62c4af629f4e8ad8a6b476d629f614a58a7d162e6298ab8a98a614a2c629ed14a18a61842fa298b24ae8a6659e84d0ed14c20053453174d7514c7c4554531ed36514c274d145315d37914c294d64531e536914c554d245315737114c334d44530bb36114e078504531fcd7e14c7aa5785308c16e14c77a538530a2104407b0a62e9aac29c214b30a63e228c298f69bd0a62ba6b4298529b50a62aa694298ab9b90a61766a429c0f0b10a7c2a21fccc214c5dc5f05316495c14ccb3dbe11d8298bb8a60a78792e829d014aa0a62c92c82985f8a20a61266f0298599ac0a614a6d0298aa9a40a62b66e0298fc5b7c23405308016014c5dc50053174d7fe4c7c457f931ed36fe4c274d3f9315d377e4c294d5f931e5367e4c554d1f9309337be4c55cd6f930a0b6be4c2e2d2f930cd373e4c342d4f93098b63e4c2ecd0f930bf17de4c2055779316316de4c22053793c1e175e4c7ffd57931d5d65e4c2ea517930c9579e4cc76c1181b3c9f4e4b4f262e9a93c9ad1db8f263f9aa3c9a19d96d7b879385c90aa260f262a8afdc98fa6af7262ddeddc9a0dda77261a1eedc98fddab72618f6cdc9847ca37261856f5c98495ad7263cf6d5c985eda5726110ee5c98af2a97263d86c5c98eb29c2cb0b93f7b17ce4fa2c57393c8096ce4c33e53393e9d17f387a7261002a9c98ba6b27263ad289c9a19dbc7263bd2b1c98ff4b47261a3291c98fa0b872615daa1c98f2cb0726110281c98ab9bfb2613c2bec98529b7b263da61f10cf64c5ffddd931df55764c349d9d931e174764c5added931ecf5b64c56bdad93179f4b64c317dcd931e5f683869b263d22c6c98f69a1b2613a6fac98ae9aeb2614a6dac98f29a6b262aa6eac98629aab262da6cac98be9a2b261266f2c98b59acb262ee6d2c98b79a4b261816e2c98505a8b262e16c2c985c5a0b261596fcc98ee5af3262ce6dcc98405a73261a16ecc984c5ab3261466ccc985d9a33275492f4c9a3e3a932369931fff6a64c5c9d29930d177264c767d45c1a4c98400b13262ee284c98aa2be3262e9ab8c984e1b63262ffe98c9df24ba3262fb2a8c9d2a4b23263bea88c985fabc3262fea))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e777eacc5f5d7ab31fd76eacd4fbd3ab38e5976acc26155ab3096966acfa5651ab315a17aacc5c456ab367dd6aacdcf452ab30c5372acc254d4ab30a4962acc294d0ab315537cacc57cd72b30b336cacc5b2d32b3d34105f87a56742b2a9598ff4b2566c3928959848ebc566f666b15985deb45662f1691598fc5b85663dba9d80d0acc56cd82b30bb340acc294dfcb315535f2cc24cdbcb30acb4f2cc2fcddcb3f271572cdc76d9cb39341219d639663c7af659a000ad9663eb2d659864da59661536e6598615a99662c56c6598fdda19663a9afa5985a6ae9662f1a625aed2cc576534b31545752cc7d3554b315c3652cc2e6514b3f799792cc568564b3c459692cc297524b3165d712cd271d44b30825612cdc6d504b30c017e2cc7dc578b309116e2cc753538b31fbb762cc31ed58b30c2b662cc24ad18b30bab7a2cc28ed68b33a616a2cc795528b31d55722cc7a8548b30b490508711663ee284598ae1be1678932b859c7ccb6166849e98598604ba1661546a859adb0b2166180288598aa2bc166142ab0598412b416617b290599a77b81661256a059841db01663c7680598addbfe6618f6bf998f7db7e66182a9f9985a6bbe66191aaf99b3d8b3e66f0e26e3ac7cce46642a89f7998aa2ade663e9ad7998ae1a5e671332e7998ecea9e6618bac799852ea1e663f46fb998431aee663e2edb998edba6e66179eeb998437aae662f3ecb998eefa2e661146f399a4e3ace66104ad39985eca4e663deee399d574a8e670732c399848e8a053073308017ecce36657b33fb316eccc7fa53b33081976ccc212d5b33156966ccc5aa490618d998ad9bd6663b66b59985d9b566614a695998f29b96662aa6a5998499b1666171685998565be6662ce6b99985f9b6667c4e29999b8edba66653aaa999b0edb266738c2b2c0c4ccc5515e333c49958cce0665a333424f48ccd06edc33331df50ccc31ed8333082513df606663ee2fe998aa2afa662b86de998444a7a6615f2ee998efcaba6617f2ce998bfca3a663ff2f6998673ada66186ed6998aa7a5a663d9ee6998be7a9a663c5ec6998604a1a663c12fa998551aea662b46da99d94ca6a66165eea99867caaa66133aca99c7e8a2a6617b2f299d57493f7365331545694cc290d25335b61714ce226545330825614cc2f6505337b337e4cd3f7579330b8b6e4cc7e2d39335a3b764cc294d59331553664cc572519331e057a4cc29cd693315f36a4cc5b2d293329d5724cdc76d49339c610562712662ff684998403be2661856b8998495b6266105698998f3dba26617b6a89995a0b22667c4249d8c44cc3005e1331545584cc2855a1335b61484cc2095c1330bd9504ccd3bd81334fdd404cc24adfe33083b5f8cc78edbe3315bb4f8cc31edde331efb578cc30559e331d4d478cc2d35ee33158d5b8cc3235ae339b194b8cc79edce331d7b538cc30ad8e331f2b438cc55adf63315db5d8cc5cadb6332b41203866c663e9aeb199f10aac66dc76cb198416a2c66cf62f3198fd2acc665682d3198630a4c661056e3198515a8c661856c3198b15a0c662ad6fd198aedaf4663cd6dd19850da746610b6ed198683ab4662bcacd198574a34662f06f519862aad46614f2d51984dea5466eedee5198f47a946612bac5198be8a146612d2f9198407ae4663fd2d9198554a6466180a2886f48cd817c1001a9198485b24661a1689198529bc4663ca6b1198499b446613a6456ec88ceaba411ede119a21787eeb42330c01608cc7dc5023315457f0cc5e457c331f916f0cc5f9d3c330a67770cc305d5c33158d670cc30a51c3315717b0cd45643a99b619843aa9863ac3317ff4b0cc317dcc330cd50577698661002c6198bb8a1867d5d2fa19ecf4ae8673832da1984b0a686613e2ea198af8aa8663eeaca198f7aa2866104ef2198523ac8663b92d2198f88a48663da6e2198ae9a886614a6c2198aa9a08661716fc198565af0663e96dc19b8eda62033833a5e9760ce1ba55833dc91660ceeba5183393e97a0cd82bd6833fbe96a0cc294d28330933720cc282d4833088b620cc2e2d08330acb7c0cc2055703316d56c0cdf02d30331771740cc5d3550330bf1640cd551d10331f11780cd6f1d60331649680cc552520330949700cc754540331da5600cf17a500331fb17ff4c78357fd30c336ff4c78cd3fd31e5377f4c7d4d5fd30cd367f4c342d1fd30c8b7bf4c262d6fd30ccb6bf4faf252fd30a3573f4dd76d4fd31fcd63f4c590d0fd30aed72687efa61002bbe98bb8b6fa63da69be98419bafa63e22abe98438b2fa63f628be98ea8bcfa612a2b3e98610b4fa62c922500c9f4c2005c7d3177151f4c231587d371db41f4eaf85fbd30acb5ef4c5b2dbbd31ecb4ef4c294ddbd3155356f4c7d4d9bd3083346f4c254debd31f335af4c21c5abd31fb14af4c3085cbd316492977697a62aea171ee2f4c76950bd31d517cf4c21c573d34bb9061a767a62eaae9e8ccf4c7bd42eade9e9c374aa7a63d22c9e98f69a27a613a6f1e98ae9ac7a614a6d1e98f29a47a62aa6e1e98629a87a62e16c1e98685a07a61466fee9e374afba735d2dee98bb8a7ba61386eee98f7aabba7add2cee985faa3ba63feaf6e98babadba79a921714eb74eeba52dd308717374d82bd4dd309512aa371ba62aea0a26c374c772575d1fae98f7a8291b75d315756d74c7bd416ad9ae9bb6790bbbd5d31575040b6aba62ee2cae984e1a2ba62ffef2e9bb77acba7f312d2e98b7ca4ba6100ae2e98fa2a8ba6118ac2e98ea2a0ba63c0afce98602af3a6120adce9da64a73a74d92ece985aaab3a62eaacce9f474a33a7b1d2f4e984c8ad3a6188ed4e98f33a53a619cee4e984f3a93a62c2ec4e98f8ba13a6152ef8e984cbae3a731d2e808ec74e7b2591d198e98b7a82e5bd1d31fa75474c5bd54891c8e9a3e3a23a62ee2f0e98aa2ac3a61386d0e98bffa43a71b52e0e9f6b4a83a6134ec0e98b4ba03a610eeff698617afda63cdedf69852fa7da613beef69861fabda63bdecf698447a3da6a7daf769dad4adda611f2) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc1798b02a05e61286fe79869caf9e62b720ac4ef3cc5dc53cf31545773cc270d5cf317ff673cc33e51cf31f797b3cc2de56cf30c3f6b3cc223d2cf30c4f733cc57654cf3526f633cdeccd0cf3aeb97d3cd9f7574f30c536d3cc594d34f30953753cc754d54f30a53653cc794d14f31553793cc2d4d64f315f3693cc5d2d24f309cb713cc7bcd44f30b33613cc5b2d04f31f737e3cda71d78f371db6e3cfd1e538f30b23763cc581558f3a479663cc2b1518f30d0d2a977d1e62e9ab4798f81b51e77582947984a1b91e62ed266ded23cc5d3588f308fd423cc5815f0f309435c3cc5d8db0f308834c3cc55743f99e8798aa2aa1e62b86c879ffdca21e7c772f0798592ac1e6135ed0798437a41e77172e0798412a81e63d8ac0798fbca01e616f2d338ffdcc55157f7315c36fdcc75bd3f73095f77dcc777d5f73b8b967dcc20951f731ec57bdcc7de56f730b796bdccca652f731d4d73dcc2d354f7365a163dcdae850f73092b7ddcc2bad7773091b6ddcc7c6d3773169b75dcc5eed57731efb65dcc77ed1773098779dcea8e567732ccf69dcc22752773169d729c78ee61802a3b98aa2b0ee63e9a83b9dd5cbf6e6194abdb98552b76e62b5e9db98ed7bb6e614deadb98f97b36e62bb28db9a937bd6e79d72b5b9ae7bb56e76d7295b98fb7b96e63ef2a5b985bcb16e6f66685b98507be6e6131eb9b9d75cb66e62b4299b9b3eeba6e63bcaa9b98629b26e62ca689b984a9bc6e617b6b1b98529b46e63ca691b98aa9b86e61256a1b984e5b06e6179681b98b65bfae618f6beb98ea6b7ae6169a9eb98546bbae62c1a3cfed75cdfdbd1971ceb98aa2a3ae617b2f6b9f25c82ddb6d735cf76b5ce0ae52d731f6f735cc24ad4d737b33635cc2f6d0d731de57d5cc56857971bab9c45cb6ae62a8a9ab98aecbaae78572aab98bcfb2ae62bde8ab9a4e3bcae6a4deb2b98bf0b4ae617b292b9bcb7b8ae6cfbaa2b9bfb78b85385738f995c5c60ae63ee2fcb9e21c8570b79737f6f6e5cc2065397394b90ff47b2e7f182acb9d160b32e62b9277bac65ccc065e9733cbf5a5cddeeda97315c90f48652e63ad29238f25cc5f854973796f625cd9f7509737f6f7c5cd393d55d1b8b98aa2b62e669de98b98495ba2e79172a8b985ecaaac3917374af7408622e62a8af0b98412ac2e63d8ad0b98fbca42e616f2e0b9a4e3a82e663bec0b9e99c8570b017367dd7f9cc5f84f2ddbf39b2d0b7ce6d7429f398495bbce615d6af39848db3ce63e368f398b4dbdce62f76b7398f7db5ce63bf6973984c3b9ce75472a739844eb1ce62d3a87399f10bece63cf6bb3984bdb6ce618569b398b15bace610d6ab398ab5b2ce62fd68b398aedbcce63cd6b3398f6db44e3a6733299499cc7535c6730b4d519cd968586736ba1419cc24adfa730aeb5e9cc246dba731f1b4e9cc5a6dda7317bb569cc7bed9a731dfb469cc261dea73aa395a9cc2275aa73169d4a9ccf885ca731e7b529cc25ed8a731d7b429cc30adf273162b5c9cc7cadb273086b4c9cc55add27317eb549cc576d92731e6b449cc7b6de273172b589ccad05a273e139489cc786494c1e1398600a84e63ee2c1398ae1a04e6cf5efe39fb1caf8e61912de398b26a78e62f12ee398589ab8e612e2ce398ad8a38e62d423d98fb1cc30056c731f716b1cc570d2c7317f1731cc21354c731f49631cc298d0c7309717d1cc5c3574730c316d1cc320534730bc1751cc33943bc9aa398ae1b28e681ee3b20c51cc7dc5e47317f132776c8e755d21d66e91cce37c3f999239d48cb88e62ad2a2399b77ba4638473aae905fb608e62fc2fc398648af0e63da6dc398ae9a70e614a6ec398aa9ab0e61716cc3985d9a30e6acd6f4398f5482063687317e13eb7750e619ba9439846eb90e614c6a4398fee85ab388730aeb421cc31edf07309875c1cc7535b0730b4d4c1cd1d3dd0730ac930676a0e62fc2786ee41cfa0451073092b781cc55ed60730887481c740e62cbe9118c81cc7d35c0731ec3501cc5b0d807387d9401cf3f65ffb31d4d5fecc2d35bfb3fae14fecc5a1ddfb30c2b57ecc5fecc54dcfd98ae1a3f663f76f7d9853dadf661856d7d98595a5f662d0ee7d98603a9f6614c6c7d98fb185ef30fb315c37decc244d77b31e136decc753537b3220105de7af661802abd98fa6b2f662ffe8bd98b4abcf6743b2b3d98552b4f662d4a93d98f52b8f663a9ea3d98ed7b0f6614de83d98f37bf76616debdd98bc0b776619aa9dd98aa2bb766da96add9d2ecb37663bb28dd98b5ebd766d292b5d98fc6b57663a9a95d98f2ab9767ba521fbad2ece67658bb3207f0ea6617663ee2f9d98ae1ae76611d6d9d98b438a90333b31fbb74ecc30ad53b30bab64ecc28ed13b30cbb78ecc5abd63b3091168ecdc2bd23b361af70ecc2844c1a1a1d98fa6b07662b8681d98bffbfb6765b2bed984beb7b662afa9ed9841fbbb6619aaaed984cfb3b662b1a8ed9a43abdb67c2321d4cdb6cc5d2dadb308cb4b6cc294dcdb30b53536cc314d8db30b8b436cc5ecdf5b367dd27276eb663f76dad9863da6b661856ead98495aab661056cad985b5a2b6617b6f2d995a09a62365b317ff696ce7d6525b30877716cc30bd45b30a5f616cc277d05b37a634a6c7f366189ebcd98bffbe363b9b30c014e6cc78add9b30b6b566cc250599b31dd105b8633662ffef4d9d574827db69b30b05044775367c9821742ca6cd74d5c9b32621526ccf505a1b1c4d98ac6a13662aca5634fc6cc5ac42d3db8d98fb8b63663f7698d9863dba3661856a8d98495b236611d688d985b5bc3661912b0d98f98875c3a1b3c1a9486ccad04dc69e0d98f69a83662ba6c0d98529a03662aa6ff598629afd661716df5985d99393b3eb30c0177acc5dc55eb3154567acc7d351eb30cd57bacf69656eb30a296bacc5ca52eb31f2973acc799d4eb30a3763acc58dd0eb309377dacc5add76b31eb76dacc2edd36b317b775acc29dd56b31e8165acc2e0516b36c7b79acd678566b3082569acc7b1526b30cf971acc7de546b30b7961acc576506b3) (ReplayFast.packedGroup 6 0x67dd6522dfdbc9c9d8a45a937af2e3e48b0bad0fe66c9162ee2d24584e1a491739f2e245beb7a89161646c2458f69a09161a1a22cefe22c5ffd788b0ad5043b7711618029c45da22bb1163c82ac458bdbb31162cee8c45859bbd1162eaa5bdcda22c5ffda88bb8454a22c30ddc88b1e375222c2add888b1db74222c7eddf08b0c774c026e1162a8ad8458fa6a61162b86e8458bffaa117c60ac8458656a21163f7af0458f3eac11612fad0458abea41163afae04585d1a81162f46c04584cba01162c5eff858ab7afe163cbedf858aefa7e16145aef858696abe163e46cf85841fa3e162fdef7858baaade162bb2d785a937a5e17360ae785e1c2a9e162b42c78595a0a1e16fedefb858415aee161856db858ecda6e162e0eeb858561aae162c7ecb85bd99a2e175d72f385840cace16deded3858547a4e161952e3858efba8e16160a08b8e1c2c7dc5070bff057ec2c75357b0b0b4d6ec2c58353b0bb98576c2c58fd5b0b0ac366c2c5c1d1b0b0c877ac2c2a1d6b0b0c2b6ac2c2cad2b0b1f2b72c2c20ad4b0b17db62c2c7dad0b0b1d717cc2ccb9416e1b9858aa2b6616f6669985c4c2ba61617b2a9858efbb26162fc2416ec4c2c3005e30b154558c2c2855a30ba08548c2c24adc30b0aeb50c2c2d6d830b15bb40c2f2a15fd0b0a8f5f42eea15bd0b26cf4f42cd33ddd0b0d255742e28e59d0b0c8d4742c2c15ed0b1d6b5b42c5f45ad0b162b4b42c7fadcd0b0b9b5342c7ced8d0b0ab94342c2ad5f50b17c105346ea163ee2da858aa2a6a162d8aea858564aaa166a027600e542c7dc5150baeb97942c2e85650b67dd6942c314d250b16537142c254d450b1d536142c294d050b1e537e42c554d790b0b536e42c57cd390b174b7642c272d590b1fd36642c7acd190b1ef37a42c2ccd690b16cb6a42c7dcd290b69c77242dc76d490bd0856242c593d090b66fb7c42c55ad710b0c2b6c42c7e6d310b88857442c2b25510b17e16442c34c465f188858fb8bc2164d9eb0858fa4859e3a10b09c34842fd1e5c10ba4790591682163ee2c0859d30a02163e9231d0ff82c21ed7e0b0c7b6f82f8be53e0bbad97782c58ad5e0b092b6782c24751e0b099d7b82ee3656e0b0cdb6b82c2dad2e0b0bdb7382ce9854e0b163f6382c593d0e0b0b717d82c2945760ba3796d82e35e4151d9b058bb8bac162a8aab0584e1b2c1619f28b058fbcbcc1616f2b3058b1fb4c16151e9305e33c8593bc60b17ff5182fb415860b17554182c57bdfa0b1f2f5e82c5bbdba0b174f4e82e60143bdded058fb8ab4162a8acd058ae1a34162ffef5058fffad416142ad505e202a54161112e505857ca94163bf2c50585fca141619cef9058aa7ae4163a9ed9058f67a64162f9ee9058fe7aa416185ec9058f17a24161812f1058f04ac4161546d1058ba7a44162bb2e105a937a8417440ac105d902a0416104afe05867caf8163ef2de0585bca7817e80aee05994cab816165ece058f47a3816cfbaf6058ea6ad816169ad605bd99a581618a6e60584a9a98167cfec6058529a18162aa6fa058495ae8161516da058ba5a68162d96ea058addaa816e3b6ca058646a2817a9b2f2058aea859d3640b15456902cd3bd240b092b7102c2d6dd809a2058aa2b08162b42820595a0bf0161056bc058615b70162ab69c05fa02bb0161a4aac0585ecb30163bb28c05ad1e9408be80b15455a02c33e5a80b1f794a02c2cbdc80b080f5202deccd5d71c405f5fca1017f7f2f805cbfcae0173ff2d805c7cca60162a8ae805dc5caa0175ff2c8058412a20165682f005994cac0163c56d0058b95a40163a9ae00585a6a80161256c0058f95a0016cb42fff984c3affe75472dff98ebd8f8833ff31d9d77fcc2f3dd0f1aff98aa2b3fe771728ff98412bdfe63d8ab7f98fbcb5fe616f2a7f8cbfcc253dcff30c6f49fc69fe66532c7f98ea6a1fe737f20b4cfdfcc5ffd77f3082f6dfcc7b7d27f19bf9df9c8570bd7f3154555fcc570d97f317ff45fcc279de7f3161759fcc7c5da7f39079054b64fe62ffee3f9f43ca8fe63fbec3f98b37a0fe63cdefdf9862faf7e614beddf984efa77e63bdeedf9ef3cab7e791f2cdf9861fa37e793f2f5f995a0ad7e61056d5f98f15a57e62e56e5f98615a97e61256c5f98f95a17e63f76f9f98b83ae7e6130ed9f98ebda67e63a9ae9f985a6aa7e6bdb2fae0e4fcf47e513f31d4d78fcc2d3563f3a4f960fc747e63f7691f9f17cb87e61856a1f98f3d97b6383f31f7140fcc570dfdf3e6f95f7cc5c8dbdf3084d4f7cd2dc5ddf3b4f9577cc30ad9df308eb477cc79ededf30c895b7cd7b65adf317894b7cfa74416e1e6f98fb8a9be62b86c6f98531a1be6111afaf9e57caebe6bdb2daf98abda6be66c8aeaf98495aabe63e924810e57cc7dc515f3fae1797cfa74565f397795d5474be6171692f9b4b787e2bc5f30c01517cc31ed85f33c61417cc24adf9f30bdb5e7cce985b9f31ea10bf2673e61596ecf98f65ab3e614a6ccf98fa9a33e63da6f4f98f99985bb69f3156b6a7cc576d29f31d71727cc994416e1a4f98b43b13e6130e84f98ec3be3e61856b8f98495b63e63e5698f98ab5ba3e63c56a8f98f75964f391f31f71447cc570de1f315d9587cd49bda1f37b33487ceede5c1f3092b507cc2bad81f30c7b407cc261dfef31d4d5fbcc2d35bef3bcb94fbcc5685def3e77957bcc298d9ef3c77947bcc2235eef30c2b5bbcc3225aef3156b4bbcc7d243ae1e7798bffa9de63b1a169ee3bcc5ffd0ef385d97dbcc2e342d3dbb798bffb6de63c569b7985b5bade615b6ab7985edb2de674c28b7995a0bcde616e2b3798528b4de746f293798447b8de71af2fcd8d1bcc300586f31f4d41bcc2855faf3dcd95ebcc7745baf317d14ebcc7a85daf31de556bcc5f959af31e6d0532635e61386f579d75cad5e6cfbad5798629a55e62ca6e57984a9a95e63aa6c5798529a15e63ca6f9798aa9ae5e616a6d9798479a65e62be6e9798ba5aa5e63de6c9798599a25e62d96f1798fb9ac5e6d38ed179b8eda45e7e8f2e1798591a85e611fa))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8465841fbe196134eb8658b4bb619610ee98658417ba196185ea8658b37b21963cde8865862fbc19614beb0658f6fb419613be9065846fb819700caa0658bffb051380cb0b750b4f601962a8affa5850aafe97084adfa58521a7e97cd4aefa58492abe962b26cfa585c9a3e97fc8af7a58b43ade963d0ed7a584c3a5e962b0ee7a58ec3a9e961856c7a58b15a1e961256fba58595aee963e56dba58ab5a6e962bb6eba58f5daae963f76cba58b1da2e962bf6f3a58f15ace962af6d3a5861da4e963dd6e3a5860aa8e963db2c3a58bffa0e97fd4afda58ef7af697134adda585aaa76972b4aeda58b6bab6963b92cda5f06ca36962ffef5a58f88ad6962d3ed5a58b70983432b4b0c0172d2c7d354b4b2b4162d2f6d150b4b0b717cd2d2765734ba3456cd2c2505334b0b6574d2d43bd534b155564d2c5fb42e7989a5a75dbc697034ab1a584e4b4696d38e91a5b9f0b86961666a1a58aa9b069612a64e4ec0d2deccd3981fea58baaafa96fededea5a75da7a979d4aeea58ee4aba97c1b252cee752c5ffd1d4b16d77b52ce9856d4b2b416b52deccd2d4baeb978a279a962ffea6a5fd92b1a97854a86a58f64bea962b92baa58ee4b6a96198a9aa5b4e3baa962daeaaa5fda2b2a9616668aa5ee22bca963bdeb2a58aa9b4a9616aa92a5bfb7b8a96ef76a2a58fc59393b854b15d94152c5ffdf94b0a155e52f4295b94b527b4e52c23add94b0ceb5652c2bad994b16eb4652c30ade94b162b5a52c24ada94b0b2b4a52c576dc94b163b5252c78ad894b157b4252c30edf14b0c155c52e3c95b14b0b554c52c5d55d14b1def5452d2765914b169f4452c3005e14bcf2530686c296f6666f6ee852c5ffd214b8f257052c2d55414b17556052c77bd014b26217f92d74d57e4b3d416f92d27653e4b169f7792c30055e4bac256792c5594ca098f258bffbdc969d76b725a9f7b5c963bde9725bfb7b9c96a59ea7258f69b1c9614a6872586299393bf64b15455d92c2855b64b091d4d92fc895d64b1ec95592c5f15964b16254592c20a5e64b527b5992c23ada64b0ceb4992c2badc64b16eb5192c30ad864b162b4192c24adfa4b0b2b5e92c7aadba4b0b1b4e92c33edda4b163b5692c55ed9a4b0d1b4692c30edea4b0c155a92c5765aa4b08014a92c7d35ca4b17ff5292e28958a4b1def4292d4fbdf24b0b555c92f7895b24b09f74c92c5a7dd24b158d5492c5595924b60d14492c7955e24b16e15892c5fb5a24b1f114892c5ab5c24b15d35092c7ab5824b15534092d0565fc4b0bb35f12c2804ccd5de258fa6a78962ffeee25f312ab8963c32ce25b13ba38962cdaf6258acead8963acad6258bf6a5896acb21e54f312c5ffd4c4b169f6312c7d350c4b158d7d12c5595744b60d16d12c7955344b17ed7512c2d65544b16ad6512c59b4c4ed8a258baaa7303e44b17ff5912c5765a44bc4254912c77bdc44b7a635112fed15844b1dc94112f83657849fc25d212ab093784b17ff6e12c7c45384b169f7612c5b85584b0a156612c5635184b1d4d7a12c7eed684b0c2b6a12c7f6d284b0a3b7212c3054c1a1a4258b7087c43884b17554522610962a8af8258bffae096edded825861fa6097ce8ae825848caa097af8ac8258b6ba20961852f025f5ecac0963bded0258baaa4096e6bee0258af0a80975f8ac02585a2a0096198affc5b4e3aff179c8adfc58b99a7f1616a6efc586399236b5f8b1ed967e2dfdbd1f8b4ebb7be2c5d356f8bd3c54e6075f162a8a97c58ba6b9f162ffea7c58ee4b1f16173287c58f6cbef17b38abbc58b12b6f17cb8a9bc5e1e2baf163bdeabc58baab2f16fede8bc59c9bbcf16e6beb3c5a75db4f16ba7e93c58ab4b8f1615daa3c5f922877a3878b17ff41e2c7d55fb8b5d355ee2eb715bb8b092b4ee2c221ddb8bb4c50f616b71618f6cdc584c3a37163a9af5c585a6ad7162f1ad5c58fc6a57177552fae0f2e2c5ffd4b8b091d62e2ce4dd0b8b1def7ce2d7b65738b7a631310767162ffe99c5d8e2ba716123aa9c5af6cb2716726e89c58ef7bc716f4c653ecd8e2c2005a38b154548e2c270dc38b15c350e2c5ffd838bb0c540e2e0b15fd8b092b5f62c2d6dbd8b09874f62e0ae5dd8b0b555762de98d9d8b7c9f4762c7a45ed8b15e15b62f3915ad8b0a014b62c7b4dcd8b7dbb5362c294d8d8b1fb34362c2b2df58b0a195d62e4b15b58b1e854d62c5965d58b15595562c23a5958b0bdd4562c313de58b0b235962c3115a58b1663053164b162a8ae2c58bffa8b161a4ac2c5d6a2ad363058b17ff7e62c2f6d798b08876e62c7b0d398b16c37662c2c0d598ba4c56662c2d55198b17557a62c77bd698b169f6a62c7d35298b452f7262c55948419a4c58bffb1316f93e84c58f48be3163da6b8c58529b63162de698c58b4fba3163b06a8c58627b231611d288c584c2bc31612621fb8d862c5515a18b1f4d4862c570dc18b0a155062c5f15818b08294062d49edfe8b08eb5fa2c5badbe8b0c2b4fa2c2cadde8b1eab57a2c2c6d9e8b0afb47a2c5c1dee8b0d1b5ba2c7b0dae8b1e194ba2e1d14c4ede7458bffa9d1719b2c74584ec827db0e8b096d77227ed162ffebb45f5ec85b5bb68b0c014da2c7d35d68b7a6355a2cad05968b49d945a2c2dc5e68ba34559a2c2505a68be48149a2c2d95c68bed4521f668d163ee2c345850aa0d163da2fd4585e8af5161912dd458646a75163f1a094cf6a2c79b43bc9ad458bb8b35163ee28d458aa2bd5162b86b5458575b551617d6954585adb9516130ea5458692b1516100a85458442be516190ab9458644b651614c699458524ba5162bc6a9458426b251617e28945d9229dddbe28b081958a2c7fa5a28b088f48a2fb2e5c28bdcd950a2c32c4189dc1458aba85a7b028b1e0505f87f9162a8abe458ae1b79162b269e4585c98298bdc8b1f63056e6b9161232aae8e722c55cd1c8b86450eb97d9162ee2b64585a2b5916170a9645909f85a43cc8b098d05ca699162e16c6458f85a191614a6fa458f29ae9163da6da458699915bb348b796f7522f4be5548b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb795843eb5e5618fa9795853bb9e56199aa7958566b1e56184687958400bee562a8abb958bffb6e57472a9b95851fbae562e3aab95b4bbb2e5790728b958ff4bce561032b395847cb4e562ef293958647b8e56e9de0a4ed1cac7d35872b15c341cac7a7dfb2bd2155ecac347dbb2bf2954ecad49eddb2b08eb56cac33ad9b2b0aeb46cac7badeb2b73275acac30adab2b162b4acac24adcb2b1f2b52cac32ad8b2b15db42cac7eedf32b0afb5ccac5fedb32b15fb4ccac78add32b157b54cac761d932b17e144cac2ef5e32b17bd58cac7b75a32b095d48caf50e5c32b0c0150cac7d35832bd69540cac5ab5fd2b6c5d5f4ac5d95bd2b1e4d4f4ac5f95dd2b15e5574ac2a359d2b1ec1474ac5e55ed2b09415b4ac208412c9d6958fa6a5a562b86e6958488a9a56105ac6958ab6a1a563e7afa958af2aea563fcada958589a6a563ecaea958b30aaa563c9aca9586a0a2a562c1a6902f94ac5dc5652b7b0f694ad213d252b0c2b714ac29ed452b1e7b614ac5a1d052b0b2b7e4ac301d792b0bbd6e4ac5ef5392b1edd764ac2575592b6a27664ac5f85192be8957a4ac57dd692b54436a4ada00d292b0805724ac3265492b0a99624ac7ba5092b16a97c4ad2725712b1d596c4afa465312b490305f87a2562b86a895866eb225611ba88958531bc2563fbab0958fa6b42562d5a90959af8b82562af6a0958ea6b02561256809585c68ec83fe2b174d5f8ac270dbe2b091d4f8ae7305de2b087d578ac31f59e2b0a77478acb33dee2b099d5b8ac2275ae2b169d4b8ac55edce2b0a3f538acd7c58e2b092b438ac2d0df62b0c755d8ac2badb62b1e9f4d8ac347dd62b527b24276ac56123a9cc0e58adfdbd162b52cf798ac7b4d662b0a53698ac314d262b4e4f718ac58fd462be071618ac330d062b17077e8ac7c1d7a2b08876e8ac321d3a2b0c2b768ac58ad5a2b092b668ac2cad1a2b08eb7a8ac27ed6a2b0cdb6a8ac26ed2a2b0b5b728ac31ed4a2b0807628ac5f6d0a2b527b7c8ac2d35722b1d4d6c8ac2ef5322b160d748ac2a35522b1edd648afc455122b53ef0bf77c4562ee2b1158fb8b44562a8a91158b4ab8456a59ea115d322b04563e7a81158f69bf85613a6be158529b78563ca69e158499bb8561966ae15c30ab38563e1a8e158644bd8561492b6158522b585617e29615f372b9856151ea6158582b185611f20d24c30ac3005f42b17715d0ac2855b42b0c8d4d0ac2a25d42b0bf1550ac2f85942b1795450ac5995e42b15e5590aca9bc2fc9d215863aa48569c8e5546f10ac2b54938da2158400b08563f6282158438bf0561262bc158f18b70562aa29c15bf9782203d82b0a7b560af3b943a99cc158f69a30562ba6f4158529ad0562aa6d41585c5a50561596e4158fa5b5363482b1f71620ac5515082b0a157c0ac2215702b0c856c0ac3225302b0c8d740ac2e342a99a8159af8b20562af68815e8f09213be02b0801580ac5d35a02b1725480ac7c95c02b08a5500ac771d802b154f400ac26bdffcb1faf5ff2c25bdbfcb15d963f267f962ee2efe58f69abf962ba6cfe5caf2a3f9614a6f7e58aa9adf9617c2d7e58b85a5f961466e7e58acaa9f963c921fb0e3f2d4fbd0fcba9e50b977ef96a4f61d4cddf2c5dc5b7cb09c34df2c7a45d7cb1ed355f2c274d97cb1dd345f2c294de7cb1e5359f2c2d4da7cb093349f2c5c2dc7cb0acb51f2c32cd87cb0d0b41f2c5fcdfbcb56af5ef2c5c55bbcb1f154ef2de0bddbcb4caf56f2c2c8d9bcb420f46f2c5a25ebcb1e055af2e3625abcb0c1325ef657962ee2e5e58f69a979613a6c5e58ae9a179614a6f9e58f29ae7962aa6d9e59600a67961a16e9e5851993d7b53cb09c364f2c5f8513cb169178f2c7b4d63cb09d368f2c294d23cb1e5370f2c5c2d43cb0acb60f2c342d03cb1d957f72c2f757dcb782f059177b9617be9ee584fa8335bddcbc2395772c276417edcee58fb8a3b962b86f6e58b86adb963e1ad6e58531a5b96109a0c88f372c79454dcb0a0504c471b97a412c838c372c7ffdf5cb0cdf51706eb962ee2dae584c2a6b962f72eae58562aab963c628144e572c270d15cbf6457972c5e1565cb6c2f059174b962ffe92e58fefb8b96107ea2e584d3b0b962d2e82e5843bbf396185ebce58f37b739614be9ce58f6fbb39613beace5861fb33971eca8ce58b6bbd3962bb2b4e5f272b539751ca94e5e272877bbc9cb15455272c3095c8c9c4e58bffa1396a7def8e585aaae3967a82d8e59310a6396ba6ae8e5af6cb7c9351cb17556472dcd7d11cb15e17872f919561cb15456872c5ffd21cb17797072c23e541cb0c4f6072c223d01cb09317fb2c57657ecb0b696fb2dfdbd3ecb52cf77b2c77a55ecb1ed367b2c56a4a87d8f658aa2bdd9619f2e464dbb2c5515aecb17ff4bb2c7b25cecb1dc953b2c33158ecb69c743b2c24cdf6cb0a535db2c7b4db6cbcb654db2f9195d6cb0c3f55b2c33e42dadcb658600a2d963ee2f365e132acd9782cad36585aaa4d97e2cae365e932a8d972ccac365fab2a0d9764cafd658bc8af5963f22dd658684a75961612ed65864bab5963b2ecd658bcba3596133ae388fab2c30056acb1f716ab2c55152acb0c4172b2c5c254acb1f0962b2c5a9d0acb17a77cb2c2a0572cb08096cb2c219d32cb1fc774b2ef19552cb099d64b2c33e512cb0bd975707c59613aeb1658b2bb459615ae916584abb85963eaea165842bba2c382cbb66540b2c275dfccb16575f32c2b5dbccb09574f32c591ddccb1f575732c215d9ccb0a674732c555deccb0cd521276d997a4cad665e332a59963a8ee6658ab3a9997d7b20b36e332c7dc50ccb7a637d32ea99574cbb2656d32c342534cb0b097532d4fbc2fcdaa658aa2b299778ca8a6585ecbc99617325d20d932faf657089d2658553a4996112ee2658637a899743b209eee132c5d55687182658ec6bf196171a85d8de32c2e9db8cbae450ba3671963ee2ec658684ab1961612cc65864ba31962f2ef465ff38ad19615aad46584ceba74328cb0ad55a22791962ffea4658fffb11963fbe) (ReplayFast.packedGroup 6 0xf5b5a427ad6d7482ad5b58ea6a56d77042e5b58ec698ceb4b6bf9b562dac23bd0b6b095130ed7e6d63e9ab9b58ae1b66d77d6a99b58615ba6d62ff6a9b5bd87b26d62f7a89b585debc6d6b4eeb1b5866eb46d611ba91b58575b86d63dd6a1b58495b06d63e5681b58abdbfad63b0ee438df5ac23adbd6b16874f5ad49eddd6b484f575ac29ed9d6b0b2b77ca63ad61002f6b58425adad6b476d6b58fa9a5ad62ca2e6b58ba9a9ad63e22c6b58610822030d6b08017d5ac7c45756b0c216d5ae2ad5356b084b755ad68ed556b1f53655ac5944cff18ab58400bcad6f666b2b5d0d0b4ad6c3b692b58ff4b8ad6d616a2b59def856cb856be0d9415ad4b3c19ddfcb58b4aaf2d68c9edcb5db0ca72d6c15eecb5d21aab2d6e29eccb58438a32d612a27ddafa5ac7dc5696b15c36a5ac2855296b1df9725ac5fe5496b1ff9625ac3025096b1e097c5ac2a8d716b1ed96c5adc53d316be0d9745ac21c5516b52cf645ac2945116b174f785afbcd5616b0c2b685ae44d5216ba735705acf885416b097b605ac55ed016b162b7f9ac24ad7e6b17ab6f9ac58ed3e6b083b7b9a7bcd6142aaf3585d5b3cd63fb68f35851dbdcd6182ab735d89ab5cd6180297358488b9cd61a420a10d39ac7aad8e6b17eb439ac2c6df66b1d9b5d9ac576db66b173b4d9ac7eedd66b0afb559ac5fed966b17bd459ac2ef5e66b083d599ae4cd5a66b4b6131d364cd61802e3358aa2a8cd63e9ac335850aa0cd7ca6afd358567af4d62acadd358ac6a74d7de4aed358af2ab4d63c9acd358612a34d63d82f5358ab6ad4d61a6ad5358b6ea54d619725360f29ac7d354a6b0d2b629ac5cad0a6b0b2b7c9ac7cad726b0b3b6c9ac75ed326b16ad749ac55b5526b096d649ac5795126b0ab5789ac559413a9b135b06882b3ba26b0a33510a644d62aea0acef09ac5d55426b4ebb78aa704d63e9a8135850abf8d63eeabe358ea6b78d6169a9e35e772bb8d62e1aae358b43b38d6130e8e358615bd8d61256b6358b9db58d615f696358bfdb98d61a76a6358abdb18d613aa86359f10be8d6d5beba358bdeb68d62dba9a358fd2ba8d612da0ab4d51ac5515946b0c67451af9f55fea9f2358bffac8d63ffed235bd31a48d6c776e235846a8237b446b08eb611ac2bad046b1eeb7e1ac30ad786b092b6e1ac7cad386b17fb761ac55ed586b1d87283a730d62a8a8c358bffbd0d7c86a09deda1ac28553751d4358fffa50d7c42a1f5ef21ac214c938da435f06cb10d6f666843585c5be0d614a6b8358459b60d6121698358b25ba0d61002a8358bffb20d6f6668835858ebc0d63f16b0358425b40d6b47690358aa9b80d63ea6a0358ae4b00d6121a80358b05bff562ea6bfd58f88b7f56102a9fd584f0bbf561102afd58ed2b3f563ea24a3ac7eac7bd43cadf7d58f2badf5616ea0aaeebeac2dd43e6d97d585ba8327bcfab1ef5063369f562f0a17dce3eac555d0fab0b7506777ef562aea0ceeddead791c17e1dbd58fffa6f57fdaaebd58f64aaf561392cbd58ee4a2f56198af3d5b4e3acf56e7c2d3d5a75da4f561266e3d58599a8f562e66c3d58529a0f562aa6fdd585a9af7561216ddd584a9a77563c16edd5840aab757a3aacdd5866fa37563e4ef5d5858bad7562b6ed5d58bd7a5756173ee5d58f77a975611aec5d5b013a1756fc1af9d595a0ae7578932d9d5c4eaa6756123ae9d58ff4aa7561032c9d5fc608a37b13ab1fe578eac5ef563ab09a524e774757c3aa91d5cb328215bc3ab98d550eac7dc583ab9a6540ead1fb581a9fed58600afb563ee2ded5e16aa7b57f9aaeed5c36aabb561082ced58620a3b562ec2f6d58470adb563f8ed6d59f10a5b562c4ee6d584bda9b56c1a2c6d58b15858eb0dabdad57d6ac29dd75ab15d9558a76b57d5aa9ad5a3f687cbbd5abb2d5556ad06ed95ab1fbb456ac30ade5ab1e7b1f106cb562bb2d2d5a75da4b56a7dee2d585f7a8b562fced0d4e16af9d5505abbcd57e6ac57650dc9bcd5f66ab7356164e9cd5a3f685bbbd9ab15d9566ad3aed99abf4d5466ac779cda95f4d58600ad35711aad4d58420a53561502e4d58ac0a93563f8ec4d5b406a1356fc1af8d5cc6aae3563b62d8d5a5338589b31ab1545746ac591d51ab0c29646ac2e64e8a188d5f532bc35792aab0d5dfaab435781aa90d58ed8a7553c1ab1553506ac28cda429c0d58aa2a03562aaeff558614ac9937eab15c36faada7b53eab53ed77aac2ef55eab63c567aac28f51eab0a637baac761d6eab1f2b6baac7bad2eab527b212779d563ffea75585d3b1d562b2e8755853bbed563adebb5584afb6d5619be9b5585f7bad56c6eeab55b4f6b2d56a7da8b5584aebcd56177ab3558f6cb4d563d229355d48cb8d56107aa355851eb0d563da68355bfb5bf55614a6bd558b06b7556141637eaceaaeac55daab895556aaf25559aab154546aad1fb5eaab81a55aaaeb915aaabc3d14aaada5ddcaabc83952aac23e58aab177942aac583df2ab158f5caad6325b2ab77854caac25a5d2ab098554aafce043bd1c955a3f682cdb12ab8f890ba77c5563ee2b1558ae1b45562d2a9155bfb7b85579c8aa155a967b05574c8a81558f69bf95613a6be558ae9b79563ba69e558529bb9563ca6ae558aa9b395616a68e558629bd9561266b6558fd9b5956181696558ac5b99561596a6558659b19562ce686558405be9561a16ba558519b69562d169a558525ba9563e96aa558bf9b295710aa8a558efcbc95617f2b2558bfcb49563ff292558b1bb89563c5ea2558604b09563c1282558551bf1562b46bc55a727b7156165e9c5584cebb156165eac55b4bbb3156159e8c558bb8bd1562a8ab4558fffb515730aa9455847cb91562ef2a4558407b11563d1e8455d10abe15614eab85585a8b6156a1b67d76cc2ac5515d0ab7897542ac349590ab507b294f62157fe2af055c7caac1569c9ed055d722a41561432e0558ba6a81562fc2c0559f1ba0156ba7eff958576afe56e27adf958fe6a7e563b5acae4f7cac301d5f2b0bbd67cafa2542f798f958ba6bde561386))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x80970c6c5825431b164760c6c5d1d031b1e3f7f46c7afd7d1bbae96f46f22353d1bc48d7746f83655d1b9a8d6746deccd1d1bc28d7b46c7aa56d1b08196b46c56cd2d1b1db37346c294d4d1b1e536346c24cd0d1b16737d46da71d751b92e16d46c7814c3b59a8d85c5baa363f16aa8dad1db2a3614a68a8d8aa9bca362b92b28d8f02b4a3614e6928d8af9b8a362d96a28df24c87c43851b566b4146deccdf91b15b35e46c76cdb91b0bb34e46c294dd91b1e535646c554d991b09334646c2b2de91b16735a46c2fcda91b69c74a46dc76dc91b61db5246f26643e21c48db3eea1237901af88d8baaae2363f8ed88d8b13a6236c1a2e88d8ac6aa236f1960a3ae446c5d35111b1f4d7846c270d611b08676846ef195211b15a17046d9f75411b0c536046c594d011b09537f86c754d7e1b17536f86c26753e1b0a537786c794d5e1b15536786c2d4d1e1b1f537b86fa7456e1b0a736b86c23cd2e1b090b7386c552d4e1b1d736386c582d0e1b16cb7d86c7dcd761b084b6d86c75c5361b0b717586c2945561bc80d6586c5d55161b0d117986c7f1d661b08156986c24fd261b1f3f7186c56fd461b0bbf6186c7efd061b0c7f7e86e84357a1b0c276e86e70353a1bae0d7686c30ad5a1b1d7f6686c28ed1a1b093b7a86c79ed6a1b177f6a86d83452a1b73677286c27554a1b08ff6286c5ab50a1b0aff7c86c7ab5721b16ff6c86c7bfd321b1fcd7486c57fd521b0cbf6486c75a5121bc5897886c2afd621b0b236886c7755221b0bd57086c2d741929a10d8aeab04362fa2810d8fa3bf8361552be0d8602b78362e729e0d854cbb83725c23fa4d706c5d359c1b1f4d4706c270dec1b9c0d5b06c30adac1b166b4b06c266dcc1b0a3b5306c79ed8c1be40d4306d8345f41b73675d06c29fdb41b15b14d06c5ab5d41b167f5506c26e5941b1ead4506c25fde41b1fd95906c7f35a41b173f4906c75a5c41bc5895106c20e5841b0b234106d81edf81b16635e06c221db81b092b5a1a67036142aec0d8435ab0363d76cc0d8fdda30362e0ef40d8618ad036169ad40d8f61a503617fa0c8cf206c5d35481b1f4d6206c306d081b0a3b7c06c79ed701b73676c06c5ab5301b0ae97406c7ab5501b33e5059f72037fe7247e2c406c7ffde01bc00d5806effd5a01b1da74806c765dc01b0adf5006ffbd413adc00d8fffa00362b6efff5dd749b1eb7feb1fff6ffaf47d53febe9f577fae9fd55feb084767fac2b1d1feb15c77bfac5c9d6feb0ca76bfac291d2feb1fa773fac27d46389a7f58fffb1fd7ebea87f58fafbefd619bebbf5868bb6fd6162e9bf584e7bafd62b9eabf58bd7b2fd63b3e8bf58b6fbcfd611aeb3f5857bb4fd75c8a93f5b3eeb8fd6c3c6a3f58629b0fd612a683f584cebf7d79742bdf58529b77d62aa69df58f77bb7d63da6adf58599b37d62eaa8df58bf0985bbebeb61e35afae57d5abeb9c650533657d77deae5f5d51aa97d615aec5f58baba17d614aef9f584abae7d62cae9d74ecfac565d33ebbef50f6b7a7d63ffea9f58453b27d6112e89f58bafbc7d619aeb1f5ef72afbd3a3eb1fff48faf7bd5c3eb08a750fac225d83eb175f40fac335dfdeb1ef55f7afaf65b889def58600a7bd63ffeeef5c6baabbd7c5eacef58b20a3bd61322f6f58573adbd63c2ed6f5858ba5bd6192ee6f58acba9bd6b65ec6f58533a1bd7fce2faf585b3aebd62ad6daf58615a6bd63cf6eaf59f10aabd715eacaf58b4aa846315eb17e7797ac5d5565eb17e1697ad68f525eb625320b778bd63ffea2f5fe7ab0bd63ebe82f5c2ba82b5bf9eb1fff5e7ac2855b9ebe3754e7ac337dd9eb0d17567ac273d99eb15cf467ac5ebde9eb1d9f5a7ac235da9eb0af74a7ae4dd5c9eb34ef527ac24ad89eb1fab427ac2badf1eb083b5c7ac78edb1eb0c154c7af6dd5d1eb15a1547ad9f7591eb1753447ac7d4de1eb084b587adeccda1eba0f5487ac7bbdc1eb175564c2683d63ffec0f5844fa03d61222ff758ab2afdd76eeadf758bf2a7dd67c42ef758b5eabdd66c8acf758aaaa3dd61562f7758458828436eeb0c016bbac7dc52eeb15db73bac5f6d4eeb0c2b63bac2cad0eeb082b7dbac5dad76eb6d6f0eb876dd70dca9b758ae4badd6d38eab75ad1db2dd612668b758599bcdd614a6b3758aa9b4dd62b66c1a4c9bac7ffde9c1e375d51aa8dd70aeac3758baba0dd614aefd7584abaf5d62caedd75dd74a75d68c9eed75f8b2ab5d62eaacd75ad1e9fb0b1aeb1fff7abac211d6aeb0ac76abac571d2aeb172772bac329d4aeb0a4762bafeba5717185758aa2be5d61852b9758f7aac993b2eb1f714cbac570dd2eb1db154bac772592eb0b9944baf29d5e2eb0a0d58bac249da2eb090948bac7b65c2eb9a7550bad0b7d82eb1f4d40bac7eedfceb0a7b5f3ac30adbceb0b2b4f3ac2eaddceb0a3b573ac79ed9ceb0c07473af5cd5eceb3e215b3ac5ef5acebe0d94b3adc53dcceb52cf533ac21c58ceb1fb1433ac5bbdf4eb86b55d3adcd9db4eb675f067b669d62a8aea7585ecaa9d768ea0cf6e53ac551514eba475793ac5b6564eb0bd9693ae31d524ebbc75713ac2d1d44ebb619613ae912504eb17557e3adf14d0471bc75d752b71d758ea9c758ababb1d76c321f76d63ad193d98ebb4750bbb631d6158ef4758abbad1d7c1b2d475b8a7a51d610e2e475c35a87ec348eb15d9623afe1d508eb0ac77a5a7e1d61002b8758bb8b61d7af6a987584b0ba1d63ac2a8758480b21d619e288758f88bc1d63da6b0758ae9b41d614a690758aa9b81d62fa6a0758605b01d6159680758519bfed6e3b6bfb58fd8b7ed7df6a9fb5e374a9123df6b175557dac5d359f6b0b3147dad55bdef6bcc155bdac7bb412c9d7b5fe5aa5ed62b86e7b5e15aa9ed62aeac7b5f09aa1ed7c1b2fbb5b8a7aeed610e2dbb58fd8a6ed70d6aebb58bbbaaed71d6acbb5bd99a2ed74b6af3b58b4eaced6113ad3b59f10a4ed66be2e3b58f3da8ed62af6c3b58615a0ed61256fdb58f55af6d61636ddb58f5da76d615d6edb5848dab6d6130ecdb5a93da36d63c32) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x82ad8615bf2b61256bcad8aebb72b62bb69cad8bfdbb2b62af6acadbd99b32b67c428cad9c9bbd2b62f7ab4ad85deb52b62b4294ad8bf2b92b6eb421fe4d256c2b55895bd9f54256d49bd6c59f8ad8fffae2b62aced8ad8adba62b610aee8adfe22ac133515b1fff6456c7b25115b69c77856c24cd615b0b336856c294d215b15537056c7b4d415b15b36056c254d015b1f8b7f96e5cb57e5bcf2d6f96c559d3e5b15b77796c215d5e5bfc455f7a73cb63ffe8f2dfd96bdcb6192eb72d8fafb5cb78a5a0ad6cb96c5ffdce5b1fdf5396c5b5d8e5bde794396d9f75c8c9fb2d8fffaecb7d65adb2d866fa6cb615aad9f4f596c5515565b1fff6596ef4b5165be32d7996c5ebd665bad2d6996c2f65265b6fdd057b78cb7865aa32dc196ab4b3865b0ad563c660cb63bcefd2de2968255b7a5b1fff6e96c5b9d3a5b15cf7696e51942cadad2d8fffb34b70a5a8d2d858bbd4b6173eb52db3eeb54b7ca5a952dd852ab913ca5bd2c15296c2475d981c52d856aafbd30a5b67dd7c96ea1356ec9b92d8600b64b62a8a992d8bffba4b63ffea92d8420b24b63e4e892d84d3bc4b6174eb12d8429b44b6a4de912dd716b84b6d38ea12d8499b04b61666812d8529bf8b62aa6be2d8ad9b78b612a69e2db3eebb8b69c9eb764d716ed8b59c5b1fc74716c3355ec5bc78d4c6a6d8b72c5ad62dc05ca99332c5b7b337316c5f854c5bf04d4e60718b63b62862d8ee4be8b7c79aba2d8521b68b7d45a9a2d85d3a3f33d45bca2d7b666a8b6b5be17e4e516c5515145b922d7916c2895645b08536916c2185c8c9922d8ae1b88b7b85aa22d8fdeb08b61746822d8bd1bf0b6a7debc2dd5e685fbbb85b15c34e16ed0b5d85b1fa35616c218d985b1ddf4616d4fbde85babcd0af76d0b62ffed42ddc16a50b614bee42d84afa90b615aac42d845fa10b68fdaf82dd5e685bbb705b17ff6c16ec0b5305b1fdf7416c5a5d505b08776416c30bd105b1e6f7816c2185cd49b02dc816b40b63c5e8fccc816e80b5c05b159747e6680b76f9ac02d8430a00b69d76ffcdefe6aff372e4aa4ccefe6c75bd23999fcdfc66822fbdf9b080157e6c5e859f9b1da1044063f3610c2f7cda937a06936f9b15456be6c58952f9b0bc573e6c20954f9b1dd963e6c2f650f9b4e2f7de6ecf35779babcd6de6fc8d5379bcbcd75e6e6b54117dabcd8430aba93979bf23545e6c22fde79b47ed3f616cf363aded3cd856aa4f36a7de7ec2f1e6c5515479b174d61e6c5ffd079b1fff7ee6ddbbd7b9ba1cd6ee6c7ef53b9b0ba776e6c565d5b9b1d6f66e6c257d1b9b1ddf7ae6c33356b9b0acd6ae6c7f7d2b9b0cdf72e6ec7354b9b0bd962e6c57dd0b9b08617ce6daaad739b58c96ce6c7b4d339b15d374e6c294d539b155364e6c314d139b0a4b78e6c5c74d005b1cd8430b4736a4de91cdd266b873615aaf154d0e6c5ffd839b1fff40e6e3b35fd9b09a75f66c30bdbd9b0a5f4f66c237ddd9bd2e55766d4fbd9d9b80b90ef763b376d9af6cd8430a1b936d9b15456b66c7d352d9b15c37366f73354d9b0cad6366c79f50d9b097d7d66c768d759b0ba36d66c5e8d359b17a77566c765d559b0a2d6566c34b5159b1f237966c5a8d659b163f6966f8b35259b0bd96f3878b36a7dea2cd856ab0b36133a82cd8bf7bf33610c2bccda937b2c53b99b08614e66eb915d99be64d5666fc8d5999b08bf4666ed335e99bd43552666d3362a8ad4cd85eca533778cae4cda3f685ddb499bf2356266c22fd099b89557f6a7e3362ffeb8cdd066b63363fbe98cd8b37ba337828aa8cdc866b23363b9288cde866bc337a5cab0cdc05c9704ba19bba4d2e09643362ffee0cdd82685b5b419b15456066f0135019be24d7fa6c76c57e9b1dc96fa6f69353e9b974d77a6c5fbd5e9b174f67a6c57bd1e9bfbd57ba6f5d356e9b0bd933a175d3610c2dbd4cba6c5d35ce9b09c353a6f59358e9b1fbd43a6c31f5f69b167d5da6c29ddb69b1e2f4da6c75bdd69b095f55a6c777d969b0bc345a6c308de69b17e159a6c5515a69b086149a6dfdbdc69b52cf51a6c7b4d869b15d341a6c774dfa9b0a535ea6c554dba9b0b534ea6c314dda9b093356a6c5bcd9a9b0a3346a6c5fcdea9b1fcb5aa6c7a7daa9bd94d4aa6f4855ca9b60af52a6f84d58a9b162542a6c2f15f29b08255ca6c2f64d685d94d8aa2a65362ffee94d8fffaa536147ec94daae3a25363d26f14df09aac5362c4ad14d8412a453617b2e14d8afba8536d006c14ddd72a0536123afe4d8527af9363b06de4d8b61a79362e0eee4d8443ab9361856ce4d8495a393618f6f64d8ea6ad93704ca0b4ceb26ee9352c9b08617326d3aed4c9bce456326d65ed0c9ba9197d26eb915c899ba4d8430a6133b49b08014d26c5d35d49b17255526c7c95949b08a54526c7805e49b0b015926c5cbda49b4cef4926e7f94b2f5e24df026a8937f89ac24d8f2ba0937efaab04cfe26eeba5789bb04d6e26c7b5d389b17e17626e6915589b526f6626fc135189bce457a26ea465689bae456a26edd95289b1e917226c7b4d489b1dd36226c294d089b0b537c26c7ecd709b0acb6c26c5fcd20a9984da75dba136fedea84dbd99b21367c6e884de65c9393be09b796f33ee6c1362a8ad04d8614afbd3209b0b750f4f78136166ea04de3eab0353809b16954026e7e35ff1b09af5fc6db9b5bf1b1575055767e37ef1aef8d84afabe36dcdacf8d8aba87a7b1f1b157504cf7de368fdab78ddd74b5e36a4de978d8430b9e363b92a78dc0d291f1b8f1b154543c6c7ffdf71b16d95dc6c5895b71b09c54dc6c2f15d71b082555c6c7765971b0bd945c6f0e35e71bad8d59c6c249da71b0b2749c6c245dc71b0b9f51c6ffbd43eadc38d8fffa0e36138efd8d8ee3af6362bcedd8d85d7a76363caeed8dc7eaafbd35b1b0c0166c6c7dc51b1b1fff7ac6e20356b1b1f816ac6c21052b1b0c4172c6c79854b1b0b6162c6c5d850b1b08e17cc6c5c25731b0c476cc6c5b1d331b0d2774c6c7c9d531b0aa764c6c5a9d131b0ba778c6c5e9d631b0a8168c6c5605231b) (ReplayFast.packedGroup 6 0xc28d744ed876d513b08cd644ef8545113b1ea9784ec7575613b15b3684ed87cd213b0a532897782762d3aa09d844eb0277502a3e20c04ec3005fe3b1f4d5f8ec7905be3b1d474f8ec559dde3b1637578ec7add9e3b1e81478ec2e05ee3b1e2d5b8ec2cddae3b5bed4b8ec22ddce3b1565538ec56358e3bfb1d438ec21853a39fb1d850aaec761222db1dd98ea6c76a4f6eb1d8475aac761856cb1d8655a2c7611b6f31d853294dd3663b1f71698ec2445263b1d4d718eeb095463b4c45618ec7eed063b1e3d7e8ec30ad7a3b0bab6e8ee9164bb4d9d1dc68ebb476a4f6ad1dd612b34762dc2881cc68ec2855ea3b08eb5a8ec33adaa3b16eb4a8ec30adca3b162b528ec2cad8a3b1fbb428ec58edf23b0c3b5c8ec7935b23b0c154c8ed732dd23b0a3d0f2a6a47610eac91dc88e91f1b123b0c2b788ec58ad623b1e7b688ed9d7cd4ed911dfb0eb8477df9aa11d8629b047612a6811d8ba9bf87614a6be1d8aa9b78763ea69e1d8ba5bb8762d96ae1d8425b3876c15e8e1dbd99a3073ec3b60af5b0eeb075ac3b8a1d4b0edeccdcc3b0b8b530ec7e2d8c3b084b430ec294df43b15535d0ec7d4db43b08334d0ec2ccdd43b1753550ec2005943bdc1d0bb8628761002f21d8bb8ac877f7d2d21d8529a487618a6e21d8499a88761716c21dc60ea08761996fc1d8fa9af0763c66dc1d8fd8a707610e2ec1d84a8aef53583b0acb660ec294df7d18c1db8edbeb03e83b0b995a0ee4fb5a83bbae94a0ec3005c83b1f71520ec5515883baf6d420ec2d55f03b17555c0eec075b03b17614c0ec2385d03b1647540ec7f1d903b0c296c4662077c1b2f01dcdba87c43603bdfed680efbfb5203b0a67700ec275d403b0ad7600ec255d003b1f577ff6c595d7fdb464f0aab77fb62ace9fedd8268215bdfdb0c0157f6c7dc59fdb154547f6c2855efdb09115bf6c30a5afdbb04d4bf6c5905cfdb0d0953f6c2c258fdb0c9743f6c765df7db1d815df6c2825b7db17e74df6d1c85d7db17fb55f6c30ad97db0bab45f6c7f6de7db0a3b59f6c2845a7db0c15310664fb62ffee3ed84d3a8fb62d2ec3ed8b6ba0fb7bbdafdedd7b6af7b616aa90cceef6c5ffd80c99ded8bffbb7b63ffeaded8bafb37b63ebe8ded846fbd7b619beb5ed856fb57b62e4e95ed8f93b97b61a2ea5ed858bb17b6136e85ed8adbbe7b6139eb9ed8ae7b67b6175e99ed8bd7ba7b63b3ea9ed85cfb27b7b1da89ed8fffbc7b62b42b1edefb6b47b63b6291edb3eeb87b618a6a1ed8b29b07b612a681ed8ea9bfbb62ea6beed8529b7bb63ca69eed8aa9bbbb616a6aeed8fa9b3bb62be68eed8545bdbb62e96b6ed84e5b5bb63de696ed8599b9bb62d96a6ed8fb9b1bb6109686edb4e3bebb7b5dabaed8baaa7db3b5db1fff4d76c7bbdd5dbf2355576e88d595db7e0d4576d809de5db423f5976f8bb5a5db1fff4976e4dd55459e2ed8aa2a8bb61386c2ed8fffa0bb6123afced84ceaf3b67c42dced8b6fa73b63cf6ecedb8edab3b61856ccede240a33b62ad6f4edf336ad3b616f2d4ed8fbca53b62f1ee4ed8587a93b7a9b2c4edfa3ca13b7a10af8ed8b3aae3b63c1a0b22ec76c5d3531dba2e17476c7d1551db69c76476f94b511db09337876c2ccd61dbae456876c294d21db15537076c56cd41db0a736076c7e2d01db666b7fb6e4b857edb7b33691c77db610c208d6cfb6c7ffddedbf4e173d66bdb62a8acf6d8bffa3db63ffef76ddc96addb7cf5ad76df936a5db63ebee76d846fa9db619bec76d856fa1db6162efb6d8adbaedb62b9edb6d8bd7a6db6173eeb6d846baadb63ddecb6da937a2db7b4daf36dc1b6acdb62dbed36d867ca4db7e46ae36de3c6a8db78932c36d84ce9c2db06db17717eb6c55157adb09c36eb6c7ffd3adb7b3376b6fc8d55adb08bf66b6f1e351adba2357ab6f12656adb7e0d6ab6d809d2adbdbd572b6d08fd4adb6ba162b6cad050adb67dd7cb6c24ad72db0c536cb6c594d32db095374b6c754d52db098764b6c294d12db1e5378b6c554d62db0b5368b6d41d522db15f370b6c5d2d42db09cb60b6c7bcd02db0b337f36c5b2d7cdb1f736f36c79ed3cdb69c77736dc76d5cdb0c2b6736c55ad1cdbe66d7b36c2de56cdb1f796b36c5e3d2cdbdc790587799b61802a66decd6b19b616e2866d8bf2be9b63fcaba6d85b297a43b4db15454d36c2895d4db09255536ed38594db09874536fc8d44f7df26d8aa2ac9b62ffed26d850aa49b73f5ae26d841fa89b62d2ec26d843ba09b6185efc6d8f37af1b614bedc6d84efa71b62daeec6d8ef7ab1b61852cc6dfda2a31b6144af46dff22ad1b62b26d46d85c9a51b62d0ee46d8f43a91b6130ec46d8ac3a11b63b0ef86df232ae1b7e46ad86d8615a61b62c56e86d8495aa1b61656c86d8f95a21b62b42f06dafeaac1b62ad6d06d8aeda41b63d76e06d8fdda81b62c76c06d8afda01b63c56ffad861dafeb63dd6dfad860aa56933f5b1f7177d6c55155f5b085367d6f69951f5b97ad7bd6c555d6f5b0cd56bd6dbbb4117d97adf91aac133cf5b154553d6c5ffd8f5b1fff43d6c5a55f75b8bad5dd6c765db75b083f4dd6c2b7dd75b09d755d6c214d975b0ad5582662eb62a8af3ad8fffaceb7eb5ad3ad8512a4eb6eddee3adc2d6a8eb610a6c3ad866fa0eb6a4defdaddcd6af6b6d38eddad8499a76b61666edad8529ab6b62aa6cdad8ad9a36b612a6fad8fad6c5ffd6b5ba8ad6ad6fe2b52b5bf9ad72d6c7f7d4b5b16d762d6f79e50b5b80b972327e6b73d5ab9adc05ca1b93b35b1f714cd6c7ffdd35b169d54d6cf885935b1e7b44d6c75ede35b364558d6c30ada35b1f2b48d6c55adc35b08db50d6c576d835b172b40d6c2dc5fd5b089f5f56cc545bd5b08b1064467ab62a8aeeadfb56abab6192ecead856ba3ab61852c52cfb56c55156d5be6ad6b56c595d2d5b0c295e9679ab63ee2a6ad8aa2b1ab63e9a86add256beab6184abaad8b12b6ab618529aad8be4baab61052aaad8533b2ab612ae8aad8fabbcab63daeb2ad8644b4ab6a4de92ad856ab8ab611d6a2ad8575b0ab6fe4e)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17ef579eebb659e7b527b479ec33adee7b162b5b9ec2aecb0e9d73d8aa2a5cf62ffee73dd48ea9cf78c5ac73d85aaa1cf62eaafb3de61aaecf7d1badb3dc41ea6cf63bdeeb3d8fe3aacf6166ecb3d8f97a2cf62fcef33d8ff7accf62e9ed33d8b77a4cf6133ae33de904a8cf78dcac33d8430a0cf63b8afd3d847caf4f75c8add3d8bbba74f68a4eed3dd31eab4f7c27acd3ddc9ea34f61856f53d8f3dad4f62d0ed53db713a54f6180ee53d8595a94f614f6c53d8ea6a14f6169af93dc132833bb727b1f4d6c9ec5fed327b0a07749ec5c1d527b7395649ec2ef5127b46df789ed46ed627b641d689ec340d227b1fed0661784f7f36aa13dc11eb04f75c7a813d8615bf8f63f76be3d8bfdb78f6169a9e3da8ddbb8f63e1aea3cd71ec79ed9c7b1687471edb89dec7b0c075b1ec2cadac7b0a7b4b1ec7535cc7bcee505a6698f62bb6c63d85eda18f61856fa3d8495ae8f63cf6da3d8b43a68f6100e6e26f51ec21ad547b1fbb651ef5375147b1fd1791ec7535647b0b4d691ef04d5247bcee5711ec7865447b1587611ec2cac1a35823d8600bf0f63e9abc3d8640b70f610ca9c3d8af2bb0f63fcaac3d8560b30f7487a8c3d8615bd0f63f76b43d8bfdb50f7826a943d85deb90f6103a641cd21ec7d35887b16db421ec79edf07b16875c1ec3395b07b6e274c1ec2075d07b0c07541ec9805907b0b2b760a620f61802f03d8fb8ac0f63e9ad03d8ae1a40f62ffee03de5eea80f63c82c03d8ea3a00f62aceffdd8b1baff763d6edfdd843ba7f763d02efdd8f16abf763ceecfdda9f6a3f76d3daf7dd84ceadf76177ad7dd8bdea5f76a956e7dde904a9f76147ac7dd8571a1f76b996fbdd8531aef76a062dbdd8b43a6f762fe2ebdd8fc6aaf76185663a6e5eec7dc517bb154579eec570d67bb98dd69eeee8c527bb95dd71eec203547bb0b5f61eed98bd07bb41bb7eeec26757bbb0c256eeec29ed3bbb260176eec2cad5bbb086166eec20f51bbb0c077aeeeb9156bbb35f16aeed46ec19ed95dd8600b97763ee2a5ddc718b1776133a85ddd4eebe7762e12b9dd8540b67762b0299ddbf06ba776d01ad8d4d4eec7dc593bb15c344eee9375e3bb1df958eec2fe5a3bb1ff948eec5b9dc3bb0c0950eec782583bb0aa340eec5515fdbb08615f6eeb915bdbb69774f6ec55ddddbb8fd1576ec23e59dbbbadd476ed16ddedbbd6dd5b6ee4b75dd39d6dd8fa6a5b762bb6e6dd85eda9b761856c6dd8495a1b763cf6fadd840395d7b75bb0c016d6ec7d3535bb1d65756ec2d9555bb7085656ec30ad15bb082b796ec79ed65bb0941696ed7adc2d5992dd8600b8b76142aa2dd8bf2b0b762bca82dd8432bf3763f4abcddea6eb737618569cdd8415bb3763fb6acdd851db33763cf68cdd84a0bd376182ab4dd86909fcc3a9bb1eab4a6ec5fadc9bb0b1b29b0693761802c4dd8fb8a13768c9ef8ddd72eae3763f22d8dd8628b797331bb086169727a3761802a8dd8aa2b23762ffe88dd8488bc37726bab0dd84d3b43762d2e90dd843bb8376185ea0dd8f37b037614be80dd8ef7bfd76a7dabf5dadf6b7d7610c29f5df232bbd76184aaf5d9ea0b3d762d3e8f5d8ac6bdd762acab75dd612b5d763a9a975da622b9d7610aaa75d8fddb1d7618f6875d8615bed761256bb5d851db6d7615569b5de9aebad76123aab5de26cb2d761a428b5d8b30bcd761a82b35db1acaf093a6bb88a524ec64d761802e35d8fb8a8d77013ac35deaaea0d761882fd5d8bb0af57611c2dd5d8b84a75763e12ed5d8540ab5762b02cd5d8fe3a3576d01af55dbf06ad577adaad8d4eaaeec5752abb1de772aec753d4abb1daf62aec7cbd0abb5bed7caed9dd572bb0cab6caec2aad32bb16af74aec30ad52bb092b64aec563512bb08eb78aec31edf7c9b15d8600b45763ee2915df32eb85763f22a15d8628b05761a12815d8584bf9762fcebe5dd72eb7976182e9e5d8ac6bb9762aca0bb4d72ec32ed9cbb0abb472ec30adecbb162b5b2ec5fedacbb097b4b2ec7a1ca0e9e65d8fb8a99762b86c65dd12ea1976141afa5d8b77ae9768376da5d8fdda697618f6ea5d8615aa9761256ca5d8415a29761476f25d8f3dac97617b6d25d9f10a497693b2e25dc45287c7b44bb1f71612ec570d04bbd29d7e2ec77e578bb0bf96e2ec5fe538bb1ff9762ec302558bb1e09662ec2a8d18bb174f7a2efce7568bb0c756a2ec2b3d28bb08cf722ec559548bb158d622ee9e7508bb0a157c2ec218570bbe0d96c2efc17530bb0c2b742ec7f6d50bb0a3b642ec305510bba42504aa7c1761802b05d8aa2b4176142a905d8f55b81762fd6a05d858db01763b36805d8aedbfe763f76bf9d857db7e762ff69f9d8bf2bbe762bcaaf9d8f26b3e763a9a8f9d8bdebde763d82b79d8fd2b5e76166a979d869ab9e76184ad534d3cec28558f3b3e2143cec25edf73b157b5dcec2185b73b162b4dcec24add73b163b55cec20ed973b0c1545cef347412a9f39d8600ace76142ad39dcf4ea4e77e33ae39d8b4ea8e76113ac39d9f10a0e766be2fd9d8f3daf67612f6dd9d8abda76763af6ed9d8567ab67610c2cd9d8615a36762c56f59d8495ad6763e56d59d8ab2a56762b1ae59decbaa96762bb6c59d8b1da16761576f99d841dae6762e56d99d8f26a66763bcae99d860aaa67610cac99d849aa2676cd6e0940f8cec7d35633b0acf68cec5595233b158d70ced8cdd433b086160cef65d5033b8c757f4ec5f957d3b15db6f4ee24743bb59e9dd54ebba76d94eae9d8567b3a76142a8e9d8488bda762acab69d8ac6b5a76c74e969d8615b9a761756a69d8fedb1a761476869d849dbea761976ba9d860ab6a763daa9a9d84aabaa76cd6e0a10d54ecf885953b1e7b454ec2b3de53b0c2b594ec5634c74dd29da327a4a77e93ae29d8477a8a7618eac29d8430a0a77583afc9ddb6caf277c1b2dc9db8a7a72763f62ec9d8438ab2770d6acc9dc75aa3277486a8c1cfa4ec5d35693b0cef6a4ec2185293be0d9724ef8275493bf9b5624ec5ddd093b881d7c4ee6a35713b09e16c4edeccd313b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17714181c5515fa07d9035e81c5645ba071d914e81c7bc5da071e975681fc3f59a070bd94681ec8e5ea071d675a81c2ec5aa0708334a81c58cdca070a535281c2d4d8a070b8b4281c5ecdf2077b335c81e86843fd1d9038aa2a640e85dee903f87eaa40e2c4ac9038412a240e3bb2f10385ecac40f9406d103ef01a440f78cae103ff01a840f5c8ac1038efba040e17aeac02ff01c7ef57c070a774c017780f5c069e038fdebb80e14eef002d701ef7f59c070ad54701c570dec07ea035b01eb00dac070ba34b01c5e9dcc071df75301e3f358c07e0d94301ed865f40717555d01c267db4071f114d01fb09513f9ea0385ebaa80f6c32394ee501c7d35140715c37901c597564071ddf6901c7bdd2407ae457101f83654407881d6101e3f350407b6197e01c2a7d780752cf6e01c5b8538070b557601e62342bddac03f801b300f78ca8c03cc01bd00f5c8ab403f772b500e16ce9403867bb900e2aeea40385bbb100e15aa84038b7abe00fb99ab803a327b600e2eaa1776cc01c565dd0071e2f5401c75bd9007095f4401d571d24f9f0038521ac00f0006d00385d3a400e2b2ee0038f17a800e3adec00384afb49f30007bdfd7ffefdff57ffbc62d6ffeeaf353ffb087577feed8655ffbf23567fee07f51ffb17474fe67dff616aab7fd8baab5ff777fa97fdc63ab9ff734eaa7fde2feb1ff63f8e87fd8ba3beff76c32a3fcddfec21d5b7fb89fd4dfee8ff5d7fb8bfd55fef17f597fbc9fd056762ff63ee2f3fd8ae1acff6141ad3fd8f8fa4ff7c1b2e3fdd212a623347fb0c0161fec7dc507fb17617efec2385b119bdfd8600b77f63e9a9dfd8b52bb7f616eeadfddb0cb37f71f9a8dfdf06cbd7f62d5eb5fd8f88b57f616aa95fd8baab97f62dc2a5fdcc46a27f38bfbd1fd42fec21d5f3fbdc2d5cfeeba95b3fb0b554cfee27f5d3fb464f54fec305d93fbe0d97e12627f62e9af1fd8bbbac7f7c1b2849ce8fee07f523fbc1fd70feeaf3543fbf2354fe6707f616aabc74c0feed1d416cdfefd8aa2afbf63beadefd8693a7bf6142eeefd8f0babbf6196ecefd8b5ba3bf63d9ef6fd8f57adbf62b5ed6fd8bcfa5bf62cbee6fd8f2fa9bf795fac6fd8b12a1bf617b2fafde81caebf611eedafdf06ca6bf76c32eafdacbdaabf7ac32b470e57ee97a515fb0ad5797ed193d65fb0aef697ef8bf525fbe0d92cbd78bf62a8aa2fd8eafb0bf7223282fdb4bbbf3f6133abcfdd31eb73f68a4e9cfde372bb3f63b8aacfd847cb33f7f1fa8cfddc9ebd3f61856b4fd8f3db53f62d0e94fd8b8fb93f6dc4ea4fd8603b13f6165684fd853dbd933f1fbae3d5c7ec30adb1fb1fbb4c7ec5fedd1fb7b0f547ec2d3591fb51bb447ee08f5dc79f0fd8ba6ac3f61386d0fd8bffa43f71cfae0fd84e6a83f62b9ac0fd8ecea03f6173aff7d8bceafdf63f3adf7d842ea7df6114eef7d8553abdf62e2ecf7d844ba3df6176ef77d8be7addf618ded77d8fcfa5df63dbee77d8aefa9df62f86c77d8511a1df75cfafb7d8ee4aedf746fadb7d843aa6df610c2eb7d856aaadf68c9ecb7d84f7a2df62eaaf37de722acdf74c8ad37da967a4df63da6e37d8529a85f346fbc57d61bec2f7d06fb08617ebec2b557afb47c76ebec55153afb464f76bec26755afb09ef66bef1b951afb52cf7abec5de56afb08f96abec574d2afb1f8f72bec5c3d4afb1553689a715f7d2fa857d85aabe5f62eaab97d84f7b65f68c9e997d8aba8327bd2fb0c9f54bec218592fb9e7d44bec587de2fb1e7558bed937da2fb0a5348bec55cdc2fb170b50bec562d82fb1fff40bed4fbdfcfb09ef5f3ec5f85bcfb7a1d7322679f63d22ee7df06a8574b5cfb0cd7673ee5f5597598e7d8ba6bd9f62ffeb67dc13eb59f63b9a967d85e6b99f63f7aa67d8ad3b19f6174e867d8f4bbe9f62b2eba7d853bb69f63c5e9a7d8eb7ba9f612beaa7d8eefb29f63fbe8a7de93ebc9f63daeb27dc826b2eb3a4fbcf8d493ef18b5c4fb0b55513ec5d5584fb464f05f7609f61002fc7d8ba6af1f62ffedc7dc3dea71f6164aec7d8b92ab1f63e4acc7d8452a31f62f9af47d84e3ad1f63b8ed47d8f73a51f62bcee47d849ba91f62a9ec47d84d7a11f610def87d8b37ae1f62aded87dd7dea61f7df7ae87d8ed8aa1f63b92c87dc83ea21f616aaf07d8baaac1f62e5ed07defc69193b20fb0ad5703ee7f3540fb08bf603ed4bdd00fb527b7fdee7ef57f7b172f6fdef7e34ea699fbda677aa793df7bf7d563de6bef610eacfbde3dea3ef63b62f7bd8ee4adef699ded7bdf80aa5ef615aae7bd8baaa9ef68c9e172ee3def2eb43cad87bd8400beef62e9abbbd8bffb6ef7b37a9bbd8514baef63c52abbd8494b2ef63c8e8bbd8aa3bcef62cceb3bd84b3b4ef6186e93bd8f1bb8ef6156ea3bd8edbb0ef63f6e83bd863bbf6f615aabdbdd6deb76f63f2e9dbdebeaac133db7b726f05f86b6f7ab7acdbd869ba36f62eaaf5bd8430ad6f6fedee5bceaded193d2b7b15750f9b796f610c21de8d2dec5ffd8b7b157342dec252df37b16595cdee9f5412b1d9bd8400a66f62ee2e9bd8bffaa6f7a57ac9bd8f30a26f612c2f1bd8eb0ac6f6108ed1bd84a3a46f6158ee1bd8ae3a86f6124ec1bd8653a06f63d4efebd8ed3afaf61202debd8678a7af615aaeebde75eabaf62eaa9fb4e75ef1ba51d7ba4497b5ed193d6d7baabd6b5edf5bd2d7b1ed3735ec574d4d7b0a53635ec554d0d7b0c0b7d5ec5c2d757b158b6d5ec2ecd357b72af755efa20412c9aabd8ad0b2af7e57a8abd84308291be57b1545595ec30a55ff1d2bd8400a4af62ee2e2bd8bffa8af7b17ac2bd84c8a0af62b22fcbd8ec8af2f6188edcbd8f33a72f619ceecbd84f3ab2f62c2eccbd8f8ba32f6152ef4bd84cbad2f7d5d2d4bd856aa52f7897ae4bd8ee4a92f7097ae808e25eec13418cd84bd8430be2f6c926b8bd9253965ebb17b1f4d4c5ec570dd17b17ff545efd075917b1db1445ec7725e17bd73d585ec25f5a17b157d485ec2e8dc17b17a3505ec5e9d817b1d97405ec20fdfe7b0ad55f9ee3e35be7bc62d4f9ec5d55de7b) (ReplayFast.packedGroup 5 0x1fff6aa1f790d2a871dd972a1fc50d4a870bd962a1c5b650a8716257ca1c789572870bc56ca1c20953287175f74a1c2e7d528708d764a1e203512870b554c217c50e2a8ab143ef21b450e10a6e042c8a1c5ffdc2871edf50a1c5b5d828715d940a1c7bd5fc8785755f21c2d555ed9de43dd21a790f5c86ee438aecbde0b5c8715456721c7ffd1c870cd77b21c5d5d6c871f976b21c295d2c870c677321c291d4c8708d76321c795d0c8708537d21c5765e839ba438aa2b690e2b869a438fffba90e3b62aa438aecb290fd0868a438512bc90e124ab2438429b490e132692438ec9b890e2ebea2438fafb090e15be82438b93bf10e3e4ebc43868bb710e162e9c4384dbbb10e2b6eac4384e7b310e2b9e8c4385d7bd10e2f5eb4438ecfb510e173e94438531b910e130ea4438495b110e3ffe8443ec21be10e16aab843fa708d3bbb0871fff4c21fd3855ed9e843cef6aa10fc086c843efc1a210e3c4ef0438693ac10e3c2ed0438baba410f33d2cbacf021f0cb540871e476021c551d008709677fc1c7e5d7f071ef565d677e0fe1fa9f838663bbe0e2d8eaf838573b3e0e14ae8f83bb67b2eb3ef071db15bc1c7725af0708614bc1c5515cf0717ff53c1c7ffd8f07d38343c1c7a9df7070a975dc1c7eddb707082f4dc1c317dd70708df55c1e2e0d97070a25723262e0e2a8af383f87eace0e104ae464e9c1c20052707177171c1c551547071fff61c1e660d070717017ec1c7c057b0709616ec1c27c53b0715f176c1c5c9d5b0708a766c1c569d1b071f117ac1c214d6b0787bd6ac1c7b4d2b0715d372c1c2f654b070a5362c1c554d0b070b477cc1eaba573070b8b6cc1c2ecdf20599838aa2ba60e2e9aa98384e1b260e3ffe8983d541bc60e3d9ab18384e6b460e2b9a91838eceb860e1246a1838691b060e154e81838b8bbfa0e112ebe8385dbb7a0e2f9e9e838637bba0e3f3eae838aefb3a0e2ebe8e838429bda0fe1fab6838b12b5a0e17b296838b7bb9a0f7506a68385aab1a0e2eaa868384f7bea0f32fa424edd41d6325b5071e914d41dca8dd507354f34016aa0e3ffeca83f141a2a0e19bef283868baca0e136ed28384e7a4a0e175ee4c8f141c2005450717716141c55150507174d7e41c214d7907fefd6e41f220d39071e297641c24a559070d296641c599d190708377a41c5b356907f0fd6a41c2f6529071dd77241e36f549071de96241c56cd09071db37c41c294d71071e536c41c24cd3107a5bd7441c59cd51071de176de7220e100288838aa2bc20e2e9ab083d181b420e164a90838b92b820e3e4aa0838452b020e3b8e80838f73bfc0e2bcebf03849bb7c0e3c9e9f038aa7bbc0e135eaf038437b3c0e12de8f038ab7bdc0fe1fab7038eecb5c0e17b297038ebbb9c0f3606a7038bb7b1c0f760687038b97bec0e19aadb02dd81c5d555071db038b7a9193b3607d3037581fc1f55607bbe56581c22fd16079fcd7981c5cbd6607087523f674c0e16aa9303866ab8c0f77ca172ed181c20058607))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0x94c3854bb930e3f6ea4c38b37b130e18bec8c2c261c5ffdf1871fff5c61c273db187082f4c61f790dd187f1435461c5b65ef05c8c38aa2a230e2ffef0c38fffac30fea86d0c3841fa430e2d2ee0c3843ba830e185ec0c38f37a030e14beff438f6fafd0e13bedf43846fa7d0e2daeef438614abd0e2a8acf438bffa3d0e142af743c8a1add0e2bb2d7438512a5d0e2b26e74385c9a9d0ffc8ac7438b43a1d0e3d0efb4384c3aed0e2b0edb438ec3a6d0e3deaeb438615aad0e2c56cb438495a2d0e1656f3438f95acd0f5edad3438ab5a4d0e2bb6e3438f5da8d0e3f76c3438b1da0d0e2bf6fd438f15af50e2af6dd43861da750e3dd6ed4385aaab50e2eaacd43860aa350f2b4a1deefaa1c55156a87) (ReplayFast.Prog.seq (ReplayFast.packedGroup 1 0x1fff7161e130d4587ee436161f330d0587f1437e61c5c9d79871f276e61c345d398709b77661c2ebd59871d9f7aa17330e2ffe8cc3c261bd30fdc86b4c38f53b530e134e) (ReplayFast.packedGroup 0 0x12587)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 36 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 100 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 36 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 100) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed314Bank.Shared0.bankLink m sz extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 36 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 100)) (b6 : f 6 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b23 : f 23 = true) (b28 : f 28 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b38 : f 38 = true) (b43 : f 43 = false) (b84 : f 84 = false) (b100 : f 100 = true) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [12, 17, 41, 47, 56, 65, 72, 77, 86, 168, 201] := by
    by_contra hno
    have : (pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 36 ||| neg 38 ||| pos 43 ||| pos 84 ||| neg 100).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 12 : Nat) ||| 2 ^ 17 ||| 2 ^ 41 ||| 2 ^ 47 ||| 2 ^ 56 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 77 ||| 2 ^ 86 ||| 2 ^ 168 ||| 2 ^ 201).testBit k = false
      have h12 : (2 ^ 12 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h47 : (2 ^ 47 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h56 : (2 ^ 56 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h201 : (2 ^ 201 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h12, h17, h41, h47, h56, h65, h72, h77, h86, h168, h201]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 12/2=6 by decide, show 12%2=0 by decide] at ek; simp [b6] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 201/2=100 by decide, show 201%2=1 by decide] at ek; simp [b100] at ek

end Packed314Bank.L0Data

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
theorem Packed314Bank.L0Proof : Packed314Bank.R0.H1 := by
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
  have result := Packed314Bank.L0Data.last (CertH5.Sinz.extAssign p w) (Packed314Bank.L0Data.link m sz extraU0 extraU1 extraU2 extraU3)
  have b6 : CertH5.Sinz.extAssign p w 6 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (6 : Nat) = CertH5.slot 5 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (5, true, false) (by decide)).mp ⟨i, (coord (q i) 5 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b100 : CertH5.Sinz.extAssign p w 100 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (35, false, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 35 (by decide)).mpr hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mpr hs⟩
  exact Packed314Bank.L0Data.block (CertH5.Sinz.extAssign p w) result b6 b8 b20 b23 b28 b32 b36 b38 b43 b84 b100


namespace Packed314Bank.L1Data
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  C5SharedInput.rootMap (Replay.get Packed314Bank.Shared0.bank) (C5SharedInput.unpackIndex 32 0x3783d7a1ddd06ee0cee87b7606dc1add056e8737033740ebb86d7025740cba1a5c1f9d06cec0b38133a1e9d014e0ffe83ff781ff06ff417fa03fc1dfd06fec0bf833fa09fd00fe064e80277038e018e878740c38143a0c1d810707bf41dfa0fec07edf01f602f6827b41dd835da1ced81bf06bf401da1f6c096d057ee1fac02fd0ed6816b03ab439fb0556067e80ab43958195a1f2de072c012d0716818b008b409fb047e001683f3407981b9a05cdc1398039a1ecd0766036680b3600fc1ccd0666813302337e1f4c0f4d01a6835303e343efb07be06c6816340d18351a0c8dc0918111a0f0d0386058680c360d0c010d0f068383000340efbc36f83bea0df502fa00fa87bd602f41cf505be803d07dd406fb83dd06dd416ea03741d7502bac12e802ea06750e3a063af811d021d43f6a0bb41db500dac3af83d6a0eb5035a0d5a82ad7015a0e5a832d40968116a00b583cd01cd4166a03340535e093401350f1a818d068d4146b0e1a03ea80f543ba80baa19d5c13a803aa0d7d056a016a8335604d4057d046a803503d57f03aa01aa875541aa812aa01558395025f418aa017c00550fcae0f9407950dca82e5076541b2b02ca00ca87a540d28352a0295e1c940895004a81c502c54062b0e8a028a8245402281c2a0615c3828182a0815000a0ff283f9607e41be50f3e82f901797c33c813ca01e50772037282b9602e41ce50672803907d941ecb81d906d9406ca1d64056504b2c02c83cca066501320e3287e9786e902e94074a05a409a50f52c1d480d4a1aa5055201528129700520f9283c943648164a03258749034940a4a09240125f868902894044a1c240c250412c00483f8a0fc503e205e280f170ee206e2817143388138a01c587b103b14358a1cc40cc50462f006207a281d143688168a0345835101514348a0a441c450622e04440845002287e103e140f0b0dc201c28761401083e0be0f040e0503028681028141cfb033e0202820141ff037f20bf9c1bf013f21ef9077c037c86be602f81cf9067c81de06de7875e035e40af209780e790d3cc04f038f20c790ddc05dc80ee70edc06dc816e4337013721a7d829f06ae4157200b81f39fe0f380739059c80ce014e41273009c071c818e4347014720239c3870187204390fec07ec81f661bd80bd901ec809f007640db3c35b015b202d90e6c046c803660f581b5905ac80d6075641ab381560256402b206581c590e3ec08b000b20f9903cc0dccf82e6076641b3205981f19068cc0a3012321e19070c030c86867050c0e0c831f408f81832001987fa03fa40fd20be803e906f4f0cf404f4807a43dd01dd206e986ba02ba405d208e81f690db4e087c05690f34839a029a404d306340234801a400f83f53f0fde0ed4836a40b50135206a982aa00aa439521f280f290394e1b2803290294824a004a41c5303140d14808a4085000521fc9e1bc80bc901e48772037240b9304e4036486b2415901f7a0b49c0f7802921bbd0e2406248112608480b8901c4876201627c3d100d121a890e44004487c260f080bbd038486c202c2406138742034240a12090801090f04c1c10341202090e040204f040407f881fc437e017e21df1837c017c433e209f001f10f78e0ef004f10478803c07dc41ee303b80db882dc40ae03ce3f80ef019c408e21bb019b100d8c0d60156202b10e580658822c700580ede836f4366016620331874c034c40a620e3006310518f0e180618816f408601062003187f401f4417a203d01dd106e8e19d009d100e887b403b4415a301680468803441ea00ea3e1b501e51072881940694414a301280e28831441f200f221b91c17203b220d9104c80f4883a4606901a91054880a4012478224002443e220f1007110d88c162006221d11068802888244700880f08818443420142202118704030440822081005e1f8678007843dc20ee01ce10670c09c011c200e101b00eb08158704b000b08198434c004c21c618318001841f421ba00da10f50f0550015083284094001420f2181c80148412421e200e210310e1a200a2101108308020843f8301e00ee08370433801383e01c00ec10cde873003304098304de03a086d04168006821d41c1a80128206410d200520809061c400c41042087e002e07876001604130201801e810740c0d00150202810e40004087c0703800e80878041c000c021a01828007004180208000001ff).1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xe7d077644ce60a4a0f388e9cc2fcc14a115398728864e617e611398539878e60a96163987cc868e609d2123987b486e62387304010a1cc706430730f99081cc2e643fb304190becc672437b3196909ecc3bcc3bb305f30aecc16cc33b30fb308ecc3acc3db304ab0b6cc16ac35b30feb096cc160439b30e550e2c453661e5a046c8c6cc3acc21b3048b0facc16042eb3041107f846d660c02135982e08756615820bd88aacc15cc0b0119598305845661f660a6a8f2cc10042cb304f10d2cc65a424b306110980471660802145982f18616617fe105987a087e660bd2179987b485e2237330e6d09ccc3bcc3b3314290accc2bb4333305b302754466617c61e99820185a660a6a1a99828984a6608da1c99899083a5a293304010c4cc1804213304f10f8cc2bc42e330e410d8cc3c24263305410e8cc122426011519853983a2a32330511088cc18943c3316910cb44586616d20a988d0cc2bb4243305dd0d64470660a9614198f348606614e6101985f9865a23fd30bbb0bf4c165c2e011be9857884fa616aa1de98784857a60b7619e9852d847a6164e1ee982d385ba61f9a0a6c8d74c3bb425d30bfd0541473a615e214e985f1863a60b9a10e9876687da61e121769828986da614f61369856d83e5a3ad30e330209455a61f760f088cb4c3ca43261116982d98186a3cd30a4b0b34c40c432511a698578849a617c61c6985f3851a60c2e1869852d841a61eb61fa982dd85ea61d2e1ba982338520227530bcd0289476a617c615a982d3866a608ce11a9852d87aa61eb616a9874b86aa60c2e12a98289872a61cfa0f828a54c28c41f9918a985aa842a608da1f2982d385ca614b61b2987a384ca6158e1d2982aa82ad22a5316e10736464a6216204f08894c60c41de51e298245858a60b6611308d14c16cc24530eb302c0470a61c8a04128a14c100430530ef30814c2fcc3f9305b30be4c29cc37930eb309e4c152c3b9305810ae4c2c64173119c98ad8847263b121ec987af85b2621921ac9830c82e6225930e510e64c3da4299305f30c64c75242a9110c9852587d2632a2174982d986d26095213498245874223a930fb302d5455260802194982f18452617fe1e4987a0859261ca21a498779849260be61c4982d9851261f6618498255841261fd61f89872a85e2615aa1b89826a84e2609260a7c8ec4c10042b1313f10cc4c3bcc231305f30f44c2fcc2d1305b30d44c3ecc25130a730e44c3acc291304eb0c44c16ac2113054b0f84c3e642e130b990d84c7dc42613041902c04742609e2150985b783fc232130b1d056a4442609e21e098736858260bc61a0982748482615da1c09829e850261e7a1809825e840261fc61ff1876a85fc615b21bf1874483fc227e317b10ef8c16cc2be30a4b0cf8c3aac23e30f990f78c2e642de30e510d78c12a425e31db10e78c3a2c29e30a730c78c2bac21e31e710fb8c10042ee30e6d0db8c178c26e305e90eb8c3d042ae30aed0cb8c14f422e30f3d056a479c608321e408b38c169434e30be30938c2d9c38e317410a38c2d6c30e305330838c2ccc3f630b97028945ec609161bb1872884ec609521db18e98813c22b6304010cd8c13c423630e6d0f58c11a42d63054f0d58c173c256305010e58c3c0429630f990c58c79042163054b0f98c3fc42e630a730d98c12a426630bf30728474c616de153187af83fc2326305110528444c61de60f908f18c2bc42c630fbb0d18c7f441e11123182b6870c6087a1431858f83bb230630ff10818c16cc09151fd1857885f460b4a1bd1852384f461f4e1dd1820a857461c920a6c8ce8c176414b111d1820087b461cda16d1878886b4614a212d187798734617e614d182d98634614e610d1875987d4609d6175182a586d461f32135185cc8754608321551830c8518232a313e10728445460a2205908f28c2d2c2ca30e730585469461da20acc8928c296c17cd1c5187238514615b60a668c28c29540969105187c887e461de6179182f986e460b66139187d9876460956159182d5866461caa0ed488c8c2a8c3d230ea305d845a461de61a91875c84a460b6605ca8e48c2f8c292305bb0c48c29ec21230a5b0f88c2b6c2e2305a70d88c2f9c26230f970e88c11b42a231f4105c1464460b66111187a5878460b961611822c82ce234230af10908c169438230be30a08c12b4302306290808c144c3fc304150bf0c3a5c37c30a5b07c344f860a961de1853982fca2bc30bf90cf0c3ae423c30a2b0f70c29cc1f9516e1877986b8617e612e182d98738614e614e187598638609d610e182a587d8626c2176182ee86d8617ba0aec89b0c3e643ac3116105cc455860a26196187e98105222c304010f30c39b42cc30ae90d30c3ba424c305810e30c2c6415d914618576861860bd205808830c16943f430be30bd0c291c37430b9709d0c10543b430e530289456860ada19a182d38468608ce1ea1852d85a861eb61aa1873384a860c2e1ca18c5083bb229430ee90576462860ada10a185f187c86157a1721875e8160a36430a5b02dd44c8614b605a68e90c2bc42a4305a50c90c2f8c22430fbb0f10c291c2c430b970d10c3c24244305130e10c3b14284304a5020a460860bc6102182da87f0609aa17c1856a86f06086a13c1824987706085a04128ae0c2bc433830be308e0c3eec3d830fa70b60c105c35830b970960c3c243983046d0a60c29b431830b830860c2f343e830bd3028945d0615e21b418dc082f8a268304010ea0c3a2c2a830a730ca0c11cc22830f4f02c047906080216418245869061d16124182d98710614e6144185258610608e6104187cc87e061732178187d48160237030e6709c0c7a0416cd1d8185788560617c61981822d846060ab61e81852d85a0616b61a8182d384a061f761c8185cb8520608da1881853684206165a1f01879685c060a261b0185e683c2226030ff10e80c16042a030e8b0c80c29cc08e51101830b878061eb604668b00c1004340304f10900c3acc3803048b0a00c160430030e6f0800c3a7c1fe1) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x175d82c886d760c22058089aec2f8c3abb0a830aaec154c24f1195d8d0c839b222bb06010f2ec3cb42cbb05290d2ec2e840969125d82d2871760ada145d85f18617616aa105d82a187e76099e179d88fa86e7614f2139d87f2876760bca159d87bc8667614da119d82d387a76174e169d87d386a7614b6129d872d8727616b6149d82dd86276168e109d87a387c76158e171d874b86c761c76131d8773874761576151d82aa86476336a111d8289878761726161d85418687617fa121d8776870760c46141d821186076335a101d824487fb6175e17ed828f86fb61e9e13ed85b7877b61ebe15ed876f867b61fae11ed87ef87bb61eee16ed859786bb6147e12ed85b4873b6088a14ed88b6863b61f4210ed8f6287db616c2176d875986db61e1e136d82d9875b61ee2156d8215865b61ea20ef888b6c13c43cdb15290b36c71b434db0ff10936c3ca422a11c6d8245851b61d16186d82d9841b614e61fad852585eb615961bad857584eb62c321dad887283e622b5b1c190c3c466b615e211ad878487ab61e5a16ad8a9686ab61e1e12ad8300872b63e5a14ad82b8862b616e210ad8760838c23e5b0af10b96c2f24365b0f310996c2ac430a11d2d82d983bca2a5b0aa90c96c2ebc225b055f0f16c17442c5b0fd70d16c147c245b0f4f0e16c3ddc285b0a3f0c16c3c34205b0b610fe6c39c42f9b040b0de6c2c2c279b05b30ee6c39cc2b9b0eb30ce6c13ac239b0b4b0f66c3b7c2d9b0fdf0d66c56d426c112cd8ca687336099e1d8c8a66c2bc4319b05a50866c2f8c3e9b0fe50ba6c3aa4369b05a909a6c3e0c3a9b0f090aa6c2e4c2ed1194d82d28453608061e4d85968593617061a4d85d6849360bca1c4d87bc85136174e184d87d3841361cb61f8d85ad85e361dce1b8d824b84e36336a0ee28ec6c2bc42b1b05a50cc6c6834231b108d0f46c29b42d1b0be50d46c3aa4251b05a90e46c3b8c291b0f090c46c6c84162d108d82d287c3617c6170d82d386c361f4e130d852d8743616b6150d874b86436092e110d8289878361dc6160d82f2862e2341b05a50906c15b4381b0be30a06c47d4301b0fe50806c29b43feb05a70bfac296c37eb0e9709fac144c3beb0b930afac3b0c35d119f585fe83bb223eb056d0f7ac2e0c2deb0f830d7ac62e425eb0a9d0bbc473d61d9a14f582d2863d617c610f58e7487dd60a261775875486dd61e5a129889bac3da43aeb04d10abac2a6432eb1e510738445d60a8a1e758568859d61e9a1a758738849d60b121c758305851d61f660f8a8c3ac292c20eb054b0fdac16cc2f6b0a730ddac122c276b0bf30edac45441fe115b58bb0839b2336b056d08dac2f8c3d6b0b550b5ac184c356b0403095ac2a0c396b0a9d07be452d60b4a18b585ff842d615661f35825983bfa2e6b0fff0d9ac2b7c266b0f0f0e9ac1134147d153585ff878d2326b0ba90787444d61ffe0ade8f1ac2f7c2c6b0bb5072f468d6080212358736870d60bc614358728860d61de6103582f987f5617e617d582d986f561f6613d58539877561d6615d58245867560b9611d5879587b56095616d585d586b5609d612d5854d873561f1614d5876586356165610d582d587d561736175582a586d5624aa13558308875560b02155587b48655615321155830c879561c721655826c869560a7a1624892ac13c438ab0e6d0a2ac178c30ab1695082ac7c543f2b0a4d0bcac3934372b0ed509cac3ef43b2b0aed0acac2e74332b061908cac2a643d2b0b59025c45a561cda1a9582f184a560a7a1c95859e85256097a1895855c84256174a0ad88f8ac13c42e2b0e6d0d8ac178c262b10150e8ac18642a2b10e50c8ac2bb4222b05850f0ac2e942c2b0b450d0ac3ef4242b0fed0e0ac104c282b0ad50c0ac4a941ca91015827887f961cda17e582f186f96153213e5820e8779615da15e585ce867961d7211e58c8c87b96170a16e585d286b9636ca0ff08972c39b439cb0b3f0a72c3cbc31cb1c450247443961cda1f65830c85d96093216a48db2c39b426cb05e30eb2c2a642acb0f690cb2c13a422cb11090f32c2e742ccb0eb90d32c12e424cb04650e32c149428cb0b590c32c104c20cb04cd0fd2c2f542f4b05930dd2c1624274b0575074a47696080215a585cc866961f3211a5820c87a961ed205808b52c2bb4354b0fbd076c44a9609e21ca58736852961dfa18a5875c842960c321f25820c85c9609321b25857684c961f7a1d25876c854960a8a192587f884496085a1e2585ca838d22c4b0fbd0576468961cda122582f18709616721425855c860961cba1025877e87f1615da17c5820986f161fda13c585f68771617aa15c58789867161d260f6488e2c3c441f211ec5820085b160ac21ac5853081602258b0a330eb44731615e214c5886281692318b057d0bbc4431616ce1f458b3885d1616b61b45875484d160b5215688ea2c2bc42a8b05a50ca2c2f9c228b1a690f22c296c2c8b0ea90d22c16a4248b05bb07844711616c214458e0c861161ca210458e1c87e161de6178582f986e160b66138587d9876160b96158582558661609d61185854d87a160b561685872a86a16290a128587f6872161f7a0ad48a42c39b4310b05e30842c2bb43e0b0b9d0b82c1864360b11050982c2a643a0b047d0a82c2d64320b133902094441609e21e0587368581638321a058c3c848161de61c0582f9850160b66180587d98401609161ff9825585fe609d61bf9876584fe616561df982d5857e61caa19f98576847e61daa1ef9856a85be60c321af98c8c84be61fe21cf98254853e60a8a18f987a6843e61db21f79896483a522ef3056d0dbcc2f8c26f304030ebcc2ff42af305130cbcc3bb422f30b970f3cc2d6c16cd167985c1869e63172127982018144a38f30f0d0a3cc17441ce118798278841e61ca21fb98cb485ee61f221bb9825484ee614ca1db987f8856e63cb219b98245846e61ed21eb982d985ae615321ab9856584ae61c720f588e5cc2fb414f914b9852e82a623173056d085cc2e0c3e730f830b9cc2ff43673) (ReplayFast.packedGroup 6 0xf0f08cdc506c3d3705a70b4dc3e9c35370a5b094dc2d6c393705bb0a4dc2d1c31370f47084dc2b1c3e370abb0b8dc155436370b71098dc3dc43a371e1b0a8dc10c432370e41088dc3ac416bd1e1b85788586e30361a1b87848486e17fa1c1b879687cb228371b8302364606e15e2101b82d387fae1f4e17eb852d86fae16b613eb82dd877ae157615eb8784867ae16e211eb879687bae179218a88b75c13c435d705e30975c133439d70e890a75c104c31d7052507b2443ae15e21f6b85aa85dae3de61b6b8b1e84dae0b4e1d6b85d3855ae14b6196b872d845ae0b761e6b82bd859ae1e8e1a6b8563849ae1d2e1c6b852b851ae0aaa186b85bc841ae2d161fab8a2585eae09121bab825484eae1e121dab8796856ae245619ab8275846ae15d61eab82d985aae14e61aab877984aae14961cab8715852ae1d3618ab82c8842ae36161f2b85cc85cae2ee61b2b87f084cae0a721d2b8c54854ae096a192b87b2844ae08061e2b8581858ae23321a2b87c2878f2245704010e15c1804285705a50c15c552c205705b30fe5c3acc2f971d4b0de5c152c27970a730ee5c2fcc2b9705910ce5c6c2c23970fe10f65c18442d9718a90d65c12d4259705810e65c100c29970b030c65c4664219705410fa5c73d42e9705530da5c3904269704e508ae4752e356604008aa5c15b432970ef308a5c292c3c9705910b25c657434970fe10925c17b4389719f50c544512e09e2184b88c58412e1e521f8b87f885e2e09161b8b874584e2e0b661d8b85398562e1496198b857587e0a231718b30b3947a2e084205948b45c3b74351715b50945c13ac39170aeb0a45c16cc31170a730845c3bcc3e170e8b0b85c57cc36170af10985c16943a17056d0a85c1224321704a90885c3c243c1705910b05c3cb434170fe10905c62a4381704b50a05c100c30170bfd0805c46643fe71cf50bf9c3bb437e70e7d09f9c62e43be70ee509ae457ce09e219f387f8847ce1e5218b28f79c6dcc0abd16f3873686bce0bc612f385b1873ce0ac614f38261863ce1e8610f3857687dce0a4604128bb9c4b140bc51b7385bc84dce33061d7385d7855ce2a8619738a99845ce31661e738ada859ce3f661a7382d9849ce1de61c738525851ce30fa18738cae841ce0bd20f988fd9c10042f6704f10dd9c3acc2767048b0ed9c3fc42b6705110cd9c164423670bf30f59c29cc2d67054b0d59c657425670f990e59c2e64296705e90984462ce09e210b3827587cce15d6173382d986cce14e613338779874ce1d161db48a99c1004326705e30899c2ffc3c6704890b19c3d34346715530919c56d438670bdd0a19c13ac30670aeb0819c3bac3fa705b30be9c29cc37a70b7309e9c3dcc3ba70ef30ae9c2e2c33a70eab08e9c2fac3da70aab0b69c15cc35a705910969c395439a706110a69c160431a704950869c2f443ea704c10ba9c175436a7058909a9c3da43aa70a93053e4554e15e2195382d28454e2b861e5382c88594e1fc21a5383088494e2e261c5387868514e16be185387878414e1c5a1f93823685e4e31521b9382d384e4e08061d9385fe8564e14b6199382dd8464e0af61e9382e385a4e0c4e1a93828b84a4e1e121c93823a8524e1562189383068424e0a521f13859283e8a2e270e6d0d89c178c26271d630e89c130c2a270f430c89c6f8c222705b30f09c13ac2c270a9b0d09c657424270aed0e09c104c28270b4b0c09c148c20270a330ff1c39cc2fc70f1b02b146f8e080213e385ff8778e149615e387558678e17d611e387cc87b8e32ba16e3857586b8e1dd612e385398738e16e614e385558638e0ae610e3872a87d8e0b021763824a86d8e1ed21363853e817523ac705a50ab1c2f8c32c71da308b1c3cb43cc7046d0b31c62a434c705a70931c2e9c38c704030a31c296c30c70e5b0831c3a5c3f4704870bd1c144c37470b1309d1c2b1429451da385788568e0b4a19a387848468e37d21ea382dd85a8e16261aa3856284a8e14b61ca387838528e3c4618a382d98428e17161f23852585c8e0c361b2387cc84c8e16c61d2382b48548e1cca192382fc8448e1ea205888f11c10042c4705e30d11c3acc24470a9b0e11c1604284704130c11c125420470bd10fe1c28cc2f8704f50de1c2d8c27870a6b0ee1c3ecc0a3515c387368670e1de611c382f987b0e17e616c382d986b0e1f6612c385398730e095614c382758630e0b5610c382a587d0e1caa174387cc86d0e32ba1343858e8750e0c3a05d48aa1c13c432870f2908a1c12a43c870ff10b21c122c34870e8b0921c16cc38870a730a21c292c30870aeb0821c56d43f070f990bc1c4e0c17311b83871682d7a2707195d0ec1c10642b0705e909a04660e09e21183857c87a0e2a52168389de86a0e377a128387878720e2206148387948620e0952108387f887c0e09161703874586c0e0b66130385398740e1496150382398640e15d61acc8881c2bc43c070b550b01c2d7c34070e2d0901c11b4380705a70a01c2e9c30070fa70801c296c3ffb0e5b0bfec2d6c37fb05bb09fec2d1c3bfb0f470afec2b1c33fb05c708fec189c3dfb0e3b0b7ec2aec35fb0555097ec11d439fb1d7d0a7ec102431fb0591087ec3f843efb06110bbec144436fb04b509bec115429311d7d8578855f60ada197d8784845f615621e7d8956859f60c1a1a7d856e8103224fb0a450e3ec3d3428fb0fd102c4461f609e2107d82c887ef635ba17bd828883fc2377b0aa90e3c44ef608161dbd8585856f60b6619bd8739846f61d661ebd827585af616961acc8d5ec72f4257b0a3d0918472f6259a14bd8771862f61e2e10bd824b87cf61cb6173d85ad86cf61f4e133d8236874f6165a153d8796864f615e2113d8ff482f8a3c7b1cf502a9458f614da1a3d8236848f6165a1cf48e1ec2bc4287b05a50c1ec15b4207b0be30feec62e42fbb0eed0deec144c27bb1da90eeec3e5c2bbb0a6d0ceec2b6c23bb0ea90f6ec16a42dbb0a7b078446b76080212dd8245873761d1614dd82d98637614e610dd877987d7608e6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1e3088f7c29b43ddf046d0b77c570435df06290977c12b420c11cef8205853be161618ef82d9843be1ce61f6f875985dbe09d61b6f85a584dbe2b6a1d4a8eb7c73142adf1d450cb7c760421ad116f8201873d23cdf1a350a9c459be15e21a6f82d2849be17c61c6f82dd851be1d2e186f8784841be154a05128fd7c2ed42f5f1d4507c146ebe0b4a13af85f1876be162e15af824b866be14b611af85ad87abe1d2e16af852385582355f0ee30957c154c395f0f170a57c396c14ad18af82d2842be17ca1f2f858f85cbe0ada1b2f8f0784cbe0b5a1d2f8be7854be147a192f821e844be1dda1e2f85b3858be16b61a2f87dd848be1ede1fce8e17c1804285f0b550c17c17d4205f1e8b077a47f3e09be1f0e8be7c793c279d1bcf87618144a279f056d0ee7c2f8c2b9f0f6f0ce7c137c239f1f0f0f67c16ec2d9f0fbb0d67c29ec259f0a5b0e67c2d6c299f0adb0c67c2f9c219f0b170fa7c2d9c2e9f0f970da7c3b8c269f0ae30ea7c3bb42a9f0a9d0ca7c3b0c229f1b0f07414793e0ada164f85f18693e1ede124f826f8713e3e1e144f82dd8613e14f6104f852d87e3e15b6178f85f386e3e162e138f87cb8763e1dc6158f85718663e1eba118f825187a3e1d06168f85c98144a351f06010947c2d54391f0a910a47c10e4311f0fd90847c3f0417c11f0f827b85c3e086e10b68d87c2b4c0a25130f82518144a3a1f06010a87c1154321f040d0887c168409691e0f8cbb8583e09be140e8d07c125c241f0eed0e07c3f0c1dc5140f821b8603e1ede100f827b877da3fef0b830bfbc3e0c37ef0a9d09fbc3d741dd91df7885b857de0b7619f787dd847de14b61ef785ad85bde17ce1af7858b84bde16ce1cf7895e853de17c618f785c1843de1dc61f77857185dde15a614cc8dbbc17cc26ef14770ebbc3ecc2aef0f8b093b465de2a6e0a3e88bbc10043cef18d90278459de17fe0bde8d3bc4b5c09e1127787a6871de15a205888a3bc100430ef04f1083bc3bcc3f6f0bf30bdbc16cc376f0a7309dbc3acc3b6f048b0adbc142c336f0ff108dbc29c43d6f0e710b5bc14c4356f0ed102c044ade22d2048a8e5bc16d4238914b782da862de1e220a50885bc2bc43e6f113702d245cde0a961b378f3484cde14e61d378794874e22a6f0e8d05af464de1f860eec889bc3aa437ad1e378278858de1d661a378239848de0b661c378539850de1de618378745840de1fe21fd7879485f5e16220a508debc16a41e1113d782788775e09d615d785758675e0b6611d7853987b5e1de616d7874586b5e1ca212d787948735e09520ff08a6bc10f431af0a3d07764435e0b4a1f578a2385d5e0bca1b57857284d5e0a3e1d5787a78555e16de195787af8455e1dbe1e5787eb8595e1fbe1a5787bb8495e16f21c5782d28515e1cda185782b68415e27ce1f978f6285e5e16c21b97875984e5e17661d9782398565e0ae6199787878465e0b661e9787d985a5e14e61a9785b984a5e150a1c9787828525e0a0a189785258425e17961f17826585c5e1dd61b17851f84c5e175e1d1782378545e2b6a191787e28445e1fd21e17874c8585e16d21a1787748485e08b21c1785768505e1e72181782ce8405e09fa1fe7877685f9e17061be7878e8160a27cf0af10ef3c591c2bcf13c70cf3c122423cf04a90f73c489c2dcf0a3f0d73c4d9c25cf0edd0e73c62e429cf0b830c73c724421cf17790fb3c100c2ecf0f090db3c76a429b1136782008759e0c02156785788659e16aa11678a0d8799e0b4e166785d38699e14b61267872d8719e0b76146782bd8619e1e8e1067856387e9e1d2e17a7852b86e9e1e1213a782aa8769e1e5a15a78e538669e09d611a7877587a9e0b6616a785b986a9e1de612a782b98549a394f04010a53c1804314f122b0853c552c3e4f055f0b93c16cc364f0f4d0993c3acc3a4f15c30a93c1644324f0fe10893c18443c4f115d0b13c1604344f054107204489e257a1c2785788509e3172182785c18409e39221fc7820185f1e1e121bc7884685362278f05a50ee3c521c2b8f1e470ce3c28fc238f0b050f63c12142d8f0a850d63c11bc258f0baf0e63c3c3c298f0fe90c63c2aa4218f11470fa3c2e642e8f16190da3c3b74268f0b2f0ea3c62e42a8f0f830ca3c6314170511478c3a813c23c8f15b50c6d4591e23ea1a47876e8491e09c61c478cfd828fa288f115b0c23c147c208f0edf0fc3c3f7c2f0f10870dc3c28fc270f15870ec3c461c2835158782b68661e093a123088c3c16943d0f0be30b43c47d4350f12cd0943c3de4390f0f93086d4521e15d618878a8c857ca210f05a50f83c2f8c2e0f04630d83c3d3c260f0b6f0e83c3d7c2a0f0fd70c83c3ddc220f0b790f03c6e6c2c0f19fb0d03c3b74240f15b50e03c4974280f11f50c03c2bac200f0f930ffdc3de42ff70a730dfdc436c27f70e8b0efdc7b6c2bf704890af9467ee080211fb85ff87bee3d7616fb827586bee15d612fb8775873ee0b6614fb8539863ee16e610fb85c587dee1496177b871586dee1d56137b85f5875ee1d16157b8555865ee1d36117b82b9879ee1732167b87cc869ee2be6127b872a871ee2ee6147b820c861ee0952107b82c087eee2dd617bb82f486eee1ed213bb85a0876ee1e8215bb82c4866ee0baa11bb87a2829f23d770af10b5dc15b435770be3095dc2d54397718db0a5dc1224317704a9085dc7b6c3e7705a70b9dc296c367705bb099dc3d1c3a770ac70a9dc3c2432770555089dc3cb43c77154b0b1dc16cc34770eb3091dc752c3877054b0a1dc29cc30770bf3081dc16443fb70fe10bedc12d437b718a909edc2ff43bb711990aedc3bb433b70f9308edc127424b91edb85f185b6e14da1adb823684b6e2c7a1cdb87c98536e1e5a1be88c6dc550c2ce510db85f187d6e0b4e175b85d386d6e14b6135b872d8756e1d2e155b87738656e336a051288adc147c3cb70f4f0b2dc2dbc34b70f5f092dc3b7c38b70fd70a2dc3f7c30b70f77082dc6af43f370a3f0bcdc43ac37370fa109cdc18043b370b550acdc2d843337) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x48b1a28c2a2c48a305b31c28c3ecc50a30ef31828c2b2c40a30bcb13c84fe461f6e2f9187ab8de463ade048e93c8c39b4772324e115c8c61e467230aed11c8c3a447b23061916704b64609be39909ac8c16944b230fe50b974e646086e2991827b88f82632305e310c8c2a6c7d230f9b094f4ba4615e2369187d3847ba4d230f6f1d48c177c552304cf1948c137c45230b1f1e48c10fc592304371a48c13dc49230a3f1c48c65dc51233f111848c8f84412305b50f374fc460b4a2f1185f28dc461fca140e9388c164476230ef31588c17cc66230bf31188c16cc7a230fb31688c29cc6a23048b1288c172c722304ab1488c13ac62230a9b1088c3e2c7c230ecb1708c2cac6c2305ab1308c2e6c7423054b1508c3954442132118eaf83c3a44233de11e08c1194582304011a08c13c4482305e31c08c1894502305251808c3fc4402304131ff0c13345fc3047d1bf0c164c4fc336a11df0c3b6457c305d519f0c2d04554123e18eb78397a7bc30e6d16f0c93846bc30aed12f0c39b473c33ee114f0c186463c3142910f0c2e741d713ee187368bb860c3236e187b489b861d723ae185ce8166255c30be31970c2b8c45c30ee31e70c3b4c2cbd2ce1875c8d386173a0b989270c3ef471c304e9076c4a386080230e1856c883861eb23f6187aa8bb025ec30e6d1bb0c18644ec30aed1db0c13a456c30fbd19b0c3e6446c30e4b1eb0c152c5ac30fb31ab0c29cc4ac30ecb1cb0c2fcc52c304d918b0c38e40b21216182008f9861cda2e6182698d9861c6a266182ae8e9860a420b949530c3c342de5326188e8870e244c33dc105b14f1861fe22c6187318d186084a246185918e18638520f649430c100460c30e6d1030c10747f430ae917d0c2bb46f430b9d13d0c3e74774329a115d0c160467430bb311d0c11cc7b430fb316d0c29cc6b430bcb12d0c132c73430459079c4a686166231a183088578243430e6d1f50c11745d430b5d05cc4da86099a26a187a28162275431e290d3b4aa861cda32a1828e84e9245430be31e50c100c594317791a50c144c4943057d1c50c8f041d2d28a187798c2860be620a182d98fc861f662f2182558dc860b562721872a82b52764304f11590c39b4664305e31190c3c447a430e511690c3bcc6a4305f31290c16cc72430fb31490c122c62430f4b1090c172c7c430a9b1710c16ac6c4304591310c2ae4744304b91510c1894644305251110c1864784304191610c474468430ff11210c104c70430aed1410c417c604304cd1010c2fb417a93fc185788bf0617c637c1831489f061fa60ea49de0c3c4457830e5119e0c64441de523c1892883e0a7b830e6d16e0c178c6b830b2312e0c3c8c7383041314e0c2d0c15d931c1854683afa4383125107414fb060b6a0e5e9760c2d040b1136c1873889b06151204d49d60c2f8c55830f3b1960c2aec45830ebb1e60c296c59830b5b1a60c2b6c49830e671c60c3a5c51830fa71860c105c418330811fa0c2a5c5e831edf1b804dd06152e1ede93a0c160476830eb315a0c11cc668305b311a0c29cc7a830ef316a0c3a2c2bfd354185f1895060b863941898787ffa52830bff18a0c3ffc428314b51f20c29fc5c8305a51b20c3ffc4c830ab31d20c3ccc0afd2a4187f88c90609a205809120c2d841e1d3c4185b08143a588306011a20c2a4448830b711c20cf60450830aa107b04c1060c02204185788fe0615222f8195c08de060922278187208ee0617923d8095c0c180467030f2111c0c168416e13d8189bf818025b03056d1ac0c2d544b030a9d1cc0c3f0c53030e8318c0c3f9c430306171f40c396c5d030f5b1b40c3c9c4d0304671d40c3f341f592a8185aa8ca061e76228185938f2060b4e2c81858b8d2060ae2248187d68e2061dc62881857a83f3261030afb1040c101c7e030a471780c105c64013701828989c061dc63b0182b68ac0617c63301876188c061f263d0185c98b4061f5a3501874189406155a390187fe8a406154e31018776884061cb605669f00c79a45c030b110b9b4d8060c02260182b88e8061ee22a01825082ec2640305a51100c180c780304a51600cc00468030e831200c67440829380187718a00608a604149800c67fc0b4920018224815c23fff056d0bffc2d9c341d1bff87c884ffe0aca0b908effc2f14082915ff8d3b8394233ff060308ffc129408f11eff85b285bfe34ee1aff895b8398a25ff0eb30e7fc11cc29ff05b30c7fc29cc21ff0ef30fbfc3a2c2eff1a77022846dfe0a8a0f5889bfc2dc43aff0ec102b8455fe09d6197f8575845fe1dd61e7f82d9859fe14e61a7f85b9849fe1de61c7f8745851fe0ae6187f8d3b841fe3d8a0e508fdfc10042f7f0e6d0ddfc1854277f05150edfc2c542b7f0e2f0cdfc15e4237f133f0f5fc3ca42d7f1a770d5fc2a2c257f0fb30e5fc3eac297f0f6b0fef462fe0ada10bf877687cfe1c7a173f873386cfe14b60ae6899fc11443a7f0ef30a9fc17cc327f05b3089fc3ecc3c7f0bab0b1fc2dac347f0a9b091fc16ac387f11df0fef450fe1cda183f8a9c840fe1ed214b88fefc178c2fbf0fff0defc10d427bf0a350eefc2d4c145915df87de8677e321204d888efc2c4430411edf82b685b7e17c61adf857184b7e1dc61cdf82d18537e154618df8de783bb221bf0be30fafc2b8c2ebf0ff50dafc2a8c26bf13a907d64757e0b1a0b5e8aafc2d7c32bf0a8d02af4457e1fb21e5f82dc83a0a2cbf0f9302894697e0ada125f85b38717e092e145f87768617e0b460ae2882fc10043f3f0e6d0bcfc3acc373f04eb09cfc16043b3f0a9505764567e1ffe199f8cbb815fa233f0bbd0f4fc133417a9169f852d86a7e08b60e40894fc134c08251c9f82d28527e17f6189f85238427e082e1f1f8e9085c7e16fa1b1f82e284c7e08721d1f87418547e0b7204148c8fc15b4223f0b170f0fc125c2c3f0a5b0d0fc2d6c243f0e670e0fc105c283f0eed0c0fc3ff41d05101f82f187fbe15aa17ef82498135237df058d057744fbe0b6a0e508ef7c3f4c2e0115ef8830867be095a) (ReplayFast.packedGroup 6 0x3f1905cc4e26626c228998a948c2663c6e20998254839427e33061913b44bc660b4a371987bc89c66165e3b1987888ac6625fe33198f6288c667c023d1989b789c225a3305a51a8cc2a144a330f051c8cc141452330b79188cc3d7c4233157f1f0ccc8645c3322191b0cc12fc4c3336e91d0cc7b1454330f11097f4c8662b6a0a3e910ccb064783336e90e1c4b0663d8a341987598906608e6381982b98a0660b66301985398806616e63fe985c58bfa61c5637e9873589fa60c363be987458afa61d3633e9877588fa634ee3de98bb98b7a609e235e982f1897a61ffe39e985d78a7a608de31e99d54887a6091a3ee985618bba624fa3c609b74cf8044dd313d71d74c2ebc55d32aa902374cba64e120a769174c2bc479d30be31674c28f469d3043d1274c92c471d315a11474c2d9c61d3046d1074c29b47ed30b5b17b4c3eec6ed30b971eb449da67a523b69820c8ada63ee2232899b4c9c240b5d2369878886ffa7ad315ef16b4c18a43bdd3569878887efa4ad32e911cb4c2d6c52d30b6718b4c125c42d3056d1f34c3b8c5cd30ae31b34c9ea44cd334691d34c11b454d30a6d1934cab8444d30e971e34c296c58d30be70ffb4d1a617c6246982d38e1a608ce2869852d8c1a61eb62069874b8fea60c2e2fa982898dea617260f8293d4c2f8c77530ed315d4c2b4c6753046d11d4c440417053da987ea8b6a6163e35a9821f89aa24b53061b1cd4c3c6c535305b318d4c39cc43530eb31f54c13ac5d530b4b1b54c7b1426dd26a99d94859da7553226102b14aaa61cda32a985cc88aa61f323ca9828c85282595305b31a54c29cc49530a4b1c54c11cc3a9528a987798c2a617e620a982d98fca614e62f2987598dca609d6272982a584dba76530bb51594c133c665305df11a848ca64e8204009e94c3aac5a5305ab1a94c16cc4a530fb31c94c122c525305f30aff4c4a6080221298f7f8f8a61ca22e2987798d8a63832262982d98e8a617322a2987cc8c8a61d662229820c8f0a6259205809614c1004685304eb1214c3bac705305b31414c2dcc60530a4b1014c15cc7f93130905cc4bf26161a37c987bb89f264d123bc987eb8af261ebe33c99b8488f2616de3dc999088b726509235c98aaf897266c9239c982d98a726091631c982558872608d63ec982758bb26153636c9872a89b261f6a3ac988ba8ab2609e232c9873688b261fe23cc98a3b8b3260b2234c988bb893261e9238c987648a326159230c9876888326092a3f4990c48bd2614e2374985a689d260c163b4987858ad261f66334985b988d2609e63d4982d58b52614d6354982b5895260936394990048a5261eea31498b798852615da3e4985318b926173a31909b24c10044c9304f11d24c3bcc5493040b1924c164444930e711e24c29c458930ed11a24c2b44489306211c24c3d242601284982008c12609e2204987328fe262ee62f8993888de2615362789874d8ee260b362b8982d98ce2614e6238985b98f62608162d8982398d6260b16258987388e62614e2298983108c6261e922a4090c4c12547d130ed11744c39c46d13195905ba49a260b6a3a899b848aa261ca2328985f988a2614e63c8982858b2261fae348985b7892261ebe388999088a2261ce2308985af88226151a3f0982af8bc2615a214769b84c2aa46421270982788ec260bc62b0994a08cc267162230982c28f42614ca2d0987328d426174a250982a28e426168a2909889a8c42677e22109875a8f8260b6a2e098cbb8d82617fe2609821f8e82658122a0987e78c8261f3e220987bf8f02650120efe9604c177c68130b1f1204c133c701331b1051f4a02617fe300998d882f7a40130fff1ff8c3ef45fe30be91bf8c17544fe31a5102604efc61ca22bf187798cfc60be623f185f98f7c60b662df187d98d7c614e625f187598e7c615e629f182458c7c6089621f187958fbc609562ef185d58dbc609d626f1854d8ebc61f362af187658cbc60b5622f182b58f3c60a962cf19f388d3c61eee24f187af8e3c6080228f182788c3c61cda20f182f18fdc608262f719ab88ddc609c2277185708edc61dc22b7196b88cdc615da2371857e8f5c643420a3496b8c577c1cd935718278895c61fe2397182168a5c61622317182e4885c61dfa21609f38c178c5ce30f5f1b38c104c4ce30f771d38c13c454e30e6d1938c3f5c44e30e551e38c3fc458e328711a38c2b5448e30fbd1c38cf6c415d9287182788c1c61fe220719ed88fec61cda2fb187ff8dec615da27b1882f8eec61f7a2bb1878a8cec6082223b18566841427b6321b10a9c4b6c62cee35b182ef896c6099e39b1858f8a6c6087e31b194a888d42436304011f58c13c45d630e6d1b58c11744d630b9d1d58c297455630f9d1958c50fc456304d31e58c1604596311771a58c1324164124b18a6b815b2716316771458c3ddc61630fd71058c44d47e6338311798c292c6e63054b1398c16cc76630a731598c122c66630bf31198c133c7a6319771698c10fc6a6305df1298ce8c472630b291498cb8c4626326311098c3ad47c633ad10a9a4b8c60ade363182cf869da4c631cb711a84e8c60b4a2a3187288c8c61d6a223182da8f0c6163e2c3191a88d0c617ca24319ac8828fa70633d511418c13ac60630aeb1018c3bac7fa305b317e8c29cc6fa30b7313e8c3bcc77a30b8b15e8c2b2c67a30e8b11e8c15cc7ba338d116e8c2ca46ba30aa912e8c5cd473a322d114e8cbb4463a326d110e8c107c7da30fbf0d3b4bb46169e36d185e7869da4da31cb719684eb461ebe2ad185b78994265a31535166848b4617de3cd185df869da59a30f6f1a68c137c49a30b1f1cc84e34616de28d187288c3460b2220d187af8fd4608022f5183088dd463166275182c08ed4651c22b5187b48cd461c720a9891a8c3dbc5b213d519f288b5461d6a35518a9a895461ebe395185b78854252a305a518a8c3f94315d21519328879ba7ca326911728c3e946ca30b6f11284994634ee3a5182458a9460b66325187798471244a30f5f1e28c69dc58a3)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2e158f6f8d856082a261587518e8561f123600950ac2bc4642b05a5110ac1124782b0e49160ac1054682b0f87120ac291c702b0a5b140ac2d6c602b053b100ac399c7fcb0e9717f2c2aec6fcb049713f2c2b8c77cb1edf15f2c3a8c6c0133e5830088f9615e23de582d28b79617c635e58272897960ba639e582528a79615c631e5858b887961e2e3ee5824b8bb96152e36e5852d89b961cb63ae585ad8ab9615b632e5822d88b9609f63ce582fd8b3961f4e34e5875d893961cb238e587d68a396089230e587b8883961f423f6582508bd961c8237658dac888e24ecb0af11db2c169456cb0be319b2c144c46cb0e971eb2c165c5acb0a5b1ab2c396c4acb0f3b1cb2c3e1c52cb05a718b2c2c5c42cb05871f32c3eb45ccb0ae31b32c11244ccb0e491d32c15c454cb04151932c3fe444cb0a3907524f19615e22c6585f18d19616aa246587848e1960b76286585dd8c1961f762065853d8fe9614b62fa5872d8de9616b627a5856d8ee9614762ba5879d8ce96164e23a582d38f696162e2da5859d8d696154e25a585b38e6961f2e29a59c928c696794a21a5851f8fa9615c62ea587718da966a8226a58f6f8ea96654a2aa59aac83eb2654b0be31152c3b4c15593ca583008b29617c634a585c0892961f0238a5852f8a29615c630a5877188296464a3f2587698bc96155a3725828989c961fea3b2582e18ac96178633258718815c2464b0be31e92c3eb45a4b0f931a92c144c4a4b119115404e496163e29259258828fa624b0af11092c2d247c4b04091712ca1146c4b0f031312c120c744b0a3f1512c2bc4644b05a51112c15b4784b0a3d1612c10f4684b0b1f1212c3bb4704b0e671412c159c604b0b671012c3d9c7f8b04e717e2c296c6f8b0e5b13e2c2d6c778b0f5b15e2c2b6c678b05db11e2c28ec7b8b0f3b16e2c3bec6b8b0f8712e2c151c738b042714e2c2c9c638b05a710e2c10ec7d8b0b7b1762c155c6d8b0afb1362c2e5c758b0fc71562c136c658b30411162ca514798b0fad1662ca314698b04e51262c3f24718b0f251c424a3160c0230c585f18831616aa3f459c028bd160a523745830989d1608663b4587988ad161562334587e688d161ec63d4587208b51614ea35458518895161ee2394585e082fd2528b0af118a2c1694428b0be31f22c3ab45c8b052d1b22c12b44c8b06291d22c10a4548b0a751922c144c448b04151e22c15c4588b3d811a22c114c488b0ac51c22c70bc1c61284585788c116147e2045858f8fe164f0a2f8583148de16085226b893c2c2bc4770b05a515c2cf814670b04e511c2c3f247b0b0f2516c2ce6146b0b166f12c2c296c5501398585f18a6167e0a318587d6886161f263e8585298ba161dc63685858b89a161e2e3a85854b8aa1614b63285872d88a1615b63c85827d8b21617b6348582fd892161d763885872c8a216351e308585b8882161f4222389f82c169c5e0b0ba71b82c3e9c4e0b0a5b1d82c396c560b0b5b1982c3a5c460b0e3b1e82c2aec5a0b04971a82c15c44a0b3d811c82c2b8c520b0ee31882cd504420b0bc307184f8160b4a2e0585f18d816600a260583098e816700a2a0585ad8c816092e220587718f0161f262c0582298d0161f5a24058e2881052700b0fa71402c41841f59300590bc880161f423ff995bc8bfe60c0237f985aa89fe658f23bf987988afe655f233f9858b88fe61e2e3df9824b8b7e6152e35f9852d897e61cb639f985ad8a7e615b631f9822d887e61e4e3ef987d38bbe61d7636f9872089be61f5a3af98a5483dc255f3056d197cc2f8c45f30b551e7cc2b8c59f30ee31a7cc128c49f30ad31c7ccb60451f30eed187cc399c41f30a5b1fbcc3cec5ef30b271bbcc169c4ef30f711dbcca2041f592b7985f18cde616aa237982898f5e65fb22d79874b8d5e61ee22579852d8e5e6164e297982d38c5e6162e248090bcc88e47cf30559173cc2c7c6cf32c79133cc12c474f3046f153cc3c4464f30fe9113cc3f1478f33aa11de04b1e60ada347985f1891e616aa3879935c8a1e655023079852d881e608b63fb987ed8bee60af637b9873389ee61d2e3bb982948aee60a2633b9982088ee609763db9855d8b6e61d7635b9872d896e616b639b9856d8a6e61e4e31b987d3886e6152e3eb987d68bae615c636b994ec83b8a4d730ead1d5cc12b4557305a5195cc2f8c45732fd91e5cc2dc4597305711a5ccf60449730fa11c5cc3d4451732239185cc1564417326391f9cc68445e7305131b9cc3e144e7304c51d9cc3a5c56730597199cc2e5c46730a5b1e9cc396c5a730b5b1a9cc3b6c4a730e871c9cc141c52732c41189cc13e4427304051f1cc11bc5c730f111b1cc3fa443b1263982d28e8e678722a3982e28c8e616fa1aae911cc9c24165d3c3982d28b0e617c634398229890e60b86383985e18a0e6082a30398718880e6088e3fd9872d838ea5fb305a51becc2f8c4fb30f3b1decc2aec57b30ebb19ecc296c47b30b5b1eecc2b6c5bb30e971aecc291c4bb30a971cecce0040a2529d987e68c7660946193690ecc13c47db305e3176cc6ffc6db30ef3136cc17cc75b305b3156cc3ecc65b3048b116cc3d2c79b305cb166cc3e2c69b31a77126cc3fc471b30459146cc12e461b30589106ccef047eb30f5317acc13c46eb305e313accde6476b31bff15acc104c66b30ef311acc133430613d5982b68b56609ba05029aacc3e4c1f99255982298144a72b304cf14acc3d3c62b3043f10accfb047cb30f6f1b2c4b9662b6a25989b2cc3ddc4cb324591d2cc3f7c54b32c59192cc147c44b30b6f1e2cc3b7c73312c5982b78d166173e3058922cc2ffc70b30fef142cc2dfc60b30bff102ccf66417bd3f9982758be6629fe0aea9bccc2a6c4f33059b1dccc16cc57330b7319ccc3bcc4733058b0bbf4f6661fbe2d99828f8d666163e399892cccf80471313999968c8a66616f2319982ef8866609be3e9991a88ba661ebe36998abf89a665e323a99914c8aa66147e32999174895a2453315b51e4cce86459333e011a4cc3e644933) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x35ed9f00897b66e9a39ed89f78a7b61de631ed82f9887b61fe63eed82d98bbb61f6636ed873989bb61d663aed87a58abb6153632ed82d588bb60a563ced87ef8b3b626de34ed9384893b608b238ed87368a3b61e2230ed88e8883b676423f6d85ce8bdb6344a376d857689db61fda246c9db6c3b7464c12b6d82788cdb61de6236d85f98f5b67cda2d6d82d98d5b614e6256d85888e5b61756296d82858c5b6086a216d8264829c27cdb04f11736c3bcc6cdb05f31336c2fcc74db05b31536c3ecc64db0a731136c580478db05ab1636c142c6d81346d85d48f6a248db05e31c36ced3450db05251836c467c0825206d85f68a2827f5b0b2917d6c2aa46f5b1a7713d6c122c775b05b315d6c3bcc675b167711d6c82b463593dad85278b6b60c1e35ad87c7896b6161e39ad87478a6b61fee3f9098d6cb2b4435b0a4f1f56c183c5d5b0f8f1b56c2c3c4d5b0f571d56c3a3c555b0ff71956c3edc455b048f1e56c2ed43add2cad92568d2b67b520ace9256c54d4715b04371456c13dc615b3da918ac482b60b6a23689f96ca5645e5b0f6f1d964dcb62b6a32609396ca2a427dd3b2d82d28acb64b9a332d854288cb61e0a3d2d82828b4b61e9e352d87bb894b616f2392d85b78a4b60802312d93e6884b60ac23e2d85308b8b60a3e362d87af898b61fbe3a2d876f8a8b6147e322d82c0888b62afe3c2d8ada8b0b61d66342d8239890b60b66382d85398a0b61716302d8715880b61cd63fcd830d8bf361d1637cd874d88fa24f9b15351de6c147c579b0f5f19e6c3f7c479b0edf1ee6c2ebc5b9b0a3f1ae6c4f5c5cb125cd82d28e7367e9a29cd853c8c7361ef221cd87bb8fb36459a2ecd8a9a8db360a3e26cd87af8eb3616de2acd87ef8cb361dbe20cc9166c153c799b05cf1666c3d3c699b0fdf1266c3b7c719b30cd1466cd5a41e3d30cd872f883362afe2f189fa6c177c5e9b0f4f1ea64dd360b96274d9aa682f2a769b04f115a6c3e94669b062511a6c44a414a13d4d85b78b5361dbe314c9aa6c16cc4a9b0fb31ca6c3bcc529b0a8b0aff4c536689a214d87bb8f9362a6a2e4d828f8d9361ebe264d87ef8e93616f22a4d87888c93625fe224d9fcc8f1363d8a2c4d9f0084dba689b0f771226c147c709b0f5f1426c3f7c609b0b791026c397c7f1b0af117c6c16946f1b312513c6cf194771b2cf515c6c3c0c671b048311c6ce4947b1b0e6716c6c159c6b1b0b6712c6c3d9c731b04e714c6c296c631b0e5b10c6c2d6c7d1b0f5b1746c2b6c6d1b0edb1346c3cec751b0e7b1546c3bec651b0f871146c169c791b04571646c10ec691b0f7b1246c3fec711b0e871446c161c611b05271046c2a9c7e1b0afb1786c2e5c6e1b0b071386c3f1c761b04db1586c2c7c661b350d1186c10547a1b0f891686c3b145ae9350d82d28943609ca390d85788a4360b4a310d982088436581a3e0d87d68b83648aa360d82248983614923a0d82528a8361ee2320d872c888361f423c0d821c888e2581b06011a06c2f8c481b0ead1c06c3f4c501b05131806c2ab4401b05531ffac28fc5feb05c31bfac2f0c4feb043d1dfac3d8c57eb047519fac13e447eb22f51efacff045beb2ef51afac3ac44beb0e411cfac3c6453eb043118fac3ee443eb05491f7ac178414b12ef583008dbd6152226f585b88ebd67b022af582868cbd61d420f60917ac16c479eb2c4103024b3d668aa34f58756893d6147e38f585788a3d60b4a30f585f1883d66aea3f7583098bdd61da63775857189dd6152e3b758dd78add615b6337587c488dd61d8a3d75875d8b5d6410a0f709abacc6d44aeb2fd91cbacaed452eb0ae318bac3b8c42eb36751f3ac2ab45ceb0b1f123a4d9d60b4a267585f18e9d6094e2a7585538c9d614b62275872d8f1d61f0e2c7582cb8d1d64ab20414923ac2bc470eb05a5143ac3fd460eb0571103ac3e247f6b041517dac3e1c6f6b0a5b13dac399c776b0e970f6f4aed60b4a33b585f188ed6162e3db5824b8b6d614b635b585ad896d61d2e39b585238a6d63bfe051298dac1804436b05a51f5ac13945d6b0b1f1b5acf0d44d6b23351d5ac2d6c556b0ea7195ac3e9c456b0b971e5ac2ab4596b22391a5ac3e84496b37351c5ac2dc4516b0f71185ac437c416b0eb11f9ac10c45e6b169f058b4dcd61e762735875d8ecd614b62b35856d8ccd61cce3740919ac15b47a6b0be3169ac2d9c6a6b0497129ac2b8c726b0ee3149ac84d4626b0b93116a484d617c63e3582898b8d60b2e3635872d898d60b0e3a3585538a8d6155a323585d1888d614723fc09e1ac15b4586b0be31a1ac8754486b05131c1ac6ebc506b0e97181ac165c406b0b971feac2b8c5fab0ee31beac296c4fab0e5b1deac2d6c57ab0efb19eac2f9c47ab05871eeac2a9c5bab0aad1aeac697c4bab0ba31ceac15f453ab0e9d18eac457c7f8121d582b68fb5616fa2ed5946a8db5616b626d585b38eb56092e2ad585718cb561dc622d587618f35634be2cd587768d356155a24d587ae8e356438204a6946ac2e1c61ab0ea7106ac179c7eab041717aac395c6eab0aad13aac3a0c76ab055315aac2f0c66ab0ec311aacd9547aab0ae316aac2c5c6aab191f12aac296c72ab3fc114aacf56462ab060710aac2a1c7cab05b1172ac13e40c0936558578899560b463a5587fa8a9560a06325585dc8895675823c558e4f8b156171205709a2ac2c7c60a9245585f18e1561f4e285585cb84d7a60ab0a3f102acbe547f2b269513b24be560ada379585f189e56179a3b9587d68ae560b4e339587d388e5608ce3d95852d8b65616b6359587ad896561cce3995824b8a6560c2e31958571886561dc63e9585c98ba561d86369589fb83a0a4d2b0af11d4ac2f8c552b3f15194ac174c452b33e51e4ac2b8c592b04971a4ac2a5c492b0b5b1c4ac2b6c512b0fa7184ac3aec412b200107d64fc5615e22f1582d28dc56542a271587d68ec560b4e2b1587d38cc5614ce2315852d8f45616b62d15856d8d4560a76251587338e4561d2e2915855d8c456092e211587238f85615c6) (ReplayFast.packedGroup 6 0x3e6382848b98e0a6e3663879b8998e096e3a63875b8a98e0b6e326387ab8898e15663c6385d48b18e2afe34639fd18918e34ee386387458a18e14e6306382398818e3d8a3fac9fd1c9e8c5f470a371bd1c2ed4732127a395d18ee8e74322f4295d1c56d467470f1111d1cce0c64c13da385548b68e6e4635a3889a8968e0b4a39a398d18a68e1566167698d1c10fc434705df1f51c137c5d4716771b51cea8c4d47061f1e514ea8e69462c229551c100465470e611151c11840b013ca385b08b28e2afe372c9a51c169449470fe51c51c133c51470fdf1851cfc8c41470b1f17914fc8e16c2272c9791ce2f47321372382d289c8e1cda3b2385ff8ac8e528233239c1188c8e08863d23827f8b48e16da352387b68948e15fe392396118a48e1ef2312387578848e16c23e238ad68b88e3832362387798988e17e63a2382d98a88e14e6322387598888e0bd63c2387ee8769258470b611a11c55fc484735ed1ae14e08e2cee2823889a8c08e087e202385b08ff0e4e122fc39fa18df0e717a27c395e18ef0e0bbe35c295e1c169467870fe511e1c3de47b8704cf16e1c14bc665135c39c5e8970e1ede375c9ce1c59dc538705a518e1c960c438721431f61c3ec45d870aa91b61cad0c4d8720c31d61c3cfc55870b3f1961c13bc4587053f1e61ce30c598724c31a61c3de425c924c385b08d372718719771461c93f461870a8d071f4830e16c234bc9fa1c4f5c5e87374d1ba1c52dc4e873d291da1c9c2440852b4382008cd0e1cda2343830a8f50e0a2a2d43858a8d50e1602254382408e50e1e3e29439e208c50e56da14b690a1cb60c7c8726431721c143c6c8730bd11c14990e64223a4391c18a90e089e324387888890e649a3c438abf8b10e670634439ba68910e7a52384393848a10e7f5a304387288810e1de63f8387f98be0e0b663783873989e0e1e963b83854d8ae0e0a5624ec99c1c4bfc3d89238382d28f60e17522c7c96c1c2b3c6b0722dd11ce4960e1faa39839f018a60e1cea318393418860e1e1e3e8382d28ba0e1752368387c68b1f24d07051f1d41c2d84550705a51941cec0c45073f031e41c3f9459070f791a41cc20c490728831c41c10fc79f9288397e482cba610733691041c2e345b613f03821f8bc0e0bbe37038aaf89c0e1ede34dc9d81c110c5607042f1981c187c4607045f1e81c11fc5a0704ff1a81ce40c4a0731c11a6e4e40e0b4a290387f28c40e1d7e21038546875ba7c0705a51701caff46c070f791301c85f474070aa91501c147c64070b611101ca00c78070abf1601c3abc68070e511201c51dc700705450dbb4a00e27ae300397fe8800e095e3ffd9b9689c225ffb2fdd1bfec9c244ffb32611dfecf4a47e792bfd828f8cff61fbe23fd82d28f7f66dfa2dfd85948d7f6175225fd87878e7f663fa29fd927e865da63fb043f10fec177c7dfb0f6f177ec890469b936fd907e89bf651fa3afd87d88abf6155232fd821f88bf659fa3cfd82678ddf259fb0e8d1a7ec567c49fb055f1c7ec89047af928fd99088c3f658fa3dac907ec3b3c7efb05bf17bec9df46efb0b1f199449df664223b7d8abf8adf616c2337d855488df66e5a19769ebecbf245afb0e511abec4f5c4afb3d291cbec6ddc52fb3f3d18bec399453b9217d82d28f9f61fca2e7d821b8e9f26cfb05f7133ecb1f4089d3a7d827b8a9f6226a327d9908889f61fae3c7d87878b1f67b5239589a3ec169448fb0f791c3ec81f4155d287d82eb8c1f6145e207d94548fef639de2fbd87388def64b7a0a7093dec1004777b0eeb15dec521c677b0b7311dec13447b7b057316dec16446b7b062102c0496f6080239bd82c88a6f60c4231bd935e886f61dd63ebd8a438baf616e636bd8268855624d7b04011d5ec56d4557b2f61195ec59cc457b0b991e5ec4dd4597b1a2905254d2f60b6a24bd89eb8d7b2717b0fff145ec54d415bd30bd8287882f60b1a0a9e9f9ec39b45e7b0e511b9ec3bcc4e7b05f31d9ec16cc567b0fb3199ec3acc467b0f4b1e9ec172c5a7b04ab1a9ec106c4a7b0feb1c9ec1164527b0e55189ece8f4427b06111f1ec90f45c7b0a5d1b1ec2bb44c7b0f1510364e8f608022a3d87368c8f617fe223d82c08f0f6092a2c3d856a8d0f6203e1cb8921ec39b4707b0bff141ec12e4607b0b39101ec2e747fbb052502fe4bf762b6a37dd8e1c89f764dba3bdd94ee8af761ca233dd8d3b88f7609163ddd82c58b7760b6635dd85b9897760c3639dd82cd85bca53bb0ef318eec2fcc43bb05b31f6ec29cc5dbb0a9b1b6ec2c6c2de526dd85b28eb762ee62add89f78cb763a5a0a9a916ec123c79bb058d071f4b3762d6e0ff09a6ec3ffc49bb375d1c6ec2ca451bb0aa9186ec2b7c41bb34ad1faec8d445ebb355d024f4dd7670ba275d876e8ed76226a2b5d821b8cd765aba235d82178f57616f23b6c96aec2c7c72b9355d82d28957668da0b0e9caec137c52bb0e6d18aec178c42bb0b791f2ec4f5c5cbb345d1b2ec13dc4cbb1cc51d2ec92c454bb3261192ec290c44bb0e431e2ec2db458bb312902ff4d176167e245d857b8ce7270bb2a9d142ec44d460bb04df102ec2de47f3b13d717cec2c7c6f3b043713cec13dc773b04cf15cecd674673b391d11cec16947b3b048f16cec2ea46159359d85f1896763a8a399d8e628a6761706319d8c5c8867608063e9d82898ba761f2e369d856d89a7614f63a9d885b875ba553b0fff194ec3adc453b05f71e4ec10bc593b045f1a4ec11fc493b0e7f1c4ec2cfc513b1faf184ec7514413b1cc51f8ec16f45e3b0b831b8ec39e44e3b0e511d8ecf4a4563b0bfd198ec100c463b0ef31e8ec70f45a3b05b31a8ec15344a3b04ab0cc84e47676da291d87b78c476099e211d82d28f876403a2e1d9b968d8764e12261d851f8e876315e2a1d92b48c876090a221d85828f0761f5e2c1d85378d0763832241d8e1c8e0761fd2281d87e28c07650c20a98900ec75147fdb1cc517f6c7ebc6fdb18b913f6c2e0c77db05bd15f6c8a8467db04fd11f6c5de47bdb0b2f16f6c17b42209))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 5 0x3fb387ef8bece163e37b39ad989ece7b463bb39f918aece161a33b397e488ece717a3db39f598b6ce15ae39c29ad9c3ad44b6705b51cd9c86cc5367287d18d9cd1f45d6521b3858688d427d67207d073b4bace4a2639909b59c3b7c4d670fdf1d59c147c79652ab391c18cace7b5222b3875a8ecb279670f4f13994b2ce36fe0ff09a59c16d449670b611c59cf80451670b61054c4c2ce17fe20b382e58fcce08362f33859c8dcce7fba04b89399c3f5c76670f771599cf04c66670aa91199c10fc7a6728531699cf68c6a670eb51299c16d4726705df1499cc8cc626704cf1099c2ffc7c670bdf1719c137c6c670f6f1319c2c7c746739911519cfc44147d32338231888ce2cee3c3382678b0ce086e3433858f890ce09ee3833826f8a0ce0c02303385aa880ce46a23fd387b78bf4e7d8237d38fe789f4e398a3bd38ea28af4e0b7633d385dd88f4e1f763dd3823d8b74e14f635d3852d8974e1cb639d385ad8a74e1eb631d3856d8874e16c23ed382d38bb4e1d8e36d3829389b4e0ab63ad385e38ab4e098e32d387cb88b4e0aaa3cd398a98b34e1dba34d385af8934e1c5a38d399a98a34e08ea30d382af8834e3a1e3f5387868bd4e5a263753872089d4e0a823b5396148ad4e4b52221299a9c15b446a721531ea9ce54c5aa70f951aa9c2cd44aa71be70c5f4e54e175a295388b782ad262a7167905f14854e16aa3e5382dd8b94e17763653823d8994e14b63a53872d8a94e1eb6325382d38894e1d8e3c5382638b14e175a345382aa8914e39ea3853820183cd250a70b0d1829c65dc40a739931fc9caa8c5f270eb31bc9c11cc4f2705731dc9c16cc57270a7319c9c2dcc4727061b1ec9c3a6c5b270eeb1ac9c557c4b2715b511094e64e2abe299396898c64e492621938ada8fa4e09d62e9385758da4e1dd6269382d98ea4e14e62a9385b98ca4e0816229387458f24e0ae62c9382008d24e662604f09249c1004712704f11449cd924612705b31049c3acc7e27048b1789c13ac6e2722131389c126c76270b731589c3c2c66270a711189c39c47a270ad1166e4b44e1536351382d98d9224a270b611c89c96a4522728a91889c73bc42270a711f09c39c45c2727bd1b09c56d44c27155f1d09c884c54270a9b1909cb2a41d3522138bb98a982782732111609cc04c68270eb51209c10dc70270f0f1409c13dc470530139eb18804e47c63fe3889a8bf8e2cee37e382d289f8e15663be3827b8af8e1e1e33e39c5e88e0a47c70fd51ef1c10fc5bc705a51af1ca78c4bc716771cf1c2acc226929e394718c78e099e21e38b3b8fb8e226a2ee382d28db8e55c626e383078eb8e17522f629571c169465c719351171cd38c79c7367d1671c55fc4f4534e387878938e09ee38e3826f8ecb251c71a771871c3a2c41c70a731fb1c11cc46c52f6385788dd8e1ffe276385848ed8e16ee2b6382f78cd8e7e5a060e91b1c818c22693d6383008b58e15e2356382d28958e17fe396387ff8a58e0882316385208858e0c12) (ReplayFast.Prog.seq (ReplayFast.packedGroup 4 0xb8f15c5c2a3c67170bf711c5c103c7b170bb716c5c2d5c6b17058f12c5c143c73170ab314c5c2de47825318b82d28862e1ffe3e8b87d88ba2e16f2368b9d4589a2e15660ade9d45c44d45517228b1945c3d7c7115228b87a78f22e42fa2c8b875a8d22e1eee248b87eb8bb32711705a51445cdacc61170e851045c3b5c7e170bd71785c15dc6e170b4f1385c3bbc7617041f1585c103c66170ba91185c6fbc55653d0b85548b42e16c2350b8b3b8942e0802390b82788a42e0b4a310b87ff8842e77e63e0b85408b82e1d02360b82708982e0be23a0b85f88a82e1c6e320b859b8882e156e3c0b82c88b02e1566340b9e598902e1de6380b85f98a02e1ef2300b82d98802e14e63ff3826b8bfce4e1237f3827589fce0a963a729df9c3b7c57e7113519f9c100447e704f11ef9c16945be70e6d1af9c2acc4be70f5f1cf9cfdcc53e7046918f9c29a443e70e691f79c11dc5de7054f1b79c13b44de736b31d79c3de455e70e4f1979cd2cc45e70a991e79c292c59e70e4b1a79c16cc49e70fb31c79c122c51e730b31879c3b2c41e7051116594fdce0a3e2f7382008ddce09e2277382d28edce64e62b7382a88cdce16a2237387788f5ce1dee2d739b598d5ce1ef2257399748e5ce14ee297382388c5ce0816217385858f9ce0b662e7387398d9ce09d6267385a58e9ce2b6a2a7397b082e6264e705a51139c2dbc78e736b31639c3f9468e70f791239c177c70e704cf1439c10fc60e73fb31039c3f7c4471) (ReplayFast.packedGroup 0 0xc12e2cee204b98c58fe2e6f162f8b85bc8f42a6f1705a513c5c3ffc7717)))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 36 ||| neg 38 ||| pos 43 ||| pos 84 ||| pos 100 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 36 ||| neg 38 ||| pos 43 ||| pos 84 ||| pos 100) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  C5SharedInput.rootMap_claims (Replay.init (Packed314Bank.Shared0.bankLink m sz extraU0 extraU1 extraU2 extraU3)) _

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 36 ||| neg 38 ||| pos 43 ||| pos 84 ||| pos 100)) (b6 : f 6 = false) (b8 : f 8 = true) (b20 : f 20 = true) (b23 : f 23 = true) (b28 : f 28 = false) (b32 : f 32 = true) (b36 : f 36 = false) (b38 : f 38 = true) (b43 : f 43 = false) (b84 : f 84 = false) (b100 : f 100 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [12, 17, 41, 47, 56, 65, 72, 77, 86, 168, 200] := by
    by_contra hno
    have : (pos 6 ||| neg 8 ||| neg 20 ||| neg 23 ||| pos 28 ||| neg 32 ||| pos 36 ||| neg 38 ||| pos 43 ||| pos 84 ||| pos 100).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 12 : Nat) ||| 2 ^ 17 ||| 2 ^ 41 ||| 2 ^ 47 ||| 2 ^ 56 ||| 2 ^ 65 ||| 2 ^ 72 ||| 2 ^ 77 ||| 2 ^ 86 ||| 2 ^ 168 ||| 2 ^ 200).testBit k = false
      have h12 : (2 ^ 12 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h47 : (2 ^ 47 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h56 : (2 ^ 56 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h65 : (2 ^ 65 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h72 : (2 ^ 72 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h86 : (2 ^ 86 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h200 : (2 ^ 200 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h12, h17, h41, h47, h56, h65, h72, h77, h86, h168, h200]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 12/2=6 by decide, show 12%2=0 by decide] at ek; simp [b6] at ek
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 47/2=23 by decide, show 47%2=1 by decide] at ek; simp [b23] at ek
  · rw [show 56/2=28 by decide, show 56%2=0 by decide] at ek; simp [b28] at ek
  · rw [show 65/2=32 by decide, show 65%2=1 by decide] at ek; simp [b32] at ek
  · rw [show 72/2=36 by decide, show 72%2=0 by decide] at ek; simp [b36] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 86/2=43 by decide, show 86%2=0 by decide] at ek; simp [b43] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek
  · rw [show 200/2=100 by decide, show 200%2=0 by decide] at ek; simp [b100] at ek

end Packed314Bank.L1Data

set_option maxHeartbeats 1500000 in
open Wedge Q7.OrbitH5 CertH5 in
theorem Packed314Bank.L1Proof : Packed314Bank.R0.H2 := by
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
  have result := Packed314Bank.L1Data.last (CertH5.Sinz.extAssign p w) (Packed314Bank.L1Data.link m sz extraU0 extraU1 extraU2 extraU3)
  have b6 : CertH5.Sinz.extAssign p w 6 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (6 : Nat) = CertH5.slot 5 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (5, true, false) (by decide)).mp ⟨i, (coord (q i) 5 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b23 : CertH5.Sinz.extAssign p w 23 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (23 : Nat) = CertH5.slot 22 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (22, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 22 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (27, true, false) (by decide)).mp ⟨i, (coord (q i) 27 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b32 : CertH5.Sinz.extAssign p w 32 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (32 : Nat) = CertH5.slot 31 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (31, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 31 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b36 : CertH5.Sinz.extAssign p w 36 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (36 : Nat) = CertH5.slot 35 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, true, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (42, true, false) (by decide)).mp ⟨i, (coord (q i) 42 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b100 : CertH5.Sinz.extAssign p w 100 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (100 : Nat) = CertH5.slot 35 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (35, false, false) (by decide)).mp ⟨i, (coord (q i) 35 (by decide)).mp hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  exact Packed314Bank.L1Data.block (CertH5.Sinz.extAssign p w) result b6 b8 b20 b23 b28 b32 b36 b38 b43 b84 b100


theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 :=
  (Packed314Bank.R0.main Packed314Bank.L0Proof Packed314Bank.L1Proof)
