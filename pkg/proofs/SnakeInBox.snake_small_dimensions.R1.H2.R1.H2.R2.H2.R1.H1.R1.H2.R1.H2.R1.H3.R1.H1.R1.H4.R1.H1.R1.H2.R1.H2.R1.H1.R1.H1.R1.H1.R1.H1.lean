import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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


namespace C5Leaf
open Wedge Q7.OrbitH5 CertH5 Replay Replay.Compact

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def s0 : Replay.Store :=
  (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 2) (leaf 130)) (.fork (leaf 469803011) (.fork (leaf 738238467) (leaf 4496334851)))) (.fork (.fork (leaf 738254851) (leaf 4496351235)) (.fork (leaf 2348900355) (.fork (leaf 4496384003) (leaf 2348965891))))) (.fork (.fork (.fork (leaf 4496449539) (leaf 638797008801739530532833755139)) (.fork (leaf 9060786307) (.fork (leaf 9329221763) (leaf 9866092675)))) (.fork (.fork (leaf 10939834499) (.fork (leaf 13087318147) (leaf 9329238147))) (.fork (leaf 9866109059) (.fork (leaf 10939850883) (leaf 13087334531)))))) (.fork (.fork (.fork (.fork (leaf 9866141827) (leaf 10939883651)) (.fork (leaf 13087367299) (.fork (leaf 13087432835) (leaf 13087563907)))) (.fork (.fork (leaf 955748349207967563039883952259) (leaf 1089541)) (.fork (leaf 20342374440963) (.fork (leaf 37934560485379) (leaf 37935634227203))))) (.fork (.fork (.fork (leaf 78582687194285503361908741) (leaf 77524764762243)) (.fork (leaf 81922811273347) (.fork (leaf 90718904295555) (leaf 108311090339971)))) (.fork (.fork (leaf 90719172731011) (.fork (leaf 108311358775427) (leaf 108311895646339))) (.fork (leaf 108312969388163) (.fork (leaf 117273036364967636236304517) (leaf 1105927))))))) (.fork (.fork (.fork (.fork (.fork (leaf 21441483431939) (leaf 39033669476355)) (.fork (leaf 21442020302851) (.fork (leaf 39034206347267) (leaf 79187223900077411688054791)))) (.fork (.fork (leaf 78624276406403) (leaf 83022322917507)) (.fork (leaf 91818415939715) (.fork (leaf 109410601984131) (leaf 83022725570691))))) (.fork (.fork (.fork (leaf 91818818592899) (leaf 91819355463811)) (.fork (leaf 109411541508227) (.fork (leaf 1122313) (leaf 22541129293831)))) (.fork (.fork (leaf 40133315338247) (.fork (leaf 22541129293829) (leaf 40133315338245))) (.fork (leaf 22541666230281) (.fork (leaf 40133852274697) (leaf 40134926016521)))))) (.fork (.fork (.fork (.fork (leaf 110511187370119) (leaf 110511187370117)) (.fork (leaf 118480929112868742923075716) (.fork (leaf 118482109776547054372307076) (leaf 1138699)))) (.fork (.fork (leaf 14844279480323) (.fork (leaf 14844413698051) (leaf 23641312026627))) (.fork (leaf 41233498071043) (.fork (leaf 85221614641283) (leaf 85221748859011))))) (.fork (.fork (.fork (leaf 94018647187587) (leaf 111610833232003)) (.fork (leaf 1155085) (.fork (leaf 42332338626565) (leaf 42333143965709)))) (.fork (.fork (leaf 42334217707533) (.fork (leaf 95118293049477) (leaf 119691183116071077963448452))) (.fork (leaf 119691183188128672001376388) (.fork (leaf 1171471) (leaf 17043571204103)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 25839664226311) (leaf 43431850270727)) (.fork (leaf 25840603766799) (.fork (leaf 43432789811215) (leaf 43433863553039)))) (.fork (.fork (leaf 81605370723245044522893318) (leaf 96217938911367)) (.fork (leaf 113810124955783) (.fork (leaf 113811198697607) (leaf 113811198828687))))) (.fork (.fork (.fork (leaf 120294539230241169366663302) (leaf 120295719821861886777966726)) (.fork (leaf 1187857) (.fork (leaf 9346855575561) (leaf 18143082831885)))) (.fork (.fork (leaf 44531361898505) (.fork (leaf 44532435656713) (leaf 82208726765350394861289480))) (.fork (leaf 82209907356971112272592904) (.fork (leaf 82209907429028706310520840) (leaf 82209907429036952849072140)))))) (.fork (.fork (.fork (.fork (leaf 82209907429036952849072136) (leaf 82209907429036952849055752)) (.fork (leaf 1204243) (.fork (leaf 14844816416771) (leaf 14844950634499)))) (.fork (.fork (leaf 45631544647683) (leaf 85222151577731)) (.fork (leaf 85222285795459) (.fork (leaf 98416693764227) (leaf 116008879808643))))) (.fork (.fork (.fork (leaf 1220629) (leaf 15944596496389)) (.fork (leaf 29139004497941) (.fork (leaf 46731190542357) (leaf 46730922074117)))) (.fork (.fork (leaf 29139004465157) (.fork (leaf 46731190509573) (leaf 46732801187861))) (.fork (leaf 46732801122309) (.fork (leaf 83417800140907063963435012) (leaf 83418980840616371656237074))))))) (.fork (.fork (.fork (.fork (.fork (leaf 83418980840614172431630340) (leaf 86321931657349)) (.fork (leaf 99516339658901) (.fork (leaf 117108525703317) (leaf 99516071190661)))) (.fork (.fork (leaf 117108257235077) (leaf 117110136316053)) (.fork (leaf 122109330011298504329281668) (.fork (leaf 1237015) (leaf 47830836387863))))) (.fork (.fork (.fork (leaf 47830433718279) (leaf 47830836371463)) (.fork (leaf 47832447049751) (.fork (leaf 47832446984199) (leaf 84022336846697872777953286)))) (.fork (.fork (leaf 87421443301511) (.fork (leaf 100615985504407) (leaf 118208171548823))) (.fork (leaf 100615582834823) (.fork (leaf 118207768879239) (leaf 118209782161559)))))) (.fork (.fork (.fork (.fork (leaf 122713866609000723063652486) (leaf 122713866717087114120544390)) (.fork (leaf 122713866717090412655427718) (.fork (leaf 1253401) (leaf 84628054144109948558278664)))) (.fork (.fork (leaf 84122774184073) (.fork (leaf 101715094462601) (leaf 119307817394325))) (.fork (leaf 123318403314792081432674440) (.fork (leaf 123318403422882320981606548) (leaf 123318403422882320981606536))))) (.fork (.fork (.fork (leaf 123318403422882320981590152) (leaf 26)) (.fork (leaf 154) (.fork (leaf 1946378251) (leaf 3959660571)))) (.fork (.fork (leaf 6107144219) (.fork (leaf 3959676955) (leaf 6107160603))) (.fork (leaf 1812094987) (.fork (leaf 3959644179) (leaf 6107127827))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 3959644171) (leaf 6107127819)) (.fork (leaf 698225385127853240133640929290) (.fork (leaf 10671595675) (leaf 10537361555)))) (.fork (.fork (leaf 10537361547) (leaf 12550643867)) (.fork (leaf 10671579283) (.fork (leaf 10671579275) (leaf 12550660251))))) (.fork (.fork (.fork (leaf 14698143899) (leaf 12550627475)) (.fork (leaf 14698111123) (.fork (leaf 12550627467) (leaf 14698111115)))) (.fork (.fork (leaf 14698373275) (.fork (leaf 1015176725534081272640691126410) (leaf 1286173))) (.fork (leaf 51129237069845) (.fork (leaf 85837127663781805736230924) (leaf 88521223397517)))))) (.fork (.fork (.fork (.fork (leaf 86322065875085) (leaf 103914386186389)) (.fork (leaf 121506572230805) (.fork (leaf 121506572230797) (leaf 121508719730843)))) (.fork (.fork (leaf 124527476834463938610626700) (leaf 1302559)) (.fork (leaf 17044242358287) (.fork (leaf 52228882915343) (leaf 86441664369572614550765582))))) (.fork (.fork (.fork (leaf 122606352326811) (leaf 87421577519247)) (.fork (leaf 105014032031895) (.fork (leaf 122606218076311) (leaf 105014032031887)))) (.fork (.fork (leaf 122606218076303) (.fork (leaf 122608365592731) (leaf 125132013540254747425161358))) (.fork (leaf 1318945) (.fork (leaf 35736342749201) (leaf 35736342732817))))))) (.fork (.fork (.fork (.fork (.fork (leaf 35736342700049) (leaf 106113677910169)) (.fork (leaf 123708011454623) (.fork (leaf 106113677893785) (leaf 123708011454621)))) (.fork (.fork (leaf 123708011454617) (leaf 1335331)) (.fork (leaf 54428308889603) (.fork (leaf 54428443107331) (leaf 54428711542787))))) (.fork (.fork (.fork (leaf 124805644050563) (leaf 124805778268291)) (.fork (leaf 124806046703747) (.fork (leaf 124806583574659) (leaf 1351717)))) (.fork (.fork (leaf 29140078370853) (.fork (leaf 24741763391493) (leaf 55528357437477))) (.fork (leaf 29139809902597) (.fork (leaf 55528088969221) (leaf 29140078338053)))))) (.fork (.fork (.fork (.fork (leaf 55528357404677) (leaf 88255274414894044026257412)) (.fork (leaf 99517413499013) (.fork (leaf 125906229502117) (leaf 125905692565637)))) (.fork (.fork (leaf 126943852662114104741478532) (.fork (leaf 126945623585576177102004386) (leaf 126945623549545180858433668))) (.fork (leaf 126945623585573977877397636) (.fork (leaf 30239724216359) (leaf 25841275035655))))) (.fork (.fork (.fork (leaf 56628003282983) (leaf 30239321546759)) (.fork (leaf 56628540153895) (.fork (leaf 56627600613383) (leaf 30239724199943)))) (.fork (.fork (leaf 56628003266567) (.fork (leaf 88859811120685952352403462) (leaf 127005875364007))) (.fork (leaf 127550160255335989672951942) (.fork (leaf 127550160291364786691915910) (leaf 31338833174565)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 31338833174537) (leaf 31338833158153)) (.fork (leaf 89464347790445215167578120) (.fork (leaf 90068884532266470469812234) (leaf 90068884532267569981440010)))) (.fork (.fork (leaf 128759233702948603344208010) (leaf 128759233702949702855835786)) (.fork (leaf 1417261) (.fork (leaf 59926403964965) (leaf 90671650296583557193433100))))) (.fork (.fork (.fork (leaf 90673421184014633310388236) (leaf 90673421238059478307651596)) (.fork (leaf 90673421238059478307602444) (.fork (leaf 130304812884139) (leaf 129361999467265690067828876)))) (.fork (.fork (leaf 129363770408741611182047396) (.fork (leaf 129363770354696766184784012) (leaf 129363770408741611182047372))) (.fork (leaf 129363770408739961713229964) (.fork (leaf 129363770408741611181998220) (leaf 1433647)))))) (.fork (.fork (.fork (.fork (leaf 25841409253391) (leaf 91276186993368266130636814)) (.fork (leaf 91277957943850287122169894) (.fork (leaf 91277957880799342247591950) (leaf 91277957943850287122169870)))) (.fork (.fork (leaf 91277957943850287122137102) (leaf 96218744414351)) (.fork (leaf 131404458746027) (.fork (leaf 131404458745999) (leaf 129966536164050399005032590))))) (.fork (.fork (.fork (leaf 129968307114532419996565670) (leaf 129968307051481475121987726)) (.fork (leaf 129968307114532419996565646) (.fork (leaf 129968307114532419996532878) (leaf 1450033)))) (.fork (.fork (leaf 35737416622097) (.fork (leaf 35737416605713) (leaf 35737416572945))) (.fork (leaf 106114751783085) (.fork (leaf 132504104607919) (leaf 132504104607917))))))) (.fork (.fork (.fork (.fork (.fork (leaf 92487031319406406267060242) (leaf 131177380490087439629828242)) (.fork (leaf 131177380490088539141456018) (.fork (leaf 103915996995733) (leaf 134702859460757)))) (.fork (.fork (leaf 131779851142528144019587220) (leaf 131781917195880447467733156)) (.fork (leaf 131781917195880447467733140) (.fork (leaf 131781917177864399489368212) (leaf 131781917195880447467618452))))) (.fork (.fork (.fork (leaf 1499191) (leaf 105015642841239)) (.fork (leaf 135801968418967) (.fork (leaf 135802505322647) (leaf 132384387839312852956790934)))) (.fork (.fork (leaf 132386453901671256282251430) (.fork (leaf 132386453901671256282251414) (leaf 132386453874649108426571926))) (.fork (leaf 132386453901671256282153110) (.fork (leaf 1515577) (leaf 35737953558569)))))) (.fork (.fork (.fork (.fork (leaf 35737953558553) (leaf 66524816023607)) (.fork (leaf 35737953542185) (.fork (leaf 35737953542169) (leaf 66524816023605)))) (.fork (.fork (leaf 35737953443865) (.fork (leaf 66524816023593) (leaf 66524816023577))) (.fork (leaf 106115288719513) (.fork (leaf 136902151184567) (leaf 106115288703129))))) (.fork (.fork (.fork (leaf 136902151184565) (leaf 136902151184537)) (.fork (leaf 1531963) (.fork (leaf 67624059232283) (leaf 67624193450011)))) (.fork (.fork (leaf 67623924883483) (.fork (leaf 138001394393243) (leaf 138001528610971))) (.fork (leaf 138001260109979) (.fork (leaf 138001260044443) (leaf 1548349)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 35738221977629) (leaf 68723839311925)) (.fork (leaf 35738221912093) (.fork (leaf 68723839311917) (leaf 68723839311901)))) (.fork (.fork (leaf 106115557138605) (leaf 106115557138589)) (.fork (leaf 139101174472885) (.fork (leaf 106115557073053) (leaf 139101174472877))))) (.fork (.fork (.fork (leaf 139101174472861) (leaf 134200063987519584241811612)) (.fork (leaf 1564735) (.fork (leaf 35738356211759) (leaf 69823350956087)))) (.fork (.fork (leaf 35738356146207) (.fork (leaf 69823350956079) (leaf 106115691372719))) (.fork (leaf 106115691372703) (.fork (leaf 140200686117047) (leaf 106115691307167)))))) (.fork (.fork (.fork (.fork (leaf 140200686117039) (leaf 140200686117023)) (.fork (leaf 134804600693310393056346270) (.fork (leaf 64) (leaf 192)))) (.fork (.fork (leaf 4362592317) (leaf 4362592313)) (.fork (leaf 4362592289) (.fork (leaf 8657575999) (leaf 4362575929))))) (.fork (.fork (.fork (leaf 4362575905) (leaf 4362543153)) (.fork (leaf 4362543137) (.fork (leaf 8657575993) (leaf 4362477601)))) (.fork (.fork (leaf 12953575613) (.fork (leaf 12953575609) (leaf 12953575601))) (.fork (leaf 12953575585) (.fork (leaf 12953559225) (leaf 12953559217))))))) (.fork (.fork (.fork (.fork (.fork (leaf 12953559201) (leaf 12953526449)) (.fork (leaf 12953526433) (.fork (leaf 17248559289) (leaf 12953460897)))) (.fork (.fork (leaf 17248559281) (leaf 17248559265)) (.fork (leaf 1109271653573455062324326301856) (.fork (leaf 1597507) (leaf 54430456635395))))) (.fork (.fork (.fork (leaf 54430590853123) (leaf 54430859288579)) (.fork (leaf 54431396159491) (.fork (leaf 124807791796355) (leaf 124807926014083)))) (.fork (.fork (leaf 124808194449539) (.fork (leaf 124808731320451) (leaf 1613893))) (.fork (leaf 46734412161093) (.fork (leaf 55530505183301) (leaf 42336097181701)))))) (.fork (.fork (.fork (.fork (leaf 55531042086981) (leaf 46734412128261)) (.fork (leaf 55530505150469) (.fork (leaf 97926681115941660810297348) (leaf 125908377215173)))) (.fork (.fork (leaf 117111478853765) (.fork (leaf 125907571875973) (leaf 136617030250594996665729156))) (.fork (leaf 136617030286625992707948676) (.fork (leaf 1630279) (leaf 47834058006599))))) (.fork (.fork (.fork (leaf 56630151028807) (leaf 43435608825863)) (.fork (leaf 56630687899719) (.fork (leaf 47833655336967) (leaf 56629748359175)))) (.fork (.fork (leaf 47834057990151) (.fork (leaf 56630151012359) (leaf 56630687883271))) (.fork (leaf 118211393167559) (.fork (leaf 127007486189767) (leaf 113812943986823)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 127008023060679) (leaf 137221566956385805480247430)) (.fork (leaf 137221566992417901034094726) (.fork (leaf 1646665) (leaf 48933166964805)))) (.fork (.fork (leaf 99135754527527676485877828) (leaf 99135164195684672269221896)) (.fork (leaf 99135754491495030974873608) (.fork (leaf 99135754527527676485877768) (leaf 99135754527527676485861384))))) (.fork (.fork (.fork (leaf 128106595147973) (leaf 110514274869385)) (.fork (leaf 128106595147913) (.fork (leaf 137826103698209809360273604) (leaf 137825513366366805143617672)))) (.fork (.fork (leaf 137826103662177163849269384) (.fork (leaf 137826103698209809360273544) (leaf 137826103698209809360257160))) (.fork (leaf 99740291233317385788735498) (.fork (leaf 138430640403998419151503498) (leaf 1679437)))))) (.fork (.fork (.fork (.fork (leaf 59928551710789) (leaf 42336231399437)) (.fork (leaf 59928820162629) (.fork (leaf 59929625501773) (leaf 59929625468997)))) (.fork (.fork (leaf 51132458639373) (leaf 59928551661581)) (.fork (leaf 100344827939109294114947140) (.fork (leaf 100344237589254090412032012) (leaf 100344827885064449117683724))))) (.fork (.fork (.fork (leaf 100344827939109294114947084) (leaf 100344827939107644646129676)) (.fork (leaf 100344827939109294114897932) (.fork (leaf 1695823) (leaf 61028197556295)))) (.fork (.fork (leaf 61029271330891) (.fork (leaf 100949364644900102929465414) (leaf 100948774286038799349235726))) (.fork (leaf 100949364581849158054887438) (.fork (leaf 100949364644900102929432590) (leaf 131406606508239))))))) (.fork (.fork (.fork (.fork (.fork (leaf 131406606491847) (leaf 122609439662223)) (.fork (leaf 131405532684431) (.fork (leaf 139639713815582235803861190) (leaf 139639123456720932223631502)))) (.fork (.fork (leaf 139639713752531290929283214) (leaf 139639713815582235803861134)) (.fork (leaf 139639713815581685712470158) (.fork (leaf 1712209) (leaf 44535523155985))))) (.fork (.fork (.fork (leaf 44535388905489) (leaf 123709085573321)) (.fork (leaf 132505178595529) (.fork (leaf 132506252353743) (leaf 132506252353737)))) (.fork (.fork (leaf 140243660158007591654981776) (.fork (leaf 102158438020455122562727954) (leaf 140848787191137255437123730))) (.fork (leaf 140848787191138354948751506) (.fork (leaf 1744981) (leaf 51133264076883)))))) (.fork (.fork (.fork (.fork (leaf 48933972369477) (leaf 51133264076821)) (.fork (leaf 64327135043605) (.fork (leaf 102762974726248130400632900) (leaf 102762974708232082422267924)))) (.fork (.fork (leaf 102762974726246480931749908) (.fork (leaf 134705007206597) (leaf 121510330671253))) (.fork (leaf 134705007206549) (.fork (leaf 141453323896930263275028676) (leaf 141452438435198677238186132))))) (.fork (.fork (.fork (leaf 141453323896930263275028628) (leaf 141453323878914215296663700)) (.fork (leaf 1761367) (.fork (leaf 52232775720983) (leaf 65426915254343)))) (.fork (.fork (leaf 65426780905495) (.fork (leaf 103367511432038939215151174) (leaf 103366625961301253300994070))) (.fork (leaf 103367511405016791359471638) (.fork (leaf 103367511432038389123694614) (leaf 135804653084887))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 135804653068487) (leaf 122609976533143)) (.fork (leaf 135804653068439) (.fork (leaf 142057860602721072089546950) (leaf 142057860602721072089546902)))) (.fork (.fork (leaf 142057860575698924233867414) (leaf 1777753)) (.fork (leaf 48934106603593) (.fork (leaf 48934106603545) (leaf 66526426882121))))) (.fork (.fork (.fork (leaf 48934106505241) (leaf 66526426865737)) (.fork (leaf 48933972287513) (.fork (leaf 119311441764553) (leaf 123709622493385)))) (.fork (.fork (leaf 136904298930389) (.fork (leaf 123709622493337) (leaf 136903762026649))) (.fork (leaf 136904298930377) (.fork (leaf 123709622395033) (leaf 136904298930329)))))) (.fork (.fork (.fork (.fork (leaf 136903761928345) (leaf 1794139)) (.fork (leaf 67626206978075) (.fork (leaf 67626341195803) (leaf 67626072694811)))) (.fork (.fork (leaf 67626072629275) (leaf 138003542139035)) (.fork (leaf 138003676356763) (.fork (leaf 138003407855771) (leaf 138003407790235))))) (.fork (.fork (.fork (leaf 1810525) (leaf 68725718556749)) (.fork (leaf 51132995575837) (.fork (leaf 68725718491165) (leaf 105181121531399715726983196)))) (.fork (.fork (leaf 139103322218709) (.fork (leaf 123709890928797) (leaf 139103322218653))) (.fork (leaf 143871470688569400049107100) (.fork (leaf 1826911) (leaf 69825364418639))))))) (.fork (.fork (.fork (.fork (.fork (leaf 52232641437727) (leaf 69825364353055)) (.fork (leaf 123710025162959) (.fork (leaf 140202833862871) (leaf 123710025162911)))) (.fork (.fork (leaf 140202833862863) (leaf 123710025097375)) (.fork (leaf 140202833862815) (.fork (leaf 140202699514015) (leaf 144476007398866557538582686))))) (.fork (.fork (.fork (leaf 144476007394360208863641758) (leaf 123710025212113)) (.fork (leaf 145080544100153216969933008) (.fork (leaf 145079400388508748315492512) (leaf 145080544100153216969932960)))) (.fork (.fork (leaf 145080544100153216969867424) (.fork (leaf 145080544100153216701431968) (leaf 145080544100152117189804192))) (.fork (leaf 98) (.fork (leaf 226) (leaf 6913040483)))))) (.fork (.fork (.fork (.fork (leaf 7181459523) (leaf 7718330435)) (.fork (leaf 7718330403) (.fork (leaf 6644326435) (leaf 876496006111077417330701516834)))) (.fork (.fork (leaf 15504023779) (.fork (leaf 15772459235) (leaf 16309330147))) (.fork (leaf 15369789603) (.fork (leaf 15772475619) (leaf 16309346531))))) (.fork (.fork (.fork (leaf 15504007363) (leaf 15504007331)) (.fork (leaf 16309379299) (.fork (leaf 15772442819) (leaf 15772442787)))) (.fork (.fork (leaf 16309313731) (.fork (leaf 16309313699) (leaf 1193447346517305449837751713954))) (.fork (leaf 1876069) (.fork (leaf 59930162520101) (leaf 64328209031237)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 55531981545509) (leaf 107598678076773038304034852)) (.fork (leaf 130307766132963) (.fork (leaf 134705812644067) (leaf 128108474425541)))) (.fork (.fork (leaf 134706081079523) (leaf 130307497681093)) (.fork (leaf 130307497681061) (.fork (leaf 134705544192197) (leaf 134705544192165))))) (.fork (.fork (.fork (leaf 125909316706469) (leaf 146289027247455171178430628)) (.fork (leaf 1892455) (.fork (leaf 65428391780451) (leaf 61029808365607)))) (.fork (.fork (leaf 65427854876743) (.fork (leaf 56631493189671) (leaf 108203214782563847118569510))) (.fork (leaf 131407277777123) (.fork (leaf 135805324288227) (leaf 128108608643271)))))) (.fork (.fork (.fork (.fork (leaf 128108608643239) (leaf 135805726941411)) (.fork (leaf 131407143526599) (.fork (leaf 131407143526567) (leaf 135805190037703)))) (.fork (.fork (leaf 135805190037671) (.fork (leaf 146893563953245979992965286) (leaf 136905372803303))) (.fork (leaf 132506789404873) (.fork (leaf 136904835915977) (leaf 136905372803301))))) (.fork (.fork (.fork (leaf 132506789388489) (leaf 136904835899593)) (.fork (leaf 136905372803273) (.fork (leaf 147498100627510491568734376) (leaf 1925227)))) (.fork (.fork (leaf 67627280851043) (.fork (leaf 67627415068771) (leaf 67627146567755))) (.fork (leaf 67627146567723) (.fork (leaf 138004616012003) (leaf 138004750229731))))))) (.fork (.fork (.fork (.fork (.fork (leaf 138004481728715) (leaf 138004481728683)) (.fork (leaf 1941613) (.fork (leaf 68726792429645) (leaf 59930162339885)))) (.fork (.fork (leaf 68726792233005) (leaf 110016824881924623630630956)) (.fork (leaf 139104396091621) (.fork (leaf 132507057823917) (leaf 139104396091565))))) (.fork (.fork (.fork (leaf 148707174052606756505026764) (leaf 148707174039094307952623788)) (.fork (leaf 1957999) (.fork (leaf 69826438291535) (leaf 69826438291503)))) (.fork (.fork (leaf 61029808201775) (.fork (leaf 69826438094895) (leaf 110621361578709332567834702))) (.fork (leaf 110621361578709332567834670) (.fork (leaf 110620845065368920025317422) (leaf 140203907735783)))))) (.fork (.fork (.fork (.fork (leaf 132507192058063) (leaf 132507192058031)) (.fork (leaf 140203907735759) (.fork (leaf 140203907735727) (leaf 132507191861423)))) (.fork (.fork (leaf 140203773452495) (.fork (leaf 131407143362735) (leaf 140203773255855))) (.fork (leaf 149311710749391465442230446) (.fork (leaf 149311710744885116767158446) (leaf 132507192107241))))) (.fork (.fork (.fork (leaf 132507192107217) (leaf 132507192107185)) (.fork (leaf 132507192074449) (.fork (leaf 132507192074417) (leaf 132507057856721)))) (.fork (.fork (leaf 132506789224625) (.fork (leaf 149916247450678124873580752) (leaf 149916247450678124873580720))) (.fork (leaf 149916247450678124873384112) (.fork (leaf 149916247450678124604948656) (leaf 149916247450677025093320880))))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1990771) (leaf 67627817787491)) (.fork (leaf 67627683438675) (.fork (leaf 138005152948451) (leaf 138005287166179)))) (.fork (.fork (leaf 138005018599635) (leaf 138005018599603)) (.fork (leaf 2007157) (.fork (leaf 68727597867109) (leaf 68727597867061))))) (.fork (.fork (.fork (leaf 66528306045013) (leaf 112434528969722038816768052)) (.fork (leaf 139104933028069) (.fork (leaf 139104933028053) (leaf 139104933028021)))) (.fork (.fork (leaf 136905641205973) (.fork (leaf 136905641205941) (leaf 136905641074869))) (.fork (leaf 139104664461525) (.fork (leaf 139104664461493) (leaf 151125025727869210456785108)))))) (.fork (.fork (.fork (.fork (leaf 2023543) (leaf 69827109511255)) (.fork (leaf 69827109511223) (.fork (leaf 66528440279127) (leaf 66528440148023)))) (.fork (.fork (leaf 69826975162455) (leaf 65427854778423)) (.fork (leaf 140204444672231) (.fork (leaf 140204444672215) (leaf 140204444672183))))) (.fork (.fork (.fork (leaf 136905775440087) (leaf 136905775440055)) (.fork (leaf 136905775308983) (.fork (leaf 151729562424653919393988822) (leaf 151729341059218685667492022)))) (.fork (.fork (leaf 151729562420147570182111414) (.fork (leaf 2039929) (leaf 66528440393785))) (.fork (leaf 136905775554793) (.fork (leaf 152334099125940578825339096) (leaf 152334099125940578825339064))))))) (.fork (.fork (.fork (.fork (.fork (leaf 152334099125940578825207992) (leaf 152334099125940578019901624)) (.fork (leaf 152334099125939478508273848) (.fork (leaf 122) (leaf 250)))) (.fork (.fork (leaf 8389615707) (leaf 8255332443)) (.fork (leaf 8255332411) (.fork (leaf 8255266907) (leaf 8255266875))))) (.fork (.fork (.fork (leaf 935920755438411884356153589818) (leaf 17114833147)) (.fork (leaf 16980599027) (.fork (leaf 16980599019) (leaf 16980598971)))) (.fork (.fork (leaf 17114816755) (.fork (leaf 17114816747) (leaf 17114816731))) (.fork (leaf 17114816699) (.fork (leaf 16846315755) (leaf 16846315739)))))) (.fork (.fork (.fork (.fork (leaf 16846315707) (leaf 16846250203)) (.fork (leaf 16846250171) (.fork (leaf 16846119099) (leaf 1252872095844639916863203786938)))) (.fork (.fork (leaf 2072701) (.fork (leaf 68727732084829) (leaf 68727732019293))) (.fork (leaf 114852675792886373586534460) (.fork (leaf 139105067245805) (leaf 139105067245789))))) (.fork (.fork (.fork (leaf 139105067245757) (leaf 139105067180253)) (.fork (leaf 139105067180221) (.fork (leaf 139105067049149) (leaf 153543024963568506460930236)))) (.fork (.fork (leaf 2089087) (.fork (leaf 69827243729007) (leaf 69827243728991))) (.fork (leaf 69827243663455) (.fork (leaf 69827243663423) (leaf 115457138711701987074490430)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 140204578889967) (leaf 140204578889951)) (.fork (leaf 140204578889919) (.fork (leaf 140204578824415) (leaf 140204578824383)))) (.fork (.fork (leaf 140204578693311) (leaf 154147487882384119948886206)) (.fork (leaf 70927023808577) (.fork (leaf 70926889590849) (leaf 141304358904001))))) (.fork (.fork (.fork (leaf 141304358772929) (leaf 141304224686273)) (.fork (leaf 141304224555201) (.fork (leaf 141303956250817) (leaf 141303956119745)))) (.fork (.fork (leaf 141303419248833) (.fork (leaf 4210947) (leaf 4235779))) (.fork (leaf 4243715) (.fork (leaf 4268551) (leaf 4276483)))))) (.fork (.fork (.fork (.fork (leaf 4301323) (leaf 4309251)) (.fork (leaf 4334095) (.fork (leaf 4342019) (leaf 4366867)))) (.fork (.fork (leaf 4227333) (leaf 4243717)) (.fork (leaf 4210951) (.fork (leaf 4260103) (leaf 4210959))))) (.fork (.fork (.fork (leaf 4260111) (leaf 4227345)) (.fork (leaf 4260113) (.fork (leaf 4292881) (leaf 4227349)))) (.fork (.fork (leaf 4243733) (.fork (leaf 4260119) (leaf 4276505))) (.fork (leaf 4325657) (.fork (leaf 4210971) (leaf 4243739))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4292891) (leaf 4325659)) (.fork (leaf 4342043) (.fork (leaf 4227357) (leaf 4243741)))) (.fork (.fork (leaf 4210975) (leaf 4260127)) (.fork (leaf 4227365) (.fork (leaf 4243749) (leaf 4210983))))) (.fork (.fork (.fork (leaf 4260135) (leaf 4227369)) (.fork (leaf 4260137) (.fork (leaf 4276521) (leaf 4358441)))) (.fork (.fork (leaf 4210987) (.fork (leaf 4292907) (leaf 4309291))) (.fork (leaf 4227373) (.fork (leaf 4243757) (leaf 4358445)))))) (.fork (.fork (.fork (.fork (leaf 4210991) (leaf 4260143)) (.fork (leaf 4325683) (.fork (leaf 4243781) (leaf 4227401)))) (.fork (.fork (leaf 4260169) (.fork (leaf 4276553) (leaf 4309321))) (.fork (leaf 4342089) (.fork (leaf 4211019) (leaf 4292939))))) (.fork (.fork (.fork (leaf 4309323) (leaf 4227405)) (.fork (leaf 4243789) (.fork (leaf 4342093) (leaf 4211023)))) (.fork (.fork (leaf 4260175) (.fork (leaf 4211027) (leaf 4325715))) (.fork (leaf 4227413) (.fork (leaf 4243797) (leaf 4211031))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4260183) (leaf 4227421)) (.fork (leaf 4243805) (.fork (leaf 4211043) (leaf 4243811)))) (.fork (.fork (leaf 4276579) (leaf 4358499)) (.fork (leaf 4243813) (.fork (leaf 4211047) (leaf 4227437))))) (.fork (.fork (.fork (leaf 4243821) (leaf 4211055)) (.fork (leaf 4260207) (.fork (leaf 4227445) (leaf 4211067)))) (.fork (.fork (leaf 4292987) (.fork (leaf 4358523) (leaf 4227453))) (.fork (leaf 4243837) (.fork (leaf 4211071) (leaf 4260223)))))) (.fork (.fork (.fork (.fork (leaf 4407683) (leaf 4432411)) (.fork (leaf 4440451) (.fork (leaf 4465183) (leaf 4473219)))) (.fork (.fork (leaf 4497955) (leaf 4505987)) (.fork (leaf 4530727) (.fork (leaf 4538755) (leaf 4563499))))) (.fork (.fork (.fork (leaf 4440453) (leaf 4424073)) (.fork (leaf 4473225) (.fork (leaf 4505993) (leaf 4424077)))) (.fork (.fork (leaf 4440461) (.fork (leaf 4489613) (leaf 4407695))) (.fork (leaf 4456847) (.fork (leaf 4489615) (leaf 4424085))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4440469) (leaf 4473237)) (.fork (leaf 4407703) (.fork (leaf 4456855) (leaf 4473239)))) (.fork (.fork (leaf 4424089) (leaf 4456857)) (.fork (leaf 4473241) (.fork (leaf 4522393) (leaf 4538777))))) (.fork (.fork (.fork (leaf 4407707) (leaf 4440475)) (.fork (leaf 4489627) (.fork (leaf 4538779) (leaf 4424093)))) (.fork (.fork (leaf 4440477) (.fork (leaf 4489629) (leaf 4407711))) (.fork (leaf 4456863) (.fork (leaf 4489631) (leaf 4424101)))))) (.fork (.fork (.fork (.fork (leaf 4440485) (leaf 4407719)) (.fork (leaf 4456871) (.fork (leaf 4473255) (leaf 4407723)))) (.fork (.fork (leaf 4489643) (.fork (leaf 4506027) (leaf 4424109))) (.fork (leaf 4440493) (.fork (leaf 4489645) (leaf 4407727))))) (.fork (.fork (.fork (leaf 4456879) (leaf 4489647)) (.fork (leaf 4555183) (.fork (leaf 4407731) (leaf 4473267)))) (.fork (.fork (leaf 4522419) (.fork (leaf 4424117) (leaf 4440501))) (.fork (leaf 4473269) (.fork (leaf 4407735) (leaf 4456887)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 4473271) (leaf 4440509)) (.fork (leaf 4407743) (.fork (leaf 4456895) (leaf 4489663)))) (.fork (.fork (leaf 4424129) (leaf 4456897)) (.fork (leaf 4489665) (.fork (leaf 4522433) (leaf 4555201))))) (.fork (.fork (.fork (leaf 4424133) (leaf 4440517)) (.fork (leaf 4473285) (.fork (leaf 4407751) (leaf 4456903)))) (.fork (.fork (leaf 4473287) (.fork (leaf 4424137) (leaf 4456905))) (.fork (leaf 4473289) (.fork (leaf 4506057) (leaf 4407755)))))) (.fork (.fork (.fork (.fork (leaf 4440523) (leaf 4489675)) (.fork (leaf 4506059) (.fork (leaf 4407759) (leaf 4456911)))) (.fork (.fork (leaf 4489679) (.fork (leaf 4538831) (leaf 4489681))) (.fork (leaf 4407763) (.fork (leaf 4473299) (leaf 4522451))))) (.fork (.fork (.fork (leaf 4424149) (leaf 4440533)) (.fork (leaf 4473301) (.fork (leaf 4456919) (leaf 4424157)))) (.fork (.fork (leaf 4440541) (.fork (leaf 4489693) (leaf 4407775))) (.fork (leaf 4456927) (.fork (leaf 4489695) (leaf 4424161))))))) (.fork (.fork (.fork (.fork (.fork (leaf 4456929) (leaf 4489697)) (.fork (leaf 4522465) (.fork (leaf 4538849) (leaf 4407779)))) (.fork (.fork (leaf 4440547) (leaf 4473315)) (.fork (leaf 4506083) (.fork (leaf 4555235) (leaf 4440549))))) (.fork (.fork (.fork (leaf 4407783) (leaf 4473321)) (.fork (leaf 4424173) (.fork (leaf 4440557) (leaf 4489709)))) (.fork (.fork (leaf 4407791) (.fork (leaf 4456943) (leaf 4489711))) (.fork (leaf 4424177) (.fork (leaf 4456945) (leaf 4489713)))))) (.fork (.fork (.fork (.fork (leaf 4506097) (leaf 4424181)) (.fork (leaf 4407799) (.fork (leaf 4456951) (leaf 4473335)))) (.fork (.fork (leaf 4424185) (.fork (leaf 4456953) (leaf 4473337))) (.fork (leaf 4522489) (.fork (leaf 4555257) (leaf 4407803))))) (.fork (.fork (.fork (leaf 4440571) (leaf 4489723)) (.fork (leaf 4522491) (.fork (leaf 4555259) (leaf 4424189)))) (.fork (.fork (leaf 4440573) (.fork (leaf 4489725) (leaf 4407807))) (.fork (leaf 4456959) (.fork (leaf 4489727) (leaf 1204235)))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 1138707) (leaf 10200743947)) (.fork (leaf 10201686040) (.fork (leaf 286731) (leaf 1335307)))) (.fork (.fork (leaf 1138723) (leaf 1335435)) (.fork (leaf 11543085067) (.fork (leaf 11543863340) (leaf 11677319179))))) (.fork (.fork (.fork (leaf 11678081070) (leaf 12080021515)) (.fork (leaf 12080734260) (.fork (leaf 12214255627) (leaf 12214951990)))) (.fork (.fork (leaf 483339) (.fork (leaf 1531915) (leaf 1138747))) (.fork (leaf 1532043) (.fork (leaf 548875) (leaf 1597451)))))) (.fork (.fork (.fork (.fork (leaf 1138755) (leaf 1597579)) (.fork (leaf 13422362635) (.fork (leaf 13422911560) (leaf 13825064971)))) (.fork (.fork (leaf 13825564750) (leaf 14227767307)) (.fork (leaf 14228217940) (.fork (leaf 745483) (leaf 1794059))))) (.fork (.fork (.fork (leaf 1138779) (leaf 1794187)) (.fork (leaf 15033171979) (.fork (leaf 15033524320) (leaf 876555)))) (.fork (.fork (leaf 1925131) (.fork (leaf 1138795) (leaf 1925259))) (.fork (leaf 16107044875) (.fork (leaf 16107266160) (leaf 942091))))))) (.fork (.fork (.fork (.fork (.fork (leaf 1990667) (leaf 1138803)) (.fork (leaf 1990795) (.fork (leaf 16643981323) (leaf 16644137080)))) (.fork (.fork (leaf 10200743955) (leaf 10201751576)) (.fork (leaf 286739) (.fork (leaf 1335315) (leaf 1204259))))) (.fork (.fork (.fork (leaf 1335443) (leaf 11543085075)) (.fork (leaf 11543928876) (.fork (leaf 11677319187) (leaf 11678146606)))) (.fork (.fork (leaf 12080021523) (.fork (leaf 12080799796) (leaf 12214255635))) (.fork (leaf 12215017526) (.fork (leaf 483347) (leaf 1531923)))))) (.fork (.fork (.fork (.fork (leaf 1204283) (leaf 1532051)) (.fork (leaf 548883) (.fork (leaf 1597459) (leaf 1204291)))) (.fork (.fork (leaf 1597587) (.fork (leaf 13422362643) (leaf 13422977096))) (.fork (leaf 13825064979) (.fork (leaf 13825630286) (leaf 14227767315))))) (.fork (.fork (.fork (leaf 14228283476) (leaf 745491)) (.fork (leaf 1794067) (.fork (leaf 1204315) (leaf 1794195)))) (.fork (.fork (leaf 15033171987) (.fork (leaf 15033589856) (leaf 876563))) (.fork (leaf 1925139) (.fork (leaf 1204331) (leaf 1925267)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16107044883) (leaf 16107331696)) (.fork (leaf 942099) (.fork (leaf 1990675) (leaf 1204339)))) (.fork (.fork (leaf 1990803) (leaf 16643981331)) (.fork (leaf 16644202616) (.fork (leaf 10200834072) (leaf 10939990040))))) (.fork (.fork (.fork (leaf 94568200896536) (leaf 95667712540696)) (.fork (leaf 98966247473176) (.fork (leaf 100065759117336) (leaf 10201030680)))) (.fork (.fork (leaf 12550602776) (.fork (leaf 10201096216) (leaf 13087473688))) (.fork (leaf 109961363914776) (.fork (leaf 113259898847256) (leaf 116558433779736)))))) (.fork (.fork (.fork (.fork (leaf 10201292824) (leaf 14698086424)) (.fork (leaf 123155503644696) (.fork (leaf 10201423896) (leaf 15771828248)))) (.fork (.fork (leaf 131951596797976) (leaf 10201489432)) (.fork (leaf 16308699160) (.fork (leaf 136349643374616) (leaf 11543085091))))) (.fork (.fork (.fork (leaf 11544059948) (leaf 11677319203)) (.fork (leaf 11678277678) (.fork (leaf 12080930868) (leaf 12215148598)))) (.fork (.fork (leaf 483363) (.fork (leaf 1531939) (leaf 1335355))) (.fork (leaf 1532067) (.fork (leaf 1597475) (leaf 1335363))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362659) (leaf 13423108168)) (.fork (leaf 13825064995) (.fork (leaf 13825761358) (leaf 14227767331)))) (.fork (.fork (leaf 745507) (leaf 1794083)) (.fork (leaf 1335387) (.fork (leaf 1794211) (leaf 15033172003))))) (.fork (.fork (.fork (leaf 15033720928) (leaf 1925155)) (.fork (leaf 1335403) (.fork (leaf 1925283) (leaf 16107044899)))) (.fork (.fork (leaf 16107462768) (.fork (leaf 1990691) (leaf 1335411))) (.fork (leaf 1990819) (.fork (leaf 16643981347) (leaf 16644333688)))))) (.fork (.fork (.fork (.fork (leaf 95669054717996) (leaf 11543207980)) (.fork (leaf 12550766636) (.fork (leaf 11543273516) (leaf 13087637548)))) (.fork (.fork (leaf 109962706092076) (.fork (leaf 113261241024556) (leaf 11543470124))) (.fork (leaf 123156845821996) (.fork (leaf 11543601196) (leaf 15771992108))))) (.fork (.fork (.fork (leaf 131952938975276) (leaf 11543666732)) (.fork (leaf 16308863020) (.fork (leaf 136350985551916) (leaf 98967723868206)))) (.fork (.fork (leaf 100067235512366) (.fork (leaf 11677425710) (leaf 12550783022))) (.fork (leaf 11677491246) (.fork (leaf 13087653934) (leaf 109962840309806))))))))) (.fork (.fork (.fork (.fork (.fork (.fork (.fork (leaf 113261375242286) (leaf 116559910174766)) (.fork (leaf 11677687854) (.fork (leaf 14698266670) (leaf 123156980039726)))) (.fork (.fork (leaf 11677818926) (leaf 15772008494)) (.fork (leaf 131953073193006) (.fork (leaf 11677884462) (leaf 16308879406))))) (.fork (.fork (.fork (leaf 136351119769646) (leaf 100067638165556)) (.fork (leaf 12080078900) (.fork (leaf 12550832180) (leaf 13087703092)))) (.fork (.fork (leaf 109963242962996) (.fork (leaf 113261777895476) (leaf 12080341044))) (.fork (leaf 14698315828) (.fork (leaf 123157382692916) (leaf 15772057652)))))) (.fork (.fork (.fork (.fork (leaf 131953475846196) (leaf 12080537652)) (.fork (leaf 16308928564) (.fork (leaf 136351522422836) (leaf 12214296630)))) (.fork (.fork (leaf 12550848566) (leaf 13087719478)) (.fork (leaf 109963377180726) (.fork (leaf 113261912113206) (leaf 12214558774))))) (.fork (.fork (.fork (leaf 14698332214) (leaf 123157516910646)) (.fork (leaf 15772074038) (.fork (leaf 131953610063926) (leaf 12214755382)))) (.fork (.fork (leaf 16308944950) (.fork (leaf 136351656640566) (leaf 548923))) (.fork (leaf 1597499) (.fork (leaf 1531971) (leaf 1597627))))))) (.fork (.fork (.fork (.fork (.fork (leaf 13422362683) (leaf 13423304776)) (.fork (leaf 13825065019) (.fork (leaf 13825957966) (leaf 14227767355)))) (.fork (.fork (leaf 14228611156) (leaf 1794107)) (.fork (leaf 1531995) (.fork (leaf 15033172027) (leaf 15033917536))))) (.fork (.fork (.fork (leaf 876603) (leaf 1925179)) (.fork (leaf 1532011) (.fork (leaf 1925307) (leaf 16107044923)))) (.fork (.fork (leaf 16107659376) (.fork (leaf 942139) (leaf 1990715))) (.fork (leaf 1532019) (.fork (leaf 1990843) (leaf 16643981371)))))) (.fork (.fork (.fork (.fork (leaf 16644530296) (leaf 13422362691)) (.fork (leaf 13423370312) (.fork (leaf 13825065027) (leaf 13826023502)))) (.fork (.fork (leaf 14227767363) (.fork (leaf 14228676692) (leaf 745539))) (.fork (leaf 1794115) (.fork (leaf 1597531) (leaf 1794243))))) (.fork (.fork (.fork (leaf 15033172035) (leaf 15033983072)) (.fork (leaf 1925187) (.fork (leaf 1597547) (leaf 1925315)))) (.fork (.fork (leaf 16107044931) (.fork (leaf 16107724912) (leaf 1990723))) (.fork (leaf 1597555) (.fork (leaf 1990851) (leaf 16643981379)))))))) (.fork (.fork (.fork (.fork (.fork (.fork (leaf 16644595832) (leaf 113263120072776)) (.fork (leaf 116561655005256) (.fork (leaf 13422518344) (leaf 14698479688)))) (.fork (.fork (leaf 123158724870216) (leaf 13422649416)) (.fork (leaf 15772221512) (.fork (leaf 131954818023496) (leaf 13422714952))))) (.fork (.fork (.fork (leaf 16309092424) (leaf 136352864600136)) (.fork (leaf 116562057658446) (.fork (leaf 13825171534) (leaf 14698528846)))) (.fork (.fork (leaf 123159127523406) (.fork (leaf 13825302606) (leaf 15772270670))) (.fork (leaf 131955220676686) (.fork (leaf 13825368142) (leaf 16309141582)))))) (.fork (.fork (.fork (.fork (leaf 136353267253326) (leaf 14227824724)) (.fork (leaf 14698578004) (.fork (leaf 123159530176596) (leaf 14227955796)))) (.fork (.fork (leaf 15772319828) (.fork (leaf 131955623329876) (leaf 14228021332))) (.fork (leaf 16309190740) (.fork (leaf 136353669906516) (leaf 15033172059))))) (.fork (.fork (.fork (leaf 15034179680) (leaf 876635)) (.fork (leaf 1925211) (.fork (leaf 1794155) (leaf 1925339)))) (.fork (.fork (leaf 16107044955) (.fork (leaf 16107921520) (leaf 942171))) (.fork (leaf 1990747) (.fork (leaf 1794163) (leaf 1990875))))))) (.fork (.fork (.fork (.fork (.fork (leaf 16643981403) (leaf 16644792440)) (.fork (leaf 15033262176) (.fork (leaf 15772418144) (leaf 131956428636256)))) (.fork (.fork (leaf 15033327712) (leaf 16309289056)) (.fork (leaf 136354475212896) (.fork (leaf 16107044971) (leaf 16108052592))))) (.fork (.fork (.fork (leaf 1990763) (leaf 1925235)) (.fork (leaf 16643981419) (.fork (leaf 16644923512) (leaf 16107069552)))) (.fork (.fork (leaf 16309420144) (.fork (leaf 136355548954736) (leaf 16643981427))) (.fork (leaf 16644989048) (.fork (leaf 37850546188) (leaf 37984780302)))))) (.fork (.fork (.fork (.fork (leaf 38521847846) (leaf 38790381618)) (.fork (leaf 39193231434) (.fork (leaf 39461732434) (leaf 39595999320)))) (.fork (.fork (leaf 5046837) (.fork (leaf 42149421623) (leaf 5227125))) (.fork (leaf 5309055) (.fork (leaf 5390985) (leaf 44968337983))))) (.fork (.fork (.fork (leaf 5571231) (leaf 46444913219)) (.fork (leaf 5751477) (.fork (leaf 5833407) (leaf 48592659017)))) (.fork (.fork (leaf 6013653) (.fork (leaf 6095583) (leaf 6021709))) (.fork (leaf 6103631) (.fork (leaf 113) (leaf 97))))))))))))

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x34f11e78c56c459e31fb906a74d3c62c8a24f19bb88e3c6187628f184a58c3c6173620f18b4a8fdc615ba2f718abc8207a6ee30af113b8c591476e315ad15b8c76b466e315c911b8c2cb47ae308cd16b8c85c46ae3094b12b8c2cac72e3177114b8c234462e31f450bc4485c63c8a3e718f118b9c616363671867d899c673620b249d38c2bc454e31e451938c788c44e327511e38c2b7458e30b5d1a38c237448e322b11c38c7c2450e308891838caac440e329b11fd8c56b45f631dad1bd8c5b244f6315c91dd8c2cb45763326119d8c252c47630b1b1ed8c7eec5b630cfb1ad8c2c944b6331311cd8c5b8c3cc529b18bd68c6c63fb621b1851d8fac618962eb185a58dac63c7626b1843d8eac662621dec9558ca4c42c8932b186a08320245630af11e58c591459631e451a58c788c496336311c58c252c51630aab1858c2c6c41630c3b1f98c7eec5e630cfb1b98c8a844e6315ad1d98c76b456630b4d1998c562446631dcd1e98c79245a630b251a98c244c4a6331311c98c798c5263157905df4c4c62f5a21318f118f8c62fba2e318fee82ff26c630af11318c5eb474631e231518c792c64630b2b1118c2a6c78630b9b1618c34ec686332611218cad04706308f11418cdb4460633dd11018c77b47fa317dd17e8c7f746fa30c6313e8c298c77a30bfd15e8c562467a30bbb11e8c312c11553dd185788b7463c4635d18fd18974610c639d185518a74645a231d18ac4887463b5a3ed184558bb4618961fda9b68c30044da31f951d68c58c455a30c311968c2d946ea122d186008f34615e22cd18fca8d346149224d18ac48e346115628d186258c3463db620d185e68fd463aea2f5184988dd467ca21e9493a8c300476a3261115a8cb94466a3094b11a8c792c7aa30b2b16a8c2e6c6aa3326112a8cad0472a31d9514a8c565462a308f110a8c77047ca30aa104a04b94619e236518578899462c8a3a518f228a9462f5a32518f11889463f2a3c5185558b14616363451861d891463d7638518fdd8a146454230518ad6881463b5a3f918bfe8be463ffa379185a689e462f9a3b9184668ae463fba3391855e88e46147a3d9186718b6466b8235918ac489646104e39918b0b8a6463b5e319185ef88646117e3e918eb68ba463b1236918f2489a4614923a91865e8aa463bb23291859288a4616323c918ec88b246150a349186698924615a638918ec98a2462f2630918be98824612663f1184d98bc4610e637118f7989c4615e63b1185048ac462c3233118fa488c463cb23d118b988b446694235118bb8894463e6a39118b958a4462faa3111856a8844616963e118bb28b8463b4a36118bcd85a524c2308011d08c33c454230af11908c7914442317ad1e08c788c58231f091a08c222448230d491c08cfd84502315ad1808c76b4402316c91ff0c57245fc30b2d1bf0cc9844fc3094b1df0c2c6c57c31fbb19f0c33ec47c30b251ef0c5ff45bc316e31af0c7f744bc321211cf0c798c53c31f3518f0c209c43c316171f70c76bc5dc31def1b70c2f7c4dc30b911d70c334c55c30ad31970c764c45c317931e70c564c59c317d31a70c7bcc49c31e331c70c2bcc51c30a091870c898441c33b6106404fd8618762f6194308dd861296276184d88c98276c3080115b0c2bc466c31e4511b0c5b247ac315c916b0cc9846ac3094b12b0c2c6c72c30c3b14b0c7eec62c30b2510b0c76b47cc31ffd1730c7fe46cc308cd1330c28f474c317891530c5d0415a932618f258aa8244c31fc11e30ca18458c315ad1a30c34b448c31f9f1c30c7cd45b41286186008c1863fb62061861d8fe8618962fa184a58de86109627a185958ee8617362ba195a08ce86128223a184788f6863b821d9496d0c2bc46b4317cd12d0c5b24734309e514d0c5f5463430abd10d0c5ff47d430bbb1750c7eec6d430c4b1350c252c7543084b1550c2cac65432b410fb848a8615e23ca18f228b2864a421e229a50c2bc449431e451c50c5eb451431e231850c2c6c41430c3b1f90c7eec5e430cfb1b90c76b44e4317fd1d90c7ff456430ce31990c7f74464316131e90c84845a4329211a90cd7044a4315f91c90c77e4164929218f878c4863cfa1f9e9090c2bc47c431e231710c7c246c430d2d1310c7e7c3cc53a218b698a88610a615729910c2bc444431e451e10c788c58430aab1a10c2c6c48430cfb1c10c562450431e631810c5c144043084505924ff0610022fc18bff8df063d6e27c184f7832027783080115e0c34a467831fd7064048f0610023dc18b8b8b7062b2e0c809ae0c2bc44b831e231ce0c2aac53830c3b18e0c7eec43830cfb1f60c56245d8315ad1b60c76b44d8317fd1d60c7734558316130f314cb062f5a22c185ae8f30611ba1dec9660c2bc4698327410f114930615e238c18bd68a3063c4630c1857c883061a5e3f4186578bd063b5e37418ef689d063c763b419ca0834ea56830c0119a0c218446830c6104a04f50615e22d418f118d506109625418f258e5061896294184a58c5063fb6214185558f90619f62e418ad68d9063b5a264184968e9061a5a2a418f318c9063b9a15889120c200478831fff1620c7cdc688308ef064049106180238418bd68a1062b2a30418eca881062fca3f818ff28be066d02378184a589e063c963b81869d8ae06128233818ab2877b247030c011ec0ce2045b0315951ac0c76544b031fe51cc0cda045303094b18c0c792c43030b2b1f40c25045d031dc104784da063c462681861d8ea063f762a81867d8ca062b5a22818ed68f206125a2c81841a8d2063cc624818671857f271030af11440c566c61030b9b1040c5e6c7e030c4b1780c252c6e030b4b1380c22ac76030c3b1580c5cac660315ad1180c76b47a0308f11680c34b46a030a490ac4494061412390186408a40610663101842987e4a42030cf11f00c5ffc5c031eaf1b00c277c141126018f228e80613262a018bfe8c8063b5a2201843d8f00616960a3a9600c200468030cf11200c564c700317d31400c320460031dcf1000c75bc1411) (ReplayFast.packedGroup 6 0x1f3d04cc4a5e63c4631798489885e62c5a3e7986098b9e613720a709b3cc214c2da526798f228e9e63c462a798fca8c9e6164a22798f4c8f1e63c262c79865e82ff268f30c01123cc591470f31e45143cc5eb460f33149103cc7b647f7317d917dcc7f646f730c2513dcc764477730cd315dcc2b4c67731d9311dcc5e4c7b7317d316dcc24cc6b731e3312dccb8e4737316a514dcc7a9463731f8710dcc599c7d730bcf175cc7f3c6d73176f135cc7dbc757317f7155cc79dc657320f1115cc33c479730af1165cc59146973159b125cc2e6c7173179b145cc312c6173094b105cc2d2c7e7308ab179cc30ec6e73172b139cc56b476731dad159cc233466733139119cc5dc47a7308d1169cc29246a731589129cc352472730a09149cc28142f1131398578884e62e623e398b6489d225c730c011b1cc5eb44c731e231d1ccdb6454733659191cc7e8c447308631e1cc75b458731f6d1a1cc2a8c487309a31c1cc8f6450733351181cc7e5440730aab1fecc30ec5fb31ebb1becc76ec4fb31fbb1decc56b457b31dad19ecc32f45bb123d98b228f76615ba293096ecc2bc46bb315fd12ecc5df473b30d2d14ecc20d463b3158910ecc57347db32269176cce2042b2936d98bd689b663c463ad98bee8ab663fba32d9863188b6614c63cd98b518b36661b234d98afe893663f7638d99bac8a36612963260986cc591441b30add1facc55e42d7d2f598474879b26eb30af113acc2eec76b31fbb15acc21ec66b30c4b11acc252c7ab30b4b16acc212c6ab30b2b12acc2e6c72b30a3b14accad0462b308f110acc56b47cb31dad172cc5b2445a136598578899663c463a598fca8a96649d2325984c48896617f23c5986848b1663e1234598f518916617463859920c8a1667192305984a5881662bb63f998bed8be66187637998f5d89e663f763b998ad68ae663b5a339985e688e6649323d9998cc8b66611e23599849589666189639998f1d8a6666582219898ccca7a42c8921998bd68fa663f2a2e9984788da66785226998b958ea663cca2a9985a58ca66197a22998ef68f2662f362c998afe8d26614ba1594924cc591471332b41144cc318461330971104cc212c7e330d4b178cc5d2c6e330c4b138cc2d2c76331f4b158cc7eac663315eb118cc566c7a3308db168cc7d6c6a33173b128cccb0472332e19148cc799462331575108cc75a47c33173918f44b8662f5a36198b4a89866181a3a1984568a866176a3219841a888662fca3c19867a8b0662bfa3419848e877b2483316451c0cc7e5450333261180cc81a44033094b1ff4ccb045fd315db1bf4c30ec4fd31ebb1df4c7eec57d31dad19f4c2f3447d321e91ef4cad045bd3084b1af4c312c4bd3092b1cf4c5dc453d30d3118f4c29e42d1d21e98bd68fba63f2a2ee98fb88dba62e5626e985a58eba62f362ae98eca8cba62b2a22e98f328f3a6197a2ce98ef68d3a614ba15fc9274c2bc471d317ad1474c788c61d335a91074c22247ed32ba917b4cc9846ed3094b13b4c30ec76d31dbb15b4c7eec66d30cfb11b4c56b47ad31dad16b4c34b46ad30b2d12b4c798c72d309cd14b4c338c62d3206910b4ccb047cd315fd1734c5df46cd30a5d1334c25b474d322691534c565464d334290fb8489a63f2a3c6995a08b1a618c234698425891a618963869844d8a1a62b36306985b285a5240d31e3b1fd4c5cec5f530c4b1bd4c7d2c4f53092b1dd4c5d2c65412ba985788cea6719223a98b648f6a612962da9861d856b26b530af112d4c788c7353382914d4ce3246353094b10d4c2aac7d530c3b1754c7aec6d531fbb1354c33ec755315ad1554c76b465530b4d1154c562479530a491654c773469531e631254c24b47153162d1454c584c615323291054ccb047e531e3b1794c5cec6e530c4b1394c7d2c7653092b1594c5d2c66532b41047848ca618023d298bd68b4a63f2a35298afe894a6197a392984b68a4a61a3a31299e14884a656823e2986908b8a6109636298525898a618963a298b258a8a62b3632298f4d888a6142a16949e14c23c458531d951a14c5cac48530b4b0bcd4e0a615e228298bd68c0a63c4620298fca8ff2664c22fc984a58df26155627c9861d8ef263d762bc98fdd8cf2619f623c98ad68f7263b5a2dc985a68d7262b1225c985248e7263b9a29c98bb88c7263cc621c984958fb262e562ec98b098db26189626c985a58eb2610962ac98f1d8cb262f3622c995a08f32665822cc98eca8d3262bfa24c9868e832f271930c011464c792c61930b2b1064c2e6c7e930d3b17a4cad046e9332c11ca849d2619e23b4985788ad262c8a3349855588d2618763d498ac48b5262b5a35498ec4895262f9a394985048a526130a1f4898a4c5ee44611214985b287a527c9315891724c252c155536498600899263c963a4986158a92617363249869d889267d123c4995a08b126658234498eca891263aea38498ee082cc250930c011824c78ac40930b9b1fc4c34ec5f1332c11bc4c56544f130aa11dc4c303414e12b898f9085b6267133e8911c4c252c7b1335c116c4ccb046b131e3b12c4c5cec73130c4b14c4c7d2c6313092b10c4c5d2c6d113e898f258ba261656368995a082dc24d1317ad1d44c7f6c55130c3b1944c28ec45130c4b1e44c252c59130b4b1a44c212c49131e3b1c44c2e6c5113087b1844cad04411331311f84ccb045e1317fd1b84c7ff44e131d951d84c565456130a5d1984c34745361230986008f42615e22d098b228d4263c8a25098bd68e4263c4629099d388c4262d4a21098f528f8263f0e2e098b338d826179e26098fe78e8262ede2a098fb78c8263dde22098bf78f0263bb22c098ec88d02619a6240985698e0263b2628098bc98c0262fa620098f198ffc64de22ff198f88dfc6129627f185558efc616362bf1861d8cfc619f623f18ac48f7c62b5a2df18ed68d7c63b9a25f18f248e7c63cc629f1848982c9263e330f10b22487c63c8a3ef185928bbc6127236f1865c828e24de30cf11d78c591455e30d491978c282445e3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x2595183ac2af440eb0a7d1fdac56c45f6b1fc91bdac58dc4f6b1ed71ddac3144576b1e11109a4ced62c8a23b58f228f6d63c462db58fca8d6d6500a25b597928e6d67eca29b5908a8c6d63db221b58bec8fad63fb22eb58ee28dad615ae26b5846b8ead613c22ab59b6a8cad6606a22b59d1a8f2d62b5a2cb58fed8d2d6107624b5851d8e2d64b2a28b586258c2d62c9620b585a58fcd63f922f358bf58dcd62d762735843d8ecd6197a2b358afe8ccd6157a2335853e8f4d610262d358b1b8d4d6137225358f9a8e4d63c2229358f6b8c4d63f2221358bb48f8d62d0a2e3586698d8d612b226358ec9821ca746b0af1151ac788c646b1f95111ac2cb4786b1613161ac5624686b08ab121ac312c706b0abb141ac2eec6b2930358578880d63c463fd58fca8bf563cc637d58fbd89f5611f63bd58b7d8af56189633d58b2588f563e963dd58fed8b756157635d585dd897562b7639d58b558a7562b5a31d5865e887562b123ed58afe8bb561a5a177c9b6ac2bc44dab1e231d6ac7e5455ab1d89196ac965445ab15ad1e6ac76b459ab17cd1a6ac573449ab0a491c6ac855451ab1e63186ac7dec41ab08fb1faac312c5eab164b1baac24ac4eab089b1daac566c56ab0abb19aac2eec46ab1e9b1eaac5dc45aab0b651aaac32f44aab16951caac57f452ab0c0d18aac20d41429215586788f9562c8a2e558f118d9562c26265584968e9562c6e2a558f9a8c9563c22225593ca8f1562ee22c5584788d1562e6224558b508e1562f22285586698c1563b2620558be98fe5612662f9585048de562f92294893cac7e54772b0d2b15cac2cac672b164b11cac252c7b2b16bb16cac7eec6b2b0cbd0afe4965619e239958b228a6563c4631958fca886563fb63e95841d8ba5614763695862589a562c963a9585a58aa562fd632958fbd88a562d763c95843d8b2563cc63495865e892562bfa3895855e8a25614fa30958409882562c6e3f1584dc8bc563e6a37158f0889c563dae3b158bb48ac562d0a331584ac88c5610e63d1586398b4563b2635158bc98945619a639158fe98a4563f2231158be482822422b0af11f0ac79145c2b1e231b0ac8a944c2b38e51d0acd704542b1589190ac252c442b1e2b1e0ac2cac582b081b1a0ac2a6c482b099b1c0ac2e6c502b35e5180ac7f6c402b0a3b1ff2c58ec5fcb0c4b1bf2c2d2c4fcb1f4b1df2c7dec57cb087b19f2c7c6c47cb1e631ef2c5ff45bcb1e1305924d79615e225e58f118e7963f2a29e58ad68c7963b5a21e58ae68fb9614922ee585b28db962ee226e58b4a8eb9652f22ae586068cb963cc622e5850a8f3963ef62ce5841a8d396189624e585dd85ff271cb0af11472c582461cb27791072cfbe42b593f6585788bd963c8a37658f1189d963f2a3b658fe28ad96138a3365915288d966b4a3d658ac48b59650ca35658ad6895963b5a39658b648a596165a31658696885963c5a3e6590b88b9963cc6366584a5899963ef63a6585958a9961336326585cd8899618963c658bb88b196142a34658f6d891962d2a38658eba82f3250cb16451832c788c40cb1fdb1fd2c28ec5f4b0c4b1bd2c2d2c4f4b17eb1dd2c7dec574b087b19d2c798c474b17fd1ed2c204c5b4b09b917a24d69615e225a58f228e6963f2a29a58f248c6962e0a21a58ed68fa9610762ea5851d8da962c9626a585a58ea962d762aa5843d8ca96197a1ffc9152c788c794b08ab1652c5aac694b0c4b1252c7d2c714b1fdb1452c2eec614b16fb1052c56b47e4b2ac10bfe4bc963c8a37258f1189c9619463b2590e28ac96464a33258fe28f012464b16451e92c7e545a4b0a911a92cf0944a4b1dcd1c92c76b4524b083b1892c592c424b09cb1f12c26ac5c4b0b6b1b12cc8944c4b0be11d12c2524544b0a3114a24c8963c8a22258fec8e5e2784b0af11612c788c684b1f951212c5624704b08ab1412c32ac604b0c4b1012c592c7f8b089b17e2c566c6f8b1fdb13e2c2eec778b37f915e2c2f6c678b15ad11e2c76b47b8b09cd16e2c338c6b8b0b6512e2c57f4738b169514e2c20d4638b0c0d04564871615e23ec58b228bb163c8a36c58b0489b167f0a3ac58bec8ab163b8a32c58fe288b166e8a3cc58ed68b3163fb634c58625893162fd638c590628a3163d722f449862c26a4153120c58b228fd162b622f458fdc87b5a6e8b164513a2c788c768b1f6315a2c2734668b0ce311a2cc5147a8b15ad16a2c20ec6a8b164b12a2c77ac728b0d3914a2c29e42dad31458578885163f2a3e458b648b9161a5a36458f16899166ff23a4586258a9162d36324584dd88916142a3c458bbe8b1162bfa34458bdd891163f7638458b258a11612963045864d88116173630689fc2c2bc45f0b1e451bc2c788c4f0b3c051dc2ca614570b0ce319c2c7ff4470b087b1ec2c2d2c5b0b171b1ac2c28ec4b0b0b251cc2c57242b59298585788c6163c8a21858f118fa163f2a2e858ed68da164c0226858fed8ea1610762a85861d8ca16147622858b1d8f21618962c858b258d2161296248585a58e2163e9628858fcd8c2162cb6208585ad8fc1613762f0584158dc163bd62705866d8ec1616562b05843d8cc163e3623058bca8f4163ffa2d0585928d4162ec6250585648e4162b9229058f648c4163f0a2105869c8f8162ee22e058fb88d8162efa260585988e8163c6a2a05864a8c81617ca220585da85dd2780b1e231602c5b8c680b0ae31202c76b4700b22010ffe4a0162c8a3005856e880162af21fb69ffcc5b8c3b592ff985a5821ea6ff31e2313fcc7f2c77f3092b15fcc57ac67f31fdb11fcc5dc47bf31dad16fcc7d8c6bf309cd12fcc34e4166139f98ec98a7e6136631f98439887e62c320c589f7cc788c5df31f951b7cc2a444df31fdb1d7cc20ec55f30a3b197cc58ec45f30c4b1e7cc592c59f30b4b1a7cc7d2c49f31f7b1c7cc272c51f30b6b187cc5aec41f3087b1fbcc7c6c5ef31e631bbcc77844cf1277985788ede63c8a2b798f118cde6165a23798ae48f5e63cc62d7985928d5e63ef6257986258246a72f3) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x16671e5ec2d9c597b1ded1a5ec7d94497b179d1c5ec7574517b0bb9185ec345c417b1da71f9ec790c5e7b1f0d1b9ec57d44e7b255d0b8a4ecf63b261e72959ec7914667b17ad119ec25b47a7b0a1d169ec7d746a7b0bfd129ec5df4727b339d149ec2464627b09051d1e484f62af20c9e9f1ec764c5c7b1e730b8a4d8f62c8a263d8abc876fa747b1645151eca0f4647b0a790b27488f6175a3c3d8b058b0f62e16343d8f36890f615d2383d86a187672507b15790b224c0f618a2203d8f70828227fbb0af117eec79146fbb0b1b13eec30ec77bb0b2515eec79243b5933dd90b888f762c2617fc9eeec5a6412312ddd86008d7762f5a25dd8bff8e7763ffe29dd8f208c7761a5221dd84548fb7619522edd85548db762d5226dd8f038eb761a0e2add8b938cb76114e22dd8eeb8f37617ae2cdd8feb8d376166e24dd8b9b8e376116e28dd855b8c3762d6e20dd84db8fd763b6e2f5d85db8dd761302275d8bc08ed7616da2b5d86768cd764d3a235d974e87c5a7abb087b16aec2c946abb0b4b0b8d495766d3a1e729caec7dac52bb08eb18aec312c42bb164b1f2ec246c5cbb1fdb1b2ec32ac4cbb0b251d2ec76b454bb1e490ac44c9762cfa08d8912ec591478bb1e23162ec5ff468bb0abd122ec59f470bb0a7d142ec204c60bb0ad7102ec58dc7f3b09b917cec78446f3b1f3513cec7b5c773b213504284ae763bb2164499cec2bc4473b1e231ecec2cb45b3b09c91acec798c4b3b1f591ccec23ec533b164b04754c676165a1e6290cecd9e43ba53e9d8bc985eca5d3b09790b224da763b261ff2934ec7914753b1f95154ec2a44653b33b5114ec30dc793b08b5164ec87b4693b351d124ec2214713b1dcd144ec76b4613b083b104ec592c7e3b09cb178ec26ac6e3b0b6b138ecc894763b0be1158ec2524663b0a31118ec5b5c7a3b0a790b224b47618960bba9a8ec2bc44a3b31ed1c8ece874523b0c4b188ec22ac423b17eb1f0ec56245c3b16c91b0ec57244c3b1eb918764e8763c462a1d85488c8761996221d8fe58f07612562c1d8af58d0763fb6241d8ed68e0762dc6281d8fb18c076139a201d869c8ffb61662344c97f6c79146fdb1e2313f6c5c6c77db0a3b15f6cffe4164933ed8f2288fb63c463ded85718b7b619c635ed8592897b63b5a39ed8f8d8a7b63e96163a98f6cebb415e121ed85788fbb6451a2eed93a68dbb66b5a26ed92b68ebb62b5a2aed8fed8cbb6187622ed86258f3b612962ced84558d3b6159624ed85958e3b62b1228ed90628fdb261db1ed71076c7ee42c893f6d85488bdb62cc21f709bb6c7ba418b1276d8bc88edb619a62b6d85698cdb63b26236d8bc98f5b62ee62d6d85798d5b6172a08d492b6c2bc472db1e2314b6c7e5462db17cd10b6c244c7cdb0b2d1736c304c6cdb092d1336c562474db16371536c22ac64db0cab1136c7d9478db0c4b1636c592c68db092b1236c7b6c70db1fdb1436c25ec60db162b1036c7fac7f5b1dad17d6ca5e46f5b09b913d6c2f34775b177115d6c7dc4675b1ed711d6c5ed47b5b0b7516d6c5a84531935ad8578896b63c8a39ad85d68a6b62c1231ad9216886b63db23ead8bec8bab63fb236ad8ee289ab62dfa3aad856b8aab611ae32ad84f088ab63f423cad9a968b2b62f9a34ad8496892b62c6e38ad8f088a2b63eca30ad8bc8882b619a63f2d8b698bcb63b26372d842989cb63de63b2d8b058acb62ae6332d8bea88cb6162a3d2d84de8b4b62f4a1e6c9a96c2a444a5b15ad1c96c7f6c525b0c3b1896c312c425b094b1f16c28ac5c5b1dfb1b16c2b2c4c5b0b2b1d16c32ec545b0d131916c5984445b16dd1e16c7dc4585b17431a16c7d0c14e1242d85788e0b61522282d9b668c0b61076202d861d8ff3614762fcd8b1d8df362c9627cd84a58ef3616962bcd8fa58cf3616d623cd8b5d8f73615962dcd85958d73610f625cd8f8d8e736439a29cd933c8c7361092344c90e6c2bc47d9b0a911766c3124689936cd857889b363c8a3acd8f118ab362b5a32cd8ed688b3612263ccd85248b3363c9234cd859289336123638cd858d8a336189630cd84a58833614563f4d8bf58bd361656374d94bc85dc24e9b0af11da6c788c569b0a9119a6c798c469b1f7b1ea6c23ec5a9b16fb1aa6c312c4a9b164b1ca6c7d2c529b0ccb18a6c24ac429b1edb1f26c7f6c5c9b097b1b26c7fac4c9b167b1d26c5aac549b15ad1926c76b4449b17cd1e26c9134589b0a491a26c598411e1244d85788e1363f2a284d8ac48c136179a204d8b648fe361a5a2f8d8f168de362b92278d8bda8ee362ee22b8d8f5c8ce363ee2238d8b1b8f63616ea2d8d8f6b8d6361386258d8b508e6363eca298d84118c6363f6e218d8f218fa363e1a2e8d8b8a8da363ce6268d8ec98ea362be62a8d8ff98ca362b6a15f49146c2bc4791b1e231646c2a44691b350d1246c798c711b1f7b1446c5bec611b0c4b1046c7d2c7e1b0ccb1786c24ac6e1b1fdb1386c5aac761b15ad1586c76b4661b16611186c7dc47a1b08f11686c5b246a01350d8f228943655ea390d8ec48a4367fea310d851d884362c763e0d85a58b8363e96360d843d898363e363a0d9c068a8363db2320d8bec888363fb23c0d8ee28b03615ae340d846b8903613c225949c06c7914501b1e231806c5ff4401b35a516f24ffd615e22ff58f228dfd63c4627f58ad68efd63b5a2bf58be68cfd6122623f58b098f7d614922df58f248d7d663ea25f585928e7d62ffa29f597fc85c6a63eb1e4510fac7b647deb17d9177ac7f646deb0ad7137ac235c75eb09e110aa4abd615e232f58f2288bd651ea3cf58ad68b3d6165a34f59d1a893d62b1238f58fec88a9251eb0af1187ac591441eb1e451fbac7e545eeb0a911bbac7f6c4eeb083b1dbac30ec56eb0a3b19bac312c46eb164b1ebac252c5aeb0b4b1abac22ac4aeb16bb1cbac2b2c52eb0b2b18bac21ec42eb15891f3ac31145ceb28651b3ac7b644ceb17d91d3ac7f6454eb0ad7193ac235c44eb0cbd1e3ac598458eb09e11a3ac57f448eb1fa11c3ac7dc450eb) (ReplayFast.packedGroup 6 0x3c338b228b0ce2c4634338f11890ce147a383386718a0ce3cc6303384f1880ce11463fd38b898bf4e3e0637d3860282d8a4fa70af11de9c791457a71e2319e9c904c47a70d2d1ee9c2de45ba715c51ae9c7de44ba721631ce9c5fe453a70d0918e9c77dc43a71e7d1f69ce38c5da70ad91b69c23644da717111d69ca34c55a7094b1969c7eec45a717fd1e69c2d7459a732c11a69c5fa449a7093b1c69c592c14d528d394248d92261a71ee71069c5cdc4d453f5386008bd4e15e237538f2289d4e50a63b5386208ad4e148233538fb088d4e11c23d5386708b54e2d1235538ee38954e3b02395384a38a54e110e31538f3e8854e71c63e539e098b94e15b23653866c8994e126a3a538ec28a94e2fca32538bf48894e14d63c538b358b14e2c96345384a58914e1276385399608da0250a717b91829cb77440a720131fc9cb64c5f2733931bc9c904c4f2716671dc9c5f5c57270bcf10c94ce4e145e2393851b8f64e16ce219296c9c5eb46b271e2312c9c5bb473270a6314c9c5a8c632724d918984864e15e23e939f898ba4e2c5e36938f3789a4e101e3a9393448aa4e3b5a32938ad688a4e5d863c9384a58b24e155634939a508924e6582389390348a24e575230939ad48824e648232209f89c30045e2717ad1b89c788c4e2724131d89c5a9456271ea51989c269446271fcf1e89c5fdc5a271e7d1a89cf04c4a2709351c89c5f8452271f111889cb98c422709e11f09c79dc5c2731f11b09c252c4c270c3b1d09c7eec542732211909c76b444270ce305fe4f04e3c462c138b2d8d04e4ec61e5a9209cc90c702722a11409c2c6c6027094b17614804e18023fe385788bf8e2c8237e386a889f8e16a23be38ff38af8e3d4e33e38bb388f8e2ee23de38f3e8b78e125635e385958978e189639e384a58a78e3c7631e38fdd8dd8a43c708011f71c33c45dc716451b71c28044dc716e11d71c5e4455c70c511971c5f2445c71fc91e71c244459c70a091a71c234c49c717930fe94e38e3ed628e384758c38e189620e38b258fd8e17762f63849d8dd8e658217fc93b1c312c76c7164b15b1c7f6c66c70bbb11b1c23ec7ac71dad16b1c56b46ac70bfd12b1c24b472c70ce30f314a58e19e2316390a18591242c73d411f31cdd0c6b452e6386788d98e2c8a266398a48e98e2f222a638be48c98e3f922263907e8334a78c70c011631c5eb468c71e231231c5bb470c71fdd1431c30f460c731311031c343c7f470bbb17d1c312c6f47084b13d1c7dac7747094115d1c5c4415b133a38b6c88e8e126a3da385758b68e3e96155a9ad1c9a244b472b411cd1ccb04534715ad18d1c910443470d2d1f51c2e6c5d47094b1ae04da8e12961fba9351c2bc475471e231551c353465470cc71151c7dbc794726890ed64b28e18a234a38baa8928e15a638a38bc982bca51471f551851c5d5441471d63069e4fc8e19e22f2390808dc8e78860a089391c791476471fff1591c28fc664709290b2b48c8e175a3d238f368b48e172a35238bf68948e103a1f549c91c2bc452471e3b1891c34ec42470c4b1f11c252c5c471eab1b11c2aac4c4709490ac44e88e10fa2a238bf28c88e2aba22238bfe8f08e5a3a08ba9611c2bc468471e451211c788c704715f91411c5fe4604709971011c29dc7f87094f17e1c7a646f870b7913e1c2dac778722a115e1c592c1a3533c3840088f0e175a3dc38b118b70e2dc235c38bd48970e3e8239c38f368a70e13ba31c38eee87d5243870b251f61c95e43c752ec39c648c9826d870bbb1361c312c3c753ac38f228ab0e2fb232c38fec821da45871e451e61c2d3c59871d850ffb4d30e120a3d5c9261c300471871f951461c9804618715951061c5a547e8709cd17a1c7b0416c937438f2289d0e3c463b43869d8ad0e5982334384a588d0e11263d4385498b50e19f61e629aa1c5eb44a871f6b1ca1c78ec528716d918a1c77a43bd921438b598f90e14122e4384298d90e3f9226438f708e90e2da60c509521c5e3464873d411121cb30453053c438f228b10e3ffe3443857c8910e3b0e384384338a10e3bae304385e78810e1a5e3f838b978be0e195e37838ed789e0e3d2e3b8384178ae0e145e33838f2788e0e13263d838bc68b60e3d6a35839ea08960e5982398385bc8a60e56823183996088e0243070c811f41c5b8418a12e8384008da0e175a26838b8a8ea0e3e2a2a838b728ca0e3f4a22838bd28f20e19022c838f368d20e2ca624838f298342a71071e6d1441c5e941629308385788820e3c8a3f0385dd8bc0e10f63703862589c0e16963b0384558ac0e2e363303851d8997246070af11e81c2aac5a073fdd0ac44d40e15e225039cae8791272070af11481c791462071e231081c798c7c071f7b1701c23ec6c070cfb1301c2bec740716fb1501c312c6407164b1101c252c78070b4b1601c7d2c68070ccb1201c24ac7007091b1401c7f6c60070bbb1001c7fac7ffb15bb17fec59ec6ffb0d3b13fec55ac77fb16ab15fec2c9467fb1dad11fec79247bfb158916fec35246bfb0d2d12fec5b2473fb1e2d14fecacf463fb277d10fecbbf47dfb20ed157e4bbf62f5a36fd856e89bf63aba3afd8537877b255fb17ad197ec93f445fb32c11e7ec77b459fb0b4f1a7ec5e74177124fd8bd68e3f611da28fd86a78c3f62d860bb8907ec28247efb1d930be94bdf617de377d996087c7a4efb16151dbec22d456fb26bd11be4cdf641da1ece91bec59147afb287d16bec764c6afb17d312bec55e472fb17ad14bece1f462fb27bd10bec55cc7cfb0853173ec5b4c6cfb3dbd133ec33c474fb1645153ec7e1c64fb0bcf113ec5dbc78fb29bd163ec282468fb0829123ec7b8418a1387d97de85eb250fb17ad183ec79cc40fb283d1fdec9ef45f7b085f1bdec79bc6d7927bd8bd68eef63eca2bbd8b8a8cef6111a23bd94de8f6f63bda2dbd8bce8d6f63aba25bd85dc8e6f641da15ce94dec3004637b0a9110dec56047d7b1f81175ecbdb43b2d36bd8eae877b24d7b08011d5ec33c4557b17ad195ec2544457b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xb7918edc7de443b726db1f6dc58245db70a491b6dca124671126db85788eb6e6c922adb8b648562265b70c01116dc2bc479b72163166dc354469b70b51126dcfd6c71b71fbb146dc252c61b70b2b106dc5ee42ee13f5b91ad8bd6e1296375b869d89d6e65823b5b8bfe8ad6e14fa335b843e89baa46b716451eadc788c5ab70c3b1aadc33ec4ab71dad1cadc56b452b7092d18adc798c42b70ce31f2dc7ff45cb70add1b2dc55e4162d265b86008e96e15e22a5b84208c96e1482225b8fb08f16e19c22c5b8b448d16e3d12245b8ee38e16e144e285b8b408c16e1212205b97cd8251a7f3739630ed64be6e2f72379b9d0d89e6e57d63b9b8f118ae6e7826339b849a88e6e1a6a3d9b8bf28b66e125a359b9d4d8966e2ffa399b85fe8a66e11ba319b99608866e53623e9b869d8ba6e3b5a369b84a589a6e19c62d429d4dc5eb455371e23194dc2eec453717bb1e4dc7eec5937087b1a4dc312c4937164b1c4dc252c51370b4b184dc5bac41371e3b1f8dc7dec5e37082b1b8dc77ac4e370b2b1d8dc2e6c56370a3b198dccb0446371ded1e8dc798c5a3708f11a8dc7dc44a371dad1c8dc765452372fed188dc5b8c42371f631f0dc27345c370b311b0dcdbc44c37089d069c4e86e2c8a2a1b8f118c86e57d6221b9e098f06e126a2c1b869a8d06e152a241b84968e06e2ffa281b9b408c06e4c02201b85dd8ffae12962feb86258dfae3af627eb8fbd8efae72d61e6295f5c591467d71e2311f5c29f47bd7087d16f5ca3ac6bd726eb12f5c252c73d70c3b14f5c33ec63d71dad10f5c798c7dd70ce31775c7ff46dd70add18b549bae2f5a3aeb85cd8abae1a7632eb996088bae3bda3ceb8ffe8b3ae7cd634eb868e893ae2b5a38eb841a85a5251d716451875c788c41d70bbb1fb5c7eec5ed7087b1bb5c312c4ed7094b1db5c2d2c56d71e3b19b5c7dec46d71d7b1eb5c28ec5ad732c11ab5c798c4ad71dad1cb5c7d8c52d70a2318b5c55e43c4d216b85ca85d527cd71e231735c7f6c6cd70a3b1335c312c74d70b4b1535c7dec64d7087b1135c798c78d70b3d0ffe4b1ae12d20c9c9a35c300448d70af11c35c9cac50d72dab1835c86ac40d72bab1fd5c29045f5716891bd5c7a244f571dc71dd5c289c5fe52bab8b228ceae735623ab8b928f6ae2ede372a96d5c59146b571fd712d5c2cdc6e5539ab90d58a6ae6d5631ab9c5589a8a435716451f55c799c5d5716e71b954daae2c8a26ab90558eaae71562aab96558caae42c622ab85778f2ae15be372a9655c59146957169f1255c59bc6e5538ab8b228a2ae3bde30ab85ef8dcaa415716451f95c5f3c5e570b2f1b95c77646255272b8f228ecae2fb22b2b8fec8ccae184a232b8f538f4ae110e2d2b8efb8d4ae3e1e252b86878e4ae15ae292b8bfb893a2625716451095c5eb47c571e231715ced2c6c5709ed1315c57b4745717a31515c7e8c64570a271115c245c78571d6d1615c7db468571f9f1215c7c3c705729211415cab2c605725cb1015c252c7f971fbb17e5cf7642ff937cb8f2289f2e3ef23bcb859c8af2e2bd633cb8ef588f2e18963dcb8b258b72e109635cb86958cca24b9717b91b184e72e180229cb85788c72e3f2a21cb84a08fb2e14e22ecb9f448db2e149226cb849882f3275971f951e654ab2e3f2a32cb869688b2e3e223ccb8ad68b32e3fb634cb86258932e3f3638cb8b2d8a32e2f2a0d349865c573441970a811fa5c7f9442912f4b85b28dd2e1282274b8ff287a527697080115a5c300466971e4511a5c5eb47a9730d316a5cda2c6a970d2912a5c32a472970aa914a5c781c6297172710a5c775c7c970bd71725c2adc6c9716b71325c76dc74970ad71525c58dc64972ddd1125cfd4c78971e7d1625c33e4689715c51225c7de470971fb71425c2364609716d71025c7a847f1715a117c5c7dac6f1708eb13c5c320477170c4b15c5c592c6717159311c5c7e4c7b171fdb16c5c2eec6b1708fb12c5c764c7317085314c5c76b463170bfd10c5c762c7d17098b1745c23347865368b860089a2e3c8a3a8b8bd68aa2e3c46328b968588a2e3fba3c8b861e8b22e3b8e348b8ff38922e2eda388b98988a22e3b3e308b86878822e5b263f0b85dd8bc2e16f2370b8ae289c2e18963b0b9e318ac2e18d6330b8fb588c2e15023d0b8bf4823625a170c011a85c2bc44a17320b1c85c590452170d511885c2d4442171ffb1f05c7a9c5c1717671b05cfd4c4c171e7d1d05c5a8454172de305b84c82e4816220b8f308f02e2b0e2c0b8fc38d02e42c61e469205c2bc470173f531405c5a84601735f31005cbdcc7fe7168917f9c251c6fe70c0113f9c2bc477e71e4515f9c858c67e71f6111f9c23847be70ce116f9c760452a535f38600897ce2f5a39f38f118a7ce2d4a31f38f52887ce134a3ef38fe78bbce3cde36f38bfb89bce3d2a3af38f3e8abce2b3632f385cd88bce78263cf386258b3ce129634f38b1a893ce3ef638f3861d8a3ce3f7630f38496883ce3b5a3f739cb182ff25ee708011bb9c2bc44ee726891db9c76b456e715ad19b9c233446e717cd1eb9c9f4c5ae7162f1ab9c567c4ae7179f1cb9c28bc52e70a3718b9c2d9c42e71ea11f39c56845ce70c811b39c564c4ce70b931d39c7e4c54e71d931939c5e4c44e708531e39c33cc58e71d8b1a39c7e2c48e708331c39c7dcc50e7098b1839c2e5440e736b31fd9cbb0c5f67094b1bd9c2aac4f6734a11dd9c2374576732c119d9c78ec4767173b1ed9c81a45b670c4b1ad9c7d2c4b672ba91cd9c24ac5367089b18d9c566c4367174b1f59c56245d6736d104784dace19e226b385788eace3c8a2ab385bc8cace19f222b38fbc8f2ce2e9e2cb3842f8d2ce2b1e24b396998e2ce129628b385cd8c2ce1a7620b399608fcce3b2a2f338ed28dcce2eaa27338f708ecce14122b3386a48ccce5092233394698f4ce14923e889699c59146a6716231299c788c72671fbb1499c33ec62673c331099c2ff47c670abd1719c584c6c671e631319c258c746708a31519c290c64670b131119c7a143fc5) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xc4b13abc75d476af1fdb0ed64ad5e15e23357842588d5e3c963d5786258b55e1296355784958955e3fb6395785558a55e11e231579a80876b242af0c011f2bc2bc45caf1e231b2bc7e544caf32431d2bcbb0c54af0bf9192bc342444af1ea31e2bc252c58af17cb1a2bc316c48af095b1c2bc576c50af0c3b182bc7aec40af1fbb1fcbc5e545f2f1dad1bcbc56b44f2f0bcd1dcbca45c572f329719cbc32f4472f36971ecbc78ec5b2f173b1acbc312c4b2f1f4b1ccbc24ac532f159b18cbc5d2c432f08f11f4bc75d45d2f09311ba54da5e2f5a269799608ea5e3bda2a97843e857f2652f0c01114bc2374792f1e65164bc7654692f3c29124bc566c712f1d9b144bc34c4612f0b75104bc24c47e2f0c4b178bc592c6e2f084b138bc78ec762f086b158bc7cec662f0941118bc87a47a2f0969168bc7f946a2f1f21128bc3274722f0cfd049a4a45e2c8a31178bd68845e15223e1784308b85e5682361784488985e10963a178ba58a85e189632178fa58885e2bd63c178acd8b05e2e76341799608905e77ce38178b4a8a05e2fca3017841a8805e3bda3fe78afe8bf9e163a37e7848e89f9e1a7231e89df3c5eb457cf1e6519f3c325447cf1ded1ef3c21f412692de79e738d79e2f722ddc92f3cce1c2c8939e785788a79e3c4631e78ae68879e139a3ee78ac48bb9e3cc636e78b5589b9e3e9616fa9d73c27343cc52ae785168cb9e17ca1e349173c28f43ff93ce786008b39e15e234e78bd68939e3c4638e78fca8a39e4cb630e79ec38839e13da3f678b018bd9e3c063767848189d9e1a063b678bd18ad9e3f463367843188d9e122e3d678eb68b59e3eda356785518959e3f3e396791938a59e3b5a31678fed8859e10763e67861d8b99e189636678b258999e12963a6784258a99e1456326784558899e18d63c678bf58b19e3f3634678b2d8919e13563867864d8a19e19b6306785cd8819e56823fa78bca8be9e6d4e37a7869689e9e6b4e3ba78f4a8ae9e3c6a33a7866488e9e16223da79f448b69e3b8209409ad3c59144b4f1fe51cd3c2fa4534f21a718d3c7ee4139d21a78f228fa9e16f22ea785c2826e26d4f0c011353c2bc4754f1e451553c5624654f36311153c2de4794f17c51653ccc9c694f2f271253c7a54714f0be51453c7f94614f0a711053c25047e4f0c311f444bc9e180237278fca89c9e16ca3b2786188ac9e2b8209489993c58c411e9232785788f49e2c8a2d278fca8d49e448e252786258e49e1096292784558c49e3cd621278fcd8f89e2cb62e2795a08d89e1a3226278bca8e89e438e2a278f248c89e149222279be58f09e14f20a4e9613c7914684f0be51213c7f94704f23c71413c5ff4604f08351013c56b47f8f083b17e3c30ec6f8f286113e3c592c778f094b15e3c2de4678f09db1ce548f1e3c8a3dc78bdd8b71e3f7635c78b258971e129639c784ed8a71e6c6231c785bc8e72a438f0af11f63c7e545d8f15891b63c34b44d8f15ad1d63c20ec558f0c3b1963c28ec458f164b1e63c252c598f0b4b1a63c272c498f086b1c63c2dac518f0cdb1863c276c418f16bb1fa3c2e6c5e8f087b1ba3c2f344e8f31471da3cb51c568f1e3519a3c7a54468f0cc91ea3c75d47d112d4786008d51e112a25478ff28e51e19ea2947849882502628f1e4510a3c7e547c8f1ffd1723c76546c8f3f611323c32f4748f09651523c5f14648f1f791a3d4891e15e23c478acd8b11e3fb6344785dd8911e2b5a384786968a11e47b230478bfe8811e106a3f878aca8be1e56823787913489e1e3c963b878ae68f922570f0aab0ac44ce1e2f9223878508821427b0f0c0116c3c59146b0f17ad12c3cc34c730f26fb14c3c5a94630f1ea510c3c26947d0f1f871743c599c6d0f09671343c5f5c750f0bcf1543c7f3c650f176f1143c7bbc790f1e6f1643cefec690f3d071243c34b4710f23fb1443c2bc4610f16451043c788c7e0f08ab1783c7dec6e0f15891383c798c760f1dcd1583ce3c43b593307865988c1e7efa29629e83c79145a0f1e231a83c56b44a0f1fdb1c83c20ec520f0c3b1883c312c420f164b1f03c252c5c0f1e6b1b03c596c4c0f1f7b1d03c2dac540f0b9b1903c3464440f1e351e03c58d4580f1e631a03c7a54480f16951c03c5f84500f1f7d1803c5a84400f2e631ffdc2b845ff709e11bfdc79dc4ff71f050ecc4efee125a2bfb853e8cfee7826163491fdc312c7bf7159b10784b7ee15e235fb8f11897ee177639fb843d8a7ee189631fb85a5887ee11563efb8fbd8bbee14762e409b7dc77343cc526fb86008ebee15e22afb8f228cbee2f5a22fb8f118f3ee3f2a2cfb993d8d3ee14c624fb8ff38e3ee2ada28fb8b518c3ee626220fb8ecf8fdee5b262f7b93448ddee1776277b8bdd8edee3f762b7b85bc8cdee3b5a237b8ad68f5ee18962d7b8b258d5ee1296257b85168e5ee1a5a297b84258c5ee1456217b84558f9ee19362e7b84ed8d9ee1736267b9ce58e9ee2b122a7b95a08c32a64f7307b113dc319c78f7162f163dc5ee44825347b8fca891ee1522387b8ef08a1ee16d21e98983dc788c40f732db1fddc5d9c5f7726891bddc76b44f7715ad1dddc9f6c5777223b19ddc252c47770aab1eddc25ac5b77176b1addc7aec4b771dbb1cddc33ec53770d1918ddcb8ec437708dd1f5dc2d745d7732c11b5dc78ec4d77093b1d5dc312c5577164b195dc7eac4577162b1e5dc92ec59770bfd1a5dc584c2ef924bb86008e2ee15e228bb8f228c2ee3c4620bb8fca8fcee19c62f3b8f318dcee197a273b84898ecee165a2b3b8b168ccee4606233b8ac48f4ee16f22d3b8be28d4ee3ef2253b85248e4ee2c92293b8f4c8c4ee6712213b85b48f8ee15020a70971dc788c6c7717fd131dc7ff4747735c1151dc584c64770ce31090488ee2f5a3c3b8f258b0ee1736343b869d890ee5682383b99608a0ee2b2a303b8eca880ee2ffa3fdb8ffe8bf6e14ba37db868e877b24fb70af11dedc791457b70bbb19edc7eec47b70c4b1eedc252c5bb7084b1aedc22ac4bb72ec31cedcad0453b7) (ReplayFast.packedGroup 6 0x949192fc95bc44bf092d1e2fc344c58bf30371a2fc332448bf1eb90f614e17e3c46285f85dd8c17e10f6205f86258fe7e16962f9f8fbd8de7e1476279f8f318ee7e125a15ac95cfc788c673f0a7d11cfc20d47b3f1e6316cfc56b46b3f2ed10fbd4967e1002399f86008a67e2f5a319f851e8867e1a3a3e9f93b68ba7e3b2a369f840889a7e513e3a9f84a08aa7e1a82329f864088a7e2b263c9f8fc98b27e3b26349f84298927e19e6389f8fb98d5b2513f0c01184fc2bc4413f0a911f8fc35445e3f0b511b8fc7a044e3f177105304ec7e10022b1f86008cc7e19e2231f85788f47e12822d1f8ac48d47e1a82251f8ec489402723f290105044a47e10a60832988fc3004423f0af11f0fc59145c3f17ad1b0fc788c4c3f248f1d0fc2904543f1e61190fc7d84443f0ce11e0fc5a24583f1e891a0fc201c483f09071c0fc761c503f0847180fc231c403f15c71ff7c771c5fdf0c271bf7c289c4fdf16811df7c760457df090919f7c251c47df17071ef7c27845bdf3f2f1af7c2f944bdf17e51cf7c894c53df0be918f7c91bc43df256f1f77c76b45ddf15ad1b77c24b44ddf3f6f1d77c798c55df1f7b1977c33ec45df0c4b1e77c252c59df0bbb1a77c25ec49df0d3b1c77ccb0451df1ded1877c57f441df091d14b54fdbe2c8a2f6f8bd68ddbe46de276f8ef68edbe1a762b6f84a58cdbe6dd6368091b7c23747adf368116b7c252c6adf1d7b1857495be2f5a396f8f118a5be3fb6316f851d885be18963e6f85a58b9be2cb6366f8f1d899be3ef63a6f843d8a9be1a6a326f9960889be3bda3c6f84968b1be2bfa346f859e8798a48df17ad1c37c788c50df0a7d1837c5bf440df0cfd1fd7c20d45f5f36811bd7c56b44f5f094b1dd7c7f6c575f083b19d7c30ac475f1e2b1ed7c2cac5b5f1eeb1ad7c206c4b5f0d3b1cd7c79ec535f1d7b18d7c312c435f164b1f57c77b45d5f1f7b1b57c27ec4d5f1e631d57cc2bc555f1ee31957c2a0c455f0b831e57c5e0c595f16c31a57c30e4495f0b311c57c26e4515f0a710bb84c2be2c8a20af9cb58788a7e5f08011797c59146e5f0bad1397c5eb4765f16231597c788c665f3acf1197c2af47a5f087d1697c29f46a5f16fd1297cdd3c725f16a11497c7a84625f15a11097c56547c5f0c811717c566c6c5f0b9b1317c5e6c745f0b931517c7e4c645f16531117c312c785f094b1617c2d2c685f17931217c214c705f1e531417c596c605f1e3b1017c7dec7f9f0c3b17e7c2dec6f9f1f8b13e7c262c779f0d0b15e7c78d4679f1ded11e7c798c7b9f1dad16e7c5f346b9f0bed12e7c258c739f1f6314e7c79b4639f08a310e7c288c7d9f15851767c250c6d9f1e271367c2c4c3fc53acf8f118ab3e126a32cf8b2d88b3e3cb63ccf86258b33e2c9634cf8fed8933e177638cf849d8a33e11f630cf8ed68833e2b5a3f4f99608bd3e125a34809ba7c5eb44e9f1e231da7c21f4569f0a7d19a7c5bf4469f0cfd1ea7ce63c5a9f16951aa7c76944a9f3c4f1ca7c2334529f1dad18a7c7f6c429f083b1f27c312c5c9f164b1b27c78ec4c9f1f7b1d27c27ec549f1ded1927c798c449f171d0f714f13e19e22c4f8b228d13e571e244f92f38e13e18a2284f8fe48c13e1412204f8be98fe3e18662f8f8ec98de3e14a6278f86798ee3e11e6216a95c7c334c671f0ad311c7c764c7b1f179316c7c5dcc6b1f0af310b54963e4c6a0cd29cc7c5914531f1e2318c7c566c431f0b9b1f47c5e6c5d1f0c4b1b47c252c4d1f0b4b1d47c7dec551f0c3b1947c2dec6ad5228f8b598f23e660e2c8f84298d23e2da625e69247c3004711f0af11447c5eb4611f1e231047cd7dc7e1f16a51787c7a946e1f09a51387c7f3c761f1f6f1587c7bbc661f17ef1187c7e047a1f1e6f1687c883c6a1f0a7d1287c5bf4721f16951487c566c621f0b9b1087c312c7c1f094b1707c22ac6c1f1f7b1307c30ec741f15891507c798c641f1dcd0ed64883e15e23c0f8f118b03e67ee340f86258903e3fb6380f8ed68a03e2b5a300f84968803e4fee3ff78b258bfde195637f7847d8a9024fef0a911dfbc2f2c57ef1e5b16fb4cfde152223f78ee58f7de2cb62df78448824d26bef21f712fbc9bdc73ef162f14fbc7e7c63ef1d9f1274487de3c463ef78b318bbde3dbe36f78fef893a24def0af11d7bc5eb455ef1e23197bc92dc45ef16031e7bc340c59ef17a31a7bc218c49ef1d6d1c7bc7db451ef0aa3187bc268c41ef39b71fbbce2045eef2b571bbbcc75c4eef30371dbbc89dc56ef0d2b19bbc2cac46ef164b1ebbc252c5aef08cb1abbc21ac4aef0c9b1cbbc30ec52ef303918bbce75c42ef1dad1f3bc5bf45cef0c311b3bc59244cef28771d3bcdf2c54ef0895193bc55a42f81227785788f1de11e22c778fb88d1de149224779b688e1de706e1dac943bc300460ef1f95103bc2a447f6f092b17dbc34ac6f6f0c4b13dbc592c776f1dcb15dbc7e6c676f165b11dbc326c7b6f179516dbce75c6b6f093512dbc2a04112139b78fca8a6de152231b78430886de56823eb785258bade3c9636b78b2589ade12963ab785e58aade3cb632b7862d88ade60723cb784488b2de2f2a34b78b7e8b8da496f17ad1c5bc788c516f0a91185bc855c416f17dd1f9bc7f745e6f083d1b9bc298c4e6f156d1d9bc5a8c566f3637199bc2184466f2b411e9bc212c5a6f0a4b1a9bc312c4a6f164b1c9bc2eec526f0bcb189bc796c426f15fd1f1bc22445c6f0a95049a4d8de15e226379c408e8de56ae2a3798eb8c8de67ae2237981b8f0de14922c3786188d0de3b5a24379ceb8e0de107628378b258326a606f0af1101bc7e547faf158917ebc22ac6faf0c4b13ebc7b6c77af1fdb15ebc2f343b5933d78b2288f5e11e23dd785958b75e129635d78fdd8975e41b215fc9cebc300453af1f9517a54c75e15e221d7966b8fb5e11e22ed784958db5e165626d786258eb5e12962ad784558cb5e187622d78ac48f35e2b9a1dac966bc300469af0af1126bc24c471af1631146bc250461af1589106bc7f947eaf08ab17abc7a546eaf))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x63218ed690c86119a7d21919397486789e6d2185ab9348614c275218b70954863dc265218414914863f8279218640964862b2669218ec99248619a67121a01082142a24362210b22584863f260c80a090c5914fc431e452f10c7f64dc430c252710c2bdcec4309e12b10df084cc4315952310c5a54f4431da52d10cf13cd44308cd2510c76b4e4431fdb2910c312cc443084b2110cad04e8417c218b229708617366c2184a5930866072742184bc82d5aa8431e453210c5a8488430ba13c10c5654b0430b573410ce20490430c2516f35c0862f2617f2a810c34b42b116021849082502804308013fe0c33c4bf8325e737e0c20444a014fc19c2f9df06787e57c1a68099f066bce6bc0a3e0c7c5cf783346b2de0c7e645bcd6bc18bd692f06b58273c18b5094f06ab8263c1996090f063b2a7dc18aca977062fca6dc195cf937063bda75c1868e857f2ab83164532e0c5ffc8b830c173ce0cf504b3836ec134e0deb04a18149c18f119c7063f2a51c18fcd987062cb641c18fbd9fb062f2a5ec1b480858d2dd830c012760c5eb4ed831d952b60c5654cd831fe52360c5f9457017ac1b66085eb2b58316453560c5eb4958317ff3960d0504a5830c173160cf50485836f413e60c55e4b98315bf3660c5d7499830cdd0ef65d306100254c18b11993062ffe44c18b709e3063e8258c18bd49a3062b5228a2a460c24b4e1831d7d1d65543062af215beb060c791481830c313fa0c2de4be830a711f445bd0618024f418b229dd062f5a57418bff99d068a825340a3a0c5c1416497b418ec98582ab683159335a0c5f4c96833fc139a0c7f84420153418b2298d062ffe4341a8a085652fa831f952ea0cce8cda8316d926a0c5e54ea8308eb2aa0c592c10b56541842185fd28a831fe53ca0c5f94b283094134a0c77b49283156538a0c7654a2832b4130a0c25e412ad41418f229f90665825e41ab009b9062fb24e418fec9d9063f8a5641861299906b1024641bb409e90694825a4185289a90692021ea6a520c5914e4833d412920cc90cc48324412120d7104f883097904935710610026c418600931062c8a7441a4809510619ae64418afb91106121e7841843b96106192e684184f0921061052704186289410619a660418569901063b267f818bc997e062b266f8184d993e061aa677818bd995e063c326781b6c091e062d2a7b818ed296e063d826b819fbf92e06128273818f3294e063f826381860790e0619027d818ad4976063da208c0b6c0c30049b0317ad3ac0c7f94ab0317e532c0cda048b032b9f3cc0c2504b3031ded34c0c252c930315fd38c0c5b04a3030ac130c0c2fac83030a3d3f40c2474bd031f393740c22649d0309a90f7b5da0619e256818b2299a062c46468185269ea06129a5a818b739aa063aee4a8199219ca0613c25281842b98a061052428186289f20615a65c818bc99b20615e64c818baa9d20611aa54818ed299206147a44818b4a9e206573e15fcac40c2004d10316452440c2eb4e1031e232840c7c94c1030ca52040c799cfe0316772f80cc90cde0309e12780c565cee0308292b80c3144ce030ad32380c5e4cf6030af32d80c7d54d60317552580c28f4e60308cd2980c57f4c6031dad2180c29f4fa031fdb2e80c798cda030c4b0fbd534063c4675018f1d954061a766501862591406129679018fed9640619f6279eb480c24b43cc549018b229c4063c8a5101b800984068002410184f09f806ac025e018fec9b806154e4e0199219d80612f20896ab00c788ccc0317fd2300c21f4f4030a7d2d00c798cd40326eb2500c252c19f5720184009480618026201867890806154e7c01863b970067a826c0184a0930063f8274018640950062b2664018fc9910063b26780184299600619a668018419920064bce0a08b800c7c9ca00332433000cba742e2d400186008fffe2f5a2fff9e3f8dffe6cfe27ff8aca8effe2d2a2bff8ed28cffe3d8223ff96ff8f7fe12da22be96ffc30046bff0af112ffc7e5473ff0a9114ffcfdfc63ff086710ffc2e047dff0b09177fcf13c6dff08cd137fc76b475ff1fdb157fc20ec65ff0c4b117fc592c79ff1dcb167fc7e6c69ff165b127fc78ec71ff0c9b147fc224461ff1795107fcef9c16c93f7f86008bdfe3c8a377f8bd689dfe3f2a3b7f9ba18adfe7a82337f84a088dfe3bda3d7f9b4b8b5fe1242357f843e895fe2ffa397f9d678a5fe3fb2317f8bca885fe197a3e7f8fcd8b9fe18960aba9b3fc5eb44cff17e51d3fcda0454ff203f193fc252c44ff0d3b0ef64f1fe10022c7f86008d1fe2c8a247f85d68e1fe2c46287f84ee8c1fe3bba207f8bf38fefe7a822fbf99218defe2cae27bf84148eefe18a22bbf86698cefe15a623bf8ec98f6fe2f262dbf8ac98d6fe16a625bf85798e6fe3eaa29bf8ed28c6fe2d2a21bf8bb28fafe3fca2ebf84a08dafe1a8226bf86408eafe10222abf8fb48cafe11621e20915fc2bc4797f1645165fc7914697f17ad125fc788c717f1f95145fc80fc617f1695105fc76947e7f0d1d179fc79946e7f15fd139fc7ff4767f0a7d159fc7f64667f1dc5119fc7f147a7f1e63169fc7dec6a7f0c4b129fc7b6c727f1fdb149fc76b4627f15ad109fc23347c7f0bcd171fc34b46c7f3c4f131fcae3c747f1e09151fcc47c647f1e97111fc20a418a13c3f8f118b0fe2b36343f85cd890fe1896383f84a58a0fe3ef6303f861d89e7a407f0c011fefc2bc45fbf1e451befc5eb44fbf1e231defc7e5457bf0be519efc7f9447bf22531eefcda045bbf2b9f1aefc252c4bbf17fd1cefc57f453bf1e4b18efc2b2c43bf0b2b1f6fc7bac5dbf0beb1b6fc206c4dbf0b9b1d6fc5d6c55bf0adb196fc79ec45bf1d7b1e6fc771459bf1fc51a6fc347449bf0b1d1c6fc247451bf0be9186fc967c41bf1d951fafc288c5ebf08cd1bafca27c4ebf1dad1dafc250456bf0bb519afc7f6c46bf083b1eafc2b045abf0cc11aafc23d44abf0c4b1cafc592c52bf1f3918afc7e6c42bf1f7b1f2fc77ec5cbf09ab1b2fc30e44cbf17951d2fc798c54bf) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x76318584958c62fb266318fec918c6154e7a3184f0968c6d3a26a318669928c615a672318ec9948c62f2662318bb9908c615e67c3185ca970c65cb66c31b818930c63c767431869d950c61896643184a5910c6199678318495960c62b3668319b40920c6513e1594b818c5eb4a0631e233018c7e5480630a913fe8dc744bfa372d137e8c566c9fa31d9b3be8c2e6cafa30c4b33e8c592c8fa3094b3de8c772cb7a31f9b35e8c596c97a3086b39e8c77aca7a31f3b31e8c30ec87a31fbb3ee8c2244bba3179536e8c24d49ba31dad3ae8d3644aba3087d32e8c33f48ba31f633ce8c77b4b3a30b3916355a7462c8a49d1856283142e3a30cd328e8c2b4cc3a31d9320e8c5e4cfda317732f68c2bccdda30b952768dcb44eda316952b68c7694cda34d912368cae3cf5a3087b2d68c2334d5a30b4b2568c28ec3b5972d18b2294b466d0262d184a590b4615967cd1859597346513e6cd184789334612f20d26ba68c5914a9a31e453268cdd0c89a33d413c68cb7ecb1a366913468dba4491a36ec13868cad04a1a351913068c5f6481a31fd93fa8df104dea15f5190ce83142dea3675127a8c243ceea33c7f2ba8c27842eed67518b2291d46b6a27b5184bc8215ab6a3164535a8dcd4496a30979064b5cd4610025351860098d46c2a24351a0a89f5461aae5d51867b9b54613c24d5186289d54619a655518569995463b2645518bc99e5462b26595185a99a5462ee6495185799c546172a5151a6c88c6fac2a30ac50b225054618027e51b628979462dc26e518f709394613c27651b9009594618ee6651844b919463d827a51a0c8969462d2a6a518408929463ed272518bb29494610a2625186699094611627c518ec99714616a61e20b628c200498a30c013a28c33c4a8a316453228c5eb488a316233c28c3144b0a30cd33428c2b4c90a31d933828c5e4ca0a315933028c21cc80a317733fc8c7a2cbf230af337c8c2e549f234d913bc8c5a54af231fe533c8c5f948f2309413dc8c77b4b7230d4135c8c2cf497230c8139c8c57f4a723081131c8c7da487230abd3ec8c2564bb231ef936c8c561411454d918bd69d6463b4a559195c7996463eaa459184669e646147a59918ed69a6466d2e4991841d9c6462e3a5090a8c8c5914c32317ff30a05064610027e918b7097a463dc27920b748c59149d2317ff3b48deb04ad2332c1286059a4615e246918acd9ea4617365a9186259aa4612964a9184559ca46187652918ed698a462b5a42918ee694082f9230c012e48c7e54d9231fdb2648c30ece9230c4b2a48c252cc9231f9b2248c596cf1230b9b2c48c5e54d12309352448dbb04e12309211107542462c96609184fd87b8a812308013f88c33c4be2316233788c5ffc9e230b013b88c5c04ae2309613388c55848e231d613d88c2d84b62308093588c302496231ffb3988c781ca6231ec73188c2f1c86231fc73e88c5e44ba2337433688cb7ec9a230cd33a88c2b4caa2332c13288c764c8a2317933c88c21ccb223160b3488c7a2c922317b33888c2bcca22308a33088dd844822317ad3f08c5ff4bc231ffd3708c21f49c230b3d0ef65d8462c8a56118f22998462fb246118fec9e8463e0e5a1185839a846adc24a118ac29c846147a52118f2c98846157a15fca108c2004f8230cf12e08c5914d8231e452608c2eb4e82316232a08c5ffcc82362e12208c2c04f02317012c08c2584d02315612408c7584e0230b612808c2024c0230c092008c7fecffc31e072ff0c7b1cdfc30bc727f0c7f1cefc308272bf0ce17ccfc33c3f23f0d3404f7c33d412df0ccb04d7c3560125f0dbb04e7c317d929f0c7f64c7c316a121f0c7c1cfbc30b072ef0c5e44dbc30cd326f0c2b4cebc31d932af0c5e4ccbc3087322f0c582cf3c31e8b2cf0c5eccd3c30af324f0d5b84e3c30a3d28f0c78f4c3c3093d20f0c57f4fdc31e6d2f70c228cddc30abd2770c23a4edc31585052c55b862c8a66e185d691b863eaa7ae1844c96b8619326ae1840e92b86128a72e18f3694b8611d20c58b170c5eb485c31e233e70c5ffcb9c34fc13670c57b499c316033a70c780ca9c309033270c340c89c316173c70c245cb1c315b73470c76bc91c31def3870c2f7ca1c308bf3070c75b481c31f6d3fb0c268cbec309bf37b0c8f64c6c14f618b6982142eec31e452bb0c76142b7167618fca91d862b5a7b618fed96d8618966b618fcd92d862cb673618bca858d2a6c37b41066958d86bd42436185f29f5863fca6d60aeb0c34b42b596d618600935862c8a7561b1d095586d742656186259158610967961851596586115669618ed5925863cd6716184a094586ccc261618bfe905863f767e6184a5979863af65f20b730c564c9cc317d33b30c3204acc31fe105045998615e246618f229e9863f2a5a618f3e9a986106a4a61851a9c9861a3252618ad69898610764261861d9f18614765c618b259b18612964c6185a59d18616d654618b5d9918617364461843d9e1863ffa5861865e9a186df4248618be29c186138a50619ad29818650c24061a4d09fe862b125fa1863887722df430c0127d0d1e84ef431d952bd0c2f04cf4315c10f4c51e8618027ba18b6096e8619821e98b5d0c7f6c97430bbb39d0c56b4a74308350bfe58e863c8a43a18fca9f6862fb25da18fec9b6863b8a4da186129d68641da55a184e799686934245a186259e6863fb659a1855d9a686177661a0a4d0c31ace34317eb28d0c2fa4137161a18ad690686197a7ea1841a857f2bd431e453750de2849d437aa13b50c5ff4ad4317d93350c7c3c8d43542120905ea8618025aa18fca9aa8617764aa18fdd9ca86189652a184a598a86109642a18fcd9f2862cb65ca185cd9b2862f2a4ca1849a9d2862b2a54a18b4a99286124244a18f6082502f14316452c50ca484d1431e7d2450d5084e14341212850dbc84c143179b2050c2d2cfe430b7b2f90c5f0c52616f21840093c86180277218b2295c86152267218aca91c862d2a7b218ed296c863d826b21a89092c8618967321866594c863fb6) (ReplayFast.packedGroup 6 0xaf12014c7e54ff931f992fe4d0324df93167d27e4db724ef930c4b2be4c75accf931fdb23e4c2aecf7930bbb2de4d82c4d7931dad25e4c56b4e7931ffd29e4c8a94c793339d21e4c32f4fb9315892ee4c59243d316dc986789372615e275c98b22957263c4665c98548917263b9679c98fb5967263ef669c98fac927263cc671c98bf094726192261c986a49072613927ec98ad697b2610766ec9851d93b262c9676c985a595b2616d666c9843d91b2672f27ac98ffe96b2611ae6ac9851e92b2613c272c9a66494b262f2262c98fc890b262b427cc98f50973263f926cc99c8f8ef0299930cf13a64c5914a9930cd33264c2b4c89931d933c64c5e4cb19317d33464c26cc919317b33864c2824a1931e193064c2814193140c98bfe9fd2611b25f4985dd9bd2618961f6aa7a4c7914ee930a912ba4c2f14ce930a2923a4c32443eb17b498b2296d262daa6b498eec9d92296930af139a4c7914a693159b31a4df9248ee1434985789f5268a921e44aea4c5eb4da931e2326a4c75f4ea93157d2444555263e7a65498b9e912228a930d3b3ca4cdd0cb293094b34a4c28a492931e2915c35c52615e251498f22985261776414996fd9f92618965e4985149b9263c524e49845585622ec930af12b24c5914cc931e232324c5ffcf49350492d24c3534d4930b4d2524c7b9ce49317372924c7dbcc4931edf2124c577cf8931fdf2e24c2ab4d8931fdb2624c30ece8930c4b2a24c252cc893084b2224c78ecf0930b9b2c24ccb04d0936ec12424cad04e0930979062b5412615e260498b22901263c8a7f898f1197e262ffe6f89a54493e262bf277898efc95e2618ce678985eb91e263f9e7b898b5796e26135e6b898bd792e263e127389a6c494e263c4a6389861290e262fb27d898fec976263bee6d89988f95a229b1366892ac45d626119a08d4aac4c5914cb13698922c4c79f4f31309792cc4d6a243c8969898b22926262ffa718985dd946263f76618986259062612967e89842597a263c766e8985cd93a26dd82768995a095a2612f20996b344c59148d130add3d44c55e410dd5a8984cb9aa2612523ce6a544c7914e51378092944c2894c5131e252144c28a4f91309292e44c78a4d91347092644cba741a4d74898acd9522681120b9ab244c5c742d2944898bd69e2263c465889853e9a22610fa48898f319c2263bda5089867d9822612960d3aa044c312cfe13094b2f84c78ecde131f7b2784c7eec981177098f3195c26179a6709849682ab28e130af13d84c5914b61315893584c22ac96130aab3984c5aaca6130c4b3184c252c86131f4b3e84c332cba13159b3684c2eec9a13097b3a84c34ecaa1316fb3284d64248a135e093c84c25e43e2d590986009a4262f5a490985489c4262d4a51098f52984262b0241098fc09f82614c21e94af04c5914dc1317ff2704d6824c2817609844e95826128266098ff285a528c1317e53d04c25f42c695a098b229a8262f5a4a098f119c82662625209a604988262c0642098f019f02616ae5c0984119b0263af20bbea604c788ce81332c12a04c5ff4c81341112204c29f43cc578098b22960262f5a68098f11920262ffe7009b878940262dda60098f76900263dba7ff18bee97fc63fba6ff1861e93fc6138e77f18ff395fc615de67f1856f91fc63e7e7bf18ab696fc697e26bf196eb82e6a97e30af139f8c5914a7e330d931f8c57f487e30bbb3ef8c5eecbbe31fbb36f8c21ec9be30c4b3af8c592cabe3094b32f8c2d2c8be3084b3cf8c28acb3e308ab34f8c2dac93e30c9b38f8c2caca3e30a3b30f8c76b483e315ad3f78c2334bde30a2d3778c34b49de315893b78c7924ade316493378c29248de315cd3d78d2bc4b5e32b413578c25e43cad4af186009cbc62c8a52f18eca98bc62b2a42f19ceb9f3c63b4a5cf185e09b3c63fca4cf185cc9d3c63eee54f184f0993c6571e44f1a4789e3c63cae58f184149a3c617420c50a478d830411e170f18600943c62c8a60f18bd6903c62ffe7f71adb897dc62d4a6f718f5293dc612ce77718af795dc62fde6771907891dc6cd223c3ebdb8c7dec3cc55b718b229adc63c464b718bff9cdc684225371855198dc612c64371a2389f5c62d425d71a2b89b5c6182e4d7184db9d5c66e8655719ea0995c6cd2259c0a2b8d19c4f2e366712cb8df9c4d2e3717124b8d9a44488171718600945c615e2617186a8905c616a25470bf38c2cacbce3172b3738c252c9ce30b4b3b38cda04ace3179b0aca599c6d4e21e44a338c7914f4e352712d38ccb04d4e32ddd2538c3094e4e30ba123e0549c6180262718578909c63c767c719ba1971c618966c7186a8931c616a274718495951c616e2647185d08349a88e316453c38c5ffcb0e340913438d5ec490e31e673838c7f5ca0e309ef3038cdd0c80e33d413fd8d9a44bf6332c137d8dbb049f632b413bd8c25e42b2d57b1be9899ec66bce47b186009eec615e25bb18bff9aec6ee624bb185289cec610ce53b18b7398ec62fce43b1860b9f6c63d025db185c09b6c63c124db18b229d6c62f5a55b18f11996c63f2a45b185489e6c69e6259b19e029a6c6c16249b186259c6c63c7651b1a088986c62f7641b18fdd9fac610f65eb18b259bac612964eb185a59dac6139656b185b599ac6193646b185659eac616565ab185cd9aac614764ab18ef09cac63b5a52b1846698ac619c642b184e69f2c6e1625cb18ed29b2c616ca4cb1844e9d2c62f3254b18553992c613c244b195c79e2c6789e58b186289a2c6105248b190d58349ae1631d952858c5ee4513d60b18f11902c63fb67f3185dd97cc63b5a6f31867187ff29e632e5b0b225dcc62c8a57318bff99cc66e8647319ea09ecc65bf65b31b3489acc6ed224b318bff9ccc6dd825331a08898cc656824331974e8255afa631e452e98c5ffcda631fc52698c3094ea632ddd2a98d14c4ca6370010f5b514c6180279318578964c62c8a69318f22924c62ffe7131ba68944c61aa261318ba8904c62dce7e318bf3978c6182e6e318f40938c61702))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa2538ecc28a4a3b31e2930ecc288c83b315893f6cc8f4412f55ed98f229bb663c464ed98fed9db66187656d9862599b66129646d98fbd9eb663af65ad98f319ab6614464ad9861290442e5b31e45296cc5eb4c5b31e23216cde364f9b31e252e6cc76b4d9b31fdb266cc312ce9b31f7b2a6cc798cc9b31763226cc2a0c752d78d98bd6963662ffa68d98ffe92366822270d9848e91222a1b31e45306cc7f6c81b30c3b3facc312cbeb3094b37acc7dec9eb31d7b3bacd3024aeb30c25051159d66139a47598f229ed663c465b599cf39ad663cc64b5985149cd661a5a2d9ea9acc7f6cc6b3083b21acc312cfab3164b2eacc2d6cdab30cdb110253566180275598bd6955662d4a65598f5291566188e79598537965663ede69598f379256696921694b8acc2bc4a2b31e4530acc788c82b315f93f2cc2fe4bcb3168f372cc21bc9cb3092f3b2cc23e4acb31d83332cc34e48cb30a233d2cc77acb4b3164b0abd5a96612961d7aa52cc7914e4b31779292cc23e4191d625986009096615e27c5986a8971663ea26c598473931662b4e74598ec19516614466459847a911662af678598b258336ab0b317ad342cc7dec90b30cfb382cc312ca0b3094b302cc25ec80b30d3b3fccc288cbf3315830ef65be663c8a4f998f119de6619f25799861199e661446479997619ee6612965b9985559ae662b564b998f5d9ce663f765399867d98e66db3243998f319f666b3325d998bb18aa5adb3317ad26ccc788ceb331f952accc328ccb330a7d22ccc57f4f333091d065e5666615e269998bd6926663c4671998f3194666a532619985419066611c67e998fb197a662d066e998ac493a663bda76998f1d95a662e766699862591a663e967a99844d96a662b366a998ba592a665e4e729995a087652a53317ad314cc788c85331e633e4cc2a0cb9331ded364cc24ec993320693a4cc592ca93315b1324cc76c48933167b04e15e2663d061e62ac4cc25ecd1330b7b244cc312ce1330b4b284cc212cc1331e3b204cc5e6cfe332b41376057c66a6c21e6cb78cc79149e3317ff3b8cc264cae331e930adf59c661802471985789ec6610825b198b848c47ad6331fff258cd0c64e6330a57298cc247cc633084d059f50c66da327d198bc697466171a1756b68cc2e5c9a331f8d064f5d4662ffe5519bc8c994662e3e45198b5a8307af23317ff2c8cc7ad4d2330cb505cf524663af60a22b88cc5914a2330bad308cc588c823309dd3f0cc5774bc330bdd370cc79649c330945064c5d866883256198b179986614ee46198f089e86613c25a198fc89a86619a64a1985699c8662da652198ec9988662f26421984299f0662b265c1984399b0662c164c198bd99d0662d665419acb4990665c7243e8a20cc93a4f03368192c0cc7844e03168198b229206612f21796b80cc5914a0334019300cc25e4aad1401984f09ffa63f225fe986699bfa615a64fe98b699dfa63b2657e98bc999fa610a647e98ac99efa610e65be98b059afa62f664be98b599cfa6b2d243e8a9f4c24f4114563e9853a8599287d316453ef4db7a4bbd3097906ab5b7a62c8a4de985d69d7a612f255e986a2997a63e8a45e98bcb9e7a6a3d259e984ac9a7a6143249e984de9c7a63b521e6ca8f4c2eb4c3d308e920f4c7fa4fdd31e6d2f74c78f415316ee98be685f529dd30af13b74cc984add32b411e8659ba619e246e98b229eba63dc25ae9a0c89aba614124ae98fb49cba6130a0c58a974c2004c5d30cf12174c5914f9d317ff2e74c5f24d9d31fc92674c20a4e9d30b452a74c2824c9d317d32274c7f4cf1d308332c74c30ccd1d31d932474c5e4ce1d308532874c294cc1d30cd32074c31ccfed31f932fb4c76ccded3536927b4c27bceed30b9f2bb4d65a4ced3756923b4c7844f6d316192db4c5e44d6d30c5925b4c5b84e6d31f69064054da63c8a63698fec90da6aad27d69bab4975a63cce6d698be7935a649d21596bab4d65a4f2d15569853b995a6154e456992748225af2d309e134e8565a6100269698ad0925a63d420c80b8b4c3004a2d31e4530b4c5eb482d317ff3f34c34a4bcd308a93734c32a49cd30aa93b34c5aa4acd31e073334c5c9c8cd308a73d34c775cb4d30bd73534c2cdc94d317373934c2adca4d309b73134c260484d317813e34c2db4b8d30ced3634c58dc98d364693a34c7894a8d30c2516ee591a62c8a44698eec9e1a6600a7fa8ac34c788cd0d31f952434c338c197970698578941a63f2a60698548901a62c921de0bfd4c2bc4bf531e4537d4de6a49f530bc93bd4c2f14af530a2533d4c28a48f5309293dd4c78a4b7531f1735d4c562497530ba139d4c22aca7530cab31d4c312c8753164b3ed4c2eecbb530bcb36d4c23ac9b531feb3ad4c56ecab5317fd32d4d3d248b53225d0bbe5e6a615e259a98f229a6a63c4649a996ee9c6a62b8a51a98be2986a6c05241a9856b9faa63c225ea9a6149baa618964ea984559daa62d3656a984dd99aa63ef646a9b7949eaa62ffa5aa993009aaa62f764aa98fdd9caa610f652a98b2598aa6129642a985a59f2a619365ca985cd9b2a614764ca98ad69d2a6d15254a98f31992a63b9a44a992619e2a62b1258a98f1682852d1530af12454c7e54e153162d2854c2cb4c1530a152054c5624fe5316952f94c573416c96f29867893ca62c8a77298f1195ca63f2a6729854891ca6157a7b298bbe96ca619466b298b0992ca62b5a7329841d94ca6147663298b2590ca616967d2984e5974a616d66d298b5d934a610f675298ffe954a6197a6529858c914a63d3279298570964a63bc269298ec4924a6ac5271298fc8944a619a661298ec9904a62fa67e2984d9978a610e66e298504938a62c32762984c287962ac530cf13314c59148c531e453d14c5f24b45308293514c2d1494530a093914c7c5ca4531fd33114c2de4845317933e14c7b5cb8530c733614c5da412b14c298f119d0a63fb6542985dd990a6c16244298ad69e0a62ffa58298b099a0a62efa48298f319c0a62b7650298b25823eac053) (ReplayFast.packedGroup 6 0xa1d2c62c5cf4d18b17fd2462c79f410ed70c58400943162c4660c58bff9031613c27f45a0c897d162c326f45862c93d163cb2774584f495d16144267458ede91d1617c61f48bda2c2144b68b3e8320105ad162f724d44a5a2c7cf43cc57345857894d16822263458bfe90d16454a7d45853e975162b126d45af6c975829a8b16453aa2c5eb4aa8b668532a2d69148a8b283d3ca2c327cb28b484534a2c7ee4928b0a7938a2d68e4a28b504530a2c2d3c828b098f3f22c56b4bc8b15833722c24b49c8b0d2d3b22c77b4ac8b68053322c330c8c8b164b3d22c55ec18455a458f229a9162f5a4a458f119c91665825245a5c298916f1b24245ad1c9f116a08a5c458fec9b1163ec64c458ad69d116125a54458f31991163ef6444586259e11615765845b8c29a116b0d23696a422c5eb4e08b161d177e541163c8a60458f1190116f1b27f85ad1c97e163fb26f858fb1986129f0b090b3bc2ca47cd50957858f1199e163b5a47858ad69ee16d7725b858fb19ae161a5a3036a5c2c7914e70b17ad29c2c788cc70b32c121c2ddce4fb0b78d92ec2c7d8cdb0b1fd926c2d8614eb0b15ad2ac2daee4cb0b092d22c2c798cf30b1f7b2cc2c312cd30b0c7b24c2c7e0ce30b091d28c2c5c74890161858f11906163fb67e85841d97a1618966e858b2593a163ef676858b5d95a16db321e62b342c59148d0b62053d42db81442795a858ee087592d50b0cf12542c5914e50b0a092942c5f24c50b08012142c33c4f90b16452e42c582cd90b1e0b2642c242ce90b0d0b2a42c764cc90b17932242c214cf10b1e532c42c334cd10b0c732442c20cce10b15b32842c594cea096085846885e22810b0c4b3f82c57ac3e715f058f119bc163f364f05852d9dc161896570585a599c163fb64705857d8fe6af60b1e452d82c5eb4d60b17d92582c79f4e60b0bfd2982c5ff4c60b67612182c2874fa0b1f9d0ef6574162f9a6d0584969341667da3902ba82c2824aa0b0a113282c26148a0b1d913c82c5b84b20b09e13482c3204920b16193882c7da418b151058b22984163dc2410584029f816159a5e058ee885e22dc0b76052702c7d745df97605ad1c95816144666058abd918163af67a058b259681612966a05861d928162b5a72058496948161a5a6804b102cc90c840b32c13e02c9104b80b44793602d0be4980b1dad3a02c56b4a80b092d3202c34b4880b59f93c02c21f497f15805974e85d5ad00b0af12402cbfdc3c45700584009401619e2600585d6900162c467ff9854c97fe617666ff98fd993fe63b2677f98f2995fe62ee667f98b7991fe619aa7bf9865296fe6129a6bf98eee82e5297f30af139fcc5914a7f31e2331fcc55e487f30a793efcc25e4bbf3175736fcc2a5c9bf30a233afcd6164abf3097b32fcc798c8bf30c4b3cfcc77349c9159f985789a7e63c8a49f98f119c7e62bfa51f98bfe987e619c641f98fe29fbe63fb25ef98f319bbe6606e4ef98fbd9dbe6149256f9862599be62bd646f9855d9ebe612f65af9ac349abe614464af9ba3c9cbe63e723a3ca97cc7da4c5f30ce904fb50be618027cf98578973e63c8a6cf98bd6933e63c4674f98fca953e6152264f98fed913e6107678f9a86c963e6189668f98b25923e63b9670f98455943e618d660f98b75903e62fd67f798fcd97de62cb66f79853d93de63ef677798efd95de63bd667798f9d91de613f67b798bca96de698126b798ee292de63f8a73798bec94de6dcf263798afe90de6f1727d798490975e611226d798664935e6128275798696955e62d8265798560915e6cec279798f9c965e617ca69798bf2925e6187271798ef6945e617d261798f5c905e6167a7e798f61979e61a261e62b73cc30049cf30af13b3cc5eb4acf31e23333cc29f48cf3087d3d3cc33f4b4f31e63353cc77b494f35f39393cc7734a4f31589313cc34b484f374793e3cc3274b8f30c95363cc559498f360210f1a5d1e6180254798bd6991e62d827608a23cc7914f0f31e232c3cdaee4d0f31fdb243cc20ece0f30c4b283cc592cc0f31f7b203cc27ecff734c092fdcc7f14df7317d927dcc7f64ef735bb92bdcc29f4cf730cfd23dcc798cf77367590f7156ee6a77215fcb5dcc76b4977315ad39dcc24b4ceb153b9860098ee62f5a43b98fca9f6e63fb65db9841d9b6e6d1724db986259d6e62c9655b984e6996e616b645b9866d9e6e62d7659b9865e9a6e6938249b9868e9c6e62e4251b985f2986e6128241b985da9fae615820cf4af5cc2bc4dd731e45275cc2094ed730a252b5cc28a4cd731e29235cc34e4f57315892d5cc8f442bd56ab9857892ae63c8a72b98bd694ae63c4662b9a08890ae63bda7cb98f31972e67cd66cb98b7d932e63b5a74b98fa5952e6145264b98f14912e62d561588bc5cc24d4b17317e512b75a2e6a17248b986969c2e681726760a85cc9104c1737c91205cc2f94fe730c9529ac57ce63c466f398afe93ce63dc64408bb9cc7914ae7317ad339cc788c8e734e393d9cde364b6731e25359cc7f6496731dad399cc7f6ca673083b319cc312c8673164b3e9cc7decba7316bb369cdb6649a731e633a9cc5d8caa7315fd329cc21f48a731ded3c9cc5e0c747959399f4e82b4ad27316d3249cc214ce27315730f8a544e618a2613992f3904e613c23ac2bf1cc7c54bc733b3d0be95b8e63b260cd2a71cc7914ec7346392b1cc29f4cc7374690bfe518e63c8a7a39b11c8788ab4731e45351cc788c94737bd9391cd9764a4734039311cd90e484732ddd3e1cc76b4b8730c25361cc7f6c98731ffd3a1cc312ca87317633db8590e615e244398f229e0e63c4658398f129a0e6145248398f149c0e63ffa50398ac4980e62ec62ee6a01cc2bc4ffb31e452fecda764dfb31e4527ecc30ecefb3094b2becc75eccfb30a2323ecc23e446397bd98f2296f6614fa6bd9849692f662ffa73d9855694f66184a63d98fec90f6610767dd9861d977662c966dd984a5937662d7675d98ebd95766db320a22b2ecc2bc48bb31e453cecdcb64b3b35ed934ecc76b493b3)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x163f3eaac34fcbaab08b736aac33bc9aab1e0f3aaac2ddcaaab1e7d32aac5ee48aab0ac53caac5b14b2ab1f4534aac55e492ab1fb938aac29e4a2ab097930aac2cfc82ab0ccf3f2ac5e3cbcab0a57372ac76149cab09053b2ad9a54acab17e1332ad86548cab0c813d2ac564cb4ab0b93352ac7e4c94ab0c53392ac764ca4ab1793312ac214c84ab0a533e2ac2cccb8ab0cb3362ac79cc98ab168b3a2ac762ca8ab08d3322ac22cc88ab080b3c2ac262cb0ab1df3342ac244490ab1749382ac2d24a0ab5d95302ad4e5480ab1fad3fcac2fb4bf2b17a537cac57a49f2b35433bcac7c54af2b0a1933cac2c348f2b0c4b3dcac7aa4b72b165f35cac57ac972b0d3139cac760c3e71539585d698e563cda439586349f6562b3a0a18aecac2eb4db2b162326cac2c54eb2b17a52acac2e94cb2b0d5522cac2554f32b1e6d2ccac320cd32b15b524cac2d8ce32b17f528cac250c114561958678906563fc27e95998397a5614126e958be993a563b267695859995a563ce654a4b34ac20048d2b4b153d4ac2144b52b0cd3354ac2b4c952b16d3394ac764ca52b1793314ac214c852b15933e4ac5cccb92b1573364ac3204992b64953a4ac5e94a92b16e5058a59256cc4a0baca24ac5914f12b1e452c4ac7ffcd12b5115244ad0254e12b0993284ac5a4cc12b1579059f502563ffe7f15be8a97c56ee2a6f15869f93c563d6a089ebb8ac5914ae2b1fb9338ac59148e2b15793d8ac25e4b62b6b192b0a5ac562bca1e6ca58ac5914e62b16b3298accc1cc62b0853218ac5f249ec17d158b22974563ffe6d158562934562af275158fdc9545614f2651584bc91456ba4a791584cf964563f3e6915842f924562f2e71158fc69e192a22b1645308ac7ffc822b163f3f0ac767cbc2b1eb5370ac2c7c9c2b0ac53b0ac29e4ba495615840099856f0ca4615b2329e85694ca5a1586409a85618224fe4a50ac2bc4e42b1e45290ac788cc42b1705210ac7c14f82b15892e0ac798cd82b1f43260ac59f4e82b0d132a0ac5b24eec1641584c1877b2882b0af13c0ac7914b02b0905340adbd94902b097b380ac75eca02b0c4b300ac252c802b08ab3ff2c2c6cbfcb0b2537f2c28a4df894fe586789df962c8a57e5b8f299f96141247e5856296892f7cb1fff2df2c29bcd7cb1eb5067752f963c8a73e58fff94f9611be63e58f0790f9616ee7de5848f97796167e6de58667937962f1e75e5856e9579694b265e58ec291796120a79e5b7b296796164a69e58ebd9279612960b1ab8f2c2bc4a3cb164530f2c791483cb1fff3f72c3524bdcb17c93772c21449dcb0cd33b72c764cadcb47653372c5b1c8dcb15e73d72c22dcb5cb1f2f3572c33bc95cb08df3972c783ca5cb0b773172c247c85cb0b3f3e72c333cb9cb0add3672c5de499cb1d853a72c29e4a9cb09793272c5e3c89cb0a573c72c2414b1cb6f653472c25ec91cb1d7b3872c312ca1cb094b3072c22ac81cb0b1b3fb2c5624becb162905925bd963c464f6586119dd96144657658fa199d9619867564a3b2c7914f6cb1eb52db2c25dcd6cb0b4f25b2c8b0ce6cb0c9f29b2c787cc6cb0c2f21b2c29bcfacb1d672eb2c591cdacb0c3726b2c5de4aac97565ac2c9e262aacb164532b2c79148acb0a793cb2c25e4b2cb098f34b2c2e5c92cb090538b2c24a4a2cb0b2530b2c246c82cb0d1b3f32c2c6cbccb0c4b3732c592c9ccb094b3b32c212caccb08ab3332c77ec8ccb09ab3d32c2dacb4cb1deb3532c2cac91494a6586789c9962c8a52658ac9989963f2642658ec99f19610a65c6586699b19610664c6585049d1962f9254658b0882142c8cb1fff2232dd464133d786584009619615e268658b22921963c8a70658fff941962f72606585629019614f27fa584bc97e96ba4a6fa584cf93e96128e77a58f4f95e962ece67a58b1791e962c6e7ba58f3796e962b1e6ba5840792e962aee73a5842f94e962e9e63a58bcb90e96120a7da58ec29769612526da5859293696123675a5868d95696163665a58625916962c9679a584a596696109669a58455926963bf671a584d59469616d661a58ef59069616567ea5a45297a963b266ea5866993a96166676a5865995a963ce666a5842891a96a94a7aa5864096a9617266aa58bc992a9611a672a5848894a961a9262a58ac490a9614627ca584a497296d00a6ca58656932963e8674a58b3e8344aa94b08013252c3084894b08213c52c2c54b14b0a193452c5e9418d148a584009c296180250a586789829615e240a58ac99fc962fa65f2586409bc9614124f258fe09dc961a92572584a099c962b12472585349ec963c625b2584a49ac962f324b258bb89cc9612725325b40298c96195a4325847e9f49615720d12ae92c2004da4b0cf12692c2eb4ea4b5a252a92c2824ca4b16112292c2144f24b0cd32c92c2b4cd24b16d32492c764ce24b17932892c214cc24b15932092c5cccfc4b16b32f12c55ccdc4b0c812712c3394ec4b0b152b12c5e94cc4b1e6d2312c31a4f44b16e9050c5689610026a258be992896106672258ec99489610a662258669908963f267c2584289709618220c80b612c2004984b0cf13a12c5914a84b160b3212c242c884b0d0b3c12c764cb04b08533412c794c904b0cd33812c20cca04b16533012c2824804b0c813fe2c5f24bf8b1fe104285bf163c521588a7e2c5cf4ef8b1f5d0ffe55f1615e267c58f1191f161a9a7bc585a682ab2b78b44c535e2c2ff4978b1ffd39e2c79f4a78b1f5d044758f16174a1f14a1e2c33c4fb8b16452ee2c582cdb8b090b26e2c764ceb8b08532ae2c334ccb8b083322e2c3144f38b17c92ce2c7f24141169c5bb0292716a08a5784b8e2c5ff4a38b1ffd30e2c29f4838b087d3f62c28f4bd8b7589355c5bb163abe4ec584f09db16174a3c4eab62c32c43c4166c5a01085e428d8b1d5d3d62c7d743bd95ac584009ab1619e24ac58b229cb162b2652c58be998b16126642c584d99f31610e65cc586459b31619024cc585049d316102254c58be499316130a70c4a262c5eb4f18b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6e4d85d29393618a2764d8669959362da6664d8ec99193610a67a4d8ac9969362fa66a4d8ee9929362ae6724d8504949361a2a624d8f98909362dca7c4d8f38971363da20c80b626c5914989b098d3a26c5634a89b16bf3226c75e43cad444d85789e1362c8a584d8f229a1363f2a484d8b049c136170a504d8ae498136159e404d84d69fe3618f25f8d85e69be36131a16bea7c6c2bc4ef1b16452bc6c7914cf1b1f9523c6c2c94f71b0ac52dc6dba34d71b1e5725c6c59e4e71b1d7929c6c7e3cc71b16bf21c6c2414fb1b0d052ec6c2e34db1b098d26c6c7ddceb1b15892ac6c2c7ccb1b095f22c6c2f34f31b09e12cc6c22d4d31b0ba524c6c26b4e31b0c5128c6c34b4c31b16d320c6c767cfd1b08532f46c7d94b4e96e8d8b2293a363c8a768d8fc695a362f1a668d8b5f91a36163e7a8d8f3c96a36116a6a8d8fc792a36a51a728d848293232a51b0c513146c5b4c851b08533e46c55ccb91b17153646c2b945d054c8d84f087ddae91b0ae12a46c2784c91b1d990fbb512363b5a788d8ad696236119a688d8be692236c21a708d8567942362f72608d8b2290236be1a7f0d843c8795abe1b0af13786c79149e1b1f953b86df434ae1b16093386c57248e1b16c93d86c2f34b61b0b253586c5dc4961b0d313986c24c4a61b0c853186dc1a4861b0b690acc5f43618025d0d85789b43615224d0d8ac49d4366106550d852499436148a450d84789e4362ee2590d86909a43614e2490d85169c4362fd2510d864883362c21b16452086c7914fc1b42752f06c343cdc1b09d92706d3dd4ec1b16bf2b06c5de4cc1b6a0d2306c5a84f41b76752d06c2e843cad6a0d857892836fbea720d8ac4948366106620d8ec4908362c927c0d8f2497036150a6c0d8ecc930363eee740d84f095036d01a640d8f2b910365b26780d858f96036116a5574b406c5914901b08293806defd4a01b7b453006c7644801b1f353ffac22d4bfeb17e137fac20449feb0a113bfac767cafeb0b1f33facec7c8feb1fe5049a5efd619e25bf586699afd63b264bf58be99cfd6126653f5850498fd6142243f58f9887d22fbeb08012efac33c4dbeb0af126fac5914ebeb1e452afac7e54cbeb0d4922fac5824f3eb15c92cfac5b24d3eb0d2d24fac2f34e3eb0b2528fac767cc3eb17b520fac7fe4fdeb1f352f7ac7844ddeb48f5277ac795cedeb08292b7ac2144cdeb0cd3237ac2b4cf5eb1d932d7ac5e4cd5eb1593257ac5f4ce5eb15f3297ac7fccc5eb1e33217ac2824f9eb15b52e7ac7b84d9eb1789267ac2b44e9eb0cd12a7ac7e3cc9eb0c81227ac760cf1eb08b12c7ac2794d1eb65410411523d6180270f5bb3a943d62ee260f58560903d61a627f7584a097dd618726f75859087ae29eeb0af13bbac7914aeeb15c333bade9d48eeb1e573dbac2de4b6eb2d9335bac2c7c96eb08b539badd9d4a6eb16a131bad55d486eb15c93ebac5b24baeb6a7536bac2c949aeb17713abac58e4187155758578995d62b1245758b249e5d63c9259758ae69a5d6149249758ecc9c5d612be51758bb8985d63eee417585d29f9d63f625e7584f09b9d6789e4e758b6a822b2eceb0af12b3ac7dc4cceb08f1233ac56c46a017a758ebc85912b4eb1573068a5a9d615e24a758ae49c9d62d9252758f16989d62d8615b8a13ac7914f8eb1d852e3ac2b64d8eb17b92a3a531d615e27475b7f287912a8eb0af1323acc20c88eb09c90ad65e1d61002587586789a1d62c8a48758f229c1d6175a50758bd6981d62c4640758f119fed62ffe5fb58fff9bed62f724fb58b629ded61a8a57b58fa299ed62af247b58fdc9eed614f25bb584bc9aed6c32a4bb5ae929ced6190253b58ac998ed6172643b58fc99f6d618a65db58ec99b6d62f264db584299d6d614a655b58599996d6196645b58f399e6d619e659b58b459a6d63b1649b584699c6d6116651b58405986d6151641b58fc59fad63ee65eb584c59bad63be64eb584889dad6172a56b586a499ad62e9246b585a49ead6bb2a5ab58bb29aad6a72a4ab58fd69cad617da52b58bd298ad62bd242b58bde9f2d63e2a5cb5850c9b2d6161a4cb58f7a9d2d61a1a54b58f54992d62fda44b58ff19e2d616aa58b584519a2d6119a48b584b19c2d6e66a50b5af1a982d63fba40b5861e9fcd618c65f3585319bcd63b8e4f358ff39dcd62c7e5735868799cd6159e47358f2b9ecd613265b358ec29acd612524b359a8182b62e66b1e45299ac5eb4c66b1e23219ac7ffcfa6b16032e9ac780cda6b0d03269ac7e8cea6b08632a9ac289cca6b0917229ac34fcf26b1f0f2c9ac2efcd26b09cf249ac293ce26b5eb9289ac264cc26b1d85209ac8c0cfc6b6a590411578d618026e358f22938d62f5a7635b66a958d613266635a6ea918d6846a7a35b61a968d6134a6a358fb7928d63cde72358bfb948d63b2e62358f3e9db52846b1e453e1ac7c5cb86b092916ee5b0d63c8a4c35bbea9d0d6128e54358f4f990d62ece443584079e0d62aee5835842f9a0d62e9e48358ac79c0d62f2e5035854f980d63b0a403584829ff5612525fd586989bf56882a4fd59c918e1f2efab1e452beac5eb4cfab65d523ead4754f7ab44892deac2c5cd7ab1e2725eac223ce7ab15cf29eadc524c7ab434921eac7614fbab17fd2eeac77b4dbab085d3ea0537563c8a75d584cb9575612522c22b2eac79148bab160f3ceac233cb3ab57c534eac79f493ab1d8538eacbb446a8551d586009875615e241d58f229fb5689125ed5b36a9bb5619c24ed585039db56126a56d584948f04acdab1e45236ac5eb4f5ab49c12d6ac312cd5ab1fdb256ac2eece5ab1dad296ac5ff4c5ab0929216ac7574f9ab0d272e6ad0d243bd96cd58f22933563ffe74d5845b9535619de64d58f079135616ee78d584cf96356167e68d58667923562f1e70d5852b943562cbe60d58f3e903563b0a7f55848297d561a626f558ec193d56810a3542bbaac2004aeab0cf133aac59148eab1e453daac2eb4b6ab1fff35aad125496ab16d539aac2ad4a6ab16b531aac247c86ab) (ReplayFast.packedGroup 6 0x7f9d861197e762f366f9d85a582dea9f3b3d1d0b475de762f5a579d8fca99e761776479d8bdd9ee763f765b9d843d9ae7618964b9d8b259ce761296539d85a598e763bb6439d8f1d9f67613b65d9d85cd9b6763af64d9d851d9d676179a559d8511996761846459d85569e676115a599d84619a676101a499db244877b2e33b0c2f28cec759cc33b16473ff6506763f2a7e9d8bfe97a763ffa6e9d843e93a76f93a769d862595a763d96669d8fd591a763ad67a9d8acd96a7615766a9d84bd92a761446729d84c194a763b06629d865e90a76df42347abe4ec3004b93b17ad364ec212c993b0b5b3a4ec78eca93b1ded324ec7994893b09833c4ec288cb13b157b344ec2dec913b164b384ec2d2ca13b0cdb304ec5e6c813b1d953f8edc6e42d295f1d8ffe9bc76b63a4f1da0889dc762ec6571d8f1d99c769a3a0a22a38ec21f4f63b17e5049a56c762f5a6b1d8f1192c762ffa731d8ffe94c7614fa631da24490c76123a7d1d8f319747614466d1d8fbd934761896097aba8ec5eb4aa3b0bbb328ec7eec8a3b0c4b3c8ec252cb23b1e3b348ec75ec923b1ded388ec260c1445511d8bd6984763c3e411dabe29f87615ba5e1d8fed9b87618764e1d851d9d8761896561d84a5998761696461d8f1d9e8763af65a1d843d9a87614464a1d86119c8762ffa521d8ffe98876123a421d862e877b2f83b1f952e0ec79f4d83b17fd260ece38ce83b0ad92a0ec5eecc83b087b220edea84f03b0c352c0ec592cd03b0b4b240ec276ce03b0a3b280ec2f341559601d8f9a90076cbda72ecbff6d31d4bfdb08ab37f6c2aac9fdb0c4b3bf6c252cafdb0bbb33f6c25ec8fdb0d3b3df6d3814b7db1e2335f6c5ff497db0a2339f6c308ca7db0813321c58fb6180243edb37682bc2fbdb17ad2ef6c2aacdbdb45ed26f6c252cebdb1f5d2af6c757444fd65ed8662859128bdb08ab3cf6c2aacb3db16ab34f6c312c93db094b38f6c7d2ca3db0bbb30f6c34ec83db16fb3f76c5ff4bddb42ed0ffe5bbb618a24eed84289dbb63dc256ed8b0882822cddb1f612376c2384f5db16472d76c251cd5db1e7d2576ce38c15b172eda0b694bb6b44a62edb0b69c1b285db17ad3e76c788cb9db167d3676c31f499db4e110f315d3b62c8a54ed8eec92db2c9db0acd2276c57442f1178ed844f963b6171a0bbeb476c584491db082d0fa45c3b6175a50ed8b11983b62ffe40ed8baa9fdb63eaa5f6d86669bdb613ba4f6d8bf6834f2eedb0c812bb6c7e943e29676dadb691db6193e7b6d8f4685d7ab6db0b8d35b6c2634143d4b6db5d69cdb65d3a6b18a9b6c7794c6db16e90f1050db610967d6d8f25975b62e966d6d8625935b61296756d8fa5955b61776656d867d915b62e764c08bcb6c2004b2db0cf134b6c5b8492db1ee112805c5b61002516db730833c2c2db5c6d0400505b619e27e6d8b22979b62dc26e6d8f68939b618a2766d8669959b615a6666d8b69919b63b267a6d8bc9969b610a66a6d8be9929b63c66726d8ee9949b63ce2626d8f98909b63e8a7c6daba682822b8db1ee13636c5b4498db0c513a36c334ca8db16d33236c764c88db08533c36c564cb0db1dd33436c320490db08b10f385c1b619e2506d8b22981b61412406dbc569feb63e625fad84169beb610a24fad86699deb63b2657ad86a299eb612661f48a3d6c5ffcf75b171f2dd6c2e342b7d6bad8b2292eb62ffe73ad845a94eb6a35a63ad840b90eb63d6e7dad84ab976b62b7e6dad8414936b62f4275ad84c6956b62abe65ad85d2916b6d25a79ad8b70966b63dc269adbe56926b610a271adbb9696d02a35b41ad30d6cba743d2d41ad8fd09fab65d3a68acaf56c78dcdd5b0a9f2756d1ab4ed5b0c512b56c2144cd5b1ee13c5651ab610027aad866996ab62da66aad8ec992ab610a672ad8ac994ab62ae662ad864090ab62dca1714be56c2004b95b0cd33656c5b4c995b1d933a56c214ca95b15933256c55cc895b592d06405e2b6100258ada53297092d15b09272456c355ce15b17172856c595cc15b17572056c2634fe5b512d2f96c2e94de5b672d2796df8e49259772d8ec995cb63ce61f14b396da4b48e5b0ae13d96c5b84b65b1ee13596c2784965b6c253996db4b4a65b7b453196c2144865b17e13c3a5f4b63b265d2d8f3983452da5b0cd32696c5b4cea5b1d932a96c214cca5b15932296c55ccf25b23c12c96c5b941a29692db49c83142925b0cf13896de7142c89512d8fcb984b63f1a175ea096c2eb4fc5b6bf90b11578b610026e2d8578938b62c8a762d8f22958b62f5a662d8f11918b62dda7a2d8f76968b63dba6a2d8bee928b63fba722d841e948b6187a622d8631908b614c67c2d84e3970b63b8e6c2d85f3930b63fce742d865b950b6195e642d8577910b615be782d865f960b62ada682d8bb6920b62d46702d8ad1940b66262602d94d8900b617767fcd8bdd97f363f766fcd843d93f36189677cd8b2595f36129667cd85a591f3610967bcd8ee596f3614566bcd845592f3618d673cd8fb594f362dd663cd8bf590f3614367dcd8b2d977363bb66dcd853d93736139675cd84359573616d665cd860d9173613b679cd8595967363af669cd8b8d9273698ea71cda246947361a1a61cd8bdc90736f69a7ecd866297b36158a6ecdb62693b3612be76cdbfa695b363cae66cd8fc691b362f1a7acd8b5f96b36163e6acd8f3c92b36116a72cd84d094b363b4262cd85d290b363f1e7ccd8640973362b266ccd8ec99333619a674cd8f3995336122a64cd8bb2913363eca78cd8ecf96336126a68cd8b1a923362fc270cd84e4943363f2260cd8ac4903361a0a748cbfa6c5914be9b17a137a6c75e49e9b0b1f3ba6c2e342d7d574d8f7099d36159a474d8b6885e22f69b1e452da6cae74d69b4f8d25a6c2714e69b748d29a6c2bc4c69b164521a6c2b14fa9b444d2ea6c5624da9b1d8926a6db134ea9b095f2aa6da534ca9b1e5722a6c5e34f29b0b1f2ca6c22d4a519694d84009253619e2714d8b22945363af2614d8b5f90536171a7e4d858f97936116a)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x46033b41c28bcad071f353341d540c8d07082f3d41cae74b5071fb93541c29e495071e4f3941c2a3ca5077d033141c7d7485071d5d3e41c77b4b90729b13641c78ec99070d3b3a41c76b4a90715ad3241c312c8907094b3c41c2334b1070bbb3441d020c910715f73841c7614a10721713041c2cb4460540838f089fc0e10a25f0386699bc0e15a64f038ec99dc0e2f265703843999c0e15e64703862c9ec0e3cb25b038fb49ac0e157a4b0396009cc0e17fa53038b7098c0e3f4a4303851e82b52fa071e452e81d040cda076f652681c2e14ea072ea30ebd5540e15e2650397619140e15ba790393449640e129669038ed69240e2b5a71039ae09440e2b9261038596885c282071e233f01dbd94bc071d7b3701c252c9c070c3b3b01c7eecac071dad3301ccf742b594603b8a49e80e8bba5a03a3ee9a80e3eba24c0a501c7cf4e4071ded2901cdb0c3ff962038f229080e86927c03a5a49700ee2926c03b2019300e3c4a7403a63a9500e6dce4c08b201cf504d689440385d69e00e2e2a58038f8a9a00e2f4a48038572879b2e00708012801c582cc0070d0b2001c764cfffb1e532ffec334cdffb165310c153ff63fb677fda37e828eaaffb0a3b33fedc8f48ffb29b13dfec2d2cb7fb087b309e5aff62d3a0bbca5fec334ce7fb16d329fec764cc7fb085321fec582cfbfb157324fe577f63ffe6dfd8579937f6141675fd8f6685d52abfb164532fec77648bfb52fd0b8a5e7f613c20d3cacfec5c142b1169fd862a8775293fb0bad38fec5c54a3fb1f1530fec23945a5941fd861c87ae2fdfb09e10f8c57bf615566efda2f693bf6129676fd869d8cb02adfb091b337ec5c6c8dfb0c4b3d7ec2d2cb5fb1e3b357ec7dec95fb087b397eccb04fdd952fd8f3998bf62ae642fd8ec99f3f610a65cfd8b699b3f618a24cfd84289d3f62dc254fd86088b002c9fb6eed0678513f6169278fd8ba4877d2b1fb0c51347ec214491fb1ee1387ec5844580150fd8400983f6d6fa40fd85d29fdf6d25a5f7d8b709bdf63dc24f7da5329ddf6e4fa577d864099df62da6477d86729edf610a65b7d8ab99d6f2d6fb737d25bed8ef4d259737d8fd297ab2a6fb1e2331bec29bc86fb7be53ebec2b74bafb169536bec566c9afb0b9b3abec312caafb094b32bec7dec8afb0c3b3cbec7eecb2fb35c134bec56b492fb1dad38bec7ff4a2fb0b2d1cb1585f62e6a417d8f9a9f9f6116a5e7d85379b9f615ba4d58a73ec2bc4ecfb1e452b3ec788cccfb08ab233ec7decf4fb15892d3ec31143cc56a7d8b5a929f6e2921ffcb93ec3144a4fb0851313ec5b84f159427d8f229f1f63c465c7d84bd9b1f63af64c7d86259d1f61296547d8fbd991f6163639f0a23ec288cf0fb1ee32c3ec55ecd0fb164b04fd521f61802707d8fca941f611ea607dad4285dd280fb1e233fdec22acbf7b16ab37dec312c9f7b1f4b3bdec2eecaf7b097b33dec5bec8f7b1dfd3ddec288cb77b0c2335dec204c977b0a830f315cef62cfa1e62a9dec2b04128163bd8b7090ef63dc27dbdbe56976f6f15a0850b6dec272c9b7b0b6b28de5d6f6151a55bd85d283452cb7b0c0122dec5834f37b1e0d2cdec2a84182969bd8ed2926f6174a71bd8bba8297aa37b0c0130dec7e54837b0a913f5ec7664bd7b0999375ec27043bc14ebd8f119daf611fa56bd8f9e99af63cc646bd85a18344af57b0c7d2d5ec25742db16abd8bd692af63c4672bd8fca94af63bda62bd8f1d90af618967cbd855d972f612f66cbd865e932f62ec60a22ba5ec5eb4a97b1e23325ed0cf4897b573d3c5ed3f14b17b17fd345ec7ff4917b1ded385ec7cf4a17b1e3b305ec34ec817b0c4b3f9ec252cbe7b097b379ec33ec9e7b0c233b9ec204c3cc5573d8bd699cf61776473d8bdd9ecf618965b3d8b259acf63c764b3d85b59ccf63bda533d8f4c98cf6163a1d98a19ec788cfa7b613d2e9ec2eecda7b17bb269ec7eecea7b0c4b2a9ec592cca7b094b229ec7decf27b0b6b2c9ec75ecd27b1d99249ec308ce27b1f3d289ec2d0c3cc5613d8bd6904f63c467e3d8bfe978f63ffa6e3d8fde938f618ba763d8f9e958f61846663db68e8798a8c7b4c753d1ec22acb47b0c4b351ec2eec947b097b2df65c8f62f5a523d861d988f61476423d84a59f0f616965c3d8ebd9b0f610f655dca61ec7984e87b1ffb21a4550f62f5a643d8f11910f63f2a783da3ee960f61776683d8bdd920f63f76703dba8e940f61896603d8b25900f612967fdd8f1d97f763ef66fdd84ed93f763af677dd8ef695f76144667dd85419dc228fbb5f1d0f115ef762f5a5bdd8fed9af7618764bdd851d9cf76189653dd84a598f76169643dd8f1d9f7763af65ddd843d9b7768bba4ddd8ef69d7763eba55dd851199776123a1ffca2eec7574f3bb087d0bfe567762c8a69dd84ec92776d25a71dda0b6947763dc261ddbe569ed1283bb17ad3f6ec788cbdbb08ab376ec32ac9dbb0aab3b6ed17b4adbb0c4b336ec592c8dbb094b3d6ec2eecb5bb097b356ec56ec95bb0d3b396ec5ff4a5bb1ffd316ec5df485bb1ded3e6ec2474b9bb08130fe15b3762f5a4cdd85489d376c1ba54dd84b699376f4ba44dd8bfe9e37618ba58ddb82e9a376184648dd85bd9c376169650dd8b6582982c1bb17ad206ed0d74febb097b2faec75ecdebb0b7b27aec312ceebb094b2baec2d2ccebb169b23aec78ecf6bb1fbb2daec5e6cd6bb1ded25aec7ff4e6bb0d1d29aec5a54c6bb0af5050a50d762f5a7d5d8f119757614466d5d861193576caba755d8bfe95576acba1ffcb2aec5eb48abb0bbb3caec7eecb2bb751d34aec312c92bb094b38aec5a6ca2bb1e3b30aec2e6c82bb1ded3f2ec5c74bcbb0a83372ec5a549cbb779d3b2ec5d0c1429565d848e999762ec6465d840992222f4bb17ad2d2ec788cd4bb1f95252ec2eece4bb17bb292ec7eecc4bb0c4b212ec592cf8bb094b2e2ec7decd8bb0c9b262ec2e6ce8bb1d7b2a2ec288cc8bb0c23222ec2d0cf0bb1e5d2c2ec798cd0bb1695242ec5a0c16c9705d8bd69417614ba605d862e901762b2a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xa532189c334cfa270bb32e89c79ccda271f932689c76ccea276a132a89c7864ca2717912289de2b4f2271f192c89dc04cd2271f412489c2394162971138ac99444e3f2661138ec99044e10a67e1386699784e10666e13a49687e429c271e533b09c594cd4255613a1e29984e2dc246138f709b092f4271f712d09c2b042ee16a1384009284e134272138ed083202a4270af13109c788c84271eb53e09ccb04b82726893609d7bf4982715ad3a09c76b4a8270d3b3209c58b488271e2d3c09c252cb02715893409c33ec6df548138bd282b52e0270bad2809c5f4cc02708332009c30ccffc71d932ff1c214cdfc70a5327f1c2eccefc7090b2bf1c76cccfc76ee30f3651f8e15e27be38f2296f8e3c466be3855592f8e187673e3867d94f8e3d5a63e38f3190f8e3b9a7de390b89778e3f0a1588b6f1c58449bc70c2d0bea5d78e2c8a55e38b029978e127a0c98a2f1c5914f3c70a0532765678e2e960940b4f1c5ad493c70a2d38f1dc524a3c737433d825878e3c8a41e38fc29fb8e3b625ee38f1687722ddc71e192771c78f4edc70869044c55b8e3d6a4f82b371c5eb48dc71e233d71c308cb5c70a233571c230c95c717433971d2ef43bd952e38f1198b8e184642e385069f38e2e865ce39b7d87ab2d9c71d672671c5e341a4d74e385789538e3c4664e386a69138e169a09acbc71c788cb1c71fbb3471c33ec91c717fd3871c7ff4a1c7167d25a25838e2c8a40e3bd3182eb2fec71e7d2fb1c5ad42ff96f6384cc93d8e16b21dfcbbb1c2eb4aec71fff33b1c28fc8ec7093f0f365ed8ef2da0c50adb1c788cd6c71e7d25b1c5ad4e6c77bdd29b1c76b4c6c717fd21b1c7eecfac7385f2eb1c252cdac71f63248c5358e3c8a75638f119558e15b26563a41182c928ac716453cb1c2eb4b2c7162334b1c277492c70bdd38b1c5ddca2c7159f30b1c576482c709e13f31c3264bcc7593932d15b98e3ec61e62a731c5eb4ecc70d3b2b31c75ecccc71ded2331c230c18457a638aec9698e13c26a63a1e29298e18a272638f369498e19a6626385699098e3c7a7c638ec99718e2f266c6384d99318e2f6674638f0c9470aa8c77ba30f225918e1002446385d69e18e2b2658638b059a18e190248638532879b2e0c70ce523e15418eceda6063ba769018ec03a7fa38b5a99192bf4736a30ebd5be8e3ffe4fa38fb79de8e11be57a38f0f99e8e187e47a38f5a94472f7470c3b36d156e8eea4608a2b5d1c2bc497471e2339d1c5624a74778a331d1cc884874716493ed1c328cbb4708ad0f565b68e2b5a4da38ed69d68e6b8255a38fc29420acb4764fd22d1c3144f34716e12d125668e1a9259fcb4d1ce28c15a949a38f399c68e2ae651a38ec99868e10a641a38be99fa8e2da65ea3b27e9ba8e18a24ea384289da8e43c656a38f709c5b2cd470c4b2351c212c12817aa38ff18228ab547179305695aa8e73ce1eaca551c77b4e54716b521a454a8e2d6a62a38f3e90a8ee29217fcbe51c7ffcb94708b73651cb774994716b50b1b5d28e3ffe54a38bc79928e150e44a3b53e8563af1471e452c51c5dacd1470b1b2451c7eece14732212851c7cf4c1471f052051c7664fe471dfd2f91c2d6416496f238bd693c8e12f677238ebd95c8e1896672384a591c8e3c767b238fdd96c8e3bda6b23863e877f2964708013991c33c4a6471fff3191c282486471ecd3e91c20ccba470c753691c214c9a4708c130905d48e2c4655238faa9948e3ac61754a291c33c4f24716452c91c7914d24716232491c5ffce2471fff2891c2be4c24716f92091c7be4fc4709f92f11c761cdc4708672711c275cec471dd72b11c773ccc470bcf2311c34bcf447172f2d11c22bcd4470caf2511c7abce44715af2911c76bcc4471ef12111c57c4f84709932e11cba74d8471e972611c24a4e84746432a11c5cd4c84716b52211c7ad4f0470a2f2c11c20bcd0471dd931e15208e3e0a73bcb811c5b84a0471fa53011c2e4480473a21058a5ff0e17aa5fc38b7a9bf0e3d3a1e20a7e1d5f0c3c8977c3858683452af871d8533e1d329442e147c384009ef0e2c165bc386859af0e3b264bc38f299cf0e3ce653c38b299ddb2c78752fd21e1c5ee4fb8745432ee1de70cdb8755c326e1dc00ceb871f0d24fe5570e182265c384289170e3e1a4bfcbce1c7ebcb3871f8d37615a70e18ea1fd0a4e1c59f43bf971c384f483162a38709e1064c5870e147a41c3842a9fb0e3bfa5ec3855e82f52dd8708012761c5914ed870bad2b61c7ee4cd870a792361c793cf5870a8f2d61d760cd58777432561c334ce5870ad32961c5b4cc5871d932161c5e4cf98708532e61c2d4cd9871ef32661c582ce98717332a61c5eccc98716b32261dd50cf1870a012c61c3394d1870c112461c2c54e18717a52861c79b4c18764952061d4db4fe8709e12fa1c3264de8716f527a1c21543ba977438f2295d0e18a26743842891d0e13c27b438bf096d0e3c226b43863b92d0e2bee7343848294d0e3b0a6343859290d0e882a7d43848d9750e3eba6d43857e9350e18963542baa1cb004aa871fa532a1c7d94162945438f229e50e2fb259438fec9a50e2bee4943863b9c50e3c22514384f09850e10a2414386699f90e15a65e438ec99b90e2f264e4384399d90e2c1656438bd99990ea3d20c58a321c7914f4876f832d21c7b64d4870c252521c5f64e4871fd92921c57dcc4870c772121c2784f88760432e21c3144d8870cd32621c2b4ce8871d932a21c5e4cc88708732221c582cf08717b32c21c7c64d08751e92421c56a4e0870c592821c2044580160438f9a9010e116a7f83851797e0e5486082eb7c1ca0f4a3054f8385789de0e3c465783976199e0e4d12478399609ee0e40d25b8384a59ae0e3b5a4b838ad69ce0e2d925383855598e0e19f6438391819f60e12262a40aec1d27f4db0755fd26c1c3394e005758386009560e3c8a658384829160e1a6279838bb89660e11e2698390f89260e1a427183853482502a307164530c1c7914830717ad3f41c7ebcbd070cf93741c7e349d07) (ReplayFast.packedGroup 6 0xbdb3b05c2fecac170aab3305c25ac8c170cfb3d05c27acb41753733505d882c94171f853905c2114a41708ad23f15882e15e2420b8f229f02e3c465c0b85929b02e2e0a4c0b8f829d02e120a540b8ac49902e3cc6440b861c9e02e165a580b8b3e9a02e942a480b8ee49c02e2db2500b84d885fa2c01752a32005c2d9cffe71f652ff9c788cdfe7283d27f9c345cefe748f32bf9c252ccfe71e4b23f9c30acf7e70b2b2df9c59acd7e70d3b25f9c79ece7e71d7b29f9c288cc7e70c2321f9c210cfbe741f32ef9c7d9cdbe759d326f9c5a0cebe70b432af9c798ccbe71f7b22f9c23ecf3e70c4b2cf9c592cd3e71fdb24f9c23ace3e70bdb28f9d3bccc3e708ad3551507ce174a7ef3858697bce162a6ef392ae82fd29de70af13b79c7914ade716093379c7e148de742f33d79c56c4b5e709b13579d8bcc95e709c33979c5fa4a5e7167d0b6c58bcef57a17aca179c3004f9e717ad2e79c7dc4d9e717712679c2b04e9e709412a79c2c84c9e716d92279c31f4f1e71ded2c79d674cd1e715830598523ce3c8a70f38f11943ce155660f38bd5903ce12d67f73867597dce16366f738bed93dce187677738fdd95dce19f66773a9b991dce9ca67b73b5d196dce3f0a6b73859292dce3b9273738f828c672a6e71e4531b9c788c86e709193eb9da5ccbae747e336b9c798c9ae708ad3ab9c7e14aae70b2532b9c2c148ae73d1d04d35e5ce14465973847182c92d2e760930f22525cea2e67173a819985caa2e756e330b9c7e842acd4173b5199f9ce15c25e7384f09b9ce194e4e73be599d9ceadc656738ab3999ce3f42467385789e9ce2c8a5a738f229a9ce2f5a4a738f119c9ce3f2a5273bad9989ce16ce42738f3e9f1ce2d6a5c7396fd9b1ce55964c739ba19d1ce7826547385fe991cef60a44738b9e9e1ce3e7a58738be69a1ce125a48738eec9c1ce3bda50739910981ce3cc64073af829fece10ba5fb38fce9bece12964fb38fbd9dece2df657b38bca99ece720647b38f159eece16565bb386259aece3e964bb3849a9cece3b0a53b38fed98ece2d5643b38b889f6ce14e25db38ed69b6ce2b124db3852485dc2eb671f652ad9c5914cb6717ad22d9c7764f367283d2cd9c345cd3671f5d24d9c7574e3671ded28d9c78ecc367093b20d9c34ecfd670c4b2f59c592cdd67094b2759c7f6ced670bfb2b59d0acccd671d932359c7bccf5671ff32d59c322cd5675a932559c5f34e5671ead2959d3f0cc5671fb90ed350acedc661644be59c5914b96752a33659d40cc99670b673a59c559ca9671f653259c776489671fa13c59c7914b16717ad3459c788c9167283d3859c345ca16749333059c252c81670aab3f99c5eacbe670ceb3799c2c6c9e6717db3b99c30ecae671fbb3399c33ec8e6717fb3d99d518cb66778a33599d394c96671f853999c2c94a6671f053199c798c8667167d3e99c2cb4ba671dfd3699c7ab49a671dc93a99c5cf4aa6716993299d3af48a674fc33c99c3444b26708d93499cd34c3bd949338b229c4ce3af651338511984ce1846413384219f8ceec665e338ec99b8ce19a64e33856282142ec6716452b19c7fcccc670bf52319c2c34f4671f672d19c760c86a56a33a4e9928cea546723385b3948cea06662338ab3908ce3f427c33bea9970ce19a66c338569930ce2da674338ec9950ce2f2664338429910ce3de678338ff9960ce2c1668338645920ce15e670338ab99ff4aa0671eb53019cbb0c8067094b2a315ff4e175a5fd38fb29bf4eb5264fd38be69df4e162a57d38b8a99f4e2f4a47d385d29ef4e3e1a5bd38f369af4e3ece4bd3868b9cf4e153a53d3ba8e98f4ec38643d3ace99f74e12965dd3861d9b74e2ff64dd38f569d74e119a55d3a7e19974e11aa45d38ed39e74e13aa223cace9c5eb4d3a70d3b348e5274e2c8a71d38bd69474eadc661d38ab39074eb5a67ed38f3e97b4e2d6a6ed396fd93b4e6e8676d385fe95b4e143a66d38ef691b4e3aba7ad38abc8345ab5a70b673569c7d9495a71fa13969c5914a5a70bad3169c5eb485a77d533e69d354cb9a70cd33669c5b4c99a70ca73a69c764ca9a708533269c582c89a715733c69c2c54b1a717153469c5e9491a70ba53869c7c34a1a71e6d3069c7d9c81a70d173fa9c2a74bea71f5d37a9c77b49ea71e3b3ba9c2cecaea7173b33a9c312c8ea70b4b3da9c7d2cb6a7092b35a9c57ac96a7091b39a9c27aca6a7174b31a9dd60c86a70a7904d35f54e2c8a5d538bc89b54e3d8a0b90a6a9c5914eaa716232aa9c5764caa7179122a9c334cf2a70ad32ca9c764cd2a7179324a9c26cce2a71ef328a9c7fccc2a70c8b20a9c7a2cfca717b32f29c7864dca746932d495394e15e276538f229594e8ca66ba2b329c2214164946538fc29e94e2d925a5386649a94e164a4a53a3f19c94e9ac652538b4c9270ac4a708012129c33c4f8a70d0d2e29d164cd8a776932629c5634e8a71f8d2a29c7d94c8a747932229d0a4cf0a716512c29c7944d0a709512429c345ce0a71f672829c2e94c0a709152029c79ccff2709732fc9c764cdf27179327c9c7fccef2717f32bc9c2fd4cf271dc30f3a51e4e10027b93867896e4e2c466b9385b092e4e1a8e739385d294e4e122a63938f3990e4e12e67d938ec99764e2f266d938f799364e3d16759385799564e3baa6593ba919ea4a8b270cf13cc9c7ffcb327098734c9c5e9c9327172f38c9c57c4a3272c0130c9c563483271d933f49c78bcbd271e733749c7d949d270ba5048a5da4e3ffe5693856399a4e13ce4292a349dd78cf5271fcd045156a4e175a6a938b1192a4e2ffe72938bea94a4e2fea62938af19aff28527711335095f24e13c65c938b5e9b24eddd247e2a649c5914e9271dd92a49c7e84c9270b152249c79ccf12715732c49c764cd12708532449c5f4ce12716d32849d24b4b1f960938b3e9024e108a0ad8bf89c3044be2716113cb65bc4e162a4f13842a82f52ee2708012b89c5914ce271fc92389c2314f627492d2d89c5f4cd62708332589c30cce6271d932989c214cc627))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x77ebba6095faef58267eb850c91fae2e3e7beb8fdc96fae2bd26beb8fd292fae2b3a0b14b9f5c2004a7d7164531f5c5ffc87d77c4b3ef5d968cbbd70cd336f5c2b4c9bd71d933af5c5e4cabd7159332f5c7ccc8bd70d533cf5c2bccb3d70c8134f5c5b8493d776eb38f5deb04a3d7171f30f5c7e9483d70b153f75c7ee4bdd708e53775c57a49dd733c3050c5dbae2f5a56eb8f1199bae2ffe46eb85119ebae18465aeba1759abae3cc64aeb85a19cbae3bda52ebace998bae2b066ceaa175c5ffcf9d716832e75c7a0cd9d7155f2675c213ce9d70c652a75c2f44c9d70ba90460513ae163678eb8b22963ae3c8a68eb8bff923ae81d670eb8592943ae120a60eb853c8213a81d716453fb5c7914bed717ff37b5c76149ed71fb90b675ddae1002576b8b2299dae2ffe476b847b9edae13c25b6b86289adae19a64b6b85699cdae3b26536b8bc998dae2b26436b84d99f5ae2f665d6b86409b5ae3c324d6b8ad49d5ae3e8a1f18aab5c5914cad717ff22b5c3434f2d747ad2cb5c7e34d2d7098d24b5c255ce2d7155f28b5c20a4c2d74e6b31e2505ae13c67e6b85828798abcd747c33735d59ac3e294e6b8b229d9ae198a49a2ab35c2004ccd76dab05d6519ae15e27a6b8f22969aec4d61e22b535c5ffc94d71fff3935dbc64a4d7646b0f1f589ae3b5a426b8ad69f1aea1065c6b8fc29b1ae108a2a40a635c756ce8d71fbb2a35c33ecc0d5646b8f22911ae3ffe786b84c9961ae2d260b3eb435c2bc490d71e233835c3534a0d70b4d0f56581ae3c46406b8fff9feae3f2a5fab85489beae3e5e4fab846f9deae136a57abbc7199eae2ffa47ab8ffe9eeae18fa5bab8b3e9aeae68de6abca5d5c7ffce75743ab29d5c2cfcc757158d0baf50eae3ffe7dab8ec6976ae3f1a165eb6d5c5e949b571fa53ad5c79b4ab570c8132d5c2b948b573e3d0ac95e6aed3fa0b14acd5d27f4d35770630b8a526ae2c8a71ab8f4b946ae10524522b0d5c2e8483571fa105cb5faae3c8a5eaba8199baaedc564eabae559daae3b0a56ab8fc299aae15ea7f4aa355c2004f5570cf12d55c2eb4d55709612555c5584e5571fc72955d7c64faa562ab8ec990aae2fa6492cbe55cf4742b1d5cab86009b2ae15e24cab8f229d2ae164a54abbf15992ae18fa44abb7959e2aee71658ab8ac49a2ae189248ab8b829c2ae2ee250ab8478982ae123240ab86909fcae3f625f2b8bf487d62de571e452795d878cee57714b2b95c5b0cce575d2b2395c7d64f65709192d95c2414d6570c392595c869cfa55732b8b2294cae2af2083eb195c340486574c930b375f4ae507a39bcae95dd4acda5709b12695c56c42fd1752b8600954ae1522652b8fb8914aea396792b859085982b2570af13495c7e54925715ad3895c76b4a25716c93095c2f3482570d310bb85f8ae3bfa5e2b9eee82b62dc570c012715c2bc4ec570a912b15d68accc570c912315c2504f4570cc928e5568ae18026a2b8490928ae3e421f70b915c2bc4a4570a913115c582484570cc93e15c2724b8570d113615d332c9857582b3a15c312ca8570ccb3215c24ac88571f713c15d472c2cc1582b86009a0ae3c8a482b8bd69c0ae3f2a502b8425980ae16b6402b8f1d9ff2e3bf65fcb84a09bf2e176a4fcb86899df2ea39657cb869599f2e165647cb8b259ef2e12965bcb866d9af2e13b64bcb8b5d9cf2e163653cb861d98f2e3f7643cb85929f72e3d5a5dcb8efe9b72e179a4dcb84989d72e8b9655cb848e9972e1a3a0cf4a2e5c5eb4f3971f952ce5c77b4d3970cbd24e5c2574e3971699192e5472ef4260c00b0e5c5eb483971f953f65c2474bd9709833765c77f49d9717bb3b65c21ecad97164b3365c2d2c8d9709db3d65c28ecb5970bcd0f565ab2e3f2a4acb84959cb2e3db652cb8fed98b2e12f642cb8bb89f32e3d5a5ccb85119b32e16ea0bcca665c3004e9971f6b2a65c23acc9970c4b2265c592cf197092b2c65c292cd1971f712465d4ef42ee170cb84b59432e19d660cb858d9032e3f76468abfa5c7decbe972ed13ba55bd2e3cc64f4bbea58288aee970af12ba5c23ecce9716fb23a5c592cf6971f4b2da5c58acd6970bdb25a5c5aace6976c4b29a5c22b4c697158921a5c29243d597d4b8bd69752e3c466d4b85419352e3ec6754b8bb19552e3d5a654b8efe9152e115a794b863e9652e17b6694b8ef69252e2c96093ab8a5c7deca29708fb30a5c33ec82970c4b3f25c592cbc97094b3725c7f2c9c97092b3b25c25ecac970a6b3325c59ec8c971e4b3d25c34ec87155a4b8b229a92e2af24a4b8fdc9c92e14f2524b864f9892e169e424bb7b28263af89733072e25c584496296c4b86009312e2ee2744b84789512e1a420a70b225c776c88970bdb3c25c312cb097164b3425c7f6c909768050f565c12e3c8a504babc59812e164a404b868d9fe2e3e365f8b8b259be2e3e964f8bb4029de2e2c761eacabc5c2bc4cf171e4523c5c788cf71716e32dc5c2214d7171ead25c5cfb442b11738b857894e2e115a638bb3458562287170af13ec5c7914bb1717ad36c5c788c9b170a233ac5c308cab1762f332c5d3bcc8b171ded3cc5c2a0cb317091d34c5c798c9317407d38c5c7deca31708fb30c5c562483170c4b3f45c592cbd17091b3745c7f6c9d170bdb3b45c2c94ad1708ad3345c79243d59468b8f229ea2e2cfa5a8b84229aa2ed2e64a8b8efe9ca2e7bba0b24a945c2004c5170cf12145c5ffcf91708812e45c7944d91709512645c2fc4e9171ff12a45c599cc9171de72245c205cf1170a172c45d05ccd11717e12445d25cce117408b2845c559cc11756e328195022e2f5a7f0b8fca97c2ec0166f0ba18593c2e3cfa770b8b5a95c2e5bf6670b9e0991c2e91827b0b85fe96c2e6e866b0baf8292c2e143a730b8ef694c2e2f2a630b8fce824d286171e453e85c5eb4ba17283d3685c345c9a171f5d3a85c7574aa171ded3285c78ec8a17093b3c85c34ecb2170b3b3485c312c9217164b3885c252ca2170b4b3085c246c82170bab3f05c29acbc1708eb3705c7fac9c17) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x17e128fddbbecc3f7164520fdddd54fdf778752f7dc25e4d6316efb8fff93beec1f676fba37d95bee2c7e66fb8b6394dea8df76afb3d7dd78b4b5f716b50ecf5abee18024afb85789cbeea6f652fb862098bee148242fb84709f3ee2d125cfb8f449b3ee3c4e4cfb84439d3ee128e54fb8b83993ee2d6a44fbbc3a9e3ee3c8a58fb8b239a3eec7da48fb856e9c3ee138a50fb8ae29d2f2c1f717ad207dc788cfef71fff2fbdc580cdef71e0327bdc34fceef71f0f2bbdc7e7ccef70bbf23bdc5ad4f6f74b7b2dbdc2b74d6f77875044f52deefec6737bafd185f0aa6f70af131bdc7ffc86f7457b3ebdc3224baf70a8936bdc579c9af717673abdc5ad4aaf7787532bdd9e6c3acd457b8fff9e5eeecf6597ba13d9a5ee3f9e497b8fb79c5ee19de517b8bfb985ee3cde417b840f9f9eea5465e7b8b5a9b9ee15ba4e7bbc3a829baecf71fff2b3dc2f5cccf71737233dc22dcf4f70ad72d3dc58dcd4f71fb7253dd4a8ce4f716b5293dc2b74c4f77875061b509ee2f725c7abe3ddef74af895c7b8f119b1ee3ffe4c7b8fca9d1eeeeaa547bbc3a991eedf46447ba1dd9e1ee3e5e587b8f079a1ee167e487b84cf9c1ee16ee507b848f981ee3cfa407b856e9feee2ffa5fbbbc719beee17764fbbbd509deee129657bb862599eee17ca47bb8ebd9eeee3f365bbb8b2d9aeee3bb64bbb86119ceee2f2a53bb869a98eee18261f2ca1dddb2ecfb7755bb2eddd31d4db777fed26ddc223ceb775efd064f556ee15e265bb8f22916ee3c4679bba15d966eee57669bb8407926ee2aee71bb860f946eefbda61bb856e906eeadfa7ebb8ac497aeeaffa6ebb8b8293aee3b5a76bb8ad695aee164a66bbba5e91aee12267abb85ac96aeed00a6abb8bfe92aee2c9617bab95ddc524a5773743315dd1dc4c80542bb842f9f2eee1e20c9eae5dded243c3d6cbb8617932eea092162eba5dc5ffca9771fff325dc7afc897709bf3c5dc2f1cb17717c7345dc205c91770c17385dc26dca1771eaf305dc26bc817709ef3f9dc57bcbe7709df379dc577c9e77173f3b9dc7cfcae771e3f339dc56fc8e7717b93d9dc2004b6771e45359dd08ec96771ed9399dc7894a6775613319dd64ec8677653b3e9dc8a3cba7767db369dc32049a770d413a9dd40ecaa777cdb371d594ee2c8a453b8f229e4ee2ffe663aac9dc2004d2771e45249dc5ffce27716e1289dc2784c2770c81209dc23dcfc7767db2f1dc2f64161d6e3b8b22938ee3c8a763b8bff958eeb476663b8587918ee17b27a3b85629ddaab4770801351dd9f6c94770c81391dc3504bbb5523b85d6988ee133a0b14a11dc2004f87716452e1dc5ffcd8775a5b261dc2c3ce87709d92a1dc8a3cc8775613221dd9f6cf0770c812c1dc5b84d077503b2bed520ee2ef6703b8fa587caaa0771645301dc5ffc80770d0d3fedd1eb4bfb71f8d37edc7e949fb709573bedc20a4d25957dbb32d98f6acfb7159323edc7e4cf7b71d932dedc214cd7b70cd325edc20cce7b725e729edd24b4f6c563db86a090f6e2dc27ddbbe6d9776e18026ddb8b229376e2ffe75db85629576e12f265db8fdc9176e14f279dbbfcd9676e18a269db84ab9276e2d9e71db84279476e12f661db8bbd9076e2da67edb862597b6e3e966edb842993b6e109676db8f9595b6e2ae666db84a091b6e17627adb8bb896b6e3ee26adb869892b6e568272db8aaf94b6e2e3e62db863290b6e161a1f14be6dc5914b9b717ff366dc2b1499b70d453a6dc7d14a9b70979326dc7ee489b70a793c6dc3144b1b70957346dc5b3c91b70cd3386dc2b4ca1b716d3306dc764c81b717933fadc214cbeb709b337adc21cc9eb717733badc7a2caeb70d5333adc274c8eb717b33dadc2bccb6b7088b35adc55cc96b75d5b39adc5c7ca6b7455b31adc586486b715a93eadd47a414315d5b86009b56ef5824d5b8b9d9d56e40d2555b8fa59956e176259e2a2adc588cf2b71fa52cadc2c54d2b71f1524addf96ce2b71e1128adc7964c2b715bd20adc7b54b7457e5b86789796e789e6e5ba0969396ee982765b84609596e171269c2b32dc59148cb71e453d2dc5ffcb8b55a5b8b229a96e3c8a4a5b8bff9c96e3f32525b8eec9896eac26425baab59f16ed8b65c5b849498502d8b71645262dc2b14a8b5745b8ad487c62a8b749a3322ddddac88b70b193c2dd13acb0b7094b342dc34ec90b71d7b382dd1e6ca0b71f7b302dc312c80b7091b3c755fe6e2c8a5f9b8bff9be6e3f724f9b853c9de6e2d9e579bb7b28213acf3716d5394d51e6e10027b9b867896e6e2ffe6b9bb9f592e6e173e739ba10d94e6e2dc2639bbcb690e6e19027d9b86a49766e2b266d9b85c99366e3f26759b86299566e3b26659b8bc99166e10a6799b85299666e19a6699b85999266e1966719b8b459466e3b16619b84059066e13167e9b8ef997a6e10a26e9b8bf093a6e1692769b8ba495a6eb936669b851191a6e18467a9bb14d96a6e2abe6a9ba94d92a6e2e3e729bba8c92a22a5370b0d2f3558a6e3c46429b8b419f26ea27a59d2ae4dc5914d9371e45264dc788ce93717ff2a4ddeb04c937171f224dd346cf1371e632c4dc7c14d1376b1b244ddbdace1371e45284ddc12cc1370b25204dc246cfe370d1b2f8dc7c6cde370c4b278dc592cee371f4b2b8dc7dacce376805238dc58ecf63716d92d8dc7f543b596b1b8b2292c6e2f5a731b842e94c6e3bda631b8b6290c6e3e8a7d1b853c9746e17da6d1ba9ca976529a3716453a8dc7914aa370bad328dc5eb48a3717ff3c8dc2114b237092d348dc75f492374e1b388dc5e94a2371e6d308dc2a7482371ded3f0dc5874bc370823370dc7d0c9ed54e1b8b229d86e3c8a561b8bff9986e162a461b8bb29e86e94365a1b86259a86e123670eaa50dc7e54e4371f9b290dc596cc4371795059a5086e10027c1b8b229706e175a6c1b8bff9306e18a2741b86699506e15a6641b8b699106e3b26781b8bc99606e10a6681b8ac99206e3e66701b8bb99406e1aa6601b85799006e11167feb8b5997fae19026feba09693faeedd6) (ReplayFast.packedGroup 6 0x58e78b0c9b19ad1cf08a32473c5614e1cf15bd0f2c5439e175a60e78ff698fa281cf08013fb3c2354becf0ad537b3c27549ecf64633bb3c28843e9157678f2299d9e3ffe47678b6a9ed9ebace5b6784829ad9e7a3a178ea5b3c788ce6cf0a7d29b3d1224c6cf1e6321b3c5cf4facf62870fbd5759e2c8a6d678fff9359e824e756791479559eac266567a3939159ee54e7967848f9659ee0ce69678be49259e3f92716785a29459e925a61678be99059e3fa67e6786199799e3b266e678bc99399e14a6766784a99599e19a666678f399199e19e67a6786059699e3e166a6786399299e3b66726784799499e2c32626785ca9099e854e7c67a6339719e3d226c67b8829e5b298cf08013a33c7ffca8cf75233233d9b1488cf17553c33c7b34b0cf0a013433dc3b490cf4b230f8a5c19e2c8a5067aa539819e19a6406785699fe9e2da65fa78ec99be9e2f264fa784299de9e136657a7843999e9e2ee647a786a99ee9e15e65ba785059ae9e2ae64ba78b0c9ce9e172a53a7a1d398e9e1a8a42a6a1d3c3004fb4f1fff2ed3d929cdb4f0a3d26d3c77f4eb4f0bbb2ad3c5eeccb4f0c4b22d3c592cf34f084b2cd3c79acd34f09cb24d3c2dace34f0d1928d3c2664c34f1d9920d3d46f4fd4f1ea92f53c2704dd4f0ae12753c7624ed4f09412b53dd48ccd4f17552353c7f04f54f1ecd2d53d9c9cd54f08c12553c31d43e2972a7855a94a9ee91262a7a1b69409a854f0bad3e53c7e94b94f17a53653d9c9c994f1e6d3a53c2044e38554a7923e9ed12c94f0cd32253c2b4cf14f1d932c53c5e4cd14f17732453c2bcce14f0b952853c7d54c14f16e12053c7b84b5897f278b2297c9e10226f278fb493c9efaa67727866995c9e1a8a39f8b393d9f6c44814727853e9ec9e10fa5b27aaa49ac9eac8e4b2785d69cc9e3c46532785f698c9e3cda4327ac939f49e8a4e5d2786259b49e11564d278f359d49e3ef65527868c9949ef18e1e62a293d8544f24f08e929a35649e11d26927a5c39249e1896712784559449e3cd66127868c9fe1a824f0af13f13c5eb4bc4f1e233713c7ffc9c4f17353b13c22d4ac4f091f3313dd2248c4f436d3d13d409cb44f0a7d3513d2a1c944f173d3913c7ff4a44f0bbb3113c5eec844f0c4b3e13c592cb84f1e6b3613c7dec984f09cb3a13c2daca84f09fb3213c3464884f1e633c13c2664b04f51bd3413c7664904f1f1d3813c59243dc5502786009809e2f5a40278f119ff1e3f2a5fc78bfe9bf1e17764fc78bdd9df1e10f657c7862599f1e2c9647c785a59ef1e3cd65bc78fcd9af1e2cb64bc78eed9cf1e3c7653c7845d98f1e3ef643c785b59f71e19365dc78b8d9b71e1a324dc78bca9d71efd8e55c78f9e9971e2e7a45c78f319e71e3bda59c7a3049a71e182649c78bf29c71e8e3a51c78aae9871e2e5a41c784508cfdafd8f0c012f63c2bc4dd8f1e452763c5eb4ed8f1e232b63c7e54cd8f6dbd2363c2664f58f1d992d63c5824d58f09c12563c7e24e58f09412963c2c94c58f1fe52163dea84f98f16352e63c24d4d98f09132663c7cb4e98f09212a63c5a34c98f09952263c227416c978c785789631e2c8a68c78f229231e3ffe70c78abc9431e12f260c7853c9031e3f727f47859f97d1e14ae6f478bc793d1e199e7747854195d1e2cd2674785c291d1e13327b478ac496d1e2ed66b47851892d1e1296734785f587ce2a68f164531a3c7ffc868f1d6b3ea3c2eecba8f097b36a3c7ff49a8f0ab53aa3c247caa8f0a1932a3c55e48a8f09793ca3c29e4b28f1fb934a3c7aa4928f0b3f38a3c295ca28f178f30a3c333c828f17993f23dbd94bc8f4bab3723c2b849c8f0d0d3b23c2e94d259564786009991e15e246478b229e91e2f5a5a478fff9a91e3bda4a47a2449c91e3c765247869d9891e3e7a424786259f11e12965c478f659b11e3f564c478eb59d11e3df6544784b59911e1a32444784cc9e11ea37a58478ecc9a11e138248478b249c11e16d250478f719811e2af240478f4182cfaff0f16452fc3c7914df0f1fff27c3c2864ef0f09792bc3c7aa4cf0f0a5723c3c2664f70f41872dc3c2dacd70f2bc3059252e1e2c8a73878f2294e1e3ffe63878af590e1e12367d8784bd9761e164a6d87850c9361e2af2758784bc9561e14f265878fdc9161e3d527987859f9661e14ae69878bc79261e199e71878ac19461edeca61878eb887ce2830f0af13f43c7914bd0f0c2933435ba1e15e24e878f119da1e2b925687848982912cd0f16290ac451a1e156a091ebd43c7844b50f65a33543ce7e419a54a878bd69ca1e10fa5287a50191222c50f2d1d0ffe50a1ef1c67c87b0449721e2f5a6c878bfe9321e3ffa74878b9e9521e18fa1decb243c7914890f1fff3c43c237cb10f09293443cba7418ad488785c69c21eb6c66cdca843c228cc10f17030f365021e3cfa6906bf83c2b84be0f16e13783c7b84980d4f078fff9dc1e147e5707a9518567ace0f08012383c33c4f60f09612d83c558417216b07840092c1e19e2730784b094c1e2ac263078b1390c1e17227d0784c69741e2da66d0786a39341e10a6750785d297a32aa0f0bad3283c2d4c8a0f160b3c83dac543c415907968e877f2d20f1e232483c7eece20f0cfb2883c77f4c20f1f3d2083c798cfc0f32212f03c7c44e1956e078f9a9381e116a0c1ebb03c2d042f11560785699981e2da646078bc99e81e10a65a0785799a81e2ae64a07a1039c81e8d56520784729881e111a1714a103c5e94f80f75232e03d77f4d80f0a8d0f8a5301e100274078b229501e19026407bcb69101e2b2678078b299601e1a9268078be49201e3b2670078f299401e19a6600786859001e3bb279fabffdc788cbff70cfb37fdc5fec9ff747fb0f315dfee3c8a57fb849499fee5d3a0996a3fdc5d0ce9497bfb8f1196fee12566bfb859592fee3e5673fb862594fee129663fb8fa590fee3c767dfb8fbd977ee18766dfb8fdd937eee19675fb8bbd957eecdc66f4ab2fdc5deccdc545fbb86591f8af3f751392cfdd9f6cd3f74a6524fdc2144e3f7)))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x51e931bbc286486ef1da93ebbc56a4baef776336bbc32049aef1ee53abbc2044aaef0c5932bbc25648aef1e213cbbc5c64b2ef1ebd34bbc26f492ef276d38bbc228ca2ef0cb130bbc5b341411417785789f9de3ffe5e77848f9b9ded6324e77b7b29d9de12f656778bbd999de189646778fa59e9de10965a7784559a9de3e564a7795a09c9de830e52778fb8989de11e242778ad89f1de14621588ae3bc2004d8ef0cf1263bc22d4e8ef0c512a3bd268cc8ef60e3223bc334cf0ef0ad32c3bc764cd0ef1793243bc564ce0ef0b53283bc5f4cc0ef09b3203bc274cff6f1e332fdbc5eccdf6f1e1927dbc3264ef6f1f192bdbc7fa4cf6f15a923dbc3204f76f1ee52ddbc2c54d76f0ba525dbc7954e76f083129dbc5e24c76f716d21dbd5b1414117db78b22976de3c8a6db78bd6936de2c4675b78f11956de3ffe65b7853c916de12f279b78fdc966de2af269b78bc7926de14ae71b78667946ded4d661b7859f906de15ba7eb78fae97ade3aba6eb7848f93ade3bda76b7845a95ade3c7666b7869d91ade2e767ab7ab0996ade18a26ab7862592ade129672b78fa594ade19a662b7856990ade2da67cb78495972de12366cb78555932de19f674b78ba5952de3b2664b78bc9912de10a678b7a0c3962de2b2668b785a9922de136670b78f45942de2f6660b78b59902de2ae67f37bd9b97cde3c1e6f378f0c93cde2fb277378ec295cdeebc66737859291cde82d608a2bd9bc2004b66f0c01359bd47a4966f0a19399bc76a4a66f15a9319bddd8c866f0c813e9bc7b94ba6f1fc1369bc20449a6f17153a9bc2504aa6f1e21329bc34348a6f1e313c9bc5cc42ee159378f229a4de3ffe493785bb9c4de3fb25137be1b984dee7ae4137b56b9f8de2dc25e378f709b8dea9ae4e378b229d8de3ffe5637853c998de2af24637a7c29e8de167e5a37856e9a8de123e4a37845a9c8de10a25237ae92988de19a642378ec996b12f86f16452e1bc7ffcd86f1e0f261bd2b5ce86f16452a1bc7914c86f17ad221bc7ffcf06f0a792c1bc25e4d06f1fb9241bc55e4e06f178f281bc295cc06f0ccf201bda9acffaf0b3f2febc2414dfaf1d8527ebc7d74efaf1d5d2bebc77b4cfaf1e3b23ebc34ecf7af0c4b2debc252cd7af091b25ebc2aaceead73d78b2294f5e3ffe63d7b56b90f5edbae7dd7848f9775e15ba6094b6ebc59149baf08b53aebd529cabaf0cd332ebc2b4c8baf16d33cebc764cb3af179334ebc214c93af159338ebc26cca3af087330ebc5dcc83af1e8b3f6bc354cbdaf09d3376bc2bcc9daf088b3b6bc55ccadaf1619336bc29e48daf09793d6bdfc9cb5af455b11205ab5e2c8a4ad7a3ab9cb5e2af2646aa96bd0b5c100162d7ac4c9be6285af0c993e6bc7c64b9af16553b035b35e3cda4cd7919197ba2e9af16cd13b65535e19e264d784089135e142278d79c8f88902b1af1e6b346bc25ac91af156b386bc312ca1af094b306bc2d2c81af0bbb3fabc34ecbeaf0afb26045bd5e3fc64f5784fa85f52eeaf4187059255d5e3e26675786498798a8eaf17b92dab5ed5e3e6a65a2adabc3004d6af0af125abc5eb4e6af1fff29abc7e54c6af609721abc783cfaaf75972eabc5cd4daaf1f3526abc22d4eaaf78e32aabd17b4caaf099f22abc247cf2af094b2cabc79f4d2af748924abd0db4e2af56fd28abc34ecc2af17fd20abc2eecfcaf17bb2f2bc312cdcaf164b272bc7e6cecaf165b2b2bc776cccaf1f7b232bc2dacf4af17952d2bdb65cd4af0941252bdfe5ce4af6857292bc5624c4af15e1212bde15cf8af1ded2e2bd1c74d8af17e5262bd6e5ce8af0d592a2bc7a64c8af47a1222bc2f04132978578b9e9615e3cd21798b42bc2bc490af1e45382bc7e14a0af1f11302bc2c9480af08c9069a5fe5e15e25f978f229be5e3c464f978b829de5e3e0a57978ac499e5e3cc647978f889ee5e2e5a0d34adcbc788cd72f471d25cbc5f94e72f3a2329cbc7c44c72f7aa121cbc58d4fb2f0c132ecbc7fd43e596d978ff29365e2e220934bacbd1a5cf32d55978b229965e2d9a45978f0285e22f32f16452ccbc7ffcd32f0a7924cbc25e4e32f1fb928cbc55e4c32f178f20cbc295cfd2f0ccf2f4bc2cfcdd2f6b19274bdbd94ed2f4be52b4bc25eccd2f23d120c351a5e2c8a7a978fff96a5e2c2a6a97b0a892a5e93467297853c94a5e12f262978fdc90a5e2af27c978bc79725e14ae6c9786679325e167e7497b24b9525e1a1a5c8cb24bdbd94892f097b3c4bc75ecb12f0c4b344bc252c912f08ab384bd31aca12f418720435825e2c8a40978fff9fc5e3f325f17abb39bc5e133e4f178f9a9dc5e3c225717ab0999c5e802e4717b9739ec5e2c8a5b178b119ac5ea94e4b1786699cc5e15a653178b6998c5e3b2643178bc99f45e10a65d178be99b45e13664d1784399d45e3d1655178f199945e15e645178ab99e45e2c325917a20b9a45ed1ce491786789c45e2c8a5117a60b9845e128a411784c29f85e14125e178b669b85e2f124e17bd0b9d85e2cb2561784de9985eeec646178b1e9204af42f0bad2d0bd485cd42f0ad5250bc58f4e42f4beb0f365485e1002621785d69085e2f4a7c178ba09705e3cda6c1784f499c9a982f1e593a0bd0a9ca82f7523320bc7b541629441786789e05e2c8a58178f709a05e8322481785049c05e19ca501784c29805e854e0b14a00bc33c4ffcf16452ff3c588cdfcf4ae727f3d529cefcf0cd32bf3c2b4ccfcf1d9323f3c5e4cf7cf17d32df3c24ccd7cf09b325f3c21cce7cf1e8b29f3c78ccc7cf167321f3c2bccfbcf0b0b2ef3c2e2cdbcf161926f3c5b14ebcf0d452af3c7d14cbcf7a8722f3c7964f3cf15bd2cf3c26f4d3cf08a324f3ddd8ce3cf163d28f3d5b9cc3cf0a0920f3d9ba4fdcf6ee72f73c558c81cd6ee78fb493b9e3fd276e7b23183072adcf1ee13373c5b348dcf0ad53d73c5e24b5cf0b633573c2994a1cd4ae78b229cb9e2f9252e785a298b9e925a42e78be99f39e3fa65ce786199b39e3b264ce78bc99d39e14a654e786699939e18e644e78ed99e39e2f22) (ReplayFast.packedGroup 6 0x566fac2c999be1446466f84bd9e9be3af65a6f86259a9be12964a6f84559c9be1876526fa63a919aac4df1e452137d21bcf8df7faf2e37c341cd8df08a72637c2f5ce8df17372a37c2edcc8df0ad72237c30dcf0df16372c37da23cd0df17d9353e521be3c8a706f8bd6941be15da606f8687901be2fb25e2cbfd7c7914bf5f43af37d7c30bc9f5f0c1f3bd7c787caf5f089f33d7c591c8f5f1d673dd7c7fdcb75f17d935d7d4a8c975f0d0d39d7ca0f4a75f6b1931d7c59c4a0c543af8f229f6be2f5a5daf8f119b6be995e4daf8b019d6be3c0655af8fd1996be10c645af85139e6be122e59af8eb69a6be154649af8f879c6be3f3e51af9490986be2fb241afbfb19fabe17765eaf8fdd9babe18964eaf84a59dabe109656af851599abe115646af8ebd9eabe98ea5aafb9579aabe2f1a4aafb6579e3b2e55f17c32957cab2cc55f7aa12157c9804f95f0bbf2e57cb09cd95f7a7505ab532be180274af8578952be3c8a64afb217912be8e5e78af8fb0962be11c268af8ec0922be110e70af84a3942be2fb260af8f3e902befec67f2fb1f697cbe71c66f2f866c93cbe1776772f8ec295cbe1896672f863585fa28e5f16453d97c55e4b65f0af13597c7914965f1e233997d34bca65f0d4d3197c583c865f1e9f3e97c5f64ba5f1e7d3697d921c4c014d2f86009d4be15e2552f8f22994bebc5e452f86449e4be3d02592f8f049a4be3d4e492f8bb39c4be162e512f8bec984bec61e412f847c9f8be135215a6af17c7914dc5f5a2f2717d880cec5f080f2b17c5f64cc5f45ed2317d31d4f45f2e9d2127568be15e26a2f8f22928be3c46722f8efc948be2ff2622f8684908be3d467c2f8efb970be2c5e6c2f8bec930bef83a742f8bda950be7a3a7158b217c5e34885f0b8d3c17ca0f4b009582f86009a0be15e2482f8f229c0be2ffe502f8fcc980bef59e402f86209ff3e3ec25fcf86709bf3e2d124fcf8f449df3e3b8e57cf8be399f3e144e47cf8b409ef3e12125bcf8b239af3e128e4bcf84c99cf3ebb9e53cf8bc698f3e171a43cf85039f73ef4ea1e26aee7c7914db9f0bad26e7c588ceb9f1e232ae7ca0f4cb9f5bf722e7c789cf39f1e6d2ce7c2a74d39f08e924e7c2564e39f3d1d28e7c5ee4c39f0abd20e7c7af4fd9f0a872f67d8c3cdd9f256f2767c228ced9f58592b67c7894cd9f15ad2367c258cd2017acf8b2296b3e3c8a6acf8bd692b3e2ffe72cfb46794b3e15da62cf8f7690b3e3fce7ccf8f9f9733e163e6ccf84c99333ebc5a74cf8f129533e184a64cf941e9133e2d7e78cf85c69633e6db26af0b467c7914919f4c4f3867c7894a19f09253067c3094819f6c4f3fa7d3d3cbe9f0c3737a7da23c5bb94f4f86009dd3e15e2574f8b2299d3ef29e474f86a89ed3e16a25b4f86449ad3e15124b4f848b9cd3e3ace534fa34798d3e507a434f858b9f53e7a3a5d4f84bc9b53e3f724d4f8ad39d53e1a4e554f85d39953e2ee2454fa41d9bd92f29f16452ca7d853cd29f089f24a7ca0f4e29f78ed28a7cb8e4e841614f8b229053ef49e7e4f8f0f9793ee9c66e4f941e9393e1876764f861f9593e1296664f85c69193e5d867048bd27c5914b49f283d3527c25e4949f6b193927d093ca49f0c2f3127dcaec183d424f9a3c9f13e2f2e5c4f84cb9880ad89f17ff22275313ea89e744f941e9a9aaa89f17ff3227d8e3c889f09bf3c27c305cb09f09b73427c26bc909f15df3827c2e7ca09f5f8f0b8f5813e8f5a404f8bc69fe3ef4ea0956afc7c5914df1f17ff27c7ca0f4ef1f15bf2bc7d1eb4cf1f6b8f23c7dfe6cf71f09792dc7d626412ad6b8f8f2292e3e2ffe738f847c94e3e7a3a084eb1c7c2bc4871f1e453ec7c788cbb1f418f36c7c35349b1f17373ac7c7f7cab1f1e1f32c7ca0f48b1f64873cc7c30fcb31f0b8d34c7d4474931f260138c7c5de4a31f0abd30c7db0a4119d418f84009fa3e175a5e8fb1479ba3e19024e8fb77b9da3e3cda568f847499a3e2b520a18a347c2e34f51f6ce32d47de9d4162d6a8f8f1192a3e1846728f851194a3e18266e62b147c7f04851f608f3e47c229cb91f0bd73647c2edc991f0c373a47c58dca91f688f3247dc524891f17fd3c47c2af4b11f1f6904ac5a23e2f1a488f85c69c23e3e2e508fbd3a87edac11f0c012047c2bc4fe1f4d0f2f87c3224de1f09172787c7a04ee1f1e092b87c759cce1f17672387d6c3cf61f283d058b56c3e3c8a6b0f85c692c3ec61e730f847c94c3e7a3a15a6b187c5eb4861f7bdd3e87d1f74ba1f543d3687c25b4f4b94d0f8bd69d43e3c46550fab079943e2c06450f8f229e43e3ed2590f84ac9a43e7a3a490f855e9c43e149e510f8bfe9843e3f76410f84a59f83e3af65e0f941e9b83e177e4e0fbc769d83e11f20a22ab07c3004cc1f16452307c5eb4f41f47f72d07c2a74d41f09e92507c2564e41f0abd2907c5ff4c41f0bbb2107c7eecf81f0c4b2e07c252cd81f084b2607c78ece81f0b9b2a07c75ecc81f09412207c77b4f01f3d1d2c07c5ee4d01f09792407c7ee4e01f15792807dac64c01f67f72007c5594ffef1d952ffbcad04dfef099727fbc2a5cefef16972bfbdbd942ead67f786179692a8fef0bad3dfbc79b4b7ef1e3d35fbc76a415314bf78b229cfde2ffe53f78fff98fde2c7e43f78f1f9f7de1a7e5df78b639b7de2bce4df7845b9d7de3e5e55f78677997de11be45f78bdc9e7de1a8a59f78fa29a7deb26e49f784f09c7defb6e42f6a8fbc7914c3ef57570f11507de11ca6f12bf7bc27a4bdef09bd04ac5bbde3c7a4ef7843482a62edef16232b7bc7af4cdef09bd237bdd35c11457af7840096bde2c466af78bff92bdead8a72f78f7294bde2c4262f7867299d1285ef08013e7bc33c4b9ef1645367bc588c99ef1fff3a7bc29e4a9ef0979327bc7ee489ef15793c7bc5e3cb1ef0a57347bc333c91ef6a6b387bc2cfca1ef4177307bc22d481ef56133fbbc3144beef0cd337bbc2b4c9eef5c773bbbc764caeef179333bbc8a3c8eef15933dbbc2d4cb6ef17d335bbc21cc96ef1e8b39bbc5ecca6ef)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1789343fcfc8c90ff1fd3383fc28cca0ff1793303fc794c80ff1f8b3fdfc562cf5455fbf8b119befe3d164fbf8bc59ea8aef7f16452bdfd3c7cc49d67bf860091efe15e27bbf8f2296efe2f5a6bbf8f1192efe189a73bf85a694efe3e9a63bf8b3190efe198e7dbf8f73976fe3ede6dbf8444936fe3b4675bf8f0f956fe187e65bfabe2916fedf4679bfb85f966fe3fb669bf861d926fe3c4a71bf8ee2946fe2fb261bfbdab906fe3b227ebf862597afe12966ebf9ad493afe3d3e76bf8bf095afe109666bf851591afe18d67abf8b7596afe2fd66abf8b2d92afe3c7672bf853d94afe173662bf8ebd90afedd827cbf8f1a972fe8e3a6cbf9573932fe3bda74bf8611952fe144664bf8b90912fe138678bf8ac1962fe17d268bf8438907f2917f72bb042f5c2fe19a650bf8569982fe3b2640bf8bc99fcfe2b265f3f8be99bcfe13664f3f84399dcfe2ee6573f8f7999cfe2e16473f8f459ecfe2f165b3f8f199acfe2f664b3f8b399ccfe15e6533f85c59b77ac67f1673219fc2bccfa7f0b8b2e9fdb87cda7f736d269fdf8fcea7f6ddf2a9fc341cca7f08a7229fc2f5cf27f17372c9fc5adcd27f1fb7249fc2b74e27f17b9289fc7914c27f2ddd209fc78948c797e3f8600978fe15e26e3f8f22938fe2f5a763f8f11958fe3f2a663f84f6918fe2c067a3f8f01968fe2f466a3f8fd1928fe10c6723f8513948fe122e623f8eb6908fe3eda7c3f8551970fe13466c3f85df930fe15ba743f8be1950fe12f6643f8abd910fe3af6783f85bd960fe1896683f8b25920fe1296703f85a5940fe1156603f84dd900fe19367fdf8b5d97f7e18766fdf8fdd93f7e2f3677dfa63a95f7e197a67df8ed691f7e2b5a7bdf8ffe96f7e2bfa6bdf8bec92f7e2efa73df869694f7e106a63df8ac490f7e2d2a7ddf8aca9777e2b9a2f42b6efc59149bbf1e453aefc5eb4abbf71df32efc5bb48bbf1dc73cefc7f9cb3bf5e2d34efc789493bf0c252c675c77eedbe51df84b39877e3f9e41df8bb79fb7e103e5edfb0be9bb7e15ba4edfac6f93562edbf54df2b6fc3134cdbf08c7236fc5b9cf5bf0b2f2d6fc20fcd5bf17b9256fc5914e5bf1e45296fdb37cc5bf1e25216fc5f64f9bf24e93da85737ee576169eb66fc591499bf7fed3a6fd540cf6a154dfa1af9937e3e6a58dea26fc2bc4f1bf0c3b34815637e100268df8b229237e175a70df8b119437eb7ee60df8f369037e2d8a7f5f86a297d7e903e6f5f8f0c93d7eebc6775f8f8c95d7e1146675f8ad491d7e3fd27b5f8b5e96d7e19026b5f860892d7eaa0e735f8af294d7edeae635f8ef18767286bf0bad3eafc2e54babf5bf736afc79b49abf0a9d3aafd5c7caabf455f32afc2c5c9bdd455f85789e57e3c8a595f8f119a57e15ba495fbfcf9c57eb0be515fad2f9857e2bf2415f8efc9f97e2ff25e5f8b179b97ecbde4e5f8bf09d97ed5da565f9e8e9997e2d1e465f847c9e97eeff6619ead2fd317cd4bf425f252fc251ce4bf41dd292fd31d4c4bf5503340c5097e15e27c5fb1019717ef7ba6c5f8484950f298bf1e453a2fc2894a8bf08f9322fdf2ac88bf72bb3c2fcf474150d585f86009a17e15e2485f8f229c17e1912505f8f409817e3c12405fa58785d9aff3f08012fcfc33c4df3f0af127cfc7914ef3f1e232bcfc7894cf3f1fc523cfc3094f73f17d92dcfd867cd73f0c8925cfc5d9ce73f1ea729cfd97bcc73f081121cfc2844fb3f3d1d2ecfc3204db3f0a0926cfc569ceb3f15a92acfd178ccb3f585922cfc2a64f33f62592ccfc239cd33f0a3d24cfc2734e33f751d28cfd10242bf9619f84009067e19e27e9f857897a7e3c466e9fa64f93a7e17f2769f85c395a7e3bee669fbd2791a7e7a3a7a9f840896a7e14226a9f8b4792a7e1902729f850494a7e8bc6629f974e90a7e125e7c9f84cb9727e1a626c9f8ec18df2a993f08013a4fc3004a93f0af1324fdbc7c893f1f613c4fc3384b13f1681344fc2424913f0947384fc221ca13f411f304fc23a4813f5dcf3f8fc2044be3f668f06405bc7e2c8a4f1fb1019dc7e49d24818ab8fc7914ce3f17ad238fc30fcf63f57c52d8fc2b74d63f1fdb258fc30ece63f0a3b298fc312cc63f094b218fc2d2cfa3f1e3b2e8fc75ecda3f087b268fc77b4ea3f591f2a8fc3094ca3f0a23228fc560cf23f3d1d05c75647e3c8a691fb7d19247e3ffa711f847c9447e147a611f986282e3a823f16453f0fc5d14b3dd5e1fb66b82eb2dc3f0c2f270fc2c7cec3f0c372b0fc787ccc3f0a6f230fc227cf43f16472d0fc759cd43f161f250fc327ce43f1645290fc2eb4c43f5bf7210fc79b4f83f736d2e0fdf7bcd83f624f260fc7cd4e83f17b92a0fc3514c83f1fb9220fc29e4f03f0b4f2c0fc263cd03f501f240fc7844e03f08e92f7b5407e1002601f8f229007e2c467fef8f0c97fbe3fee6fef916193fbeebc677ef8f8c95fbe2fb267ef845191fbe2b527befa08196fbe19026bef8fae92fbe5dfa73ef860894fbe2bca63ef869d90fbe12967c92bef7c7914bbdf0a2536f7c7894e3394def84379d7be10be55ef8f139880acbdf164522f7c3514f5dd79ef8bec94a8ab3df080134f7c33c493df164538f7c588ca3df098530f7c561483df0a093f77c228cbddf16cd3777c24f49ddf0b633b77d565caddf0a993377c33548ddf0b4128735ebbe3c8a5aef8bff9abbe89de4aef84b39cbbe3f9e52ef8f7798bbe2bde42ef8bf79f3be14de5cef84c99b3be9ab24cef8bc69d3be171a54ef8ecb993bef4ea081ea277c5914f1df0bad2c77d60bcd1df1e192477c3264e1df1f192877c28f4c1df1e3d2077c7aa4fedf1e6d2fb7c2a74dedf776f27b7c55e4d4d5776f8b2295dbe3c8a676f8bff91dbec4de7b6f84df96dbe2f8e6b6f860b92dbe136e736f84d794dbe2bbe636f8f9f90dbe161e7d6f85cf975be2e3e6d6facb7935be9692756fa1a4955bed2de656f8f12915be7a82796fa8a09bb02b2df17ff30275a5be2c8a496f8bd69c5be2ffe516fa1a4985be3bda416f84d49f9be109e5e6fa8609b9be3c8a4e6f847c9d9be2b06) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x169f65a0dcdb4c4058b41844fbcd06f1da7e3ed9a0c7915a68317ad49a0c788dc683994151a0c5bb586831eed41a0c5f75fa831fdd5ea0c318dba830a634ea0c771dda831fe756a0c5a8d9a830b1f46a0d78b5ea8316bf5aa0c2e35aa830add4aa0c7895ca830c2552a0c57f58a831fbb42a0c252df2832e9d5ca0c795db2833759193066506e6dae941d480aa5079602c941974ea25076282f141ffc08787b62830af168a0c791522831e2370a0c7e554283da4160a0c2e1d02830c677f20c34257c831ea36f20c30bd3c83086f7720c58bd5c8309976720c2b751c8309297b20c33e56c8358996b20cbb0d2c830a237320c252d4c8315db6320c30ed0c831dad7d20c2f3574831d8327ce76907b0029a41d520ba9072b0276fed520c300594830af14520c7915e4830add5920f5105a483dc814920c33e5c4837fff5120ef105848382814120c3545f8830b510bb86f1061002dc41dc40a71064e56ec418408ab106c50acc418640a3106a5aef4418ad4ad10610b20a18ea20c791528830a257220c7895488309296220ee20508830d27231e7e1073082b8418efbb61062fb26aeccc20c2005d0830cf15420c2845908308114420c2825e0830c815820d5d35a0830cd14820c5e25c08316555020c2a6580831ea94020c7ea4e2b1ff818400afe061802df818578a7e063c46ef8185a6abe063e9acf818663a3e063dcef781abe2ade063d3ed7818feda5e061896e7818425a9e062cb6c781869aa1e063c6afb818f3eaee063fcadb818b07a6e061282eb8184088cac357031e4565c0c203d17031e1979c0c5f656703546369c0c7c652703094b71c0c26a547030b9b61c0c34ed07031d7b7ec0c563d7b030c236ec0c288d3b03158324ff7b606185eb900d6c0fba059b03173546c0c7ad5eb0375195ac0c587dab03082f62c0656063c8ae5818494a96065d3a0b96e2c0f7a050b030c517cc0c334d73030ad36cc0c764d3303179374c0c564d530309b364c0c21cd13031ef378c0c5c2d63031e8b68c0c5e2d230317b32c6f78606175aa1818b11b0606137a81818adebfa063cdabe81ab738228bbd0316454f40c7f250d01ee818b22aba06158abf00e740c33e43e2d8e818f22bda070d02b6818463b5a062dce9681842bb9a0619f2a681aa81b1a062fb224e8c340d24b5f50317d35d40c30cdb5031d934d40c294dd5030cd35540c2ecd95031db34540c5e45e50378ad5940c7845a5031e193a2d64a062edee281a496a8a062fa6c281b71c9a74305031e457e40d540d790317d96440772061a4e8480ce40c2bc5d9031e455640c788d990316634640c331de9031ee75a40c2225a9030c574a40c33e46b51e4818693a920619f2c481bfff85dc309030a077c40dcaec2f2db8818600b620615e298818b40ba2061212a881b1878251b910372bb4440c93a42f2df0818f22ac2062f5ad0818b76a42063b8ee0818ff3a8206163ec081af16a02063caeff0186128db637e0345236f80d9bfd3e030c517780c76455e031f356780c5f851e03736d6b807dc06186eb70185c687edbae03e7014b80df8fc113de701e580a9c07fa02c7018626a1c06118efb018b73aec06165edb018bb7a6c0615beeb018b0faac06c406169ee580c791516030d077980c229d66030bd76980c5cdd260316b77180c30dd46031fb76180c2b75060347d9289f7f4062c8abd018f22b74062f5a9d01fa80bb4062ddaad018ee3b34063fce8d01acef82c7bea03a9015a80f9405aa030c3f4a80c21bdb001e5018578a9407f202c50184c4a14062f72f100fc80c5ee5b201b9018f0f9dbfbb203f4014c80c787dd2030add33df6a40612cec9018fe7a2406c2fa081ef880c2bc562031e236880c7e552203f4017080c2e1d42030c676080c342502031ea37f00c30bd7c03086f6f00c58bd3c030add7700ddfed5c032e9d6700c265d1c032ec37b00d62656c03094b6b00c288d2c030c5b7300c256d4c0315db6300c30ed0c031fbb7d00c5e557403471d6d00c76b5340315ad7500c2f3554037c9d6500c260d140315757900c312d64036abd6900c566d240338eb0afe788063c8aa2018fcab0806164a8201bdeebf0061a36bc018b8db70063b5a9c018b25bb0061696ac0184edb300610f68c01a0ce82f33e8031e455a00fa005a8031e254a00c24a5c803d8015200dc67588032e9d4200c2b75f0030d275c00c281c8c79d801864fa6006162e75eef400ddbfd5003f0016400c2c5d10031e27245f7c0061802b0018578b400615ba9001a5ffb80061aa2a00185a8b0006fffe80018bb893222ffff092b2fffc2cacdfff1f2b27ffc312cefff094b2bffc7d2ccfff1f7b23ffc30ecf7ff177b2dffc76b4d7ff6a8f0ad652ffe180273ff857894ffe3c8a63ffb2ff90ffe2d027dff8484977fe128e6dffb187937fe3b8a75ff8fe2957fe2fb254feb2ffc79148bff72bb3cffddefcb3ff17d934ffd40ccd03149ff86009c7fe2f5a51ff8ef6987fe18ba41ff8f2e9fbfe2ffa5eff8b4a9bbfe2b2a4eff8f609e972edff16472b7fc759cc49d66ff866991bfe15a67aff8ec996bfe2f266aff8ac992bfe2fa672ff84d994bfe10e662ff8bb990bfe3de67cff8b85973fe3d166cff8bc5933fe3c6674ff8bd998cfaa9ff0c01327fc2bc489ff16453c7fc5eb4b1ff1623347fc788c91ff77bf387fc7d84a1ff0ce1307fc760481ff16473fbfc221cbeff094737bfdc2fc9eff1d913bbfc2844aeff16c533bfc35148eff09793dbfc7ee4b6ff0a7935bfc281c96ff1e8739bfc2a1ca6ff6f6531bfc25ec86ff157b3ebfc75ecbaff0b7b36bfc312c9aff164b3abfc252caaff0b4b32bfc31ac8aff17eb3cbfc596cb2ff1e3b34bfc7dec92ff1deb38bfc5aeca2ff0c3b30bfc7eec82ff36813f3fc5e6cbcff471d373fc76b49cff15ad3b3fda114acff3acf333fc5a548cff15953d3fc2fa4b4ff08cd353fc5f3494ff1613393fc560ca4ff0abd313fc227484ff1e633e3fc7ce4b8ff0963363fc234498ff09713a3fc2ee4a8ff0843323fd7efc88ff1d933c3fc58ccb0ff) (ReplayFast.packedGroup 6 0x956184f4b958612b2a5618f5eb1586f5ee85618451be5864202b961849e9dbdbb2c30bad4cb0c3395d2c37ef71c416a5862ffec9618fffa2587e0c2f16184dfac586178ed1618be3a4586102ee161860ba8586136ec1618f57a0586135efe618af7af98613bede618aefa79863e7eee618f1fab9862e3ece618adfa39868f5af661cb30ad9862e6ad661fa309e4632cc31e457330c5ffd4cc3cc616330c2f250cc30a257d30c789574c309296d30d31d534c309577530c22ad54c30aab6530c5aad14c30c4b7930c252d64c31f4b6930c2eed24c3097b7130c34ed44c316fb6130deb0504c30c237e30c288d78c3629b6e30c557d38c3170d7630d807558c35e0905cf7318770c28c618f9abd186ac26b461ba5db518618229461b889b9186faa6a4618669b118615a684618ec9be1862f26a980dc30c5ffdb0c30b9f4c30d2d25d0c343495430cf50590c37ac14430d8cc4dd81f0618fffac1874f42d061d6d0a41863cc2e0618ffda81863c0ec0618ac3a01863f0effa18fa3afe86158edfa184e3a7e86104eefa18523abe862c4ecfa18f5aa3e86171af7a1856eade87cf42d7a1ded0a5e865d3a0c06f3d0f0e843c89a7a18f22b1e863ffe87a18528bee86100ebba18b93b6e863f4e9ba18b33bae8615ceaba184f3b2e8617ce8ba18b0bbce862aceb3a1868bb4e863d6a93a185c6b8e8615baa3a1c1d0b0e86144a413ec1d0ef685fb432e9d04936f6863c8adda1867ca768649d2eda18bec940cb5b43164566d0c79151b431fff7ad0e2a856b43163f6ad0c34fd2b4316c772d0c579d4b4308b762d0c5cbd0b431f2f7cd0c33bd73431f5f6cd0c237d3343091f74d0c2cfd53434bf764d0c2b7513430bc978d0c7f256343082968d0d24b523430a5770d0dac65434317d360d0c30cd03430cf97f50c764d7d430a536f50c334d3d430bb37750c76cd5d43b6a16750c5cd51d430ab57b50e2a04c8c9b6a18f22b5a863ffe96a19761b9a861296a6a18fddb1a86c5ae86a184cfbea863e6abaa18bc8b6a863c229aa18f0cbaa863c1eaaa1864cb2a862fb222e6c550c7915e543e1c15950c32cda5430ab34950c5acdc5431d935150c5e4d854308534150c564df94317d35e50c26cdb943160b4e50c354dd9431e335650c5ecd994316d34650efc85e9430d075a50c229da9431dd74a50c2f5dc9430b375250c5cdd894316b74250c2eddf1430c375c50c7eddb143f7014c50e6b05d1437b575450c7ad591430add4450c3145e1431d915850c58dda143513f4850dc525c1430c255050c33e581437f634050c7c5dfe43b421056b6fc86e6dadf218f22a7c862f5aef218f11abc87a382cf21fe90a3c862ddaf7218beeadc863fbad7218631a5c8614c6e7218ee3a9c863fcec7218657a1c8615befb218b51aec86163edb218b5fa6c877182eb218f5aaac8615bacb218628a2c863b22f321a437acc86bc5ad3218afea4c863c4ae3218612a8c863f76c32184a5a0c876842b940fe90c59157a438d216e90c2f253a431fc97690c20a55581ad2185e7b34862ede492cc690c7915ea4345235a90c3145aa431d914a90c5cd5ca431f355290ea4058a4317e14290fc485f2430a255c90c7895b24309294c90dbe8dd24395015490cba759243719d4490ddfed0801f1218578ac4863c8ad1218f11a4487db02e121ffc0a8487be82c121ca80a048615bafe21cc10af8862ce2de21e710a78863bf2ee218bfcab887f082162ee710c30051c430af17b10c79156c43da216b10f08852c431e817310c78254c4317676310ed0850c431e197d10c7a9d7443512f0f8c7688618029a218578ba8862d02aa218ec0b288612128a218b84bc887a442b221da108221ba4431e454910c5f65c44348875110c5714c7d9c2218f22a0886c406fc21da10af0863c32dc21d5c0a70861932ec218f8cab086184acc21847ca3086147af42184d49d28b684308016a10c33c528430a117210c204548430a096210c3205084315a97c10c334570430a996c10c2954118198218400ba08619e2a8218578b20863c8a88218f11bc0863f2ab021856eb4087178290218afcb80863bf2a0218bfcb0086170e80218633bff061a12bfc18f51b7f062c5e9fc184cbbbf06b132afc1867cb3f07c4028fc18511bdf065d86b7c19395b5f06129697c18508b9f061022a7c18aedb1f06187687c18504bef061902bbc18ed6b6f06119a9bc185e6baf062f12abc18ec1b2f0613a2168ec5e0c2005e7830cf159e0c7915a7830bad49e0c788dc783dc8151e0c33e587837fff41e0fc705fb8382815ee0c251dbb83b8814ee0c9caddb830a1156e0c20459b835bf746e0c2825eb830c815ae0c79b5ab8345e34ae0c56a5cb830a9d52e0c2d1d8b830a9942e0dd475f38359d35ce0c28f5b383094b4ce0c57f5d3830c3b54e0c33ed93830a7d44e0ceb9c3b59f1c18600ac70704820af0e8e0c227d23831eb54b80787062c8aa1c1d6c0b07062c1681c18485bfb061a16bec18ec9b7b0610a69ec18f29bbb0619a6aec18b19b3b0617668ec18419bdb062ca6b6c1d7a0b5b06179296c18fe4b9b061052a6c1b58cb1b07718286c1cd60beb075582bac18ed7b6b0617be492ccd60c775dd5830b3724966ab07f182cac18f9aa2b062f22f2c18f08acb072582d2c18f5abf3032583a2c17160c2f3d2501a2c1c160b0b0761821e1ec160f7305f983161f5e60c20bdbd01dcc18f22a73074982ecc1857cab3063b0eccc18433a33069356f4c18fd7ad3062beed4c1867ca53064e56e4c1856e940cb4983492d6260c2cbd09838e81041f7e306ea3298c0dc60c32bdb1830adf2496663071182e8c18617aa3063c3ec8c185379dbfb1183d0c17860f830561839c81061f74306179e90c1d480a4a03c183df415060d24b581830af94060c761dfe8308675fa0dcaec145ddf418463a7d062dceef4185979737b5e83452367a0c31451e831d917ba0c5cd56e831f356ba0c5f852e838b4173a0ecd054e830c4d63a0c231d0e8316e77da0c2cdd76830b2f6da0c5dbd36830adf75a0c587d5683)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xce813e51785461002a1518678b0546175a81518bd6bf9462c46be518bffb79463ffe9e51d228bb9463cc2ae518ab0b39463ac28e5185b0bd9461012b6518604b59463ff696518ac3b99463f0ea6518fa3b1946158e865185e3be9462c4eba51bea9b694619a69a518569ba9463b26aa518bc9b294610e68a518f79bc9462c16b2518f45b49462f6692518579b8946ebc6a251864cb094611468251851ebf1463c7abc518f36b7146153a9c51ca28bb1463c8eac518b5ab3146987a8c51b8a4bd1463bdab4518faeb5146ec226a7cca28c5af5c8a308e505ea691461002c4518b11a1147df22f85185e7ae1462eded851ab09a61478f22e851cfc8aa14618a2c8518669a214615a6f0518b69ac1463b26d0518bc9a414610a6e0518ac9a81461366c0518439a01463de6ff918f45afe462f66df918ab9ad2433f23971156907be462ffeaf918fffb3e474d228f918626bde461a5eb791846fb5e462bbe9791861fb9e46ac26a791c1c8b1e47c50287918628bee4619a6bb918569b6e462da69b918ec9bae462f26ab918429b2e462b268b9185a9bce462fa6b3918439b4e462ee693918f45b8e462f66a3918579b0e462d66a510c1c8f5c45fb230cf15ec8c5eb5bb2316234ec8c3145db230cd356c8c2b4d9b2316d346c8c764deb2317935ac8c214dab2315934ac8c5f4dcb2309b352c8c21cd8b231ef342c8c7a2df3231e335cc8c5ecdb32315734cc8e3f85d3231e1954c8d838d932375e344c8c2a75e32308e558c8c228da323648748c8c5af5c323686b50c8db78d83231fdb40c8c30edfd230a095f48c312dbd23094b4f48c5ee5dd231e3b5748c75ed9d231ded4748c7d75ed230a235b48d674dad2315834b48c297dcd23510505c769a461002c6918b11a1a473622fa91b0a8aea468a46da918628a6a4619a6ea918569aaa462da6ca918ec9a2a462f26f2918429aca462b26d29185a9a4a462fa6e29184d9a8a4610e6c2918bb9a0a463de6fc918b05af2463d16dc918bd9a724615e6ec918b59ab2462ae6cc91c048a3246b356f491d448ad2471fc2d4918f0ca5246c1c6e491baf1a92461932c4918472a12461146f891858aae2462d7ad8918fd2a624610aae891ae1282f53512308016448c33c5112316237848c29356123094d6848c5d5521231fa57048c785541230c816048c304521c180918bd6bfc462ffebf118fffb7c474a229f118463bbc462dceaf118597b3c463ebe8f1184efbdc47f622083edb88e14442c89d711a496a5c46ee26e7118be9a9c463c22c7118ec9a1c4619a67d52fd88c5a7d76231f5d6d88c757495459b11d488bac463b0eab118463b2c46ac268b11f140bcc462c8ab3118628b4c4619a693118569b8c462da6a3118ec9b0c462f2683118429bf4462b26bd1185a9b74462fa69d1184d9bb44610e6ad118bb9b34463de68d118f45bd4462f66b5118579b54462d6695118ab9b9447ffc2a5118b22b1446bc3e8511974ebe44614f2b911ae3bb6446100299118678ba447c7c21644d488c300592230af14488c7915e22317ff5888c7ffda223ede14888c3545c2230b515088c3225822308674088c5b9dfc2315e75f08c305dbc231e094f08c2c25dc230b175708d584d9c2382114708c5d9dec2316b55b08e4845ac230c514b08c334dcc230ad35308c764d8c2317934308c5dcdf42317b35d08c2bcdb4235e1f4d08c2a75d42317b95508f484594231e254508dfffde4232e9d5908fc7041a4dd211bdee950f3242316457108c791544230bc96108c20a5c90182118b22bf0463c8abc118b6ab704770229c1185e4bb0461052ac11a496b30461a4e8c118be9bd04619f2b4118bb8b50463b2694118669b90462f22a4118bf0b10463c2284118f53be0462fb27bfadc08c5915b0230c514c08c334dd0230ad35408c5b4d90231d934408c5e4de02308535808c564da02309b34808c21cdc0231ef35008c7a2d802317b34008c55cdffc38fe15ff0c7865bfc360e34ff0dd78ddfc30c9957f0c5b159fc30d456e7063f862c8af7e186a2b93836fc3228f6bf0c2b152fc3080173f0c33c54fc3164563f0c31450fc30cd37df0c2b4d77c31d936df0c5e4d37c3159375f0c2d4d57c317d365f0c21cd17c3177379f0c7a2d67c317b369f0c2bcd27c35e1f71f0c23a547c30d4561f0c286507c315a97ef0c32057bc31ee56ef0c20453bc3a8e121db7b7861002ade18678b37862c8a8de185d6bd7871ec2b5e1b0a8b57868a4695e18628b978619a6a5e18569b17862da685e18ec9be7862f26b9e18429b67862b2699e185a9ba7862fa6a9e18439b27863de689e18b05bc7863d16b1e18bd9b478615e691e18b59b87862ae6a1e1adfbb07863cda81e186a2bfb8614f2bee184bcb7b87a5c29ee1cd70bbb8611d2aee1850cb3b862b528ee18640bdb863dcab6e18408b5b8618b296e1ab62b9b862e32a6e1c370b1b8751c20a08c370c33c5f5c316235d70c2935b5c3094d046a66b863c8aeae18fffaab86b8eecae18597a2b863ebef2e18507acb86f3de169ee970c33c525c3481f7170c239545c35c776170c27c505c31df17e70e438579c30c113aa17738610029ce18b11bb3861146ace18b5eb338769c28ce18640bd386182241f6da70c7e95a9c3523b4a70c7f34bf7de4e18400a9386175ac4e18f08a1387b2c2f8e18640ae386ddeed8e18f36a6386137ae8e1efb08256351c316236470c204511c309e97870c256561c380e16870d4fa4eded90e18678b83862c46a0e18b26b0386129a1dd4c070c5915fec31ebd5fb0c561412b1df618400a7d86175aef6184f4abd862b3acf61b811832031ec316457bb0c5ffd6ec31eaf6bb0c277d2ec374bb73b0d584d4ec30ac563b0c31450ec30cd37db0c2b4d76c316d36db0c764d36c3179375b0c214d56c30b5365b0c5f4d16c3093379b0c21cd66c3177369b0c322d26c31e8b71b0c5ecd46c30af361b0c55cd06c39d617eb0c20457ac32e9d6eb0cf474b8ed9d618b22bb5865d3aad6186a2b358614f28d61ae3bbd5862c46b561ecb0b5586bc3e) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x8a718b0cbc9c6172ab271f238b49c675869271d138b89c6f8f60c3ed138c791584e317ad4138cb305f8e32dfb5e38dc715b8e35bc54e38f7745d8e31ded5638c573d98e3088f4638c55f5e8e31de95a38c7615a8e37b054a38d741417f9e4718400a91c6fe4ec471a2ad8320308e367db06407e1c6c2a24522dc38c7915b0e316e14c38c7b85d0e309e15438f41c590e30d2f4438c7ebde0e30c775838c7f648c05d071ab09a41c6fe0ee0718b22a81c6158ac071853ca01c6c32affb18428afec6962adfb18569a7ec62da6efb18bc9abec610a6cfb18b99a3ec62ae64c94fbd8c30056f630af16bd8c59152f631e4573d8c788d4f630af963d8c57e50f6317f97dd8c7e9d77630b2f6dd8c2abd37630baf75d8c34255763f4b165d8d584d1763283d79d8c21bd67630ac569d8c7d1527631fb971d8c29e54763168f61d8ed6c507630ae17ed8c27857b637f076ed8c29dd3b631fc176d8c7f655b6322a166d8d37551b63091b7ad8c29a4cd45b5b18f22b56c618a295b1c3c8b96c619a6a5b18569b16c614ee85b18ec9be6c62f26b9b18fecb66c62ee699b18579ba6c64542a9b1bdeeb26c6172a89b1868dbc6c63b5ab1b18b25b46c6119a91b1b6deb86c6147a08d4d0d8c5ffd83630c1740d8c5ad42ecdfeb18bffabac37d632947047877ac6158a4522cf58c5915dd63d6b124e86bac6178eceb18b5a8791b1d6317ff7b58c205d6d6316b505b375ac619a696b18b69b9ac63b26a6b18429b1ac62c1686b18ab99100bf563161f5d58c5e3410addab18523a6ac62f1a0c06f558c591555636a6b6558c7d1529618ab18ab3bcac6171a0d16d958c576da5630c3b15eb64ac63c8ae2b18494a8ac67a827f18e158c25ed0563157b7e58c75ed79630c4b6e58c592d3963094b7658c22ad596368056658c30ed19634c750ed67d2c6170eb4b1bb24830bba963958176c0652c752c2e4b1845aa92c7c862c4b18686a12c70662f8b18b6aae2c78662d8b1d458a62c7c162e8b1e918820fb516316456458c7ffd11630ac77858c589d61636b076858c7e35216308290603782c71e62a0b18fd7b02c73e6280b18628bfcc62da6bf318429b7cc62ae659aacf98c5915de6308295798d24b59e6387310bab63cc62c8af7318fffadcc77662d7318b97a5cc697eee7318414a9cc6925ac731852ba1cc62fa6fb31f19892eab7663098d6d98c7e35366349ab7598e2cc5566350fd6598dd91c3f2d8b318b22bccc61052b331a496b4cc63f2e93318be9b8cc6174aa3318fb29f4b38663d131068b60cc79a62fd31868baf4c6107edd318b13a74c63f5eed31ab09ab4c7ea6269d0e698f48c51a63d13158987d4c61002b5318669b54c615a695318b69b94c63b26a5318bc9b14c610a685318ac9be4c62ee6b9318bd9b64c615e699318ab9ba4c6bc3ea9318f8ab24c62e2a89318fd2bc4c63dca0c80d898eb8c5f461d1318400a44c619e2e1318b22a84c63ffec1318b28a04c63ca2fe3184f3af8c63f1ade318493a78c61052ee31afa8879c35c6308016718c33c51c631fff7b18c55856c630ac76b18df54d2c63098d7318c5b4d4c630d476318c214d0c630ba5389c7e8c62c8aba318fffb68c794629a318fc6ba8c62e5eaa31856292fdb946316454518d26ade4630ac55918d584d0f21d2318678a48c62c8ae2318b11a88c63ffec2318526a08c6129afc318fafaf0c6131adc318fc6a70c618beec31842bab0c6174acc3184148b28b18630cf17a18c2fc5686317f16a18c2d9d286316b520d6790c61002a4318678b10c63c8a84318bffbe0c63ffeb831c368b60c614a298318b28ba0c612a2a83185f8b20c62fe288318ff8bc0c6100eb0318b93b40c63f4e90318b33b80c615cea03184f3b00c617ce8031840bbff462c2ebfd1868bb7f473ba29fd185b3bbf462d6aafd1a1a4b3f46e2928fd1eee8bdf46b472b7d1f3d0b5f46119a97d1c5e8b9f46184aa7d1847cb1f46f1b287d1b53ebef46e68abbd184d3b6f46147a9bd18ae6baf461352abd18fb3b2f46174a7004c5e8dd815e7a369c559e8c2c0da7a315cd49e8c7d9dc7a30ba551e8c25d587a317f341e8c2c35fba317935ee8c25cc3e29ddd1a36285eb33ba3615176e8c31455ba30cd366e8c2b4d1ba316d37ae8c764d6ba317936ae8c214d2ba309b372e8c7bcd4ba3160b62e8c5c2d0ba31e8b7ce8c5ecd73a315736ce8c2eb533a3162374e8d6fdd53a31e6d64e8c239513a30b1578e8e7b4563a31e1968e8dd78d23a30c9970e8c7c6543a308a360e8c215503a316bd7f68c57557da31de36f68c7fa43b399ed18b22bbb461a8aaed185d6b3b463c228ed1bea9bdb4619a6b6d18569b5b463b2696d18bc9b9b4610e6a6d18bd9b1b46903e7bf6c368c5eb5f5a31e235d68c5ffdb5a31fff4d68edd45d5a316035568c780d95a317a34568c7e8de5a308635968c209da5a30a274968c245dc5a31daf5168c2f7d85a30aa34168c268df9a309bf5e68c34fdb9a30bbf4e68d584dd9a38cd15668df12d99a3d71156a8633463f3ef4d18b5aad3470f22d4d18578a53462c8ae4d18f22a93461792c4d18414a1346925af8d185abae3462fa6d8d18619a634619f2e8d18ec9aa34614a6c8d18411a234619e6f0d18479ac34612f6d0d18ebda4346172ae0d18625a83461296c0d18455a03463ef6ff51861dafd462b5adf518ed6a7d464242ef518466abd462b12cf518baaa3d462b9af75185d282d7b6ea316456ba8c5ffd2ea31fff73a8f4d454ea309c763a8c32bd0ea30adf7da8c7cfd76a3163f6da8d584d36a38b5175a8c767d56a316b565a8edf8490dd8b51be25bcd475aa2b351cb88ae303a6a317ff49a8f8545c6a31e0751a8c775d86a30b3741a8c26ddfaa31fb75ea8d584dbaa3c9514ea8df12ddaa3a95156a8c31459aa30cd346a8c2b4deaa316d35aa8c764daaa317934aa8c214dcaa3159352a8c2d4d8aa317d342a8c21cdf2a31e8b5ca8c5ecdb2a315734ca8e3f85d2a3b71130716a5472e229ac0e4a8c591512a31e4578a8e1e4562a30bc968a8c20a522a3) (ReplayFast.packedGroup 6 0xd449b1559268b289316457224c2765489316456224c5ffd089387897c24ca0f5709315bf6c24f1e253093171f7424c22d55093228f6424fe7c5109356137824dd2ed609308116824c7da520930ac57024c351540931f456024d529d00930cd37fc4c2b4d7f131d936fc4c5e4d3f13159377c4c2d4d5f1317d367c4c26cd1f1308737bc4c5dcd6f131e8b6bc4c5ecd2f130c5973c4c58654f1309e1528871e26f58292b0c3c4c5915f71317ff5dc4c5a85b7131fa14dc4d67042e3deb898b5aaae271712cb898bdc908d31713164579c4c776567130c0169c4c33c52713164571c4c7915471317ad61c4c788d0713b6097ec4c22d57b13b9096ec4c7e653b13970976c4c5a855b13159166c4c26451b13f8897ac4c5f756b131fdd6ac4c20f52b130c6372c4c298d4b130be762c4c32dd0b130caf7cc4c2bbd73130adf6cc4c55b53313176d74c4c5a8d531315a364c4d78b513130b1f78c4d65a563131dc568c4c309523130b9370c4c7e4d4313388160c4c5e4d031308537f44c34cd7d1308336f44ef2253d1317cd7744c34b55d130a2d6744cad5d1d1331d77b44cc0dd6d131d896b44c89dd2d130a097344c24ad4d130d2b6344c2cad0d1309857d44c312d7513164b6d44c252d35131f497544c31ad551317eb6544c29ed15130c9b7944c7eed651331396944c2ac5251339d77144c57f545130acf6144c2a0505130add7e44c2fa461f9bc898600b722615e29c898548bb2262b5aac898fedb322618768c898625bd2261296b4898ee5b52262cb694899930b92262c6aa489869ab122615428489866482243f1130af15c44c788db113ed814c44fd425d113d7095444dcaed91130d094444c7a8de1132c7b5844c3005a1131e454844c7e55c1130c255044c7f6581132ec34044c252dfe130c5b5f84c256dbe1315db4f84c30edde131ebb5784c5e559e131dad4784c2f35ee1332975b84cf65cd089d709fd84879132e13f0817384c79154e13ed816384fac250e1372bb7d84d5f15761326a36d84c30ed36130c2518097ac2615e2ab098f22b2c263c468b0984c4bcc262bf2b3098efcb4c262ff293098aebb8c262f9ea3098557b0c26175e83098684bf4263d46bd09941eb742610de9d09867cbb42615baad09f100b34263fb28d09f0b8955a3ea130bbb5a84c7eedaa130c4b4a84c252dca13084b5284c78ed8a130b9b4284cad05f21332c137606e42615e2d9098f22a642690dee909f6c0aa4264e56c9099344a24264d46f1098ad6ac4263b5ad109b95da44264826e10993e9a84261a12c1098efba04263ef2fe0995a0af8262ae2de099b24a78262e96ee0984a5ab8263e96ce098fdda38262e76f60999609fd8b6c1308016b04c79152c130bad7304f50254c131fa16304f90250c131f257d04c229574130a676d04c773d341317cf7504c75bd54130b6f6504c2bbd14132cc17904c2c55641382096904c2fdd241317d97104d4a8d4413ddd16104ca0f43fdd82098678bf0263ce6bc098ab9b70263b269c098429bb0262fa6ac098b69b3026925a8c0992f38c0f3e81309e15a04c5a4443f1d409bda4a5026163ec770f204c5ee548131e456204fc02508131edd7c04c32dd70130cbf6c04d78b530131fd97404fc20550131f776404c27851013b97175587c0261002b0098678b40262c8a90098f22b8026175aa009e3b8b002797e280098594bffc62e52bff18593b7fc613ae9ff18aebbbfc6126eaff1869bb3fc659828ff196fdbdfc61432b7f18b59b5fc6660e97f19147b9fc6962aa7f18429b1fc62f9287f18ba4befc619aebbf18b69b6fc62fb29bf18628bafc613c2abf1ddb887d5b97e3f7b145f8c2eb5e7e3162359f8e5bc5a7e309dd49f8c5775c7e31ddd51f8c2f7587e3172341f8c7c8dfbe31de75ef8c5b7dbbe32cc14ef8cb7eddbe3e1f156f8e27c59be3090f46f8fe7c5ebe31f555af8c7e95abe385f14af8c7da5cbe3081152f8c5e458be3258f0b2c617c708e20800fcf8c33cd73e30af36cf8c764d33e3179374f8c5f4d53e30ad364f8d24b4a94d89f18b22bc7c63c8ab1f18becb47c69e0e91f1eee8b5bc3c3e31e4550f8c278583e3177740f8c7f65fde3eef15f78c243dbde37b054f78c5f3576e1eef18b22abbc62f5acef18fcca3bc759e2f6f18ef6adbc69f8ad6f18abc82afb2de308017378c33c54de316456378c79150de317ad7d78f43c575e316516d78c254535e317f17578c2b9d55e30a176578cb30515e32dfb7978ef3c565e309e16978c329d25e31fd97178e73c545e31f996178eb3c505e31ded7e78d3f14f5a5bcf1c478b73c772e20d16ce78c5a9dd9e369e329456b3c62f5accf18fcaa33c610faf4f185fead3c62ffad4f19e09a53c63e7ae4f18fcea93c6cec2c4f1a4e0a13c6125af8f18696ae3c61896d8f1af82a63c61256e8f18bcaaa3c6126ac8f1ad158883b11e3ddd17878d68e561e308cd45e8743c63c8a90f18b11b83c70ee2a0f18691b03c6164680f18befbfdc65982bf7196fdb7dc6507a9f718edfbbdc7bba2af71ad1cb3dc68fba8f71b4e2bddc6119ab7718fecb5dc62fb297718ae6b9dc619eea771b76285c3b8ee37b4976c061dc62c8afb718abcb65c376e30af16db8c791536e317ad75b8c788d56e369e365b8dfd8d16e31e7d79b8dec1566e32acb69b8c2ff526e3092d71b8c287546e31f3d61b8c798d06e31ded7eb8cc8857ae31f7b6eb8c5bed3ae3085d76b8c252d5ae30c4b66b8c7d2d1ae339037ab8c78ad6ae30b2b6ab8c7f6d2ae316ab72b8c76154ae31dad62b8c56250ae30a4936257e5c6191a63c4dcb8c7c353d61d9718f22a65c742e2e9718626aa5c6107ec9719660a25c65bf6f171eee8ac5c68fbad1718feca45c63aeee17184f0baac342e3b87160b8fe1c502e3be717f38c2c65d561be718b22b79c6158a9e7186a2bb9c63f72ae71853cb39c618a28e718669bd9c615a6b6718b69b59c63b2696718bc9b99c610a6a6718ac9b19c6136686718439be9c62ee6ba718f45b69c61aa69a7184e9ba9c615e6aa718445b29c62ae6))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xbfa9869db7ea7cb529fa99b1ebbea7ade2afa98b22b3ea6507a8fa9842fbdea63f5eb7a9841fb5ea7769297a98562b9ea61a8aa7a9853cb1ea63f7287a9b2d1beea62c9ebba98ae7b6ea619a69ba98569baea63b26aba98bc9b2ea62b268ba98be9bcea61366b3a98439b4ea62ee693a98f45b8ea61aa6a3a984e9b0ea615e683a98445bf6a76b52bda9858cb76a62c329da9c6d4bb6a6111eada98f08b36a6cdd2e470c6d4c7915eb531d856ad46d6a7c2e216f6ead4c79152b5334c32e43796a6f5a61644d2d4c7ec42ee1c5a98b22a16a63c8af9a98fecae6a62fb2d9a9c4d4a66a63bcee9a9850baa6a6194ec9a98abcb85c31353e1a978d4f06a563530cdf68d4c777d2353eb290ebb786a6115ea1a9941ea64a38353164540d4d584dfd53bb495f54fbaa5bd5315794f54feaa5e951eea98acfabaa62eeecea98487a3aa613c2f6a9bcb4adaa63c22d6a98669a5aa615a6e6a98ec9a9aa62f26c6a98439a1aa62f667118fd54c5e7d75531dbf6d54c33dd35537fff7554c2785555379696554c334d15530ad37954c764d655317936954c5f4d25531e337154d24b54553a9296154c7f6d05530c3b7e54c312d7953094b6e54c7ded39531d7b7654c308d59530a236654d8a6d19539dc90eaf7d2a7c2e2b4a98abbb52a6758694a98b22b92a6175aa4a9fcf8b12a6158a84a986a2be2a63e8ab8a9853cb62a6cb4698a98669ba2a615a6a8a98ec9b22a62f2688a98ac9bc2a61366b0a98439b42a62ee690a98f45b82a61aa6a0a984e9b02a6111680a9a40fbfca63cdabf298bd2b7ca6162a9f298672bbca68322af29e9a8b3ca62c32e470c794c3005ee531e455b94c5ffdae5316674b94c2f3dce53176f5394c5bbd8e5315ef4394c2fbdf65315815d94f2ca5b6531fd94d94c79ddd65309e15594ca0f5d561cb29a26fa2ca61296f3298615acca61656d3298ebda4ca74652e329eda48207b46530af16194c788d06530c237e94c288d7a53d8296e94ed0a53a5315ad7694c76b55a53ee296694c7d8d1a5316097a94c5b256a5327796a94c5dc52a531e397294c2dd41661a529a841b14a62b927d82c294d137df253094b5c94c34edb2531d7b6114664a62b5ee929f0b8831db52530af16494c788d125315ad7894c76b5625308cd6894f28a52253ee297094c304d42530c236094c25ed02531f657f14c312d7c53a9496f14c22ad3c53eb490eaf7b8a615e2ae298f11b38a63f2a8e29e158bd8a673ceb629f6e4b58a6d00a96298511b98a61846a6298625b18a62c9686298fb1be8a63db6ba2985edb68a6179a9a298456ba8a61492aa29850685dc394530cf14514c2bc5e45316455914c3525a45316c94914c2825c45317715114c2814c109c2298bd6a08a61446fc298611af0a7b052dc29da14a70a62b5aec298ed6ab0a6d51ecc298fbda30a61896f42985dd9c87368531e236a14c7f6d28530a3b7214c312d48530b4b6214c7ded0853087b7c14c798d705317630ffe760a63c4698298609ba0a61026a8298ad6b20a6440217fcc414c3005e05317ad5814c5ffda05316d54814fd725c05317255014c5a9580531ea54014c2695ff9315a55fe4c599dbf9317d74fe4c2f3ddf931fcf57e4c5dbd9f931f6f47e4c5bbdef931eef5be4c57bdaf930bef4be4c5fbdcf9316b553e4ca0f58f93a90143e4cae75f793dbc95de4ded2414dddbc98f22a6f263f42ebc9dda4aaf27e792cbc98feca2f27c2e21e76f9e4cefed6793164569e4c29e527931e8f71e4e77254793156f61e4daee5079367597ee4c34c57b93083b6ee4de1643ee99dc985d290b6bdb930af156e4c788d9b9308ab46e4c7dec5481f5c98bd6ad7263c46d5c98bffa5727a192e5c98af6a97262c06c5c98f01a17261206f9c98bd1ae7263f46d9c98431a67262c2ee9c98adbaa7263b5ec9c98ef7a272617bef1c98eb6ac7261546d1c984dfa47262d6ae1c9d164a8726113ec1c98bdca0726507afec98f22afb263f2adec985dfa7b271682eec9856eabb261046cec98feca3b2612f6f6c98ebdadb2616f6d6c98bbda5b2696f6e6c98625a9b261296c6c985a5a1b263e96fac98425aeb261156dac98f35a6b263f36eac98b2daab261876cac98bcda2b263e56f2c995a0acb261a32d2c98bcaa4b263b5ae2c9913b8871b459316456164c22d505931dd97e64caac579930af16e64c791539930cf97664c208d5993097b6664c75ed1993177b7a64c312d6993094b6a64c7d2d299308ab7264c30ed49931f2b6264c56b509931dad7c64c34b5719315896c64c2925319315cd7464c23c551930b5f6464c5a8511930ba57864c2c356193bb490f8a743263c8a90c98bffb8327d712a0c98f5fb0326102e80c98f5bbfd26136ebf498f57b7d26135e9f4984f7bbd2613beaf498aefb3d262e7e8f498f9fbdd27a292b7498b9ab5d26ea32974995ceb9d26507aa7498adfb1d2619f28b48c3a4c342df6934e132b096ed270412b448eda4ead253693b44965a47ad262b9a1588d5a4e082596931f0d2e4662d261002f3498b22acd262ffed3498adfa4d26158ae3498fd0a8d2614f2c349bd9da0d26ac26fd49cca4af5261402dd49858ca75273892ed498569ab5262da6cd498bc9a352610a6f5498b99ad5262d668fb0eaa4c30052a93098372a4c288d4a93097b62a4c5ded0a930c4b7ca4c7d2d7293084b6ca4c7cad7d6199498bffba527c2e208f6d4a4c2e94ef85c94985d6a25262c46f1498621ac5262c865086e8a4c59152293477170a4cb30542933d4160a4e512502931dd97f24c59157c9317ff6f24eb9253c93171f7724f1e24a181ae498400b39262c8a8e49845abd9263f42b649ab09b592768929649941eb9926e976a6498500b1926c2a28649ce24be92619a6ba498569b69262da69a498ec9ba9262f26aa498429b29263e8a8a49853cbc9262b26b24985a9b49262fa692498439b89262ee6a2498f45b09262e6682498bd9bf12615e6bc498b59b71274f124c94ce24c5915d89308515624c314598931ee14624c2785e8930a7930ca6d1263ce6) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x9e175ccc78455733711365ccd65a5d6518b998f22bce665d86b39984a5b4e67c73293998fecb1a03c73356e3226f68e67ae121e1ee1ccc342d073356137eccc794d7b3316532cb4776664fb69d99911dbb6661296ad998555b366612d68d998bb5bd66619d6b5998bedb56663d7695998eddb966619f6a599e44cb166616ba8599846ebe6666582b9998f1db6666127699998625ba6662c96a9998fe5b2666125689998fd5bc6662b36b1998b15b46663d369298c8ccc9a25c33315ad50ccc76b5833327db40ccc88edfd33094b5f4cc2aadbd33096b4f4cc5daddd330ceb574cc5f6d9d331ebb474cc76eded330cfb5b4cf2265ad330b5d4b4cc2375cd3332c1534cc78ed8d33093b434cc5cedf5330c4b5d4cc592db5331f4b4d4cc7f2dd533092b554cc7ead9533159b454cc58ade5331e9b594cc5d2da5332b41494ce8a65c5330d191e5d68a661802c2998578a0a663c46fc99a909af2676932dc998ac4a7266115aec998524ab2662c26cc9985b8a326614e2f49986508ae2369330c016a4cc2bc529331e23724cc582549330b2d624cc5b2509331e637c4cc2dc5713309cd6c4cc2cc531330a81744cc770551330a150f4a722663c468899b8be8d703e13308b5584cf3c65a133f519484cc3135c1330ae7504cc34dd81331737404cc34bdfe330b6f5f8cc5b7dbe331edf4f8cc5f7dde331fdf578ceec643d3dcf19857ca3c663f4ef7198aebadc6617aed7198be7a5c66165ee7198557a9c662d5ec71985d7a1c662f5efb198b17aec679a32db1995cea6c670e92eb198b22aac663f42cb19be25a2c677692f319acd5acc67fbd2d319bdaba4c663e8ae319853ca8c663f72c3198669a0c6615a6fd198ec9af4662f26dd198ac9a74663e66ed198b99ab46615e6e368e68ccae751a331fa16da47d4662f5ab5198f11b5467a83295198401b94662c06a5198f01b14662c2e85198adbbe4663b5eb9198ef7b646617be9919845fba4661546a91984d1bd86392331645448cec465e2330cc56da46c4661342d119b509a44662b26e11985c9a846618a6c1198b29a04663b26fe198bc9af86614a6de198f29a78663ce6ee198ae9ab8661016ce198ef9a38661a16dbe8fb0cc2bc56c3316456b0cc79152c331dd9730cc7e854c33db49630cc2efd0c330cf97d0cc208d74330a796d0cc7ee53433097b750cc55ed54331d7b650cc5ded14330a4f790cc273d64330c4b690cc592d2433094b710cc7d2d443308ab610cc776d043309db7e0cc30ed78331f2b6e0cc56b538331dad760cfd06558331589660cc22b518330a4952d47d06615e2b4198b04964aba83308014a0cc5915c8330bad520cf25a58833ee69420cfc065f0330b295c0cc5ca5b0330b274c0cc275dd0330937540cc28dd90331dd9440cc7e85c4d1f0198400ac0663c8ad0198bffa40674fd2e0198440a80662e4ec0198b33a00663bceffe9840baffa6142edfe9f7f4a7fa619f2e5a8f7f4c59155fd31dd967f4c7e851fd3283d7bf4c79156fd30d176bf4fd5a52fd31fd973f4f85c4194da7e98400b1fa6175a87e9c4f4befa63e4abbe98452a59a3b7d31f654df4c5915d7d30bad55f4c7c3597d3091545f4c31e5e7d317a559f4c2e95a7d31e6d49f4c56d5c7d3164351f4c57d587d30bf541f4c20b43d61fde98b22af7a63f92dde9a496a77a694caede98be9ab7a63fa6cde98ec9a37a62f26f5e98669ad7a62ea6d5e984f9a57a63ecae5e98400a97a6175ac5e9858aa17a62f4af9e98fd2ae7a63cdad9e98640a67a6f15ae9e98bc8aa7a6f356c9e9862a9ff0b13d3164578f4c791563d317ff68f4c776523d31fa170f4f3ba543d30b3760f4c5dbd03d30cdf7f74c277d7dd31ddf6f74ca0f53dd3083f7774c33e55dd3d1717ab473ba62c8a8ee98b11bdba62ffeb6e9fc74b5ba6164696e98edbb9ba617dea6e98f5fb1ba62f3e86e9931ebeba615e2bae98f22b6ba619f29ae9eee8baba7ead2aae98f1db2ba61a768ae98fecbcba62fb2b2e98625b4ba6129692e9867bb8ba62e1ea2e98495b0ba63fb682e98555bf3a613c2bce9b4e8b73a63c229ce98ad6bb3a63b5aace98669b33a615a68ce98466bd3a63b26b4e98bc9b53a62fa694e98499b93a63c66a4e9a496b13a7945284e9989c9b6cbf1d31e455c74c5ffdb1d3c0e94c74c28bdd1d316375474c79bd91d30b9f4474c567de1d387495874eed25a1d3283d4874c217dc1d3e9695074c33e5ead1c0e98b22a03a7bd62ff69c3a4afda77692df69be25a7da62c8aef698f22abda62ffecf698bdca3da6158af7698fa2adda62af2d769853ca5da63f72e769a11aa9da6f6aec7698669a1da615a6fb698ec9aeda62f26db698ac9a6da63e66eb698b99aada615e6cb69f1b4a2da62ddef3698b9facda6157ed369a2b1a4da63fb2f568f1b4e52a546d3fd6961b4fb5a506d309e152287f5a61002bd698640b75a63f4a9d69af7582c53dad3080156b4c28059ad30ce546b4ca20cc929f5698578ad5a63c46d5698faea55a63abae569eee8a95a65362c569869da15a62b5af9698ed6ae5a61296d9698555a65a619f6a528f4b4c791552d31fd97a54725a62c8a89698f22bc5a62ffeb1698f6eb45a6196e91698577b85a63e7ea169865fb05a690de8169af16bf9a613b2be698fecb79a63eee9e698fd0b26a3dcd308015734c2eb59cd3c6694734c7c95ecd308a55b34c59b5acd30a674b34c773dccd31d6f5334c7804c655c6698bdca19a61002fa698b22ae9a6175ada69a11aa69a63bb2ea698fd0aa9a744d2ca698594a29a62e52f2698593ac9a613aed269849ba49a6146ee269be258286344d308016134c591504d30bad7e34c5ffd78d38f296e34f81a538d31ebf7634c205d58d31eaf6634c277d18d3173f7a34c2e7d68d3bb496a34d584d28d37c4b7234f2d2548d399496234dd2ed08d30b197c34c280570d30ce56c34c2c5530d317a57434c79b550d316e96434c286510d30ac57834c29e560d30c696834d968d20d35aa30b99781a62c8aa069e2d4b01a689be8069c294bfea61296) (ReplayFast.packedGroup 6 0x1f7b52dcc23ed8b730cfb42dcc312df373164b5cdcc252db3730ccb4cdcc7f2dd373097b54dcc29ad937308eb44dcc7fade373167b58dcc792da3731eeb48dcc34edc373438b50dcdd4ad8373166140dcc30e5fd731fc15f5cc7ae5bd73796d4f5ceec65dd731ff7575cc2d3d9d731e11475cc5da55971f6b98f22adae78d72d6b98f82a5ae63e7a447cf35cf85c54d73993904bb71ae63c8a86b98f11beae611c6bab98b41b6ae63d069ab98592baae61662aab9868db2ae62c96082ac55cc7915e5731e23595cc24ada5730b2b495cc7cadc5730c4b515cc252d85731f4b415cc7dedf9730b1b5e5cc5dedb97379730f31672e6179aecb985a19905359730cf1665cc588d19737d537a5cc334d69730ad36a5cc764d29731793725cc5f4d497309b3625cc21cd09731e337c5cd24b571730a096c5cc586531731659745cc5e2551737a87645cc5f8d11730cf1785cc588d6173f959685cdf54d217308a3705cc334d417316cd107e702e7ee7280b98b58bfce63c42bf3985a9b7ce62ea69f398ec9bbce62f26af398669b3ce63fa68f39a4969ed5bee7308015b9cde5b5ae7371134b9cdf54dce730c81539cc2b4d8e731fa534d161ce62f5afb398b2e85df3767317d36d9cc7f4d36730c33759cc764d56731793659cc294d16730cd3799cc31cd66731db3699cc5e4526731619719ccddb4fe0da3398fb182f33867317ff419cc34a5fa7317275e9cc775dba731fd74e9cc2cddda730ab7569cc5add9a7309b7469cc76ddea7316375a9cc7ad5aa730c374a9cc7e85ca731645529cc77650a71c53984718798b0a7387497c9cdf12d7273bb496c9cf6d2532731645749cd66ad5273fde9649cc7d1512730a79789cc7ee562737b57689cc334d22730ad3709cc764d42731793609cc564d02731f337f1cc5ccd7c730af36f1ce52a53c73fd69771cfb5a55c7309e169a8738e618028e39f84cbd8e70c72b6398f20b58e62d6e963985dbb98e62c6ea639861bb18e63e6a7168c31cc5ffdf473f2395d1cc575db47317d74d1cc34ddd4730cb7551cc7add947315b7451cfbb64106df2398b22ac8e62f5ad2398f11a48e62ffee239ffeca88e613dac2398b01a08e63c06fc398fd1af0e610c6dc398551a70e6137eec39844fab0e62f72cc39f21ca30e65682f4398425ad0e61896d43984bda50e610462930f21cc2bc54873c039621cc56b508731dad7c1cca0f570730bbf6c1cc208d3073097b741cc2ded5073177b641cc312d10730b4b781cc7d2d6073084b681cc5e6d20731f2b701cc7dc540732e590478700e62c8a80399eecad563ffb317ff5fecedf65bfb31f354fecdb81ddfb31d9f57ecc79bd9fb31e9f47ecc58bdefb3eed905cf6df6615e2d7d98b22a5f663c8ae7d98f11a9f662ffec7d9e8eca1f661312fbd9857caef662bf2dbd98efca6f663f4eebd98be7aaf663f9ecbd98597a2f66155ef3d98b57acf66135ed3d98684a4f663e12e3d985d1a8f66185ec3d98eeca0f670bb2fdd9caecaf766184addd98fbca776616f2edd99344ab7662b5acdd98ed6a376651a6f5d984a5ad7662fb6d5d9857a822b32bb31e4572eccbb0d4bb3094b62ecc2c6d53b185d98f22be7665682b9d98425b6766189699d9848dba7662f72a9d98592b27663fb289d98becbc7664e56b1d9a9749d863a3b3acd948ecef365c3b3ba5950ecf8b6583b3ead940ece8e65fdb3eed95f6cc31bdbdb3082f4f6cc347d7f31eed98f22abb671732ced9e56ca3b66184af6d995a0adb664d12d6d98f25a5b662e96e6d98ad6a9b663b5ac6d984a5a1b663e96fad993edaeb6619f6dad9e44ca6b662e7632c0f56cc7b7555b30caf772c72b663c8a8ad9c5ccbcb66184ab2d98ae2b4b663ef292d985bcb0b63c5b30bcf516cc5bbd49b1c2d99344a0b662b5afcd9f66c876b379b317ff6e6cc7abd39b3173f526c7b367bb321e22d66cc791599b31e23466cc5ffde9b316675a6cc2b9da9b30be74a6cc205dc9b3e6590ab3693662ffec4d9f72ca13662bdef8d98aefae3663e7ed8d98b8fa63662f72e8d9941eaa3662b7ec8d9d7aca23665682f0d98425ac3663c96d0d98ba5a43661896e0d984a5a83663e96c0d98feda036612f6ff59867dafd662e76df598ad6a7d663b5aef59bd609aa3b5eb3b75967acc56b51eb31dad7bacf45654eb1b7598fedb5d676ab297598625b9d663c767ac0d3acc2bc58eb31e2343ace4d65f6b30ca35dacc2cb5b6b32b574dacf2565d6b30c4b55acc22ad96b31e3b45acc5625e6b37ac159acc2925a6b37fff047864d6615e2e3598f11a8d663cc6c3598ee6a0d675ab2fd59bd60af5661a76dd599034a75661296ed598b648ae1b5ab30af166acdaa3d1ab37fff7aace79658561b5598600b5566187695599430b95661296a55985cdb156664c28559855085653f2b31e8b5cacc562db2b31d934cacc794dd2b30cd354acc28ccdc25c9598495a25662b36f1598fb8ac56645a208f0e8acc7ded22b30cfb70acc5bed42b30c4b60acc252d02b31f4b7f2cc24ad7cb31e4b6f2cc5aac9dd19e598b6487dc3dcb31e45572cc788d9cb3ba59472cf1165ecb317255b2cc2dbdacb30aef4b2cc31bdccb38b99532cc30958cb315c5432cc7de5f4b30b7948cc6e9663c8ada598f11a696617deea598befaa966197eca598f8fa29671732f2598612ac9662b8ad2598fbca496616f2e2599344a89662b5ac2598ed6a09664fb6fc59911daf1661296dc598555a716612d6ec598bb5ab16619d6cc598beda31663d76f4598eddad16619f6d459e44ca51665efae45985aea916611baa698e22cc300508b316457c2cc5eb570b3bf996c2cc5a9530b31ea5742cc5dbd50b31f6f642cc7bbd10b31e6f782cc29bd60b31dd9682ce016520b31e45702cc7f6540b3272b602ce6e643ced80598b22bfe66a6fa2f70dfccc5ee5bf3316454fccc7765df33cf9957cccdb64163dcf99d1cca3e671732f799f6c0ade662c3ed799e3cca5e66507ae799864fa9e67ead28528e3ccc79150f331fd97dccc5f65773309776dccc7fdd3733))))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x6f237f42c312d7d0b6e876f42e1ce53d0b16eb7742c5fad5d0b1fb16742c30e43b718e858578bda161186b6858506b5a162efa96858bacb9a16f7f6a685bc51b1a1610921770c342c2bd41385fa85fcbcbaa13750b1e236d42c30ed350b0cfb2e717aa17e772aa85c542b2a17690ae104c542c5eb5e50b1e235942c7735a50b1ead4942c7f6dc50b0c3b5142c28ed850b0c4b4142c252df90b0b4b5e42c78edb90b1d7b4e42c21edd90b0c235642c288d990b17634642c2a0de90b421d0efe6d21615e2d4858f11a5217910ae4858509a9217c60ac4858611a12163af6f8858bbdae2161296d8858fa5a62161876e8858f95aa2169b661eace442c2bc5110b1e457842e5c15610b1ead6842c7f6d210b0c3b7042c58ed410b0c4b6042c252d010b1f4b7f82c28ad7e0b1e3b6f82c7ded3e0b0b2b7782c75ed5e0b1f1b6782c308d1e0b66e37b82c2c956e0b1f436b82c3124d89597058578b9c163c8aa7058524b1c163c9287058592bec161236bb05858db6c1618969b0584a5bac161456ab058f1db2c163ef68b058595bcc163af6b3058611b4c16cdc693058fa19b12bc60b0c015182c2bc5860b1e454182c788dfa0b09c55e82c284dba0b08454e82c308dda0b097b5682c55ed9a0b1d7b4682c5dedea0b0c4b5a82c592daa0b094b4a82c7d2dca0b084b5282c79ad8a0b0b6b4282c30edf20b1f2b5c82c3465b20b1ead4c82c2925d20b08f15482c5a85920b0d214482eed25e20b56135882df12da20b09414882d1e85cd71e1058578a84163c8ac1058f11a04163cc6fe05b225af8163ef6de05847da781619f6ee05857dab8162df6ce058625a38162c96f60584a5ad8161696d6058fa5a58161996e6058495a98161236c6058feda18161776fa0584bdae8161796da0585d5a681614d6ea058475aa8163fd6ca058b0da28162cf6f2058f25ac8163dd6d2058ab5a48162d56e2058f56a88161846c2058524a08163c92fc058bb8af016164adc058b5ca7016fd560a44f602c2bc5580b1e236602c7e55180b15897a02c22ad680b0cab6a02c2aad280b16ab7202c312d480b164b6202c252d080b1f4b7c02c7f2d700b092b6c02c7b6d300b1fdb7402c25ed500b162b6402c2f6d100b0d3b7802c5bed600bf3f96802fbfe5200bf3b97002c308d400b0a236002d8a6d000b66e37ffcf7fe57ff3a3390f5677fe63c469ff98609822b3dff30c0157fcc788d9ff3158147fcc7e05eff3081f5bfcc308daff30a234bfce6fe5cff30c1353fcc22b58ff31e6343fcc2835f7f316835dfcc7a0db7f30b310bb866fe63c46ebf98f56aafe63ec6cbf98f31a2fe6585a6acaf9fcfe5e567f3ddd179dc74fe615e293f986a4b8fe62c12a3f9da7cb0fe615fa83f98f7ebf7e7e772bdf98578b77e63c8a9df98bd6bb7e63ebaadf98eaeb37e7f2f28df98ef6bd7e63c76b5f9849db57e61a7695f9859db97e62e76a5f98625b17e62c9685f984a5be7e61696b9f98fa5b67e63d9699f98fe5ba7e61256a9f98eb5b27e6123689f9844dbc7e611b6b1f98f6db47e63fb691f985e5b87e61756a1f985fdb07e612d681f9867dbfbe63eb6bef98ba5b7be6dc569ef9d97cbbbe63d5aaef9db7cb3be6138a8ef98564bdbe63f0af778db7cc3005adf31e234b7cc7e55cdf39579537cc77258df30ca3437cc344df5f309b15d7cc76c5b5f30bcd4d7cc2f0dd5f30941557cc2ed595f30931457cc23c5e5f31ec1067a6cbe615e2d2f98f22a4be63c46e2f98656a8be63c5ac2f98596a0be62b92fcf98b64af3e6176adcf98f31a73e6164aecf98bb8ab3e6a396ccf98471a33e6160af4f9a43e82cc369f30af16a7cfcee529f3f979727ce13e549f315c9627cc5b25b77184f98578be3e63c8ab8f9c1bcb63e6138a98f98564ba3e63f0aa8f9f87cb23e69cfa88f986259ab2be1f31e23587ce1de5a1f31ead487cc7d8dc1f30ce3507cc288d81f3097b407cc55edfef3177b5fbcc312dbef3164b4fbcc7d2ddef31e6b57bcc272d9ef30b6b47bcc7cadeef30d195bbcd46f5aef31f714bbcc5a85cef3bb4953bcd584d8ef33307735c61de63fb6fb79841daede61876db798625a6de62c96eb7984a5aade63ef6cb798415a2de61656f3798ebdacde62ee2d379a8e5a4de61846e3798511a8de6c536c3798f4182cc306f31e457ebcc788d7af3a5796ebcc328d3af3957976bcc252d5af31d7b66bcc288d1af31f637abcc238d6af31ead6abcce7b416499579861db95e642e21eacd2bce09e58af316a142bcee5e554f1f979dd8c829bb72f30c016cbcc7e5532f3f07974bcc26c552f3ae7964bcc25ed12f3157b78bcc75ed62f3177b68bcc312d22f3164b70bcc252d42f31f4b60bcc212d02f309db7f3cc30ed7cf31f2b6f3cc25053cf31ead773cc9b2c11e1ae798bd6b39e63c468e798fcabd9e61846b6798511b59e6168696798409b99e6c396a6798ef6b19e63c7686798625be9e61256ba798f6db69e63fb69a798478ba9e6d9961eacd53cc788d94f31f95453cc798de4f38ab9593cc7deda4f308f1493cc312dc4f31edb513cc7f6d84f3097b3e65609e615e2fc79dda4af1e6ac26dc799983a71e7cd72ec79858cab1e71772cc79f83ca31e62d92f4798ad8ad1e61992d479d23ca51e61296e4798ebda21e348f31645623cd17ed08f3bb197c3cc7fdd70f30b4f6c3cc784530f31769743cc5a1550f37a87643ceece492598879dd8c99fdbe0f317ad583cc788da0f31f95483cf6ee5c0f36acb503cc312d80f3084b403cc772dff731dab5fdcc78edbf731f7b4fdcc7725df731e6357dcdb8ad9f730d2b47dcc2cadef731f2b5bdcc592daf73094b4bdcc7d2dcf7309db53dcc30ed8f73177b43dcc7ab5f7730c235ddce72e41445dbb98578a6ee6195aebb98f16aaee6165acbb984e4acee31773993905377cee776320c9ed9dcc7915a7731e2349dcc2a45c7738ab951dcc7dc58773177141dcd472dfb7316a15edcc2345bb73bb494edcd584ddb73330756dcf9ae59b730b1946dcfdae5eb7327795adcc798dab731ff94adcc2415cb73) (ReplayFast.packedGroup 6 0x1d5d7552c78ed554b093b6552c34ed154b0b3b7952c5ced654b0c4b6952c592d254b094b7152c2d2d454b1f4b6152c7f2d054b092b7e52c246d794b089b6e52c236d394b1edb7652c7f6d594b1efb6652c2f2d194b162b7a52c2ead694b1e9b6a52c5b6d294b0bfb7252c2aad494b0cfb6252c7d6d094b174b7c52db8ad714be0a56c52c7ab5314b88a57452c5825514b1e496452f4f14164988a58578bc2963c8ab0a58ac4b42976df290a585c28cdf3c14b0af15052c32b5814bff254052ecbe42b11ff258f22afc975e4adf258592a7c961a0aef259e8e8313b5e4b16456792c79151e4b1e237b92c27156e4b09136b92c798d2e4b1ee37392c7a0d4e4b0a79062771c962c8a87258eecb8c93f64b0bcb5d92c2eadb64b08eb4d92c55add64b16ab3f556ac963c46cb258651a2c962cfaf325c092acc961296d325a2fda4c96fff6722af192f6715464b0c1f6192c79bd064b085f7e92ed0957a4bf625449277497910a8224ce92e2ae5da4bde455692c308d9a4b0a234692fc515ea4b85456ffc6d4961156d5258655a54961556e5258b55a94961896c5258b25a14961296f9258fa5ae49612f6d92585eda64961a76e9258b7daa4961846c925b371b7fe3124b16457892c7e85624b0a796892c7ee5224b158f7092c5d3d424b44156092f85c42aed81258bd6bf8963c46be25869db78963af69e258611bb8961446ae258409b389616868e25b0e5877b3ec4b1e455b12c2715ac4bfc254b12f8895cc4badc55312c2bc58c4b1e234312c5625f44b08ab5d12c2aadb44b16ab4d12c312dd44b094b5512c7d2d944b1fdb4512c25ede44b8c455912c5beda44b1ead4912db98c1445e2258578a88962c12c225ce12a0897150ae104fe12c5915784b1e456e12c5e15eb899c258f11bb096195aac258489b30974f0a8c258abbbd0963f42e170da12c2bc5a84b16454a12c7915c84b1e235212c2bf5884b1efd4212f7745f04b1f5d5c12c7575b04b1e3b4c12c24edd04b0d3b5412c2ced904b173b4412c312de04b164b5812c252da04b0b4b4812c7d2dc04b1fcb5012c24ad804b091b4012c226dff8b08db5fe2c7b6dbf8b1fdb4fe2c7beddf8b0bcb57e2c58ad9f8b0bab47e2c7a6def8b16db5be2c2fedaf8b0aab4be2c33edcf8b1f5b53e2c5d2d8f8b6e2b43e2ed715f78b09c55de2eb715b78b15894de2f4f15d78b0cad55e2c244d978b1e6345e2c7b8de78b1e8359e2c29e42b1dd3c58578a4f163c8ae3c58f11a8f163d5ac3c5dd42a0f161492fdc58ae6af7161426ddc58bc2a77163b6aedc5b2de9b12b5b8b164566e2c79151b8b0b857ae2c7ee42e9db5c58578b57163c8a95c58592b9717f38aa5c58ac4b171765f285c5db7c87ab3f38b1e455ce2c3414f955d9c58578a67163c8ae9c5e9fcaa717d80ac9c5cba2a271615faf1c58f7eac717e7f2d1c58f1da47161276e1c5869da87161676c1c58b9da07161896fec58b25afb161296dec585a5a7b163e96eec58665abb161256cec58f55a3b163ad6f6c5848dadb163fb6d6c58f7da5b161796e6c58535a9b1611d6c6c58ff5a1b162c36fac58b6daeb1617b6dac584b5a6b1619f6eac584f5aab163eb6cac58ba5a2b17f2f2f2c5f162acb16164ad2c58624a4b162e0a9344f162c7915458b09c56162c2bc5058b1e457e62db8ad798b94c56e62c7ab5398bba857662c2925598b16496662c2115198b08f17a62c3465698b16a16a62c7665d88994c58600b93163c46a4c58656b1316122684c58f31be316115ab8c58f71b6317e77298c58b41ba3163d06a8c58eaeb2316178688c58edabc3161872b0c5dba2b4316dd0e90c5cfa2b83162f62a0c584a0b03162fd280c58618bfd1619b2bf4584a4b7d162bc20918cfa2c3005de8b0a9157a2c7dc59e8b51cb47a2c2435ee8b17210b306dd163f62d745ba95876e32e8bfa8573a2c32b54e8bf3b963a2c2bc50e8b1e457da2c788d768ba3456da2c328d368b0c1375a2c308d568b177b65a2d09f5168b1f4b79a2c3125668b170569a2c7cad268b08f171a2c5a85d889a3458578b0d163c8a8345cb22bf5171572bd45ef22b751618469d458511bb5170a8aad458456b351611868d458561bd516141ab5458bb8b5516189295458592b95161236a5458625b151614f68684c2a2c7915f28b1e235ca2c776db28b0bdb4ca2c312dd28b164b54a2c246d928b08fb44a2f14e41649f1458578ac5163c8ad1458506a45162ee2e1458624a8516164ac145848da05161896fe458f1daf9163ef666e2ef22c79153c8b1e237722c25ed5c8b1d7b6722c312d1c8b094b7b22c7ded6c8b0b1b6b22d994c3cc596458600b99163c8aa64584e2b1917f2f28645d3c2be917188aba4584a5b69162fb69a45861dba91619f6aa458456b2917d88a8a458b50bc917048ab2458fb8b491611e29245a971b89162f62a2458618b0916cd46097ac122c24adf88b1f2b5e22c312db88b1f4b4e22c78eccbf5ec45dda4ab116ac26cc45be25b9ae3188b17ad7a22c788d688b1e4b6a22c2b2d288b0b2b7222c59ad488b1eeb6222c206d088b0d3b7c22c79ed708b1d7b6c22c308d308b0a237422f2115508b176372c2721163c4688458f31bc1163ef6b045847db411615f690458b7db81161896a0458b25b0116169680458fa5bfe161236bf858fedb7e1617769f8585e5bbe161756af858475b3e162c368f8585edbde162ad6b7858b55b5e16115a97858561b9e16fd566e86d3c2c5eb58f0b1e2343c2fb615f70b1e635dc2d09f5b70b1f7b4dc2c23edd70b0cfb55c2c308d970b0a2345c2c312de70b164b59c2c252da70b1d6b49c2c2eedc70b161b51c2c2f6d870b08ad41c2d398dfb0b0ac35ec2c5cf5bb0b1f1d4ec2dbd8cdd0ded858bd6ab6163e7acd85ecc2a36161296f585869dad6163af6d5858611a56161446e5858541a96169cc6c5858ef6a1616115af985862eae616b20e1ddaecc2c786d330b17db74c2c76ed530b1fbb64c2c57ed130b08ad78c2c77f5630b1ee368c2c7a0d230b0a8370c2e3a15430b0c2360c2c25ed030b)) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0xcc958b22a32563c8af495d24aad257292ad4958bc298acb292b8225724ac32b54f09a4958b22b1256194e84958aecb9fa3f12b16455c4ac7915b12b83154c4aea255d12b0b8531596a2562c8ac8958f22a2257412af095c6d2ac256164ad0958eeca42563f42e095f38ab9fa3412b0af1604ac5915012b1e457f8ac32b57e2b16c96f8ac2cb53e2b8ab9778ac5dc55e2b51cb678ac7dc51e2b16a17b8ac77656e2be7e96b8afdae52e2b2779738ac241486a5a7158400b1c56175a8715de8abec563e4abb158452b6c563ade9b158f00bac561a02ab15a195831bb962b1dd5458ac7bcde62b09f3598ac764da62b1793498ac334dc62b1fd3518ad24b410a1c3159a5185e43062b89657e8ae369577c9bd158600b745615e29d158b22bb4563c8aad158f11b345615228d15e072bd4562edeb5158eefb54562c3e9515841fb94578bcaa515ea0ab14562c128515cd0abe457ba4ab915c542b6456138a9915f082ba456108aa9158509b2456141e89158611bc45613b2b11584bdb44562af691158ebdb845616f6a1158bbdb0456189681158b25bf8561296be1585a5b78563e969e158f35bb85616d6ae15861db38562d968e158f95bd8563f42b615868cb58563d5a9615c8b8b98562c92a6158524b18563d3286158478be8562ee2ba158b60b68561a421660cd0ac5915d42b1e45550af7745942b1d5d450ac78ede42b093b590ac34eda42b0b3b490ac312dc42b164b510ac252d842b0b4b410ac7765f82b1fa15e0ac24adb82b091b4e0ac7f6dd82b162b560ac7a6d982b16db460ac7d6de82b91715a0af4f148e81d4158578a50562c8ae4158f22a90578fcac415857ea1057bba2f8158f1dae0561276d815869da60561676e8158b9daa0561896c8158b25a20561296f01585a5ac0563e96d0158eeca40563f42e0158495a805611b6c0158f6da00563fb6ffe585e5aff961756dfe585fda7f961556efe58fadabf962e96cfe5c8b8a3f963d5af7e5b715adf962b12d7e5db7ca5f96138ae7e58fc2a9f96188a9de4e3f2e36950fcbbbe57df2c7e85c7c9bbe58578b6f963c8a9be58f11baf962b12abe5d0d2b2f9615568be58b55bcf96164ab3e584a5b4f963e9693e5abc5a3993c7cb164551f2c791587cb1dd941f2e45c5fbcb95e55ef2c2e15bbcb1fb90fa7677963c46ede58ae5ab79612d6cde58bb5a379619f6f5e5868cad7963cc6d5e58f9e946f32bcb164572f2c79154bcbbee505927179615e285e58656be79735cab9e5ef72b679712ca99e58b64ba796165aa9e58ae4b2797157289e58bb8bc796a396b1e58fb8b47962d4291e58b22b87963c8aa1e58eecb079722e281e5fb5cbfb964ef2bee58482a5393bdcb0af14f72f7745ddcb1f5d5772c78ed9dcb0d3b4772c2cededcb0c4b5b72c252dadcb0b4b4b72c7f2dcdcb092b5372c246d8dcb089b4372c236df5cb0aab5d72c33edb5cb1f5b405266b9615e2eae58b22aab963c8acae58f11a2b962c12f2e5f272acb963dfad2e5eee8a4b963c76e2e5869da8b961896c2e584a5a0b963bb2fce58fd0af3961236dce58f7da739619f6ece5c8b8ab3962e0acce58592a33961226f4e58f31ad3963dc6d4e58f41a539614f21d8ef272c591549cb1e456272c788d09cbc8e57c72e749571cb0ca36c72c304d31cb0c237472d09f551cb17057072723962c8a88e58f22bc3963c46b0e584e2b4396122690e5d3c2b83963aeea0e58eecbd09381cb0c014072c2bc5fecb1e455fb2c7e55becb0a914fb2f1c95decb0bef57b2c7c7d9ecb179f47b2c76fdeecba6a55bb2ec595aecb0cad4bb2e3595cecb160953b2e0d958ecb9d2543b2e3115f6cb09c55db2e9e15b6cb094b4db2c572dd6cb15ab55b2c5f6d96cb0cfb45b2c22b5e6cb824559b2e8d95a6cb08f149b2c2525c6cb0cc105f068d962c8ac3658518a9c9306cb16457eb2c79157acb1e236eb2c328d3acb0c1376b2c308d5acb427d66b2c34154e498d658578bd59712cab5658b64b5596165a95658ae4b95971572a5658fb8b15962ee285658fb2be5962d42b9658b22b65963bb29965dda4ba5975292a9658eafb25961a62a724c4b2c2bc5e2cbb5250ac46c59615e2d1658f22a45963c46e165f752a8597634ac165c6d2a0596164afe65db32af9962b12de65abc5a79961556ee658b55ab9961296ce658fa5a3997024af6658b7d8798b6ccb16456b32c788d2ccb0d497332c77654ccb1fa16332fd1950ccbab257d32d1f8d74cb8ab96d32c252d34cb1e4b7532c2b2d54cb166b6532c7bad14cb081b7932c79ed64cb1d7b6932c288d24cb08e37132e151544cb1e636132c7ded04cb08fb7e32c2bed78cb16fb6e32c312d38cb164b7632c2d2d58cb1f4b6632c7f6d18cb0bbb7d927d1962c8ab4658f11b51962e1e94658f08b919710caa465cabcb1196129684658ebdbe1961446b8658471b61963cc698658fbdba1961896a865b565b21962b62e6a4c432c3005e0cb17ad5832c788da0cb1f954832c328dc0cb81255032c252d80cb17cb4032c5eadff4b15db5fd2c30edbf4b1fbb4fd2c5feddf4b1ead57d2c23359f4b0bcd47d2e0e95ef4b08fd5bd2c7ef5af4b08134bd2c308dcf4b097b53d2c55ed8f4b177b43d2c312df74b164b5dd2c7d2db74b084b4dd2c78edd74b1f3b55d2c7cad974b1ded45d2db8ade74b098359d2c7725a74b09b149d2c2505c74bd54951d2c7b05874b16c1064e60e963bfafda58689af696147adda58fa1a7697ee72eda58f67ab69619cacda5a97cb02e31b4b1e237ad2c7e556b4b091b6ad2c346d2b4b0b1b72d2c7c6d4b4b0c4b62d2c592d0b4b094b7cd2c7d2d734b1f7b6cd2c276d334b1d7b74d2c58ed534b0c2364d2c288d134b1ead78d2d8a6d4671b1a58b22b46963c8a91a5d0d2b8696170ae6a4d0d2c2bc5834b1e2340d2e9895fd4b15895f52c328dbd4b0aab4f52c252d0249eea58578aba962c8acea58f22a3a962c12f6a5ee92ada97150ad6a5f082a5a962f0ae6a58fdc87b3b4d4b0af16352c79150d4b0afd7d52c7bf5754bddd16d52c7d75354b) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f93505ac24a5816b17b9405ac5e35fe6b1d935f9ac5e4dbe6b08534f9ac334dde6b0bb3579ac34cd9e6b0c73479ac20cdee6b15b35b9ac262dae6b492d4b9ae24d5ce6b8335539ac7e658e6b1e19439ac7d15f66b15795d9ac29e5b66b1fb94d9ac3065d66b6a6b559ac56fd966b084f459ac5b3de66b1d85599ae4cd5a66b7efd047b64cd63c8ae335a20aa8cd6120ac33590e19eb03066b16457e9ac2eb57a6b16236e9ac5ffd3a6b0b0f769ac78455a6b7113669ae41551a6b0ae17a9ade5b56a6b08f76a9ac58652a6b0985729ad207d4a6b1e59629ac79b50a6b15bd7c9ac2fb5726b08a36c9ac258d326bd635749ac252d526b3261649ac5cc4d1d989358b22bc4d63c8ab1358bffb44d61a8a91358fa2b84d61032a135860cb04d7bc6a813584f0bf8d7e812be35af1d823dbbc6b1e454f1ac5ffddc6b1f91571ac78459c6b0b0f471ac7865ec6b0bd95b1ac7c6411edd6358fcaa58d61556e63584b5a98d62ed6c6358f5da18d7b46afa35868cae8d6117a1d98ed1ac2bc5346b1e45751ac5ffd546b1ee1651ac2785146b2101791ad668c11edb2358f22b48d63c4692358449b88d615261e62d11af2465846b1fa1411add2edf86b16455e1ac3315b86b0ac54e1ae1d25d86bbb49561adf12d986b9555461ad968de86b0ad35a1ac5e4da86b17334a1ac29e5dad1e4358f5aa90d62f72c4358f22a10d7feaaf8358f6cae0d613fad8358feca60d62fb2e835d46aaa0d72faac835fbeaa20d7006af035e81aac0d63f42d7d4e81ac33c5206babd5701ac75bd406b1df1601ae7e555fa98035ba8cbff5618debfd58b0fb7f56105e9fd58f8fbbf561a3ec798d7eaf5f559fababd547eac75bd6351f7d584ebadf56126eabd4ebeac773dc35197d58400b9f562c8aa7d58f80b1f56110287d58ef3bef56142ebbd58ab3b6f56194e9bd58fd0baf562af29554d5eac200597ab164545eac2eb5e7abddd559eac5ca5a7ab1f2949eac28ddc7ab083751eac335d87ab1fa141eac7845fbabb1555eeac351418b1ddd5e6eaa7757f9aaedd5868fab7563f42eea8e6eac59151bab0bad7aeac31b56bab0bef6aeac7c7d2bab179f72eac5c3d4bab0cf762eac78450bab1fa17ceac278573ab7d536ceac334d33ab0ad374eac764d53ab179364eac2d4d13ab0d5378eac55e563ab1dbf68eaf1b5523ab85f170eac350543ab1fa560eac56a503ab08c17f6ac23457dab8ed56f6ac59153dab0a79776ac7ee55dab0c4f676adbd943d9d8ed58600bdb5612f6b6d58bbdb5b56189696d58fa5b9b561096a6d58f95bc1538dab0c01436ac5915f5ab1fc15d6ac3395b5ab1f694d6acf475d5ab1e21556ac313d95ab1731456ac7ee5e5ab1ecf596adbd95a5ab097b496ac5dedc5ab0c4b516ac7d2d85ab084b416ac7cacd195fcd58400af356175adcd5dc6aa73563e4aecd58452ab356194accd58637a33562cdef4d58b3bad35617eed4d58fd0a535613c2e4d58f08a9357962ac4d5e18aa1356105af8d58fe6a22e371ab283d6c6afa35531ab8c25060f7a3577632c798d46ac7b7591ab0be7446ac32dde1ab0caf586ac2bbda1ab0adf486ac32fdc1ab0b1f506ac7ddd81ab1fa1406af6d25c2e1ff558b22afd57caaadf558f6ea7d5617ceef55865babd56195ecf558577a3d5615bef755865fadd563b3ed755858fa5d563bb2e755e1cca9d562c8ac7558fd0a1d57b692fb55be25aed5762aadb55dda4a6d56158aeb5586a2aad5614f2cb558fdca2d56f6aef3558669acd5615a6d3558ec9a4d562f26e3558ac9a8d563e66c35584d9a0d562ee6fd558f45af5561aa6dd5584e9a75562e66ed558579ab5561116cd55caaaa3557dad2f5558b0cad556fe0ed555f238bf5a32aab0b1970b8795561002a55585d6b155702aa85558594be5562e52b9558593b655613ae9955849bba556146ea955841bb25563f4289558b22bc5563bb2e268d8aac21cda2ab0c7348aac764dc2ab179350aac334d82ab1fd3442a605573caafe558bd3af956105ede558fd0be1c33cab1645772ac2eb55cab1623672af21551cab086d7b2ac27756cab15dd6b2ac77752cab1723732ac779d4cab159f632ac347d0cab1fa17d2ac776574ab08016d2ae115534abac55752ac764d54ab1593652ac5f4d14ab492d792aded5d64ab0ad3692ac5e4d24ab0af3712aef15544ab0bd5612ac339504ab0c817e2ac5b8548a9bc558400b715618229c55bf89bb15748aa0c80d62ac591598ab0cd3462ac33cde8ab65a35a2ac7f25a8abc4554a2adfc4dc8ab78ad522ac7e943ea9c4558fb282f5308ab1ef37c2ac27cd70ab1d936c2ac5e4d30ab0cd3742ac7f4d50ab492d32d172156507a8794c42ad24b4c9f9f0558478ac1562ee2d05586908250320ab1645702ac576540ab09e10fc870156191a8055fcb8bfe56174abf9584b9b7e56e0421e74cfcac5915df2b1dd957cac7e859f2b1ea147cad65a5ef2b75195bcac587daf2b1ff74bcade5b5cf2b1e11388969e561002c795fd8a82eb30f2b08017dcac2bc5772b1e456dcae9c55372b088175cac599d572b0a1765cac559d172b0d1779caeaa55672b0afd69cac7bf5272bddd171cac7575472b1e3b61cac24ed072b0d3b7ecac2ced7b2b173b6ecac312d3b2b164b76cac252d5b2b0b4b66cac7d2d1b2b1fa17acac332d6b2b092b6acac246d2b2b08db72cac7b6d4b2b1fdb62cac7bed0b2b0bcb7ccac58ad732b0bab6ccac7a6d332b16db74cac2f6d532b0bfb64cac2aad132b0cfb78cac7d6d632b174b68cae9255232b6e2b70caffa55432b158960caf7b95032bd7e50f567fa561802be958578b7a563c8a9e958f11bba562c12ae958b82b3a56164a8e95e9e2bda56195ab6958489b5a563cc696958456b9a563dc6a69585e1b1a562d0686958edabea573e8aba958bd8b6a5612829a958618baa562bc23922d54ac2bc5952b1e45454ac788de52bf895594ac5825a52b9c95494af7495c52b9d25514ac328d852b0c13414ac308df92b427d5e4ac5c15b92b1fa1524a672563c8aec9584e2ab2563f42) (ReplayFast.packedGroup 6 0xb30d8ac6b4c369356f118c986c5915c61b1e2f788c68c3610aec30d8ac68317b061b0ba57e86e74357a1b08576e86c7e34e6559d0d8b22bb437bd62e50cd686c588d9a1b17234686c7c8dea1b16575a86c5635aa1b1e5f4a86c2e95ca1b2b9d586469436507a6b18e286c559d0a1b178d04937e4362e2eb90d8bc6820dbb21b0d574c86c5e343e3de90db0a8aa4361802c90d8578a24375feaf10df7faac437941ad10d8420a44361882e10d8520a84362ec2c10d8470a04363d12fe0d8613af836128ede0d974ea78362c8aee0d8f22ab836140ece0d8494a38363bb2f60ddda4ad837cc1ad60de5a4a5837cdea76fef306c79154c1bf5b56306c789d0c1bddd17d06c78ed741b4d016d06c312d341b1f057506c7cf5541b1d6b0ecc728363c8a8a0dc906bc8365d3ab20d8f8bb48361252fdb4c906ef035c41b09675106c79bd841b2e9d4106c7915f81bfa750ecb6f037e81adc0dabe2a70363fb6ec0d8625ab0363c76cc0deee8a3036507a0c3efa06c5915681b17b96a06c3315281b2e9d7206eed25481b9ff56206c7915081bd00d7c06c785d701b0d276c06d95ed301b09297406fc705501bcb496406c24ad101b0b177806c312d601b1e3b6ee8740362c8a900d8f22b80368692a00deee8b00362af2800dc8babffd63b7ebff58babb7fd61252a170cffac5d9d6ee9eff5fbfa859135feb164567fae8dd51febb7f57bfac7765b4e9b7f58578b5fd62c8a97f58bd6b9fd63c46a7f5eafab1fd61a9a87f58ba6befd6198ebbf58b9bb6fd63ede9bf58f4fbafd6af8aabf58fedb2fd610768bf5851dbcfd61896b3f58b25b4fd6169693f58f1db8fd619b6a3f5843db0fd6fec683f58bfebf7d63ffabdf58b07b77d610fa9df5851ebb7d613b2adf5aa53b37d63bda8df5b253bd7d6123ab5f5b4de972ebabeb2b9d4afac5915cbeb0bad52faeed258beb561342fafbbd5f3eb0c475cfac259db3eb1e6f4cfad3565d3eb714954fad4a8d93eb6a7d44fac5ff5e3eb17f758fac28f5a3eb0abd48fad529dc3eb64a750fac334d83eb17a540fac7e95fdeb1d935f7ac79b5bdeb85f14f7ac21cddee9eef58600abbd615e2cef5fe7aa3bd61082f6f58620adbd62ec2d6f58470a5bd70dea0946f37ac79154deb0a07637ac24a595e986f58f22bebd62f72baf5974eb6bd6140e9af58494babd7e5eaaaf5f6c0b2bd648168af58fcc8f39be5eb1e45597ac24a5a5ebcb49497afd6d5c5eb1e27517ad1f7585eb74bd417acf01470bdfcf58600af3d615e2dcf58f22a73d709eaecf586a8ab3d616a2ccf58bb3a33d6caf6f4f58bdcad3d65d3ad4f58693a53d61252e4f58bb8a93d6fffec4f5e5a482c5b09eb16457c7ac2eb571eb8f756c7ac58dd31eb7149747ad4a8d51eb6a7d647ac5ff511eb0ad7787ac28f561eb0abd687ad529d21eb64a7707ac334d41eb1d93607ac21cd01eba1757fbac5e957eeb1fa56fbac79b53eeb85f177bac27a55eeb081167bac351412b18f75d3babddd65d3ab7758f22b5dd62f2e97758494b9dd7e1328db4d3bac788d8eeb714943bad0d25f6eb17fd5dbad0445b6eb0a7d4dbad2d9dd6eb1e6355bac5bed96eb1f4b45bac5aade6eb4c7559badcaeda6eb17b949bae14a5c6ebcb495ad468dd62c8ac3758fffa0dd6184efd758f0baf5d63b6edd7585f7a75d62fbeed75849fab5d62f3ecd75a951a35d6d4faf575b8a4ad5d68692d5758b87a55d6147ae5758bfea95d68222c57584eca15d6a94ef975fcf8ae5d610fad975853ea65d696cee9758669aa5d6d572c975867ba25d63b26f1758466ac5d613c2d1758bb98d5b322ebd80170bac2b75a961a175bda4830db82eb080140bac33c5fceb16515f3ac7945bceb8ab14f3ac7d9ddceb0b67573ac79c59ceb0ba5473ac7d95eceb0bd35b3ac3455aceb0a530eb9659d62f6ee6758fc685c5b4ceb0abf633ac7e342cad8675c10483453f4eb092944146e9d7cf428528ed3ac7ffd34eb093f25fb7a9d62ffeaa758f5fb29d6137e8a758be3bc9d6182eb27584dbb49d6135e92758af7b89d62bbea2758b9fb09d63e7e82758adfbf1d78d6abc75858cb71d686629c758400bb1d62c8aac758f22b31d62ffe8c758b38bd1d61252b475c414b51d619f2947585cfb91d63e6aa475d11ab11d6198a84758b62be1d61a8ab8758fa2b61d6ac269875ba5dba1d6cb46a8758b8fb21d762aa88758500bc1d61822b0758669b41d615a69075ad12b81d63b26a0758bc9b01d61266807584d9bfed63d16bfb58f19b7ed62ce69fb58579bbed61716afb58b0cb3ed76f6a8fb585ecbded6e20a0b0edbdac2005af6b0cf14bdac2eb5cf6b162353dac5ffd8f6b8cb543dac2c3df76b7ef75ddac7965b76b0c594ddac79b5d76b15bd55dac2885976b08a345dada3b5e76b163d59daf86041411d3b585aba4ed6132ee3b58f2ba8ed63b2ec3b5862ba0ed63e2edc80fedac341d7b6b08a76edae20a42c6d9db5c414bb6d7e132adb58f4fb36d62c5ee434c6dae20a5e471f5b58613ad6d72aaa1706eadac2bc52b6b0c8972dac2a254b6b1fe762dac759d0b6b0b177cdafc705736b1eb56cdac2b74fffd99b5c31cba6d7c86aa9b58f5a830bb936b17ff44dada9ade36b47ad58dac56fda36b08b548dac7e35c36b098d50dadeced836bbb4940dac255dfd6b155f5f5ac5b94eb79deb58600a7ad62f5aeeb595a0abad7d56aceb58478a3ad6dd82f6b5c15aadad61282d6b58ff2a5ad6b456e6b5849aa9ad6173a0b7ce35ac59150d6b17ff7d5ae6525756b15d9047b76ad62ffe9ab5c4148255bd56b0c01555ac5eb5956b7919455acad05e56b6ec1595ac23c5a56b82b5495ac2505c56b6d97515ac7f95856bccb52ea460ad615e2fcb58fcaaf2d61862dcb58498a72d62b12ecb585e6ab2d61a5a16ace65ac78743d298cb58b22bd2d63c8ab4b58bffb52d6e89e94b58abcb92d614f2a4b58fdcb12d62b7e84b58427be2d62d9eb8b58ec2a4cd3b16b16454c5ac7915d16b17ff545ac2e85916b1ea1445af0e65e16b5969585ac255da16b1593485ac2e4dc16b)))) (ReplayFast.Prog.seq (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x992d8625ba4b61736a92d8fb5b24b63bb6892d8fbdbc4b62b2ab12db4b9b44b6115a912d8f31b84b6102aa12d8f8295cf3825b0ba16d3a604b63c8afe2d8693af8b7705ade2d8494a78b619f2ee2deadaab8b77632e22ce716ca0f51c5b16457b16c5ffd6c5b15bf6b16d1eb52c5b1f8d7316c26354c5b09576316c557d0c5b08297d16c5e852459ba2d8bffb68b612ae9a2d8f22ba8b612528b8cd516fa435945b1fa14516dd924172df22d8f22ac8b61252d22d8ac6a2e33245b0ba52cee788b63f42e90cd116ff0b5845b9c2d4116ef0b5d319fc2ded58af0b6116adc2d8fd0b2633385b283d7a167b0b6105eac2d8f17b30b6116a8c2d8fd0a0c33e85b6b195a16c22d5a85b1fa14a16f10b5c85b08575216c7a5cd159c42d8fc6a10b69756f82d868ba0c33705b1e456c16c7ffd305b1ed97416c7895505b1dc56416c7f15105b0c257816c5f65605b1fd96816f7f35205babcd7016c7d1d405b0cc76016c7b9d005b08df7fe6c5b7d7f9bb14d062b77f3610029fcd85d6bbf363ffeafcd8f92b3f36114a8fcd8bc3bdf36108eb7cd8533b5f363cce97cd8ee7b9f363adea7cd8477b1f362b2e87cd85fbbef37171abbcdf4c6b6f361a1a9bcd845abaf363f428674d5e6c3005979b0af145e6c7ffde79bb94d59e6c2105a79b0c4149e6c2905c79b1e6151e6c5d85879b1f6141e6c3385fb9b16895ee6c201dbb9b1d874ee6c231ddb9b16c756e6c571d9b9b1dc746e6c309deb9b0a275ae6c5a05ab9b1d814ae6c2425cb9b170952e6c281d8b9b088742e6c5c1df39b09e15ce6c5efdb39b097f4ce6e1535d39b283d54e6c2eb5939b17ad44e6c588de39b1e2758e6fd6d5a39b16a148e6c7e85c39b596950e6c591d839b159340e6c2e4dfd9b1f935f66c314dbd9b16534f66c2b75dd9b1d935766c5e4d9d9b08534766c294ded9b1e535b66dfffdad9b0cf34b66c31cdcd9b1f735366c262d8d9b0a734366c342df59b1f715d66c23c5b59bc54d4d66c7cd5d59b09915566c251d959b0b954566c7efde59b0a7f5966c55fda59b1d7f4966c2dfdc59b177f5166f4335859b0b474166e4d35f99ba0cd5e66c312db99b0aff4e66c596dd99b0b5b5666c78ed999b16ff4666cab9de99b471d5a66c2ed5a99b1eff4a66c77b5c99b09ff5266c2fb5899b15ff4266c77fdf19b1e6d5c66c2ffdb19b167f4c66c23a5d19b80e15466c79fd919b08a34466c7ed5e19b08755866c24f419a9d0cd8b22a43361a62e0cd853c82a1b419b0bad6066c5eb5019b16237fa6e4d357e9b0c4b6fa6c28ad3e9b16eb77a6c596d5e9b1e3b67a6fb5351e9b2ae77ba6d1c756e9b1f7f6ba6c29c52e9b1ded73a6c23fd4e9b08b963a6c2fb50e9b0cff7da6c20e5769b1e6d6da6c31fd369b08e975a6e0385569b0c3965a6c228d169b6f6579a6c258d669b1d7b69a6c252d3319934d8fcab8d363f96a34d8f6db0d363fb6834d84bdbf5361662bd4d8ed6b753614469d4d8f4182f33da9b0bad56a6c5eb59a9b0c6b46a6c596dea9b1e3b5aa6d1c75aa9b1ded4aa6c2fa5ca9b0bed52a6cbd6410fdc54df3ca99c630a9b1f8d7ca6ca0f43c4db94d8fffb6537a29a994def26ba536104ea94d848bb2536117e894d869fbc53616aeb14dff26a2e33a29b1fff48a6c781dc29b08b750a6c2add829b1f1740a6d08d5fc9b178d5f26ca0f57f19de4d8fffa7936507aee4dfdc6ab937349ace4d8ffda39362b0ef64d8fc3ad936158ed64d84e3a59363f8ee64d8603a99362c4ec64d8583a19363f1afa4d9274ae9372aaada4d8fd08291b349b1fff7526f6135549b163f6526c24fd149b09e77926c579d649b172f6926c7cbd249b0cef7126c7d7d449b1e0f6126c2cfd049b0a577e26c2ddd789b09e16e26e5555389b1fa17626d65a5589b6b196626c247d189b15937a26c7e4d689b0add6a26d8b5d289b1d937226c214d489b099f6226c334d089b08337c26c7cd5709b1e113709761377f1a984d8b0aba136d632a84dc426b2137ab6a0d26c426e2e35e09bb58d5826c795da09b08574826c7a5dc09b1d975026c265d809bf38d064b601363c2eff8dc5c68355b7f1b8f8d6fc6dac653f1ba78d77c6c7e855f1b1f8d67c6c76fd6b518f8dd3c6bde37171ab78d8f0bb5e363ace978d8553b9e363f429554d3c6c355d8f1b089743c6d86ad2aa9fb8d8fffaee363d8edb8d8bf3a6e36147eeb8d8b2baae374cea8b8ce5c6c22d51a318b8dc414b38e3e71b620359c6f4ed5a71b1f3549c6d4ba48831e38d8f22a8e361252c38d8bc6a36d3071b1e457ec6c22d57b1b7a756ec6fb2353b1b8d8d04937b6363c8aad8d8493b36362b1a8d8d8494bd6371052f098dac6c7915ab1b09274ac6f1435cb1b092946da696363eca6052e2c6c5ffd0b1b1fff7cc6dd465731b64656cc6d1a1c3c7d998d8fcaacac3d31b159754c6c5e3418ddc98d8400a263619e2f18d85d6ac637551ad18d8452a4636154ae18d8bc3a863614cec18d8ee7a06363adefe8d8680afa362b2ede8d8ac6a7a362f1aee8d84b7aba3618dece8dd4a4a3a363ce6f68d8ab9ada363b26d68d8429a5a363ea6e68d8be9a9a363fe6c68d8b69a1a36925afa8d95ceaea3610a2da8db27ea6a370412ea8da27e82443551b08016546c33c5151ba50d7946fb235651b09616946c5585251b0c077146df54d451b1f8d6146c5635051b16d37e46c589d791b0d476e46c214d391b15737cb87b2361002ac8d8b22b3236175a8c8dcc46bd2361652b48d8b94b52362e2e948dcb3ab92362b1aa48d8f1bb12363bb2848dfcb8be23616e6b88d8f29b62363d660a18cc46c2005d11b0cf15446e9c35911b16514446c7945e11b09515846c5fc5a11b1ff14846c779dc11b0a175046c249d811b1f8d4046c5635fe1b0d175f86c7d9dbe1b0bad4f86fe5c5de1bc0555786c79cd9e1b08834786c764dee1b160b5b86c7a2dae1bc9494b86c79b5ce1b0ae520f969c375a1ac70dc186a1c37461afb0dd586aec37161adb0da896a6c369756eb0d84c685d5b561b0d576586c56343abd8b0d8b22bcc37261a) (ReplayFast.Prog.seq (ReplayFast.packedGroup 6 0x1f8d650e698762e6ac61d8b5aa18763d6afa1dc758ae8762aceda1dd90ea6876124eea1d8fc6aa8762b1aca1d868ba28763ecef21d85d2a9633643b1645690ec20a5243b17a1710ede9d5443b0d17610ec263582e9821d974ebf0763c8abc1d8bffb7077f7da9c1dec0ebb0762f8eac1d860bb307612ae8c1d8494bd077483ab41d8fc6b50762f1a941d8adfb9077971a171ed20ec5ffd883bdab5420eee8b5f03b0b9f5c0ec5cd504d9d81dcdf6a6076507ae81dc3f6aa077f6dac81d8b9aa20763e6af01da437ac077803ad01dd00ea4076144ee01d848bb89b3403ba901400e700761a0eb4ecc00ec2bc5ffdb1e455ff6e5fb5bfdb09294ff6fb605dfdb30d357f6e54059fdb0cf947f6c2b75efdbd5b55bf6e36d5afdb16895c4065fb61a4ee7ed862ba9fb6132ec7ed8503a27b30fdb08b57db67efb63f32bbedca76b6fb747da9bed8686bafb7445aabed8b9ab2fb62d6a8bed941ebcfb6d632b3edc3a4b4fb63f4293edd3aab8fb7885a1796d1f6c300587db0af141f6fedb5fbdb17355ef6c7cd5bbdb08b54ef6e17b5dbdb0c4156f6c29059bdb168946f6c7a25ebdb1dc75af6c289dabdb16474af6c5ee5cbdb283d52f6c789d8bdb0add5c40617b769daf9edd8f6ae7b61a4ed9ed85aba67b63caee9ed8ecbaa7b618aec9ed84cba27b6172ef1edb10185e5b63db0c0168f6c2bc523db1e4570f6c7e5543db0a9160f6c24a503db9a2d7f76c59057ddb0d516f76c2d453ddb0c897776c2a255ddb1fe76776c245d1ddb1e817b76c2e056ddb1e096b76c2c252ddb1d677376c5d9d4ddb3f5b6376d635d0ddb0bbb7d76c5eed75db1fbb6d76ce17d35db0d197576c312d55db164b6576c252d15db1dcb7976c7e6d65db165b6976c78ed25db09cb7176c2cad45db08916176c5e5505db32c17e76c778579dbf1c16e76c2dc539db471d7676cf01559db0cf96676c5a8519db573d7a76ca0f56b51b4ed8453b53b7345a1f16ca76c5ffdc9db17c75276c305d89db09574276f63b5f1dbfb6d5c76c5cd57459d8ed8bffa63b62f1ae8ede476aa3b6116a171ee476c34359c5988ed8bffbc3b63ffeb0ed851fb43b62c7e90ed8f1fb83b6127ea0ed869fb03b6158e80ed8b63bfdb613cebf6d8af3b7db63e6e9f6d845bbbdb62e5eaf6d8f97b3db611de8f6d8677bddb63ebeb76d846fb5db63ffe976de3b6b9db614aea76ddbd6bd5b38edb164543b6c20a58259fb6d8f22aedb62ffedb6d8fffa6db7955aeb6dc136aadb7a2dacb6d8b1fa2db63c7ef36d849facdb61a7ed36d8af3a4db6116ee36d8f97a8db619dec36d846fa0db614aefd6d84cfaf5b7f2dadd6d941ea75b6167eed6d867cab5b76adacd6de2c6a35b63f42f56db0a892fdb6adb1fff6ab6ee0b52adbe90d72b6c7e854adb091f62b6fd4250adb0add23ee7e5b63c8ab96d8fffb65b62c4a996d8692ba5b6d4d6a96da8fbb25b7971a896d867dbc5b78b1ab16d98098247ba2db1e4548b6c5ffdc2dbde6d50b6c305d82db095740b6c2e7dfcdb09295f36dd13db569de6d8578a79b63c8aee6d84c9ab9b78cdace6d8644a39b61512f66d8ff3ad9b6122ed66d8bb3a59b74362e66db2bda99b7705ae22ce336c79150cdbe26d7d36e69b574db09296d36ff6d5e4d99a6d8f2bba9b6132eaa6d8bcbb29b62d6a8a6ddc16aa8b3e4db1e455936c24a5a4db9a2d4936e76d58b19e26d85aba89b63f3ec26d8b5aa68b304db1e457e36c5ffd78db1fff6e36c5b5538dbc46d7636c200d58db09176636c26fd18db0d3f7a36c2d5d68db09936a36f0e6528db9a2d7236c7ad548dba755044f711b6e89e846d8b22be1b62ffeb86d8fffb61b6c2a2986ddb56ba1b7ff5aa86d8f5fb21b6182e886d84d7bc1b62bdeb06d8aefb41b63e7e906d8f1fb81b7446aa06d8b8fb01b7b16a806d8abcba9d3ff5b1fff5fd6eaeb5bf5b163f4fd6c579ddf5b1f2f57d6c33bd9f5b08df47d6c295def5bda755bd6c7e85af5b091f4bd6c5915cf5b1fff53d6c5ee58f5b157943d6c7ee5f75b0a795dd6c2cfdb75b0ccf4dd6c5e3dd75b0add20bb6aeb63c8acbad8f11a2eb7475af3ad8631aceb614c6d3ad8ff3a4eb63caee3ad8494aaab3475b1e4561d6f76b5075b0baf7ed6c265d7b5b09296356776b62c8a9dad8f22bb6b70b5aadad8512b36b63c4a8dad8494bd6b61a4eb5ad862bb56b71d5a95ad8b0ab96b63d6aa5adbff6b16b62af21756c2d6f06b5f35b804d5cd6ee0b5b35ba9ad4cd6ca0f5d35b812d058b6a6b62c8ac9adcd16a26b63b2ef1ad862bac6b71d5ad1ad8bdca46b62af2e1ad8baba86b615baba74e0d6c7ad5035b8ead7f56e7ab57d5b1e176f56c5f7dc8699eade756bbab7c86aaeaddd8c8787b9d5bbb190eb363ab61aaef6addd8c82e5b6d5b1fff6b56c229d2d5b08b77356c7c5d4d5bc3394d1671ab615e286ad8fffbeab61312baad8633b6ab63e5e9aad84cbbaab7763299b4d556f90d51719caad8600a2ab615e2f2ad8f22acab62ffed2ad8fffa4ab61082e2ad8620a8ab61482c2ad8bb0a0ab63ec2fcad8470af2b62d12dcad8f44a72b62d8eecad8ee3ab2b62f8eccad8613a32b6144ef4ad8b84ad2b6140ed4ad84c9a52b61252e4adb0a8a92b7315ac4ad84a3a12b62d6af8addc16ae2b72c1ad8ad8fd0aa433315b1e457456c5b55515b283d6456c789d115b0cf97856e42b5615b1eb56856ee0b5c15990addd8c8591bc15b16455056c7915815b1eb54056c2b75fe5b7fff5f96ebcb5be5bf5b54f96dd2f5de5b090570666bcb619e2cf2d8b22a3cb62d42f72d8f50adcb6b2d2d72d8478a5cb63ee2e72d8ac9a9cb61726c72d8fc9a1cb611a2fb2d8b98aecb63b26db2d8bc9a6cb610a6eb2d8669aacb62c66cb2d8699a2cb61066f32dce96accb6110ed32da7fea4cb63b5ae32d8ad6a8cb6119ac32dd296a0cb62e0efd2d84f0af4b720aadd2d8b088e4e33a5b16457696c78455a5b71136696e41551a5b796d7a96c5c1d6a5b09856a96d5ff52a5b1f497296c5f342b59a52d8f22b14b63c46852da143be4b6f1c6b92d85ddb64b61296) (ReplayFast.packedGroup 6 0xfc3df594af0f63f42a50cee1ec7915387bf83d761ec264d587b1ed951ee730f62c8a8c3d8bffbd0f62e7eb43d84abb50f63bb2943d8fd0b90f62e3ea43d8bc6b10f7c71a843d8b9abedb3f07bffdd5c1ecba75b07b16454c1ec7915d07b1fff541ec595d907b0857441ec5c5de07b1e97581ec249da07b0c07481ec355dc07b0a57501ec565d807b0993401ec7765f839ffdd8b22aff763c8adfdd8fffa7f762ce2efdd8eecabf77c7bacfddb535a3f761326f7dd851fadf762c7ed7dd849fa5f761a7ee7dd8563a9f762d8ec7dd84f3a1f762bcefbdd8f9baef76116edbdd8b97a6f763e5eebdd8477aaf7619decbdd8fafa2f7611bef3dde5c6acf774a1ad3ddfcb6a4f763e6afb6cf1eee23b547bb0cf161eec791507bb16237eeec5ffd7bbb96dd6eeeedb753bbb0c4d76eec29355bbb1e4d66eec25351bbb17477aeec231d6bbb0ce76aeec5b9d2bbb093772eec2cdd4bbb0b2f62eec75bd0bbb0cdf7ceec2f7d73bb09f16ceec77c533bb092374eec215d53bb092964eef517513bb0d0d78eee8c3563bb1f8d68eefeac523bb0ba570eec20fd43bb08b560eee0c3503bb09a17f6ec76857dbb2c016f6ec764d3dbb0cf3776ec2fcd5dbb1f0b676ec5d551dbb0b557b6ee2d74f3f9b6dde9aeb5b763b9ecf5ccb6ec7915cdbb1e25536ec30958dbb17d9436ec7f65f5bb283d5d6ec2005b5bba0dd4d6eee0b5d5bb1735556ec5ad595bb1eb5456ec27f5e5bb97d5596ee0b75a5bb1701496ec7b1dc5bb1fc7516ec291d85bbf425058360b7619e2fcddd46aaf377006adcddda6ea7377d1baecddec6eab3763adeccdd8eefa33763be2f4ddcfcaa45c369bb0af96a6ec761d29bb0867726ec775d49bb0d2f626ec76bd09bb1e977c6ec7ebd71bb1f8d6a2e76377d1ba98ddd3cab8373d1bb15c7546ec5f9d91bb0ab7446ec2abde1bb16df586ec22fda1bb1657486ee99d5a069e0ddcfc6bedb341bb0d29606ec581d01bb09077faec7c9d7ebb15d76faec34dd3ebb15b777aec5c5d5ebb96756a2e73d763c8a8f5de9aebdd7615f2b75d84c3b5d763b0e975d8bd3b9d7610cea75d84ebb1d763bae875d8697bed763b5ebb5d8f4bb6d7612529b5dea2ebad761a1aab5d8bc6b2d762b1aec2cc5aec2195e6bb08830b3a6cd77936aea74e9aec5ffd26bb955d71aec7b1d46bb15c761aec5f9d06bb0ab77eaec2abd7abb16df6eaec5cfd3abb08bf76aecba755abb165766aec9c8d1abbd45d7aaec34356abb178d6aaeef0b41a3d955d8f22b9576175aa55d8b11b15762ffe855df92ebe57618dab95d8536b65761006995d8601ba5761406a95d8fe3b2576184e895d850bbc5763c2eb15d8edbb4576175e915d8befb85763d7ea15ddf2eb05761a1a815d974ebf97768ba0d56df2ec5915bcbb1e454f2ecba75dcbb0d57572ec24a59cbbd45d472ef6435ecbbab0d5b2ec7e35acbb08b54b2ee0c35ccbb0ba5532ec76fd8cbb1da1432eda84df4bb15935d2ec764db4bb1ed34d2ec2fcdd4bb1675552ec79d594bb0acd452ec79e42fa1f25d8bffac97748bad25d8bc3a4976108ee25d8f33a89763faec25d8be7a097616defc5d84f7af1763bdedc5dd62ea71765d3aec5dc116a317358bb0d0d662ecba7518bb1e457a2ec565d68bb09296a2ee68b528bb8829722ec5cd5c869a45d8400b1176175a845d8bffbe177f73ab85d8694b61761652985d8b94ba1762c0ea85d8483b21763e4e885d8aebbc1761a6eb05d865bb41763d6e905d8adbb81771f3aa05d8b9ab01762d6a805d8f5abfe76507abf9d8f22b7e765d3a9f9d8b8bbbe772ceaaf9d8bdcb3e761252e554c7cecba75ef3b17175bcee68b5af3bf22d4bcefe435cf3b967553cec78dd8f3b08b543cec7e850919fb9d8400aee7619e2db9d8bffa6e777a3aeb9d8f30aae7612c2cb9d8ab0a2e7616c2f39d8ffdace763c0ed39d8ac3a4e763f0ee39d8fa3a8e76138ec39d85e3a0e76104efd9d8b00af6761202dd9d8b78a76779d3aed9dc2ceab676148ecd9dcacea3676c406f59dcbd0ad6763c8ad59d8494bbb632b3b164572cef6ac54b3b0b8d62cec75e42c4d859d845abe676507ab99d8b13b6677133a999d8686ba6763f1aa99df38eb26762f420c06c4cec7915e33b1fa158cedf54da33b0ad348cec5e4dc33b0af350cee7a75833b1e4740cee8c75fd3b0c075f4ec24a5bd3b0cf953cc67a768692ee9db8a4aba77bba271c4e74ec79151d3b17357b4effac56d3b16b56b4ec7ad52d3b0a47734ee8c754d3b0c07634ec24a50d3bda9d7d4ec3435753b6253554676a77953a9a9d8f86baa763f42aa9da5fe9f54b953b0af1454ec5915e53b1e45594ec589da53b0cf9494ec7e85c53b9555514ec2c1d853b1fb9414ec29e5f93bbf1d5e4ec5a1db93b0c874e4ec7575d93bddd1564ec7bf5993b0905464ec78ede93b093b5a4ec34eda93b0b3b4a4ec5cedc93b0c4b524ec592d893b094b424ec2d2df13b1f4b5c4ec332db13b092b4c4ec246dd13b1fdb544ec7bed913b162b444ec7a6de13b16db584ec2f6da13b0aab484ec33edc13b1f5b504ec5d2d813b0b25404effa55fe3b0b850ac46fc762c8adf1d8f22a7c763f72ef1d853cabc762d0ecf1d8643a3c76882af71d8482adc762f0ad71d85c2a5c77292aa624f38ec59154e3b7d53638ee55550e3b0cd37d8ec2b4d763b16d36d8ec764d363b1793758ec214d563b160b658ec5ccd163b16b3798ec55cd663b1f15698ec5c55263b17a5718ec29e4a729a31d8b22b0c761052831d8bd0bf476ac0e6706de8ec2005ba3b0cf14e8ec5ffdda3b821d568ec29459a3b1651468ec7945ea3b09515a8ec201daa3b17274a8ec7e9dca3b0ae7528ec205d8a3b1617428eec475f23b891d5c8ec5cd5b23b16b54c8ecba75d23b1e45548ec249d923b0929721a624765d3af11dcd168249b623b1645688ec3435223ba61d708eff875423b1615608ef1435023b1d7945587f8762acebe1d845ab7877ec3a9e1d8b6abb877445aae1d8b38b38762f428e1dc1c6a30c3ec3b0b675b0eec875ac3b09274b0efb635cc3b))) (ReplayFast.Prog.seq (ReplayFast.packedGroup 3 0xed3d6e9ec55e53a7b6a6b59ae7b4f62ffead3d8fffb34f62e5e8d3d8f57bd4f65d3adc3cda9ec5915aa7b1e454a9ec5ffdca7b1f95529ef30f58a7b1dd9429ec7e85f27b16255c9ec224db27b0a934c9eec8d5d27b171f549ec7ded927b08fb449ec33ede27b0afb589ec5beda27b178d489ec312dc27b164b509ec252d827b0b4b409ec7d2dfc7bfb6d5f1ec24adbc7b159b4f1ec7b6ddc7b1fdb571ec796d9c7b15bb471ec792dec7b0d3b5b1ec296dac7b16ab4b1ec5cd5cc7b1f35531ec5e558c7bdeb505cf618f63c8afa3d8fffae8f7f07ada3d8beca68f7b87aea3d8fecaa8f63db2ca3d8f12a28f6124af23d8612ac8f6147ed23d849fa48f611bee23d85bba88f7729ac23d8b9aa08f7f6da) (ReplayFast.Prog.seq (ReplayFast.packedGroup 2 0xdf3d8477a7cf63ebe863cf79ec59155e7b1e45679ec5ffd1e7b1fff7b9efb4f56e7b2e9d6b9ec7afd2e7b09bf739ec2f1d4e7b17c7639ec205d0e7b0c177d9ec7add767b09b76d9ec26bd367b09ef759ec57bd567b09df659ec577d167b173f799ec7cfd667b1e3f699ec255d267b0929719ec5ee5467b0cc5619ec2b15067bb53d7e9ec59157a7b) (ReplayFast.packedGroup 1 0x2c2f63ffed0bdf69ea42f65d3ae0bdf79ea82f7b87ac0bd8563a02f62d8eff3d84f3afcf63e6e)))))))

private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0

set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check : (ReplayFast.runProg 8 (ReplayFast.evenMask 8) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = neg 8 ||| neg 20 ||| neg 28 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem last (f : Nat → Bool) (h0 : Replay.Claims f s0) :
    Valid f (neg 8 ||| neg 20 ||| neg 28 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84) :=
  ReplayFast.finish_target 8 8 (ReplayFast.good4_fromStore2 (Replay.init h0)) pr check

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem link {p : Path} {w : List Nat} (m : CertH5.Model (assign p)) (sz : CertH5.Sinz.SinzModel p w) (extraU0 : Valid (CertH5.Sinz.extAssign p w) (neg 56)) (extraU1 : Valid (CertH5.Sinz.extAssign p w) (neg 48)) (extraU2 : Valid (CertH5.Sinz.extAssign p w) (pos 38)) (extraU3 : Valid (CertH5.Sinz.extAssign p w) (pos 8)) :
    Replay.Claims (CertH5.Sinz.extAssign p w) s0 :=
  ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pinC 0 0 (by decide))), (sz.lift (by decide) (m.pinC 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [1, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 0 [2, 4] (by decide))), (sz.lift (by decide) (m.upC 0 0 [2, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 0 [4, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 0 [4, 32] (by decide))), (sz.lift (by decide) (m.upC 0 0 [8, 16] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 0 0 [8, 32] (by decide))), (sz.lift (by decide) (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [1, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 4] (by decide))), (sz.lift (by decide) (m.upC 0 1 [1, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 0 1 [1, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [1, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 4] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [2, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [2, 16] (by decide))), (sz.lift (by decide) (m.upC 0 1 [2, 32] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 0 1 [4, 8] (by decide))), (sz.lift (by decide) (m.upC 0 1 [4, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 0 1 [4, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 0 1 [8, 32] (by decide))), (sz.lift (by decide) (m.upC 0 1 [16, 32] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))), (sz.lift (by decide) (m.sepC 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 0 [0, 9, 33] (by decide))), (sz.lift (by decide) (m.upC 1 0 [0, 17, 33] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 3, 17] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 3, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 1 1 [0, 5, 33] (by decide))), (sz.lift (by decide) (m.upC 1 1 [0, 9, 33] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 1 1 [0, 17, 33] (by decide))), ⟨(sz.lift (by decide) (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))), (sz.lift (by decide) (m.sepC 2 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 2 0 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 0 [0, 6, 34] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 0 [0, 10, 34] (by decide))), (sz.lift (by decide) (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 6] (by decide))), (sz.lift (by decide) (m.upC 2 1 [3, 0, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 18] (by decide))), ⟨(sz.lift (by decide) (m.upC 2 1 [3, 0, 34] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 6, 10] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 2 1 [0, 6, 18] (by decide))), (sz.lift (by decide) (m.upC 2 1 [0, 10, 18] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 2 1 [0, 10, 34] (by decide))), ⟨(sz.lift (by decide) (m.sepC 3 (by decide))), (sz.lift (by decide) (m.upC 3 0 [2, 7, 19] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 3 0 [2, 7, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [1, 7, 19] (by decide))), (sz.lift (by decide) (m.upC 3 0 [1, 7, 35] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 3 0 [7, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 0 [7, 19, 35] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 3 1 [2, 11, 35] (by decide))), (sz.lift (by decide) (m.upC 3 1 [1, 11, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))), ⟨(sz.lift (by decide) (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))), (sz.lift (by decide) (m.sepC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 4 0 [5, 0, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 0 [6, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 0 [0, 12, 20] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 4 0 [0, 12, 36] (by decide))), ⟨(sz.lift (by decide) (m.upC 4 1 [5, 0, 12] (by decide))), (sz.lift (by decide) (m.upC 4 1 [6, 0, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 4 1 [0, 12, 20] (by decide))), (sz.lift (by decide) (m.upC 4 1 [0, 12, 36] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 5 (by decide))), ⟨(sz.lift (by decide) (m.upC 5 0 [7, 1, 37] (by decide))), (sz.lift (by decide) (m.upC 5 0 [7, 13, 37] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 5 0 [7, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.upC 5 1 [1, 13, 21] (by decide))), (sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))), ⟨(sz.lift (by decide) (m.sepC 6 (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 14] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 6 0 [7, 2, 22] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 2, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 0 [7, 14, 38] (by decide))), (sz.lift (by decide) (m.upC 6 0 [7, 22, 38] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [2, 14, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 6 1 [2, 14, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 6 1 [2, 22, 38] (by decide))), (sz.lift (by decide) (m.upC 6 1 [14, 22, 38] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))), (sz.lift (by decide) (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 7 (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [6, 5, 3] (by decide))), (sz.lift (by decide) (m.upC 7 0 [6, 5, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 7 0 [6, 3, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 7 0 [3, 15, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))), ⟨(sz.lift (by decide) (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))), (sz.lift (by decide) (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 8 (by decide))), ⟨(sz.lift (by decide) (m.upC 8 0 [9, 12, 0] (by decide))), (sz.lift (by decide) (m.upC 8 0 [10, 12, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 8 0 [12, 0, 40] (by decide))), (sz.lift (by decide) (m.upC 8 1 [9, 12, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 8 1 [10, 12, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 8 1 [12, 0, 24] (by decide))), (sz.lift (by decide) (m.upC 8 1 [12, 0, 40] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 9 (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [11, 1, 41] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 0 [13, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 0 [13, 25, 41] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 9 0 [1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))), (sz.lift (by decide) (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 13, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 9 1 [11, 13, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 1, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 9 1 [11, 1, 41] (by decide))), (sz.lift (by decide) (m.upC 9 1 [11, 25, 41] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))), ⟨(sz.lift (by decide) (m.sepC 10 (by decide))), (sz.lift (by decide) (m.upC 10 0 [11, 14, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 10 0 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 0 [14, 2, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 10 0 [14, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 0 [2, 26, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 14, 26] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 14, 42] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 10 1 [11, 2, 42] (by decide))), (sz.lift (by decide) (m.upC 10 1 [11, 26, 42] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))), (sz.lift (by decide) (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))), ⟨(sz.lift (by decide) (m.sepC 11 (by decide))), (sz.lift (by decide) (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 11 1 [10, 9, 3] (by decide))), ⟨(sz.lift (by decide) (m.upC 11 1 [10, 3, 27] (by decide))), (sz.lift (by decide) (m.upC 11 1 [9, 15, 43] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))), ⟨(sz.lift (by decide) (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))), (sz.lift (by decide) (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))), (sz.lift (by decide) (m.pinC 12 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pinC 12 1 (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 0 [13, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 0 [13, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [14, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [14, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 12 0 [8, 4] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 0 [8, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [8, 44] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 12 0 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 0 [4, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 12 0 [13, 14, 8, 4, 28, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [13, 14] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 8] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [13, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [13, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [14, 8] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [14, 4] (by decide))), (sz.lift (by decide) (m.upC 12 1 [14, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 12 1 [14, 44] (by decide))), (sz.lift (by decide) (m.upC 12 1 [8, 28] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 12 1 [8, 44] (by decide))), ⟨(sz.lift (by decide) (m.upC 12 1 [4, 28] (by decide))), (sz.lift (by decide) (m.upC 12 1 [4, 44] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 12 1 [28, 44] (by decide))), ⟨(sz.lift (by decide) (m.lowC 12 1 [13, 14, 8, 4, 28, 44] (by decide))), (sz.lift (by decide) (m.sepC 13 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 13 0 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 15, 5] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 5] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 9, 29] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 13 1 [12, 9, 45] (by decide))), ⟨(sz.lift (by decide) (m.upC 13 1 [12, 5, 45] (by decide))), (sz.lift (by decide) (m.upC 13 1 [12, 29, 45] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))), (sz.lift (by decide) (m.sepC 14 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 0 [12, 10, 6] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 0 [12, 6, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 14 1 [15, 12, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 10, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 10, 46] (by decide))), (sz.lift (by decide) (m.upC 14 1 [12, 6, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 14 1 [12, 6, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 14 1 [12, 30, 46] (by decide))), (sz.lift (by decide) (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 15 (by decide))), ⟨(sz.lift (by decide) (m.upC 15 0 [14, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 0 [13, 7, 31] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 15 0 [11, 7, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [14, 11, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 15 1 [14, 31, 47] (by decide))), ⟨(sz.lift (by decide) (m.upC 15 1 [13, 11, 31] (by decide))), (sz.lift (by decide) (m.upC 15 1 [13, 31, 47] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 15 1 [11, 31, 47] (by decide))), (sz.lift (by decide) (m.sepC 16 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 0 [17, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 0 [18, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 0 [20, 0, 48] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 16 1 [17, 0, 48] (by decide))), (sz.lift (by decide) (m.upC 16 1 [18, 0, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 16 1 [20, 0, 48] (by decide))), ⟨(sz.lift (by decide) (m.upC 16 1 [24, 0, 48] (by decide))), (sz.lift (by decide) (m.sepC 17 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 25] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 21, 1] (by decide))), (sz.lift (by decide) (m.upC 17 0 [19, 21, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 17 0 [19, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 0 [19, 1, 49] (by decide))), (sz.lift (by decide) (m.upC 17 0 [21, 25, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 17 0 [21, 1, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 17 1 [21, 25, 49] (by decide))), (sz.lift (by decide) (m.upC 17 1 [21, 1, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))), (sz.lift (by decide) (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 26] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 22, 2] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 18 0 [19, 22, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [19, 26, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 18 0 [19, 26, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 18 0 [19, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 0 [22, 26, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 18 0 [22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 18 1 [22, 26, 50] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))), ⟨(sz.lift (by decide) (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))), (sz.lift (by decide) (m.upC 19 0 [18, 17, 27] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 19 0 [18, 27, 3] (by decide))), (sz.lift (by decide) (m.upC 19 0 [17, 27, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))), (sz.lift (by decide) (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 21 (by decide))), ⟨(sz.lift (by decide) (m.upC 21 0 [20, 17, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 21 1 [20, 29, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))), (sz.lift (by decide) (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))), (sz.lift (by decide) (m.sepC 22 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 22 0 [20, 18, 6] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.upC 22 1 [20, 18, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 22 1 [20, 30, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 22 1 [30, 6, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))), (sz.lift (by decide) (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))), (sz.lift (by decide) (m.sepC 23 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 23 0 [22, 31, 7] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 0 [21, 31, 7] (by decide))), (sz.lift (by decide) (m.upC 23 0 [19, 31, 7] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 23 1 [22, 21, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 23 1 [22, 31, 55] (by decide))), (sz.lift (by decide) (m.upC 23 1 [21, 31, 55] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))), (sz.lift (by decide) (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 25 1 [24, 29, 9] (by decide))), (sz.lift (by decide) (m.upC 25 1 [29, 9, 57] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))), ⟨(sz.lift (by decide) (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))), (sz.lift (by decide) (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 26 (by decide))), (sz.lift (by decide) (m.upC 26 1 [24, 30, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 26 1 [24, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.upC 26 1 [30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))), ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))), (sz.lift (by decide) (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))), ⟨(sz.lift (by decide) (m.sepC 27 (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 19] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 27 0 [26, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [26, 31, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 19] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [25, 31, 11] (by decide))), (sz.lift (by decide) (m.upC 27 0 [25, 31, 59] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 0 [31, 19, 59] (by decide))), (sz.lift (by decide) (m.upC 27 0 [31, 11, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 27 1 [26, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [25, 31, 11] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 27 1 [25, 31, 59] (by decide))), (sz.lift (by decide) (m.upC 27 1 [31, 11, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 28 (by decide))), ⟨(sz.lift (by decide) (m.upC 28 0 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 0 [30, 12, 60] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 28 0 [20, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [29, 12, 60] (by decide))), (sz.lift (by decide) (m.upC 28 1 [30, 12, 60] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 28 1 [24, 12, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 28 1 [20, 12, 60] (by decide))), (sz.lift (by decide) (m.sepC 29 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 29 0 [31, 25, 13] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 25, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 0 [31, 21, 61] (by decide))), (sz.lift (by decide) (m.upC 29 0 [31, 13, 61] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 21] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 25, 13] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 29 1 [31, 25, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 29 1 [31, 21, 13] (by decide))), (sz.lift (by decide) (m.upC 29 1 [31, 21, 61] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 29 1 [31, 13, 61] (by decide))), (sz.lift (by decide) (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 30 (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 26, 22] (by decide))), (sz.lift (by decide) (m.upC 30 0 [31, 26, 62] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 0 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 26, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 30 1 [31, 26, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 22, 14] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 30 1 [31, 22, 62] (by decide))), (sz.lift (by decide) (m.upC 30 1 [31, 14, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))), ⟨(sz.lift (by decide) (m.pinC 31 0 (by decide))), (sz.lift (by decide) (m.pinC 31 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 0 [30, 29] (by decide))), (sz.lift (by decide) (m.upC 31 0 [30, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [30, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [29, 27] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 31 0 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 0 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 0 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 0 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 0 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [30, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [30, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [30, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [30, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [29, 27] (by decide))), (sz.lift (by decide) (m.upC 31 1 [29, 23] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 31 1 [29, 15] (by decide))), (sz.lift (by decide) (m.upC 31 1 [27, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 31 1 [27, 15] (by decide))), ⟨(sz.lift (by decide) (m.upC 31 1 [27, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [23, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 31 1 [23, 63] (by decide))), (sz.lift (by decide) (m.upC 31 1 [15, 63] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))), ⟨(sz.lift (by decide) (m.sepC 32 (by decide))), (sz.lift (by decide) (m.upC 32 0 [33, 48, 0] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 32 0 [34, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 0 [36, 48, 0] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 32 0 [40, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [33, 48, 0] (by decide))), (sz.lift (by decide) (m.upC 32 1 [34, 48, 0] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 32 1 [36, 48, 0] (by decide))), ⟨(sz.lift (by decide) (m.upC 32 1 [40, 48, 0] (by decide))), (sz.lift (by decide) (m.sepC 33 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 0 [35, 37, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [35, 37, 1] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 33 0 [37, 41, 49] (by decide))), (sz.lift (by decide) (m.upC 33 0 [37, 41, 1] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 33 0 [37, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))), (sz.lift (by decide) (m.upC 33 1 [35, 41, 49] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 33 1 [35, 41, 1] (by decide))), ⟨(sz.lift (by decide) (m.upC 33 1 [35, 49, 1] (by decide))), (sz.lift (by decide) (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))), ⟨(sz.lift (by decide) (m.sepC 34 (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 42] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 34 0 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 38, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [35, 42, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [35, 50, 2] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 34 0 [38, 42, 2] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 0 [38, 50, 2] (by decide))), (sz.lift (by decide) (m.upC 34 0 [42, 50, 2] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 42] (by decide))), ⟨(sz.lift (by decide) (m.upC 34 1 [35, 38, 50] (by decide))), (sz.lift (by decide) (m.upC 34 1 [35, 38, 2] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 34 1 [35, 42, 50] (by decide))), (sz.lift (by decide) (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))), ⟨(sz.lift (by decide) (m.sepC 35 (by decide))), (sz.lift (by decide) (m.upC 35 0 [34, 33, 43] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 35 1 [34, 33, 51] (by decide))), (sz.lift (by decide) (m.upC 35 1 [34, 33, 3] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 35 1 [34, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))), ⟨(sz.lift (by decide) (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))), (sz.lift (by decide) (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))), ⟨(sz.lift (by decide) (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))), (sz.lift (by decide) (m.sepC 37 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 37 0 [36, 33, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [36, 33, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 37 0 [39, 33, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 37 0 [39, 45, 53] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 45, 53] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 37 0 [33, 45, 5] (by decide))), (sz.lift (by decide) (m.upC 37 0 [33, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))), ⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))), (sz.lift (by decide) (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))), ⟨(sz.lift (by decide) (m.sepC 38 (by decide))), (sz.lift (by decide) (m.upC 38 0 [36, 34, 54] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 38 0 [36, 46, 54] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))), (sz.lift (by decide) (m.upC 38 1 [39, 46, 54] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 38 1 [34, 46, 54] (by decide))), (sz.lift (by decide) (m.upC 38 1 [34, 46, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 38 1 [34, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))), (sz.lift (by decide) (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))), ⟨(sz.lift (by decide) (m.sepC 39 (by decide))), (sz.lift (by decide) (m.upC 39 0 [38, 37, 7] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 39 0 [37, 35, 7] (by decide))), (sz.lift (by decide) (m.upC 39 1 [38, 35, 47] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 39 1 [38, 35, 55] (by decide))), ⟨(sz.lift (by decide) (m.upC 39 1 [38, 47, 55] (by decide))), (sz.lift (by decide) (m.upC 39 1 [35, 47, 55] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))), ⟨(sz.lift (by decide) (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))), (sz.lift (by decide) (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))), ⟨(sz.lift (by decide) (m.sepC 41 (by decide))), (sz.lift (by decide) (m.upC 41 0 [40, 43, 45] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 41 0 [40, 43, 33] (by decide))), (sz.lift (by decide) (m.upC 41 0 [43, 45, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 41 0 [33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.upC 41 1 [45, 33, 57] (by decide))), (sz.lift (by decide) (m.upC 41 1 [45, 33, 9] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 41 1 [45, 57, 9] (by decide))), ⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))), (sz.lift (by decide) (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 42 (by decide))), ⟨(sz.lift (by decide) (m.upC 42 0 [43, 46, 10] (by decide))), (sz.lift (by decide) (m.upC 42 0 [43, 34, 58] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 42 0 [34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.upC 42 1 [43, 46, 58] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 42 1 [46, 34, 58] (by decide))), (sz.lift (by decide) (m.upC 42 1 [46, 34, 10] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 42 1 [46, 58, 10] (by decide))), ⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))), (sz.lift (by decide) (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))), (sz.lift (by decide) (m.sepC 43 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 0 [42, 41, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [42, 35, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 43 0 [42, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 0 [41, 35, 59] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 43 0 [41, 35, 11] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [42, 41, 35] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 47, 35] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [41, 47, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [41, 59, 11] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 59] (by decide))), ⟨(sz.lift (by decide) (m.upC 43 1 [47, 35, 11] (by decide))), (sz.lift (by decide) (m.upC 43 1 [47, 59, 11] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 43 1 [35, 59, 11] (by decide))), (sz.lift (by decide) (m.sepC 44 (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 0 [45, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 0 [46, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 0 [40, 60, 12] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 44 0 [36, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [45, 60, 12] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 44 1 [46, 60, 12] (by decide))), ⟨(sz.lift (by decide) (m.upC 44 1 [40, 60, 12] (by decide))), (sz.lift (by decide) (m.upC 44 1 [36, 60, 12] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.sepC 45 (by decide))), (sz.lift (by decide) (m.upC 45 0 [41, 37, 61] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 45 0 [41, 37, 13] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 0 [37, 61, 13] (by decide))), (sz.lift (by decide) (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 45 1 [47, 41, 13] (by decide))), (sz.lift (by decide) (m.upC 45 1 [47, 61, 13] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))), ⟨(sz.lift (by decide) (m.sepC 46 (by decide))), (sz.lift (by decide) (m.upC 46 0 [42, 38, 62] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 46 0 [42, 38, 14] (by decide))), (sz.lift (by decide) (m.upC 46 0 [38, 62, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [47, 42, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 42, 14] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 46 1 [47, 38, 62] (by decide))), (sz.lift (by decide) (m.upC 46 1 [47, 38, 14] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 46 1 [47, 62, 14] (by decide))), ⟨(sz.lift (by decide) (m.upC 46 1 [38, 62, 14] (by decide))), (sz.lift (by decide) (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))), (sz.lift (by decide) (m.upC 47 1 [46, 45, 39] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))), ⟨(sz.lift (by decide) (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))), (sz.lift (by decide) (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pinC 48 0 (by decide))), ⟨(sz.lift (by decide) (m.pinC 48 1 (by decide))), (sz.lift (by decide) (m.upC 48 0 [49, 50] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 48 0 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 0 [56, 32] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 0 [56, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 0 [32, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [49, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [49, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [49, 56] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [49, 16] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [50, 52] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 56] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 48 1 [50, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [50, 16] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 48 1 [52, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [52, 32] (by decide))), (sz.lift (by decide) (m.upC 48 1 [52, 16] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 48 1 [56, 32] (by decide))), ⟨(sz.lift (by decide) (m.upC 48 1 [56, 16] (by decide))), (sz.lift (by decide) (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.sepC 49 (by decide))), ⟨(sz.lift (by decide) (m.upC 49 0 [48, 53, 17] (by decide))), (sz.lift (by decide) (m.upC 49 0 [48, 57, 33] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 49 0 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 53] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 51, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 51, 33] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 57] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 53, 33] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 49 1 [48, 53, 17] (by decide))), ⟨(sz.lift (by decide) (m.upC 49 1 [48, 57, 33] (by decide))), (sz.lift (by decide) (m.upC 49 1 [48, 57, 17] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 49 1 [48, 33, 17] (by decide))), (sz.lift (by decide) (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 50 (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 54, 58] (by decide))), (sz.lift (by decide) (m.upC 50 0 [48, 54, 18] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 0 [48, 58, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 0 [48, 34, 18] (by decide))), (sz.lift (by decide) (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 54] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 58] (by decide))), (sz.lift (by decide) (m.upC 50 1 [51, 48, 34] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 50 1 [51, 48, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 54, 58] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 34] (by decide))), ⟨(sz.lift (by decide) (m.upC 50 1 [48, 54, 18] (by decide))), (sz.lift (by decide) (m.upC 50 1 [48, 58, 34] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 50 1 [48, 58, 18] (by decide))), ⟨(sz.lift (by decide) (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))), (sz.lift (by decide) (m.upC 51 1 [50, 55, 59] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [50, 55, 35] (by decide))), ⟨(sz.lift (by decide) (m.upC 51 1 [50, 59, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 55, 59] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 51 1 [49, 55, 35] (by decide))), (sz.lift (by decide) (m.upC 51 1 [49, 59, 35] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 51 1 [55, 59, 35] (by decide))), ⟨(sz.lift (by decide) (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))), (sz.lift (by decide) (m.sepC 52 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 52 0 [53, 48, 60] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 0 [54, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 0 [48, 60, 36] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 52 0 [48, 60, 20] (by decide))), ⟨(sz.lift (by decide) (m.upC 52 1 [53, 48, 60] (by decide))), (sz.lift (by decide) (m.upC 52 1 [54, 48, 60] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 52 1 [48, 60, 36] (by decide))), (sz.lift (by decide) (m.upC 52 1 [48, 60, 20] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 53 (by decide))), ⟨(sz.lift (by decide) (m.upC 53 0 [49, 61, 37] (by decide))), (sz.lift (by decide) (m.upC 53 0 [49, 37, 21] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 53 0 [61, 37, 21] (by decide))), (sz.lift (by decide) (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 61] (by decide))), ⟨(sz.lift (by decide) (m.upC 53 1 [55, 49, 21] (by decide))), (sz.lift (by decide) (m.upC 53 1 [55, 61, 21] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))), (sz.lift (by decide) (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 54 (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [50, 62, 38] (by decide))), (sz.lift (by decide) (m.upC 54 0 [50, 62, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 0 [50, 38, 22] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 0 [62, 38, 22] (by decide))), (sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 62] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 54 1 [55, 50, 38] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 50, 22] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [55, 62, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [55, 38, 22] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 54 1 [50, 62, 38] (by decide))), ⟨(sz.lift (by decide) (m.upC 54 1 [50, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 54 1 [62, 38, 22] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))), ⟨(sz.lift (by decide) (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 51] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 55 1 [54, 53, 39] (by decide))), (sz.lift (by decide) (m.upC 55 1 [54, 53, 23] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 39] (by decide))), ⟨(sz.lift (by decide) (m.upC 55 1 [54, 51, 23] (by decide))), (sz.lift (by decide) (m.upC 55 1 [53, 51, 39] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 55 1 [51, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))), ⟨(sz.lift (by decide) (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))), (sz.lift (by decide) (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 56 (by decide))), (sz.lift (by decide) (m.upC 56 0 [57, 60, 48] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 56 0 [60, 48, 40] (by decide))), ⟨(sz.lift (by decide) (m.upC 56 1 [57, 60, 48] (by decide))), (sz.lift (by decide) (m.upC 56 1 [58, 60, 48] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 56 1 [60, 48, 40] (by decide))), (sz.lift (by decide) (m.upC 56 1 [60, 48, 24] (by decide)))⟩, ⟨(sz.lift (by decide) (m.sepC 57 (by decide))), ⟨(sz.lift (by decide) (m.upC 57 0 [59, 61, 49] (by decide))), (sz.lift (by decide) (m.upC 57 0 [59, 61, 25] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 57 0 [59, 49, 41] (by decide))), (sz.lift (by decide) (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 49] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 61, 41] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 61, 25] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [59, 49, 25] (by decide))), (sz.lift (by decide) (m.upC 57 1 [59, 41, 25] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 41] (by decide))), ⟨(sz.lift (by decide) (m.upC 57 1 [61, 49, 25] (by decide))), (sz.lift (by decide) (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.sepC 58 (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 62, 42] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 0 [59, 62, 26] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 0 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [59, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 58 0 [62, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 0 [50, 42, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 50] (by decide))), ⟨(sz.lift (by decide) (m.upC 58 1 [59, 62, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 62, 26] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 58 1 [59, 50, 42] (by decide))), (sz.lift (by decide) (m.upC 58 1 [59, 50, 26] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 58 1 [59, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))), (sz.lift (by decide) (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))), ⟨(sz.lift (by decide) (m.sepC 59 (by decide))), (sz.lift (by decide) (m.upC 59 0 [58, 57, 27] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 59 1 [58, 57, 51] (by decide))), ⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))), (sz.lift (by decide) (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide)))⟩, ⟨(sz.lift (by decide) (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))), ⟨(sz.lift (by decide) (m.pinC 60 0 (by decide))), (sz.lift (by decide) (m.pinC 60 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 0 [61, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [56, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 0 [56, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 0 [52, 44] (by decide))), (sz.lift (by decide) (m.upC 60 0 [52, 28] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.lowC 60 0 [61, 62, 56, 52, 44, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 62] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [61, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [61, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [61, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 60 1 [62, 56] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [62, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [62, 44] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [62, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [56, 52] (by decide))), (sz.lift (by decide) (m.upC 60 1 [56, 44] (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.upC 60 1 [56, 28] (by decide))), (sz.lift (by decide) (m.upC 60 1 [52, 44] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 60 1 [52, 28] (by decide))), ⟨(sz.lift (by decide) (m.upC 60 1 [44, 28] (by decide))), (sz.lift (by decide) (m.lowC 60 1 [61, 62, 56, 52, 44, 28] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 61 (by decide))), ⟨(sz.lift (by decide) (m.upC 61 0 [60, 57, 45] (by decide))), (sz.lift (by decide) (m.upC 61 0 [60, 53, 45] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 53] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 57, 45] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 61 1 [60, 57, 29] (by decide))), (sz.lift (by decide) (m.upC 61 1 [60, 53, 45] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 61 1 [60, 53, 29] (by decide))), ⟨(sz.lift (by decide) (m.upC 61 1 [60, 45, 29] (by decide))), (sz.lift (by decide) (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.sepC 62 (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 0 [60, 58, 46] (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 46] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 0 [60, 54, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 54] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 58, 46] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 62 1 [60, 58, 30] (by decide))), ⟨(sz.lift (by decide) (m.upC 62 1 [60, 54, 46] (by decide))), (sz.lift (by decide) (m.upC 62 1 [60, 54, 30] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 62 1 [60, 46, 30] (by decide))), (sz.lift (by decide) (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 0 [62, 59, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 0 [61, 59, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [62, 55, 31] (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.upC 63 1 [62, 47, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [61, 55, 31] (by decide)))⟩, ⟨(sz.lift (by decide) (m.upC 63 1 [61, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.upC 63 1 [59, 55, 31] (by decide))), (sz.lift (by decide) (m.upC 63 1 [59, 47, 31] (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.upC 63 1 [55, 47, 31] (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 0 (by decide))), (sz.lift (by decide) (m.conC 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 0 0 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 1 (by decide))), (sz.lift (by decide) (m.bitC 0 0 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.conC 2 (by decide))), (sz.lift (by decide) (m.bitC 0 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 0 4 (by decide))), (sz.lift (by decide) (m.conC 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 1 0 0 (by decide))), (sz.lift (by decide) (m.bitC 1 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 2 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 2 0 1 (by decide))), (sz.lift (by decide) (m.bitC 6 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 6 0 1 (by decide))), (sz.lift (by decide) (m.bitC 7 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 7 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 7 0 2 (by decide))), (sz.lift (by decide) (m.bitC 9 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 9 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 0 1 (by decide))), (sz.lift (by decide) (m.bitC 11 0 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 11 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 0 0 (by decide))), (sz.lift (by decide) (m.bitC 12 0 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 12 0 2 (by decide))), (sz.lift (by decide) (m.bitC 12 0 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 0 0 (by decide))), (sz.lift (by decide) (m.bitC 13 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 14 0 0 (by decide))), (sz.lift (by decide) (m.bitC 14 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 17 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 17 0 1 (by decide))), (sz.lift (by decide) (m.bitC 18 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 18 0 1 (by decide))), (sz.lift (by decide) (m.bitC 19 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 19 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 19 0 2 (by decide))), (sz.lift (by decide) (m.bitC 19 0 4 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 0 2 (by decide))), (sz.lift (by decide) (m.bitC 20 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 0 1 (by decide))), (sz.lift (by decide) (m.bitC 21 0 4 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 22 0 0 (by decide))), (sz.lift (by decide) (m.bitC 22 0 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 24 0 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 33 0 1 (by decide))), (sz.lift (by decide) (m.bitC 35 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 35 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 0 2 (by decide))), (sz.lift (by decide) (m.bitC 35 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 0 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 36 0 0 (by decide))), (sz.lift (by decide) (m.bitC 36 0 2 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 36 0 3 (by decide))), (sz.lift (by decide) (m.bitC 37 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 37 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 37 0 4 (by decide))), (sz.lift (by decide) (m.bitC 38 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 0 0 (by decide))), (sz.lift (by decide) (m.bitC 40 0 3 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 41 0 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 41 0 1 (by decide))), (sz.lift (by decide) (m.bitC 42 0 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 42 0 1 (by decide))), (sz.lift (by decide) (m.bitC 45 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 45 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 0 0 (by decide))), (sz.lift (by decide) (m.bitC 48 0 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 0 2 (by decide))), (sz.lift (by decide) (m.bitC 48 0 4 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 49 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 50 0 0 (by decide))), (sz.lift (by decide) (m.bitC 53 0 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 53 0 1 (by decide))), (sz.lift (by decide) (m.bitC 54 0 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 54 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 57 0 0 (by decide))), (sz.lift (by decide) (m.bitC 60 0 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 60 0 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 0 4 (by decide))), (sz.lift (by decide) (m.bitC 61 0 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 61 0 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 0 0 (by decide))), (sz.lift (by decide) (m.bitC 62 0 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 0 1 0 (by decide))), (sz.lift (by decide) (m.conC 6 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 0 1 1 (by decide))), ⟨(sz.lift (by decide) (m.conC 7 (by decide))), (sz.lift (by decide) (m.bitC 0 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.conC 8 (by decide))), (sz.lift (by decide) (m.bitC 0 1 3 (by decide)))⟩, ⟨(sz.lift (by decide) (m.conC 9 (by decide))), ⟨(sz.lift (by decide) (m.bitC 0 1 4 (by decide))), (sz.lift (by decide) (m.conC 10 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 1 1 1 (by decide))), (sz.lift (by decide) (m.bitC 3 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 3 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 3 1 3 (by decide))), (sz.lift (by decide) (m.bitC 5 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 5 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 5 1 2 (by decide))), (sz.lift (by decide) (m.bitC 6 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 6 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 6 1 2 (by decide))), (sz.lift (by decide) (m.bitC 9 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 9 1 1 (by decide))), (sz.lift (by decide) (m.bitC 9 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 10 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 10 1 1 (by decide))), (sz.lift (by decide) (m.bitC 10 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 11 1 0 (by decide))), (sz.lift (by decide) (m.bitC 11 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 11 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 11 1 3 (by decide))), (sz.lift (by decide) (m.bitC 11 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 12 1 0 (by decide))), (sz.lift (by decide) (m.bitC 12 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 12 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 12 1 4 (by decide))), (sz.lift (by decide) (m.bitC 13 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 13 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 13 1 2 (by decide))), (sz.lift (by decide) (m.bitC 14 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 14 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 14 1 2 (by decide))), (sz.lift (by decide) (m.bitC 17 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 17 1 1 (by decide))), (sz.lift (by decide) (m.bitC 18 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 18 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 18 1 2 (by decide))), (sz.lift (by decide) (m.bitC 20 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 20 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 20 1 3 (by decide))), (sz.lift (by decide) (m.bitC 21 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 21 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 21 1 2 (by decide))), (sz.lift (by decide) (m.bitC 22 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 22 1 1 (by decide))), (sz.lift (by decide) (m.bitC 22 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 22 1 4 (by decide))), ⟨(sz.lift (by decide) (m.bitC 24 1 0 (by decide))), (sz.lift (by decide) (m.bitC 24 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 24 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 25 1 0 (by decide))), (sz.lift (by decide) (m.bitC 25 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 25 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 26 1 0 (by decide))), (sz.lift (by decide) (m.bitC 26 1 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 26 1 2 (by decide))), (sz.lift (by decide) (m.bitC 29 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 30 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 30 1 1 (by decide))), (sz.lift (by decide) (m.bitC 30 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 31 1 0 (by decide))), (sz.lift (by decide) (m.bitC 31 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 31 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 31 1 3 (by decide))), (sz.lift (by decide) (m.bitC 31 1 4 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 33 1 0 (by decide))), (sz.lift (by decide) (m.bitC 33 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 33 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 34 1 0 (by decide))), (sz.lift (by decide) (m.bitC 34 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 34 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 0 (by decide))), (sz.lift (by decide) (m.bitC 35 1 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 35 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 35 1 3 (by decide))), (sz.lift (by decide) (m.bitC 36 1 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 36 1 1 (by decide))), (sz.lift (by decide) (m.bitC 36 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 36 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 0 (by decide))), (sz.lift (by decide) (m.bitC 38 1 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 38 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 38 1 4 (by decide))), (sz.lift (by decide) (m.bitC 39 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 40 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 40 1 2 (by decide))), (sz.lift (by decide) (m.bitC 40 1 3 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 41 1 0 (by decide))), (sz.lift (by decide) (m.bitC 41 1 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 41 1 2 (by decide))), ⟨(sz.lift (by decide) (m.bitC 42 1 1 (by decide))), (sz.lift (by decide) (m.bitC 45 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 45 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 45 1 2 (by decide))), (sz.lift (by decide) (m.bitC 46 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 46 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 46 1 2 (by decide))), (sz.lift (by decide) (m.bitC 47 1 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 47 1 1 (by decide))), (sz.lift (by decide) (m.bitC 47 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 47 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 47 1 4 (by decide))), (sz.lift (by decide) (m.bitC 48 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 48 1 1 (by decide))), (sz.lift (by decide) (m.bitC 48 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 48 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 48 1 4 (by decide))), (sz.lift (by decide) (m.bitC 49 1 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 50 1 0 (by decide))), (sz.lift (by decide) (m.bitC 51 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 53 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 53 1 1 (by decide))), (sz.lift (by decide) (m.bitC 53 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 54 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 54 1 1 (by decide))), (sz.lift (by decide) (m.bitC 54 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 55 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 55 1 1 (by decide))), (sz.lift (by decide) (m.bitC 55 1 2 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.bitC 55 1 3 (by decide))), (sz.lift (by decide) (m.bitC 57 1 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 58 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 58 1 1 (by decide))), (sz.lift (by decide) (m.bitC 58 1 2 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 59 1 0 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 1 (by decide))), (sz.lift (by decide) (m.bitC 59 1 2 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 59 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 59 1 4 (by decide))), (sz.lift (by decide) (m.bitC 60 1 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.bitC 60 1 1 (by decide))), (sz.lift (by decide) (m.bitC 60 1 2 (by decide)))⟩, ⟨(sz.lift (by decide) (m.bitC 60 1 3 (by decide))), ⟨(sz.lift (by decide) (m.bitC 60 1 4 (by decide))), (sz.lift (by decide) (m.bitC 61 1 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.bitC 61 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 61 1 2 (by decide))), (sz.lift (by decide) (m.bitC 62 1 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.bitC 62 1 1 (by decide))), ⟨(sz.lift (by decide) (m.bitC 62 1 2 (by decide))), (sz.lift (by decide) (m.pairC 4 0 8 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 8 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 11 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 16 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 16 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 16 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 22 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 22 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 25 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 32 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 35 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 4 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 4 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 4 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 4 0 56 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 4 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 4 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 4 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 4 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 4 1 59 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 11 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 11 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 16 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 16 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 16 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 21 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 21 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 22 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 26 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 28 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 28 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 28 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 32 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 35 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 41 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 8 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 8 0 52 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 52 1 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 8 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 8 1 55 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 0 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 8 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 1 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 8 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 8 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 8 1 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 16 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 16 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 21 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 25 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 26 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 32 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 41 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 11 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 11 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 11 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 11 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 11 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 21 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 21 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 22 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 22 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 25 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 26 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 28 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 32 0 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 16 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 44 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 16 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 16 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 16 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 16 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 16 1 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 16 1 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 16 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 16 1 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 22 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 28 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 28 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 32 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 21 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 52 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 21 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 21 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 21 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 21 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 25 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 26 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 28 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 28 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 32 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 32 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 35 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 41 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 22 0 47 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 22 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 22 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 22 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 22 0 56 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 22 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 26 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 28 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 25 0 32 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 25 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 52 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 25 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 25 0 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 25 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 25 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 28 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 28 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 32 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 44 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 26 0 44 1 (by decide))), (sz.lift (by decide) (m.pairC 26 0 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 26 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 26 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 26 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 26 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 32 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 32 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 32 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 32 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 35 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 0 38 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 38 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 41 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 44 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 44 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 28 1 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 28 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 52 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 52 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 28 1 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 28 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 28 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 28 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 28 0 59 0 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 28 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 35 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 35 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 0 38 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 38 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 41 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 44 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 44 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 44 1 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 32 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 47 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 32 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 32 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 32 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 32 0 56 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 32 1 56 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 32 1 56 1 (by decide))), (sz.lift (by decide) (m.pairC 32 0 59 0 (by decide)))⟩⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 32 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 38 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 35 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 35 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 35 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 35 0 56 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 35 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 35 0 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 41 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 44 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 44 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 38 0 47 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 52 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 52 1 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 38 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 38 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 38 0 56 1 (by decide)))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 38 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 44 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 44 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 47 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 52 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 41 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 41 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 41 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 41 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 47 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 44 1 47 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 52 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 52 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 52 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 52 1 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 44 0 55 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 55 0 (by decide))), (sz.lift (by decide) (m.pairC 44 0 56 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 44 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 44 1 56 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 56 1 (by decide)))⟩⟩⟩⟩⟩⟩, ⟨⟨⟨⟨⟨(sz.lift (by decide) (m.pairC 44 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 44 1 59 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 52 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 47 0 52 1 (by decide))), (sz.lift (by decide) (m.pairC 47 0 55 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 47 0 56 0 (by decide))), (sz.lift (by decide) (m.pairC 47 0 56 1 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 47 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 0 55 0 (by decide))), (sz.lift (by decide) (m.pairC 52 1 55 0 (by decide)))⟩⟩⟩⟩, ⟨⟨⟨(sz.lift (by decide) (m.pairC 52 0 56 1 (by decide))), (sz.lift (by decide) (m.pairC 52 1 56 0 (by decide)))⟩, ⟨(sz.lift (by decide) (m.pairC 52 0 59 0 (by decide))), ⟨(sz.lift (by decide) (m.pairC 52 1 59 0 (by decide))), (sz.lift (by decide) (m.pairC 55 0 56 0 (by decide)))⟩⟩⟩, ⟨⟨(sz.lift (by decide) (m.pairC 55 0 56 1 (by decide))), ⟨(sz.lift (by decide) (m.pairC 55 0 59 0 (by decide))), (sz.lift (by decide) (m.pairC 56 0 59 0 (by decide)))⟩⟩, ⟨(sz.lift (by decide) (m.pairC 56 1 59 0 (by decide))), ⟨(sz.holeEC 1 (by decide)), (sz.holeEC 2 (by decide))⟩⟩⟩⟩⟩, ⟨⟨⟨⟨(sz.holeEC 6 (by decide)), (sz.holeEC 8 (by decide))⟩, ⟨(sz.holeEC 11 (by decide)), ⟨(sz.holeEC 13 (by decide)), (sz.holeEC 14 (by decide))⟩⟩⟩, ⟨⟨(sz.scStep1C 1 (by decide)), ⟨(sz.scIncC 2 1 (by decide)), (sz.scPropC 3 1 (by decide))⟩⟩, ⟨(sz.scPropC 4 1 (by decide)), ⟨(sz.scPropC 5 1 (by decide)), (sz.scIncC 6 2 (by decide))⟩⟩⟩⟩, ⟨⟨⟨(sz.scPropC 7 2 (by decide)), (sz.scIncC 8 3 (by decide))⟩, ⟨(sz.scPropC 9 3 (by decide)), ⟨(sz.scPropC 10 3 (by decide)), (sz.scIncC 11 4 (by decide))⟩⟩⟩, ⟨⟨(sz.scPropC 12 4 (by decide)), ⟨(sz.scPropC 13 4 (by decide)), (sz.scCapC 13 (by decide))⟩⟩, ⟨(sz.scCapC 14 (by decide)), ⟨extraU0, extraU1⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 65536 in
private theorem block (f : Nat → Bool) (h : Valid f (neg 8 ||| neg 20 ||| neg 28 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84)) (b8 : f 8 = true) (b20 : f 20 = true) (b28 : f 28 = true) (b38 : f 38 = true) (b43 : f 43 = true) (b52 : f 52 = false) (b84 : f 84 = false) : False := by
  obtain ⟨k, tk, ek⟩ := h
  have hk : k ∈ [17, 41, 57, 77, 87, 104, 168] := by
    by_contra hno
    have : (neg 8 ||| neg 20 ||| neg 28 ||| neg 38 ||| neg 43 ||| pos 52 ||| pos 84).testBit k = false := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hno
      change ((2 ^ 17 : Nat) ||| 2 ^ 41 ||| 2 ^ 57 ||| 2 ^ 77 ||| 2 ^ 87 ||| 2 ^ 104 ||| 2 ^ 168).testBit k = false
      have h17 : (2 ^ 17 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h41 : (2 ^ 41 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h57 : (2 ^ 57 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h77 : (2 ^ 77 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h87 : (2 ^ 87 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h104 : (2 ^ 104 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      have h168 : (2 ^ 168 : Nat).testBit k = false := Nat.testBit_two_pow_of_ne (by omega)
      rw [Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, Nat.testBit_or, h17, h41, h57, h77, h87, h104, h168]
      rfl
    rw [this] at tk; contradiction
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [show 17/2=8 by decide, show 17%2=1 by decide] at ek; simp [b8] at ek
  · rw [show 41/2=20 by decide, show 41%2=1 by decide] at ek; simp [b20] at ek
  · rw [show 57/2=28 by decide, show 57%2=1 by decide] at ek; simp [b28] at ek
  · rw [show 77/2=38 by decide, show 77%2=1 by decide] at ek; simp [b38] at ek
  · rw [show 87/2=43 by decide, show 87%2=1 by decide] at ek; simp [b43] at ek
  · rw [show 104/2=52 by decide, show 104%2=0 by decide] at ek; simp [b52] at ek
  · rw [show 168/2=84 by decide, show 168%2=0 by decide] at ek; simp [b84] at ek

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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have result := C5Leaf.last (CertH5.Sinz.extAssign p w) (C5Leaf.link m sz extraU0 extraU1 extraU2 extraU3)
  have b8 : CertH5.Sinz.extAssign p w 8 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (8 : Nat) = CertH5.slot 7 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (7, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 7 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b20 : CertH5.Sinz.extAssign p w 20 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (20 : Nat) = CertH5.slot 19 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (19, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 19 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b28 : CertH5.Sinz.extAssign p w 28 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (28 : Nat) = CertH5.slot 27 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (27, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 27 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b38 : CertH5.Sinz.extAssign p w 38 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (38 : Nat) = CertH5.slot 37 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (37, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 37 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b43 : CertH5.Sinz.extAssign p w 43 = true := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (43 : Nat) = CertH5.slot 42 0 by decide, Q7.OrbitH5.cell (by decide) (by decide)]
    obtain ⟨i, hq, hs⟩ := (jall (42, true, true) (by decide)).mpr rfl
    exact ⟨i, (coord (q i) 42 (by decide)).mpr hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mpr hs⟩
  have b52 : CertH5.Sinz.extAssign p w 52 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (52 : Nat) = CertH5.slot 51 0 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (51, true, false) (by decide)).mp ⟨i, (coord (q i) 51 (by decide)).mp hq, (C5FormatShared.layer0_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  have b84 : CertH5.Sinz.extAssign p w 84 = false := by
    unfold CertH5.Sinz.extAssign; rw [if_pos (by decide)]; rw [show (84 : Nat) = CertH5.slot 19 1 by decide, Bool.eq_false_iff]
    intro hseen
    obtain ⟨i, hq, hl⟩ := (Q7.OrbitH5.cell (by decide) (by decide)).mp hseen
    have hf := (jall (19, false, false) (by decide)).mp ⟨i, (coord (q i) 19 (by decide)).mp hq, (C5FormatShared.layer1_if_beq (s i) (s 0)).mp hl⟩
    cases hf
  exact C5Leaf.block (CertH5.Sinz.extAssign p w) result b8 b20 b28 b38 b43 b52 b84
