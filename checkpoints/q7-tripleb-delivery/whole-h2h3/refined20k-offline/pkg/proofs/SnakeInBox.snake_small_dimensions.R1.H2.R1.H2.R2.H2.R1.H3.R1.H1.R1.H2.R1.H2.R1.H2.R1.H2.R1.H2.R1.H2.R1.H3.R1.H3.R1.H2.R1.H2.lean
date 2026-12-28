import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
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


def restore27 (z : Fin 52 → Bool × Fin 64) : Path :=
  fun i => ((z i).1,fun j => (z i).2.val.testBit j.val)
theorem back27 (z : Fin 52 → Bool × Fin 64) (i : Fin 52) :
    col (restore27 z) i = (z i).2.val := by
  exact (show ∀ y : Fin 64, pack (fun j : Fin 6 => y.val.testBit j.val) = y.val by decide) (z i).2

def nearSet (s : List Nat) (x : Nat) := s.any fun y => adjacent y x

theorem Sheet.union {p : Path} {k : Nat} {w d : List Nat}
    (h : Sheet p k w d) (s : List Nat) (sub : s ⊆ d) :
    w.countP (nearSet s) ≤ 2*s.length := by
  induction s with
  | nil => simp [nearSet]
  | cons y s ih =>
    have add (l : List Nat) : l.countP (nearSet (y::s)) ≤ l.countP (adjacent y) + l.countP (nearSet s) := by
      induction l with
      | nil => simp
      | cons x l il =>
        simp only [List.countP_cons,show nearSet (y::s) x = (adjacent y x || nearSet s x) by simp [nearSet]]
        cases adjacent y x <;> cases nearSet s x <;> simp <;> omega
    have := add w
    have u := ih (fun x hx => sub (by simp [hx]))
    have v := h.degree y (sub (by simp))
    rw [List.length_cons]
    omega

theorem oddBudget {p k w d} (h : Sheet p k w d) (hk : k%2=1) :
    odd6 (col p 0) = odd6 (col p 51) ∧
    (emptyCols w).countP odd6 + bit (col p 0) = cap k := by
  have a := h.split odd6
  rw [show cube.countP odd6 = 32 by decide] at a
  have b := h.balance
  have c := h.area
  unfold cap
  unfold bit at *
  cases x : odd6 (col p 0) <;> cases y : odd6 (col p 51) <;>
    simp only [x,y,Bool.false_eq_true,↓reduceIte] at b ⊢ <;> first | omega | exact ⟨True.intro,by omega⟩

theorem tight {p k w d} (h : Sheet p k w d) (hk : k%2=1)
    (s : List Nat) (sub : s ⊆ d) (mono : ∀ x ∈ s, odd6 x = false) :
    cube.countP (nearSet s) + bit (col p 0) ≤ 2*s.length + cap k := by
  have m : (emptyCols w).countP (nearSet s) ≤ (emptyCols w).countP odd6 := by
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
    exact List.mem_filter.mpr ⟨hx,by simpa using f⟩
  have := h.union s sub
  have a := h.split (nearSet s)
  have b := (oddBudget h hk).2
  omega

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
inductive Store where
 | tip : Nat → Store
 | fork : Store → Store → Store
def get : Store → Nat → Nat
 | .tip v, _ => v
 | .fork a b, i => if i%2 = 0 then get a (i/2) else get b (i/2)
def Good (f : Nat → Bool) (s : Store) := ∀ i, Sat f (get s i)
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
def readBits : Nat → Nat → Nat
 | 0,_ => 0
 | n+1,v => if v=0 then 0 else (1 <<< (v%2048)) ||| readBits n (v/2048)
end Replay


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
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  let w := w >>> 15
  let st := stepTok depth mask st (w &&& 32767)
  stepTok depth mask st (w >>> 15)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 32767)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 15) &&& 32767)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 15) >>> 15) &&& 32767)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 15) >>> 15) >>> 15)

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


def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast


private theorem peel_one {f : Nat → Bool} {m : Nat} (k : Nat)
    (h : Replay.Sat f m) (hk : f (k / 2) ≠ (k % 2 == 0)) :
    Replay.Sat f (m ^^^ (1 <<< k)) := by
  obtain ⟨i, hi, ei⟩ := h
  by_cases hik : i = k
  · subst hik; exact False.elim (hk ei)
  · refine ⟨i, ?_, ei⟩
    rw [Nat.testBit_xor, Nat.one_shiftLeft, Nat.testBit_two_pow]
    simp [hi, Ne.symm hik]

private theorem peel_all {f : Nat → Bool} :
    ∀ (ks : List Nat) (m : Nat), Replay.Sat f m →
    (∀ k ∈ ks, f (k / 2) ≠ (k % 2 == 0)) →
    (ks.foldl (fun acc k => acc ^^^ (1 <<< k)) m) = 0 → False
  | [], m, h, _, hm => by
    subst hm
    obtain ⟨i, hi, _⟩ := h
    simp at hi
  | k :: ks, m, h, hks, hm =>
    peel_all ks (m ^^^ (1 <<< k))
      (peel_one k h (hks k (List.mem_cons_self ..)))
      (fun x hx => hks x (List.mem_cons_of_mem k hx))
      hm

namespace Q7.OrbitH7
open Wedge
private theorem subsetCount (s w : List Nat) (p : Nat → Bool) (ns : s.Nodup) :
    (s.filter w.contains).countP p ≤ w.countP p := by
  simp only [List.countP_eq_length_filter]
  apply List.Nodup.length_le_of_subset
    ((ns.sublist List.filter_sublist).sublist List.filter_sublist)
  intro x hx
  simp only [List.mem_filter, List.contains_iff_mem] at hx ⊢
  exact ⟨hx.1.2,hx.2⟩


def columns (b : Bool) := (List.range 64).filter (fun x => odd6 x == b)
def missing (w l : List Nat) := (l.filter (fun x => !w.contains x)).length

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 3 z).toNat + (adjacent 63 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 3) +
      (l.filter w.contains).countP (adjacent 63) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 3 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 63 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [0,3,63] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [0,3,63], 2 ≤ w.countP (adjacent x) := by
  have nine : missing w (columns true) ≤ 10 := by
    have a := (h.capacity.2 true).2
    rw [List.countP_eq_length_filter] at a
    unfold missing columns
    rw [List.filter_filter]
    simp only [emptyCols,cube,shade,List.filter_filter] at a
    simpa only [Bool.and_comm,show cap 7 = 10 by decide] using a
  have paid := charge w (columns true)
  have zero : allowance = 0 := rfl
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 16 := by decide +kernel
  have bound (x : Nat) (hx : x ∈ [0,3,63]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 0 (by decide)
  have h1 := bound 3 (by decide)
  have h2 := bound 63 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 0) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 3) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 63) (by decide)
  constructor
  · unfold PoolCut; omega
  intro x hx
  simp at hx
  rcases hx with rfl|rfl|rfl|rfl <;> omega
end Q7.OrbitH7
namespace CertH7
abbrev Valid := Replay.Sat
def pos (i : Nat) := 1 <<< (2*i)
def neg (i : Nat) := 1 <<< (2*i+1)
open Q7.OrbitH7 Wedge

abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x s : Nat) := 129+x+64*s
def digit (x s i : Nat) := 257+12*s + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,3,63]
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

def lits (g : Nat → Nat) : List Nat → Nat
  | [] => 0
  | x::xs => g x ||| lits g xs

theorem left {f : Assignment} {a b} (h : Valid f a) : Valid f (a ||| b) := by
  obtain ⟨k,t,e⟩ := h
  exact ⟨k,by simp [Nat.testBit_or,t],e⟩
theorem right {f : Assignment} {a b} (h : Valid f b) : Valid f (a ||| b) := by
  rw [Nat.or_comm]; exact left h
theorem posOk {f : Assignment} {i} (h : f i = true) : Valid f (pos i) :=
  ⟨2*i,by simp [pos, Nat.one_shiftLeft],by rw [show 2*i/2=i by omega,show 2*i%2=0 by omega];exact h⟩
theorem negOk {f : Assignment} {i} (h : f i ≠ true) : Valid f (neg i) :=
  ⟨2*i+1,by simp [neg, Nat.one_shiftLeft],by rw [show (2*i+1)/2=i by omega,show (2*i+1)%2=1 by omega];exact Bool.eq_false_iff.mpr h⟩
theorem anyOk {f : Assignment} {g xs x} (mem : x ∈ xs) (h : Valid f (g x)) : Valid f (lits g xs) := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [lits]
    rcases List.mem_cons.mp mem with rfl|m
    · exact left h
    · exact right (ih m)

end CertH7

namespace Q7.OrbitH7
open Wedge CertH7
def layer (p : Path) (i : Fin 52) : Nat := if (p i).1 = (p 0).1 then 0 else 1
def Seen (p : Path) (x s : Nat) := ∃ i, col p i = x ∧ layer p i = s
def EndAt (p : Path) (x : Nat) := col p 0 = x ∨ col p 51 = x

structure Physical (d t : List Nat) (p : Path) : Prop where
  ord : Good p
  sh : Wedge.Sheet p 7 t d
  ends : (p 0).1 ≠ (p 51).1
  dbl : ∀ x ∈ ports, Double p x

variable {p : Path} {d : List Nat} {t : List Nat}

theorem layer_eq (p : Path) (i j : Fin 52) : layer p i = layer p j ↔ (p i).1 = (p j).1 := by
  unfold layer
  cases (p i).1 <;> cases (p j).1 <;> cases (p 0).1 <;> decide

theorem layer_lt (p : Path) (i : Fin 52) : layer p i < 2 := by unfold layer; split <;> decide

theorem col_lt (p : Path) (i : Fin 52) : col p i < 64 := pack_lt (p i).2
theorem Physical.both (h : Physical d t p) (x s : Nat) (hx : x ∈ ports) (hs : s < 2) :
    Seen p x s := by
  obtain ⟨i,j,_,a,b,c⟩ := h.dbl x hx
  have ne := mt (layer_eq p i j).mp c
  have := layer_lt p i
  have := layer_lt p j
  by_cases g : layer p i = s
  · exact ⟨i,a,g⟩
  exact ⟨j,b,by omega⟩

theorem Physical.endLayer (h : Physical d t p) : layer p 51 = 1 := by
  exact if_neg (Ne.symm h.ends)

def endCol (p : Path) (s : Nat) := if s=0 then col p 0 else col p 51

open scoped Classical
noncomputable def assign (p : Path) (n : Nat) : Bool := by
  classical
  exact decide (if n ≤ 128 then Seen p ((n-1)%64) ((n-1)/64)
                else if n ≤ 256 then endCol p ((n-129)/64) = (n-129)%64
                else ∃ s i, s < 2 ∧ i < 6 ∧ digit (endCol p s) s i = n)

theorem cell {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (slot x s) = true ↔ Seen p x s := by
  unfold assign slot
  rw [decide_eq_true_eq,if_pos (by omega),show (1+x+64*s-1)%64 = x by omega,
    show (1+x+64*s-1)/64 = s by omega]


theorem atEnd {x s : Nat} (hx : x < 64) (hs : s < 2) :
    assign p (endpoint x s) = true ↔ endCol p s = x := by
  unfold assign endpoint
  rw [decide_eq_true_eq,if_neg (by omega),if_pos (by omega),
    show (129+x+64*s-129)/64=s by omega,show (129+x+64*s-129)%64=x by omega]

theorem bits {x s i : Nat} (hx : x < 64) (hs : s < 2) (hi : i < 6)
    (a : assign p (endpoint x s) = true) : assign p (digit x s i) = true := by
  have lo : 256 < digit x s i := by unfold digit; omega
  unfold assign
  rw [decide_eq_true_eq,if_neg (by omega),if_neg (by omega)]
  exact ⟨s,i,hs,hi,by rw [(atEnd hx hs).mp a]⟩

theorem Physical.conflict (h : Physical d t p) (k : Nat) (_ : k < 12)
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

theorem Physical.present_iff (h : Physical d t p) {x : Nat} (hx : x<64) :
    present (assign p) x ↔ x ∈ t := by
  rw [present, cell hx (by decide),cell hx (by decide), h.sh.seen]
  constructor
  · rintro (⟨i,e,_⟩ | ⟨i,e,_⟩) <;> exact ⟨i,e⟩
  · rintro ⟨i,e⟩
    have := layer_lt p i
    by_cases a : layer p i = 0
    · exact Or.inl ⟨i,e,a⟩
    · exact Or.inr ⟨i,e,by omega⟩
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem Physical.forest (h : Physical d t p) (xs : List Nat) (ok : cycleOK xs)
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
          unfold near at edge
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

end Q7.OrbitH7
namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
def idAt (p : Path) (i : Fin 52) := slot (col p i) (layer p i)
def inside (x : Nat) : Prop := 1 ≤ x ∧ x ≤ 128
instance (x) : Decidable (inside x) := by unfold inside; infer_instance
theorem inv (h : inside x) : slot (project x) (sheet x) = x := by
  unfold inside at h; unfold slot project sheet; omega
theorem proj (p : Path) (i) : project (idAt p i) = col p i := by
  have := col_lt p i
  unfold project idAt slot; omega
theorem side (p : Path) (i) : sheet (idAt p i) = layer p i := by
  have := col_lt p i
  unfold sheet idAt slot; omega
theorem bounds (p : Path) (i) : inside (idAt p i) := by
  have := col_lt p i
  have := layer_lt p i
  unfold inside idAt slot; omega
theorem hit {x} (b : inside x) : assign p x = true ↔ ∃ i, idAt p i = x := by
  have eq := inv b
  have h := cell (p:=p) (x:=project x) (s:=sheet x) (by unfold project; omega)
    (by unfold inside at b; unfold sheet; omega)
  rw [eq] at h
  rw [h]
  constructor
  · rintro ⟨i,ci,li⟩
    exact ⟨i,by rw [idAt,ci,li,eq]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨i,(proj p i).symm,(side p i).symm⟩
theorem edge (h : Physical d t p) (i j) :
    near (idAt p i) (idAt p j) = true ↔ i.val+1=j.val ∨ j.val+1=i.val := by
  rw [←h.ord.2,near,proj,proj,side,side]
  by_cases e : (p i).1 = (p j).1
  · rw [if_pos ((layer_eq p i j).mpr e)]
    simp [e,col,adj_pack]
  rw [if_neg (mt (layer_eq p i j).mp e)]
  simp [e,col,pack_injective.eq_iff]
theorem inj (h : Physical d t p) : Function.Injective (idAt p) := by
  intro i j e
  have a := congrArg project e
  have b := congrArg sheet e
  rw [proj,proj] at a
  rw [side,side] at b
  exact h.ord.1 (Prod.ext ((layer_eq _ _ _).mp b) (pack_injective a))

def triple (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=3 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (triple x ns) := by unfold triple; infer_instance
theorem upper (h : Physical d t p) (x ns) (ok : triple x ns)
    (a : assign p x) (all : ∀ y ∈ ns, assign p y = true) : False := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  let l : Fin 52 := ⟨i.val-1,by omega⟩
  let r : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : ns ⊆ [idAt p l,idAt p r] := by
    intro y hy
    obtain ⟨b,e⟩ := ok.2.2.2 y hy
    obtain ⟨j,rfl⟩ := (hit b).mp (all y hy)
    rcases (edge h i j).mp e with f|f
    · have : j=r := Fin.ext (by simp [r,Nat.mod_eq_of_lt (show i.val+1<52 by omega)];omega)
      simp [this]
    · have : j=l := Fin.ext (by simp [l];omega)
      simp [this]
  have a := ok.2.1.length_le_of_subset sub
  rw [ok.2.2.1] at a
  contradiction

def six (x : Nat) (ns : List Nat) := inside x ∧ ns.Nodup ∧ ns.length=6 ∧
  ∀ y ∈ ns, inside y ∧ near x y = true
instance (x ns) : Decidable (six x ns) := by unfold six; infer_instance
theorem sixCap {x : Nat} {ys : List Nat} (nd : ys.Nodup) (ad : ∀ y ∈ ys, adjacent x y) :
    ys.length ≤ 6 := by
  apply List.Nodup.length_le_of_subset nd (l₂:=[1,2,4,8,16,32].map (fun z => x ^^^ z))
  intro y hy
  exact List.mem_map.mpr ⟨x ^^^ y,List.contains_iff_mem.mp (ad y hy),
    by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 12000 in
theorem cap7 (x : Nat) (bx : inside x) (ys : List Nat) (nd : ys.Nodup)
    (ad : ∀ y ∈ ys, inside y ∧ near x y = true) : ys.length ≤ 7 := by
  let l := slot (project x) (1-sheet x) ::
    [1,2,4,8,16,32].map (fun z => slot (project x ^^^ z) (sheet x))
  apply List.Nodup.length_le_of_subset nd (l₂:=l)
  intro y hy
  obtain ⟨b,e⟩ := ad y hy
  unfold near at e
  split at e
  · rename_i a
    exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,List.contains_iff_mem.mp e,by
      rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor,a,inv b]⟩))
  · rename_i a
    have eq : 1-sheet x = sheet y := by
      unfold inside at b bx
      unfold sheet at *
      omega
    exact List.mem_cons.mpr (.inl (by rw [beq_iff_eq.mp e,eq,inv b]))
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7

def rank (d : List Nat) (n : Nat) := d.countP (fun a => decide (a<n))
def D (x : Nat) := 281+x
def T (x j : Nat) := 344+7*x+j
noncomputable def ext (p : Path) (d : List Nat) (n : Nat) : Bool :=
  if n ≤ 280 then assign p n else if n ≤ 344 then decide (n-281 ∈ d)
  else decide ((n-345)%7+1 ≤ rank d ((n-345)/7))

theorem countStep (d : List Nat) (nd : d.Nodup) (x : Nat) :
    rank d (x+1) = rank d x + if x ∈ d then 1 else 0 := by
  induction d with
  | nil => simp [rank]
  | cons y t ih =>
    obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
    have h := ih n
    simp only [rank,List.countP_cons,decide_eq_true_eq,List.mem_cons] at h ⊢
    by_cases e : x=y
    · subst y; simp [ne] at h ⊢; omega
    simp only [e,false_or]
    simp only [show y<x+1 ↔ y<x by omega]; omega

theorem delta (p : Path) (d : List Nat) (x) (b : x<64) :
    ext p d (D x) = true ↔ x ∈ d := by
  simp [ext,D,show ¬281+x≤280 by omega,show 281+x≤344 by omega]

theorem value (p : Path) (d : List Nat) (x j) (l : 1≤j) (u : j≤7) :
    ext p d (T x j) = true ↔ j ≤ rank d x := by
  unfold ext T
  rw [if_neg (by omega),if_neg (by omega),decide_eq_true_eq,
    show (344+7*x+j-345)%7+1=j by omega, show (344+7*x+j-345)/7=x by omega]

variable {d t : List Nat} {p : Path} (h : Physical d t p)
include h

theorem finish : Valid (ext p d) (pos (T 64 7)) := by
  apply posOk
  rw [value _ _ _ _ (by decide) (by decide)]
  have sub : d ⊆ d.filter (fun a => decide (a<64)) := by
    intro x hx
    obtain ⟨i,_,_,ci,_,_⟩ := (h.sh.ports x).mp hx; exact List.mem_filter.mpr ⟨hx,decide_eq_true (ci ▸ pack_lt _)⟩
  have := h.sh.distinct.length_le_of_subset sub
  rw [h.sh.size] at this
  rwa [rank,List.countP_eq_length_filter]

theorem start (j : Nat) (ok : 1 ≤ j ∧ j ≤ 7) : Valid (ext p d) (neg (T 0 j)) := by
  apply negOk
  rw [ne_eq,value _ _ _ _ ok.1 ok.2]
  have : rank d 0 = 0 := by simp [rank]
  omega

theorem inc (x j) (ok : x < 64 ∧ 1 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (D x)) := by
  by_cases a : ext p d (T (x+1) j)
  · by_cases b : ext p d (T x j)
    · exact left (right (posOk b))
    apply right; apply posOk
    rw [delta p d x ok.1]
    rw [value _ _ _ _ ok.2.1 ok.2.2,countStep d h.sh.distinct] at a
    rw [value _ _ _ _ ok.2.1 ok.2.2] at b
    split at a <;> first | assumption | omega
  exact left (left (negOk a))

theorem prev (x j) (ok : x < 64 ∧ 2 ≤ j ∧ j ≤ 7) :
    Valid (ext p d) (neg (T (x+1) j) ||| pos (T x j) ||| pos (T x (j-1))) := by
  by_cases a : ext p d (T (x+1) j)
  · apply right; apply posOk
    rw [value _ _ _ _ (by omega) (by omega)]
    rw [value _ _ _ _ (by omega) ok.2.2,countStep d h.sh.distinct] at a
    split at a <;> omega
  exact left (left (negOk a))

theorem pinD (x s : Nat) (ok : x < 64 ∧ s < 2) :
    Valid (ext p d) (neg (D x) ||| pos (slot x s)) := by
  by_cases a : ext p d (D x)
  · apply right; apply posOk
    rw [delta p d x ok.1] at a
    obtain ⟨i,j,_,ci,cj,ne⟩ := (h.sh.ports x).mp a
    rw [ext,if_pos (by unfold slot;omega),cell ok.1 ok.2]
    have dif := mt (layer_eq p i j).mp ne
    have := layer_lt p i
    have := layer_lt p j
    by_cases eq : layer p i=s
    · exact ⟨i,ci,eq⟩
    exact ⟨j,cj,by omega⟩
  exact left (negOk a)
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat}
theorem Physical.sub (h : Physical d t p) : ports ⊆ d :=
  fun x hx => (h.sh.ports x).mpr (h.dbl x hx)
theorem Physical.even (h : Physical d t p) (s : Nat) : odd6 (endCol p s) = false := by
  have a := Wedge.tight h.sh (by decide) ports h.sub (by decide)
  rw [show Wedge.cube.countP (Wedge.nearSet ports) = 16 by decide +kernel,
      show ports.length=3 by rfl, show Wedge.cap 7=10 by rfl] at a
  have b := (Wedge.oddBudget h.sh (by decide)).1
  unfold Wedge.bit at a
  unfold endCol
  split <;> first | rw [←b]; split at a <;> simp_all | split at a <;> simp_all

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem lower (h : Physical d t p) (x ns) (ok : six x ns) (a : assign p x) :
    (odd6 (project x) = false ∧ assign p (endpoint (project x) (sheet x))) ∨
    ∃ y ∈ ns, assign p y = true := by
  obtain ⟨i,rfl⟩ := (hit ok.1).mp a
  rw [proj,side]
  by_cases l : i=0
  · subst i
    left
    rw [show layer p 0 = 0 by simp [layer]]
    exact ⟨h.even 0,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  by_cases r : i=51
  · subst i
    left
    rw [h.endLayer]
    exact ⟨h.even 1,(atEnd (col_lt _ _) (by decide)).mpr rfl⟩
  right
  let u : Fin 52 := ⟨i.val-1,by omega⟩
  let v : Fin 52 := ⟨i.val+1,by omega⟩
  have ui : u.val+1=i.val := by simp [u];omega
  have iv : i.val+1=v.val := rfl
  apply Classical.byContradiction
  intro no
  have miss (j) : idAt p j ∉ ns := fun m => no ⟨_,m,(hit (bounds p j)).mpr ⟨j,rfl⟩⟩
  have ne : idAt p u ≠ idAt p v := fun e => by have := inj h e; omega
  have nd : (idAt p u :: idAt p v :: ns).Nodup := List.nodup_cons.mpr
    ⟨by simp [ne,miss],List.nodup_cons.mpr ⟨miss v,ok.2.1⟩⟩
  have z := cap7 _ ok.1 _ nd (by
    intro y hy
    rcases List.mem_cons.mp hy with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inr ui)⟩
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨bounds _ _,(edge h _ _).mpr (.inl iv)⟩
    exact ok.2.2.2 _ m)
  simp [ok.2.2.1] at z

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 16000 in
theorem Physical.horiz (h : Physical d t p) (x s : Nat) (ns : List Nat)
    (hx : x ∈ ports) (hs : s < 2) (all : ∀ y : Fin 64, adjacent x y.val → y.val ∈ ns) :
    ∃ y ∈ ns, assign p (slot y s) = true := by
  have b := (geometry h.sh h.sub true).2 x hx
  rw [List.countP_eq_length_filter] at b
  apply Classical.byContradiction
  intro no
  obtain ⟨i,ci,li⟩ := h.both x (1-s) hx (by omega)
  obtain ⟨j,cj,lj⟩ := h.both x s hx hs
  have ij := (h.ord.2 i j).mp (.inr ⟨fun e => by have := (layer_eq _ _ _).mpr e; omega,
    pack_injective (ci.trans cj.symm)⟩)
  let a : Fin 52 := ⟨i.val-1,by omega⟩
  let z : Fin 52 := ⟨(i.val+1)%52,by omega⟩
  have sub : t.filter (adjacent x) ⊆ [col p (if i.val+1=j.val then a else z)] := by
    intro y hy
    obtain ⟨m,ad⟩ := List.mem_filter.mp hy
    obtain ⟨u,rfl⟩ := (h.sh.seen y).mp m
    have nsu := all ⟨_,col_lt p u⟩ ad
    have ne : layer p u ≠ s := fun e => no ⟨_,nsu,(cell (col_lt p u) hs).mpr ⟨u,rfl,e⟩⟩
    have su := (layer_eq p i u).mp (by have := layer_lt p u; omega)
    rw [←ci] at ad
    have e := (h.ord.2 i u).mp (.inl ⟨su,(adj_pack _ _).mp ad⟩)
    have ju : j ≠ u := by intro q; subst u;omega
    apply List.mem_singleton.mpr
    apply congrArg (col p)
    apply Fin.ext
    split <;> simp [a,z] <;> first | omega | rw [Nat.mod_eq_of_lt (by omega)]; omega
  have c := (h.sh.nd.sublist List.filter_sublist).length_le_of_subset sub
  simp at c
  omega
end Q7.OrbitH7

namespace Q7.OrbitH7
open Wedge CertH7
variable {p : Path} {d t : List Nat} (h : Physical d t p)

theorem before {x} (b : x ≤ 280) : ext p d x = assign p x := if_pos b
include h
set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem up (x ns) (ok : triple x ns) :
    Valid (ext p d) (neg x ||| lits neg ns) := by
  by_cases a : ext p d x
  · apply right
    apply Classical.byContradiction
    intro no
    rw [before (by have := ok.1; unfold inside at *;omega)] at a
    apply upper h x ns ok a
    intro y hy
    have b := (ok.2.2.2 y hy).1
    rw [←before (d:=d) (by unfold inside at b; omega)]
    exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hy (negOk ne)))
  exact left (negOk a)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 10000 in
theorem low (x ns) (ok : six x ns) :
    Valid (ext p d) (neg x ||| lits pos ns |||
      (if odd6 (project x) then 0 else pos (endpoint (project x) (sheet x)))) := by
  have b := ok.1
  unfold inside at b
  by_cases a : ext p d x
  · rw [before (by omega)] at a
    rcases lower h x ns ok a with ⟨e,z⟩|⟨y,hy,r⟩
    · apply right
      rw [e,if_neg (by decide)]
      apply posOk
      rw [before (by unfold endpoint project sheet; omega)]
      exact z
    · apply left; apply right
      apply anyOk (g:=pos) hy
      apply posOk
      have byy := (ok.2.2.2 y hy).1
      rw [before (by unfold inside at byy;omega)]
      exact r
  exact left (left (negOk a))

theorem cycle (xs) (ok : cycleOK xs) : Valid (ext p d) (lits neg xs) := by
  apply Classical.byContradiction
  intro no
  apply h.forest xs ok
  intro x hx
  have b := ok.2.2 x hx
  rw [←before (d:=d) (by omega)]
  exact Classical.byContradiction (fun ne => no (anyOk (g:=neg) hx (negOk ne)))

theorem pinC (x s : Nat) (ok : x ∈ ports ∧ s < 2) :
    Valid (ext p d) (pos (slot x s)) := by
  have b : x<64 := by have := ok.1; simp [ports] at this;omega
  apply posOk
  rw [before (by unfold slot;omega)]
  exact (cell b ok.2).mpr (h.both x s ok.1 ok.2)

theorem bitC (x s i : Nat) (ok : x < 64 ∧ s < 2 ∧ i < 6) :
    Valid (ext p d) (neg (endpoint x s) ||| pos (digit x s i)) := by
  by_cases a : ext p d (endpoint x s)
  · apply right; apply posOk
    rw [before (by unfold endpoint;omega)] at a
    rw [before (by unfold digit;cases x.testBit i <;> simp <;> omega)]
    exact bits ok.1 ok.2.1 ok.2.2 a
  exact left (negOk a)

theorem conC (k : Nat) (ok : k < 12) :
    Valid (ext p d) (neg (257+2*k) ||| neg (258+2*k)) := by
  by_cases a : ext p d (257+2*k)
  · apply right; apply negOk
    rw [before (by omega)] at a
    rw [before (by omega)]
    exact h.conflict k ok a
  exact left (negOk a)

theorem row (x s ns) (ok : x ∈ ports ∧ s < 2 ∧ (∀ y : Fin 64, adjacent x y.val → y.val ∈ ns)
    ∧ (∀ z ∈ ns, z < 64)) : Valid (ext p d) (lits (fun z => pos (slot z s)) ns) := by
  obtain ⟨y,hy,e⟩ := h.horiz x s ns ok.1 ok.2.1 ok.2.2.1
  apply anyOk (g:=fun z => pos (slot z s)) hy
  apply posOk
  have := ok.2.2.2 y hy
  rw [before (by unfold slot;omega)]
  exact e

theorem regular (x : Nat) (hx : x ∈ columns true) : bad t x = false := by
  have cut := (geometry h.sh h.sub true).1
  unfold PoolCut allowance at cut
  apply Bool.eq_false_iff.mpr
  intro e
  have := List.countP_pos_iff.mpr ⟨x,hx,e⟩
  omega

theorem forced (x s : Nat) (ok : x ∈ columns true ∧ 2 ≤ mult x ∧ s < 2) :
    Valid (ext p d) (neg (slot x s)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  apply negOk
  rw [ne_eq,before (by unfold slot;omega),cell b ok.2.2]
  intro seen
  obtain ⟨i,e,_⟩ := seen
  have m := List.contains_iff_mem.mpr ((h.sh.seen x).mpr ⟨i,e⟩)
  rw [bad,if_pos m] at a
  simp [ok.2.1] at a

theorem filled (x : Nat) (ok : x ∈ columns true ∧ mult x = 0) :
    Valid (ext p d) (pos (slot x 0) ||| pos (slot x 1)) := by
  have a := regular h x ok.1
  have b := List.mem_range.mp (List.mem_filter.mp ok.1).1
  have hit : x ∈ t := by
    by_cases e : x ∈ t
    · exact e
    simp [bad,e,ok.2] at a
  rcases (h.present_iff b).mpr hit with e|e
  · apply left; apply posOk; rw [before (by unfold slot;omega)]; exact e
  · apply right; apply posOk; rw [before (by unfold slot;omega)]; exact e
end Q7.OrbitH7


namespace TripleBLeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xd4da2246)) (leaf 0x3705e0a013a2684a08c)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13b66f280)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1328b4)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x153876)) (leaf 0xde13c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xeddd4254)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x148860)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x139842)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x13e2444788b) (leaf 0xb5563234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xe0dba24c)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x146685286)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x13583a)) (leaf 0x1d636c668cb)) (.fork (leaf 0xfe1ec3585b) (leaf 0x17a2b44e88d)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xfcdf225c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x165ec4586)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12fe5827a)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11f88e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 10 4 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 110] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 39 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 17 5 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 13 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 21 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 51 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xdbdb035e)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x14167b284)) (leaf 0x1de39c53867))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10d613424)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x188f0a2ac)) (leaf 0xba15426845)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xf55e3258)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x15e6b5568)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x13b8c6)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x16a2744a893) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xe6dc6250)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x14ce9228a)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x11862926c)) (leaf 0x1c234466891)) (.fork (leaf 0x19226444809) (leaf 0x1ba354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1025fd3f8)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x1706d929e)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0x13666527e)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1762744d88b) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 12 4 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 41 4 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 26 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 19 6 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 49 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 15 5 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 29 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 23 4 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 54 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xd85a9248)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x13de744e6)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x10ae0e264)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x15587a)) (leaf 0x7e0dc17827)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xf15db256)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x159eac292)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x13a8c4)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x12223c46889) (leaf 0xb956b236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0xe3dc024e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x14968b288)) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x11562326a)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x18622c41803) (leaf 0x17e2dc578a7)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xff5f73ec)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x14e8ec)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x13365f4bc)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1722844c889) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 11 4 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 18 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(inc h 14 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 43 6 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 28 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 22 5 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 37 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x12689c)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x143856)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x110619268)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x2b7)) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x12e82c)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x1626bd296)) (leaf 0x1f63cc6d8bb))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0x12be50278)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x16a2744a815) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xe9dcc252)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0xda19431845) (leaf 0x15069928c)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x11c63126e)) (leaf 0x1ae35469893)) (.fork (leaf 0x19a2b44e88d) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1318b2)) (leaf 0x17a2ec5a83d)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x176ee62a2)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1386694d0)) (leaf 0x2023846f8a1)) (.fork (leaf 0x13a26c4681d) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 27 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(start h 3 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 50 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 16 4 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 45 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 38 7 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xd65a5348)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x141852)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x109e0c264)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x154878)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x12b826)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x1576a7290)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12263d272)) (leaf 0x1ba35469855)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xe25bd24e)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x148689288)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x11462126a)) (leaf 0x1ba3346584d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xfe5f525e)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x168eca592)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x13e84c)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1722644b889) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 10 7 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 25 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 32 5 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 14 3 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 43 4 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 22 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xdcdb2362)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x14267d284)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x10e615428)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x18c7112ae)) (leaf 0xa213c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xf7de825a)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x14b8e6)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x129e4c276)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x16a2744c895) (leaf 0xc05792f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xe7dc838e)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x14685c)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x11a62d26e)) (leaf 0x1a233448851)) (.fork (leaf 0x15623c45883) (leaf 0x1ba36c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1035ff3fc)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1736df2a0)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x1376674cc)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1b627c4d893) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(prev h 12 6 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(prev h 26 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 20 4 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 34 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 15 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 23 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 55 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12581a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x13f6774ec)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x10c611266)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x185703604)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x12c8a8)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x14a8e4)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x125e44274)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x14224446889) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1288a0)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x1458da)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x116e2626c)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x13224444809) (leaf 0x1de3ac578ab)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x130830)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14f86e)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x1a21842884f) (leaf 0x1346614c0)) (leaf 0x1ba3546689d)) (.fork (leaf 0x17627c4e89b) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 40 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 33 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 29 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xdfdb824c)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x145683286)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x11161b268)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x2bf)) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xfb5ef3dc)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x164ec2298)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12de54278)) (leaf 0x1c23646b859)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x12a824)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x152e9e28e)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x11e635270)) (leaf 0x1b635469893)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x106605262)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x152874)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13a66d280)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 13 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 27 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(start h 7 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 21 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 51 5 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(inc h 46 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 24 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 39 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xd5da4246)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13be70280)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x10960b264)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x17def42a6)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0xee5d53a8)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x1566a5290)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x12163b272)) (leaf 0x1e635c698c3)) (.fork (leaf 0x15e27c4788b) (leaf 0xb6565234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x12781e)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x144858)) (leaf 0x1de3b4758cb))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x113e2026a)) (leaf 0x1d636c658c3)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1ba3544e895)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12f82e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1686c929a)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x130e5a27a)) (leaf 0x1f636c6585b)) (.fork (leaf 0x13225c4a889) (leaf 0xc6d8623e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 10 6 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 25 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(prev h 17 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 117 [118, 119, 101] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 28 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 52 5 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 36 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xdc5b1360)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x141e7c284)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x10de14426)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1578fe)) (leaf 0xea1942a845)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x12d82a)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x15eeb656a)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x128e4a276)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x1aa2d44a893) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xe75c738c)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xe619431823) (leaf 0x14d69328a)) (leaf 0x1fe3bc758e7))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x13783e)) (leaf 0x1e234466891)) (.fork (leaf 0x11e23445883) (leaf 0x1da3ac668cb)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x102dfe3fa)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x1508f0)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x136e664ca)) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1762744d81b) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 12 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 34 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 44 7 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(prev h 23 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 38 4 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xd95ab248)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x13ee76282)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x133836)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x184f022aa)) (leaf 0x620bc1682b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xf25dd256)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x15aeae292)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x125643274)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x16224447889) (leaf 0xba56d236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xe45c124e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x149e8c288)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x13683c)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x18624c41803) (leaf 0x17a2ec568ab)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xffdf83ee)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x16c6d129c)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x133e604be)) (leaf 0x1c23746689d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 11 6 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 18 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 33 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(inc h 14 7 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 22 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xdf5b724c)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x144e82286)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x110e1a268)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x2bb)) (leaf 0xea1cc32863)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xfadee25c)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14c868)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12ce52278)) (leaf 0x1b235c6a899)) (.fork (leaf 0x16e27c4c897) (leaf 0xc357f23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xeadce252)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x14785e)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x1388c0)) (leaf 0x1b6354698c3)) (.fork (leaf 0x19a2744680d) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x105e04262)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x1776e72a2)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x1408d0)) (leaf 0x2023846c8a1)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 13 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 27 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(start h 5 (by decide))⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 21 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 16 6 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 24 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x124898)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x13d673282)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x10a60d264)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1816fb2a8)) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0xf05d9256)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x149862)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12363f272)) (leaf 0x1ba35462855)) (.fork (leaf 0x10d18f) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xe2dbe37a)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x148e8a288)) (leaf 0x1d638c5586b))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x114e2226a)) (leaf 0x1a23346288d)) (.fork (leaf 0x20220430841) (leaf 0x14227c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xfedf63ea)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1696cb594)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x132e5e27c)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x1422644a889) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 40 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 25 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 18 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 32 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(prev h 14 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 43 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 22 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(prev h 52 7 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 37 3 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xdd5b3364)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x142e7e284)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1348b8)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x2b3)) (leaf 0xea1cc2a853)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xf8dea25a)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x161ebc296)) (leaf 0x1f63cc758bb))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13c848)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1aa2d44c895) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1298a2)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x14f69728c)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x11b62f26e)) (leaf 0x1ae354698c3)) (.fork (leaf 0x15a2744888d) (leaf 0x1f63cc758e3)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x103e003fe)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x151872)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x137e684ce)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 12 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(start h 1 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 20 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 50 6 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 45 4 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 23 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xdb5af24a)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x1428d4)) (leaf 0x1ee39c71867))) (.fork (.fork (.fork (leaf 0x7e0e41b817) (leaf 0x10ce12422)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1568fc)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xf45e1258)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x15deb4566)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x126e46274)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1a228448889) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xe65c5250)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xce19431843) (leaf 0x14c69128a)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x11762744c)) (leaf 0x1e2344668c9)) (.fork (leaf 0x19224444809) (leaf 0x1722dc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x101dfc260)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x16f6d729e)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0x134e624c2)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1762744d893) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 12 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 11] (by decide)),(prev h 26 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 19 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 15 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 23 3 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0xe05b924c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x145e84286)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x111e1c268)) (leaf 0x1b6334658c3)) (.fork (leaf 0xfa1ec3585b) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xfbdf03de)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1656c3584)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0xde17c27847) (leaf 0x13d8ca)) (leaf 0x1f23646b859)) (.fork (leaf 0x1ae27c4b893) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xecdd2254)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x153ea028e)) (leaf 0x1fa3d4798b5))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x11f637270)) (leaf 0x1e635469893)) (.fork (leaf 0x10e18d) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x107607262)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x17a6ed2a4)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x1b21842c855) (leaf 0x13ae6e280)) (leaf 0x1e639c728e3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 13 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 21 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 51 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 55] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 17 3 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 24 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 39 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xd55a3246)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13b66f4dc)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x108e0a264)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x1538f6)) (leaf 0xba1540e815)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740d815) (leaf 0xee5d5254)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1488e0)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x1398c2)) (leaf 0x1b635c69893)) (.fork (leaf 0x15e27c4888f) (leaf 0xb5d64234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xe0dba372)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x146685508)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x11361f26a)) (leaf 0x1d63346588b)) (.fork (leaf 0xf61cc3585b) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xfcdf23e2)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x14d86a)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13065927a)) (leaf 0x1b634c6585b)) (.fork (leaf 0x1ae27c4b817) (leaf 0xc658523e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 10 5 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 25 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 30] (by decide)),(inc h 17 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 13 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 28 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 21 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 52 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 36 5 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xdc5b124a)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x14167b4f4)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x10de14266)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x15787e)) (leaf 0xda19426845)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xf5de4258)) (leaf 0x17a2e45a895)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x15eeb6294)) (leaf 0x1fa3ec798eb))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x128649276)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x1aa2744a893) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xe6dc638a)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xe619431843) (leaf 0x14ce92522)) (leaf 0x1e23bc758e7))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x118e2a26c)) (leaf 0x1c234466851)) (.fork (leaf 0x1922a444809) (leaf 0x1ee39c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x102dfe260)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x150870)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x136e6627e)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 12 5 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 41 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 26 6 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 19 7 (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [126, 121, 117] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 34 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(prev h 15 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 29 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 23 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xd8daa248)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13e675282)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x10ae0e41a)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x1558fa)) (leaf 0xee19c1b827)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xf1ddc256)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x15a6ad292)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x124e42274)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x14224447889) (leaf 0xb9d6c236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0xe3dc037e)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x14968b514)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x115623444)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x14624c41803) (leaf 0x1ee39c5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xffdf825e)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x16bed029c)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x133e6027c)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1b22844c889) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 11 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 18 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 33 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(prev h 14 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 28 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 22 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 53 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xdedb624c)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x144681286)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x110619430)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x2b9)) (leaf 0xd219c32863)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x12e8ac)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1626bd578)) (leaf 0x1f63cc5d87b))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0x12c651278)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xea5cd252)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0x150e9a28c)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x138840)) (leaf 0x1ae35469853)) (.fork (leaf 0x15a2744680d) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x105603262)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x176ee65ca)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x140850)) (leaf 0x2023846e8d9)) (.fork (leaf 0x1ba2744d81d) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 13 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 27 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(start h 4 (by decide))⟩,(cycle h [49, 50, 51, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 50 7 (by decide))⟩,(up h 125 [121, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 16 5 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 45 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(inc h 24 3 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x124818)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x1418d2)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x109e0c416)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1548f8)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x12b8a6)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x157ea8290)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x122e3e272)) (leaf 0x1ba3646a855)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xe2dbe24e)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x148689510)) (leaf 0x1de3ac658ab))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x114621440)) (leaf 0x19a32c4684d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x1ee35c5b897)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xfedf625e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x1696cb29a)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x13e8cc)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1b22644b889) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 25 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 32 6 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(inc h 14 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 43 4 (by decide))⟩,(up h 117 [119, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 28 5 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 22 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xdd5b324a)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x14267d4f8)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x134838)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x18ff1862e)) (leaf 0xbe16c2784b)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xf85e925a)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x1616bb296)) (leaf 0x1f63cc758db))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x12a64d276)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1aa2744c895) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x129822)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x1468dc)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x11ae2e26e)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x19a2744688b) (leaf 0x1ee3cc6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x103e00260)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x173ee02a0)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0x137e6827e)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x17627c4d88b) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 12 7 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [37, 39, 45, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(inc h 20 5 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 50 5 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 34 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 23 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12589a)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x142854)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x10ce12266)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x15687c)) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xf3de0258)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x15deb4294)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x126645274)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1a224446889) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xe5dc4250)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x14be9028a)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x11762726c)) (leaf 0x1c2344668c9)) (.fork (leaf 0x15224444809) (leaf 0x1f63ac5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1308b0)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x14f8ee)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x134e6227c)) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b627c4e89b) (leaf 0xcbd9031e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(inc h 26 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 19 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 33 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 15 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xdfdb836e)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x145683504)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x11161b434)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x63e)) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xfbdf025c)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x1656c3298)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x13d84a)) (leaf 0x1b235c64859)) (.fork (leaf 0x16e27c4b893) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x12a8a4)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x15369f28e)) (leaf 0x1f23d4798b5))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x11ee36270)) (leaf 0x1e6354698c3)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x106e06262)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x1528f4)) (leaf 0x7a0b40e80d))) (.fork (.fork (.fork (leaf 0xc21642a849) (leaf 0x13a66d4d8)) (leaf 0x1d639c728e3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(prev h 13 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 27 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(finish h)⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 21 5 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 51 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 7] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 46 5 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 24 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 39 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xd5da4346)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13be704de)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x10960b414)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x17e6f52a6)) (leaf 0xba16c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xeedd63aa)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x156ea6290)) (leaf 0x1ea3cc5a875))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x121e3c272)) (leaf 0x1e635c69893)) (.fork (leaf 0x15e27c4780f) (leaf 0xb6d66234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x12789e)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1448d8)) (leaf 0x1da3ac658ab))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x113e2043e)) (leaf 0x1d636c6588b)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1ea3545a895)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x12f8ae)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x168eca29a)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x13165b27a)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1422644b889) (leaf 0xc758723e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 10 6 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 25 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 17 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 28 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 36 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xdcdb224a)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x141e7c4f6)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x10e615266)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x18bf102ae)) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xf75e725a)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14b866)) (leaf 0x1fe3ec798bb))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x12964b276)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x16a25449815) (leaf 0xbfd782ee))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xe7dc8250)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x14d693524)) (leaf 0x1de3ac738af))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1378be)) (leaf 0x1e234466851)) (.fork (leaf 0x13623445883) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1035ff260)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x172ede2a0)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x13766727e)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x17627c4d893) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 12 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 41 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 20 3 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 34 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 44 7 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 23 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 55 5 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 38 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xd9dac248)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x13f677282)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1338b6)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1857032aa)) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x12c828)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x15b6af292)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x125643484)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1a224447889) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x128820)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x149e8c516)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1368bc)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x18628c41803) (leaf 0x17e2ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1005f93f0)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x16ced229c)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0xc214427811) (leaf 0x13466127c)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13e2744d893) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 11 7 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 33 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 22 7 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xdf5b736c)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x144e82502)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x110e1a432)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x2bd)) (leaf 0xee1cc33863)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0xfb5ef25c)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x14c8e8)) (leaf 0x10ea1b))) (.fork (.fork (.fork (leaf 0xde17c2884f) (leaf 0x12d653278)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ae27c4c897) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xeb5cf252)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1478de)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x11de34270)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x19a2b44680d) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x105e04406)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x1776e75cc)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x139e6c280)) (leaf 0x202384688a1)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(prev h 13 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 27 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(start h 6 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(inc h 21 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 51 1 (by decide))⟩,(conC h 6 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 16 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(pinD h 46 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 31 3 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(prev h 24 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 39 3 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xd7da8248)) (leaf 0x17e27c4b88f)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x13de74282)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x10a60d418)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x181efc2a8)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xf0dda256)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1498e2)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13a844)) (leaf 0x1aa3144a855)) (.fork (leaf 0x11018f) (leaf 0xb8d6a236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0xe35bf24e)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x148e8a512)) (leaf 0x1f63ac5586b))) (.fork (.fork (.fork (leaf 0x1021041c831) (leaf 0x114e22442)) (leaf 0x1da3344684d)) (.fork (leaf 0x12622c41803) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xff5f725e)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x14e86c)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x13365f27c)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1b22644a889) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 11 3 (by decide))⟩,(up h 79 [75, 71, 95] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 18 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 14 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 43 5 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 64] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 22 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 37 4 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x12681c)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x142e7e4fa)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x10fe18268)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x2b5)) (leaf 0xf61cc2d853)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xf95eb25a)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x161ebc576)) (leaf 0x1f63cc7587b))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x13c8c8)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xe95cb252)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xd219431845) (leaf 0x14fe9828c)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x11be3026e)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19a2744888d) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x131832)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x1518f2)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13866927e)) (leaf 0x2023846f8d9)) (.fork (leaf 0x1422744d895) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 27 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(start h 2 (by decide))⟩,(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 20 7 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 50 6 (by decide))⟩,(up h 125 [121, 117, 61] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 16 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 45 5 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 38 7 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0xdbdb024a)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xf616c2581b) (leaf 0x140e7a284)) (leaf 0x1ce38c53867))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x10d613266)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1887092ac)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xf4de2258)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x15e6b5294)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0x19616c2784b) (leaf 0x13b846)) (leaf 0x1ee35c63897)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xe65c5388)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x14c691520)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x117e2826c)) (leaf 0x1a233464851)) (.fork (leaf 0x15226444809) (leaf 0x1ea3cc5a8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1025fd260)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x16fed829e)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13f8ce)) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1b62744d893) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(inc h 12 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(inc h 41 3 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 26 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 19 5 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 101] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 107 [99, 123, 75] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 15 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 44 5 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 29 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 23 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(inc h 54 6 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xe05b9370)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x145e84506)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x111e1c436)) (leaf 0x1d6334658c3)) (.fork (leaf 0xfe1ec3985b) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xfc5f13e0)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x165ec4298)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x12f65727a)) (leaf 0x1b235c4c859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11f80e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xed5d3254)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xd219422825) (leaf 0x1546a128e)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x11fe38270)) (leaf 0x1b635c698c3)) (.fork (leaf 0x10f18d) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x132834)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x17aeee2a4)) (leaf 0xda1341680d))) (.fork (.fork (.fork (leaf 0xf21642a849) (leaf 0x13ae6e4da)) (leaf 0x1ce394718c3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 13 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 21 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 17 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 39 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x339e24e849b181133962c38ce499b7174466d4ce58b0a3022671c0ff0d9933865f28bed1819337e29786da97cf2f9c6064cdd85221c941494cdb8bb2178c36c81df04513366495813b125932ce65986d899af1b5c66b87270385335e0e386d699ab11843654cd386121b72668c5150aa5333e0c8818b180d333603083b30db1332e146829517160ac46054cc98d9a030c1718c5097e716845f985a6998f030c14f4cc58a561682661c5a90ec6169a660c0f90d9932fe3088613181132f61fd86c699770cb41824cb986621a7c3684cb18b6232c265bc241045232d60f481eb180d32ce6528597196316d46064caf87fe1b1a656c32d065e1302655c6910d060c32654c56d0ae23022653c2410d8d329636c859317ee165a651c1e103ba301a650c6c70492327e02e8090993b1b1c12480610121326e0f381e5180d32660e581d11815325e5958b3a98af315c4c64c9598ae262a649cc571311324662b8986991f315c4c24c3d987a228a646cc3d1141322e61e889e991330f444e4c87987a226a61bcc371129321661b8892990730dc4484c81986e223a63fcc37111930ee61d887698fb30ec43a4c7b987621ca63ccc3b10e131de61d886e98eb313c4334c7398722052638cc39102531be61c881098db30e44074c6b988a1fca61fcc3f0fc531a661f87e0988331043ea4c3598821f4a625c7c5189630d43db4c6798961eca632c6c50715318e362838898c31b041bd4c5f8d820de262ec2390451316e28e862d0a7531664cf852f1341315e4c08c151305315643c844110f5314e26484cb099a133c60685610aca1ba2628c0f50d992f1e02e80589863185430b8c0896b31b540d28b59035930ae3f587ed185b0ec43674c3b90d6304c4364c379112222c619cc330896113436880c90db530ce36680c5018e1b4422786da985f21e4387887a987b225c60d889898870f943694c4990b2215c417870b1061313e627884510a9313e6278c491872205c623880918861fe461f87e9187a30bc6198c37187630b46158b39166e1de2615cc2b0f0d30b66168794987730ec3cf4c37986e1eb2619cc330f7930be61787cc987b30f43ed4c499872311c6228c3f188220ac416881b102a201440387fd0fea1f8c3ea8c49186a30c43da87b70f621e945e387a298931f1462487c0989f30e46238c451082210c4178831189a209c40a88070fe61fac38287ec989b20c441788190e12206a625cc4b0f42303c3d14c4b98621e92624c40d0d9130e64058c191019311e6228c430fed31166228c47187230d461887c70f921f043da87b70f621e945e287a2988f31043eb4c45987e1f92621cc43188230f43ec4c43987e1f9a620c7cf182e1f4261fc7dd18221f7a61ecc2f18721f2a617cc33185e1eea619cc3718661eaa61bcc3b186e1e7261dcc3b187a2cdc59a8776987b30ac3c24c3b985a1e4a61ccc2f186a1ee2617cc33185e1ea2619cc3718661e6a61bcc3718722cd45998774987330ac3c14c37985a1e4261acc2f18621e9a617cc33185e1e62619cc33186a2ccc5988772986b30ac3c04c33985a1e3a618cc2f0f2e30c46198b2f165a1dba619cc2b0ef930c6616878a985f30bc6188b31165e1dc2618cc2b0efd30be3c68c2d8d861e22615c6bf0ef530a6004873f0015309e004873d00153096004873b0015308e00487390015308600487310015307e004871f0015307600286f9000d306e00286f7000d306600286f5000d305e00286f3000d305600086f10005304e00086ef0005304600086ed0005303e00086eb0005303636286c10dc9302e36186bf0dc5302636086c50dc1301e35f86c30dbd30162fb800a980717d40054c018be6002a5ffc5f100152ff62f7800a97f714e40034bf98a6e001a5fbc535000d2fd6299800697e714c40034bf18a16002a5f7c457000d2fb622a800697d7114c0034be988a2001a5f3c3d3000d2f961e8800697c70f3c0034be1879a001a5efc3cb000d2f761e4800697b70f1c0034bd9878a001a5ebc39d000d2f561cd800697a70e640034bd1872e001a5e7c395000d2f361c9800697970e440034bc986d2000a5e3c36700052f161b280029787001c1b180049783001c1b08004977f001c1af8004977b001c1ae80049777001c1ad80049773001c1ac8004976f000c1ab8000976b000c1aa80009767000c1a980009763000c1a88000975f000c1a78000975b00241a6800a97570d240044ba9867200225d3c33700112e960c38004974706140024ba1830600125cfc18100092e760bf8004973705f40024b9982f600125cbc17900092e560bb8004972705d40024b91829e00225c7c0d500092e360698004971703440024b89819e00125c3c0cd00092e160658004970702ac0004b81815200025bfc07700092df603a800496f701cc0024b7980e200125bbc06f00092dd6036800496e701ac0024b7180d200125b7c06700092db6032800496d7015c0004b6980aa00025b3c05300012d96028800096c7013c0004b61809a00025afc04900092d76023800496b701140024b59808600125abc04100092d5601f800496a700f40024b51807600125a7c01f00012d36002801d000d2d2e002801b000d2d260028019000d2d1e0028017000d2d160028015000d2d0e0028013000d2d06000801100052cfe000800f00052cf6000800d0005) (q (ReplayFast.packedGroup 6 0x316a614c2e51852094c1a0834a9cdb1b1c1fc8745195d39ae36784b90e8e12da734cc1b056602ec08180b301ad399e36e830d0e5e0c22732c30d0db9398e18286dc9cc30c3c36e4e5f853e1b6a72ec4c30da1396e25f86d09cb312d43674e5789661b3a72ac4c10da1394e25e86d09ca307c436c4e4f982a1432726cc230cd5392e31386da984b30943504e49983a14ea723c6250db5309e61383469c8b02543634e4387ee1b1a720c3f50d8d38fe1fc86c69c7b13943694e3b98320f5271cc5990db138de2ca86d89c6b30540a84e338b2e1b62610cc210bf138c62ac86d49c5f155c36a4e2d982602b2715c1ef0db138a60f986d89c4f07d436c4e2583f21b62711cc2104ad38860fb86d89c3f304402c4e1d811e1b1a70dc0910d8d386604986c69c2f025c3634e15834a1b52709cc0f0041384607d86cc9c1f068c36a4e0d983a0622705c2a10db5382615486da9c0f0a9c36d4e05854a1b6a701cc1b01ad380661182f09bff03dc3664dfd81e21b2a6fdc0eb0d9537e660b804a9bef039c3654df581da1b2a6f9c0ef0d9537c609986d09bdf04d43684ded82621b426f5c1370da137a60d686d49bcf06ac36a4de5834e1b526f1c5530da9378661386ba9bbf155436a4ddd83921b5a6edc1c10dad376633886dc9baf19d436e4dd598521af26e9c66d0db9374625886ce9b9f19dc36e4dcd8ce61b726e5c66f0db9372618386dc9b8f10643644dc598220e7a6e1c41d0d91370620986c89b7f106c3644d7b882a1b226dec4170d9130fe018802f0daa0ddc3654c7b98f630fc4308863189236f461f88611892215c42c8863084e211c42588351af62064621881a9b7b1b1c422884b106a35ec40c807d103530fe4228c3e9b7729146968a469b731b4c3ab84e49b6f03a43654db58d8e13b41d78cbc9b671b3405c810319c536c646c847f11b536be5ae8c0a9aef35dc3e14c3f987e213a675cceb15fd36b66758afc985730ac3f74d639ac61ffa6d5cad915b636ac17586da9b572b643348ada9b5327cc0e989f49b4f24ac268892c9b4b29142db8a469b4717a43644b9b8daa06945cd81a69b43328c6cfc23d045d367660e8c0a9b37259c62689649b3324e449d892b125a247c38e89169b2f12ec3684d95844e1c1c1184d9383521b526c8c0c3054d363e36a81ad0dfa06a26c6ccb50621362e36881371ace0a9c5b88d409b1303f43664d878cfa19ec3744d858d061a1c36c81630519360e2d985af0dd136062b78573197732ec36e4d7f846609441184d7d85ce03741644c4b88ba118c6044c758d6e0df2626c6d30a0e1b2261cc2550d92311e1e08412988b1b545e98bd70aa1313e10085b70db131c60e286d698e711ac2368c0898770a8c36d4c37887212c261ec5790aea3022617c9f303b627d26bccd79185e30f461b8c7d110e30ec6398c71189e31146238c3910ce21a46268c751036206442c88570fd61fb403f83ef0d8d31d63f9880718ea206c42c87fd08061b2263ac8151006204c414883d108a2142638cc71104631d4624883898e731d46248c73107a214c6278868985f35a44574d79918623046bc88b1185e22ca6bccc7d110632146468c419ad222b263ecc7d188230fc4298d7918e620fa620c865187e21144274c3f9af220ec41c8c4d1af731bc40f4d7998de31c44124c6f98de35e46bd8c3f188235dc6254d7b98561fc26bccd63100135de36b8d770d921f041c387be9aef1b343e080390f7d35d64b98c1f12e935ce4d68c1d135d35c636b89bb033e26f26b7c6c914ea17b453b4d6d959e34dc5684ceb99d62bec18e8af899d733ac36e4c6b9636309c58e4d6b964630a45924c7398e220a46398d63188e2012638cc711ad630ac6354d6b9ac6200a615c7eb0d9e1fb46158ccd0d8d35a6452846f0da5316636b89a1133e31640b986da9acf04bc3684d65887e12c26b1c7fb1a121ff26b0cc191815357e2eb85d30dd1356660a81931ab135761d083a5074e1b1c36c831b047a356e0ad81f09ab305640a84d57896e1b3a691c6c7048608e46918cbc9aab2ad415f8ab69aa72ad415b8ab69aa3164436c4d4f895e1b3a6a6c30b0db9352e36e86950c1219b26a4c6050c0e30226a3c6c9082e2f6c6a2c42118192e8e36a81ad16b20a541468ba31716302a6a1c3fd0d8d350615882b318152e9e2af856918192ea660e8ba9174e06225edc6c9082e2f6c2094d3f8b261b6269ec435086e1ba269dc62f0c5618a43168c0d086210cc3744d39956a18c455b4d3785b6197c36a4cdd8166337269ac92b028624b2699c3a307ed34c61ed85c699d72be457d8ceb0d0a1b62697c6d30a0212642724d2d8b7e16ec6064d2b8e2203ea694c3d90d661392693cce50cd93496306860b1811348e1d586d89a4314fc2a94d1f83861b5a68ec8df11e9346e34a85851a3314ac68bc5ab0e92169268ac59b0db133de12d8cf69a2716ac3a585a89a230b043734d0f95c6308c5724d0d956a2adc31b86391819342e606851b0b3534261e186c89a0f285c5164d05950230845414cfb960a33ea681c72d0619340626286d099ff09841834cfd8da60f8c35884e499d333a45874cfb99d22c32677ccef0db133e631586290dd133de18d830e99eb188c36d4cf388c21b2a678c3d7073d33be0fa872503ed33b655a82b5156d33ae57c832315f533a65848c251615) (ReplayFast.packedGroup 6 0xabc79c4bdf8b562f7c2d04f5b9256134c4964dd99b9a1db46ec4f5389923d4a786c6d109963c327accccd075e386a7abc85910ae02740518c0a9eab043c7004f53899e1ba27a8ca291e9f28f45284f4d80b6387a7a5ca5114c13d2601b8ee49e8f05c471a4f459962169a7a1c23d04513d0654f8f3f955a2aea79ecc4f18153cee7458d6f19d23a346468cfb18f53ce615686e69e6f13346064f339e661b6a79ac22d0e5608a25f3c909123d2fce36483c10b4e2fcc5f38dc69e670ab416e8e069e6313341dc8e549e5f0e846e24f2d8da2110c2658e5c9e572fbc5f58e5c9e531484793cde317aa38c2685c6d9196632c41d68d0a9e4b1b2420f83b71b8d3c8e1668d7c9e431b64290868f1a7d3c7e1de8dc49e3b1b1c2ec83711e371b1c1d784f31c853c66368844907821a6c6cb4f178d220c8c36c4ef19de21b42691c12102463142653cca70482107c6914f1580f201ec6034f1396f62ddc70b4f1184ee0a1c7304def9be21c446f74f0f80f201ec76b4f0d888a3972785c61518e53c2632a86509e0f1b1c01380a31c3137f63658dfb0e1a37f2782c0a7014a1b9a781c6c71a7a3bb41b68e6c9e03117c22d8c089dff097c12e8c069dfb186436e826d0c1e1b6a77dc0d91c593be66f287231bcd3b1e36c83a50d1e1b642908ec69def1b1c1d5841f1979395e21e8e569deb17fc3008c089de7145c7274ef1876a1334777cd010ea63952776c62d0c5e3032616cc2d0d8d3bae6268e3c9a571b346958cc09dd3052c0a686e69dcf055c71a4ee5804601ec06d8e1299ef33dc36e4ca189e213b4363807919413b8e08c8117180d3b8636a80251da53b7e0ad8e349dbb13f42738e3c9db7052471e4ed9817e38b276bc26b04d2301a6fbcdf70e2a36da76ac103020e302a769c6d502c60b6470a4ed186360c42767c6cb0056041c6fa4ecd87ce3712765c24f0bb61b62764c1650a461b52763c6d90b9634fa762c4590da53b0e363809d00be3912615ca9114da30aa760ca4914b533ae5108a3a98d7288451a4d6d93f2283a6b4cd7113c539e64e789e29ae7273c4f44d759aea35ca740c93112893246498894a991f39dc48d4c8b920a246a73fc905124131de63b88f4990f321c4684d9b916e2342742cc8711953a2645b88ca9d0f3a1c7448a4a9d0f3a0c7438a369d073a0c7428a229d0731647418a1098b331646cd89fa98b335c462c89e49ae335c473f8c8b191e265a6b8cd7113a139fe73f8c911d02257273fce7d1cfe251a73ece7b1cfa24ca73dce771cf6247273bce771cf2241a73bcc771cee23da63bcc7f18ee238263fcc8718fe23325e3cc11167e326c5e34c87990e35a445c4cf18b0e0e846088495077a33c2637c6b9071d31f663e8c6e9ac731f44258d631ada217a643cc7d190e31ac4264d0f9a1e33aa747cd0f1d1d3a2e7458e8e9d7f2acc5604ebd95622b0275dcab3157d3ae65588abe9d6f2a5c5524eb5952e2a8a759ca6518693ac65218a569d5f290452b4ead94862952755ca4114a93aa650b8a2e9d4f28645164ea593de2812751c9f1140d3a8663c89da98af254462b4e9f92a6315a74ec92912793a6e493893c9d3324a449f4e9791fa24426bccd7911d93a566bc88ea98df212c6434c7d98fa31bc4104c7d903a20da64bcb13192d31ee5888c96990b2c4c58b4c8d96222c5a749ce9311a9310674988d29af33a4c6bc88d69913322445d4e939d2631046468c8518f631f44424e93991222fa748cc891179325e58a8c9699d32c1c6744ceb95ee33aa747caf519d536b65798dac9d1b2bc46d64d0f959a343a745cacb1a1d35de5648d769adf2b1c6bb4c67958a319a61aca73186931a65388c689a0b29bc6828d6f14f534166828a869d1328cc743ca1f1d0b2834741c9f71b37278462ccd71139931e64ce8c789903266c6404c839332320a6b9c995191535c66478d711ae6264c62c89a29ae735cc4d84d719ae226fa62bc96318ad32564b08c949927257c6494d7592b63242647ce81191e35d44ac8d9b12d135d66ba89769d03250c73fc92f1cfb246473dc9031cf323cc73bc8dd18ef232463fcd691169321e42e8d629ad335b46b48c8718fe21f442d8c769ad335a44534d6d909231ae40e883298db1ec46364d6b8f5e31b264bcc971ad631ac5904d6b9ad62ca264bcc971ada31ac58f4d6d9ad62c9a687cd0f15c235b456b4d0f9a1e2baa6bbcd7715be35b456a4d779a1e2ba2633cc6715ba35b45694c679a1e2b9a61acc351ade29fa61acd05151531a66348d6f14f931a66828a88985730ac6b78a78985734145424c7998f230ac62c89aa985735cc4dc4c799ae2271a640cc8118f231644d44c799ae626da640cd711389320e6418c8118b2269a640cd731369320e6b889c29917322c6418c591349320e6b989b2991735c44e04c5798ae322c6cd8970991735d44bf4c95992a322c6cd896e991735d44be4c939926322c6cd896c991735d44bd4c919922322c6cd896a991735d44bc4c899912322c63d8881190532266b488aa9ac7358c6448c8118f221fa6b1cd69115131b66368d63185631a461a8c671aed39d61b98c3f0d8d39ce535824314d139c62f686c89a5331346944d3b9826097c05880ac9abb07a46ae4d858d02361266ec2b319b934f6314862b1a7a34ea737cc1502b209740a84d338d8e0f746994c5b983a))) (q (ReplayFast.packedGroup 6 0x41963589006a0c70ebc290868f0b39418629086d4a0bf29846344dd98dba15bc341848b1bb1416e2b7905aa0bb2ec42b6852b2081416e618900d8d06122c806505984c609946034c4380fa310c36350579ce63ad282acd390db5414e63f8c771a3a3ddc462504ba096369436c4feb9fd60e1c3665051949a413e7f18a5d1a0937be6f786d0a09b1b1c65e87411a85412e5228207148d41265a58b491eae1b1c7e686c8a08f14043645045947a3d2e7a58c68a08733b468686da9deb3bd42898e4ea083352481fc5191c9d40f64fa89f303b21b5a760cec118a940ee2a28c72a0731b4c71e85010d9140de2e685c6a06b39543a88e5a9e2f3c5c36750338db60acc05e8c3a9e5f12241df8f2ea0430f7c1d084892041385e70b86c6a063067c36b502f9e72026c0508d40a05b2e84605502b8da224546d39029923e24d27a0cfe11e81409e55d8d6e9f3b3e7436c4d359a6a33643734e079cbe2e6470350258da23e845f48bf2a04715fc2c18c08a043160c1df8dc4a03f07940ab818b1f25366649d8d99122a247a688c2b90dcd355655a8ab71aaa344266fc92b1c8a24b27f4cfe919bd407636a8d930e4237927faccbf1fe9406e05a84410d95400615a82c30db6302c31b9000a033294455d8a61155a31a480bcfe1153d378627786611bc1405636d82e31c0d404e15d86310db5404636c81612015403e24c900d8d2e19e2805c6d91c4a1c0c71450098a02365a616c4ed075e390a666cccd1859401e24886830cf1401664c8de8a0071a0c6e85001982e30327ffc52b1c9d3ff634086789ff714ac7fd4ef38a7a3bca7fdc52d1cbd3fe61f686c89fef17f47fac6950cf13c9e2fe869519ca19e2718ce311e4e2fec6064ff387d23c7a5bace1b16ea38627f8c8d911b6044c08a8c0a9a8b107c6a24b899b6e2e246fd4fef8daa05746f44fed974a302a67fc6dd063633fa7f5c0390dad3ed65548eb91d1633a47b18aad157635bc7468cfb0d5e3ed27f4c1730dad30ae4228c7c9d671b3405d81031c213e262ea85e10dd13e6e36c8f9b1c6d36ae6d58f88991331b446386cd0d9622cc7bb8c89119e238a7b1cdab1ec53cee6d58f3a9ce739cc7594c5598aa39cc6154c679b56319a682ce731a093a466368e909aeb3d746ba4d7198da3d747b08d7113d1320e7ae8c829cfb31b47b08e7d129532067ae8c809d433d747504c4198da31027f3cc6d1911321e7b08c6d190d3a4e6368e929d073d847ae8c6d1d0628d26b4cf6118da3d746b44c8f98da3d846474e7b98da3d8473d4c599ec231b47ae8c59141d3a167b08c6d1d093f967b08c6d1cfa251263bcc6d1ec231da63fcc6d1ec231fa63ecc6d1ec231f273bcc6d1ec239dc4904e979d2a3a5a745cdab1d15343e6d58d0e9d1f36ac7474d779b5635da6b7cdab1add3ade62a8eb69d6b315475a4c699ce631a261ace7314ce30d27f1cc5515253f8662a8a949fbf0f741f08c089fbb17846f04ec99d92059c36c4fdb87ba0f846184fd9818637aa7ebcd9911fe24227eac6c9177a0e0c6a34e4589aa134c6064e179c2e1bec7224e339c6e1d847194fd38af615f46044b9d973a302a7cec5cd1f39333666686ce9fa3064c0cb8c069f9f1b7424c86971ba53f3642c842710ad34be36987551a5d3f2e55a8fa9156d3f267b08c6d18fe347463b8db1118d3f1e0e681cf0dcd377664c816d1bb93f160618d889f87277c36b8a0114063f066d489e71392274a7dfcc551ce62a644ef86d713aa279c5018a15145228f45288a6118d22a5454f8fbb15362a4c6828a5d149a28e45128a131f7b27f44ff8da9139239e27ddcdab155e2f6475f8e8f1ade3ee66748e8d19f63ed2729ce530eba365a765c2311e6a066478a4d79868a1b7435686d29f6718c415e86da9f03195c3284e9598da3a547c088c51ad63ecc6bc4f81988235e26b5cf77116131565468efd151d31b643c887b18da31543674c6d816a1b2a6d5cdab0dad3d867b08c6d1cea35aa7b0c6cb1ec231b47c086c706ea35aa7b0c6d51ad600cc6364f5d9eba3d8436c4e7394d629a47db8e731d961b527dbcf910d8d3ed658c8c969f6732247494fb187d20eec6e24faf9b6222ca7d6c2e11cbd3eae4ef89e69f53190c3208c0c9f4f143c2938e4e9e633cc43684fa58d56180c33c4fa38d2e1a7c7304fa19b8e2f346e04dd98dba1a5c6ec4f9f884610943744f9d875e34fa7cdc7451a293e6617182c89caf1b3c2658e569aaf1b3c265843d1aad3e5e327864d1ba53e560ad8f9297db37445f68e589f2705bc71a4f919f22178c12586d49f23177c36c4f8f804a384a5eacbd717aa39027c6c3c1098d3e2e0ea8c0a9e9b018c7a64bdd97ba2f946bd4f89955e3afc79d8bd995762af46768aa715552f865f08bd91af53e1e5558ab89f0b236408888da9f0736c44638e889ac70c846134c49944a28e45264c7d98fa31246b14f819ad630fc6364f7f93fa3df64e989e69ef7236424188da9ef32ad43218ab69eef236408588da9eeb1b2c6058ed5004e37f261dc6db18761c9c7034f7395362aaa7b8c8d90902236a7b7c90112113db630a8f6a97d339545f48d9697c734545f18d3e9ed714547274f69833a06646034f6796ca301a7b2ca1d14493d8e36d8aa919da3ae45568abb1e753d864c7816713213d7e6a08e049d9729a47658a6a9ebb263c76489909e73) (q (ReplayFast.packedGroup 6 0x17347215093877e424a7d7ce851f5d44161ec86c899073ae480b8c829e430ebc79051038bb214846f1510197ae302a743c6d30d5a36e2853c56f214d3ebe68e8faf21c53ef64ef86d713aa279c7de4dd58bd63752641caad15362aec5558c831f7131b628c8d3e9fab35147ea83831ec31d246e14f5da0e231562f485c6a0a724ac49a50d19832303287ad0e721ea32f27d9cd691ad943b628c8f9c96ab215c8248b551815423e1e0869b211d3a367468cfa9ccb1b7418983271cc943ae87590ed1f6542be87690ae9ec743b463c8f62a1c7438c86890529d2743ac86890e31d2631547ae8f6118da3a1c52d4fb5a1da3ed26d5d0ed1b553eee8768fba9f7f43b48758fbe9f93438c8688fc8a1ff43b47b14f3ba1da3cea6b6d0eb1ad935c687190d11d2635c273ed0d121c639f2754d0eb1d51341e8758d06990f43446434e83a1d643448718e931d0535a686890e31ad1323e86890e3191d39ee86890e31cf53a168688e849fcb43448718fe498ef43448718c7698ff434463f4c7da1a231f268ed0e31a3939de87190d11ced3a5e8718e969d2b438c74a88fd122533a68768ce899f743b467d50fda1d6284a87dd0e311f52fd687188f8a1ef43ac50a4f218bb23c826dac6d509da36d487b8e6c97ab2f546588c0d17ea38e2730c6dd1cc21c6c6e450f987b235142004ce197da32ca652cca519c13cde2658f36a1ef39d487acf911c29316687190eb21a2277c62c4fb9a1da3a3c7dc4fa99dfa18247cc86daa027404c60c8fa8992332446494db78d9600b46db50f39d9238aa707c7291c1d36de36580b105b236da878cba5171f2e3c6054e2d816e02bc71650ef8daa0b6470750eda1da1b6c580869d160543b65809075160543ae50490eb141215cc50550eb8db2078c5054d99924a3662874c6dd0d5a18246eb50e7997a1d0c6574e2f87b21b225ebc4d102821b42622c6d5188a2f5c3b28e2e99c3129c6da8e4317a63382872c46901be1b3276cc0b11db1438e477909911e13f5e368891712463f5a870c6dd0636077c6e44cff8dba0d0c0ef8cfea18b1b748628e6296b72d6c605501d8056074480e4b4f82c641645a78e14a1bf405c5564e819d0235d286ec16321b939d673a80330d95437618d8294a1b7058c14550d9925604fc49650d7828223fc49689092051435660490231c9d434e86886c9108a3f3463f4c2b9856434640c8c431035433e485891f2151426684c86d2a19b3e4465e50cb9fc627aa6a8c6d90bb20ebc6a850c98636098467f871b1cc1431e29f85431811431639a8d4ca18712342478c08a1831b646a887691c6d391e1e085ac99eb33d43b18e4696bb094411b822a9e331b442848f1896ab2d545ae8d92a0f708d483d4db98da613b46dc50bf8da612446dc50bd992624d44a450bb971a302a6e7cdcf1ba542e605982b3051542de058828c96f339445bc8e2499273a4c6494d759d2635d264ace9319293a7e7498e9e98af3a4c62b4d699d2635a262cce9318b142d618d825b0529373e3af8dcea1670f6c2e885c6a163074c6f250af954e1b6c63c8aad1b563afc54d8f3b153234e455d4f41862a0c6484a4b6796ce2da46b34ea781860aaa7d9c9d313da3ecc7518a151d4e28a47558a3d20ae294475c905f1e823cea7d9c9ed1f853dbe49c8d991b4e3dba809d0131f66302a722ce450d9d42b646c848511b542ae7ad86cea15324dc47f8c8a9f172ad455b8639200130be4f989f5185e3e2a853c67f1fed406e80d86ce97172e2c14a4f9b8db216c47cd4fad9f5a1b6a5d3c9f3174e27d277bc6db05d2331a6a1c6c71a861d0477b4e9392ae34444aa4eb79d6e3a4c85288ce9d273a4c47350a591b2236c46387191189400655a9001156d41ce83986d6a147077c7a150a1885210bc606509f87b21b22710c3c11f412e5e5c98b971c4142765d28b9f1c41327e3638c071e2a327a84dc16b1c69331e36d832d198d426624986cea12f0f9c1f58c08a12b042408286e6a1270e8c6e250918dd2133c3448e58a11f16843b385a2a11b17148188228a1171b5411c816316b14226528905f202d421e4598d9b0d96238c4728f77118a3a22842c2430da941e60c69078a107145461e8e4ea1031614662507f9b4a29327f5cfeb0d913e6e28f8f9aa0fb32c460685290b5541ee11f86e6a0f308e41184d438d8e0eac20f8d4299072ae46bb4e999836351274ece9d1d3224ac4968923122e1c7448a4fe193e627d46d485670da9362e6c586da9ce739cc7f04c35986a3f8275acc351d69324e6498c82988331044734eb79d2623a27f0cfe11d6d31e67f08aa09a0b34145248a5e990332047ae8c7913b941de64089d89fc732044eb4d059a0a3f8a634ca6318d141ce83986db0cce0bbc36650758d3e0cd4368507385d61b5a688cd110d9e13e40a486c69a231b2c27a86ce9deb149c77a5041976a41027cac19903ba3e52832c57720c9418e2ec9062a0bb2ed482e500d8ade40327eacbbb1fa93db629f8f6c9b7b0f6427e84231b793b7676e86d2978f123c1d28ecc9b231b6c1968d90967b2cf45e3501f84d2407a7f9c5831fe5354e55a8ab71aa63442800c2c5200138ce71986d89df33be436a4d9b9d22366a729ce530da141c62a38545181141be34a8dcea0db148432b8de2a0d70b5416886e69b9b1a0c6e650698d2e3732833c4911b95) (ReplayFast.packedGroup 6 0x422684490fea23b1ad41f6911c97db2fb4367517b9e2e1a0c7304e338d1e38ca648cc9122f639f2719c3ad1c652f8e5f18e311a293f565dd8fd4a3c7293463451e1a0ee27aa8efca4f18d145fe8bf8ba697db0ebc2768bec9a0b31ac6824f2d8da2110c2658f2c97ff2ffc6e04d018e963402735c4871e6e39aa829ce7f233531ee28c8ffe991b323463d4ea994a2293482f8ea89ee33dc48294f2d9a021d2c796502ba05644d28eec8592142215a8edc6c70bb20dac61651d98e6e372261bc6cf091a13b461b51d79dca32da8eacc7d1d11474e50090faa3a328c463551cf996a32ea8ced19d14493c1642c8f0510ad47366348c349d53413c7b14c819392435a854ca3f14a13eae7d59152a1af35cc87e89df1cf13dc648b86d11ee2435c854509387ba424a7d2c6971f4944b663c8aad19da2aec75f912c9f2707a47c94e3b981a32c471d4ca58db2128465250838a7a2edc8414ef597622ed477a4e9f9d3e320262bcc5719013a8674f8ea0990b315c7504ce999d23212646cce9191943de87b8ea89aeb43dc51550fba1ee28a2620cc4121f53ade75b90fa992b253c64a4bf591ca2fd25a7cb4f0da92f565ea86d8a2db45b436e515ba2b61b4a8c3d1870da5443688686c6a03b407436a504197624102622c25901ba0b347cc51a5a34a1b4a8aac57922a93b661328ed8984f0cec6135189a3121b4a790cf210db1439e87386c699eb33d436d4bd397a631127cac25d1f293db62bd8f6c9b7b36f43644c659fd63192631cfeb18c543c65bf90f0a35b46b46ba51b19a4a46c264dd0591935472e2239008a32700b41209192a2f3216442b91791ead47260ef823d1e69411e8239188a0131b441e09008a38f05a471a51c5822e04647e851c38a023e828dacaef2369470606d80d9180d3f967f28d74a0bb41746395125a24a2ad28dfc633156d46f655d8aef225946de0f591b6a377359c5b88deaa373009482c51b7996a416476c50cf926a32428cbc1df232d466e8cd90cea36b28fc528905f186a42bc8d9d04f149a324e5188a389c9332c47768e4918193f563648bbd1fa931760ef8c5c9cfb39f46494c2d985a1b1a64dc31b19363982725ceed1c95451e52891469a8f28c451e511d8bd244727b0c6c91a8a3d846a34f3f9d723cfa8d8d0c7222a30228d7d0591cc1418e65890629a3b347473f5143947229448a151ad91fe3f928d5c1df20f134c635585410bd234c27aec5cd07b63d72724c5290a3e39228d4c6d10d360f0428484491ca53d46500901721ee3d4482f51a78c3e18747294df59be61bec6fa4c8999122fd2843d08717e943f64ff90fca2c3195c235846d218e45828d2c3d90a02456a8d1c6dd186246128d0d01721fd467e77e825b230946764e99162a33745ec49a51998d9a231c7bb8c58a32f08e41175195a0be413c61a8f629fbb1a8c32d84f71fb9464e64c81ae989329444f3905f13fa30d46248f62a1af347460e90d71fe1454642c885722a23d5a8c8c2950e1a0a3a8c7c4fd2311309e16b8317048a051c613518d84ca41647b48ee4a31700b416c82411fa206ba7b5c46b18e6431c7b551898eb638f28c3c75b22b5461636e86ad20cd460e7788f0d1819460629084390c35424684886cea2ff306c617517d9f3e439a8bdcda7122d358655a8ab71a1a0b141618d60a2f330748505177805643ba880c92b125a04fc8804ed981b23b628bac4211a19312687e8c49209d3dc648b893521523dc466f5173925624b466f8141027e3672897caad1f763afc54d8a991a7244ba70dc92b125a050409f8c9896cb2d9470d5171a0be405c7dd5123820a448a8b7cc79155945b682c90e0a2d70a4439a828aa2d3272c36a86d713be36a488b4f719ee2347265eccbd1c85459e36688c71eee39ea8b2c8b30d961b344638f77229d458e4f39152a2c335248a650eb9fc643aa8afc09f205d45764a68c94a2b7121c2768e3ca2b31b54016911296bf2d7c816515791c62fd27f7c1cb1fdd45561d28fb0a2a727f487e5151983642828a7ce891a393ec62448fb09c1b072c706514d8eb619428a5c75b1f0144968928ab6a287417c5269142a293415c8a3d05f224d40665008eab21ee415c5148eb9147a40628a2cd1d1215450e82790aea28334746454cfb970e37c27f0c9f313ea3f842b186e89b5b36b467d513f93aa279a89ed04f13a629344f38a39227727f487e8a24a27327cc0ea89f49f7b3ef487e5019a0323cea89bca3920a144d64a48c92a2671b5401581d11b2544c641786c70d9221147e68c8ea25f2aec896cd6f1f7144ae89586d49f0317ec7c04f7f9efe43f2895cde90dfe379a894cd370ca1449e75c90171e7f3cfc79d512585860b146055013956a404c55b5123828a37ea88cc5210cae446276cc1171db131be637837e97032e041465121956a0b1455b511fa22e31aa88ec5cb0a82171a6b6cc09178f0ef45e34d699ad231646b6911b9b522722803c6090d5a1a548035119887a186a88bce791ad9445628a8ffe9c6716d471951138daa090470a51118a3e186a833c6dd0d06419a864c6dd03be43226b2c6cf0d1e35925ebc92b17ae24b2887c4610da544361b684211cd9442e2948d16a127125c849510988c21b4a7d7c8c51f5e1b3265ecbd3197930de1d7868f186d3dfe4ef86d70daa272c6d48f7e9f233e442e68228a20f)))) (q (q (ReplayFast.packedGroup 6 0x36bc77c52718c0649c2612c68f099e170431e8c24a4ef36ec60b8f3c9cb31b3c34183af1cb142ee85d80bb181549d6672900ea4e741d434b8d02a0c732a483152718d02375a937ccdd249d418636a85cb20c149b687290730eb248826edc6dd0636096c6ed526b83be1b62934c6db065a096c8194ddd9bba302a79dc46123f21b2a91cca25147e3ac482b8eb924723cea933cb6f1bdd41be34a906f0ebe374a6a6d04f23a3474452751d98dba47646a6526584b6493e6058d41249d365e61980c31b2d498e04080871ca13c0678086caa4c312442768eeaa4bf11843654e5d8742439a7e2c6cd05c63f1265fccaf21ce39de73a86d4a0cf1b2c05981031be93f4e36e8fd320cd438e36e8ce51a953ebe6158fae9f933f2487186caa0eb41d434e86da9883310446c8eb71fce22cc458871711b5317e36a8e7518bd31863638c3f18c12f8e1208be2973b2e743634ca5895232926dacdb50d8d40fe81d903e992332443674f5d8ad63d7287ad0f50d8d31de63b8e76a46731dc91950f9977643e25dacbb5197d3e962c08fa4a08f310c82351198d1e4462625cbb71895372e5d78c72a44348843664e938bfe3a4a5f7cbeb17dd47ae8f586c6988f311c36451f9831e47e2719ce330db1398e23386d2a22b15b488a50078ade401a681c6dd1a06398a6ebc6dd1bae1dac6e55035a06a1b42922c18b2489358e0a38d629a031b446808e5c9b7f36fc3644f49833a3d227eec67d1fb93e4e1348f92a12715c48494bc78ae22f1a841cbb121053cf679e8a44a4bb1b5411c8ee0a0df41bc36e4d2797622edc36e86951a4d436e5a38b431fe12f7636d825b1b212f6e5ed8bdd09b6138c72c503f88da31cc2358c3d207d361678b86831b0a1b6439990da9e13198c78451a19532468292dced51be93fe67fc8eeaa4b31b5401592589bef37dc365525983a23be28a7cc1b1b753ebe7d7914ea4af3e8460650bb9b122d4c85d4e878da612447434e098db638243898e04a4ab161c2c28c730da5494e1308f229897312c3654b7796ee2db46f64b7f96fe2dcc6f65251847608cc79c524f82c2464279eca4720963cf28afc0dd0d9540be817915f01323502926c0c1180d2e7636c823d00ba492c70b8e2716fa2e72925c6d9047a0174728511d8ad644728f6d1ed0da548fe91f86daa4933fa47054b539b122d4c628520ba416491e38a8dfe9f073e0c8434b5f96f22d7c712524582de39ba921d1f30da5490636d8ed7247f05b477b523d8da23d4c2438eeea47728fc75890571d723a2c6748e8d1ade48e655d8aad202e417c71fcc9314a5485e90b86ce9cdb39b46578e3f199a3edc7284db98da60f646dc514f918a1b3436588b11b62453a91bc5b90b7a1ba28bbc6d503a245da65cccb90d2e398a749c5171ffd3a0e7418ec11d2648d66d28a1c972b1b6c5ca8c0aa137054c84d52339cee44d27fec4911ff9400e80186cea463119c369522f80ba385a5d1cb79174548b634085811fed48ae7088c331a5648a636885011ca5314e36680dd05ce48826edcddb0db9358e1268d62a437486c2ad8c529f073a4436688c7119e3e0a913c9091fae24947b7519b9ce217a411650858bb642126f9cd370cba37ca73bcc2b1d22233c8ab890b1cee466c3675123a2461b2a912cabb1f7335bc7dc4dc5891e37125f1c5db047a2f8a87ccbbd06de43e2648ce7b19212d6e48b8fe49beb37d43654b9382c23b527dcce8f1f723a348f98c8c9d8f1b642bc8ec69f6f091c7db4f8588c2037c3654c978bd2325a7f8c8d911b63fc43658db10d9a3e145c94b899bfa2e245ad52238dba1aac2c08d4a9a6317442c08d30a443041c01a8d2a9ac70b5c6b14d7795522a745558abd1aed44b6554912d0db5487e7388f24a43b431c8208c089e8b2fa47a2521b9ea615746294ddb865a334a5cacd4102da38225c2c6c70bb20dc472051b1995246c262ac56b18a92e1e5c38b8522d52e2e5c5828c9a3f347c5ca8ddaa41731349054f2b9a0e3aaa5f7cbef1a023caa90ccf150451485e1d28d64a42b13ec6c14c7b8bfe31ea685c6831a153ca679486d4a21732c48858c0ca42730cc67a4e6b887639aa6bdc3af1ac936fe6df874f1af541a636e849920d1335e1288cd6a02b1b6c0619014972704346054b9f973e2e4a908c0351a3d483e8b48a2697272e4c7054dcd8dba12446e6520d9e2a08ba614c333029a30a27c3ce712049429e24890a69aef3ee46bb86db155233b47c34d6d995235b2905cc3308ee31427c1cf83241335ac8ab52078d6a41c42e3520584a608aa901c1b313e63eaa900c0a11bf147fe7f58dc0a3fb1b4419680c31acd47ee1968ea69fb31b441968fd8a05324248149134a3f30b3c6be4f839b36455c7c18bf4988f14046234cbf997e3ffa8fbc6db01760acc61d51bfa37e2ad28fac603201d414e47f890920a61b3a8f9c3450d5a1b728f8c9351929472e368869b239547be363836f084238fa8edc6c707c2476a8f6c3d9230d47ae01682411c313bbe77786d0a0b71ab482d51e9968a47a26a8c7671aa147a65a18b471ee9479e50090f69d5328e475451e59d02369c3674e318d9e323c6d38e809bc7153c3285061a0c2378a73ed15321ff30bc60c8ba6a183147c860508995323ab451f9088992f0f042d351638dae277c6d491629f2706647c95089a0ae4222674cce9192d) (q (ReplayFast.packedGroup 6 0x23fc91353098b6214946894e938a7a15fc7494d2f8d6230ac36483ed1a5d42b64a0915c9edf3b546954d2f918e31047c192d9128234bc9804b5b9282231c62086d1122a2d6c6158c571f063dba943c8c71882322496c894118ae457494390aca60f23fc5f34f2f8b0e3cba976ce9d25d94c068ae8c56a5db4bb462b4f6f9ede45726cecc7d1d2142b6487890b1b314af636889151b4e4af286dcbd721b642b46ce4d8f82be363a96cce95121e3a7260fcce51f9d3dbe48789231edd402e61c822aa5d31b4c981c50123d92d6e48a86d11d2a3a6c74e8da7120224325a3cb4b169a2d1c83a869b1729468636d82591c1147967ca8f14a2bf11848af4d3b818234ea801c6cf075e400a73dce7b23c9411654c8ead20ae41148d0525f85323b7a68dcd1b0d8e0f64364520b8d9a3134619920aa32f06348cb4d1b8dae346c1a182610336497c23386cca4bf3c8c92f4ba38daa1b640b181df1745346e68d86c8a3cb47945ad4d1b8dae346c98186d5031a09040168ed30db2401c367530388c21b2a68dc3eb07ce11ac6048d1b182a33941f686ad1baa18249818695188646c4863846725d21b642308f09176a1b340ef823d0d963b2418d900b16f207f42dc82050d9e124433c8d87183e1b5c8e48f4905fa4b6460382d326014c0e98186d9200e1b3a981d30318861b241f691c90dad4c162358c08a6071b3c80382f305fe304436c924b02c61b54981846b218d4c0e98183eb0d914c0e9258ec918222ed463953018d9602c406c90b7172637d2720cceb20fd33ee5a280b322d643c467d4e199c3202cc6fb505388da1b4a8e1c6c9212e470a8b2c8c718823a54644890f1d3a30ac8b2890b1b32457474f8ea521ee28044f5907720a644d268cc56d1a312ed65db8ce517694a9e1e085e90b413f967408fe521564a9a8e8ca1d19d64742917c6c71e2a48ba5e9c6d506de2f4c7204ef18da2121c2808ef09cf33ddc36652178c0a1b3c6a490c3242d43f687e89df1cf14bfe6d98c98a5fb1b6c0b78ef69c8f1a6c72352fb8c52393297cc1ff03f6425297bc19506860b22780cbb1175e3c0297acbc31c89314616c86d902c642dc11c925d19462e8a6e6c6dd0ade3732923d24718a1446e4ef86d71d463a9488d8fe2a5e728e495bcfbd144948965569224a1671ad42f48541216611ac95b506da0da1b527d4c0dd059a3ea2978c4670da54bbe36688c51b624b3a976d22722b9441e36383e3220d348632b85171a414bae83a82f91ba54ba629f8e92a5cf0a0c1439112a5cb3edc79a52159dc632ea680c6d11a02140c90a4faf9f5e322a5b8cb710d99435629590d4a29f453c79e4b998d9a1b6c6c88cc717322d4a956d2ad14894b8e16c84610d95382636d816d05623822970c23d24313a8e75189df13d54b1e4228c7d210e4b1c8b284670da54b7e0d9918aa5bb23fc91352dba12646c2744cc2b1d114ae606192b8a5b30cec19f86e69cbf32b472f52d784f209fc6fa515b87c6456a96ac1df19ed4b4e2359022a0333f8c75289eb1a0e4062968d1cb204540a648b88ff128240a27b8cf71226940de2b59036a59f233c8ab52cd9fa24b2e1209218a59325048ae52c7a0a6250489a52c584de2ad26d7c05d1c3d49965a58b4d168e0c6c9324e199c322e6c6d75107a20e1b1a5c4ce1916ea2e22961c31b0dba1b3c245860925394b06369850123114afe292851321a94af64918938a527066c9494f7ba15a3dea95dc5cd24af0ebc2004b6b9a8a4a928f7cf8923dd319e8aa846b20e136b62a08f80a1773b5493e4b718172040c93e4fd9806a041c0804b538da2030c5a98fd923fa2dc485d506fa0de1b727e1c9df20ee27ac7518fc31a0e43ec51e8eb120ae3ae4528905f202e2ab455d8d6f1a1e32346d68c6715722aac54d904f149a2dac51c52a589da4a9295cd2b90d992f9636483c10a022f928fac6ad23e92f966f685e917ca495a5f4c6d10a020f045f452b985d2314295bc46d20454ad66d28f649f1b14047c651cfa39e1b728e3c155238d440e1b59102a4231b5c64c82e924223772881d1030da94a4e818818d2525379e0e58de6a5673fac839847d18a12dae4e98b6aa56323fc6484b7f8d9a49f45bf8ed4a55f39d47364dd58d3214143328dd4a4e349c436e4b6ba2c628925a7c6d90daa058c39a8b4f16d62d8c72852ada46e291a955c42125530dbc73652a7a1b245e26ced0d91b3a337a668c5d919a14a961d490e69f330b2c7cc4e438742390a951c5871e3d4a8630b8c3119ca3c7a94fd29d0d9e33c4618529d9e2e0c6c6eb529b8daa09240168ed2a5330b2c17382c89c571b6418f82031c5543d665f90f4a52f0e847f94d8b8da2030c6c55295997e3be2949d14b0da94a4623386cd23f2118436552178d9e13ac90b528f9462369451c8a51149a4a3682f904f186a44b2945c4610da54a2647f8e7f250f30ac8b2527f97ae49fa6f3c15d1bcd34be4638c411f06243c6cc8fd7121634bc8b25285944a45fc8a94d63867a358a941d0750d2a4312940c25b1e720a4a768c1df1da12e163638f1d09e60ebc3a68b84a4ff369c66f86d1182e436460551158c16445293ec6cd1b121c04671527b88c21b4a7f8c4610da5434630585450ca137b636483c10bd214041f68dc696df2dbc5bd8dec9ef73dec8688ff0a40b06349025279845639c48474daf96ea) (ReplayFast.packedGroup 6 0x233c9888a31269e2b0c6d293550da2245c9ac86ad0d6a29644a092ed22ba3a546208e9d13963a847f1935315de3ddc54c86d5189a1b5c4ef8da92572063486591e71d56415c7c78e61236e077c772917b0d9220bc48f8fcd1d0a45127c7c31b11fe2f9c8bdcaa714362a6451890cb23a628f4528914320be454c80b89e71e7e274c55a8ab7217a0b0c31b927ea6a7313436d92b90dad4d6623d88c71d2a21146ce88cf2622310474e89cb25da3a8448b86d10daa4d5416c8f771b4a0ebc54c934f158628c462684ed1fd64a2c45991d5228a247c9ac90070dae277c6d492b91d4a2a9c9ad8a5926a606348bd86d50dae06347f58c4d08f61b4495c8aa7122e3ddc42288c71b3a233c98891d5228a247c74a8c411d3a272c9768ea1153246dc0ef8ee51f1e286c364882f226232bc1058fcd18ee325492c8d611f8545ee8bd86c9081232fc6da8d93258a09d40b18ecf23ae286c8809131232945ee5778da51532272c36a8a3122f6398418d88ff1ba2286c8a0901b1a0e32547678eab20ae44929adc6c9252e11ac7ae512594362a9c54c8a312196474c51e8a512286417c8a9901713ce3cfc4e9912517ae433a9acc47b189a3fac36886db25721b5a9abcf8f236d4d5694586caa6a70f643645351972e32da9a7c34301c21b5494c86d6a5f31b640b1831b1c4a2de497c5341a28a4d02725cd7321f92f7e36d8bdf1c9532be5e68caea69b1a047934cbf805a32fa69ec6290c5634f47c48de0a2732f1c8d84db5a2b236d299bc9c913be1b5c47f8a1d2282325488d90cb1a0e4c844e98fc113ce4cdc91c8e8122a644e493f51ef81860ba492351d78d963b6416c931f23ae022c6fb50a598ae42928dfcab5156e46fc821863523dd317e48b891f0da247c464a90db220f23fc8a05239943a48e292bcbcd1796495a73ac02d1cea441a637c265216d318e6318c6f18bd32be5e58cae9c4b1b640b1831b1c49378e2a58de2a6971b640b1831b1ca14d2614d829d248d45de5778d1b15d944ce899820d22ed4d1e51293149d8b3b144598c2a98fb367463e88cf11663b1446353458d8e20bc7e68c86a39b28c46d28a3914a229348e64d059462369468251438db2286c6d28a2522854d0e6b48e40a1f723fc6b4528594a238fc82592849f83474c7e090faa683247c990533f86520c94373533d82c606ba8b1d16319014cee36d82e1234145c6513928e9c832a647208ceb209e294c54d9170a673250436686cb1eee32248a2928926414cde4e48d7321ae43ec91c4d0b9a161b62933c6cb059a419a5bdcb7b24cd39762768e5ca66b109c05186c6a667041c01a8df897b7274c5ed525789da495a998c31b1cc14cbe60490230a563bca94cc2612531400e367849120052e8e36a86d9063608e45d14b6b96d61b1a5fecbfd0b49396e4ea8d729bbf2f2c6ef4e419c824742702c6db1c161cdc7024de79bce1b52905c6c90bd20fb4710c5011c4140d672a90352416396a97bc2cf25ed2e9e5d386d51b521b5a617cc2f0dad4cb636e85851f9d4cae5a890f6a31f0f64274918ea5df30ac97788b2a633090498c53299ae6435c87d8a2526513d2e80b8f3d1e954ca6554923aa14b43ec5a8c9df13cd2d5e5ab8b511bfd46568f890cf1f85363e36a81cb1b1d364e36a81cb02be364a83fcceb14a641fc8ca50899392435c6b98a2521f642225fac15f225539de1ba8e76985730ac8ab8bf5214a3a22993c4670da5480676a920118154c966888dfca48f491c366532191fe4c843675323918e4752990d0bd226a369c48b9140972f063436b509da13a2e5c70552f9a5f23b5298fc18d0dad4c7636c81630636492a98dc32706563f1a888cc0d1dda444298cc0291df14c5e61a904f225d4c5651e8eb120ae38fc51c923b20be2ad455b912f0c72413c93b8a4ca6271b244228fcd1d094c468ab8d6b1e4144be63c912ea2fb45f4363530f8bca17242e3530da28235ac6454bfb8db21a3c71b4da39b4647fa5fbcbf717f6377a976d2b11fad38360af8e0c9fdb43745c58fec9997449475d8e8b19d23a346b78abb155a2a9c12d8cca96cb247c8f84b6996d22d92790cc7d22ae2fd485291d49aa3354436c4e799b3645144598db11cf222c26a8c5210d1e35447904e979d2e4bb2980ce7f25623a7495e9300a61739fc9588e9d1fae4c026c5cd8b0db5321e6ce8c86a1f7280c87d4d75940635d287bca0321ed3a8e5008d74a0ef41dc7514c57a0ee27b27f1cfe31d452f6e7f189ec992b24dc64a5135926e44d2620cc41121d3a566208e949d6f3adc48652b19d6e243a73fceb71d293f267e48e7e99173f246454d9b9f92242a615cc2b1b353a466158e9098fb31f46cd52bfa57e30225cccb990da12d4e5a986cc98ef31dc9584ddd9bba1b5a5f0cbe117b532962538ca4a45f2d049174bd397a61b1a628cc510da9485690a86dca533063c94c4f9984b23e62648cc77192134be69786d29af735ec367515ba2b61b4a668ccd10da94a9695286c69fdf3fbc36a4de18d16378269dc0d91a75312e23086d2976b2ec45da4dcf9b9e1b72690cd210da93b361dd84971d9937563548dd4a22b14fc88a4dcb9762372a5d9cbb318952fbe5f786d098f715b463d52f597764bd2843c6dd236e48527c1c5e92046171a96ccc2b25b23e0c7629086a5b330ac7488eb7121e250496c8c5722ba))) (q (q (ReplayFast.packedGroup 6 0x4c4462086cb1eee22cc8ea91451b32457488d80df08d62f2426f8e95205a2bbc36e89df0dae28c46268feb0d92141427e8fcd08121404368891725721b6c55393392272478436c8a1d03be341c7e08a3d1d62336c91c92e1182239747a491aea5c3250423d88c7108a36744679311188211843658f77116647548a28d9922ba277c8f086d71f8228f47f58c4d01be4ae436d921314a217ec561846b179231cc8b0932f182a4acc52c80bf20be4b8461a90af105e413c8d692f31499336e4638d9d119e4c4462084610d963ddc45991d5228a36648ae89df23c21b5c23580df25721b6c89c8a1d1f8228c451e8eb10dba1b640ef8aa71b663f345778cdb251629647a18b59105e2a648d692131f7a28948da4b59946229647a18f50a4733674467931118823ddc8ea91451b3245744ef91e10dae44e450e8fc10dba1b640ef8fcd15de13b454c831b1db239841318f15105e4a9472e91ad237e431c7de9239269f29642e88f82a51715047c14f51a62a338e4178a25235a3ef28d7c6dd063646ba840c5290b4540b681686d10a021b225fec52b17fa4202816d02d0dae11ec6268feb23de1b6c34a86c90822103c678908118e540b623086ca96fb2df46774cc9858e332274ace950a021b2260fcc31183d3a5636b8e950dba1ab423d8c4d1fd61b4481691ef0db6352c3048d270b0e31ca895d1f7172940b623086ca9dcf064c7734e959d2a1404364508b8daa08e40b191091c4a422c816912aa42736cc8f785fb148a291c82592771e7a080476a862f24da484c6714e9593be11ec4638e95108a3674467931118823a744e592ed1d421b5436b8da91d4a3d44368928b23e64d3c5618a31189a3fac5ac84610d9622cc7bb82d923de4754553914526b6432c8f3933913a63dfc4f38d75147a3ac47ce89df139611ec94591f3118e21147f58c4d0daa1b445ac84611166475448b86cb1eee36744679311228a4ce44e989e725da4d6c8658f7f1aea1b5c6d48e9518823a747508ea523ce28c451e8eb11282063439791ef154e0b649a78ac302c608e480e929b22563fbc4178b550daa058c36582d90da24a2c23d8c4d1fd632fc06f910925fd2d5652c8b5501be36ca5aacf3d19322d545289109235a417c8039169186a2bbc51391369f3b1b6450d8da50d1e401c5128a5115de473451c8a4d18d244bc8278a59197e15ac7648f9ca26f44dc8974f5188f61b446268feb1ea22d6636d86d723de11843654ba38daa08e43978e25269644240b182d9174649748958b5905f60bdc82c8ba116c233ec6054f51953211ec4638e95108a3674467931118823a744e592ed1d42245c368928b23e64d3c56186d5146231347f586d713be36a47528f510db2286c6d290071a0e2bbc7558ccb1eee47bc5538b490da2332c76c86d505b23d4436c83af251647cc2768feb1cea037c2308cbf02b208841128e1308d6301c3648c111eb92d2652c90571282457486591d3147a294482f9017225e2ab48278ebf149a3ee451c8abb144a2ad455b8f7f0c6e0b0c93f90bd123e45148ea84611165332e23086ca9ea3277c23d88c71d2a21146ce88cf2622310474e89cb25da3a8436a86d71b523a9454c89170da24a2c8f9934f158628c46268feb02c60c6c7a88da5200e2bbc23086cb11663ddc8f782d923aa4514553935b2196479c7558cbf14b20634845915920ae250499c882f1efe3a8c51e8a5120be405c6658b4920924c548d6920e9ea30c6c36a81630dae4a2c397818d047244249a58e2508c21b2c16c8f5124ba44ac17d82f720b232645b08cfa997f1b2c1d786d509da39d411082111c294a2e94585010d914a2e51889df08f6231c74a88451b3a233c9888c411d3a272c9768ea10daa1b5c6d48ea52516286c68386d91b4a3aac3688cbf14b24d3c5618c4d1fd64d547bb91ef0db6401c5778461116647548a2935b2196474c51e8a5120be30d48a193391efd4d569aa928b0db213b46bd86caa6b7245c48f910719294a2e36a86d7031a1b242048e2f09da4a2c36592af83be1b5411c816306364a6c9578ed29f4b1a047d24cbf997e1404364510982c60c6c5bc4cbf997e077c36b8feb189a11ec3688cbf22121ad406f8db30daa058c18d82d926b608e40c68b792009442688486ca997f1ad49ad86d8a6ab4d5428086c89ea31b540c68c50a6ab4d5436a8f51197e4d5436c81df08f6313489886d11fd61ad406f8db3118e3a544228d9d119e4c446208e9d13964bb47509355143a4d3c5618461128222cc8ae91d51fc6341c99c89d3214a44cc7a8825b0db61a546da86c8a2672bbc5188a3d1d621b5416c86d90636058c50e8a990dae3dfc8998a251e7a38fc51c8eb5149a31a411c901716f2332a65fccbf05b23f0c36b4cbfa21e1b2a7e1c6d903be1b5411c8f35031a2d3a898d1090d953b9636c824900ba4d2a7a8d3550db20c6c36a8f5118a2063436b4f5198961b2a6dac46b1792408c208840f252e33146395353a3c23f0286dd0bd21b64c829aad35501be1184365535993a642929aad3550a021b229aac6d526aa0b646d28a99269e2b0c4e58a3108f6231c74a88451b3a233c9888c411d3a4bb475093590d6a1ab42708a5915de25048ae8fe326a6096c55386d713be36a40c690cb0d92479c2048eab1b6a415c96281631e7e286c7a853539fd611ec42288c71b3a) (ReplayFast.packedGroup 6 0x30f452c89cb154e1b6c6cf8f251a1a406498888cf268a231c12083850db634342468a311b3a39fc6d2891714b22a9c8618ca9182a41f47ad8e9b190a3a946838eab20ae3cfc80b905f14a228f48e990cb22ba4bb4790931111624d1406c92189797343494c8ac320312e8e36a8f21262222c49a28ed905b209048ac815924314336738840b046236548665019a5da4c2c8ae9018a5c747cc71e4cfd99fa1b6c9718cfd174647cc8d286c8a5c71b7435684871792438a5d1c1df0daa08e461e8ba318863cd436b4ba399fa367c8c34cfd99fa0f643644cfd8db633f436e84910d5a2f248715317a132462267ec4ed1b3e1b5436b9189031a28c467e91f306862b0c23086cb262e2f3495753178daa1b5c6d489df08ea30f423092871d4a272c4a088b31fce32249588fd722ba432c8f386cb118e12445778f770daa1b5c6d4818d122e08e452c8aa70db64a6c92c882f229e1b247558fcd108a48cc8d68f7f22d23a8c6a38a2714a228e482f8a4d262d33f636b8c3d1b3e13b48c4849121321b6c67e84610d953b868838e8099fb1b540c686c9235639c40ef823909da3b4c16c9283255e4a6c8708e771f86101c61685890b16169a61ecc3d07c6367c8c34c3d987a1b5436b818d179233f436e83e30db6367c2768ee123121184235848f21861b2c8388ba318f613b436d8d2520e21b5c1f192bf25c53b866cf846b0d6a33f436e83e309da3b842478e3c9dc32f2481186d708c21b2c36886db1812305436a823903be06349578ee10d923b8c2f484072506331261ec6d90b9a11d45e483e31b3e13b42358461187a2f2c95d9189091e481c20586c8a5c7077c36a818d25c64abc8458e990d912e8e36a823909da2e8c7698c63875e39d25e5cbcb18c533f66cf849109da33f27f6d08b0db13d5624886b124592e469ad8da723e1489680b8eb915de48929add14526b5494e0cd834324a5436e48f90da971b1b5c174818d1bfe2e345c892111932094c1288c711e721b9c835816d1eaa302a669cf4d1931367e26e8d9ea6374c6c66952f98db208e497c4b8b8db20c6c16c816304723894884818d171632647f6802b035d2e965d29190a1c711ac8715063986e2fb483150b78636077c0b182392696065c0c990b71ecd40b60cd8d7c9a7b454c6ba5121a476448498a4d0b8db215bc6854bf197e234f26cfc75b1b3d3a56825917f222d336e78a91c89b3f1b5c23d8c4d1fd611843658d9f19b63a5481686dd068611ac5e486c90a0244e436890c90db1367e36d91ef0da214043644cdb88f611849438941118e21146ce88cf262231043658f77116647548a28d9922ba446c06f846b1792137c74a902d15de1b744ef86d7146231347f58ac319b61cbc364850509fa3f3420485010da2245c95c86db154e4ce489c91e10db228746838fc1147a3ac49528a591b3e085c10f820f1cba484c528905f186a44bc8278a4d06363b6451c8a251f7a46b46ad882e9cbb4a946ce88cf262231047bb91d5228a36648ae89df23c21b5c89c8a1d1f821b6472e831b1db2356a6cfce9509be2f2423586c9254a29644a0847b118e21146ce88cf2622310423086cb1eee22cc8ea91451b3245744ef85010da2245c99c91e10dae3fac62680df25721b6c89c8a1d1f824a1c88d8d07146228f475886d9154e36cc2048fcd09fa141481686dd19b61cbc5618aef1b3e06340cc819d13923b8c4e989e7269e4a4c90992b314a202fc82f8f69186a44bc8278a4d147228947de9153235a30bc7a6882e9b3f11ac9528a59118e36744679311188211843658f77116647548a28d9922ba277c8f086d701be4ae436d9139143a3f045188a3d1d621b645538db31f9a1cbc6cf921314a2417c61a912f209e293418d8ed9147228947de91ad105e08f48c94d5b810a356c906534f93be1b5c0c689c913a6279c0ce81991dc64a9452c8d9d119e4c446208f7723aa45146cc915d23c244e450e8fc11532397476c93151ed228947a68c2f22a5367e9528d9d119e4c446208f7723aa45146cc915d13be478436b9139143a3f0436c8fcd0e5e367c76c86d906362a646ce88cf262231047bb91d5228a36648ae89df23c21b5c50e8fc10e5e28c410c820914b24c545128fbd235a464c4174d9f9b3e3972952c5d12515397654c9139143a3f34276882f1cba4a948d690c7237e3ef4512934f2475464e7a4919316f2017c0ad8cef1dc6301c5b98b3ca327277c36b8c2f22a6279c4e989c902c60b648c94cdb958611ec23092871282231c4228d9d119e4c4462086cb1eee22cc8ea91451b32457488d80df08d62f2426f8e95205a277c36b8a31189a3fac66d818d0332272486586c90a0a13f47e684090a021b4448b92b90db62a9c99c913913a61b6450e932b1f8228f47588db5044648e452c9213252646d49598a25017e3ef478a92e09b6b277c4a0847b118e21146ce88cf2622310423086cb1eee22cc8ea91451b32457474a86d7031a272486585010da2245c99c8bc908d63fac62680df25721b6c89c8a1d1f824a1c88d89d3265628c451e8eb1205a1b7436c81df154e06640ce8ee31b663f345778db50bf6484c94992b3017e3da4608932f14b2472467191b49b6b140448b8fcd08c222cc4a086d71462211454c92831b6a29648e48f50a5c320bc8d64cdb958611ec23092871282231c4228d9d119e)) (q (ReplayFast.packedGroup 6 0x2ab45268ebf14723ee45128abb22a640f46aa50e9a1d20f643644cfda36e4312874d0e919fa1b6c6cf84ed222a46242478c729b77147430d4cd59fd630cc23c8e10a58b1a946f050e98db643a496291f30dba12446a585870b0a31ca874d2c523e628c450e86d919fa2a9c36d8feb03be0d0c561894108d643a466a84670dae277c7bb88c71b7642642438491091e1b4448b8aef265e431c52c914b08c241cc93688b319124a1c63980df1a563f9c9588fd7182a040c8ae8f3d2236341c75586c9108a3f348ea934123c23f0451e8a5120be30d4897904f149a28e45128fbd235a0c6c76c882f1e923c54603924b1e9a2e4a6ddd2c523e613b46cf8e3d07b21b22874d0e907b21b22874c4ed258a0d0c2358cfd21d2123c863849115de121c48b86d12132277c36b8a9912822b0c8f98a31143a2a9c36d8feb179211d42308c731a4a231c36588b319124a1c60a8f7701be3f9c9588fd722ba446c68386c9108a3f3495291d514b24d048f08fc1147a3ac482b8dbb116621148ea86cb1eee2a645618a1d18363d6c98a8a251f7a3a0447f91409b7736ec3658ed90db20c6c54c8ac303be28747a48f15180e4c749258f4d139205844e98ed513ce34ac96b9073156a453491d8d37144a419c73e4dbb905e36ec8d6849f1f7a23fc4968a25268536ee4178caf235a36ec7df50e989da367c96291f31c7a0f6436452c5a58a0f742478d9f09da4622786c6d10d363c32962d2c50db643a4962910504e609dc4ef86d7174629645188a1d0db233f436d8d9f09da077c130826304ca2b0c66d8cd5105e3ddc7488e7f187a42642438491091a4a0c86386c922963f341ec8667108a231c9a28e8522ae317c6208fd71d3a3a7c88d8d071282420436d8261128228748a58667118e1b6413186d704ca336c9a291571882121c7eb882f1d2239fc74e8e9f2236341c7e6849115de245c66a8ac313be29645df8c1b2212272423088b318ee274c9ac89e7147a4a14758905f186a42bc82791ad21fa28948da8e9523a142069a08b6b210247847e08ba7139228f44e98eb113ce454c51291b5255236ea61ecd9f187943a636e84910d021a548744bb18d5a31cc5d8934ca20b1b648219104a4e31ab49385043a132124487052c5a58a0f6436452c5a20a2a645d18cd51eee1b6c84c86d909221b740ef928321c209941318cff15860c6c5778487122e29645188a1d19fa2a9c6cf84ed0dae277c3648fcd19b620bc74888451cfe4d148ab92b125da3a7496286d92132124436e90e104c6099436b86c919b620bc7e68cff14b228c467e8aa717762efc60d8f5b08c2410c88488b31392121c48b8fe71cfe3a6c61592ed1d422b0c2488aef143a21148668d9b2236247c6839149128242f2962d08113923a845b58ba708c23a944598d0721a643346cd90cb123e474c51e8eb120ae34345de8bcd06de39b49628941266d2dae5e08b6aa1031b640ef91ab047238949a58e71243e333465790e71a5a30342039080a2131b640ef816305b208e40c691092696317464c8b63237206ba8a4c9df0dae28744e9935913ce28f49428eb122914aa65e692a89a1b2a9c36d8dbb1a1a451a61ec4ed1c5e4622882cd9f09da44148c44ba3974633f424683e30d6a1b245e492a4a65f17ec5e4932e97470f8c6cf84ed231133f667e86d90db62e8c80386dc97472e8c8f98c3d234a1b2261ec6db19fa1b648038aef1b4a28c45d18343158647cc50d8c3d0daa1b5c6d489df128229644e58aa70db611d423088c70d9622cc64492871eee3f9c9768ea522ba341c8658eab23a628f4528905f186a44bc8278a4d147228947bf8e892683245c9a04ba39746461c1ec86c8a30f367c8c34ba397460f643644ca79b3635ac8a24ba3974607b467e86d90da21b6c80386d713be329c3478f9b14621b548af8ac312824c4494c84610d954c4636d88451b3a1b2436a86d71b52277c67e86d91b4a401c48b83af143630f452c89cb09da32bc9a28cdf26224bb4985915d1d4a432c68391d31d5646d45128f7f217a247c47f8908994f21146ce86c914621b546d48aef19fa1b646d289170da20ebc50d8c3d14b2272c55386db1b3e13b454c894122be2b0c65392d91d4a341c755905725321b2c4588f2125da40648ae8ab5156e45ec31b82c32632247c7bd8d61228a3f549914ca79b3a1b546d4818d13962a9c36d8caf268a4c4480c8d6120860744653841f25294c6636a818d03a24c6294ccf49236d457e8af9298a19b211479086c91f9a434c62fcd9d25da4d6c7bb86cb1162366c62f4ba389da367c5d1918919fa1b6436a86d71b3e13b461e83af031a1b248668f250daa1b5c0c686db19fa1b6480384ed1b3e1b4498b83af250641f465792571f2201e4044807b20b24b9c730507d99fa1b645e486db1dda123434785fb218632a42958c7b0a3241f45ef843d0c8a186a5d1c6d1108a367436486d50dae36a40c689df0db633f436c900715de36942768d9f262e245c1d78a1b187a29644e58a99250628c44a0918917464bb4985915d1d4a341c7559057179632bc92b8f9100f201ec82c8f3b1cc22b0c7c74bcb987a1b4436a86d7031a1b244228ba31462367c2768cfd0db20ebc8668f251b3a36a44ef8da5143629644e58aa70db62f2c67e86d90dae457c5618a31108a367436486d51b5206344ef8da51436) (ReplayFast.packedGroup 6 0xb435a8efb21321b241f685011db609047a48b691e8a3b5c8aa82e920ea40fc6398c15249a3fea7a2d20b1e893ca636881191bf61b5a830c6d5223a1b542a0865720c22f142e58f2918ca0e3463a846118c137ee7a48bd19dae4bf47714efb9df62f443688ed91bf61b1c87086d725ca1b547a4826321893bee23086ca9bf72f443688dfb1df61b5c97290071db21b1c36a818d1e9200b465a92e71b912f4636390e125ca37ec3648efb0dae1b548588f4917a23b6413190c497a31b1c9728dfb21c21b2477d86d721623b6436b92e50daa37ec3638efb031a401c7a4802d196a4b9c6e450b18d360f04280846b090e375436a818d005a09047788eef099242c45e88bcf07024bec6b6852b1a3249e46c184ef1ea942c678686d51c920b648584efb9df61b6c3638dfb0dae48646c686d09df7118436550c5848232d486252199bf6438436d92e50daa1b5c0c68da514621b1c7a48da913be4bdc561802d1eee1b24422824114b24b644e588311d22369c24385011ffa2bbc90c8b3f01b203041358e2d1df623fc75b8d6505d2077c6bf8d0323b248a41948f4119a9359650d8d65116630ac48491f12482489c7ab89411f92457485e8c48a3e330ac4848e911d6e245495e8f2d1a3a45048f890cea4331b6c36b818d1e92090465a92452431433e8678c489acb121c2758d6501ca3d547ac4f2d90621b1c8ea8c7f118e3cb48bc50e18d9243846fd8bc720b94bee331865325f532ee65d8c6718f543864188e9121c22f3c46d86c90706231c467915725624b9436a86d708c222cc5d791451b321b2c35a86c725b22ee45dd8ba713be3a941f68381179a21646fd89cb1fd61b6c8fc8ac31e0243845e68dec9e031b4448b935b23de432c4a08845189a4ce48f391ad1efe45a47518a27147e3ac451891cd1b4a2f1c2f48a3914a23524780903f1b8e293450d859f18d234148328aef225943868708c710d9132ee8aa8c7298e337ec5e38c7120bb40ec82e4c718db637ec2b58bc725ca1b543638feb0dae0ba463886db0dae37ec97286d5197637b47a284870d8e0fb435a85011db63e1436b86c7005a09047a4818d19721b1c120802d0d1e3c3c7ac91eb1cae428465890c0997332e465a8215043a38b46074c718da20cb4061932719ee3acc81d8c7320823fec7a4818d1e1e3fa41358ed718e232d46694f458782140424386db0bd215ac9538f451fd2096c77b4c0f96ea484265dccbb21c311843654cbba5ca1b5c87786c69e031b5401682491fd60cb406182e91e0233dc708903f18e63fec0ef8f49031a3c3c76b8de71e9a3b52710ce210d912ebe3648e890706231a7f2c8311d121b1c8a08fe49bf737ec23086ca9bf71b1c97286d90dae43be36a802d0492058c94d872921dd3076368869b090e1b1c0168ef108c22fa46068c1d05b237ea8fcc26723f13876134826b21894bde171826725ed37ee36583ed0d6a1b1c12484870a023e1476d8dfb1daa017c70e809d1bd9429e5bd8e1ca5cb4b9436d90a717922eba7fbc381227145b68b6807923912ebe364846b22714cbe3568681092211ac79350a7a14e1b1c99786d925ca1b6c36b91c900f23d245d7916d1db2124434086ad180e3fdc60a858718e5429e88786caa39f329c48f4f55890e411a5d7c6d1090e11ac8b68bb1175e49ca997d2e50db611ac36b86d90d8e4cbc7aa8c111e9245b2939c4870d5a11ac9a64ddf97a2377a972c6c725ca49cc8e786d11b1a1b5a8e7c4610d95363669d825b065a0ba47a48d8d239e09f435690a71b2149ce97286d1065a1b6412d8ed09edf42747b74f019dfa180c68152e58d8e4b947808d3b196a3d2436b4f0188c21b2a972d2e51e02096c9398ffd1976476414390e11a76303c36b52e588c21b2a607c6c71f263d2478a8c071822303c79a92e508d641b2624c9d31d4a341c8658fc11d5628f4624506d848214843478657218e41b45e28ca917c62fac88c4c0fa23a1b22780d2730d8e1b5c7fe8f0123b20a1c6078f930c0e34ec7a48f15180e3cd49728c11048235248638bc520d93c063658f01242d3ff63568603201949ce12d86d921c249cc35686031ffa161c2c28c7297d72fac31f863b09961484347848717de13ec2818d5f1a2a4b1468051b79abe41b2607d11d0d9148a61e08cbb197248a297bc0dd25ed43165cb921899ef118406f86ca9eb73d6c1ec86c89eb73d6c874900719ee4264243848d091e1b4486291b1181e46da862c6d721d233dc24386d1065a42647ad9007075e13b412d90e1218a36047328cab0d924d5c657929908c21b2a9abd099200e43a424386d1065a096c73383170daa1b5c17483af09da3fac9ab814d0296335c7e38ee91e7241ac700810908c21b2a9abc4870da20cb40f581e926ae1b5c17484870da23fac8e086cb1ace05340a580f31f8e335c7748f3917194d5e36b818d05d2030c84c8feb2376359c08086cb020e040c9ab82131bb946de19690c5236e33ca5c6d06b1c01359e24386d1018642647f58deb1ace46ec6848b8d070a430c6a78cb11c6e330c288840b1c8a38ea6a7c4d30876353a67bcd9f09da46227adcf5b07b21b227adcf5b1b3e1b4424384ed23113d6e36c81df21d20cb47ad849119ed335e36b818d1f8e335a7adc1df21d20cb47ad8d1b19ed3d6e6cf84ed23112e4e9ac8a3d14a2417c8979017209e))))) (q (q (q (ReplayFast.packedGroup 6 0x436e01b91eea23f11b43258f82a07b2f1c2358f5c9aa70f6423692a49d871b747ca8ee31bb54cc636e81df266137862f08de0994f11ac6548f6a97db1a0c5f64c6998d2329a783cf071d86302a6bbc2b50c35320e06e8ee9212a3f1275fd01715522ab475f8a4d209e320c6bb8d531d8240f488f4ca7a09e320a742c4870a023b6a762cec51911482674888cf24123a1465390da96d740ac9ac4bbf8d8e0f645df8b6a9b1f1b2c36a82d91b1e419c016933319323dd40468ef8a403075c900525b84ea09c492d4d7598fe4c325a8cb511ae92f0e48a86d119022f0c8bf4b898d8e1b2c36a802d05b22e240c68241173545fe8bf8faa9d2f0a1483350b1a2a239ea7f5d067181536ae84b92c09f773eec1a28daaa65f1b1c365802d04820b648898b9b23822e22735c19322252f0e8248e30977713ac5dd8bc31cd5370e84f9260a66732649998c0aa22700b416c815922252ffe91e8bff1b8530be30a8c72a2531b2c05c810320ce44a47084b4b980e3b249254e198d961b1c36a8241005a2e5c70c4b898d961b1c120802d05b236dc78a8b88a5eb24b497a892a969b2d345a58c2e97732ee45dd8ba697832f045e18ba697932d0c5a28c2ea25341cc8944ccf810637f2830cefb24e146ae77d92718dba12449385209a41230aa713c9c9190235cc6ba4efb9df611843654efb8dae494c77d4f418db242547a08ed500be080c7134efb9df646ac08b81190dae41843638f49196a333c36c91af17924cba667c6c70dae3bec8d58119022e333c7b48f49196a36547388ee3182a28c442286c914b241844ef8ac31d2223fc75b89410e363ddc7f590071b4a42c457788c7119e455c9138e9722ba446c8d7918d1e223e4c78892df1ab13e4e50d8f931c6a3d1c4e48d07211e432c75590291f82274c51e9203144a47348a14ccf999e3bec8d5811702321b5c83090990d8e1ad47a48cb51dc63054639922d235e3b1a667c6d70d8e333c87786d8999f1b5c36a86c720c23bec8d581170232333c7a48cb50e36401c8ac50b188ca0e146b651598daa0b647889158a3571b5c92991ab14b21b44364850120c23bc485889c90daa20c47488e7f122a369c74d846b0dae3ddc77d90990d8e2b0c4ef8ff70db228748e48c4312823d544228c8509d622cc9638c2b13a64b7462b89e7214a3f8c87b8f1907823c344638eef174e36cc64784d1094623fc8a08a251d0228fc71f91171d62417c8e88c35209e31e485792a3176142be57790af1b5639a454e917914623a0a7fbc6d10d9214048308ef121621b542358efb213237547fb8bc70d360f0489c8f0d1c92431c8c18c251dde2f142ae84c9236d46ae36b925321621b5435a91ab0d921b4483083ed0bf61504280846b1b5a2f24784866507823e0c2e4923ca357173c6f04c8f9f7a454c647904922fd323e64789411d0142c636382410dae1b44364850120c23bec84c90b10db2077c8d586c70dae3bec83086c921621b64368920b183946ae8e491ab188639c434d83c11c42460c29485a30b76389265dc3ed258142c636885011de211ac2fd90990d1e42c465d86d0a16342c47fb83c11e1a195c88a8eef2222425c25092c0a0c33bec36386db0dae3d24830811917a1418636390610da21b5c81a86d923923d5427592c7143a3a446d388b318564b747d189c913a6429462b8e7f122a3a6c4a08c851fc64cac5188d111fd61b6c1748a591eee2f2423a846b0eb6037c4638eb323ea3a2457788ff22823a047de8a251c66494c5614f63943a274c8528c5710623a4473f8e9b190a3f8c9958a3d1d62279c8a98a251c7e417c61a86c71ec631248278a45148e474462785bb1916445a719ca39147a38fc758928d149a47a479e50358da21b2477d906107823e8c28086db0dae0ba484c86c7178e40d47878e330daa148432b86db21322f242358c731952431c60a90411bbe336c7f4852517063cdc72f50358d923bec8308bc71f461b4428086c70dae42648e48e329fc31b444fa8fe1243640d296ed2b125ba4b22645ce8122a2322a719c6d50a42195c5e4846b18e6352465490c7208238cc6ef8525181a2fbe5f791189f471b1c96c89df0dae36a47528feb20c21b6c1748a3125ee2b0c12086c90da2369c52c8f771df642647488bc908ea1184235875b01be231c45992c7191247d474492b125ba2bbc96491e123ce3e8c36b8da925b2277c7528461258e47848f386d108d647d4577875b078228c42808da7122a296436d9099178e36946b68ca91a923aac60a894111fe450474089d51f7a3a8c6a38ea91bf6286c51391c919b646ac8b48c431e1e2e0c7c38f6b20ea3fea7d1c6d9143a077c8e988ff1f46387495b5029928220c474888cf22ae1b1c814934121b242ac8bc8e849b67475474288b310b213ac20292c09d5328c48528a25147a47347544fa3947a3ac436d8e3f14724a3412d82d9063629348338fa317d249da70ec6c7128220c44638e891d02450448a8119022e04848e28e1d259a36cc84d88451eae39ea8fac68119ca47d26fdcffd15de4a3a830c6db1df61b1c83086d1023237ec36b50619df61b241f686db0dae0ba483090990a023e1436c8feb179211d42358d230bd20f047d29023204a41d496a5127a0be2bbc89350358d2640d2830d0610db63bec3638f2916d21814364915518e52da636d86d70d8e) (q (ReplayFast.packedGroup 6 0x1b6c061832d17c236a496c824105d220c47488da51eee2b0c6d38ffd08da31f457789df1a92455c75292b116ea1cbc7f8822f116628c473888ff244e24248ae846b08ce31cc65488c725124c2485e91e123ce3aac858921518e61b6c9388f6b04b63fea858c9cb1efe274c5a88a3d251e3e4c5138de7216245a25bacf4925fa3b8c36d832d19f9428e36886c9214617a45ba82252356311a5bac6d10d922f8472990a307da3a1428080df07821b5c6d185e9031a00b412086db05d22dd46e0906104324bc47599210a1471b4490a909d1ffa2bbc6d3891517c21b5c0c68e53005a36a496c88311d22369436d8f771586296442290a31fe225044598f4725624af48ae90fb1eaa085c99380df118e3a244ef911b264a4514081902b146223fc90891e1228241248f38e811f663aac4ea8fbd144e2d445ee50fba13a49c485189411d221b443648ff11e8e4ac495e915d242a2f1c5f0846d11661cbc36b884514b20f042808ffd15de121c6d38915031a36a496c82411b4a1b6c7298f77158608bc5188e7108d6119c6398ca9118e4c244ef911b1d12451481591e123ce3aac87d885910ae41248a8933502da2d1a87dc9df146220c471889d51f7a2d4451e928f21f6289a851c6d724e21b44364850117c206347298f492356428c62180df08c23a1461c8d951b6e32d2851c6d7031a42749388a31242a369436886c90a0246ac8518a1b25b236a47fe89df1d4a341c755884514b22bbc2438da7122a09047298f4910623a443478f77158608ac79a8cb7201639c42b98c13212e23fc9848eb7257a118423384d911663d1c46389411aae24248ae902b23ba4d4c7188fb3147a3ef4513907e97c31b5c36d8e531e9249c46bc86ad0d6a2f8497e8d1f210d2f8636b8d790d6a46ac0c692710d92394c7a486d10a022f8403c8c431eaa30e468884eb1b2a07a465a91c11b6d2f8636b8d790da246ac35a818d24e21b242808487242a1aa435282411ca63d2434786db1e6a48145ae8cb70456402c2b98c13018209ac73884db212e2f8471a8d572612428460691eb1c2e10b42158145028e33348488c23267e1b9c1578c3a97bb28fc9474d778a42195c34786db1aee2f7268fc26904d64312779cd071d593fe60a291eaa42b394c36c92150dae3fe436486b508d6354c8774ff9a4e21b640ef86d71ca63d247fc84870da21b6c2488ec29ff31b6c36b8e531e9249c436c81df1ff2180c77992f10d92140490a86d707da0f046d186b51f0a394c74285e90db60ba436c823d1d66347a779cec30da13fe690a86c907da1b6c36b82e91ca63d2435a92710db2077c11e8ff925e21b2428092150dae0fb41e08da30d6a3e147298e850bd21b6c17486d9047a3acc68f4ff98da20cb406192fd1dc6119c87291fd189a3fe476d8ef30da2394c36b86db24e2119c9998f4925fa3b8c19686d9047a00b46504ef38daa3bcc7878ed700ba3d3470f8d091b463dba779d21508d611b481186d71ca649c477b8fe91de631cc6088ed91735347e6238ded20c2088410c82251a3e3c1a650cca1193e3b5c9208e2d1816017c8534f63a52e31ca883cf7713aa441c74052159ca649c436b92150da24bf47b18ed91e293d8e23392711ca61b5c90a86d10db247247b186db05d2488470252fd8db609a497e528d837e47d67a08d2a9ec74394729521593be21146ce86c90dae48547298f4914b228747bb909d24e22b0c6d38f63188625042368c7d264e11847428f8508d6455c4639287116647d49588e8915de45146cc915d2236341c47f933926a64a3448a901e9ec73d8c36b92710db2472436d82e91ca6119c06f92211c094a3636d86d903be3b0a80fc9411eee450480f8e8113924a3280fc6d90db6407c6db8f149ec7287436b9215213a3fc476288451b3a250498092b1257a457488d8d07122a22cc2368da713be29647298f771586119c4638e89228a40ac9a98f63139211ac8fa8aef251a3a0447f9140978328947189153178245427b1c6d724e21b648e48ff11ca60cfc19d802d031a43947e3c2d920ce448c7e34e058db60cb41748f4903be3b649348ec304b62e6c5ca83011e994cf616c933c968f1b6c174825b1a822d1c6cb8e04a42b1b6c1748e5314b2427493886d903be08f45618d790d4a1ab435492151e6a2bbc368891512823d546d384871d221b2442284eb09ce13b426b89df078228c44598f472356428c958818d257a1b544e4915d11fe24248158f6313e606c47f04f47916630aa5dccbb922a538d636483c11b7d394e23086caa2db472403d916ca42b077c35686b523921b6c03d8f0f25fa4852610c6d903be064c77292cca46f48dc6104cc18d4e141471e4b9b9e924b7a84ec6d708c242743654efb8dba1a5c6e650a3847a077c8518231188630e27adcf5b1df54a3650e89df1f7a289451f8e3f1d624a348e8911717922e6c5188a389f8f1b641248163035e32647e3805f1c5538467088cc11866313472952df8db63b5c97e8c069f271b6450d8a25251d2d4e36892b916a600dc7714faba25e413c8e88b9b1792445a5cdd1d1149a445c5dc914e988f1b241f68c46a13b494c9384f5d978e1ad42358f5c96cb1b4448a8da716c947f6368832d01863b8c8fe8b9916a63b5c5b0909c99fb33f436e517f918e46648d6892b125a4bd488b84d5174d4cce17480df2441) (ReplayFast.packedGroup 6 0x8f40168ee5267a416460381b31dcd4c6e98d8bab0a7e1b24235909724e22ffc7298ed90db2077c5d59031047a15041178e71211a119c36486d71e9211ac28083c11f0a3a1486391ff23d230448c6928d1dbe301a98dd31b154e3864577846b26994c6e93881df1d8611ac9a64e19943a3a4473f92b11d3a27246428e89228a36648ae8fe31a0e245c9a089d326b228f47588fab11fe3f927d5c9c9143a32045128a391c7e417c61a8faa9dbf06f476f508da4e21b640ef823d1ca61b5c7a48bab17fe35e4356908d00f246ba6f2c6d5031a00b41209299184e0b646f28e14975748545d58c7b0d922f1c6394de58daa063401682411bca3d2488992e71c3209dc771814526353a4e36a8ed922263c525d5ce5317fe485436c86c90dae3d245d58e9321dd3fce45988ff1fc93a4e9388e9308da31cc8618ff31abb304476c8d5d180d2eae72986d7242a42749388bff17561b548a5846101be498c9388e5317fe4854333926d01be41cc946526380f23d2436c81df047a3b6418d90591e2a3da48e3815b24c62de47288ed5199d2d364f98b4d037247d2946c6d923920cfc19d8f4903be08f476c831b251a2e7474b924aa51b41647b48c07238e08bc76f825125192eae9388e5317fe48545d58461232e1b5c0c686d91e9211ac06f846d269a423c19d833f1f8d423e03c81df235d2eae8cb80790dae394c9388bff0db23d240ef8d790d5a46ba8cbd2711ca61b6436b91c9232e2eac19d8461031a037c7e3c02d1f8d4d36248934c97ff1b442358bff0d922f1c847903118ce431c36a86d71eb601e47aa8d1109d64cba847d215178e31ec6394f5b8482485423592711eb61cbc117846d1ce235b4295908e9eb714047ad9279201614ac84b4bffa42a1b4423584871ca61b64364850107823bbc5ff91c30d6a0fb42a085c320e23a1436a8fb1005a128c8238c9ca387394c36c86c917fe1b5c8e190ef0da2121c1e092150a023bbc7aa84a1094a13bc2758d1124e21b640ef903109921a6c5f48ef11baa17ec72986571b56486c73885e71b2a48f467c834525f6186c7c2810b258637f47649262a387394c90a86c924e21b640ef8bff20621b5c368848707821404777869b17d23bc411e822f1ce243bc6d5c46b090e17ec32b853f1b56470c25284a11dda36ec6064bff8da2121c36483c1242a1404777869b17d23bc484e8dd50db211ac72992710dae45345ff834524e61b442368487078214047778dd50bd20fb465d8f8325a213bc2518dc51ea631cc600919aa4e749cc6218f5509de3d4c2f38fa11b8e30346028c030a52316c87752739ca61b6436b90ef108a296450e88311d22394c7bb92150d9246a446388cf22ae4ac495e909d24e21b645ff894122ba0d145ad86d11fe222cc7449145205641dc683846d24e62bbc24386d70d362fa47788ba72012369c48a8ac32296277c3109353154e2f0c90a86d10d361b2484e914b07821b5c72991a924e21b645ff80df20e60cfc19d81df047a00b40c6919725f24cf40dc922a978727244e98bc3144a28fc71f8eb120be30d4897904f23a2445c74088ff2281466e2958e4697ff427490a914d0da20f042808dd524e23d6c5ff921524e23d6c36886d703be08f48e4919b188d45362fd86530cc645325ffc6d118863d542778bfea42b394c7bb909d24e22b0c36d92151b4a428c2768ffd128233f41a2872f0d922f1c98183d908ce40f448b88c714b22dd481886d713be0ba45bd93331a92211436a89cb1b3a090496c802d1b52233c1178ea51462455c9588fd722ba432c8f38eab1efe1b6c17480c3189a491c0df8cc69eff4624248846115de22cc8ea93411efe274c5a88a3d1f264a3c6f38a2722023b825bad2711ffa485436486db01860cb436b82e916ea15b4820825b1ff53b86770916896eb2f1c6394cfda1464854364903724e248543648bc719fa3ff436d8e530dae0ba46a486d51e924bf476c90c4a06f1ad481e4cfda146485436483d919fa1ad42f4903699fb1b5c7fe8cfd0daa2dec5ba4cfd9ffa428c90a92711aa21b5c364911d16f647227fed0a30da24c0c36450a3a42a1b6c729909d24e21b5c7a482e921461b547fe80c325fa3b8c3648bc719fa1cbc5bd8ca722c133f693892150db61b5c17490a30daa3ff43648bc701860cb467e86030ade3dac639825b1ff5329e235846d19521b6c196846d18e649b43248ca724923fec7a68ed699fb49c436d86d71ffa394c7a492fd1dc60cb467e4d498a86431c6a484391aed3ff684e92150da23ff457788311d2239fc6d389151d36121c85186d51392394c7bb8ac308c211ac233846d0eb622cc4638c8919523a249589145257a2d9475086c9178e44742808d6d1a9248744ef852517de47744e490cb14b23f8c48a88c70da2369c6d28f77128221148158e311462274c7138c8111fe28f49958ead233245c2851c6db0dae0ba490a927121460cb406186c9178e2dec5f0856b18e640ec820825b1ff52dee729927125fa3b6478a4be1a42a49c472986d7005a063485186c9178e3d2497e8ee30db6030c196824105d22f845bd80df08c211ac233846d244232a46c7924988da352436d8f6b1a8249225bdcb7b1e26385c5b68dee998f1b6c174825b198d2dd69388e5304824a6479a4be18dae4274938884514b24854729802d031a428c3648bc71282))) (q (q (ReplayFast.packedGroup 6 0x3da41288da0a68f47ec7408b7119024d1a6c3cf091b0d4d2636586d90636077c82c82fb1e9a492c92dc16124b547768ee9166a3f7049c0908e6699b7423476c8f49184e0c6c0ef823d04b60ba47ca91e51dc6336c603833f1e9a2cf42339333249e35049378e69027a04e48fd82d3023a1b9c9a48251037608ba98ad08d0dae308436484610d963d2496b89c91782494c56188b31fce3ddc4a08a1d14b22a64368891523524c5450e86d90dae25048468c210d9211844598fe70da23d1c95892bd22ba2f048d48b5b0d963ddc4638e89228a40ac83b8d07090e14041e08eef09a246944188f0d239611b46d3891524a62b0c0ef8a591532096c93291a71cd2441c5c58f5724ee42944e488451c623ab46409057144a28fc47f91991c822bbc8bb8e04a62b4c5436884870a020f0477791cb08da2bbc8bb86091c094c566d38f47118e2d6c55392b11d124af48a2915d20563f8c9ac89d31a0e4c545128c810d963ddc74088ff22814b5e36c81df17164c7482c5315a4762ad455b82c52629381693a84a525812f0636b86d908c21b2c7a4831b03be1b6c12d82e91f2a2f041968ed91dc636447688b9b23ca3814925810701be4b5a5e0c6d7211a1b6461086c908c21b2c0ef86db04b62e2c4e4926519da494c56188b31fce3ddc4a08a1d14b22a6436889151b4e121c28083c108da3d1c9589301257a45747f18d0708d6119c4638e89228a40ac4e98c57108a2f04621904711fe4504740932915de1a5c72a84a509464a8493a4bc18da2469441883c10db63e5412d925315863d246138941047a472419f8bc115de1a5c18082f91b2e34ec61d8c07205e48ba5e0c6db19da3ddc52c89df1fce4ac495e915d21964c047f18d07122a1b4455491d5228a40ac9ac89d324764ca44f38bc0974b2e94808531594624c528ecc15b1dc5308636b8c211eee47643568aef1af21b640ef8a1d14b2423454c8f4924a645b48e48ac3213201e44a08f550d9221148d7905909d613b426b91a91de236743688915171622cc7a392c710623c344638da7078227248ea930125ba41dc4e98eef26b2341c26888ff22823a046408a25147e38fc758905f1d6a405c7dd8a9b209e47448cc885910ae45e42178e691a1931be6378fd0984335e436c81df0d9613ac7aa91c90dad3d563568d7900f201ec7aa91af0da147663568d79211a1b6418d81df0db6096c8ec8c2118a235e436c86ad0db6096c99886d120862e04276904723921b5a628c6d518a20b6485b4b81a11a35e436d86ad0db24b540ef831b23b230845c089c924ca096c99886d11b4e245483a904315de287452c88311d2239fc74d86c90a020f045f48cad09a239a47ab92770dae494c8e48ac312823d5447f8845190a13ac4598f47258e31fc6ba92dd20ee441c7408d0718ae42225c0c25b0db20c6c0ef82d902c62e0486e8c6f052e39bc9654c219af21b6c12d86ad0db24cc436890430d9613ac82391c90dad2e0636c831b02c606845c08c20a11b42347e392150d6a40f436452159f8e48548038e5324e2424c88186d708ce1b540c68e9325cd3d6e36a8ed92226301a881d2151f8e44543648bc718e5424e7e3908d242a1b442359093220642347e384ed0da2121c82386d7031a3d6a881c6d50cae431c88192da9f8f42347e390310a8a151c8618f630d9140c68469031175649c436b86c9234a1b44729846101be498a818c6d90dae394c87786d724e21b640ef8fc7206208f411782511ce2472419f833b1756423436491a50da2485463e846707b2375427685fb1ca6150c29f90c318e6037c3258eeb1c7a30441de8d9f1b7e2fc47a486d903be08f476c8ec320b2301c67a91c718663d0493e4fc7a11a3f1c36a846d213a1b241ec86b508d64a9284ed08d1ca6037c23086d724e213b484e8f5524c61b4284eca59242a2eac84e8fc70daa11ac236934d15de394c06f914b0cca41cc4ef908d1bc2272423088b31fce119c64492b1118e453436b8f4924e21b640ef823d143a3ddc56191c906760cfc4a092871a421b2442291a523aa3f5c9a0915d20ee274c9ac8d0713ce2d3472986d7242a42747e386d5229649b406f846124e23d240cc8ee30db2077c76c831b1ed2492c7a6828502c23faa5a6c22f1ce209445188a3d1d622d348a98a251c7e28e482f8c351d862a9c874912f1b7a4ab2690d08d1f8e11ac6908bff0d914ab682792ad149934861f883f31a423f7a7e3d2710db2077c11e908d1f8e02149a54fc78dae394c5d5909d242a1b648468fc7223e43ba5ffd08d09da1b4424392c0a23f0f8c8a585d108d6447c3644fc78dae49c436c91c924e20cfc19d86d7031a118472980df1f8d31f6829846b26992eae72986d71e9249c436c81df047a42342768d790d5a1ad479a80791eaa46bc368508da11a48545d586d718fa401c81892711ca62ffc93d8e931bc94b9e36a802d04823d2494c8ed92632444c77c92e705b208bc7718c07039638540dc81b71e9a302c76a8281051209dc05c8e031cce047c6ff4f5b9eb61b2263ed1150a8611ac63e531b990e455a63ecd6d0d9142369388e5317fe118484686d721ca498a846ce530db21b5c877909d242a49c47298bff211a1b2423088b31eee2eac2a186d903be211463e91570dae40c411e8541045e28c423388c714b2277c7a4894115863b6498d86d903be) (ReplayFast.packedGroup 6 0x2a6451890c50daa272c96c818d1b5221146ce8ecb167e1b5c86290ef08c21b2a59fca1b167e3d2474991131eb63b8c7a689df1f163a946838eab20ae3ae47dc8abb155a405c82f8a51147a474c865915d11fe3adc9138ff11de12cfe7f886ca9d974c543648ba726a21b5c86286d5031a09043978bc70b6a0edc7658b3f168248347388cc30ada31ca765d2050dae431436a818d1d963d247ad4ecb9fe21b2a862d3150d922e9c5e3911518e54d4690284610d961b5c9a886d5174e4c543648bc7222a31ca9a8d2991e923b641209351218a3b2c03c82631ab206cc76c931f23160564965502fa40a0cb412d9315174e401c81786d5048211843658ed9005a0b6498f91131df23854843872f241a1b5c1748f4903663b8c753827b1ccd421e81786d5174e481423086cb263e444c12d9315200e421c7a486d6a05f4c543648ba7178e44546394ba7a40a1b6c061825b065a3ccc36493150dae30ec97e8ef705d248fc1578fe908c21b2c6138ed925323d245cd8f151dc63d348958ed5006a009c98c8ba7067e40bc6fc81d71dd243947ec4ba78d96096c5e390871eda31ca786c6db018630ec15782e91e6607340e88ee91b153bc64598c2aa40b1b4424386c90a0248147788f0d174e4c548038aef2352231c98e8f771b4e24545e38da514b2423454c8a310dae277c9298ac32396411c4a08e9109d6459447f88b319123aac75b922712123a2482b915d205645048f08e811f7a3a8c51e8a5120be405c7dd8a9b209e293451c8a2722d2445463951cb8da21b5c34d848723960f04617872f08da44e46548d6d0daa331412090ea985f1b4436b8487178e30bc368869b23960f042808241031a3cd493c822b0ae614ac84b8f86985f1b5488a8c72a1d70634738822ea40b423436d93151b4a2aa4676920514621b2436890eb1fe20d0c5618c2f12823a4476292b1257a457498089c91fc64c7457788b31eee369c48a8a5915324b1c47f89d318ae4cac75590571d723ee455d8aad202e417c5288a3d1c4e3a044228e62a1d728c490289c9211a1b6c12d931d1eee1b243688501090e4c546d28a5921d6411c4a093031d22211427588b31e8e4ac498092bd22ba3f8c6178aef23ee13ac45988451462272436d8f770da20f0428084871b4e24546d28a59195a1b5c26892531cd223fc5618f2d121245048158e8113a632046b98c5721ee2d4482251f7a5aa286c68386d724a647dc5618f2d208a45145b550eb94621b5c87586c90da2140498a8f0b23da481436b90750db61b2436883c1090e14046568be9263a42342688e6922f220c4798931d1eee455c4228c869e633a447988ba72392286c9298ac31462272498a8da514b2277c5b250eba392286c364931521d61b446d389151d2239fc74d908d0db6096c8fb931d24a62b0c90289c90daa33b455493151b4a296454c8aef11fe3adc95e8ea125ba2eec87f89df1d4a341c82291d3215a432a617cbc70d5a30bc80650eb9e161b4296ece9111664b1c61592dd21d53c2e5e386ad1e1640325b2caef0da2369c48a8e7f1d364ac495e8ea11d4a341c82291d321962d9447f8908a40b4b6436d931d0da2121c98a86c9178e36948468a310dae21146ce8ff111663c8447f92b1244e24245b29205068a1cbc19f91a508da49144a0905b20562bbc83b92f700f2310c78a91c11d0a36da97bc6db031a4bdc56182d9048233b412d8aa9184e296454c822f04a23fe486e8a1b1a0e3aac82b8eb91f722aec556901720be294451e89df26a548167a4818d05b200b41208c27240a3d2416c802d00f2411c6888df7016232d492292cca40b481479a8cb716ba03640588d3b22460bd49404ff9a05e3fe479c531d88c21b2a895c6db05d244aa731d14123aa398c4635315a11a4c5436c81df0daa4c7494d84610d954a6e36a816306364a6c16c8c6ea62b1b6418d81df0dae11843658f49262a3b6461090990922123c8b680df08ce31cc9319349182a399c6038f4d24962cf40b08125025242ea610ca1d211a1b5c36c8c210d9211843658f4925ae27244a088b31fce39fc98a88451e424ac474e8c85268e3f5c8ae8fe31a0e245c5e08cdb154e28c49298ac3184e3ddc52c8a9908ce231c8ea934126b2274c51e8eb120ae037c93191c9067e448476c86d90636077c57791771ffe35749514fff88da11ac672860918e6431c60a8b4b1ffd44868908a2519023f9427683d91dd62dc447f91411d024bd466c92771726277c4f35121953244827f2c8ff1fc94d1e23088b308ce231c744933917821a6c61086d70d9211b41e0848708c21b2c6ea925308d64d1c57791770c1249d46728edd258212b47668c73218e2ff46c35347a11a1b6461086d70d9211843658f49262a2a647bb925317824b5c5188ed9108a336c55380df24c647249a4846b128222cc7f38f212562119c46391a510623a248a28d9922ba272450e93591cfe3a746428fe31a0e28f475889d31b4e2b0c613831b14b24d1c7d591a510621a6c23683c10a02121c68d860924ea339496084ad094a3b3463984c711fe431c7d3844523b93eae74089df1f554d1e4e489411fce39fc4228f2125623a746428f77118e3a248a28d9922ba3f8c6838a59268e472419f81df108a3d248fd8b711b5e077c08c8ee31ed223fc8e38f5722cd36be7338327025604b493e8daf212a)) (q (ReplayFast.packedGroup 6 0x5b411e8f4923ca370c6058ed51f2e02cc13880df1be9456e8ad84610d964d4436d86d70db243bc16686c907da1ad46cb85811a6208f4929902d24623f3c10d822526662df47044d9788c21b2c8ad86d724a61b728add08d0db2118436586d721de1b248ad8d970db60ba49a88d310d6a370c9348a3111663f9c4188c2b25622b0c6768aa91eee287454c89411a9634bc4638e89108a45146cc915d1c12412c824923320ee341c75588ff1cf627548528f4f1d6a3ae47458ce91d1a35bc55d90df23c628e48b18a24a3cb1b648f28ca316f9382636d82e91c12030c6058ed5225639a408f90e51b1149a67a486db1f2a0ba40ef9269065a3b647718b95173647947a64d97a6a21ad436c86c908c21b5c8ad8581047a124436d82e907da1b447e786970a020f048f481df1b2e4a9c64b8fe919de3d7a8adc6d722b61b4436e86db065a49a423086cb0db20ba46a59333172a08f47a481df23b1456e36483c10dae4d442f483ed0a0247fc35a8f8508c21b2c742908d0db21b6c36e926505d2456c6a58eb3047a077c7ba904316fb2df436c4fcf89221b4434b850107823f3c8348e55095611b495051e9a6a20fb43658e851f0a47a2821c6dd0bd20fb40ef8079044a01ec82191af25aa1b4483a850124164c0c5f492d317e52df602f8b7d1c2d344e36c823d1a253a765188e9c9d773a2c75d4d1399de344a879d0f317b235bc7fd8f4719d135ae6b592ce9f7b2a6451c8b7720be3ef486f8a9b1d7a41446d08a47191a16fc7fd8f8b204d31a67fd8ce8a3b31b6436e831b1bb647645bc4d699ff6323298dcf211ad64c6a677c6d900be081c67751279d563d3c82b91269f7b2a648798bd91ade3fec6468f479a1e373675e901719da2a9a77dca9b21e53a767578a3920ae3a7475c905f1d16437c75dcce915763aea96cd05720be3ae486f8e8b1576323475dcd6f1d1931e663c8eba9c9f31e45575017a02e3aea879d017155d2dde51f8a529d5f28f47574e9d947a294a73fce7f1d393a2e5768e8a9d1b2bb47464da195de3a2a747caef1d1d3fee5778e8ca3fb47f436d51bfa37e1b1a5a9c2e916a54cce99986cc9c230f6c95250d5a1aa3022695cd2b1c21438e3ad90e2998333043694dd388c21b4a981c46d0da54b5696a86dca5734ae436651efa3de1b326c2c6811b09376623586d29a97119c369518fa31e1b4a778c4670da54d4e9a986d69b3730ac6cd5351a6a21b7424886ad1de218246a58d270b0e31ca778c6d71de21b6c1748dd908c2370e36590e508ce4882778c6c926a21b747788cf11b8615bc82991a29b871b6411e86c926a21b747788cf108ce1ab46ec8dc30db61b5c17480c30922312c98190530d9630c494f80df08d631cc7a490ef23de339429f8dd320ea3fec399825f1c1647940dd81bf1b413fee36d82e9018638248958ffb16fe2ddc8798e4e9de320c4748908d0dae28c436d8ced15524d4436e86ad15da296454c894118963bc436588b325623ddc96c8da51df6373448b930b1fae41245eb915d264e231c744884513be3d1c8d688ff223647844ea8fbd1ad24cac5a88a271d5628f451c905714a2293463452d990623a4473f93510dba1ab46258ef125623a743658f77116625046ec908d0dae28c45768a5915321b6450e92d9139232149278efd264e231c74491451e8e36644e9915d18ae42947f18a3d1a0e3ac482b8cdd0c9a2b0a66ec6db19da2a6466e8f4b1f69493e96c86d9143a4d4436e8c4b0d963bc441886d70db637642488a59211a277c92782cd033630a46b182591afa21142338a990d9603749338f3d14623a4473f92b11d3a25044e48c8511661b6c17491a11eae366c6cc915d1fc6341c755905704b21b74356929d059a49bc60c90ef1eee030c57688c7246649544e993591f9e4bac4f38a3d122e3ccc61d9285235a0abc82f8c81190628945d68a391d7d493e36c93510dba1ab4248929d18961b5c3658f490db6493c12f8eff1f2e47946518271173a4394833524f9586277c36c93510dba1ab4248908d253a4b644e486d71896287477888311bb22bb452c84670db60ba47048e911cfe4ac474e8941190a1b2c8778f77116628c46768a99118e3a2442291451b3245747f190cb1a0e337479e924f1eae3aac60c923320ae274c9ac8fb513ce28f480b928520bd337636d86cb108a22cc4638e891eee25046768a991cd240cc66e88ff267204f419982d305ae274c7828e7b26514b6636c823d143a1b5c9a886dd18961b2c7a48f7710623a443568ef1256222cc4a08dd9211a28c436d8ced09222bb452c8a9925b2063401682d902c64cf447f88451f2e072c0e681cf1212489c66e8c0b1eae457479e805f1c5631fc7e4932120ee341c7559057264e231c73d89d5214a28f4528905f202e3ed45618c291ac6320a7a3d32718964ce27cbc6d91dfa3bfc94e81e12495373636e856f0db61b743568dcd233e41d48954dd9a6a21b7435684911bb218246a58d270b0e31ca6ecd3510da2376436e869709222b0c92a8f969bb34d443688dd9143a250474886dd18963d1c95892bd22ba4c0447f8909205641dc68386ad211a1b6c3658f7711661b5c6768aa91b4e24545768a591532277c9a9923b144a3ef474088452282475423388c6a6a34d444a09315240a2e9c1a186d715861cbc8178aa7200e2bbc6d28a59211a) (ReplayFast.packedGroup 6 0x176465e4e79939220bc74892b11cfe21149898e791b323a849ad8fe3122e2a6455386d52682274c62b932b2096449c86b9359235a287478e88b2a5574aac3634e678da61d6c7334d338daa1b1c365837109da17648ed8d331765439e1d490e69a171b642ec8d0a9ccf1b5c36986cf1cce42cc80786d5200e1b6c12d8467200e1b3477b86c91fd23db467f4e678daa1b3c36990b31cce445467f86c89ccf1b3c36a90b30d8e403c36991db09da17641d786db065a096c7338f17063634fc85986d30ae215b46394d3f9a7e14548618ce121f21b225d9c6d50d960dc45d9865d19a2302267fcbc718e542fe88a91db08d635b2807c6d10d9e1b1c8d286c89ee3247c7b850b38da642cc36c86c7201e1b3c2768e2f217e33fa807d0b30d9a494c88786caa1671b4c85984670d9942ce36790b30db21b1c36a900f0d92431e23086cb21ca11b42358ce508ce1b1c24884ed07b233c49308c73218e30543638cf118620c6c7ee81df25d2463c6608bb524ca2d4a5dac6db176a3fd47848ec90cf63e243748f9f22fa39b42f38e290a9a48da807c4610d964394236846b19ca119c24886030d02403c79386db05d21b241ec926104b62e62859d0b325b24a8c36452d988c21b2a859c4670d994a8e36786d903be4a8c8598a1d139220bc74888ff25b23adc23384611912489c75088c711663a247bb89091a3a2e447f18d070d8e1b5436c8ddb1b9611ac7088a59177e3f345538a99158625049749339122e274c9ac921120ae211473d8c81144a324c82f90f321be2a6c75e8d4d1b42316467492f517ae3fec8009026a1671b2436786d1234a1b1a951c6c90d8e1b5495190b314b23f344e4882f1d2223fc96c8eb708ce231c6b592271d4224244ef8d3916ee3ddc50e86cf08c222cc7448d1d17223f8c68391bd0db2077c6ed51bd954e21146489359242245fe4e4882f118e1b1c7e68c9113a62b0c50e894125d239ec48b8c8122fe28946a691bca5471b640ef8b771bb61b6a5bbc6cf0da21b1c8d286c8a37b324c8de4d4d99d63532649cc9316ed48465188eae968b1a64374530d905e2114989930c96872d0c5a2921099cf0f642368c7319ce4a8a5dcc46d21c52d465a88bb922a5334636a853f19a14b6675b8e7e979307445e44e299d9233342c78e2896a32d4496c504b954e2a645a88eaf224e415c82552d99d5e4b645c792b51e9d412e55386db148a412c6d28f651f793ebe4178faf0d8d31664178c590d8d2f26015933c98b31b244228c589d773ab482890571d754c4e41793130d8d3ebe36488451f9a3eba951c3a325453aee54d8eba98b33f3462c4e4f953a393a75dce4f18f23aea873c41f21cd41566769054a2a73abc50e8b8f25b228947a791531792453a5c7ca311d5e28e45bb92d8a5df3a449774c4198823f5a837c6dd0b021aac304906e9ad735ac6154e07958635ba6b4ce8f1ad1364636d80c3065a36447038b8ea37b417c8b78c351d7a46f2879ca9921e5456e8ad93510d92447436a8f851eba39ac8cf9223263e3b6474986d71e924a646038ee31e9a374c67b8d8ea33f456c9a886c9223a1b547ae802d1f0a09042b586db233e4c6484c8491090e1b74613832d172e3be478686d6a633374c8ad93510ad61b6c8cf86c9223a1b547ae8e6b1f0a2f1c1f686b50dae4c647a482e91712456c9a890370d912e26872846d1712468c6888e85065a3b8c7758d8a9ebb11843654f85a2b64d44364911d0daa0fb435a86d1090e11842808f850d963d7476d8e6b17121b5a8adc6d926a21b248ad922308c21b2c36b90ef03be496c5bc826504c608f478a8b7d0ba20f6435a846b1b964a2a92dd3510db2456c9118b7908c21b2c36b81df24b6118406f86caa4b7496c36c831b1e92492c82c525ba4b61b2a5bcd15b08c21b2c9a886d716f2494c9114b7996f23f9c36c93510d920fb423086cb0dae43bc8ad922303be368c11e926316fa11b435a846b25492de62308da326a2456c91186cb1fce1b640ef80db1db21b6418d823d16f2056c7718f151e9a47027f3c46111663f9c4228f21256239fc84686cb0db24d448ad922306361b241f686b50dae43bc2a081df174a37545618da31eee287454c8f4925ae309c4e489411a9628c464288c723aa45146cc915d1fc6341c7ab846101be1b2a7abcf570d924d448ad92231b4611843658d4b0dae3d2436c83ed0bd21ad4877854103be3b6418d8b71189a11ac23690232252182c69290c31aba3c7a894d12923fe0ef463990d5182a2d2a7abcf571eea302c37d8e85028a4ccc91088ff2672245c55382ed05be274c9ac846b1d5e354c4188ff31902289451c8b771d6a48046aa8d351d72316463591df21be2aec6b78d0f19d23fec2c084910d2a182433c930f1dba361a900cc0b006a4802911c6dd0922488a6d1c6d70da2368c23086cb26a2121c8ad92532445368e9a886d10d9214041f686d70782368c8ad869b090e39545f491a90bd2118436586d9211a43bc35a92c32446077c5d28be50a5247a468985830afe31ca8f4d15b0a521184365935107da1ad47428f8523d215041e085e90d363b546058d2b1bfa02cc839802d187e37cc8688bf718e6160c7234ba58db205845d2515b88c21b2c36c93510db61b241f6915b1dfa096c399825f0dba1ad42c084911b9e3f3c83a80c30dae0ba48778e0b1a62)))) (q (q (ReplayFast.packedGroup 6 0x38bc3634eb58da6119c41786c70d923f34422931b1d223ad497692b11cfe245c47f8909123e366c64a8e9f118e4c4c36686dd19e21b4c36d8c450d5a34c452c89411896414c23593390d9622cc06f8c311fa641dc7bb8f99143a46b45618d0713aa429474e9163144934c636d86d324e233b436386cd0d921b7475a86ad153220bc7e6884526363a4497692b11cfe245c47f8909123e366c64a8e9f118e4c4c5548c451a62272c7f18941189640dc99c86cb1166037c50e89d31eee3e646839359235a2b0c9088a311c953e660ca8f989d6b1b1c3698c1f0d9149760cb925c9c97287436c8e4b144a324c51c8eb51d723a2c6748e8d1ade2aec86f91e323be29145238c6b040216ec93f9198a6374c6c9774c45988a1b5a84fcc4d213e4c5a622cc450d9e3f6c69986d29fb73f6c7339253068a1b3c3639099234a36e436451a5988a1b4c7338fdb234a046408b86c70daa494c1a286cf09da426477590db222a33fc36450db8d9a1b6c86d92dea34b3f6c92983450d8e1b3c36891a50d91494e36984670d921b1c36a86d31fb61b349298ac31d22231c6b58f77188a1b3c5e986db200e399c8ed89411b4a13b484c8fcd206e2efc1ec92e9231e37548df8a59146239e25e9c6d308ce3f6c7338bd3022e046436386d50da61b3c2768c4521321b3417480c30d920f648c48c4d248e00dc85f92de97a71b1c36786d125d21b228edc6d50d9e476c36384ed075e176473390990a422f4c34790629fb7311436e856f0d9e1b5436991db0d8e0ebc7339099230a3f6c95086c8988b1b1c3678c451cce1b4c77891f3213236e43644ef19de2374c3654ef18d9a3ddc3638e6721321b4c36784ed188a47cc7788eeb105e3a444638d6b256239fc4e48941190a1b54971846d1586287436c86c9108a4c4c7e68bbf07b2469476e8dd31bb24d0462f9189122e22cc52c89d326b23f8c28291ad1a0e32049088a251926417c61a8f2f21a60c047ca8aa7244a1b3c36688ff1ba622cc7bb8d3913be45fa912ca99237e4892797c6cd0db647bc01b8e9d25fa3b8a7cac6cd23de00dc7ca8ee29d3b49c454c8e9c9dd7427c7754ef18d8e1b3c36892e90d913a7636d8aa919da3a72622c6d308ce1b4c62284610d9531164178e910d9a231c6b592b11cfe27244a08c851eee1b1c36a86d325c61b3c36c8c4503be3bc452c84ed1586287473390990d9221149898fcd25d22efc1ec918f18be4d04368891723123f8c4e993590232045c62685051a0e484447f8d9b1e5e1b6c5538c410daa399c36786d925c61b1c36986cd188a1b2497486d109da42641ec9189189a3cbc55386db122e23fc6cd8dcb143a20bc74888c71ad64ac473f89c9128232144228fcd2626317c7f18d071eee4d049ac9211022e046438d89d303be3bc452c8ac31e4e0c6c64d8f1101b64aac7438e8119022894649905f186a3ea46a6919908c222ca620ca99063646fc82b8eb91882326c6b480db1576437c82f8c93144a435c7408e87177a4aac0b0927e98831b3c97186d90daa1ab48634f278d5a1a042358f269e5f1b348f780371f2a3b8a622cc450d9a3ddc50e89c9105e3a4436688c71ad64ac473f86c70da64b8c3678f2f18823a844a0915d1fc6341c48b927115323bc452c8ac31cce4264364884526263f346259053268222cc87189d326b246b436d8aa918ae35cc6768b50988b443c3654ef18d8e1b54369846d1bb21b22864ce8111fe366a743c6cd125645cc08d810724f94b8e971910f0d954b8e36386d325c61b647178e8724a61b32743c6c70d9e1b4c2768e67213246241a18e8709fe43243684dd98da6376435a8e10a5c74b8c36386cf0da61b747178e86a5c74b8c88786caa5c74b8c77886d90d9e399c84c86c7188a349c19e83410dba1b3436986ad01ba0b3462984ed04b2030c3648c1f08da34a4678929f0c9a31cc8718cc91f8a49bc2c2933b020a4bac5bf8fad202a2dbc0df81b51e7249447114d278da6349c3674c458d9a1b4c0cd86cf188a349a971c6cd0d8e1b3c36986d125c61b22778c6cf24e21b4a7d4d16f1d7a3ea46b4cda11ade35a48f98c689b37231c36686c70d923f349864fa9a0aa2aea733c6d50d8e399c7d486dd1a621b227d4c6d70da6119c73386d30d9e1b1c79786cf1cce1b4c36e86c70d9233c47d48dcb18613ea65188e670dba1b3c36984911f5227244178e910d9a231c6b592b11cfe310475086cf2626211436386c91f9a317c7f18e670dba1b4c6cd86ad0922375c3418a1d1a0e1b4427683d91dd63bc406f8b711eee49c454c933319da3cf463b8461116531de52c89170dba1ab456189c918ee274c9ac8f4f20be3aec51c8a25190225048d64fa9a1a61b6a797c6c9183f1b743568cf108d611b460f4ef188c21b2a6cdc6d70d8e399c36986cf1b361b249718ef10d994b8e1ec84ed0dba124428092e30336118479786cb0d5a3ea49968c729b371b4c23386cf0da6399c6cd8d278dba124435686db0c12349c36386c919e231ca6cdc6cd05ce1b3c36986c70d920f64368819b1cce1b7424882591b361ab47918c5324c21934236846b21c633949758d8a9b37443c36550d39b96438a615c917105e30ac363884521a6366c7b84d99a1a64d0265ecf770d9548d682892351a99439e87386c696a328c45a84f8d890e132c2228f8c9a171b1c36c8d0b075e) (q (ReplayFast.packedGroup 6 0x277c86591d31e9e417c6769051147244ec7be9209105e211436386c91f9a4c6c36983d91d6a25043338db1122e4bd498390bc9b6336c441788450d8e1b247e6931b122e1b4461588b3188a063436c910d210a496485e88ff17cd36c636588b11b623662904c8c7262648228d6c6cb11663ddc8d64cbda636245c3689209a41232f49a04c378d8e1b4c36c8c370db21a3c98286d71d6a1b4c3648bc71a4a1b1c1ec8dd5075e25042768ca9181231b428c90850bba2fec2da8467146235443658659087e3c0c30d4d51918e4c4c6228da9143620bc74888450d8e1b247e6931b25da45746a889cb13be432c8e98eb51a72063436886d30db2401c6d28f7724b24d048ce882f1d22211436386c91f9a4c6c976915d2616272c7f18ef3122e29647a7905f186a28e48288c791b4232347fd8eaf1c9e3b0463590c922d14c1636984670d9931b636386d9075e31b498251e79a7a479c80b9057143a3ae46d28e7a98d331a454c8efaa27b1b646d28a1b1aa244f463450df954e437c7474efb9df637346d08e0719d133b654c8ceca4b3496470d8bf5220133b677d8dcd1b423234703cffb1d5e381c6768aa71ee5443636c910d19621b1c27983af1d6a3c6c8268d43196638e42388473084a108c6a28bd522161a343448bf91c9a2d1275aceb525620d0c36986db1d6a4ac41338c4525221b5a958d2b108ce1b4a673d0cb1efa34f48f38ce720ae287475c8da51a81443636384f32219339e89d8ce7192635c2958c82f1d221b1c3648fcd108a4c6c95892431fae39fc36688c726262d4c3678c5f1d3e30c475a90331282245c8e786d10db633c447f930d226a41dc369872f068a33b454c8a591552311436b89df1b5247f48f08a311bb61b6450d8da526a63aac8c24cf18d8e3ad436986c907b20d149218c4519e20c04625926118e61b2c60a90e5266540ce9218917118e1b1c3648fcd16a61b6c618903311fe4c343678ed10db2369450d882f1d22211498d92b11fae39fc366931318be3a7c6768a9914b2473c55489df223628c479590571d7236846468ffb1d5e437c82f8f4f26a6250489a50338d9e3b4436c8eb50ade1b6c12d92430da21b34061832d0d92311436386d705d2063481986d307b21ab4276849117da49848fe90031cb2342c8dd8d8b194a32645ab8fb71df13b4675a86db04b6490c368832d1da21b4c99086d696a72d4c36786d30dae4c8692186d11d6a47f43634b53a48620bc36386c91f9a211498d8e9112824c2c9588fd722ba1b3448b88c72626473c5a98f77264241dc93e86d30d9e30c452c8eb51552311436b89df1b5247846f5834508c222cc8d6913f1a7a33ac92186d11d6a37ac36d872f24fa376a675c6d9143635446d2913b22d249fc8548ceb20be414493850179a7a44ec6738c93202d37ae921882f108a1b1c3648fcd0d9a245c4639313239e25045a98f7726423a4498d92b11fae45744ef91e1188a1b5c6d48deb189a4c2c83b927d0da61b3c27683d91862296455486db2366490c36886db24fa3ad419692d4a3671b6450d8d511b4a0ebc8e98ef313963df489d90a920be30d48d98ebd1b4232347fd8eaf156a2adc7bc8fcb0c8232bc7b051b394b246cc8b74fcb988a1b5c0c686c71f96404c90f8b429bd71b6c75a92430da20cb436680c3237637ac5a986d705d247bc01a825b1b212d4e36984610d9549f636986c70d9e490c3688eb524fa47f436b527d8da61ab436786c70d920f643668c4b0d96037c6788c73182a490c9308c311d6a3114999c6db0da20cb436680c3237637ac36b82e9031a4ccc93e8b7116a632640b6923f173e3774082810917520bf4135830304a641ec36d86d10d9a030c19690db16ce3cd2618c6cf0d8e490c3688eb50da630c48fe86d698631b1c75a86c90d9e30c492186d1206e1b6460f8ddb0db530c681b81df0db147f627681170232118484f90db0d954bf636984610d95307e36786d70d921b1c60f92430da23ad436692fd0db60ba436486c70d560f6c62282390da640dc62592610d96077c06f91ef006e47f260fd0370db149c661a8c68a39f4c6c8e752438d8e1b3c97486c899cf28c487b4d71a0ae3ae46b8505598ae474c7a7905f186a44fc89d8a3920a245bc75e8da120aa32328c2cf4f202f415c82f90169a9b417c6a68c689c1b11b42358e1098d345bc75e8da119d241567fd90551d5d39ee7a78da120be39ec6745017a1be405c747ce8f1d5e31a26a0cf4f1ae3368482f8c8d1cf7437c7578ffa9923324473d89d51ae12fb6367849117d9381e55e8e069d1f2aec7474eaf9576381a62bc9d518ad36865618da0a3cf479c75750f7a1ee3aba755d1e71d553ab68f38eaca4ff43dc75650fda1fa289a8fed1fd0d9933fe67f86d296a72d4c3664faf88da1b4a81bd0370da5317e98d8c5e9f1b1a6c7c6530da61a3eba92ed25d0da931b636c868f18d943b636c868f0aea43b289ec9cb22792f5e5eb927f1a8205b47064eb58d9e1b4c2338eb518961b2a75acc451d6a063436b4eb58dba1b4c75a86d90ade461430a86c919ce1b1a75ac6c9188a1b1c36984ed0dba124475a92430d9a037c678927102c6307c3688eeb0db60b64235846d18624a7c67291851bae42e46c286d7016208e40b186cd01864ae401b927d1946038c5af933c983f1b1c3698c1f0d9149c693886d29c5f) (ReplayFast.packedGroup 5 0x10840e98e77229e277c7be8d3d24fe118487291ad22d243f4649905f1ce63534236846b1d6a3bb42fd868f185a392463d858d087a191c30d4d4d943a3fb46a68b71154e427c6ed4f9583be1b1c2768ddb213e3e5285acc4502c6077c75a8ddb04b642d48e2925f1dc53c9e2368f26a21f443c6d29181063631140b18a99128220bc74886d7108a1b1c3648fcd26364bb48ae930b1d6a1b4c6ea8a3103be41e473882391e6a38bc0c68da91fc6245c3688a5909da3ddc5e490c72662096c55390e91b7a119c230875b118e22cc8d69313197a315c83b8ce7177e46fc95591e722e63242673cc4514621b243698e2f031a36a44ef8ce6a21f443c3654c9191fe3242673cda514b21b1c36984ed1d6a272c9578ce7083e45d2863cc4505b206340ef82390da63ad480386ad1716431c5a751818da646044a0882f1d2231146d286d7108a1b1c3648fcd26364bb48ae930b14b208e40ef8fe3031a1b4c7178a312236277c8298da90da213b475a8f810cce231c9898cbd23c2058c18d82d917924cc412d8aa708d61184236864b235a44fc69e90f718f628747e190552556453a8c0c4610d9531ee63d8d6c978f17ec3478bc7230246c28e9c82f1d221b1c7e6931b25da45748f091d31a7a287489f8b8523593e06369875b128220bc7488c451b4a1b5c42286c70d923f3498d92ed22ba4c2c52c8fe30da638bc518911b13be414c6d486d1264e11844639313197a46b48f0913f1a7a43dc7c089cb22d243f46498a392662417c91a825b1ce62a9c6344f819d6a17ec36386d309da31147c085491bc6390c8b050539d6a414c793c4911e4d3f8e36684670da536963638da525d21b2281cc4870d8e13b481c4da58da611b462286d71b521b4c75a86d9200e36943638a1b128229644178e910d9221147e68bc726364bb4985915d1fc647cc99386cd118e4c4c65e9077176e46c44e593591de6277c7be913b2152417c61a8efb128220bc74888450d8e1b247e6931b25da457450d86d31fc647cc99386cd118e4c4c65e86d9178e3ad45db91b113964d646d28c450dae36a46548c0913be3df489d90a9261641dc7798a5920be30d448b83af0d1e3e6c28c8bfb0b6e28c475a8d39143631146d489cb13be3df489d86d30db2401c6d28a590d8e28e489e9051154e31e46d088ff19d2366c7fd8eaf1c9e3b0463591691d02337c60b8bd69df72a6477d9051146228e28d6c91723592ede5db8cfe9fc71b2436c8fe3176e33fa7f1ca31128220bc74888450d8e1b247e6931b25da457498586d30db22f1c75a91b113963f8c6548c3715324c1462286d71b52245c36890071b4a286c52c8f2b20ae))) (q (q (ReplayFast.packedGroup 4 0x1b246f68f8d18e635142bf8ef49b4b1b4c75a8da50dba12445dc4da58d8e369497486c89b4b1b4c3638da507b21b226d2c6d31b4a11843654da5988a1b5c0c68da504722f246d48fe31eee0c6c0b1910f0da647cc48b86d103be250452c86c709da3ad44178e910d9221147e693272636231c976930b262632f48ae90771e4e2a648038bdb1f5e4aac7ca91731ac22a9c2358461116646b462b9139143a324480b4bdb8da636940ef910f0dae3c9c8038a99128220bc74888450d8e1b247e6931b25da457498591f3264e231c9898fe3197a41dc622818d04722f246d486d105b229642768eb5139649749578bdb216a1084553914f1ac211848d691691cb643f469e927f1926415c82f8eb9153242d486f50079d6a311480382fd17153c9e4a0882f1d22211436386c91f9a4c6c976915d26161b4c88791f3264e231c9898fe3197a41dc62286d7031a369411c8bc91b520c6c0b186d103be29642768eb51e4e37a432b90e71f5e4aac4ef914f1dda47848e98bc71d5a287423091ad227e44ec649905f1ce63e545538c6920a228c451c4de99d6a1b4c36384ed221e47cc7938941105e3a4442286c91f9a4c6c976915d26164c9c46393131fc632f483b8c450dae06346d28239179236a416c81630da2077c52c89cb255e37a47698bdb083e) (ReplayFast.packedGroup 3 0x2cc5c38b611a5a45ac8788df120ea345a872cc4508ce1b5c0c6823902c63ad4837846b08da439435a86c709da3bac5b8926b1c221b22841c6c709da31141d790831cea383a62ac6c70db2173435a83e318aa1b64235846d0a8a35b43644c5598aa1b22707c16305b2383a935cc4505b21b1c276926b18c63852810c6d31b4a408497e4e0f9c1e3b4a97ed2fd0d921b4462282d90da6369475a86c708ce1b5c35a85fb1c1a41bc1f184ed08d611b40c69297091e430c82e903b257e43b49358e99255d4a5e6228eb50dae063487282d920de1ad436384ed1dd64a5c5b8905d24d749ac7f650218d8e408475a846b20e2)) (q (ReplayFast.packedGroup 2 0x1b3c36386d31b4a1ad481083e320714086369902108c21b2a810d0211b4a1b4c75a906f0da2119c3668ed908da11ac62286d7031a31540b1831b03be08e45e490e52132123c8618d25182a14ac8418e511c4a1b2462282d902c61b1c27683e3199a43d411c90231d6a41bc35a84211c2249749358c071836) (ReplayFast.packedGroup 1 0x1b3c8ad86d70da6119c6d28bb90686311436682611e752ee636986dd09222ee475a515b8da6456c23386cc9b4b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000804000000008000000000000000020084000000410000040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000804000000008000000000000000020084000000410000040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  let p : Wedge.Path := Wedge.restore27 z
  have hcol : ∀ i, Wedge.col p i = (z i).2.val := Wedge.back27 z
  have hord : Wedge.Good p := by
    refine ⟨?_, ?_⟩
    · intro i j eq
      apply inj
      apply Prod.ext
      · exact congrArg (fun u : Bool × Wedge.Word 6 => u.1) eq
      · apply Fin.ext
        rw [← hcol i, ← hcol j]
        exact congrArg (fun u : Bool × Wedge.Word 6 => Wedge.pack u.2) eq
    · intro i j
      rw [← adj i j]
      constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · left; refine ⟨h1, ?_⟩
        have ha : Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true := (Wedge.adj_pack (p i).2 (p j).2).mpr h2
        rw [hcol i, hcol j] at ha; exact ha
      · right; refine ⟨h1, Fin.ext ?_⟩
        rw [← hcol i, ← hcol j]; exact congrArg Wedge.pack h2
      · left; refine ⟨h1, (Wedge.adj_pack (p i).2 (p j).2).mp ?_⟩
        change Wedge.adjacent (Wedge.col p i) (Wedge.col p j) = true
        rw [hcol i, hcol j]; exact h2
      · right; refine ⟨h1, Wedge.pack_injective ?_⟩
        change Wedge.col p i = Wedge.col p j
        rw [hcol i, hcol j]; exact congrArg Fin.val h2
  obtain ⟨t, d, sh⟩ := Wedge.projection p hord
  have htl : ∀ x, x ∈ t ↔ x ∈ l := by
    intro x
    rw [sh.seen, seen]
    constructor <;> rintro ⟨i, hi⟩
    · exact ⟨i, by rw [← hcol i]; exact hi⟩
    · exact ⟨i, by rw [hcol i]; exact hi⟩
  have hemp : (Wedge.emptyCols t).length = 19 := by
    have heq : Wedge.emptyCols t = (List.range 64).filter (fun x => !l.contains x) := by
      unfold Wedge.emptyCols Wedge.cube
      apply List.filter_congr
      intro x _
      by_cases hx : x ∈ l
      · have ht : x ∈ t := (htl x).mpr hx
        simp [List.contains_iff_mem, hx, ht]
      · have ht : x ∉ t := fun h => hx ((htl x).mp h)
        simp [List.contains_iff_mem, hx, ht]
    rw [heq]
    exact holes
  have hk : Wedge.changes (p 0).1 (Wedge.tailSides p 0 51 rfl) = 7 := by
    have hc := sh.capacity.1
    omega
  rw [hk] at sh
  have hdbl : ∀ x ∈ CertH7.ports, Wedge.Double p x := by
    intro x hx
    obtain ⟨i, j, hij, ci, cj, hne⟩ := dbl x hx
    exact ⟨i, j, hij, (hcol i).trans ci, (hcol j).trans cj, hne⟩
  have hphys : Q7.OrbitH7.Physical d t p := ⟨hord, sh, ends, hdbl⟩
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000804000000008000000000000000020084000000410000040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 52, 58, 86, 91, 101, 171, 206, 215, 235] 0x80000804000000008000000000000000020084000000410000040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 85 ≠ false
    have hv : Q7.OrbitH7.ext p d 85 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
