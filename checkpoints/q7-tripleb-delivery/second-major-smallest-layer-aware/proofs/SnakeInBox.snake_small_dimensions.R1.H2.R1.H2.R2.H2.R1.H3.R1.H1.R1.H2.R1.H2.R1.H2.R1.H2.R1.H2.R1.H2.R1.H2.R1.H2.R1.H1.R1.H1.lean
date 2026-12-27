import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x110619268)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x17d6f32a6)) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x143856)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x12be50278)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x19226444809) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x15d6b3294)) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1722dc53897) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x11c63126e)) (leaf 0x1a233c66851)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1468dc)) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1762b45582b) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x13866927e)) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1aa2d44c895) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x1696cb594)) (leaf 0x610a212422843084)) (.fork (leaf 0x1fe2fc5b89f) (leaf 0x1318b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 58 5 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 35 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 91 [92, 83, 75] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 38 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 52 7 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 95 [91, 79, 127] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x11562326a)) (leaf 0x1ba344668c5)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x188f0a2ac)) (leaf 0x17a2d4568a5))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x148e8a512)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x13365f4bc)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x19e27c4780f) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0xde17c2784b) (leaf 0x1626bd578)) (leaf 0x87)) (.fork (leaf 0x1722dc5a839) (leaf 0xff5f73ec))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x13a8c4)) (leaf 0x1ae354698c3)) (.fork (leaf 0x1021e43a869) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x155ea4290)) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x16e2d4598a3) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x13de74282)) (leaf 0x2023846e8d9)) (.fork (leaf 0x1b627c4d893) (leaf 0xd8daa248))) (.fork (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x172ede2a0)) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce324638c3) (leaf 0x10ae0e264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 28 7 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [82, 86, 90, 94] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 43 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 37 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 55] (by decide)),(prev h 50 7 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 47 3 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 40 4 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 99 [100, 97, 115] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1358ba)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x15587a)) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x146685286)) (leaf 0x1d239c638a7)) (.fork (leaf 0x1c22844f821) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x12fe5827a)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2444688b) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x14b866)) (leaf 0x1f63cc758db)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x139842)) (leaf 0x1e2344668c9)) (.fork (leaf 0x1ea1d432855) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x1478de)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0xee5d5254)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x13ae6e4da)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xd55a3246))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x14f8ee)) (leaf 0x18620c21803)) (.fork (leaf 0x1ca354628c3) (leaf 0x1328b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 42 7 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(inc h 36 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 98 [97, 106, 114] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x11862926c)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x2b7)) (leaf 0x1ba36c668cb))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x14be9051e)) (leaf 0x1d239c64869)) (.fork (leaf 0x1722a453889) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x13f8ce)) (leaf 0x1b235c4c859)) (.fork (leaf 0x16228448889) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x165ec4586)) (leaf 0x6604c)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1025fd3f8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x13b8c6)) (leaf 0x1ba3646a8c5)) (.fork (leaf 0x18622c41803) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x159eac292)) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ea2f45a8b3) (leaf 0xf5de4258)))) (.fork (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x14167b284)) (leaf 0x1d639c718c3)) (.fork (leaf 0x13e26c4b81f) (leaf 0xdc5b124a))) (.fork (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1776e75cc)) (leaf 0xda19416825)) (.fork (leaf 0x1a232463889) (leaf 0x10d613424))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 29 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(start h 3 (by decide))⟩,(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(prev h 44 4 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(inc h 48 4 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 90 [89, 94, 122] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 41 4 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 100 [99, 104, 68] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x11161b268)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1548f8)) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x145683286)) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x1822844f891) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x12de54278)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x13623c45883) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x15e6b5294)) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e29c4b837) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x11e635270)) (leaf 0x1c234467891)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x14fe9828c)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x139e6c280)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ae27c4c897) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0x16bed029c)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x388690ca18c31061842) (leaf 0x106605262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 42 5 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 35 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 39 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 53 5 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 97 [98, 99, 101, 105, 113, 33] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x116e2626c)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x18c7112ae)) (leaf 0x1ba354668c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x149e8c516)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1346614c0)) (leaf 0x1c23646b859)) (.fork (leaf 0x1a224447889) (leaf 0xcbd9031e))) (.fork (.fork (.fork (leaf 0x19e1bc2780f) (leaf 0x164ec2298)) (leaf 0x5702e)) (.fork (leaf 0x1f22e45a8a9) (leaf 0x130830))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x125e44274)) (leaf 0x1b635469853)) (.fork (leaf 0x1021fc3b85f) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x157ea8290)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1e62d4598a3) (leaf 0xf3de0258)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x13f677282)) (leaf 0x1ce394718c3)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x12589a))) (.fork (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1766e55c8)) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ce35c638c3) (leaf 0x10c611266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 29 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 43 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 37 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 39 [55, 7, 103] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 22 (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 33 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 60, 108] (by decide)),(prev h 56 5 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 99 [97, 107, 115] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x11462126a)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x185703604)) (leaf 0x1ea3545a895))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x147e88288)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x13e84c)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x13e2444788b) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1616bb574)) (leaf 0x2023f460881)) (.fork (leaf 0x1822e45b8b5) (leaf 0xfe5f525e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x12263d272)) (leaf 0x1e234466891)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0xca12422843) (leaf 0x153ea028e)) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1822c456891) (leaf 0x12b8a6)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x13be704de)) (leaf 0x1be36c6789f)) (.fork (leaf 0x1b22644b889) (leaf 0x124818))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1706d929e)) (leaf 0x19222424809)) (.fork (leaf 0x1ca354668c5) (leaf 0x109e0c264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 28 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 43 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 50 5 (by decide))⟩,(up h 128 [126, 96, 64] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 32 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 46 6 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 98 [102, 106, 114] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x11a62d26e)) (leaf 0x3b86f0d019e3286308e)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x2bf)) (leaf 0x1d239c728e3))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x14ce92522)) (leaf 0x1de3ac5586b)) (.fork (leaf 0x1d22c454889) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x13766727e)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x13625c49883) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1686c9590)) (leaf 0x72064)) (.fork (leaf 0x17a2d45683d) (leaf 0x1035ff3fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x129e4c276)) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x13224444809) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x15b6af292)) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0xf7de825a)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x14267d284)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xdd5b324a))) (.fork (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x17a6ed2a4)) (leaf 0x1622b41882d)) (.fork (leaf 0x1d232462889) (leaf 0x10e615428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 30 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(start h 7 (by decide))⟩,(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 44 6 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 38 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 52 5 (by decide))⟩,(filled h 49 (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 34 6 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 100 [98, 116, 68] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x110e1a268)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0xe619431823) (leaf 0x17e6f52a6)) (leaf 0xea1942a845))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x144e82286)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x1c22844f899) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x12ce52278)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x11e23445883) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x15deb4294)) (leaf 0x1ee39c6b877)) (.fork (leaf 0x16e2cc4b837) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1388c0)) (leaf 0x1e2344678c9)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14f69728c)) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1d62ec5582b) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x140850)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x16e2644b893) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x14e8ec)) (leaf 0x640a813024043084)) (.fork (leaf 0x202304588a1) (leaf 0x105e04262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 42 4 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 35 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 45 4 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 96 [88, 80, 128] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x13683c)) (leaf 0x1da374688cd)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1578fe)) (leaf 0x1ee39c5b8a7))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x14968b514)) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2d452825) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x133e604be)) (leaf 0x1b235c6a859)) (.fork (leaf 0x14224447889) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0x19e17c27847) (leaf 0x14c8e8)) (leaf 0x4f01e)) (.fork (leaf 0x1822e45a8a9) (leaf 0xffdf83ee))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x125643274)) (leaf 0x1ae35469893)) (.fork (leaf 0x1f61ec3983b) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x156ea6290)) (leaf 0x1f63cc59873)) (.fork (leaf 0x16e2d459833) (leaf 0x12c828)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x13e675282)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x1b627c4d81b) (leaf 0xd9dac248))) (.fork (.fork (.fork (leaf 0xf21642a849) (leaf 0x173ee02a0)) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce35c648c7) (leaf 0x133836))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [83, 91, 115, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 43 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 37 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 103] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 33 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 47 5 (by decide))⟩,(up h 121 [125, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 40 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 99 [100, 107, 115] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x113e2026a)) (leaf 0x1d636c678cb)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x184f02602)) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x144858)) (leaf 0x1de39c638a7)) (.fork (leaf 0x15a2a4528a3) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x130e5a27a)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x19a2b44888d) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x160eba572)) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0x12f82e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x12163b272)) (leaf 0x1c234466891)) (.fork (leaf 0xfe1dc39837) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x152e9e28e)) (leaf 0x1da3946686d)) (.fork (leaf 0x1e22c4568a9) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x13b66f4dc)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1ae27c4b817) (leaf 0xd5da4346))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x16f6d729e)) (leaf 0x1322240c809)) (.fork (leaf 0x1ca334648c5) (leaf 0x10960b264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 28 4 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 60 6 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(inc h 36 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 50 4 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 32 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 46 4 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 98 [100, 102, 114] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x13783e)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x2bb)) (leaf 0x1b235c6a8d3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x14c691520)) (leaf 0x1f63bc768eb)) (.fork (leaf 0x1622a452889) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x136e6627e)) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1a22c448889) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x167ec829a)) (leaf 0x6a054)) (.fork (leaf 0x1822f45a8ad) (leaf 0x102dfe3fa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x128e4a276)) (leaf 0x1ba3646a895)) (.fork (leaf 0x18624c41803) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x15a6ad292)) (leaf 0x1ea3945a875)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x12d8aa)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x141e7c284)) (leaf 0x1d639c71863)) (.fork (leaf 0x13e25c4781f) (leaf 0xdcdb224a))) (.fork (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1528f4)) (leaf 0x7e0dc17827)) (.fork (leaf 0x1a232462889) (leaf 0x10de14426))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(start h 5 (by decide))⟩,(cycle h [105, 106, 107, 108] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 44 5 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 38 4 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 52 4 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(up h 94 [96, 90, 86] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 34 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 41 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 100 [98, 104, 68] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x111e1c268)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x1816fb2a8)) (leaf 0xea1cc32863))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x145e84286)) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14227c48821) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x13d8ca)) (leaf 0x1ee3646b897)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x15eeb6294)) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x11f637270)) (leaf 0x1a233c48851)) (.fork (leaf 0xea1cc32855) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x150e9a28c)) (leaf 0x1da3ac6686d)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x13a66d4d8)) (leaf 0x1ba3546685d)) (.fork (leaf 0x16e27c4b893) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x16ced229c)) (leaf 0x12620c09803)) (.fork (leaf 0x1aa334628c3) (leaf 0x107607262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 42 6 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 39 4 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 98 [97, 102, 106] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11762744c)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x2b3)) (leaf 0x1ea3946a8c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x14b68f28a)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x1ce2dc53827) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x134e624c2)) (leaf 0x1f23646b899)) (.fork (leaf 0x16224446889) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1656c3584)) (leaf 0x5b036)) (.fork (leaf 0x1722d44c839) (leaf 0x101dfc260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x126e46274)) (leaf 0x1b635c69893)) (.fork (leaf 0x12622c41803) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1498e2)) (leaf 0x1f23d4728b5)) (.fork (leaf 0x17a2e45a8b3) (leaf 0xf4de2258)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1428d4)) (leaf 0x1d6394718c3)) (.fork (leaf 0x13e26c4b88f) (leaf 0xdbdb024a))) (.fork (.fork (.fork (leaf 0xc21742a81d) (leaf 0x176ee65ca)) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1ce35c63847) (leaf 0x10ce12422))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 29 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(start h 1 (by decide))⟩,(cycle h [98, 106, 114, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 44 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 37 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 33 7 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 90 [89, 92, 94] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 99 [107, 115, 35] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x114e2226a)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1568fc)) (leaf 0x1ee35c5b897))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x148689510)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x132e5e27c)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x19e27c4888f) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0x161ebc576)) (leaf 0x85)) (.fork (leaf 0x1722dc5a899) (leaf 0xfedf63ea))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x12363f272)) (leaf 0x1a233448851)) (.fork (leaf 0x10c177) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x148860)) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1e22c456891) (leaf 0xf0dda256)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1418d2)) (leaf 0x1be35c6785f)) (.fork (leaf 0x1b22844c889) (leaf 0xd7da8248))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x1508f0)) (leaf 0xda1341680d)) (.fork (leaf 0x1ca33462845) (leaf 0x10a60d264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 28 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 43 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 37 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 50 6 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 32 7 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(bitC h 58 0 5 (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 98 [102, 114, 34] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x11b62f26e)) (leaf 0x1e2344678cd)) (.fork (leaf 0xe618c29833) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x14d693524)) (leaf 0x1d638c5586b)) (.fork (leaf 0x1d62b4558a3) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x137e6827e)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16a2644a893) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0x1a21842884f) (leaf 0x168eca592)) (leaf 0x79072)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x103e003fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x13c848)) (leaf 0x1ea3746a855)) (.fork (leaf 0x19224444809) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x14a8e4)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x142e7e284)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x12689c))) (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x153876)) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d234464889) (leaf 0x1348b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 44 7 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 41 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨⟨(conC h 4 (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 100 [104, 116, 68] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x110619430)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0xe619431843) (leaf 0x17def42a6)) (leaf 0xda19426845))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x144681286)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1822844f899) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x12c651278)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x15d6b3564)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ee2e45b897) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x138840)) (leaf 0x1c2344678c9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14ee9628c)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1d62b45588b) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1386694d0)) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1aa2d44a815) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x14e86c)) (leaf 0x2402803004003004)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x105603262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 42 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 35 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 49 4 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 91 [92, 75, 123] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 45 3 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 38 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x115623444)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x15787e)) (leaf 0x1ea3945a8a5))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x14968b288)) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2b452825) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x133e6027c)) (leaf 0x1b235c6a899)) (.fork (leaf 0x12223c46889) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x14c868)) (leaf 0x4e01c)) (.fork (leaf 0x1822e45b899) (leaf 0xffdf825e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x124e42274)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0xf61cc3583b) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1566a5290)) (leaf 0x1ee3d479873)) (.fork (leaf 0x16e2d459893) (leaf 0xf25dd256)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x13de744e6)) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b627c4d88b) (leaf 0xd95ab248))) (.fork (.fork (.fork (leaf 0xc21642a849) (leaf 0x1736df2a0)) (leaf 0xba1540e815)) (.fork (leaf 0x1ae33c648c7) (leaf 0x10ae0e41a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(prev h 28 7 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 37 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 92 [91, 96, 76] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 47 4 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 40 4 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 99 [100, 103, 107] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x11361f26a)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x184f022aa)) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x146685508)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x13065927a)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19a2b44688b) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1606b9296)) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1398c2)) (leaf 0x1a233464851)) (.fork (leaf 0xf21dc39837) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x15269d28e)) (leaf 0x1da394668ad)) (.fork (leaf 0x1822c4568a9) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13b66f280)) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xd5da4246))) (.fork (.fork (.fork (leaf 0xba1642a845) (leaf 0x16eed629e)) (leaf 0x12222408809)) (.fork (leaf 0x1aa334648c5) (leaf 0x108e0a264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 28 3 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 42 7 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 36 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 50 3 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 46 3 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 54 4 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 98 [100, 102, 106] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x118e2a26c)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x2b9)) (leaf 0x1f63ac6d8cb))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x14c69128a)) (leaf 0x1d239c54869)) (.fork (leaf 0x1d22a453889) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x13666527e)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1a228448889) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x14d86a)) (leaf 0x6704e)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x128649276)) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x14624c41803) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x159eac556)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x12d82a)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x14167b4f4)) (leaf 0x1d639c718a3)) (.fork (leaf 0x13e26c4781f) (leaf 0xdc5b1360))) (.fork (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x152874)) (leaf 0x15a29416825)) (.fork (leaf 0x1b232463889) (leaf 0x10de14266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 29 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(start h 4 (by decide))⟩,(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 38 3 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 38 (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 34 3 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 48 4 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 41 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 100 [99, 108, 68] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x11161b434)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0xd219431845) (leaf 0x180efa2a8)) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x145683504)) (leaf 0x1de3a4738c7)) (.fork (leaf 0x1c22844f891) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x13d84a)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x15623c45883) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x15e6b5568)) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x11ee36270)) (leaf 0x1e234467891)) (.fork (leaf 0xf21d439865) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x15069928c)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x13a66d280)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x16c6d129c)) (leaf 0x11620c05803)) (.fork (leaf 0x1aa324628c3) (leaf 0x106e06262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 59 5 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 42 5 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 102] (by decide)),(prev h 49 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 39 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 98 [97, 100, 106] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x11762726c)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x18ff1862e)) (leaf 0x1da394668c5))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x14585a)) (leaf 0x1e23a473869)) (.fork (leaf 0x1ce2dc538a3) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x134e6227c)) (leaf 0x1b235c64859)) (.fork (leaf 0x14224446889) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1656c3298)) (leaf 0x5a034)) (.fork (leaf 0x1722d454839) (leaf 0x1308b0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x126645274)) (leaf 0x1b635c698c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x149862)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1e62d459893) (leaf 0xf45e1258)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x142854)) (leaf 0x1ce394718a3)) (.fork (leaf 0x14227c4d897) (leaf 0xdb5af24a))) (.fork (.fork (.fork (leaf 0x1b21642a819) (leaf 0x176ee62a2)) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1ce35c678c7) (leaf 0x10ce12266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 29 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 37 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 33 6 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 99 [103, 107, 115] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x114621440)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x15687c)) (leaf 0x1be35c4f897))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x148689288)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2b4548a5) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x13e8cc)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x19e2444788b) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0xbe1442784b) (leaf 0x161ebc296)) (leaf 0x5)) (.fork (leaf 0x1722dc5a8a9) (leaf 0xfedf625e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x122e3e272)) (leaf 0x1e234466851)) (.fork (leaf 0x10a177) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1546a128e)) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1822c456831) (leaf 0xf05d9256)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x141852)) (leaf 0x1be35c6789f)) (.fork (leaf 0x1722644a889) (leaf 0x124898))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x150870)) (leaf 0xba1340e80d)) (.fork (leaf 0x1aa33462845) (leaf 0x109e0c416))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 28 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [75, 79, 107, 111] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 43 4 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 47] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 32 6 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 46 7 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 98 [102, 106, 34] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x11ae2e26e)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x63e)) (leaf 0x1de3ac738e3))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x14d69328a)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1376674cc)) (leaf 0x1c23746d8d5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x168eca29a)) (leaf 0x73066)) (.fork (leaf 0x1822fc5b89f) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x12a64d276)) (leaf 0x1b235462895)) (.fork (leaf 0x15224444809) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x14a864)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0xf85e925a)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x14267d4f8)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xdd5b3364))) (.fork (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x17aeee2a4)) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b234464889) (leaf 0x134838))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(finish h)⟩,(cycle h [113, 115, 117, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 44 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 50 (by decide))⟩,⟨(up h 95 [96, 91, 79] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 34 7 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 41 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 100 [104, 108, 68] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x110e1a432)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x154878)) (leaf 0xa213c2684b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x144e82502)) (leaf 0x1d239c718c7)) (.fork (leaf 0x14227c4c821) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x12d653278)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x13623445883) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x15deb4566)) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e2dc53897) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x11de34270)) (leaf 0x1a233c64851)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x14f69752c)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1408d0)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16e27c4c897) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x16b6cf29c)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3045f0bc1702c050040) (leaf 0x105e04406))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 42 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 35 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 49 5 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 45 4 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 53 4 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 96 [95, 94, 92, 88, 80, 32] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1368bc)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x18bf102ae)) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x149e8c288)) (leaf 0x1d239c72869)) (.fork (leaf 0x1ce2a4538a3) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x13466127c)) (leaf 0x1c23646b899)) (.fork (leaf 0x16224447889) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0x19e1bc2f84f) (leaf 0x1646c1580)) (leaf 0x5602c)) (.fork (leaf 0x1822e45a839) (leaf 0x1005f93f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x125643484)) (leaf 0x1b635469893)) (.fork (leaf 0x1f61ec3583b) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1576a7290)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1762d459833) (leaf 0x12c8a8)))) (.fork (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x13ee76282)) (leaf 0x1d639c728e3)) (.fork (leaf 0x1b62ec4d893) (leaf 0x12581a))) (.fork (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1518f2)) (leaf 0x13e25c0f817)) (.fork (leaf 0x1ae33c638c3) (leaf 0x1338b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 43 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 37 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 103] (by decide)),(prev h 51 4 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 92 [90, 96, 28] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 33 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 99 [97, 103, 107] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x113e2043e)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1857032aa)) (leaf 0x1da3345688d))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1448d8)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2b4528a3) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x13165b27a)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x19a2b44680d) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1616bb296)) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x12f8ae))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x121e3c272)) (leaf 0x1c234466851)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x15369f28e)) (leaf 0x1da3945686d)) (.fork (leaf 0x1622b454831) (leaf 0x12b826)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x13be70280)) (leaf 0x1be36c6b85f)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xd65a5348))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x16fed829e)) (leaf 0x15222414809)) (.fork (leaf 0x1ca354648c5) (leaf 0x10960b414))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 28 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 36 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 50 5 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 32 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 46 5 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 98 [100, 106, 114] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1378be)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x2bd)) (leaf 0x1be36c6b8d3))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x14ce9228a)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1722c454889) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x136e664ca)) (leaf 0x1f636c6989b)) (.fork (leaf 0x13625449883) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x1686c929a)) (leaf 0x6d05a)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x1035ff260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12964b276)) (leaf 0x1ba3646a855)) (.fork (leaf 0x18628c41803) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x15aeae292)) (leaf 0x1ea3545a875)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0xf75e725a)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x141e7c4f6)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x17e27c4b81f) (leaf 0xdcdb2362))) (.fork (.fork (.fork (leaf 0xc217c2781f) (leaf 0x179eec2a4)) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1b232462889) (leaf 0x10e615266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(start h 6 (by decide))⟩,(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 44 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 38 4 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 44 (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 34 5 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 57 5 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 100 [98, 108, 68] (by decide)),(inc h 26 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x111e1c436)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x181efc2a8)) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x145e84506)) (leaf 0x1ee3a4738c7)) (.fork (leaf 0x1822844f821) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x12f65727a)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x15a2444688b) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x15eeb656a)) (leaf 0x1fe3ec758db)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x11fe38270)) (leaf 0x1c2344668c9)) (.fork (leaf 0x1ea1d439865) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x14785e)) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0xeddd4254)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x13ae6e280)) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x1ae27c4b893) (leaf 0xd4da2246))) (.fork (.fork (.fork (leaf 0xba1642a853) (leaf 0x14f86e)) (leaf 0x14620c11803)) (.fork (leaf 0x1ca334628c3) (leaf 0x132834))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 42 6 (by decide))⟩,(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(inc h 36 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 31 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 98 [97, 102, 114] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x117e2826c)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x2b5)) (leaf 0x1ee39c6b8c7))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x14be9028a)) (leaf 0x1f23a473869)) (.fork (leaf 0x1622a453889) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x13f84e)) (leaf 0x1f23646b859)) (.fork (leaf 0x1a224446889) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x165ec4298)) (leaf 0x5d03a)) (.fork (leaf 0x1f22e45a839) (leaf 0x1025fd260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x13b846)) (leaf 0x1b635c69853)) (.fork (leaf 0x14622c41803) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1596ab292)) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1722d4598a5) (leaf 0xf55e3258)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x140e7a284)) (leaf 0x1e63ac738e3)) (.fork (leaf 0x17e27c4d897) (leaf 0xdbdb035e))) (.fork (.fork (.fork (leaf 0xba1542681d) (leaf 0x1776e72a2)) (leaf 0x14227c1081f)) (.fork (leaf 0x19231c62889) (leaf 0x10d613266))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 29 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(start h 2 (by decide))⟩,(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 44 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 92 [90, 124, 28] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 48 3 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 41 3 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 79 [77, 75, 95] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 100 [99, 98, 68] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x114e22442)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1887092ac)) (leaf 0x1f636c5d89b))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x148e8a288)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x13365f27c)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x19e27c4788b) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x1626bd296)) (leaf 0x7)) (.fork (leaf 0x1f22e45b8b5) (leaf 0xff5f725e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x13a844)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x1021e43b859) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1488e0)) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1622b448831) (leaf 0xf15db256)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x13d673282)) (leaf 0x1be35c4f85f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xd85a9248))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1726dd2a0)) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca35462845) (leaf 0x10a60d418))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 28 6 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 43 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 37 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 103] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 40 3 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 55 4 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 98 [106, 114, 34] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x11be3026e)) (leaf 0x1a233c66891)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x14685c)) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1d62ec568ab) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x137e684ce)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1aa2d44a893) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x1696cb29a)) (leaf 0x2102202402803004)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x13c8c8)) (leaf 0x1aa3144a855)) (.fork (leaf 0x15226444809) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x15ceb2294)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x142e7e4fa)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xdedb624c))) (.fork (.fork (.fork (leaf 0x1021842f859) (leaf 0x1538f6)) (leaf 0x1722dc1c837)) (.fork (leaf 0x19e334658c3) (leaf 0x10fe18268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 52 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 49 3 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 41 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨⟨(up h 48 [47, 44, 64] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 101 [102, 103, 97] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28325e6cbcd0b692f5e290851f0b912f562d88ae515d210a25e9c16d07ba16e2569c5a706962b4c1a44bd1863a2bda5e7c3e3092d2f360ed860503b92f2e2d4823317392f264f9825113e92f1e25685c8978b281c5878a08978716c421e855108592f062688496977f16bc0808bb2977b03c42d44bbb87da16ea5dccacb15ed2ede5718af6976b04a42d74b87970e16d25d9c1250b5d2ec602f82d70b592d462d682d716a12ebe0c0817d15e12eb602a82c30b692e3e0c28b8e95bf123c56f849497572bf41b4831706252ea61a9835917212e9e57e8317067a0c4a5d2c3e9091d2e8e09785fd02512e8624b862f09292e7e250857909212e7607585a897370ed41db85c8973310fc21d8af6972f16bc131810701be04925cac4cf09a617225c9c2570b1216b25c8c49f17212e1e5c384851723128c57b4b8f83062bc25c6c0ad015e2bd25c5c5770ad2091a5c4c46108ca2bca5c3c5b509022b8c2424b85839a072c5784b83836206dc57a4b81945628ea59fcb3f10b92dfe59f885a96fb2cfc42c4b7b967e215a5bccb3f10a92cce599877096ef2ccc3b74b7596661db25b9cb330ed52dc65998768964b2c943b14b6f964a1d825b6cb250ebd2dae592875c96d32c943ad4b17962e1d125b3cb170e852d9658b874096c72c5c39f4b61962e1cf25afcb230dc52d7659186e096b72c8c36f4b5996461b725abcb2f0d812ca659486b096ab2ca43574b2b96561a8a58fcb2b0d412cd63498b35163e1a125a9cb350d012d462cf8060969f130c2db4b4d82d60f7c2dc4b4b87d6145a5a4cb09076a0e9c1e34b4786120c2c2e44b458b720f5429184fc94d329a45784b43814e16925a0c86f07da21c259fc85115fe214a59ec74706461d2259dc39907360e741cf8af708aa11642e44b3981d216a258dc55d0b5200e42d94b1580a2012a52bc5b1031e295c0cb4b178e722bf439d4b258eae1d64590c5a9018216b419685ba963b1d1c2f9874896331dcc3ba8b2781b616a2599c765160a1d9a596c70d013e1c3a59bcb370e3e1c343878b2d166e2cc4591871f16661b4c37186f5166e1c8437e8706965b1b9c2f686e896671c3c38686c90bce1b2a59bcb3716662c8c3728b310dae2cb43638b290d6e2c9c58c8b1d16422c9458b8b15147228dc3234b15962a195258bcb170cc52c96592866c96432c8433d4b1d963a1a2a58ccb190d352c9e59386a896672c8c5988b2f16522cac37c86fb0dce1ba437186d30daa1b2436586c30d621a8c5998b1f16361a0c342867f0ce62aa43384b338d261a3434780a116652cde37e870a966b2cd43378af90ce12cd658d867296670bb42d24b238db22c0c36d4b31965e2cb43624b2f965e2cc45918b1f16361a5434b868f0d061a1433f8673154e19c2598cb2b0d492cbe59486b2965b2cb45958b270d4d2cb659486b496571a74580869e96531aac57d86ac964f2c64591869896332c7458c8688963b2c8458e867896432c94590866a964b2c945938a37146a1912593cb150ca52c9658b866096472c6458f868696332c7458c8676963b2c8458e866896432c845918a351466190a591cb150ca12c8658b865e963f2c6458d867496332c7458c8666963b2c7458f8a331462190258fcb150c9d2c7658b865c96372c643328b1b163a28bc516863c963b2c543254b1b962e196258ccb19163628c4517863e96372c543264b198cb62c5e2cf8656962b166c3244b13801218540054b118012184c0054b0f801218440054b0d8012183c0054b0b8012182c0054b09801218040054b07800a17640034b05800a175c0034b03800a17540034b01800a174c0034aff800217440014afd8002173c0014afb800217340014af98002172c0014af78b4216742e24af58b3e166c2e14af38b3a16842e04af18b36167c2df4aef801616640044aed89c6002a575c4e100152ba61fe800695cf0fec0034ae587f2001a571c3f7000d2b861fa800695bf0fcc0034add87e2001a56dc3ef000d2b661e2800a95af0ce40034ad5866e001a569c335000d2b461998006959f0cc40034acd865e001a565c2dd000d2b2616d8006958f0b640034ac58572000a561c2b700052b0615a8006957f0acc0034abd8562001a55dc2af000d2ae61568006956f0aac0034ab58552001a559c2a7000d2ac61528006955f0a8c0034aad8516000a555c28900052aa61438002954f0a140014aa5800e0a0c0024aa3800e0a040024aa1800e09fc0024a9f800e09f40024a9d800e09ec0024a9b800e09e40024a99800609dc0004a97800609d40004a95800609cc0004a93800609c40004a91800609bc0004a8f800609b40004a8d84d20022545c26100112a2612f8008950f07fc0044a8582f20012541c17700092a060ba800494ff05cc0024a7d82a6000253dc151000129e60a7800094ef033c0024a75819a0012539c0cb000929c6064800494df031c0024a6d818a0012535c0c3000929a605d800094cf01b40024a6580d60012531c06900092986033800494bf01240004a5d808e000252dc04500092966021800494af01040024a55807e0012529c023000129460028021000d293e002801f000d2936002801d000d292e002801b000d29260028019000d291e0028017000d291600080150005290e0008013000529060008011000528fe000800f000528f6000800d0005) (ReplayFast.packedGroup 6 0x328c5ea4a598b4a296452a80aa9a8b16bc5fd85f70255350e2d5837f0c320df26a0c5bd049217f41214d3f848e16f269ec23f0b7934ee12485bc9a730e4c2d64d37871e16b269ac37b0b5534ce1bc85aa9a630dfc2d54d2f872216b2696c38d0b592c2658483c69a570d442d34d2983ae16d2693caff07912c3658685609a4b13ec2dc4d238a3216ea690c51d0b75347e28d85ba961f2c3c2c54d1d8a2e16ea68dc4350b65346658182de9a2f121c2da4d15890616d2689caff02a9344624285b496172c2c2724d0f886216c2686c4370b65342e10785b89a1307542da4d0783b216d2682c1db0b69340e0ef85b49a032c1419d4cff95f6012a67ec0970b4533ee04d85a299f302642d14cf7831e16c267acaf9004933ce07685a899e306342d84cef897216da676cb0702f533ae10a85b899d3084c2dc4ce7842216e2672c0e50b4d338e07085a699c3038c2d34afd95fa0c4a66fc1110b59337608985ac99b704542d64cd9835a16ca66bc1970b6133560ca85b099a706442d84cd189fa16e2667c4ff0b7133361a685a699970d1c2d34cc9869e169a663c3490b4d331628085b8998710ac2d84cc1885e16c265fc1ab0b6532f61bb85aa997713dc2dc4cb9814a169265bc0a30b4932d612085bc996704ac2d74cb1825a16ba5d1cba30b5d32be17e85a4995b2bec15d4cab85f21692654c2ff0b49329e17d85a4994b0ec42d74b13962609aa651c631085d31ce2dc855318563072594c031005e16c414b85a696cb2d94594872d0e5e1c9439186fd0b4602d42d2870d0e261c0463986e70dd2325617285b696532ca43868c950b461bf43808c730dce01d43744ca1922a303448b4c9f830e06245784c9d86be2e4264dc0a90b4931c6638869096532ca438b4c99979227ea64bcbc913f13256594871898cb319435e4c5f98be1b32649c42d0b6132464e7855f13a1323e46281b9118d32363fd83a10ff9322e2d5839b06360dfa644c915094a245a643c4d50b4932165838af4990720dc59188349903202440587fb0ffa1fbc2ff87e698ff231422088c698fb0e2c2d64c7b8b62065c2ed8192984b309415085a498b32e6462c8af698f303bc2d44c77894212742e44c758466034c10f4b35881e0a4c2154b2d867a0d0c5794b2396462cb40a585a8965b0efc2d24b238b5e050c0a385ad07861692598c5af02662fea597c5af0266049c59bc109020e2bc25aec1e7094a16d25afc5b9040208841074b1795f20a32592c5ab06fe188c1bd4b338b5a0ca41cd838e963b23140e088c698df31bc58e8b33164a2d9c3aa8b1716be2d7459b8b2f16622c8c39a87230e6e1b9c37e8b2d0dce1c8c35c80810b452cb636086d5165a1ba437387250e461b24365809d05d61692596c6e30da21b8437b8707165a1c6a5aecb5d0de21bf43824b5f8dfa2d7c383871d166e1cda58ecb190efd31be3c9879118de1e0458e878298df2d9c3a88b6f16ee2cae58c877c96cf2d9c5958b290e3a31bc5af870896571ccc59487170e1a1c3c39887250bde1c8a594cc6f0dfa1c12639cb5b0dd931be5ad8b5d0de52d6e5ad8c6f18e62ca45958c71166931ce63286be98df317c3674c7198e231bc2d2868d05421a3a638c5b30b521a3c01e868c98df1a34612868e98db210c584884498d721f4583887e98d316dc445841f111930ce2db895109ae253a5abcb57186616e44e2855513852d5e2d88b57186616e44e1855713892d5e2d389c3045e2712619c9c3183227125e4cbc913ea30ac4f94bc98b722f244fa8c3313e52f265e485bc9623286c5888a1c98cf288c5898a2496bf2d7437b8b5f18be2cc43694b5d96ba319c6328b5698cf317c3684c658d7216ac35d8bad0b452c663b98b190b5e0d143ba4b41968216ea631c10f0b593186190837698bf1b245d886ca94db16a40748a6d01d5317657b8c5b96062bd262cc3d308612b6e2d8842d08620a5456d8af698af132c26485c898ab30cc2b1824898a70e741cd8b9898a316cc21a8437053a314457b84450b9131462218c48989f0df42d54c4d86420df2625c9a3042e2692624c44915ed311e2a38540988b2c845d88389021d310e20185450a8131060e384410b6130fe20a85b6987b16e427e862d09fd30ee1ba85aa987307240e18af4986f1fec3fe83af0b5530d608b85ac9867093c61585b8986309142de4c2f8696169a593cb27068216ba616c4690b6d30ae2ba85aa950716c40cb8a570b7208541078a8314ea2bd2614c3eb0931309e209841915e5309601d85a8984701dc03c8af0984308241038af0983f114c22e8af6983b13e42dc4c1b8a96151c2a785b902ce063a576c9a30a4e269256ccad915da172260cc22d0a9a16c260bc5af028a30560688ba2982723ac23b88ec98230d741ac85c8981f101c5794bc993e627d45e4856b0b69303625884ab15ed302e2fa80ec981313cc2788af2980f06bc2d94c058f5e1f12601c3e91803126430d849297ff12242da4bfd8932187424b4bfb824e16ba5fcc2190b8d2fde2d2814501552fd64ed8b0d13b92fce2d2814101552fc62d7813f177d2fbe20084b897db268c4d285310a662bda5f5c0ab0b492fa657b83d309112f9e26a8ba097632ec416a85a497cb23a447e4be392ba2c2c4af4bd994062f625f0c5a5028a029a5efc3950b592f76100824097b72f145074bd9978a)) (q (ReplayFast.packedGroup 6 0xe6c69c4e098642169a626c1330b4e04dc62685aa9c0f1c9439180b701722bd2702c5a5028a32da701c39f0b91380647c8dff921a248a6fec04d19fd37ee49189369bf3217c6de88609bef16bc0a28df581b22eca6f9c1711a25375655b8aaf194d379e2d38de70b4e37542d74df18b660f8c24c8ae71a1937b66f68b91092937be2d98b9915ee0f8c6864ded8c3a0b2c6e54deb998e2ae46644de98a8615242e44de78c4230ba6f2c9891bc7266c4d54de187d615746864ddf96ba2bd26eecd711ade2f6c6b98b7717b235da60bc5af0266305a6edc39d15ed2c261da80b5161137663ec87ee9baf0d7c6654dd59996333409b8b271745374e2d882950a96330664986291981374615f8cac97731694169849515be2ee46574dcf873a34ba6e6c2c10915372e5c88af707c612626e4cac1185d371e1488b169b8b169c18d8d4307362b542d68cc9164e2fc25f4c5b10a8a0f64661ccc31576343a5c3c5b5170e2e441608be89b87088c63a4dc1859e32b26dfc5af026204f45d14c4f8b5e04c409d8cb2985715dc61585b4959332f45648c4e9b6716e46d68db29b5f36bc2d64dbd969a05a42da4c4998920eac1d68dbc98930e9c1d683af075631242e44dbd88962bda6ddc5b1044a00b467b4d39865234e2671c5a719c617c46724db9858e0e8c6964db785262c5a6dac4f50b75334e669860319a936ce2dc8cc5199e0f5418f8af695cb333c5728c1c9b6312f42628bd698b331642d84daf858e0e745efcbdf0c4a34ba6d6c5230a4a2bda605c5a918162e726d5c15f1a2536a607980f515e9369e2d88167045633da615cc2b04a216e26d2c02701ba33d26d1c1f5099a16d26d0c3e71a4d326664c84c303e216d264cc4c70b612d365a683db0b6133e622981b90b6133ee2d18cfb0bc633e258ac981133131964b8894518c9354e48d892e9ab723c44854b7b91e224125bcc8cb11c131a663488b496eb227c45a4c6b913e22ea636cc6d18d5356640088149abf200440d4d519aa21faa6b0c7d50fd5358e3ea87f096c32d843e24d698f0e1e8258ccb190f3535ae3c3879a9acf359c4d38d6b1325359e6198d6b132930ce6198d671ad225ca619cc331305359e6b28c651ace251a6b2cd5d1aca24c26aecd5d1ac624726aecd5d1ac2241a6aecd5d1abe23ca6aecc831aba238a641cb41190623325a0cc69168222da634cc691ab22dd45bc886698d331a44504d599ab22dec6ad882c9ab3355c6ac88169aaf35546ab88029aab35446aa87ec9aa335446a987d69aa32d846a887c696c32da45b087b096d32c645b4879c94832bec5208b8516292c665b88b190f112c4657d807700a203fc0254c5d8392111c22681c318b9353e0a6806498bf07f40314b6f96de1c4c62f8d4f0e552dc65b78b7116221c526a6cd4d193135d66a68d749ae335c46ba4d9f933e26c26cec9a1135d366e4cf89ae9b3325e44c74d9792f226326cac93b163d364e48989289b2324444944d8f9226249a6c6c911124d362e47488fe9b13230446b4d879186235a6c2c8c311b1360e5b188aa967f208459f4d8190462cfa6bfc7f9101935f63fb880c96cf1fe44074b658f9a1f82637cc6f0f792d6e63787ba96df2dbc5ad86ee96df1bac3814d77942235da5bbca11142d35ee6bd87a4965735ec3d14c6f9af631bc3d34b7396e61e2a6bdcd7b16562ddc5b78b6516ce1d4a6bdcb730f1d35e65b9878c9aef284c5c04bdb940a2f6a64cc9f1193135d64f78c98992f27b464b4d7393d6325a6a6c9c11a9935c64df8d4c98e326f46384d6f937631c25a9c9b916a535b64db8b529ad725fc619cd6912dd2c7e4a68b1e96ab252c5aa4be392922f8c619895697c72f8c4b24d699ace35a44a18c3312a535a65f189609acf24b46b2c9191ac7240c6b0c8ef1abf237c6aec8c9190722cc5a0cc6911392d8e4368b6296d721ac5b54b6d90d22db2635c86516e931a65bc8c6918d6218c5a0887298d731ac4404c6998d2223a59fc833167d2dfe4188b7e96fb20bc5be4c6d90562dea5bccd5b16f231b44148c83107131b663688469ab7204c6acc7ff1aaf1fa46aac7d31aa71f0c6a8c7ad16c31e645b4cb190f092dc63948c5e9633353c58c8b7116d21d2c3938b6096332c643bb4d4f8e222c4637586fe96b319fc5ac4c678cfa2d625c0cb8118ce2c445104c6798ce28a25c0cb811a9e2c4450f4d4f98ce289a6a6cd4d13b22d5c4e64d4d97ea2792638cc7113ae2d5c4e54c7197ea278a5a9cb5313aa2d5c4e44b5397ea278258fcb1f1866256a58fcbe312d12d565aa8c3312b12d565f1896698cb3194619895498cb2f8c4b14b6396c631945a0887a98cb31ac4444b6398d2225a5b5cb6b16c62d0443c4b6398d6221a5b5cc6911292db65b68b6b168221da5b5cc6b11092db6634889296eb2dd45b68b4110e92db6635888296eb31a44484b3f967e2dd4641884096eb31b44274b7f96fe2dd4641883e96eb31b44264b7d96fa2dd4641883c96eb31b44254b7b96f62dd4641883a96eb31b44244b7396e62dd45b2874f16d92dce58c877a98bf317c5b98b6b16c61d3262fcb190ef12d665ac8c5f18ca2d5458f8b5318e1352e19285aa9a93250449f8d49127e07c44a04d49969e16d26a3c4df0b4a07ec26e85b294ab095c61485ba97ab2bec037805d0095328e2a185590a812ba657285b115d2) (q (ReplayFast.packedGroup 6 0x14446dc4eb39d6616e26cacd9517a52c7e58f8bd29b2f2c7c6cb4b7d96fa2db2595cb2b0f6d35ee6bd87b897a72f4c6cc4b6397a6262a5f1cbe3123624d26b2cc651c2a319c6fc8d6496d72dac70a8b6311593b465b588a89ccb2dac4534be397c639925aac93916a93b3e11b85a89c83390409c85a29c83169c1dc85aa9cf739ec2d7807b176a05147204dc188be0afc6e04b4b969616ea766c133026e38246644c6f98de16b2765c133026e38246634da5830a369259acb350b61290651e8a40974f2a645d34e67888e30e42268e669ceb087473a4e859d0a16ba68acd150b693b261b182bd058a32b2660ccc10b61334e66985b09c97392c3d54d699af235a2763cb23077a2e8a64dc5a500b6326a696cd2d0b593b1620e841b15e53b0e11482270b8d3b062de8c2119693afe6108d129d7b24dc5aa4ebb9b6a13bc65a4eb981ae3ade01b8cf495fb0c6457e4eb58b76148c1f28d1e9d67339c6758d4b1832331a758cba715e532f6101820515e13a462d58e9119793a5674a85b8974f2a545488361174d3abe03e807f15e1325664a85a29d5b36546cb4c419136228a74ece9d1882171a74fce9f191216d2612cc250b513aae2d28c9b0bbe2faa754c91f1d4f39944998be29d4b1ea407e87aa9d47169401c8be0993b1ea43d58e2119393a8656b8af69d3f24540f589169bf724346fd8b549883231462088c69d3b231c46281bd038a3a6e2d98c7f0b613a664628609118d310662081bf0b65354e6a98c64981f10346074e97807216a273ec5a901b239f2670c2650b5e165c2db4ce58b4e33942ee8ce0985730ac2d54b4b8aba2d2a74ac3210a8e3072749c5970b5d3a463138c3a9d1f2a0457a4e8d8b5a1f946468e8b8fde20125b8c5a30dfa2dc26f2cd6f17a63792744c9ab1add2b3e2d68ab1159e2ee2743c46b08da2bca640c80b19021f943f74e85996217ac5d94e8382b606625fccaf1184633d2625c9a3134a312c5fc4e818ff634443fe4d4b9a960c8c2d34e75843616ec57a85311ce939fe5e989889cfb08cc59c4e7b85d20b9c5794cb9996e17a465c4e799762123a682cc99097e34125a6c4d1091d36f66de8b4d0b6139de2da8d030bc6341a5d6cbad0b4539d65808af6950716c42dc8167150539ce1f48d2699bf2ccc57b4cdb8b5a336c2f28cde985313446144e71993212fc6944e6f82b62bc2531cb4314c632da6a5c0bd1a9616e264ac075192a1692736c8af0b66233c4688c7f11362dd26e0c2e11b81391e72381030b5939ae05880b30b8d2a165428af49cd3169c1908547198d2f762de824d17b9309601e8c250b652dc65b78b7115521c32733cb0515ed39265a68e491a4d37766488ddc9b2b35246ca4c659c2e35246324d6d992235b2619cdf91c2e35246338e15186626625f1cd4917c535e66fc8d7898db38546364b6d9c2a2db25b5ce1516d5360e70a8d82965737e45954b739bf22dca6bdcdf91af52d066fc8e1518ce2d02634cc671bf238546344d519bf2319c6a84d559bf2319c6aa4c8398ce37e470a8c8311c12c666338df91631355e6338df91aae20525b4cdf918ce2da25b8cdf918ce2dc25b7cdf918ce2dba5b2cb5b16c935c66488d709a9b32446a64d75992235d2638cc9118e135be6488d6e9b33385c6cc4d979c2e365a5aacd4916a92c7e6a4893d163d399670b897497a7385c4bb4b4d969a2f4c2da4e6381aa035c5784e6199021f3c3ec4d11875a0eac57b4d159a2a18a46884e5f918a31744634e5d8b6206dc0158cd4975b2eb42d54e5b8596124a72cc5af01b2395e09f8cb09cab16bc0a0807319652d866338df90f2e2d82729c1b3036a171a728c299051e2c5a727c8b10b66234c46a8e4d991e22e444c88a29c971ea470f835b0b4d31f646788d1191e22645ba4d2d9a5a189c63e4e4987fe10145794e4786ca16aa637c39d058e34da722c4030a81368e29385ba96b737e45ad8da30f2a2cf47228c6e9b472cac6374b3d9c3e1e0270bc96b1b6a25b26fcc7471bf21d1c3a48e17167a16aa70bc0bd0b4d37e62dc8d4b0e91324664885ba98cf319c2d14e159c2a16d46fc8e170b6135262d18d491b4616c2722cb731af5324e17082cd19592b862d88293166a2b846494ae78b2216da56ecadd15ce125a721c1ed03e6171a60bc5af00e6305a554c725016a1c8a561cac315522bca720c5a51c7f0b841718af29c7b2b9c56e8490974f2bcc604832b174d38ee048808d1a5138e62bf85891a7538de2d38af3165a0c5c6f54ca795662af46534e35993233ba719caa9154e32aa558ccaf156232aa6e7c5ad058e373a718c5551c5f30642dc4e2d950a07ac57a4ac783762bd26fec0591bf937d62d7813f1be937c62478df109322b1c57b4e2b85a6123a714c9ad1322265a713c3cb1a4d38963d480fb0f552d662d583b50732350a69ac8f51212247a699c5ab1a66188469a4b6f8dfa2dba704c1331c1216aa633cc6716522d62711c8cf114622e2710c7a906ae1eaa70fc7a901ee1eaa70ec5a715ea36a40148ce29bc337842d94dd3972230045d083e505922bda6e4c2951b92374a70dc5a706360d5c6644e198fa21f62567cd2f159e31f270bc85f17a621826d1c93f1b46250270ac85f169a2182709c499158e123a708c3d90a05383e3fd83ab0ff9383609a81310b8d382e18a8afc9c070e647014d398b5a) (ReplayFast.packedGroup 6 0x23ea795cc8311f12cae5958f2a9af735ec7954b7f903e2dfa794c7b51e513ace6758eb29f233e442de4d419a8216f26d0c4611b41395672a85ae9c932a5c54c8e489ecb119c7b24afd89d62bf27c0cf8118d93bfe6048efe9c0f32f47c84b0f98ee0ea42968b0e9eeb1c943918f751c0d3cd679a89a4998305bc6894dd185a237426abcd5718d930d666e8c35164233027aacf5513453e5629589a49abf20146af4f938b6e12fc26a8cee9f2309345c28d3a9f1f36b46904f8d8b5a0cac1b08d369f1713446f04ce98b660fac6744f89839632d279fc7fb0ffa30dc79f4f8789ce16e41268b851d753e1656b8d229dff3bfc7a58af29f0732f469d4c05980a358a7a3caa11e8d3dc64758f709f031f3c6ab4ce78b6e135471f8cee9eb7376c69b4cef8b6e18cc6774e019906380475e4f2d91a23cb2711ce231eb53d8639287231ec2381a675c5b919d617c46734f7f9b5e34e457b4f7d960a2c727bdc5451ef3139c77d4f77934626945f6821d0436316a7bacb071dad3dce2d78e85174601e459b4f719a6a3a9a7b7cb6313352bf61b08afc9cdb226c2d885b31162323c5bc4f33918a231c5638f329d333cb474c8e6c9edb22e47b14f6b960a2bd27b4c81d16fd296e52d8e8e9ecf1ecc7944f65857e324a7b1c8cf1e593d865828ed69ebf2d1c6d64c9386c6324a7aacf55134934061cd8d009ebb30143ed4bd9980a35825e9c8c5118e2f4c22b85c8992f325c5ec4f5b9e5a23d27acc8c50376231a63ecc7d1e593d5e4c289091d512df640c8b7c9bbb388c7964de39b3639fc6f18ddc9eab086c10e8af49887139c6214da39346368c4d24afd86562bf26d2c03500e236927a9c5bb065214cc6914f518636350a7a7c5710ade17227a6cc8f11312de65ba8b789e970f347394f4986c20d8c5794f4795362e441648be69e8b128c68a4f4387ae140a65cccb90b4933a66138ce898c316ac2b98c609e331fec78c87fc9c4f0f847134f4187ca300279fc3a70b91396e2518e5a9e7b2c8c7424e918b5615cc1908e909c4722c42d985b11136323c7114f399e7216ea6d0c3d11b4131f645885b3114a22e463e4f0f8b720f5c7874f3b86522bda79cc58316953cde5818af698d331a45bc4f358a5614bc2e44f33888e2bda798c5b708be13446774d5d87d63572797c383070234726aec4db05a6160c7694d739ae62f62775cf171dd5359678d8ed51e2e3592632cf1b1daa3c5c76c8c651c2a319c6fc8d5d125d2d8678b8ed516c1377678e8ddc96a73c6c78b8ed51db232446fc8e171a9238546338d6716a530ce78d8f171daa3b646194b799e362de26c5cf1b1b152f9678d8be498d33b5478b8c689aa33b5478b8d509aab3b5478b8d5496333b5458c4d579daa3c5c6ab4b699daa2da25b7ced516dd301678b8c0496cb3c5c5b24b5b9e2e2d6c3e687e297b73c745ed4bd99e3a2f62796cf1b11c93cae78b87ca9e533c5c3e44c839e36239a674c5b309b60a7c68d4d3b8b7a34ec2fd8cb49bb70e6c6ed4a8b9a162a2c6744b419e2e3c6c76a8b4116f23c7c6414dc78532371a6afcd5f16f93c9e3038cf09e4b151c77d4f2387b22ffa790c5b1045633c278fc8af1d3222c278ec5bb13fa16144ff4f1b91b616dc23788dc99031fd46404f19874204742d64f178f7e391c3e04e618b5a1f9c3f98e6099f3231467c88c69dfb16f477e8d3c9e2b35bc5b18de29833265c48f8c189e2739fc4cd4f118822105c5794f0f8b72148c6624d599ab231b2786c5b902ce09346754cd782ce335a785c7fb02361ff2784ced50b4a1c3c5548b689e0b10547824f07892618dc2484d2795e63a1c6934b7196e23b563738c950dd1391e7238ed50b5d3c1626c84389e07399445e4f019d7a379277fc409081e2bca77ec60d18612ffe2da84bf17fd3bee31985409873231461c88c69df32df4402881898333a9c4c24a679a52299c6814b7d9db22df26b2ced91ac931b676c8c6c96ff3b645bf4d819db2360259fced9167d2d0676c8b4098d33b646344c839db2320a718ce31183216c277bc1ef0b693bd62d7813f176533065c98b4a9cb316bc1318e5898b3169401c8e049c3320246408c8d1c312e662d88b9918b20a546604d119a2216aa6fac58305a23b4a72cc5af1cb217ac6fa4ef38f520d7c3d54e0f9c1e16aa563c8c5089a231a750cdeb1d423322778c4d51de139d64d189a50a6639d258ec8c5118e2c745634ef18b6e38fc579840d19dd3bbe69586171991352e6a585aa97df16dc25f8bee94df16b40a08cdd14de318a776c08f012233da775cb730f3e1ecc3e487cf0fb13ba65c88d9905962e82773c49d16152d7e2dc8b5f044229d653a8cea97df16dc2688bee9dcb16442db4ee38b5e036c5f84ee180b63aaa76fc5910b6d3b761b4836b15e5307e4628c1f118d306660c822f0b72151c2d34edb8b5a15ec1cf8d369db3209c72088249af735ec3cb879e9ceb268c73a89a49d9f3b3c2d98c1d8aba16ea65dc5b906420f6465d863918393b5e183830d15ed34962dc8d250c56333a76ac3670b553b4e2478635092134be591813f1a5d2f1e2538bc69b332e4457b83e509312db64d48c7096cf15b45874d7f9afe2d9c3fd87fd0fe61f9c2ff87e49a8332f41268d409cab040472a4bd3918a231c647845b0b612afe55f8ab5195137166e285aa9b73143c2d68bd71b5a)))) (q (q (ReplayFast.packedGroup 6 0x16941648caf159612427f6cfed1c623c9c2d84e4f91623b4445e8d851c9e2f94795890d1b263ab46cd89231d7a39fc4cd89ab1ade35345bb8c971ada26a44cb89851d4e247c80e89089d2f3a5c73e501f956a3432668c2d309aa2b7a800c4d51c552ce619485bb0a4a139c68f4f898b7a333c61e8c2b1f1216d2793cf271671315e2368c569983055c6604c0f95e6303c8004b13846a2c4a80ac1b120292ce67188fed19ed3b3e6128ecf16713316662862319a14076451901c9b6717242b68db2a03b3e9c47a4a719fce245a7bacf0b1ee932167858c851d01369e2d881ef005a369a535c2210466087a539ca7314d631e253bca7714e231e27a0c15919812a8e5518a9f154a160c7a04fbf97523efa5dcc32917713c4622081c30b612a3e5478a911e22134468d501b875a39d280ccf1f1ec5405e45c8fff9ec63ffc4634f3d9e323cf280ac16119a9404e47a8f7d1ec54046534857d1df93cf66468e810b5a2c047858af49d2b16e42738e9496772cec79e8d2ca01f16dc25f8ce69a030c6c6804d199bb62e4468c8af69e9713c47a5500d810a02046944d3f8b7a29a42c18d3f020216b2805c2cb0946126a5decd7b16e235e251fc079004e28fa63cc5a918f217845de4fdf85a6160c7ef5009965a302477d4f379c423cdc7124b27867e2c9c77a85a8a00f157461385409d1b04042d587cf1d1940166508b011bbd3f162d385b90642151c5728b2d1f89400e5c883e308be3f8a800ce871fc934266ed85aa97bb16f459b8bdc99ff013c02b8cfe96bb05945ae8d0895cb16e4190854715c93b362a38ecc995716bc7318bf0962f0a3c14d8b169f8f1694591813f1f8e32aa7ffcf63158e111c4624cb7835232da569ce4102662b4a73ecb211cf932de0d38cb69b43104c6d04c55810e02246944a698b0a16ea523caa315422aa476b85a496572cac3d48d7b16e61e0c3c085f90f553ade2dd85ad0b0e09627e7cfcf0b4d3eee7dd85a6957b0d6455e4db7981e36da51fca3f1d6d2f465e885a699d32a3c6744fe589d23f9265fc55d197d31d60bf8c749ba311946e84f459e8a16d27a5c4611e953c8e79185b497ab07345ea4d0b9646342a6efcddf1229292e5258a471c49294e5288a4d1c492ffe5ff85b494fb29f45298a6897272e4c62a4d179a2e16c252bc22114ad3fc67f885b49c57160c7154ffd960a32827fdc50b091d3fe65bd8fe09fef0d7c6174ff59b7a34a26efc9171d3e377a7f9cfab16f13fc60ad8d2899d316cc2ae8ce8983b36d41008c1d1c893fbe5908b389fdb151c2a285a7005a16c252dca6714b6340a757c5af166e3abc6fb4ebf9d7e2bc25eac05117a9335e2d8822119ad318663085aa9c5f155c7174feb9856159c69d4fe9922e24541da83b71fcd29665368b9d14b22bd265acce10b2232d27f3c4a9095e1722778ca93151e2a4477885b69fcb0f3c7394fe389a22ff273cce7917d53f864908ea696bf16e40b38b5e9fbf13545d24fdd984a346a7edca6d15e92cee2d683bd1a5932fe2d98ecf163632fc3038cd8973316c42008b989c07380c2278b3a982b16bc0998c149d6f398c75b4e198fb239843fa8e1894c329845328d0699f716cc268841507d6346a792cb271e4936de5798e3f1b6d38362d18e0d19f53f660b381e09faf2ec424a4fd58fce355a79acf3513453cee79d83969f8716943878aa916313eb644c8fac9d2316ac15f8e909f5313547d44e258f521eac2d48e251f85342e5d882f7196d3bfe5708af6997732ec2dc4e039c06114459d4b8997123bfa53aca751a153f4e70d8b9c9fa32b7c6ed4cf580e233d27e7cdeb1e1d3f362dc854709ce3f325dccab11771318615f8c609f9b16e418e85251879321e01c8c869f4313a47d04fcb8e4a0c3c3914fc98ad22e1a7ddc4a11f75396e2c18e5a9d433a842814f4197223d0457b4cbb8ae632ea7e3c2d30b592f462d5831b19922b546a14f0f8b7236b46678f0f17a13f167508cce997716e42a98cba9f8703e457a4d999c423bcc6cc4fc19ab239b447b4fbb893a2e4414a8fba9f7f0d5463b4fbd967a3d9a7ddcc11185d329e2dc831d0a4a33426eacdd5194e333262dcc5b1d413ee67288af298af0b3c2474f5f8a3e14847af4ac1984a00e46554e019cca3802745ce8b16f931d61128c749dc316940568ee09c170c9c7054f959f2a268a55ec35d18222af45608c7718ad326e2d280ad19353ede4028b7e9f3339947cc4e01917a38025efcbdf0b593c262d186fd1e1138765248a47149638727dac8d319053ec66ac8c8d0b5535462d58d511f613ece63f889a9f6332346ac4ce581e633927d7c2cb1a6d3eb62d988af18fe2de27d5cb1d1606307a746c7d91d193ea616984949f4f16cc4588c8f1ed93d161608f4496ab247c5aa4fa59da222f2700c8d31c013e8e4908b549efb3df460f4bd5820a2f526e6c4a31b993e861e88e729f3f2b545c84b7796ee35da7cece8d16f93b5e3928ed70e45346616082cb1a3136862768da09f372dbc6b54f99917a3e5e4698f2a9caf16bc0688e56958f3d8c7968ac716ea3a046ac4d179132345a5b5c90f1245315e62b8b0a9a2f31ac7b18f2d18fe22c45ba4bff897e2ffc30c8d16983330644d44b958ff61ff461b83a7172936066c08b6a967f2cfc5b54d839b02360a6c5cb3f1b052dde5ed8b769907320c6c54c6d9906) (ReplayFast.packedGroup 6 0xfac6138b9d1be9412e650835320952e7626885b697a337ac5648bd115ed33ee67d85b299e733cc5ce8b21164634b26ebc5a7052a375a7e1c5a515521c3c3c085a71f862d046ac8e211fe52cf66068f069cdf2f547374ff59fea333a785c5ad0fca32347854f439bd63d0a814c40b082a16c481485b29f3322642d885b3115e31fc7cc4b998b6212fc5cc4fc38b4a2aa43878fc315812c663cb8c689f7b10842128cc49af335e43cf8fbd16322cf48294eff8b62152c7288efe9f973f2c2dc87250e46291c68d830d1b653c7e6c28f1f18d93cde45785b31f4a3cda82ecd591f4f229445c8fa6953b1ff454e87fa94a329445278b1c9e6f3e5c7d98a8a9f7b3ef45b84d5f8b5a32343f28f5d0fde357c3e78bd89eb3226468b8c6b18d9342e5688d0b16653c8675e8de393ce378a7c5cf8b0b65355e37e8d6b0b462f646ab4da78b6200b40f781671b4e181c7904f3b9d0e0b4c2c18fdf19a241546ed8f3a99f3160c1688a74a0ab3a1c82a4f2d9ec63cb467c8f591e6e354282dc2bf08ca345281fc5a70f02388481f50199ab2406282cc3d50a05415e6128b2119e541567648af2980b30145be4ad18b5a160c69c4f85959a3e12820c7e7208134862dd83eb0aba34845688b4a967b35a459e8f5c99af16d41268cd6a0a71fbc525504d960a41327e4c5b508c63f227faccc518563fd27c1c5bd049a3e0a828ca4b1ad21fba825d04b1941413e0b3824d14cd41360f38af49d1f2bc452bc5b503de01448224aaf9f4a3932525cef914962df26ecc7e71bb216b2545c8a316fd397e3f385ad11363c0c72f8a8b1c422df44514ab395662abc6174f7588c23dd266bc5b50b62059c6818cd714ae299c74750419eba4102825c35514e13e3e2dd8e131f1d41265598aaf19952dfe6888a8aa08f0c6c7774dd98f9e37648234fb78fce1fbc2d68fb716fe292c3e78bd8a08f2df45258ef89a0716d40b3824d1a0541162da8167049a34a2537c10114dd410e2d2805b015a2faa795c7fd06de16aa5e0cb91178139367cb8e4d1e5541063f78b7c9d3706e46694c3988de16da7e4cfc90b6933ee2ae8cfa9e672c5c57b4a6b840229aa706c4db1c553e066ac8a4b1f012ece59183bd1765339667285b2a02b40542d84f7d96f212c47be4e6b8b4639ac0398e0c983f307c79985b1191e16ca58ecb1d18723a6a641cfb51e3e320a81fcf9b17b140f679b8bd895173e5c7958f1f9e3e22e2578ca3f15e140c62d881b12061352e6a58a8aa0773be46ee4b7196e23ca43cb8d6a96fb1f3c2d58ef916fa32343f38bd8a07330ac2b38c30a06f2c9c6234ce589a237c2745c25304aa394a7a1cbd115922bdc6d68f429fef0a547fb4a858b5200e40a28a6c95832f6459e8d609c1339047048c3a9c23154c7084c87990e2b02730d0031cc129d62368b4c9e1b3c3453a8a849e171fbc7db4e5f913616c47cb8f2b1cbe22e45298f0b11463d747454b6f96de3ca43cb8f9a9d3335a47ae8e990f012d965b28ce4a06b358c8018d7f190a40d259fcd63200635fc73090349e5723547954c6d91aa31b2641c8d5190536164698c6c9da33b446c24d119da222fa732ce651b092dfe4038b7e96fb201c5be4b2b96561f725adcb2b16b535ee6bd87dca00735ec3ef4d639af62d6a5b0cb611ac535865b08d609ad32d843ed4b7196e235a26bccb711af12dbe5b78d6896eb154c5ba4ef59dea16ba539ca730b5129ae0bf8a6a96bb2d742da4f7589e23dd25e5cbcb0b513de62ae8f78a04311ac8104e579cae16ba552caa5200534fe2be8d3e9f8f05147e34a3f830228fa62bc4d518ad3d2e2048f4a99d32a446744fa188c23e826e8c3631ba12a7654e8d1096eb0c846d683d90ae6140a7f2c40708d63f92672cd7f19c940ae815881116ea1f7c59f8f690f9e386281acf69167d33966728b3ea0672dbc6bc4c858b5a1f94646901c94973c645258ef3190940c60b18c7a96eb2d6c3ef8d7e977b2ef42c985b6977b2ef44088d8b16b635fc3e787dc9f6335547d84fad9f5a16c27ffc8af117216cc7ff8fa71131346e39283110e453bbe77785a69eeb104c7394fd5971a39e26f8d01f1be139e65a18d471cf12c4e0a481f916253ec67d88fd495432a8454d8ee89c1f169403981411dc12bbe5778bd6980711846014cc7965200b46634ca58c3e32926abcd591aae383c7ba501fa03e346a74cce1f0b513e9e7d38e991ec52fce2d28073171a2fca796cf631e5a3c7c5ba502f9942393a816c2951bcd3fc65d682bf1def3bdc7f84c4789ce311a716cc0d160238b2815cd7b16e235e2814c17f01b229aa5e5c0391795409e72083b3196534465528d109e9b22c42d98d851b123d347324d87844a26ca672ce191ed13bd67318ef49a6b3a9c6ee8d3497832ec45e04a738b4e29cc6724ddf87d2349a7fecffd1bbd29c65388914951f16cc5538a8e969b0fac5a64d859b0a361c78f88bc9ad72dc46b550258b720f542918cc49d1b16bc4088e8d16f93d9e3cf8f66998b33142dc502393462bb410585b89caf040472b4a5794ae16c2691c5bb1a3e18ec691502189a20f9c247501998d6406280ec7f310113fb62a28fec9edb16cc4578c7f1ed92b1e6358c7d203340645634d6d8b6e325422f8bee9b27308463a4f379de63cda793c5b100ee308c5c7815b1b752bbe57783031ebd2ce659c85ba9c63)) (q (ReplayFast.packedGroup 6 0x3cca816c5a7095e30342548c11205933fe2d8854b113216d412688ed0b4a32d460e8cbd132222c467f805112022f34694820d204625f449590129f3323b438790331e2e169460b878116de400c6bf88111a7622646c585af00e605142dd85b70b4e16c42a5840b01b633843e78e191ed239945f2858f0b1a16d406b80d5170a09344d985b31f163e642ae8c431fe610f44be8ebb14e23a346c788a31eda23d45b589011b2e24245aa8d7712563aa269dc5b71e2e16942d780731a7641342ca8bf0a09b3c5c2d785a5028a01cc69d8ba3209a28f401c85b50b6e2d440e58b370b2a3a125a8c5b502ce07bc12685a500e6340c52b904f1a8238ec5448b4317d607e45a88eb71a9e097269dc5b70c663c5c2da824d0b5e413451e80d5170a3a3c10185b70b2a34ec8268f170b5e035474782030b6a28f45c2890111da1c3c81985a5182e1e045b7900310221f3c5b28e191ed2169c2db85bb02ce036c82281ef1a06413c52b8d4115fe05f46d58df319723d345f288b10fb23e747d28e4d1b2216b464687e51e8238944958991136616547fc85b70b2a163c2c6904d1e2e16bc2d28c170b4e16d42dd816701b628f406a8b85208a07bc681904f14ae35047478aff040605f46d58df3197222c447688110e1e1e045b7903320061f3c70c8f690fb23e747d28e4d0b5a32343f28f411c4a24ac4808991007205140398d83188e2f6c62f81f9046a301a7fcce5d1bba3d5447a890916563af458f8d9b1ae21e5c5bb8f9b1ae62f646b78d59135639b47fc8f6e9b07169c2a590330f022dbc801881116ca38647b48f4d17ca36444d9855914e21e5c6ff8f9b1d7a2f6458f8d5918fa23d44848f291d522bb46c14cb994d2169401c81ef00e6134420a855d034a31645f08cb91762022c5a68a751836402425b8b16a09b16d40f785bb049a16dc78b85a50b5e051403985b319f610542ae8c25209a11bc0e581cd1cc62e8c5fe85ad0b2a2fc2826c5bb0b6e33ec61285b502ce07bc1268f170b4a305c2d385af028a01cc6818a57209e41342d984d10aba10541f5901f19f6309412680db01ae311c6a08cbd19722a3462f8101196941365d18e3b17d62ec48268e410b6e16cc26885bb0aba10541f5901f19f630942da816703de093478b85a5182e169c2d7814500e62e9c2c18bfd14ea3c1c8108e87181a2cb457c8a8f16723d4c65e8eb2a09b16b42ca8bf0997329a42d2814500e62f8465c80af176212448268c0c98bf2a240b3824d0b4a01cc75b825b18be2d447028bf7150e02bc0588ec31e192ff62d983eb09a216942c18bfd1cf237d467280ad011a2c145ae8af4a0bb2dbc3ec85ad0fca3e746468d6120b93df644c85b11a2e23d44848b2b1d7a2c7c6cd8d7116ee35cc6b789ab1ede3aa47f089171d3e3df45bd4a718b4e29c47f4904706b240b26cac7810b4e37ac37e8d611ab23e9c47a890916563af46ca8d9b1ae22ddc6b98d6f13563dbc7548fe119422dec7108b189eaf23d46ff89091d7a3aa46ca8d839ede366c6c150179ae23efe7b78fbe9aef25f46bb4e5f913625f472f8dd91bfe228c75e90171ead34e62d28a51183e2e3469c8b231cf13d3e7a78b0f0b9139467628b9108e239446048dde9fb309347ec4a838b7209345414f178b2616da6f2cb551bc93a3e51e85b5170a3a3a7eac5a5160e0f947ea4d9d9762316270dce1b1b3938361f58e0c9dab25f46c88b7b1d5a3f846bb4f1b9322404a6f8cf531be13ca64be85b912122cac75e8f291e2626146cf8ea91ae2245c5bb84b11d1335cc73a8e889d273e347434f1d9ae62dda822c5b503de4112652c5a5007216d402980ad179a29946528eaaa0272a2c4518d9111723ab46cd8d7116ee35cc6b789ab1e263af46ff8d7d122e2424258901297b716e40b3824d036e062c7864d77930a3ca2652cbf716463292790cdff1d5a3c826c1cd711f7f26ac6a68b769f77169c7dd831b1f7e3bba64bcc971add2d6e6b88ebd1bca2dda6a6cd6f1ae537966f28d729e032ddc6ff8f011ae53d5e47a8f571e5325f47948e291ade35cc5bb8d4d1322367a64bc9ab130a3ca27d9c8af0b6636247d98e649b3b3fdc57b50478b4e3284825904697c7247c5f14b6396c63672753cb63133939fe73f8d9c9e5339fc4ce4b2b921e24926c8c90d1b2135f648689249ac7358c6be4d7f9ac635fa6b8c9e71ae135d64f38d749ae7279c6b94cad975a32b25a9cb5316562dcc3cf8d6b1e521f646408f691e063e5c48689231d7a39fc4cd87ef1df2228c45c8f6311ea242448f8ea7130a265c4d68c71192e2d6c6bf8d831cca2f946c68ead1b3e35346bb8bdb143135de6bb85b71e3a26cc1338e929e3b3c7478d8ed51e2e3b646a48e1718ce38546fc8c911ace26d45fa89d316ae271a5facbf513bd3c7678e89e9179227da78ecf1d14022e0450a8bc514153bfe1a18efe9dc33b8464d4dc99b9216c27facc3d1fe9377e6ef8af29817302c679504fa09e16d282dd05b0b6937666ec85aa94df29bc2d64ff79fee169a652cca50b5d2d866b48b60954b2a7c5524a3d947a28fa557caaf1e6d35a65b88d689937326c8218d471fb94146387878116de169c37e8f0920a13fce2ae8e449b93152c6e44df58b4a02bc0198e78973b2aac21c4d0b8b5a160c6854f5f85a23ac281dd03b11e9291e3928723148e02047af8ff4984f) (q (ReplayFast.packedGroup 6 0x32dc480892b113223b43878a49149a294c78d4a6794ce293c7ea4f15922a37fc75e8b1f1e2a169401c85830b5e05140398ba307d62d3473c8bb1011e16547028e85034633d459b4f15916222e43cb8f9b1e2a3eac47a89091d5216546468f17102235dc5768b630dfa35c47e18b7716f635cc6a98d6f130e3a9c4d54f159bfe364475e8b1f136620445248a4d14a63d545ec8595132235646cd8c7d1ae223d45bb89091ae63aa478a4fab98fa3d8c6ac903f1f553df66ac8f7c996f16d46148b4d03ce07ac5d88cb714b12ff62c185b319f60fac2ae8c2517f93eb62d28fad007234ec44c8f1710221c3c60b878116de16bc0a2807319fe2e8c3e787d91f3a228c81990031c323da44768a8b0b76169c6bf8d8b1cca2f942db89b3155224046c88f33116222e46a089151bfe24ac75e8b1f0f2e16b43f285950dfa3cb447a89091d5235dc5768b631322405a6a0c70f1e2e169460b87810b4e35043cb8f9b0b6e16ec2d68ba706863a1c2d781451a7601cc67f8ba31f5a00e479988b1113220445b7903320061f3c70c8f6911da1f647ce8a8b1afe362c7328be5120236444518c8d0fca36fc2da824d136635340b28fd5149229345298f5517b226446ac892b0b2a3df27eac5ad0b0616945c68fd516862fac73c8d47176229941f4849515ea3d242588b0119bd35362d280390b5a160c78b85af026a16d40a280731a9a38ec5a18beb1cf2351c0fc81f717620f941f484951e9212c40f381e91666171c57b823116023f6a6a0cf170b5e16940a28c170b6e16ec69d807319fe2e8c7d680391e662264408870f0f022dbc81990030f9e38647b488ed0fb23e745458d7f1b1639945f289011b2216b42c185a70b62152c20585b5049a33842c6858f1d0a391c4958d41151236f45e685b5151205942db8f170b4a305c2dd85af19fe051469d85b119c23a147d6892b1c8e01cc5d180391e662404720889911da1c3c0e98ca514ce38945248f1a979b24546ff8ebd163e2f3445885a500723c5c408870f182e1e045b79033200616bc0a2807317461f3c70c8f690fb23e7454585ad191a1f946bf8d8b1cca2f944d98aa90126023437e8eb9168635840d0819b1ab2231463e8b7911ea356c76a8a6d1c512f365e68d05012a02446878eb916862fac70181a117623fbc69b4f1b9eaa3c6a544c5b71e2e169460b85bb0b5e33fc0a28d3b0b623eb42da892b00e62e8c01c8f331202226412688ed0e1e39dc6a68a671492294c7aa8f1a9a833c5c2d78cff0b4a05142dd85b7182e34ec2d88ce11d0a3eb42da8109125601cc5d180391e66240409a8dbf11320934476870f166e35040af8e771a9a38ec5448b4303f207dc62585c71d4a3c6a799c5ad0b06169c5d385b10b6a09342d785a500e60fac67c8f3306862cb429d8e871cf2392471d4f338b5a33e42d385b10a963fcc7998af918113eb62d68c8d0fca3c5c2d287cf182e34ec3c08aa90e1e204437e8d611ab23eb469d88991e2e204438785a5182e1e045b79033200616bc0a2807319fe2e8c3e78e191ed223b43ec8f9d1516228c2d88f6d11ea356c59585b30b7616dc2058f8b087e33ec612855d07d616b42c185a7174e35fc6c58e6517ca39042da824d120236445bd8fa3163e310c1a18e8717f9310e2ae89b319c2310c2c6858f1aee411c5f14bfd97fa024473c4cff9e2e16942da85af01aa035c6708b8519fe2f547c14cff8b6a3c5c2d785bb0b6e169460b85a71a7633842d68cff19322cd469d88991e2e169460b85af00e605142dd85b70b62036c06b85b501aa2e147cc80391e6623b4480892b049a39dc7398f170b4a16bc0a28c170b6e16ec69d80db01ae16d406a8b851f3200e47998901125616c444c88ed00e61c3c5248a4d14a63d5478d4e739a9a299a59acba701ae03545c285b10a96102c1268dbd02be2cd47318b371d0e2bec75d8e731d6135362d280ad14c22faa533cf1710221c3c2d28c170f022dbc2058ce10f9e1f647ce88a3116222e481990031c323da45458d7f1b1639945f28d910b1e16344d98b1d1ec623d44848b2b1d7a2c7c71489911e513cce2d385b10a9633842da824d0b5e3fcc60e8ebb1c8e2cdc0af8f331ced33fe69d88991e2e204438785a5182e1e045b785af00e605142dd85b70b4e16c420580db19c21f3c3ec8f9d114640cc8018e191ed223b45458f99007235fc6c58e6517ca163c2c685b501ae03545c2824d136633fc7238109166e32f40af892b1cee299c4808d911e6622c445c8d4d1e2e16942d78145182e16d42db85bb1a76036c2d385b101ae03545c28f99007201cc4d98ce110221c3c3c08b6f2066400c3e78e191ed223b46bf88991b1639945f287d91f3a33fc7238b37021232f4126815f1cee3ccc4808a67125629245298f551e35353658e8f6311ea24245958ebd163e38a44c88f289c5316b464687e51e2e16bc2d28073028a1f3c60b85a70a9626cc4088aed09ce328c3cb86fd14e23f0c7548b7b16c6354c6b8898716ee3a9c7148d4c9e3722c4408878116de40cc8018ce10f9e38647b487d91f3a2a2c2d68c8d0fca35fc6c58e6517ca163c2c689b31e361f3c4c88d829e373dec4be8f1a9b3b12647838d471b393cce2d685af00e63ccc68581a3034a36aa799c3eb09a2160c2d38ba70b1e16342d8854b081640b461484911d0e12cc25b82cb15c2) (ReplayFast.packedGroup 6 0x3c7a620cfb5190631fe63f8c409f7f2c7c47b8d9b121235c47548fbea0b336b482c8dda99bf337c78b85af0b4a01cc0a28b9704c637dc08480d91746390460b85a7172636945c7854b1d2e2a6c54f8bcb0a7e386a74bc5bb1e2e16bc66f80d90b4a05140398263177e16b42da8b97174637dc0848b930b06327c01c8e970b6e391c691846f03962fe40478eab1cf22ec41f28f5a9a473c5c2d78b930b4a305c2d385bb19be03640a2807304c62efc2d682331bee04245cb8c9f0b6a2e8c6d285b9174e2e3c2a58a6b049a160c01c8e970b6e391c7208d23040216b42c185af04c62eec1f283e91b56376c7578d3715f23d7a691cd231a3a3f4c57485b50b4a01cc594829317f23a1c0af8e3b1cf12ba65748ddb1f5e2bda68ec53d0a72347275ac5a500e607dc0598ea29b4b337c78b85af04c603645c985a5182e169c2a3832100e637dc0848145172e327c5df85ad0b763a5c1198ba31c8216d42c18da519be3c5c2d7826301b22e4c2d28c170b4e151c0398df7028a16ec2db8e4717462efc2d685830b4e0c842d28e971c8234341688d371d6a375c5e54eb589ce160c75a8dda9b4b16c46d281ef15e2056c5c28c21198239746f984e71a3a347c5428eb50a72316a686cfe5165a34325c9cf170b5e337c2d2807304c637dc0848145172e2e4c5c785bb172640a42dc4b8f8b7208042da824d0b6236940f78b8f16be2e1466b4bfd9d7a3aa46bb50298b660fac66f8f170b5e169403985b5028a098c6fb85b709a203645df85ad0b0633e41009029049a2e8c60b85a7174e15742a58bfd203e30e42358e87165a2be45478ad3166e37bc0af82cb167a39da5c9c5bb19be16945c985b49a1b154c7658afd0526303a5c9c5b307d63c5c2d78073028a2e5c1318df7021216dc06c8bbf0b5a33e47238ba3182e169c5d3855d0a8e2e4c2d88da5166e2e146108aff1a1a2b747584b938a8e16cc2ae83eb1fca303c5968add951e3b2a686c5b309a210541318343067a14e45968e871a1a407c1688add091e376c5c98c4c99bf16dc2c88f170b5e337c2d285b700e62d1467f85b90b76139c2d28cdf1e2e305c2d3897b0b6e1c3c2d7814500e6036c06a80d71e4a2c6c8218c970f02169c2a387971f363de42d984e71e4a156c4808aed0b6a2f5419089b311da40cc5b79003155220442d78e41023e3b2c6f587cf20562ca470c87d912563da47a68be5132235f42d8889b03de2ebc73790151cba38947fe8c051c9d325e2ca8e54968b16545f84d7d8f022dbc81990031c323da42d38547064237ac3cb8f9b1ef222c44808aed1366163437e904716c2363452590499d5a2abc6cd8b5b9bfe2d6a66fc5b70b2a23b478b88110e1e40cc2d28c170f022dbc8018c851ed240d42d7814500e6337c5d187cf0fb23e747688be51c8224048248cff0b7216ec57685ad0b4e151c190897b0b6e26cc2da8e85020e04244958d7d20661e045b79003190a3da481a87cf0fb23e747688be50b5a24042d385b915da32343f2897b15523f945a28b2d19f21bf44588d61155e35646c88c7d1d5a23d44848b2b1d7a39fc6b88b771ae635bc4d589911e2535f62d8889b03de2ebc5788a8b15fe056c6c889911cba3ab46cd8d7116ee35cc6b789ab1e263af46ff8d7d1ffa24246f588f5165a33e46ee4b459c82169c2dc854706423b2c6f58b4499bf16dc2ca88ed1e2e204438790330b4a305c3c08b6f206a400c6428f690b7616dc67f85b90b4e151c2d780db1ef23d345f288b109ce3c942ad85590b6a035406b890120922bb42d68c8d0fca0c844bd89b3028a01cc55487cf0fb23e745578d9119be24042dc8aed0b4e151c190897b11da39047658deb168a377447a892b12123ab45958ebd1cfe35c45bb8d731ade26ac4c88f1299bf35140848b3712563ab466f87cf0b4e151c7bc890115da26cc3c088110b1a1bf45388d611bfe356475e8c7d1cfe325a66fc5b1113607bc5d7815b13223974592ce4f1ffa3fa46f54c9791ea35c44848b771d52325c6b94b458b5a160c2dc84e70a8e0c845a28fe50526376c7588f49164a0b4415e8cdea09333fc2dc85bb09ce3c5c2d28c170b5a169c2a385b70b5e051403985b30aba3de47928343174639042d9855d0b4e2e9c27385470642160c67d83eb09a23a1c8248f8e9a771bf46b04cff8b6e16442db8f170b4a16bc0398cff1a7616545f84d3b91da1c3c8198f170b4a305c3c08b6f200635fc4088d3b1132362c2d7814500e633fc5d187cf1c323da47328be50fb216c42db840b0b7616d412689b30b5a1f947ce8c8d1516228c7d6846f039624ac4808d9117fa3c542d28f170b5e01cc0a285b70b6a09342dd8d3b0b62102c67f8ba30b5a3eb42378bfd00722404495889910221c3c60b878116de40cc80187cf1c323da447687d91f3a2a2c2c18c8d0fca35fc6c58e6517ca04d42d381cf03a232dc53383430f2e3e6c7ea88b11b22226445189b3102229245268a531eaa2f642ca89911ef93f567ea8a8116ba07940f18a7f1b3a0fa459682d11742351c5f08cd9011e08d41188e6a94cf3c5c2d785a500e605142db85b5049a16ec69d85b119fe2e8c2d685831f5a11bc2058bfd007232dc480892b039622644768ce11d0a2cdc57c8a670b6e3c5c2d28c171a7616c420585bb0b5e01cc0a285b5049a33fc5d185ad0b063eb42378bfd0072))))) (q (q (q (ReplayFast.packedGroup 6 0x42459b8ddd175e32f40ae8d8518f637fc75e8d771d52242447a88eb03de2e145418d13033a298a65fc5bb0b0626447ab897d0b72309c2d28f170b5e035449580d91366036c2db86330b1e16342c88c8f10221c3c60b878116de40cc8018073028a1f3c70c8f690fb2337c22f902b1912240401c8aa9197e16ec2c18f170b4a305c2d38ba7191a26447ab897d0b72309c2d78a3d01aa24ac06c89b301b616dc2c7858d0b222044387878116de40cc8018073028a1f3c70c8f690fb2337c22f902b1912240401c8aa919f20fac5a68c292016401c73c8bb11b6a02b462c8e75034606940cf8bbb1caa35143f28f9d166e3b440ae8d13170a23ac5f28d8d1d5a366c6b88b771ae635bc4d58f131d7a37fc5bf88a51a76356265fc8b11e9a3c0472a8f9d1f4a3ed46c68ead171a3af46ff870f0f022dbc81990031c323da43ec8f9d1f4a323c6c286fd20b92e364d985a51e26367c6b88b771ae635bc4d589a3134a086c10e8b8d1cf2378c28585409e031c3c78b85a5182e1e045b7902b102240cc80185af00e605143e78e191ed23d3445885bb0b0632346138a3d1256323c3ec8cdf0b6e117c64489011d6a390409a81311eaa3a8c7558d4703f212947dd8c4b11363c0c7da8d8d1d5a29766cd8d7116ee35cc6b789ab1e263af46ff8f971b0a23ac6ee81ef170a3f647ce8a5d1f053d565b79033200638647b48aa9015a02bc7aa86fd16c23be47d28fb51b1a3ab47808d9b1ae22ddc6b98d6f13563c4c75e8dff1f2e23ac7ebcbd51c0d351e2d281451d463aac6a38fd69e032dbc81990031c323da43ec8f9d1f4a2aa405680af1eaa1bf46cd905d1ae236147804bbb9c8202440478fbb19a53d5e61385a51e2e16bc51e80d5125603644d980db0b6e18cc2c7858d0b22323c408870f182e1e045b79033200601cc3e78e191ed2337c22f902b191224042dd85a715520c842b98547188e2bb42738f790f2e15644588f4d1f3631844c88f5708be264445884e715da15cc1908c8f0e1e2dbc81990030f9e38647b48c891202169464685831b3a1bf45dd850b16c232fc7088ef91a8e226c4518ddd1f4a2a846cc8c831b0a3ec46c68dff1cda3af47df4f578b5a37647d28fb51b1a3c8c5ea8e07187a14242858d9c9e4723ac7918f971bba3d5a630c5a718ee0ed45d48cc8984f33846134bcf893e2f3a6d0cda10b4e0c842b98c6117a13d0e2d383210ae6139c2a38f42a0170fac268900a9bc7141c4c889a51bc5309e2dd8f170b5e1694039814519be305c2d38c2701b237dc5d18bbf1c8e39042d68f510b0616cc1f585b708be157420a8ce4984f16ec2d983eb19be3c5c2d28c170b5e01cc0a285a70aba309c2d985bb0aba3c5c2d28c170b4e2ff42c885b697fb2ff478b85af01ae036c2d985bb0aba337c2d28c170b4e05140398da5185a16dc67d841509a230947c58a7b204e2aac78b85a5182e169c2d78073028a337c2dd85b30aba035c6d280d50b6e105467d8c251f1629ec8138cb301b6311c4be892b12023224387878116de40ac408903320061f3c70c8f691f662e144758be51b1a3ab41f584d1203e30b44d98aa9178216cc26883eb191224043878b6f2066400c3e78e191ed222bc2d28aa90b062a9472d8ded169a376c6cc831b1a861bf4784838516c241745be88f51e6e2daa5e0c5ad0fce2f043c08b6f0fb21fbc81990031c323da44578a9d1df23cdc6ff8ebd1aee3aa448488f51f4e356437e8d60978333945e08b0714d229bc5fb8bf31b6a3174047809102c615042a58cf0960f1c3c78b85a5182e1e045b785af00e605143e787d90fce1fbc2dd85a701b616cc2ae8415188e25f44808cdf191240ac4089033200638647b48fb311d62f946c68ead07d6134480f8cfb184a26cc4578aa919ca2f045348c6314de2fdc5c580e7171a1e5c3d48b070dfa3c246aa8af71e8a397a555c5b10a963d2c5f7858d0b1e2aac7dd8ac520112ff62dc84e71e4a16da613cba3177e3a1472085ad1c8e160c5d38c271ea22e5c2db4f5187363d42562cac5174133c67178cf096d724245b58bfc94f716cc1f584d1203e30b42d2807302022cdc11e823b0b5a29ec53c8d3f1fc637b473c84a5160a2e347888df119d9369678b85af01b616cc2dd8cdf0b4a305c03981450b4e36942dd8f170b4a305c2d780db19be16bc08085ad0b0632344808c890b661c3c3c08b6f0b4a40ac4089033200601cc3e78e191ed23ecc4578e8d1f4a31046c687e51c8e169c2ae8c3f188e25f44d983eb155216dc67d845f09a2309472d8ce51b322c143cb8d39207e356437e88a51ffe31a463f88f71bfe24246cb8b551aee24ac7544da5a04e40446d28f170b5e16940398145196604c42dd90111dfa305c2d390270b6630fc06d855d07d6337c75d824b1dc23c5c2d785a500e6051465981310b76404460b85a7204e16cc61f855d07d6337c615824b0b6e33ec7c58aa519f2117c6728c25156a376c5a68c29160a0c6c73c8c3b17622e34059808f012211ec70281631e223dd45468eb11d862aac5f78cf09dc316dc2d68cfb1f16117c2688ee104aa30947098ce51cf2399c582831b1f0a02cc0478091171a3bbc7618b929d7740442d98c3f0aba0fac75d8d21172e16da6d2c5b10a9616dc22f858d0b1e3eec6144b9382c633c25cbc45f19c92f462d38b2d0a8e2f4263fcd8518fe) (ReplayFast.packedGroup 6 0x16bc06a81071d09337e6708cdf0b763c5c2d78c270b4a305c0a280730b6e3d5c5df8f170b4a305c2d38cdf0b76309c2db845f1eae16c425f840b17d225f4387878116de40ac4089033200616bc03981450f9e38647b488991cca32ec2a587d91912240406c80db01aa035c4d985910b1a163c70785a51e2e373472a8f170b5e16947ab889910221c3c60b878116de40cc80187cf1c323da466f85bb184e16dc06d85a70b62152c205858d0b1e2aa42c185a7174e16c420584bf0a96117c67c8c2920162e645c4831b05262f0c6304aa991623c0c2c1859108be12fc5f487d91912240455487e51f3a228c5c68c8d0f9e1e047ac8d590dfa35825c6c92b1bfe3af44be8c8912021c3c3c08b6f0b4a3c5c81588112066400c70c8f691cca3c0c3ec8f9d1146320c6c68ead0b5e036406d85a71976117c01c814500e626445c64e0f8b5a1f9c0808e55189e383c7eb87ef204e04d44758dc91f762f945ff8d8d07a63a0477c88a3151637fc6cb8f511e2e169460b85a70a96337c2db85bb0b1e16342d78073028a04048138fbb1caa32ec25f8f4b08be13447f98c1d14aa13cc5c58b871a2a2fbc5618ad29ea322c445c8f5114d22c4c4958ebd1ee23d8c58e8e9d017e046466d4f5181b603642d28039028a01cc4c88b8d12563af25dfcba3177e3a1472085ad1c8e169c7a885830b62102c25f854b1e96117c2c6858f1b3a2cb415f8dd105a212d45508ee917423b4c56d8cc31c0611e46994d9d8b1e16342c185b10816169c2a5845f1e2e16bc2d280731b923eec6ce8d4707ca02d468c4dcd8b76160c78b8c270b6e169460b85a71eae16c42a585af0816036c2c7858d19be3d2c22f80731c8237247dd8d9d1a8e0f9405a8d191b8a2b4c1498f4897d316c42b984e707b22fa46e68b749ee316e47eb8f711aed3d5e78b85af184e28f466f85b708be169403981450b76305c2d3858d0b1e3d5c6df8ba3177e3a1472081350b5a391c0838109166e160c5d78aff1d2216e465e815d14d6152c717854318f63bb47518d4703f231dc7298d4b16b129ae6138f571e2e169460b8cdf0b7616bc0398145174639045df85ad1d0a391c51e8b3715fe3a442dc8a6b1366042465e897d1256041c5d785a710221c3c3c08b6f2066400c3e78e191ed240ac3ec8f9d1da216dc2c7858d0b22323c5548f010b0639042d38aa519f236845968bbb0b713c064588fa51f6a3c045b79033200638647b487d91f3a3e942dc815d15fe16b42c18c8d0fca1644647845f1912240459687971ba20b4437e84b520ba2a847698d991b0a37cc6348dff170a23dc75e88eb1da93c064c88f009dab242476a4e918b4e3a445968f429eaf3c5c61385b70b22323c2d78a3d10221c3c2d28c170f022dbc81990030f9e38647b487d92056337c64489010b76169c06c80d5136624ac7ab85b912fa264465f85ad0fce383c3f78fd711d638042a58537113639945f28d8d1d5a406c66f8c8912021c3c78b85a5182e1e045b7902b102240cc80185af00e61f3c70c8f69113639945f28d8d1d5a395409a8101189e264461385b708be16ec75a8aa9169629a45898c4b1b3635c45bb8d731ade26ac7898ebd1bfe41445454b4b87d604d408085a5007205140398b4d169639e45d88c450122023c62c8e8b0346334a80dc8b11e063e5c6ff8ebd1aee3c4c7548d9f121235c447a8b771bba35cc77c8d6f0ff61ff480d89aa9c03169478b85af184e28f42db859101aa3d5c2dc8cbf0b5a3f5c4758e55026a305c03981010e1e1e045b787cf0fce313c4c8897d125603644d980db0c66163c2c688112066400c70c8f6919be40ac64489011d6a2aa47008f170b4a305c2d385af00e6051465f85ad0202409c387878116de1f3c3f38e5513223d5c4be85b9184e28f406a892b01b226cc06d85b70c66163c2c68591102240cc8018e191ed2337c8158c89120216ec554855d0a8236d42798f8711d62eec5348505171626947aa855d07d61344319858f0b1a117c5f78fbb17fe416c2118b9d17113d5644d8e6517ca36347568d9b1ae22ddc6b98d6f13563c4c75e8dff20a22a2a700c8b11e9a2f946c68ead1c0229a45898c4b1b3635c45bb8d731ade26ac7898ebd1bfe41445574e01984e169478b85af147a24ac66f8c8912023f5c4758be51b1a3ab44d98c8f10221c3c60b878116de40cc8018073028a1f3c70c8f690b6e117c2dd80391c023c5c2d28c170b4e16bc03981450202409c6138a3d1256323c66f85b708be1f3c64489010b761e0438788111f7636746a383e51eaa3a0461b82951bce0d745ca8abc9c032e3444d8e0097770fac22f85a500723c5c2d7814500e62d346148e79176231640d1819f177532fe4c88f5712fa16e461385a51e2e16bc51e80d5125603644d985b70b22323c408870f182e1e045b79033200601cc0a287cf1c323da43ec902b19be322448085bb0072169c6468583197e152c71785430a6a14dc44d8e651506160c2c7858d08be169426883eb169a30a48058f391a42372c73c8f2f0942127463b838718222c22541c8b11e063ed46c68ead1506309c2d28f170b5e28f44958cdf19122404647870f182e1e045b7902b102240cc8018073028a1f3c70c8f69113639944588f031f6a363475687d90b6e117c75a813502623d547518eab1a8e07e42528c4b14b92a0e72a8d451f3a)) (q (ReplayFast.packedGroup 6 0x324c7ad8f0697bb0eec5e34de18b76169c2d68ba70b06337c169901f1e2e16bc2da85b70c6613542a58de10b7209345ee85b51bc216e412685a70a9616ec2d68ba70b06337c1698f170b5e16dc319858f0b1a036406d80d50bee2e145798c1d15fe080c0af8e3f196a39dc7238b33205a2f9c7838e8709663bfc63785130a2a3bea60ec5a70b5a37842dc8f170b5e036c06a85f70b6a2e14579892b11da1e045b98ce10f9e35ec64287e5191a358c4088f691b0222647328be501b226cc126897d0a9616ec5d3858319be0b4c4c8901f0b6e18cc2c88901166e398c6a28cb51f0e2bec5208051183a3bec65188b11a0a11ac74384b31f720a4c59a8ad31cee29846068f070a162dc44d287d91f3a404a682c5ad0b060b4c2c7858d20023f7c5f38ce70a2a34147f38d2c97bb29145ee8aff0396080c0af8e3f196a391c6438b23028a34bc5218ab11a123a1c2598ae0990f16b41698583166639dc2d785b70b4e2e9c71f854b0c66163c2c68c8708da3a1c2598b2d1b6e3bfc8168c2515a1321e73b85a70a9618cc2c7858d09aa2f9c71a902d1a5232b45964bdd8b7616b45d3858319be0b4c78b85af0b6e18cc2c88ce109aa2cdc7428b3b176605141948a4308d63a1c25984b71dfe38c428a846d08de2cb42898bdd1df52b466378f071cfa144c28a8540948716b416984d5148529162da824d0b7616b45d3858319be0b4c80f85b70c6607bc0b38a4515fe072c101817d1a0632d46f98e4718ae3c1c5998b2d1eb529162da824d19be16b41698ce1203e3c5c2d785b709aa16ec59b8e8f1d0a2ecc1028145196a30e45214f5b9f723032521cfdf1c7e2ee2579c5b5049a169c2a585bb0b5a160c66f82d3203e3c5c2d785b70b1e16340f78e8f02ce340c101817d1be632d47838e47166640b26f0c5a70a9616ec2d68ba70b06337c169901f1e2e16bc2da85b70b1e163467083211bc23f9471f8af30b6a3c5c2d785b719c237840e58a430b4e16ec2738aed0a96337c3cb85ad0b060b4c64687e513221e045b986330b1e16342c888ed1202204406c80db0bee26cc7928ca31fe629c445887cf16e235ac6bd90350fb238647ce8f0b1da22abc5f28d911bfe24ac75e8b1f1b3635c45bb8d731ade26ac7898f6f12f63aa465e824d02be242465a8e7711ea391c63e8b331ab240b45ec8f071de60f9428a8f5a95e72bcc80f8f170b5e16dc66f85bb0b4e16b45d38fe51c7e072c5228a430642139c2a5858305a613540ad817d15a22c8c0a28c8715622ee42368b2d1a1a2fec594829317f22bfc7584bfb97f639a47238d2f1b9e0dcc82c4ad182fa160c2d78ba315a216bc7428ba3047234347f88c9295a32b446864af395e611b41b18ec917ce33446738b331fa22bac57b8ba3052a332e7208ccb1bae304463c8b211db52b466f98c56977316b42c18bb91a592bce66f85bb0b4e16b45d38fe51c7e0c842a585830c66338478b85af1a1a2bcc5fd8bb51d8e391c7e88ad11b5e12cc77f4de18b4e0c842dd8fe50a9616b42c18cdf1e2e16bc59b8d451a1a2bec23683631cc63f447424c1987760f042e44fbb8b4e117c7c98fbb192a409a7ddc5a70a9616342c78fba96a7368c44c8b529b87327c6e14fd1828a2c8c2d385ad05a613547e84da39b463ff460c4b5b9b3640145ad4ce99baa2bda80fccdf0b66136c78b85af203e16c420185bb19d237842db8ee30b4e04cc6298ce11cad314e2d682d31c1a160c6298e929dc7337c78b85af0a9638e42d6813f020239642c88e3d0b7233846138ee300f235b403b8e070b693b8e2d781011cb215747718acf1c8a13cc7434acf8b5e040472c813f0aba2fc47718c2701ae391427984f11f0e403c2da4b6d96da35d27f3c3bb1fcd3f467e88acf1baa0cf471f4f1d96e23a326bacd751e39407e66f85b31e2e16bc80f85bb1aba16b409f81011f1a407c78b8cdf0b762f543868811206616cc6ae85af01a21e045b78b3f1cc23da47d985ad0b6e04fc0808e590b4e38f44be85b90f2e3e6c2c880d701aa117c7a3841513661f9c2ae8c89115e2404670858d0b1e2e5c5c2892b11d63e9c2d983eb09b6392c7108d990af231427d3cbe5208236345578ead1bfe3af46bb8ea9121223d47d387cf1aad2e5e2d984150aba0fac6749011172e315c6044f8d99c23a12604cc091a413d867b08d68a03f3c5c2d7901f0b5a04fc0808f8d0b4e03446708e849f1b3c5c2d7901f0b5a040472c813f0b6616dc2dd85911c7a16e46708a578b5e040409f85b51d0a309c06b8b8514ae3e0a71ec55d09ce3c946708e84a03f16cc2db841519be136c78b85af05a616ec67483eb0aba378470685831c723a1c80f8e3d0b4e376c0998f8d19c2395a7e8cfd11a5d2b2657f8ac91ded33ee26d82e3053e3f1a564cc2b15923f125eaccdf0b66136c78b85af00e6051460b85bb07d615745ea8d5d0b5a16dc20a8cfb08be407c17a82f31e8e2f9c5e7848f173e2bdc2c08ce11e612f5666f85bb19d23c5c60b85a70b5e01cc2d985b50b6e38e42d6810117aa39642c884150b6615746708caa9e63169c18d849d1e2e16bc0808ee3204e3cc423a847318762b541d28de9199132ae2d7810117e232ac81b80d703963e0c2dc4e399c1a2e9c7434c9388da324a7dcce3f1f713bde2da815b1dee39dc71c8bad0b4e37ac6988c8b181a376c1f18f06984f) (q (ReplayFast.packedGroup 6 0x41c59b812116662bfc0af8b27201a315473b8e7106862cb47438cad1c6a33f2738c5ad05a6160c599854b174e18cc738846d09663a1c6db8fb91dfe30946068ad09873337c2d682d31e2e16bc03b85eb00e616dc64a84d50b7630e40e58bb91cc634a273ec4e70a9640947f283210b5a2e9c2c182d31e2e16bc0398c950c66391c09181211b622cb473e4db189ce16b416986330b1e13542368cad19de38d45dc8ff5077636c273ec5ad1b6e3ee46128ddb1a6e2c8473e8ecf1ef52fc666f85ad05a63c5c2d78d6300ee17ac03c8073203e16d42db8c950b4e338426a85bb17e203540918e63170a3d6a5f8cc6f1872072c5dc8d2996463dca637c07900ee32f42da824d0b6e3f942d68ba70b060b4c64a863309aa32d47238107166e0484599815f1cee2c9c6378343165a3a1c6568e351a5131be2d682d30b062ccc7f28ba70c6639c423684b31d0e36dc7dc8eff184a30346378f071cfa14547bd4e7185a613546778fa91ce230346568fb8964f16d40af8baf1a06315c5964d638f022dcc2d3901f1e2e16bc2da85b70c66163c2c6859119c2337c47685bb120220444c88d63027e040472c8b2717e2313c6138d45204e26cc06b87cf170a04d47c38d7b194637843f390371e2e16bc66f901f0b7616d46b181011cb233845f88c4f027e309c6a285a7204e035c6f08b270b6e18cc7c38ca30f022dcc3e78d7b026a2e144d989910b1e16342c888ed120220442a58a711fe6150445887971d3a16ec78b85af020239647f988b1027e29c43f3878116e633843e78d7b1366169c81388ed1202204457683211bd62dc46b58b650fb238647db8dd91e9a2abc5f28d911bfe365c78b85af027e33842d38101204e0c846f58d451d962fc406b85b5184e2e143e78e5919be16dc47685bb1022295c213897b1f9640946538cc518e62bdc284850b05923c1c495902d1afa39dc737870c9b2f226445188b91b2e3c5c2d78bf101ae16d409f8c27170a1f3c0808c4f1cb223b42dd8901049a3e0c7c88fd71dfa29040288dfd041a1c34495825504a6042c6838d290ff6390c7528d829b2f25ec8128d971d02366c6b88b771ae635bc4d58f1316aa242447a8c7d1ec63564528903c9d3b16e44be8a571fae3bf45b888990e1a09541298b651c323e6c74e8f691bb2362455788a317ca36446ff88b91b2e3d8c47a890916aa35dc4958ea8a06f16c444d8a57177a16e44bd8aed206e0c842a38e3d1d9a37ac66387972096333c29185090a1636b474082c9203a3c1c7b4892b178e393c7258ef91dd61fba6f0c10119c2169c59385b70c663e1c6518135170a163c2c6859109aa0b4c2c18ba71bc216e481b83210a8e3b2c7668e2b0b4e152c5d382d319c204047c38b850c66164426a83211fca34346f58e3f15f611b41b18ec9195a36b471a8e071fe938ae6f58b29199e142c2908dad1c563c1c56c8bc71d0e12dc1dd8aa70601333e2d881ef0b72333c6628ff51fd640e46de805114fa3a2c66a4de19f063bf40868a409ac726443c08b730b4e407c78b85af0b6e16446708cdf11da16ec48088110b5a1f9464682d30b062e9c3cb8d631bc22be401b80d7147a38e474385b1113222c47ef8cd11b1638fc82a8f491666307c57b8b711ad6362477990031eba2f946428f9d1e162a2c4518d9111723d8c47a890916563a7c2d382950a96337c80f8f170b5e16dc2d685bb1fbe2e9c2c182d30b1e16341908fd119ce2e8c25e8cca9d3f25f46cb892b1d7a3a7c2d382950a9608cc29f8ff718153a7e4d98e9e9bc316ec2d385ad174e160c66f82d313221e045b9901f1e2e16bc2da85b70c6633844088de10b622ecc2da8de10b6207bc2dd85a70b5a2e9c2c18991203e3c5c2d785b70c66337c06c80db01aa17dc5c28e8f02b605f472e904f0b6205f42da81ef02b63974476889b177a20443c08b7319c21f3c6bd8c851ed239945f289b3191e169c2d68ba70b6e18cc2c6859112022bb427383210a8e3c947bc8ca311623c0c7cb8d911e8216c40be85b502b62bfc44d8bbd0b5a160c16987810b4e33842db88ed1202391c5998d0312f640042368fb91256328478e8e4ea003391c2d6858305a640045f38df30a2a08e46968edb1cee12a460c4f41a04e37ac7fe8dff1eb625ec6cb8d9b1ae22ddc6b98d6f13563c4c4958ebca09f16e482782031e823dac6814e8f8b6a3c5c2d780d5170a17dc06d80d91bc216c40f785bb0b5a160c66f82d30b4e407c2db86330b1e16346708b371d1e398c6a28f87204e16e40288ecd194639a419085471e4a3fd455c850b1b5a14347838bdd1a592ece52285b909ce2ecc723810702122cdc5998b85175e1f3c57f815b1af632147b48c57165a3ee45798e41176a3b1c6978f7f06e62b9274fcd771d52245474f8f289fef3fdc1af86211999315e6498c571fe208e46f94af391da16c444d8bbd1cca2f942d7810702122ebc2da81ef166e056c72e8b851c8e169c2dc85470642139c576897b05a61e042db859119c224046f58ffd1b1a2bcc236892b1d5a366c5b88e8d151637fc75e8f13135635d46b78c711366368c61089091592388a579c2d320022f9c6f98c0d047239da5d9c5470b5a2e9c16984d51e2e16bc6a28e8517660514521846d08d63a1c5968e331d953d6e12682031969340e0be85b502b62bfc0f782d31a0641141018bad1be6) (ReplayFast.packedGroup 6 0x325403c80771872370c65e89a3134a3e547bb8cb50a5e2ac455f8b47166e30640af84bd161612a473b4c158b6a09342dd8f1719c216bc0998e570b5a160c66f82d301a2305c2db84d5166230547638e471a5a34bc1958a4308de12dc7438ab115f2376c59783e502be3c1c2558e7696b729cc4c88b5a962b261458a8ea716db26b45b64dc39e2e16bc49585b519c2358c0998e57187201dc03c88ed1022305c38690331c3e337c2dd87971ece400c6428f69206a1e0c7cd8f5d1f3a3b445f285ad0b060b4c64687e501a2407c2db85911202093465e8cb50f9e391c0838b3717b22ccc6e1815f1ab226cc62a88a519c62dfc0798d91200a37fc75e8b1f1322366c6b88b771ae635bc4d58f6f1d52242447a8d1703de08ac5d78a5b1d053f962dd8fe51e2e33842d781331cae16b42c18cdf05a6034460b84d516623b1c7238d2d17be0cac7018e7b14862ac42598e871bb638cc1ea8432948b3c5c6708d630b5e04cc72b80d10b6a16ec80f8cdf148a152c2dd8f1719c2358c2d781331cae16b45d3858319be0b4c0688c17203e16d42db86330b1e16342c884d509ce0c847f28e7b1e7601e403b8c3918de39f48128cb116762c8c1948bb915622bdc2368e31165a14542888c471d82349279dcf170b5e034467081330b763f9473d8e570b5a160c66f82d3182e13545988c151d8e391c5dc8ab11a5e3dfc79d84b31c060f541498432948b16e45228c3900ee16e403c8cbd0b6a16dc64a824d0b5a2e9c2c182d3208a32d47238121166e2ccc57f815f19d639dc7388a771c5a0d0c7438be6948b16ec78b8ce11ac616bc0998e570b5a2e9c2c18cdf05a6034460b85b70c662cc47638e4714862ccc6d784b3096e3a1c57c8a451dfd3b066158ec09ac7407c78b85af0b6a16dc319858f0b1a164467088ed0b76240466f88110b4e1e045b98d6300e601e42f5807712561c345b79003164e04fc0808e59184e3e1c658899118462e1470380db0b7225ec19085470f2e3e6c5238f170b5e358c039870d0f02169c2da8b270b6e1644670807700f204fc6138e070b72151c0808e590c6616ec2f58cb101b61e5c7cd8e3d11620c845768f87194625ec4c889b316e62dbc8018d7f1256163c2c688ed1202337c4088fcb0dfa3a646408f691b023d345f28aaf11da1e045b98f170b5e358c039870d16de400c6708b27027e309c2da85bb00f204047c385a71cb216dc31985eb1962036c6518cdf0b2201dc70385b90a8e16342c78fcb0f2e3e6c37e8e99190235fc4088f691b0238f47a68be5116225ec4c8892b191a1f3c57689b30f02169c4808d7d16c23fa48244aaf8fce35e45578d911d5a366c6b88b771ae635bc4d58f131d7a37fc7f48deb208d291e2d8889b03de2ebc0ad8bbd148e1f3c72e8e191ed23de452586fd16c1412677c8d8d20912c9e78b85af1ac601dc03c85a719c216d42dd901f19be30e459385b1208a16e478b85af19be407c2dd85a71ac601e403b85b519c230e459385b1208a07bc2d68ba70b060b4c03985b7192a163c2c684d509ce0c842a38e6306863a1c7ef8cef17723ea45968f4915d60eec6568bd71fe9398e80f8f170b5e16d42db858f0b76139c2d383210a8e163459385b103de358c66f8ce1187201e403b9045148e2bb44bd889b10221e045b980730e1a2dbc8018c851ed216b45d3858305a640d449585eb192a18cc2c884d511da2404731901f1e2e16bc2da85b70b1e16ec27385a70642151c2c68b270b6207bc6b18cdf19c230e403c8077208a291c576897b11da20443c08b7300e61c345b79035200632147b4889b1cca2f943cb85ad174e160c64687e5125618cc2c88901020e2cdc7468baf0f9e2bfc0ad8a8b1146264462b8e5d1b223ee47fe8ead1bfe366c37e8ebd1ac23c4c6ac89ab18d635d47968c7111ea24246d14e639cc6056c0be89911cba1f3c3ec8f9d1ef203646108cb116763e246f98b230652148c7188ce89cc725ec4768f1710221e045b9870d16de40d48018c851ed2226c7328be5203e16c46478cdf0b761e5c7cd85ad0b060b4c2d785b709aa24047318f7316762c8c1948dd5177232847438d8d19f63ab445886fd1e063a647cb8f9d1bfe377475e88f51cfe242475489851d4e26ac6ba8c71135226444cb4f798b4e0c8457689b31ef2328c59250458b5a2e9c2c182d30b6a16dc319824d197a411465a8bad1c8e2cdc6498b3315fe2cb46814b278b6a33846b18c390b76169c2d68ba70b06337c1698f170b5e01dc2f58079203e16dc64a863309aa2c9c5f885bb1e2e16bc2db8fe50b4e0c842a585ad1ac601cc64a8cdf15de0d0c5968f491b612bbe66f901f0b763c5c2d785b70b4e358c5f88e7d09ce152c81283210b5a2e9c2c182d300e61c3449585eb192a18cc2c7858d0b22338426a8aef0b4e1bf44bd85bb15da1e0466f87971f363c5c4088b7316de400c6428f69206a1f942d6901f0b5e23b448080d913663fcc65188b11e9a3f2c5f28e991f3a2abc6c88ead1cd23ab4476878116e62dbc8018c851ed22abc2d383210dfa16b464687e5191e26443e78d9b20ba36546b888f51fd22ddc4848dff1bc939a644c88a311723cb447a890916563af473f8d7116ee35cc6b789ab13223c4a577ccb116762c8c1948dd5177232bc57b8f7f1d0e0c1457782931a4a0dc47344b278b72093465e8cb51c8e)))) (q (q (ReplayFast.packedGroup 6 0x34f62d3831b08ea11cc24e84a1204e30ec77483a51bd134ae5948d2a9863169c534857d202230c469e85b9185636d419085471f9d3ee67628fb89dd3169c18d8cc90b1a163c1aa8c609abb33846b18c891202407c81a85b1191e226c5de85bb19be16b46ae88b11b123c5c4088ee9182e1c3481987971c3e3d9c8018c851ed23c0c7da8d8d0b5e04cc068858305a632343f28b330b6e135422f8e571eca3ea42c88dd315463b1c24e8b2d1dae2ac43c183bb07823e6c6af892b19de1f3c6ee88a30dfa13046098f1f1aca3cd447a8dff12123af47548b1f16c6261c7538c3316d93ba66708ee90b4e16ec2d6858319be0b4c6b185b709aa117c72b8f651666374c596cba71d8a2cb47dc4b338b5a0ca45998e4716753ba678b85af1ac616ec66f85b70b4e16b45d380db0b060b4c26a845f1cae3d947d48ec5094212747dc8ee906520c6c69683bb078237a42c68c610a520d5468050359e2e16bc81a813f0202338474280d10f022dcc78b85af206a040472c85a70a9616ec6b18cbb1e9604fc644890119be204406d80d501ae16dc26a845f1e8e12fc6708591201e1f9c4958ce71de233bc7dd8a9509e61bf47718c9517ce2dc4458902717620bc41758b3f1cc21e5c3e78e370e1a1c947b48b751ac235e47a6897d1f023e944528c7d19063c7c6c68dff1d5a3af46e28b11970a2c44703500f88be169c7a58ba7201d37163e787811ac216bc09f85a70202409c475854b1366322440887971f0231f447a89091d5235dc2b28dc51f9140d62db8d630b763d2c78b85af206a04cc06885ad0b06337c169845f1d8e3e4a81ac5a70b7616b45d38d631e96337c2db845f201d3b1e2d68c951c7e3b1c1958d2c9ff714247fd4e5788d63f7a6b1ccdf203e3c5c2d785b50b6e135447685bb1202204467085911ac6387c60b80d102661c3472b90330b5a0b4c2c187971ece400c81a8c851ed229142d8889b1b4e28f473285b912f62f945768f5d0b76358c80f85b5148a369c2dc84e71e2e16bc2d88a3d1c3e305c386903319be33840998e570f2e3d9c2d6858305a603442db863309aa2e9c2a38dbb192a01dc6588f170b5e337c80f85bb1ac6305c0688ce10266395c70f870d20661e5c7b38a450b6228f46dd892b0b6a30e403b8da70b72151c2d68ba709ce2bb44bd81ef113620448018c851ed240d42c182d30b6e18cc47689011c8e041c7468b3716662ebc7938aff02b6315c4c889b3165a3ee4803902e996332c459d8b230652290c236846b165a3c1c6c98c469ebb1e0c7cd8f5d1f3a2a2c6c88b31192a01dc4958ead16b632c459d8b2306520cac5dc8ab11d0e328467d8dff1bba3af447a8e7f12123aa44c28ea7135635d46b78d9313652d6e78b85af125616ec80f8da70b722bb44bd85b103de04cc72b85ad0b06337c16980d11202391c083812116663c9c4d98b5a966316ec2dc84e703de3c5c2d7901f147a04cc72b85ad0b06337c16980d1182e16dc26a8b311d8e2cbc7238d2d15fe056c1958e7b1fda2ac46d74f07956214542868f071c622edc6624daf8b7216b42c182d31b5e3dfc6d683e5198a2b8c7834dbb8b6a369c2dc85470b5a2e9c2738aed12f616c40f7889b10221c348199003190a3da481a858305a616bc09985b70c663384476890116623b1c5978e471d1a290c57f815b02fa2ccc2368dbb13222cb47dc9007125626cc8174a4599be3c5c6708d630b5e04cc72b85ad05a6034460b85b50b6e163c2c684d50b76291470e8f17102233846b185af0266395c70f8c170e1a40cc66f85bb0f2e3d9c52287831f363d747ce85ad0b060b4c64687e501a2407c2db86330b1e163426a88ed12022bb427385451fca325403c80771256370c4bd90251f8e29142dd8aed203e3c5c2d785b70b1a163c3198d630a8a3f946e1897b125623b44088ce10266395c60b870d2066387c66f87971ece400c6428f69206a1e0c7cd8f5d1f3a3b445f285ad0b060b4c64687e501a216444808e4702422ccc3e78bd91ab222945bf8d911d5a2bf429f89b316b6345c47a890916563af473f8d7116ee35cc6b789ab13223c4a57eca450b762bb480f8f170b5e16d42db858d0b1e18cc6b185451fca370c4bd892b120223b44088ce10266395c60b870d2066387c66f87971ece400c6428f69206a1e0c7cd8f5d1f3a3b445f285ad191a1f943e78bd91ab222945bf8d911d5a139c81282d30b06391c5998ed700f22cdc0908107187201dc64a80d10b222bf47068f170b5e04cc72b85ad0b762bf466f82d30b06391c599810715da034480f85b7120200b40f78baf02b629cc62b8991200a303c6cd8dff1b8e3af457b8f13160626ac5c18d751d06361c6b74e0d9a2e23d44848b2b1d7a39fc7068e871b8e376c6508af71a6e3aa45818b21130a31e47538da9135605bc0ab8d751ade26cc64f8ebe9c1b25ec576892b12021c3481987971ece400c6428f69206a3e6c7ae8f9d1da22f942d68c8d0fca2f646ac88a516fe36447568d1711ea24245958ebd1cfe226427382d309aa38346778bb9116212f41dd86fd17ae2d047de8b7b118e3f846328b149f8f32c459d8b231f8e0ca41958bb9156232bc76b8e871bb6328457b8acb060a2ab467d8e3106061bf46dc88b10a2a35445b38f7b132231f45e98233184223d482b8c750f9e242407a8b529c3b16e41268e1d182a) (ReplayFast.packedGroup 6 0x40409f8e8501a21e0472c8d6319be2dc43e787d90fde3224480903511362ef44088b731cc23da47328be51b1a169c2db845f17ce127424f85790afa160449580db1e8e13544d98ea112fa3ab46f5831b1e562e4477c8ab318222a2c6178dff156e3af46548d3500e6358c24e85bb0af216043178f170b5e3574080813f1d0a03442d380db19be16dc26a84150aba3cc45c88ab3182210e455d8c2e9bd737ac6648f9f187538fe2d38e3f15220c5c80485590b1a318258fc8a31a2226cc4758a8b1bfe3af458f8d9b1ae22ddc6b98d6f13563c4c4be85731c7a3c8a750c5a709ce0c847504d999e2e16bc6ae8101027e3a1406887811cb2358c66f86fd16e224ac5b985a701b6309c81a85b10b6e117c2dd8f4709aa26cc44d8bbd203e323c51e8c89120220446cc8b4d17620b3c16987e71cc226447b48e651a8a32540398077184633bc3868baf169e12ec2608ec50a8e38bc2a185b912fa057463d8cf70372020c3918d6916d21fbc8208d89114613cc6888c830b2236347038ead11d63e5c6ff8ebd162237741f5855d1a423c1414e8dd29d8b16c444d8bbd10221e045b88b731cc23da4732845f1e8e13542d38d99125626cc6478c8912023b1454884f3062e40242c8855d0ab615644588c610f2e3c0c6008d6b1f6a142c8208d8d134a30f470388eb1c9e25f42b98f229d8b16c444d8bbd1cca24ac2d3845f09aa26cc2d78101191e32244808e3f1f723b1456f8c291802374c76f83b511623f34703858f1e0623ac7a78fb51f2e15646518d8d1bfe311c75e897d163e378a6a2d0350b62226c5de8f17102216bc6ae8101027e3a1406887811cb2358c66f8b7116e62d341698e611ed239945d889910fce0b3c2dd85b708be3d1c26a85a71b3224ac06d8c271366407c6478a3d191224046a290270f9e1f643f78e370a8e38bc2a485430b7225f42c88dfb12fa0b4c3f38b710fb21fbc2d8889b177a2dcc7308f691cca2ec44d98101191e322424f849d1ee2228c3cb8d11190635ac6c68bd91d5a40c452088eb1f2e37fc75e8b111bba40642c78f3ea06316e42d88c8f11362ebc703903111d63cf47cb8d591bfe31ac75e8f63162137ee6148c0111620f947818fb51b1a3ab46fd8a4111d63e5c6ff8ebd1e262c446cf8ddd1ae23be45bb8f191d1138de3c08b710fb21fbc44d8bbd1cca117c7a384d50b4e366449589b31912240456f8a9109e60c5c8048e37199215745f68dd315ae2b5456688b10f2e2a747748bab1e0635ac77c8fb517b2228c6ee8d8d1ab23c7c7368dff11ee3af44848b1f1d5235dc2b98e091e4611fc2814dfb8a8e16e42d88c8f175e381c4758f971bf640ea588c5b91aee3aa44848b1111e93626408878116e22dcc7308f6908be3d1c2d3892b136616bc08085b111362ef4644890119ce38fc7dc84bb18522fb476f8f711c9e2c4658888ea95bf169c22f84d519ce3ee425d84c11ba60c6c2c78cc906a60d547a74b4d9e2e16bc6ae8101027e3a1406887811cb2358c66f86fd16e224ac5b985a701b6309c81a85b10b6e117c26a89b311362ef480f8c8f191216ec4808811169a2f9c56f88b11b122bec5488a95174e0c5c3f38e611ed23c0c7da8d8d1f8a3254039807719de1c345d784c108e611c46098e951f2e37fc75e8ee5163e3d84804855b0ab231827e2c5bb1e2e16bc6ae810115f613cc54a813f1d0a03442d38d630b6e117c66f8f47204e3f1478b85af1aba040472c85bb027e3a1406885a715f62e9c3f387811ac6337c5b887cf0fb21fbc8138c891202407c81a85b1191e226c5de85b708be2d344588d8910222dcc7308f691e063ed46c684f315222f9c252892b01b6309c4d98a3d1dae2a747058ef91dba228c6ee8f1f1bfe3af458f8ee90a8e35dc75489091fb223d276bcf170b5e357408085bb027e3a1406885a715f62e9c3f387811ac6337c5b887cf204e40d444d85b708be2d34458881116e639847b48f03062e2f9c24e84d515be036c6e98ed71bd6151c2a4854315cd3f162dc85731f893f664758b851c0e07bc0288fd89ee33be42c78f3e95cf358c6448901203e40d42d88c8f11362ef44588d891f6a3634495897d1d5a3c5c2d78d5d020204fc74280d10f02396437e8b710fb21fbc61385b7136628f44088ae70b1e3cfc77c88a31bba3c7c6ff8ebd1aee3dc4754870d12122da45608fc095f740d42d8889b177a407c6478d631e2e35742db845f0b762d344588d8919be135456f8be70b5e040409f8e8501a21e0472c86fd16e224ac5b985a701b6309c4d98c8912022044673847308e2304c23a8e9517ca363471f8afb1b823d945d7836b0fce39847b48f031f2e37fc75e8b1f1ca201cc3868f611a7a18841b687fd0f9e1f643f78ef91bba23d44848ea91aee139c77d8ffb0a0534f64808c891366169c3c0892b0dfa117c5a684d515be3d845f38ee90f02169c64489011ba63b5c6b487ef1a6a40ec6f54e518b4e32244808811204e1f3c3ec87ef1a6a30ec81d8cc91bd639427b0ce2f207640c47b087ee9ca32b546e9503b8a8e38bc6bb90311d523cf481d89089a6b0c847958d771df234d271fc45f19ce11cc2d384711d2a2d3c71f849d094216c42d78e510636163c69e807718462ebc0ae8d2b076a2e6c6f485590a520d546668b0d16523a6a695c5a7063612742508ee91c5e37a467b8ba91a55)) (q (ReplayFast.packedGroup 4 0x16bc6ae8101027e3a1406887811cb2358c66f8b7112562dcc2d380db184e40d42d885b708be16ec7a389b311362ef480f8c8f147a322448088111b3229a42be85830fce39847b48e6517ce2ec4167848d18c6264407387970f5235ac82088a31a22320c6c68ce70a8e16e44be90111d5a2e144758b1f0f9e2a2c4d189a51cea2f646ff85311e323af46ac8ac71621339e2be8a691256117c6448ce7152213cc18b90090a12269461e8b1f170a4042673c92b08be32246738fb917da2c7c5c28f8708fa3bf47874be7a06a16c444d8bbd1e2e20442d78d5d020204fc74280d10f0239646b18cdf16e22dcc2dd8d990b0639847b48e650fce15f42c0892b0b4e309c2db845f1366407c51e8c8912022f9c24f849d193a38fc2a385490a8616e44be8f3f20222e144758be51b1a3ab43e78b7111361f643f78ef911462a2c6ff8ebd1aee3aa448488f51bba40645ec87971ad538fe6b18f17206a35742db845f19be16ec5f3849d11362ef440885af020204fc74280d10f0239645b88b731b32160c7308f691cca1f9c2bc857d0b0224ac2d380db184e26cc80f8c89120238fc54a82e11b820afc67384c108e611c46098be51b1a1f3c3ec87ef1d420ed45cd836d1e6a15643fe8efb1df2139c545897d13223c82750c5bb0b061f9c78b85af1aba) (q (ReplayFast.packedGroup 3 0x28f464489011022309c74280db01a2169c3c08b7312562dc46478aff083613c47ef8e2718463bd47d08ca30fce3984813897d1ed21f3c7328a9714d216042be857918622e1452f88eb18c633745f280e71b1a1e5c3d48ead1ad641045ec88a3151637fc75e8b111bba40642c687fd1d023cfc6248b471dcd2a5e66f8f17206a35742db8d6308be16ec6478fdf0fce16bc080813f1d0a03443c08e5916e21f3c3ec87ef10222dcc7308f6909e22a5c5498a9907d2106c69385a701b6328c7d084d51136300c5d2849d08e22ec467782eb05de16342c7872518ee3dc45d48b49114630d46888ae69dcf12ec7734c8f9e2e) (ReplayFast.packedGroup 1 0x16ac2d185a919c216f42c885b699c333846b18f17206a16c46ae85b708be337c2dd8f4709aa16bc0808e59136604fc44d8bbd203e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080000800000000040001000000000000040044000000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080000800000000040001000000000000040044000000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080000800000000040001000000000000040044000000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 86, 90, 102, 156, 174, 215, 235, 251] 0x800080000800000000040001000000000000040044000000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j6.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
