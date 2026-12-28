import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x11718f) (leaf 0x125e44274))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11d80a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x5602c)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14c868))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xf3de0258)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e638c59873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdbdb035e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x2023f44087d)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x10ce12266)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xcd593242)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x13e25c0f817)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x1308b0)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ee39c6b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xe65c5250)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x1b235c6a8d3)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x15226444809) (leaf 0x116e2626c)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 19 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(inc h 26 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1de39c53867)) (.fork (leaf 0x13a2644a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11f88e)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x11620c05803)) (.fork (leaf 0x1622a452889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf025c)) (leaf 0x1ba35462895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x148689288))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe0dba24c)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0xc614c21803) (leaf 0x1da394568a5)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x11161b434)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x114a27)) (.fork (leaf 0x1b22644a889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd4da2246)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xee1cc1b833)) (.fork (leaf 0x1762d4598a3) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x106e06262)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x110a1f)) (.fork (leaf 0x1822844e899) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12a8a4)) (leaf 0x1c234467851))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xb5563234)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x11e635270)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [41, 49, 1] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 10 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 31 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x16228448889) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x11e88c)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x7506a)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0xf85e925a)) (leaf 0x1ba3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422744a88d) (leaf 0x145683286))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x12689c)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x1ea3545a895)) (leaf 0x16e2cc4b837)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x134838)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1da3945686d)) (.fork (leaf 0x10d197) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xd159b244)) (leaf 0x388350660c818a30842044))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x7e0dc17827)) (.fork (leaf 0x1e22c456831) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e00260)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1822844f89d) (leaf 0x148860))) (.fork (.fork (leaf 0xe21a433829) (leaf 0x129822)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xb155b2b4)) (leaf 0x17e2f45d8ab)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x11a62d26e)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 20 5 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 9 4 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e23a4738e5)) (.fork (leaf 0x16a2744a815) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x107151) (leaf 0x120890)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1762b45588b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xfedf625e)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xe35bf37c)) (leaf 0x1de3446784f))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x1f63cc5d8b3)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x11462126a)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x2023c4688b1)) (.fork (leaf 0x1b62744d893) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xd85a9248)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1e62ec59893) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x108175) (leaf 0x109e0c416)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x2023fc7c881)) (.fork (leaf 0x1c629451883) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x12b8a6)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb956b236)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x12263d272)) (leaf 0x1ea3b472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(pinD h 7 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(prev h 14 5 (by decide))⟩,(up h 103 [104, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(bitC h 57 0 3 (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(inc h 32 5 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224447889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xc05792f0)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x5d03a)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0xf5de4258)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdcdb2362)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1da3345688d)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x10de14266)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xcf597242)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1422741081d)) (.fork (leaf 0x1822c456891) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x102dfe260)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x2023e47b8b9)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x1478de))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xe75c7250)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1d239c728e3)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x13623445883) (leaf 0x11862926c)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 19 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 8 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 23 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744c895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xc758730c)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x12222408809)) (.fork (leaf 0x1d22c454889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1021c436851) (leaf 0xfcdf23e2)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ea3945a875)) (.fork (leaf 0x14227c4d897) (leaf 0x14968b514))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xe25bd24e)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x1722dc5a8b3)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x1358ba)) (leaf 0x1141dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x2023c4778b1)) (.fork (leaf 0x13e2744d88b) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd65a5348)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xda19426845)) (.fork (leaf 0x1e62d459893) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x108e0a264)) (leaf 0x1b23544c859)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1c22844e891) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x102169) (leaf 0xee5d5254)) (leaf 0x3a03c0700d119832048050))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11b806)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x11218d) (leaf 0x139842)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 6 5 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(prev h 21 7 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 14 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(pinD h 28 1 (by decide))⟩,(bitC h 45 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 10 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(bitC h 51 0 0 (by decide)),(inc h 17 6 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(bitC h 5 1 2 (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ce38c63867)) (.fork (leaf 0x1a625449883) (leaf 0x12be50278))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xc3d802fe)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x2402803004003004)) (.fork (leaf 0x1111a7) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x12e8ac)) (leaf 0x1b235462855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x13a2544681d) (leaf 0x146685286))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0xdfdb824c)) (leaf 0x1da374688cd))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ba36c4e89b)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x110619430)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722644b889) (leaf 0x140850))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xd2d9e33a)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xda1ac1682b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105603262)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1c22844f891) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xea5cd252)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xb355f2bc)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x11c63126e)) (leaf 0x3c43c8750e61c630851062))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 30 7 (by decide))⟩,(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1d239c72869)) (.fork (leaf 0x111195) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0xcb58f240)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf61d439833) (leaf 0xffdf825e)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe45c1380)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x1de39c678c7)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x11562326a)) (leaf 0x1be36c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1762744d81b) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0x10aa13) (leaf 0x12581a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0xee1cc33863)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x2b5))) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x10ae0e41a)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x7)) (.fork (leaf 0x15a2a4528a3) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xf1ddc256)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0xbc5712e0)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x10d18f) (leaf 0x13a8c4)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(bitC h 9 1 2 (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 105] (by decide)),(inc h 7 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 14 7 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 25 7 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 18 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 3 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(pinD h 33 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1de3a4738a7)) (.fork (leaf 0x14224447889) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xbf57723a)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x5a034)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0xf4de2258)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x17627c4d81b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xce19431843) (leaf 0xdc5b1360)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17a2b44e88d)) (.fork (leaf 0x17e2e45b897) (leaf 0x63e))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x10d613266)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1d239464869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x13f84e))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xce595242)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1528f4))) (.fork (.fork (leaf 0xee1cc31853) (leaf 0x1025fd260)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xe6dc6250)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x11762744c)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 19 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(finish h)⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 26 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 41] (by decide)),(inc h 23 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 15 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 29 4 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xc6d8623e)) (leaf 0x10d1bf))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x14620c11803)) (.fork (leaf 0x1d22a452889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x108a0f) (leaf 0xfc5f13e0)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x12781e)) (leaf 0x1da3746684d))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x111e1c436)) (leaf 0x10f1dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1181ef)) (.fork (leaf 0x1b22844c889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd5da4246)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x20230440841)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x132834)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1422744c821) (leaf 0x14a864))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xed5d3254)) (leaf 0x1e234467851))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xb6565234)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x10e18d) (leaf 0x11f637270)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 21 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(prev h 27 7 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(bitC h 54 1 5 (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 17 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(bitC h 5 1 0 (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de39c71867)) (.fork (leaf 0x1a22c448889) (leaf 0x13c848))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0xc357f23c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2102202402803004)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xf95eb25a)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xdf5b724c)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ee35c5b897)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x10fe18268)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13225c4a889) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xd1d9c336)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xee19c1b827)) (.fork (leaf 0x10e1b1) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x131832)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fa3ec798db)) (.fork (leaf 0x14227c4c821) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xe95cb252)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xb255d2b8)) (leaf 0x1f62f45d8b3)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x11b62f26e)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 9 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1d239c728c9)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe615429843) (leaf 0xca58d240)) (leaf 0x2023045c8a1))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1da2c4568a5) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xee1d439853) (leaf 0xff5f725e)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0xe3dc037e)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1ea3946a8c5)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x114e2226a)) (leaf 0x1be36c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x10815f) (leaf 0xd95ab248)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x10a60d418)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x5)) (.fork (leaf 0x1c62ac51883) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0xf0dda256)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0xda1742884d) (leaf 0xba56d236)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x12363f272)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 7 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 41] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [59, 35, 115] (by decide)),(prev h 14 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 3 (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 18 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 46, 54] (by decide)),(inc h 2 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 32 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1d239c63867)) (.fork (leaf 0x16224446889) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0xc157b2f4)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x72064)) (.fork (leaf 0x1ca2d452825) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xf75e725a)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x143856))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xdd5b3364)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x17a2d44e895)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x10e615266)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x122894)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xda19416825)) (.fork (leaf 0x1e22c456891) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1035ff260)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x2023e47a8d9)) (.fork (leaf 0x14227c4e899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xe7dc8250)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x109147) (leaf 0x1ee3cc738e3)) (leaf 0x10e1b9)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x13783e)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 20 3 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 15 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 4 (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(bitC h 27 1 0 (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44c895) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0xc8589310)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x15222414809)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x150870))) (.fork (.fork (leaf 0x1021c428831) (leaf 0x12f8ae)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1f23dc798d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0xe2dbe37a)) (leaf 0x1a233c6584f))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1ea3cc5a8b3)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x20220430841) (leaf 0x113e2026a)) (leaf 0x1c237c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1b627c4e89b) (leaf 0x141852))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x124898)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xde19c27847)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x10960b414)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x2023fc778bf)) (.fork (leaf 0x340380600a113826048020) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x107169) (leaf 0xeedd63aa)) (leaf 0x1101d1))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xb8569236)) (leaf 0x1f62ec5983b)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x12163b272)) (leaf 0x1ea3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(prev h 6 7 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(prev h 14 4 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 64 [48, 32, 128] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 3 (by decide)),(prev h 17 7 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(inc h 32 3 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x16625c49883) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xc4d82302)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xfb5ef25c)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x144858))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0xe05b924c)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x1f636c5d89b)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x102a03) (leaf 0x110e1a432)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x10d1ef)) (.fork (leaf 0x1422644a889) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x123896)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2d459893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x105e04406)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x1f636c5d87b)) (.fork (leaf 0x1822844f821) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0xeb5cf252)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xb4561234)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x1388c0)) (leaf 0x1ea3b4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1d239c54869)) (.fork (leaf 0x16e2644b893) (leaf 0x13466127c))) (.fork (.fork (leaf 0xb215422815) (leaf 0x121812)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x13a2540e815)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x1005f93f0)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x14685c))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1288a0)) (leaf 0x1be33c4784f))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x1ba36c668cb)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x15224444809) (leaf 0x13683c)) (leaf 0x1be35c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xdb5af24a)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x10b13d) (leaf 0x2023c440871)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2b9))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1338b6)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x4e01c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12c828)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xbd5732e4)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x11218f) (leaf 0x125643274)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 22 7 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 5 (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(bitC h 6 1 2 (by decide)),(inc h 33 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x12223c46889) (leaf 0x126645274))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11d88a)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x5702e)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0xf45e1258)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdc5b124a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x2023fc4087f)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2bf))) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x10ce12422)) (leaf 0x3e86f0dc1b63486505a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xcdd94242)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c4568a9) (leaf 0x152874))) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x101dfc260)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe65c5388)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x1ba36c6a8d3)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x19226444809) (leaf 0x11762726c)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 19 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 26 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 23 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 15 4 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1ee39c53867)) (.fork (leaf 0x16a2644a893) (leaf 0x13d84a))) (.fork (.fork (leaf 0xc214426811) (leaf 0xc658523e)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x12620c09803)) (.fork (leaf 0x1722a452889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xfbdf03de)) (leaf 0x1ba35462855)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe0dba372)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3945a8a5)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x111e1c268)) (leaf 0x3b83f0700dd1a83304e05c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1161ef)) (.fork (leaf 0x1722844c889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd55a3246)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d459893) (leaf 0x185703604))) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x107607262)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1c22844e899) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xecdd2254)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb5d64234)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11ee36270)) (leaf 0x1ea394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 6 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(inc h 27 7 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 10 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 31 5 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a228448889) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0xc2d7e23c)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x79072)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xf8dea25a)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1422744681d) (leaf 0x145683504))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xdedb624c)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0x1be35c4f897)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x1348b8)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x115197) (leaf 0x137e684ce))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xd1d9c244)) (leaf 0x10e1c5))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xde19c17827)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x154878))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e003fe)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x14227c4e821) (leaf 0x1488e0))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1298a2)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11ae2e26e)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 20 6 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 9 5 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x109151) (leaf 0xc9d8c240)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba1340e80d)) (.fork (leaf 0x1762b45582b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xee1d439863) (leaf 0xfedf63ea)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x13e26c4781f) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0xe3dc024e)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x1da394668c5)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x114621440)) (leaf 0x1be36c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ee3d479873)) (.fork (leaf 0x1762744d88b) (leaf 0x13e675282))) (.fork (.fork (leaf 0x2bc3783f0600be1682b04e) (leaf 0xd8daa248)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xea1cc2a853)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x10c175) (leaf 0x10a60d264)) (leaf 0x1f63746d89b)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x2023e470881)) (.fork (leaf 0x1c629c51883) (leaf 0x14b866))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xf05d9256)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0xda14426845) (leaf 0xb9d6c236)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x122e3e272)) (leaf 0x1da39452865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(inc h 7 3 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(prev h 22 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 47 [48, 45, 43, 39, 63, 111] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(bitC h 57 0 5 (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 18 3 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 32 6 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1ee3a473867)) (.fork (leaf 0x14224446889) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xc0d7a2f2)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x6a054)) (.fork (leaf 0x16a2b452825) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12d8aa)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xdd5b324a)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1be33c4f88f)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x10de14426)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1ae27c4b817) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x122814)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c456831) (leaf 0x153876))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x102dfe3fa)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xe75c738c)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x101147) (leaf 0x1ea3cc728e3)) (leaf 0x3703e0600b916c2a04c038)) (.fork (.fork (leaf 0x19623445883) (leaf 0x118e2a26c)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(prev h 23 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 15 6 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 0 (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744c895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xc7d8830e)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1322240c809)) (.fork (leaf 0x1d22e454889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1021c434851) (leaf 0x12f82e)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1ea3545a875)) (.fork (leaf 0x17e2844f897) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe2dbe24e)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x17a2ec5a8b3)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x20220438841) (leaf 0x11361f26a)) (leaf 0x1c237c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x2023c4768e9)) (.fork (leaf 0x17627c4e89b) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x124818)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xea1942a845)) (.fork (leaf 0x1762dc598a3) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x10960b264)) (leaf 0x1be3746d8cb)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14227448821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x105169) (leaf 0xee5d53a8)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xb7d68236)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0x11318d) (leaf 0x1398c2)) (leaf 0x1da3a472865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 6 6 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 14 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 64 [56, 32, 128] (by decide)),(inc h 28 3 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [110, 111, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(bitC h 51 0 2 (by decide)),(prev h 17 6 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(bitC h 5 1 3 (by decide)),(pinD h 32 1 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1ce38c53867)) (.fork (leaf 0x13625c49883) (leaf 0x12c651278))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xc4581300)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x640a813024043084)) (.fork (leaf 0x15229c52889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xfadee25c)) (leaf 0x1ea3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1ba2744a81d) (leaf 0x146685508))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0xdfdb836e)) (leaf 0x1ba3446688d))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x17e2ec4f89b)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x110e1a268)) (leaf 0x1ba36c4e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1b22644b889) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x123816)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xde1ac1782b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15587a))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04262)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x14227c48821) (leaf 0x149862))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xeadce252)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x11a804)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x138840)) (leaf 0x1111e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [108, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [109, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 31 0 (by decide))⟩,(bitC h 48 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1d239c64869)) (.fork (leaf 0x13e2644b893) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xcbd9031e)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xffdf83ee)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e27c4781f) (leaf 0x14d693524))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x128820)) (leaf 0x1de33c6388f))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1ee39c6b8c7)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x13224444809) (leaf 0x115623444)) (leaf 0x1be35c6789f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1ee3cc71873)) (.fork (leaf 0x17627c4d893) (leaf 0x142854))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x12589a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0xf61cc35863)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x2b7))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x133836)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x87)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xf25dd256)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xbcd722e2)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x11018f) (leaf 0x124e42274)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 7 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 18 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 38 [54, 6, 102] (by decide)),(prev h 3 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(bitC h 6 1 1 (by decide)),(inc h 33 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3a473867)) (.fork (leaf 0x16224447889) (leaf 0x13b846))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbfd782ee)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x5b036)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1da1b435865) (leaf 0xf55e3258)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b627c4d81b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdcdb224a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ba3344e88d)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0x106a0b) (leaf 0x10d613424)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d239454869)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13666527e))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xced96242)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1622b454831) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x1025fd3f8)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x14785e))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xe6dc638a)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x117e2826c)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 19 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 8 6 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 23 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 15 5 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 29 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe214426811) (leaf 0xc758723e)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x18620c21803)) (.fork (leaf 0x1722c454889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1021c436869) (leaf 0xfcdf225c)) (leaf 0x1ba3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14968b288))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x12789e)) (leaf 0x1ba3344684d))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x17a2ec568ab)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x2022043f879) (leaf 0x13583a)) (leaf 0x1121dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b22e44c889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd5da4346)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xba15426845)) (.fork (leaf 0x1762d459833) (leaf 0x1568fc))) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x1328b4)) (leaf 0x1b235464859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844e891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xeddd4254)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xb6d66234)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x10f18d) (leaf 0x11fe38270)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 6 5 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 21 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 28 0 (by decide))⟩,(bitC h 45 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 10 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 17 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(bitC h 5 1 1 (by decide)),(inc h 31 7 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ee39c71867)) (.fork (leaf 0x12e25449883) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xc357f2fc)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x610a212422843084)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x12e82c)) (leaf 0x1ba3646a855)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xdf5b736c)) (leaf 0x1a23346284d))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0x14227c4e89b)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x110619268)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422644b889) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xd259d338)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x620bc1682b)) (.fork (leaf 0x1101b1) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1318b2)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1822844f891) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0xe9dcc252)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x11be3026e)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 13 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d239c728a9)) (.fork (leaf 0x10e195) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe615429813) (leaf 0xcad8e240)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x151872))) (.fork (.fork (leaf 0xf61d439853) (leaf 0xff5f73ec)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x13e25c4781f) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe45c124e)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x1be35c678c7)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x114e22442)) (leaf 0x1fe37c6d8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x10915f) (leaf 0xd9dac248)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x10ae0e264)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x85)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0xf15db256)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xda1442680d) (leaf 0xbbd702de)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13a844)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 7 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(prev h 22 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(inc h 18 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 6] (by decide)),(prev h 3 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d239c53867)) (.fork (leaf 0x1a224446889) (leaf 0x12964b276))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x11e80c)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x73066)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xf7de825a)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422744d895) (leaf 0x144e82286))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12681c)) (leaf 0x1b633c6584b))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ba3544e895)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10e615428)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1da394668ad)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xd0d9a244)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x15a29416825)) (.fork (leaf 0x1622b448831) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x1035ff3fc)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x2023e4748b9)) (.fork (leaf 0x14227c4e891) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe7dc838e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xb0d5a2b2)) (leaf 0x1101b9)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x1378be)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 20 4 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 9 3 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 0 2 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x106151) (leaf 0x120810)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x19222424809)) (.fork (leaf 0x1762b4558a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xfe5f525e)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1f23dc738d7)) (.fork (leaf 0x14227c4781f) (leaf 0x14585a))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xe35bf24e)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x113e2043e)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x2023c4748b1)) (.fork (leaf 0x1762744d893) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd7da8248)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1578fe))) (.fork (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x109e0c264)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1101a1) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x10a169) (leaf 0x12b826)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xba1442684b) (leaf 0xb8d6a236)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x121e3c272)) (leaf 0x1d239462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(pinD h 7 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 22 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 14 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 51 0 4 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 32 4 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3bc73867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12d653278))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11f80e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722a453889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0xfb5ef3dc)) (leaf 0x1b23544a855)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0xe05b9370)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x17a2d4568a5)) (leaf 0x16e29c4b837)) (.fork (.fork (leaf 0x10c17b) (leaf 0x11161b268)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1121ef)) (.fork (leaf 0x1722644a889) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd45a1246)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d459833) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xf21d439865) (leaf 0x106605262)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x10ea1b)) (.fork (leaf 0x1c22844f821) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12a824)) (leaf 0x1c234467891))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xb4d62234)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x11de34270)) (leaf 0x1da394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 21 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩,⟨⟨(bitC h 60 0 5 (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 31 3 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2644b893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0x121892)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x130830)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1468dc))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xe5dc4250)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x1be36c678cb)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x19224444809) (leaf 0x1368bc)) (leaf 0x1fe37c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1f63cc71873)) (.fork (leaf 0x17627c4d88b) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xdbdb024a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023e440879)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x2bb))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x10c611266)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x4f01e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x12c8a8)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbdd742e6)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x11518f) (leaf 0x125643484)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 12 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 26 3 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(bitC h 6 1 4 (by decide)),(prev h 33 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x16027a4c79b0f5e1dfa7a3c1e305f93d163808f438f5e1de27a0c4d709b2247a79fc90d0c9220d43fe4f3d9dd6109c37d841e9e7702b447f4f3997d23bbc5f54f3795be142c5704f3580ba015a799c9010a8214fc35481fd07c200ac47e4f31823615026d0c1ff1b42081a797c9010a7e261429e4f2d9496293471fc43112093c2e5688eed15a53c165778af11e0f240c07980f5120e14544874f1595be253c5704f1196163c3608a89029e132bf477a8afe9e2f11e404489089e532af455d8a8f12922a42791caa501462a9a795cf2b156e2a945538f1d1e563c847898ab71e46299453a8a871e563c4c78f8ab71e462ae454e8a9f151e2a445418a731e52298a78eca79128e29ea791caa7154a296c4a08a5c9e573cac7918f1314ee3c845348f1d14b23c645248f171e123c347888f151e0e3c146c18d8113b13c1678289e69e0f3c1c4fa4f159e2a27fa788cf1114193c367868a1c9e133c245164f179e2e28ea791cf131e423c7c78c8f1b15162a3453c8a7b14ea29945338a5b14ba29545218a351e463c3c7858a15142e28445028e3f14053c8e5128a1f1442029c7914f2b9e263c8478f8aa115462a3c5488f27150e29d45338f2994a6292c49e8a4c9e4f2a445478a79128a29ea792cf2514023ba45014f259e162812791c4b111fd3c4e5358ef314d93c8678f8f1d14ad3c7e78f8f211e263c3c7858a271452288450a8a171422281471e8a029e433c6c51b4f1f9e32291278ecf1d1e363c5c51c4f1d9e32291a78dca2f1de228c278cca3d1dd628fa78bcf091e2628aa784cf0d1e12286a786cf111e1a282a788cf151e2227f278acf151e2e36046bf89d69e2f3c144f24f159e0e27ca789cf091e1e2862784cf0d1e122822786cf111e1a27ea788cf111e2635fc6be89d49e273c144f14f119e0e27c2787cf091e16281a784cf0d1e1227e2786cf0d1e1e35f46bd89d29e1f3c144f04f0d9e0e27ba785cf0913ee3c2c7868d791aee273a786cf0513b93c2e78389ea9e133c247858d7b1af22742785cf0513bd3c264f68f0791f227a2782c8f513b53c0e004898300153c06004898100153bfe004897f00153bf6004897d00153bee004897500153be6004896500153bde002892f000d3bd6002892d000d3bce002892b000d3bc60028929000d3bbe000892700053bb6000892500053bae000892300053ba6000892100053b9e47d88f712353b9647c88f512313b8e47b88fb122d3b8647a88f912293b7e00588f300113b7600588f100113b6e476800a9db323ac0054ed791d2002a76ac8e500153b4e471800a9da323440054ecf919e002a766c8cd00153b2e465800a9d9323240054ec7918e002a762c87100153b0e437800a9d8321b40054ebf90d6002a75ec86900153aee433800a9d731f140054eb78f86002a75ac67d000d3ace33d80069d6319e40034eaf8cee001a756c675000d3aae33980069d5319c40034ea78cde001a752c66d000d3a8e33580069d4318f40014e9f8c76000a74ec63900053a6e31b800a9d3318d40054e978c66002a74ac63100153a4e317800a9d2318b40054e8f8a56001a746c529000d3a2e29380069d1314940034e878a46001a742c521000d3a0e28f80069d0314740034e7f8a36001a73ec4f5000539ee27980029cf313c40014e7788ce001a73ac465000d39ce23180069ce311840034e6f88be001a736c45d000d39ae22d80069cd311640034e6788ae001a732c455000d398e20e80029cc3106c0014e5f8832000a72ec4170005396e20a80069cb3104c0034e578822001a72ac40f000d394e20680069ca3102c0034e4f8812001a726c407000d392e20280069c93100c0034e4787a2000a722c3cf0005390e1e680029c830f2c0014e3f8792000a71ec3c7000538ee00383c5000938e600383c3000938de00383c1000938d600383bf000938ce00383bd000938c600383bb000938be00183b9000138b600183b7000138ae00183b5000138a600183b30001389e00183b10001389600183af0001388e00483ad0015388600483ab0015387e00483a90015387600483a70015386e1d280089c330e8c0044e178742002270ac38d0011384e1c580089c230e240044e0f865a0022706c32b0011382e19480089c130c9c0044e0784fe0022702c27d0011380e13d80089c03077c0024dff83ba00126fec1db000937ee0ec80049bf3075c0024df783aa00126fac1d3000937ce0e880049be3073c0024def834200026f6c19f000137ae0ce80009bd3066c0004de7833200026f2c1970001378e0ca80009bc3064c0044ddf820a00126eec1030009376e08080049bb303fc0024dd781fa00126eac0fb0009374e07c80049ba303dc0024dcf81b600026e6c0d90001372e06b80009b9301f40024dc780f600126e2c0790009370e03b80049b8301d40024dbf80e600126dec071000936ee03780049b7301b40024db780aa00026dac053000136ce02880009b63013c0004daf809a00026d6c04b000136ae02480009b53011c0004da7808600126d2c0410009368e01f80049b4300f40024d9f807600126cec0390009366e0028021000d3666002801f000d365e002801d000d3656002801b000d364e0028019000d36460028017000d363e00080150005363600080130005362e000801100053626000800f0005361e000800d0005) (ReplayFast.packedGroup 6 0x2a9c5648abd12962aea78cd10315362a6479391059ece29fa881cf671ed22a127b3cf672206441478c8f1b22023c92882cf2d14a1440e8748a60a203440447f8a1f07ea2882880ca1f2136288287fcbdb1df22f7287ecc151dee305a87dcc230d1e309287bccc90f6a331a87cd0f921ee243468c88511a3543e64808d19062a346a87bcd192106346a80cd0191a8a42ac6a15019921a40646a290b31a85406680c89129ec735947808d669e2335b47818d6e9ed73da45448f6b21d23c845324f699ed23c447968f629e2343a45314f2d949624145268f2d1fd223f287ad0f51e2224242998b0aa1eb2404585810f122143ce6038669181143c60aa8906a1df3fd4771868b0ef143b6482889721d714242bb50e994b63fcc52e50e795762af427584e51dcd43966298c6518ce316462d8c4d12e23112871c3d7093943867738ef31dc9437e4868ea91d461fda86ec79f0f3a247a86dd0b310e60d6a86cc5b10b5e3f2286bc6d9219543564828509120a225c308857ca1a710a42c050d18afa2412867c5090af9433668082dd1a05432e36f8ee6a19324347598eab0ff5431e23483d707a543167838ff30b3e0552861c90d0ffa26d43ff50c191fe39ac73a84c0a17f42e42de9002a17b1cac48550bb8aea241285cc5c10b8a3f2285bc22b04423b9285ac15f120d3d1e488831b1e8d42ce1b490ab121942c61ab8912a15f14ec48050ad921a3bdc42282e69e1b3c342998908a15722a448250a991fe130c84990a7899e3b9a852c2071b42243415582a31bfe376477250a39be63b92850c3010612247284fc6670e91427625188fca13700dc481509985920b2c7725097852e0a54770509592161cc44da8732a12723fc2618e67097d42467c88200a11f1cb4485508d8ff224327fec7491ffa1cfa845c4e709d2247a844c837106620c441a8ee709c2138c48f50879a0220e468150858f0226743c15083860e2442840c2c112a60aea83fc7ad0f6e247a83ec8db0e1e12243bc507b972205ac5c9507998f61c5c63e50778a9a152448f50758a96154448f4ff58e1e3fd2839c9090a5e15bc2f850718d0e3b8a80ccd431a8a406444d890aa0df16e42db891ea0db242430c856d0be941ae30385f0a0d31d943af8ee6a0cf2d145ad50658e92264c3a15063816223fa830c7351215417e2228e5f1fb140a61419028a0bb1d244ca8746a05f1e5c817505b905226e44165025a04a240282cc52f20af13fc27b50558eba247a829cd2d1dfa34ba7fece6b1ff94146143835aa09f08e4826c6830f01412e6808d03107620f477350218cce22d4810504991fe411e0c580b2a08b02cc47f50438f663f62820c8ff127e02b281fc887136222327f9cff3089623fa81ecc77191140ee6688efb19a540b66a7902ca07323fc0c380aca06f25cc1ac50358b52241a819c28706a540c6484847711b617d2817c47711b61a0c3be5015a02a3562816d0151aad407680e890aa05720cc418891ea0530d9c1ad50279056243a812ce8b1d0e14da811c5051dcd4086803873ea03f11dc46d877ea03b092c4b5824c9fff39c47ff501b9a020b3468150199a860db46a250178ec2247a80acd531dfe3552807d00f11fd404e2b8856f1dc5401e3849006a02317cc4d885f8a01f12fc4cb84c0a01b11c424e500b8d063fda804c7af0e8d401e3838ee2a00b11b43dc877ca0071b44369891ea0030a9c4b582a89fff3ab47734ffd9d6a3b9a7fdcb9102c62e4a7f6c8fd0c0e3fb27fcc64d112a1fe27dccfb912153fde38087af0f053fd63868ee29fe701ac22689069fe30d544894fef9dfe096c1c74fed91fa1e5c23b849c9fd73b9c7e4865b0d913fa6031843312153f9e48682a3055637641648ee49f67079c7d94fe580ba3ec444c890a9d4f1cfc75387449fc703c415c4fe1913222127efc90701ce057a7eec5430a923eda7edc6650e7d3f663a389bb0e893f5e0a089069fab22d4379873e9fa72354449885311cd3f462dd8fc89f9f1b144dc86c89f9b226444e82469f971f543eb8ee29f931b543678ee69f8f128447e4fc585163f0e1bf83509f831eac3d8891e9f7f0e0446189069f7b23647dd4fb78e9e3eda7ddc78f0f0e247a7dccf9b0e623ede3a98ee69f6b129447e4fb383ca3b827d8c05f0aed3ebe483837f1f5b01a40aa4fab8516243c1438299121a229c7d14fa9920e244c1a88db102a93e9e05a80b71dc93e96455889906b13e8e32588350ff53e8637886f51dc53e7e483815f12aa056a7cec0691172241a7cdc90b0e5a3ab43984f9986d615da7cbc8fd04ca017404b4f95846e08d47704f438dde3d0a7c9c6ef0efd3e4610b821d1dc93e3e6ba8d849e733ce45fa4f8d9e722fca7c5cf3917e13e2679c8bee9f0f3ce45f64f099e122c227c2cf09160d3e0e7848b049f033c245814f7f9e122c02782cf0515f53df67828af89ef73c1457b4f799e0a2bd27bbcf0515e53c2e7858adc9eeb3c2c56d4f739e162b627b8cf0b15ad3dbe7858ad49edb3cac5664f6b9e2629d27b4cf1314e53d9e7898a709ecb3c4c5374f639e3e294a78ccf1914853d8678c8a409e373c6c51a4f0f9e3628ca792ca251e4a3c3c50b4f5f9e4a284a7aec8fb089d3d6e47b84349eb323ec1fb4f5791ee0f8a7aac8f903913d4e47c81c69ea323d406f4f4f8372193c4864f4d8ef626fc3bf4f4b885e)) (q (ReplayFast.packedGroup 6 0x2d0c7b7cb2f1eef43d458d4f7f958243a287ad0f921ea3dfc7bb8ae3157e3dba87ad0f5161943e65548f6394fa2a4a7b2ca111ec93c465078f649f1f3e3c7888f631ad53c467888d729f1f3e3c87c8f631ad143e67888d70a0a7414c69590f91a41414e8298d349ebf3d7c69490f91a3d3d7e8298d329e1f3c3c69390f91a393c3e8298d309ec33d8487b8cce9ec340ec66c4f2d9e5a43dc6664f2da076335a7b8cf711e5a43cc6094f2da1fa30827b8d0fb185d3de67bc8f7121e630427b8d0fd183d3de687d8c2c9ef73dec7bc90f3181d3de687e8c1c9ef743ec6154f839f063dec8798c0c9ef743f460d4f83a1f630a279ccf391f0644a45ec4f83a1fe2f9a7c6cf8d1f0644a45eb4f83a1fe2f927c5cf8b1f0644a45ea4f83a1fe2f8a7c4cf891f0644a45e94f83a1fe2f827c0cf811f063dcc5738f7a9f0343d458850e9a1d23e047bc8f7115c943a687a8b0e9ecb3d948748f2d1ec23c3c7af9100a43b1434482521b87c200ac47e5219851e243c14487cf1219485e69191171a49485665f8cbd242a32f41338cbea42b1e4c48550a39dde081c6d090a30345484e1bf8381213e243a908ceef0d16198c31f520f84ca242c13686ef0e61443e44b890d113a226488782aaa1133bac040806900ad442e44b910aa0a3244c1b39050a18f3ba486350579dda415a845c8311066422c844520d9dde06ac14281a2a41722d448788b911763f8c483520983d23d12903cf230c453f5e45a8913118222fc7eb8350a40b244c44b87d111093f167e289129e7b12242b18f3ca40723f424f898f1f694806482857f132215f2820d04120c54006800890ca023404448451ff9de601fa8fec359122547ee1a88912a3f30d6c48951f78572243a8fac5a5120d47ce2bd8904a3e315e448251ef8afe24128f6c5a7120d47ae2d18906a3d3150448051e7848e242a8f2ceef0c7d478e3fd890ca3c3209c48751df905e243a8eec829121d476e77f88d2a3b33bdc33f51d7904a243a8eac82d121d474e04d88fca3a3127447e51cf893e23f28e6c5f51211472e2f88908a3931ccc48551c78e5e242a7aecff31eb9471678388fb0a2d470e77781a2a3831cc448551bf9df61f1a8dec2a3121946ee122890aa373092448551b78496242a8dac24f121546ce126890aa3633bd429651af9dd6015a8d6c09511f946ae04c88fca353027447e51a7855624328d2c2a11219468e153890ca3430a94486519f855224328cec2c1121d466e15f890ea3330af44874efd9dfa0cba8cbc123120546567788044a3273bb427b519182b2241a8c7c15b120d46360ab8906a3170574483518985fa24428c3c7fd121946163ff890ca30714f448051818a6e24028bfc53f120145f629c8900a2f7200448651799e02239a8bbc887122545d644589129e073c0c47751739106244a8b8c5f7121145be2bb8904a2db1fdc486516b911a244a8b4c8891225459e4428912a2cb02ac47f5163815223fa8b0c3531225457e26288fea2bb3bac20f515b899223fa8acc4bf11fd455e26388fea2ab130447f51518bf224228a9c4c311fd44162f989089e3b17bc4845137859e0b4c48e4f739ee644dc5628ac7157a2aec7948f1d226e2b147948abb157a2b1c26988ff154e2aac54a910514f23c5c53d4f1d91fa02f447f8aa515562a548828f1994f2121c53d5137a26e3c645538aa51e3a3c645529153226e45448828a9714fa3d948748f2d1ec23c3c8808f5f141e24d450851539e322a9489b88fd15222a548a891049e3b2a3c54a8f1d2209454653c808514f5453e64e9069193d4536484860720e5452e3c884771e9945260f581ed1dc1451e47e8603085e3f1a8a2c54f1f6d3f563338fd4a287044448151419206039c0968122a27f1de44de877e9ff33fe4486513d8f721a0c364513b815e23fa880d10114453c6678c8aaea03340646a45139a032351a89bcf1915613cb67968a4ea1d343a452f513598b2087c62d5133972216d45c95131920a16bc281857ea25f32743aa8c9ea25b01a43d988fea2573bdc7725129979e3c8c5e65127973e2e845c88b93170a258c5be512598b21b5c62d51238b42241a890c8fd012e250c04a511f8f261e340f181fea23b22ec45a890f03820b0288dc4830bdd446630085f0a22f216418f890ea22b03c415f5113840e24cc1015111836a091a887c1b51215426e84d83f511fd44361358ff51e99442e4868899113a242c0da82a2a2131d443a6891e9f873f0c489510791fa027c499809a9e4b24340da836705453db646f83e49e473c8c7b6818f12053db630f88fe9e4724240c28189120e188447f4f27828a050c7704f13889212fa790c2570eaa242a78fc90d050e0c141514f2b8576243a7b4cee907a53dae482857f134615ea785c5010aed3c1648385110b5e1692784c6fb0dee3b8a78ac77d13861de2881d1031e2a3c247828f7515da3c2c7b58f691e563c7c7908f13159a2aec5678a791e4e3c8c53d8a79157a2aec5258a4d0116123c47e4f2394a6299c7918a7b14f22af455d8a5b14ba028425488fe9e4729d45318a7315122a747918ab29ed33da45418f6d1e522a627b5cf6d1e523dac54e8ab51e562b3a78ad0f51629440e5948b2722062c5c78a8b18a2073dd45748f7d1f0a3c6e87a8b129eeb3dd478d8f19156a440c7b58a9e9e372b2c78c8aaf154a) (q (ReplayFast.packedGroup 6 0x4dbe5968f88a6db03a48cd50e9920a16c421691f09e53241430585ad240147c648291f1133e47ca7bacf751e5243a29b5c89712094da661c8c4ca6cf2cfc2a38b40a6cb34044238d02a6c72cfc0948b40a6c33edc8328fd90cbe11047734f2b921e3cac4b6919aa6bf2404281854722fd4d766748cf6a6b72d9c5b75359816e23fa737ce771cde47029abd1ed1d06448a9aad32b0e7d47fe03391fea6a71b144db86c6a6a300bc8cb534f921e33d480d925719f2341c98f534d916a0e14487531b858e4c6a9a5c7491cd61cfa9a4cb910b862e4a9a3c4f923254ce62d69338a18343048e053458a1224029a1cabd1576032c0688ee4a683464c7714e899d12434299dd33b11fd4cfe32d874aa67b3c34480533b830e458a99cc5b3123d4cde64a8ca6a66b01648d75333994e32d2998cbf71e9e2fe2997c11312114cb618d9188a657070c8e153298cb61d2475886caa64f3f2477393258cb61b2a729d17d1ca645fa991cceb264333e46834f219e423b9298fd0f71ebe40549148f85205a3dca98ec50923014c6e162891ca63316c4773531796de2e1295fd2bf12214c562168736a62739fc90053118b62110c8f6530f9f6e3b9c32d8748a61b10948ae530ba2b6264c8a9515f91fe1334220915ea613044c4885307888a4572982c8fd085e18348e84eab82262442759cee71d663aac8b650ab915642ac4854e559cb239548e75303a2de39bc86853018dca1b8448f52db921a4b3c96d52ff921a0c2c480850910a2461297ec60125c617ea7a7cf4f036e242a97dc78b0f3240aa865d0cb0b86171c97d50cb8b7e171c2e485c32196247a97dc6e31dcd4be688b83210d814bde3239210a5eb0c2c01481fea5e746444a8918ea5e3141c423916ca5870d9c96152ef81aa034c48e52ed9e3a269c8e652eb91fa422c96783db24054ba6320865723c94b9e30b861d20554b9684991531cb24b3a82dd05b121d4b8e298852f1dc54b861ec8f68a5bf14bc82b52dd890623f43c8842b099a181c7e352db921a45ec8c286490a0e3b9a757d1851d5e42327adc50723e14b2648592c91eb54b663e587cd1dc54b5e32191e4a5ab044c08589010c023c348a85035a06a26948f652c18f964b02969d0ab06ce45a26d1cd9f1b4646a2968cddd233d4b3e41a88371dcd4b36089810b12023c3483552cba4320a04145890d112e459a964c063258f38fc47e52c59e46060c8e652c3a156459a960c64524214afe4ad9188a57b06a48e15029a052244a95dd1cb0bf604ec30c8906a573050409f8ee0a56f06b48e152b585260a4477052b3824a049c77252b1836a0c4c0ff5081a102243a855d0ab06da2432957c90701ce059c8c852ad88f64572955c7d10fa63b8a954c7d10cc24792953c79304ce242a7e9c30512220a047a34f018f2a3c043078fd2a54b31fc64952a398fe323a950cc5d18e14a7e87d8c48a53b30d462450fd986a313a87fd0ff21f94a6e5cb8baca5332e5c5d95297a2022e0290fcb6b1701489e5b58b869edf3dbc5ad50f5a1ea2cda7c3cb1d166d3e0e87a8b309f132c745985129a1e644a462f50f3a1f643cc62550fba1f63e247c18f8717fd43ee87d8c369f1348947c49227178948969119225175d488e910922317314886880922117054406880921f16d944067b7910116b93dbe7bb8f6f168d3dde87a8f7716653cd67758d8b1f2a3cd287acf7f21ea2c7a88cc1131212042c08c911912014a56775808700ba04e402b52938f7a09ca870c22b0dba1b9c11090e0a0b33bb43e9856f20b14a463158400a51f1f04229528d8f820ffa945c86107d54a264308654a50f23143ed5285918a1462941c8c508714a064708626a4ff23842e7527d91c2155a93dc8e109dd49e647083faa4ef2384376527591be194a939c8df0b9949c646f8554a4df237c21b526d91be1baa935c19102f949a60c880e4a4cf09e413b526584f208ca931c2790399498619282eca4bf0c941185019864a03827b1c38705d543e61c381489ecf0e741744f759eea3d9a874cf75155643a487c8ac29eff3dd47bf8f631559414e8299018a457414c91550f7a1ee48aa92eccff1a19496e67e8d0ca4b333fc685525799fa342a92acce319e1494e6718ceea4a332e47b0524f993632b2926cc991959492e64d8caaa4933264655524798ee322a922cc791911490e62a8c68a483315c634523f98ae31aa91ecf7118813ce65dc8f38a4772eec79c5239971e2e8a91bcb8d174548d65c78ba4a4672d8c5bb5103a2062d4a918d10316a13d9e5558f7e9eeb3dd47b38a809eeb29f454b4f8f9aba3e3a7b9cd5b1f1d3df66ae8d609f0b356c6b0522fa45e2cea78dd22f1671440e917910316793e067c08b20a45f48bc78d8f851efa3dcc7ba8aeaa45f3e04592522d9f022c8a7c7cd5f1f1d40566a89014a033350480c522b9a7e406289ccd3d227148a669d9138a0a7345c82950f79a2a414a7afcd131ebd3c3e6888f0e9ec333147b04f2d99863cb281dccc1207643dc665503ba0763352894cc4721e743ec6194f71980a3dc27bccc031ef13dee6008f7aa1fb2ff47c150fb9f0e43ec87e8bfb21e6302a87ed0fd183143ee87d8c269e732f2c79c4f8d97923e327c5cbc71f1543fe5e18f889f0f489c7c390ff178244a45e850ffa1fe2f7a913cbab244b2e54911cb7f24432da490fcb592203) (ReplayFast.packedGroup 6 0x527e48782cb01d63caaa4ec55d088e4c32a4dc471084a1574a4151d3a3a623f2a4cc9a92175525e98d80c9019e4262a4acdfd1dc9524e64e90c1193d52464838b7b2266523e5c28b9aa78324041ef93c0a7f723f454893faa91b3d7c991d3f12645522e6838f5ea9133d144cc8ff69ff71e0c4cc8778a7234e44485507ba0f63fec48e51ff9f4e47faa43d1f71bee466aa42c6ff0e063b8aa41c703088e4572a40c23528ff06a40f09384a793243444b93c8a8fb00940ff5137817202ec89b8fa6a8f7120ca3d537d86064df2893cba1224e2dec5c2547b8e021ecc89f547987ae3da2a3bc7910ef551d65c893e3172551ce1018967040150467e59410a2234a9c3c891111215487690e850b120151c604080831dc151be16682e3121e3b9441d942ea88b2264a22546da54e1dfaa35cca71a0e32d467c8f2d28d34fc467554678c0a212c8bc546592ce46daa31c42b1dcd5186487831d23ed517e487831d2335517616c8839121d516e24584891dc5516648581b326d5515e8b1894322c951567f9873ea8a72424245943aa8a318048b7544f8f5e1cfaa26c56d289722e444754498c8a3b8aa23c68b21f54dae48591b5127646e2a22c90b288a06d49b5890ca0d72424971906aa88b242c13291b4a87738a4712943b1211510e30c9122a86f50dc48654418222240aa1fcf9104054b1e301842f23a13fa67f492c6a87b4e647788ee49df73bec48e543b8c024b8c8e554398aca22644475437a3c626848bd54358ada22dc44754338aca2412848c1e3212150c644c916ea85f3bc4773542d921a06d4852542b8cca4792a14c897111d43be7a287af0d1a43ba9acc477091a4d64a1054278fa2508aa12c907231624fc8c85419a8320802a11c68725ad508647e802704ca46a2a0fd3032731501e1329406a83b1a348094e0b9c0e382c48e541b92123c8c0c593d325d9427e3d7909ea833009c7725417a54e1e348f34da388ee12346d1540fa81e2412a0ac48311fd3fb647e83df1fd9504e3e49411916a223a9acc47709064d6447e540f8aca43b290ec0dd243a2432a06c085090e23faa05cc4518c2318c8928c3125394c1e23e9306a813244c9a6870122d1440e881813d120d429e26690a69f9b225c7e681b51219501e0da830503fd501634187970ef9500e0d78206a80302e405d891ca7ff380477253fd92020c14486850910a245f2819c91306ce40ca9fdcf751efe4e5c55253f988fe14c41f992e0a7ef07f44b78204a1f71ee424187789f033bd47735377a2e226748a8521782e6454423c808511f94e3e485938f238d4c7e98f921726ed4c7e486921719f649749e3931e9ecb3d94596890312022c649b18f81166a2d229a7d217269d494690b931ea42b48549284f0fa42e3c3a81dd215207548b67b2922ca1ff4cc487f53a19eca4cc49d090fb189d3dee9988f7aa4473d949d0922317653de69988f78a47b4cc491e4f1b9eca3c6a9facf651f0143d69d08f6521e948be7b2922ea1e73d9499893a121e54a7e9d08f6526624a7a94bcf6527424a5a910cf6527424882894d3a11eca4cc48948c709f074e847b28f82a44b3d949d09224a4ab4e847b2922317593dbe7b293a11edd3dde7b293a11eed3dfe7b293a11efd3dd67b293a11ee944067b293a122022e1a919d231246543de90b90f6a0a7485c829522ba42e48aa7afd2171ebd3c467889254a4a73c449294f2da42a3cb27b0d21519763d829f9cf1119bd4fc67888ce0a7df11bc2398ee2a7db24347729099036646829f5c90f27d303c48c553e792ba46229f2d12716ca2dba9f1c5c70b863b9a9f0c9050ab216c47b551d3a35224c48e950af920247a44d090aea7bf256c8cb53dd98b2438462d53db822e24429c8c79127214f660e28748a7af087401382049fd33fa448253d5922615b445c9172a7a715b448353d1920a10b42e290baa79f2af42698abaa79b032406390a0a79724242b6890920da18644d385eea7931f249679184a78f341c684908719ea33da9e2c64b1dcd4f0e48083d7278318348be53bf9a024e6468153bda7423d945968f6ea7774a9c3c053b984024ede10c821b12394ed63d78784a7670fb41ea8f68a763042c48853af967e4d8c2a58900a75b485c67d937524ba48ac7af93aba02a48a4816939ea75347ac4d49122a74f243c82d86672056215c8eb53a58d021a1477151038abe24129cec83905b6243a9d1c601120948c67b2923127462cac79b939d22054e8e78d91029e6f4d8c58b4f119222336c90c8cdc9ecb2b7c7b28adf15c23c4479b89049e2303744804f65921a48745705217a42e24429d0d3a11eca486c78853a192023c440168f64a73f358c7c7539d9f0248ba9cdcead1d461d1a9ccc847108a3b9a978d2f112194e5e55e80bd15753a9623e84811dc53ac67588ea50e814c469888906a72b13f47294e3f9c7e10bc8d95393931a473a9c8c42f211d4e3e4c79060a71b4e244c68f5aa71723fc77383f121513d6e48285af1eb54e2648285af0a0e43429c3d08312193a1e8b78e8723e54e160e091c2a707099c3d0890aa183380412e8ee49ccb39948605381889216aa9bfc37f06b94df617f891ca6f7044c48453298e7e4ca43a48e6b1dcd4de6224873ea6ef33ec92e931f26eb341c684901b19e633da732ce6d1cca45529b9ccf71a094dc659f81371681)))) (q (q (ReplayFast.packedGroup 6 0x3ce45cf923d176a490c7c6903d27e6492462894d118ca495c63a952124a143fea9f90feab0354fc7c6523baa7e48eaabfd53f1e7143cea9f90f2a53f54fc94f5129aa7e44a2abec305122155ee679890f266233e498f925d19d2494467390871a0d512e380944aaaf3144c783946112054c8e1ef8900a48b30e462990e5247e31d49228c8524923254a688ca724ae538499192509fc3244c37c8fe0aaef244c46d870122e54d6e5cf912722664d6aabacef1213155cea2e939d1dc9486690c8910aae34f8c482556f861a0c14861556d967e153c5a0556b8cb61d3c82e5349a6922412ab4cc590dce316aab3cb9d16ca487aab2cce519d1558e186830522d950f69ce943ca973394ca5c917ea3af243c8eb89c923c155863c68683210954f66808d03107a54f2aafc8952825557648889592659556e8f4898922fd487690e89049bd737ac48155599092460aaabc905084e15a48b755558bfe182448f555391b6389c712848b21dd518ea31890aaaa33bdc773541d921a3edc773939921bf192c86f91d8a87b5174a1e4fb9885a3ee29bdc90d1e3e0c14a41cdd9234d37be46d90132825518ea318fb8a71f242c3a7938e9bd724441a48705046a242c6f48deb1bde3bbca41834d1bde37ac95f891106921c1411a890b1bd23bbc9bd8305121a2254aa7941d1d562422a41c9072906241c1a692bf12221c14aa8834d257e24443e4830512195546aa88895060a2432aa8ceab286a2422a41d4611d56540c78389091202236c2b6948320b2516caa35483869a244495f83051219551e45c87af1e9a43bc2239547290550d646d9434a83b236c7a2941d2825553e48780f128c151ee46d947aaa9b1ebc826537ba57e24449bd88db28b612242459013060a0c2c4868901112a4164a08954b9e0e5182aa4c0672995551e38a8744aa8b144c8c95543921e0c8c7f15541a1560d9c8ba553f977e54345de522fa45e2cb459a553d9a0251bc6815341a5564d02a9dc90d0a121934a9cd16d2a6f2724846553589aa136c77355339be237d48d955319c0237ec8d9552f837a470a7f1c90f06fe3f8a996c28b265954b6a388f34aa5724348f189b3230954a60858902aa4f159c482552588f611fc77155238e7e27043a05521990a341ca8fcc9519f2329ca709468aa3b33cc4118cf4a8ef3c24a3b551ba98e44bc651551792020f6ca8b50178eb2405a9c7c64b271d54667db8ee70cbe1d22a8bce4d215d545638087b30ef148d645091daa47348e491a8b9117262e245be896316f53dc61ca909723f53c464868897211939b648288972605473e8e78e6d23a13dee8089105294a244a765d08d1d96461a972d50b23954ee685093b8a5cf23fc97392e4a7e32434815891f1142478a841d0831219485690a93f09ec33d849f852539ec2494a7c5cf8b1ef53c6e78d8b4ca45f48bc5a753f1a7e23c42998d3f119d940ee81d8ca119653de67bc93311ee2310aa89cf79187d4fce7bc8c3ca07740ec9f94f2d996e3cb2798d21b1e6154464618385120d543ea06848711fd5436a8689050c2605dc47e550d92021844482550ba81a121447f4eb3920a2434480850910a24c0c8bf90d11cb63a2c75954d79c66535aa6ecd8d29b947fe6cc91feaa1323f405b947123514c1e3778427260d53a637c94e8a6ef4ddc4845445a1565112a04c37f28114ff618593fca837061ca0d55079226159490253eb9172241c45a934d27d54e369c68904aa0b11ac30b84d122a54bde3e592f6aa07042c48852ff860a4bfa954c70725514ab62b1842725594456487837f22293e8e7d1890c9e6b361c79a5501a1560dba9c2c1eb270952061489480a9ff1c0c9834f818dba42dc3738f80a84f1c34a13546f85ca51ba9efd3df12054f9e9f38910a9fb1574211843d22b94bb69768908a9f7158427e852f232553e62b1843b08464ab2960c6f725813f4e7e98910a16752948598875216153de7a788f70ca14ebe9d78b409f0f48b47c354f58f2211b43bf54f38732244289dc8ff00ce44ea78bc55d1e2d4ea69d48906a2d722d48b554f186220c3c48e54ef913245a2a76c8b922d153ae2b29166a9d3236ca1c54e79c364a4aa72d0972385538e27e916ea70b0a349c254e1996a3cb2a6bd4d71219537e47e80252351537695a9384a9b7486c1eb91a8a9b30f7c90d81fea9af4b3c28391e2a9ab14048c954d3921e20d432f91dca2f322948bc5083a342469c90e908322f95266482949922dd3c5e21394829f271e447c9540da81a3c5c47e506391fe44ec49b9062a9a3485492954cf986230e2a66d087121d52bea5794b1123952dea5b912f1215532e47f913b12724112948d29110c9532665194c7a7e632c481d54c580ce241aa61c607296553064208d02a0eb2cfc83a8b40a97f02fc26988fea07323fc01a9038a5e74bcc48354bd91fa3f1c4c2909ca28b2cfc5a09367228952ee3918725211952e67468ee6a96f327412e8c9ea78f36646cb8abd15764d0c05f88fd279e23fa9cfc90d19ca33a467d925d21ee40549cf902d24524f1c7af54b58e0a1ebc89f54b3a20a26bc8e55333992a4ccc79654b198b208a462d54af98b6089462c54ad98b225c462d54ab8e0a1de2838c68920e152a69d88902a94f044c48153258f5e4c92a52c39711ba2422a51c8ff0f724562a50c0bd09ca23f2855d0ab1209) (ReplayFast.packedGroup 6 0x3a348f05695a9a2329cb49d4e12d2333cc487890d19ca421cb135321a4ae4c828e4c75323915a3e8339226a05b3244653902cac3338dcb0c568d914e3e32b45cb6524a958c6679890f210e1fac92b8ce52c615a2632f864b23b14ea640d881727513d967b295e4ad0f43f4b2a55e998c657a2b42c46b0c32597ab41cf2322e14e86a3493a0ad0330e4b33567facf22e6ab3ece13123959ee55e80c31575594e55e8abb2ca64d0a732ce650ee6424a8d0d1a1121951de7159476a343469c4a691a0acf344cc5be529ba53643fab3bce83217559d65c88b932bfb059cafe5673921e20d432e91deace3062c8b1566f8f7a4ceab36cb91172651d40b48167225558b667c93ad24ba33a467390872c5959ae5c88b9302d2059c7c8511b8c32446ab34d33119f13d6684d8f58a34b31643708c5aa53744e494d56218ab658828d1d1a312ee4692a05cc5918b655a4af655ffabfe4742a37c83d28dd593e58c890112062cb49b1964ea95b57a4a56940aaccf3134b2a5665a9924c7ab31cbb52b01598668095731a05597e2ac8603239959766d39494acb72d24af25659842e500ab2bd4e1194651a4a63939eacab3184af456539dea54d2b28cf41259d593e7c49066ac9b1ef4842564ba7e63e2cae4547788e251da816d4e1194640b2b24c511106e141c2d791b0ac8f5384b13564598ca4924aee94d1190a58e692b8c952c71590e8338b70a05b531cabd5139a0ce487a787cf0f227240b2ad7d5af2541590694e9583254158fe90f95acac7b3184af48c80ac774b3c8135639a8d64942b1bcef721cd58bea348d392c5d58d66748c91299158ce5d88f8aac6351a4b17ccf92c5b341cb15cf5f2755489691290feac53494c7969627a4ae51a4990d32124a1589668095d71a05588e36e9324ac43144ca6a5525aa4a3b8c1f98f68a17f060479d50b9a17242fa93cd27907cd587e3008904ac3b3b8c956c4452559586e94e92a0ac3338c47db84412085585e3258802ac2b23f488991071bfe3e9aa2bd45711fd53ae489889929d543ae48288a721d5584e5c895c11725584662c930118b5583e1ed84cf240558363739112abb3469c8d190ab2bb1582e791918aac13197c8325607915e247ab02c905114e580e2849498ac03440c09d91caabff39447e34f0b885e229c78555fdab823b92aafc6f32abd3c0e3df8f02ab67243432595b2a71f4e3ca3155fb9326456aafcc90f259e477c82d865d2bef144477355f58c8a5632af9c51120b557c67798ee6abb7480cad595c3ab86576c7e355ef9f3639bc773529fa53e4a82af6c6dd1dcd57ae37787af0f0155963339564a77b16c42d793390db63b9aab2c7bb089222fca915229a45240b29a7c7910dde572a922c35f06c62472ae5c46d0f661e02a7ac6ef0f6653d2ae4d5c92b964912abdd5cb2af54c7eae59331263e4d3cab24f39ab92572c79c539fab964e7a78cd5cb263d4eb6ae593acab7f56fc78c93bca743572c9a75251ab964942950d5c9254154feadf8f192a7e4e82911cf192b7e488a923d5c9248d40f6ae4903ca1eb3c6487a529f9e3256fc94f52979e3256fc94b52219e3256fc9104f839e323e0a912cf192b7e489292acf192b7e49527b7cf192b7e3dba7bbcf191eed3dd678c8f74a0cf56fc8335101ab7e3c648805233ab7e48ca918d5bf24622d8c5bc5015ab964052816d5cb205957a6ae48c72abcf56fc5b055e5ab7e2d7aaeed5c918e9451e2178603228e39448e851478c06451caee9202a41b483477055e38f763f461f986c0a17f42fc7e89002abc3244c8fc896122c1577e23590a7094d4c662d79318abbb56acaedd38303fd576690e916ea25316c48f7538b91fe11ac3dd915f27153a3e7418e8f204d43ceadf95c91e3243cc95095cd22514eaeae5922b2755575eab98ef32731546eae58ce5254a32a4a7094692a364e7aaeac8971209574eadf8f191f06419c79b8f6ea5334a647c555d19c02377c7724da59b8e3694a4a55cf92261be4a7755cda95a3112ae5d5cb121e352c4608d4cab97352ca888d4cab9331b43828c6eab8f2e2c89355c59d264b5448152c386ce244c85592c3139a45a2ae1cfc7130e3ed2744ce8f1d1157062da8169120d470648586ef0f224702adfcb5522062d5aadec91106164afa9f2c90716fa2e249f255bb98b2087c62d558f9226563c8fd55b9a8d233e2adbc68b0d1a3b8aad0ce391c6a4b3c41d890d060a5682adad5ab03fd51f6132947cab67243441a917aab4b0994ad255b1921a06d478f55afa53a56b694d90feab5324340da95a8ab57486c0168900ab530d9c8d355a7836a081aad2c0270411568e4868835286d56861b381b5050e469aacfcb9102ce2e4aacec8fd00c209948e9559b9e3223fc55393971eed549e3a189c50e81562e23b958aa7f73b8ca4291e49eff3c647bf93fa9e3329e453d8f19281a23faab3cb71170a559a881d1032a4e2422accd3f318a1565e1b38287206625848fc55958e0a40caa46d4e12919564e5d485ed174d56469378450ab1f25dc858558d8ac2158c77150bd921642f44e191c69eff3dfc7ba93cf154d562e3039104a3ab409c4dd91d4a6fb4df48c45589921a3b940d98fe6ab0f316485b8c5aab0b3e2c5cd8bb0ab0731647c08c5a9f1b1e447c65521a3ce370c8da4f8d885e1cda7c5d53f1f153ce6a9f92391716)) (q (ReplayFast.packedGroup 6 0x43c47ef83351bbe375c8cf52d1920a15648b88589240145068a093df248a4b427d7cef51b6236dc37789051ca645e47db8faf21e23f7c48783351f7e377c6eb9519233e10b445390bca2f3394c7545373921e33d480d93729d5324142ac96eb240245c43a785850b0e196ca934e979ca645fca8c8e8d1d16151488491db123d5876241961ca9c71584a71561d8ab2186496a4fa19f425872b9ac9050c023d3c190890d2e5a229c284916d211a2724786810b2e4e394c7db86ef1d9e440c44085592e6a241c8e39115085a4e62767c6ef22fe3b0c7298905114e4c0c86894b927323b3c74b8ea9222a241c82e87b11f823eec46b9178aea7156430c9150ae4b045cb9257518c022412ba7c60126ed5d3647f9401123a0604a65574b85a20b5485f5749920e062cb995747a6de5d1679b965aad7f23fc10596bf1f215d0e1ba80e905aa0b0aba0c61522e15cfe6878f5e9e8303a4a2f51d581d2422e09793dea4070f6c9018e57215d4bae975908b085652f28f5d1eb23ea26bc48354c1a9823402b9ec37b06ea4282a51c4450e7d5ce65528f75245a48bc58b936f16ea343c46c88d70f6644bc4879619191a24348438ce519e632bc69c8f4f2ac2199c6189739121e243496088d911ae1ecc241868d0d6e1ab435c94a322a61114b2895b72e7a50dc8ea8849113e3d04b445739a10a4d3cb9c8a9118f6559cadf8abd120a59444539436ae7b24349718ee309fe461c41a92cf2ca252e41f885d322a54376486884f2e5e1a4c29784ff1d96430c8be9183259e17fc86e573ba59e4bfab9cc24104761c5c8588fbf20c95cde2ac92d4aca320c44199650ad0f5a1cb2b5735848208ec8b05733920e0dfc07890f0a7d3241c1bf93e8ae631804ac691caae5f1e348388780a91f523cb19536f9f0e4dbcaf24f138c323c4ab26c78d20e25932aa4c8ff016a5522b96c85123115caea8691069e57243c07482cb1e555b6e2b692ab2db54d1e2879346ae534f6cb9252dd91fa11dc30392dd2c1e4b3ab93c90d1c6e38ec28294b922d95c960888ee0a1bb153483b8e571cb6442486e57238aca1804b8f56e996ca2dbcb748904ae4345a44e69166a27723fc05a913aae3f472c4cd9170a5cb05d4972571d8c065c6e23b91caae332e6cac05717816e4652b8ac5b121a55a167ba8f7f154e5a145485027a3be269481356ad920e22fcb5656d1a7e65b4293cd2791eb140d681a8906ae27244c46d95cea22f445c488571191fa2a44acd570f98ca5772b63cc912d8d5c36ad6913312095c2648292972e115c2e8928c30ae1344ccad657078db24ef2b82c99d22e1595e67295e7192a4934a6896569f1f2dbca4851778ada45dab1fcb7b2c7e241a80ad0151f1d5c0e3a289b70e855c06a388fa720895bfe7e59434adfb495c6409251192e51aab7dd1030aca47eab3cd2992cf2488ab7ccca31e595bdea898c50adeb329479656f396de3ce2b78c14121114c563a99314addf4b64a118ee2a39310ac8e456eda6665a42b4ad24b2d295a4ea689692add7156498c9200add3489cb3f567d9c0e59f2b73c1411f895b96245848928b64b64322942aadc7156498c8580adc313ec8c956df912a50d27b9ce8b1f6d3e167c28f72adbb419cb6e56bd8d165af4adb56dda43e56bab6dc8db112a512ab6cc6ab18b55b1e6538ca329c25b1ab6bd4912c6554d655e953515755b564bc91609e1724142b086031e155b4e7ba8f88ada33144b67cc652bcd5b3664692a2ad97229c9c752ef957a4bbc55d5629992e4a94b145569acaa57a4ab4929d28ea56b2b64cf2d1ec15b1ea63931eac7f24145b291332c7d5b163d79560ad87325c65350dda1ba46fab60c141248d5afe0339456ad7b516c78b56bb8ea61d1a923c90703163eba7bcd29d2bd150f6680943d1a05595e6409656ac574cc49cf8cf92036341c92e962aaa5b362c6c6952ca8ef3894a3b523ba4763de2abfd57f1ef148f691d923c9efb55fc91e5015a02a3df27c2d0151f095776aee9246a9bb577464355e7abba321278dcf1b2bcd48be91795e6ab032edcac055e596965792aedd5db11f937be3808deea1074684841569dad3a244a7b8cf7112254aee88192baacbf597c484511ba2362422b07d60f11f9565eacb8912a65b4cb448854d79c6e535a6c4cd8929b947fe6cb91fead73440c0a356b7a4321f62b5ad50d02f15a16b428908ac431f34b104f31a43a3cc29fcc68527f15ace0888902aa0b541447f56b18ad61f3428992de9ea719a47a94f558cd23d527a8d21d1ea157466e495d0a1ff30ecb45d68b21fd5abe16f82e11f4d468e8d1890cac9722bc3a450bf91fe500485f891caacf2df49f29567176a2ec4ac0964aac53329c6519628ad5b144ca2153139d064c4aa21c9070892510a8eac90f106e143c8ea502ba11646fc8154f8b921a3394843946924ae33e47c556ab8376470ab18cca729c258c2b50d6a1298d495692a90feacaf329c64896569f17421c7c58d071a7258aab54cba72c655a9e2ac85fa9b7743c46dd918aabdb57b4b4456a597364a62b3fd67f2acd5a8e73990baad43328cb4fcc8d19215a267db92cf2d123b9a7c5d0132abd58e66469638a447488c7c552c7a58e23f2b4ec3671f2a5782b4dd2cf23bd5a6648385130ab647d2b23cca72c8d5a5e884874aa153110c3a555fb91fe429cafd90a8a3c3) (q (ReplayFast.packedGroup 6 0x24346729087114e1424846943729ae213c4268d0f0226042c786972518622e9c58b8eeb27ea48bc5b992391efa32bc37796df0dde5cd4143890d120a142490c8f4f114e423478681130516243ca1b8833109218043d984832e4e5cd4145890f050e243490c8f4f120a229ca1b86ef2c324b3cab68de512f6142484697252c3a241c0a092dd195e213c6188113174e2d94919810b162e4fd49178b7324723df4687908719ca33cc8978c8d11b634e4b2880692a5a31ec9c88a911efe4dbcab39067165a3e22b28c90f121a1bbcb0c8f4f114e50dc284908d109a2364b2888db259e1ecc41988492e72185c9f88fbd22121b7c8df5727a20a5c9c3bf56df91fe2a9c7ba936f16de2e2c893966327e65b7c0a080692236243448285091e1a044c300855925a248044ce85892e6d446e88d88a7210e180446c899d11b634e47c988fd0f224baa88dd11b1a723e4c47e8f8d08ee58fab6fc6ef195e243448285091e9e229c846884f1862243ca1b88331a1e2124426908719ca33cc8978601120e52442ac96051e525b7caa296331f8234e4ae48c7b0e4e56dc842563fa4063eda88dc5652abd3e4e7ba936f272e54b463d93912ace2a44adf57278c2e18747dd57359e1a5cd448286012e4e06d44b481ab036231ec7c9911b2c7e440c2ac85610ac63a5448285630ac223743d984832b6e3c5274ac1171d2a5934284890711fe062c48288a702223b84a388fdf00d242eca658fe91f4e5bc4073834121e1593648388ff031606c40d589690dde5934b92563f8dde0e5446e8393120a180497293772e3e472c7918489022e58fc8a097251fbe48043f984fd2c9958fe5b288dd072a2414b8e8a911efe48b49178b730c025c7c55388ff272e43d4ba38b6f1716449c9199239174e598c91d811723961224a2991350dde32bc8978c8d120e2deca4891332c662cb408595132ba62c5c920963f207a30ec92490e52bce325465394e11ec23aa43f984fd0a6a339c7718b4128d254fcb2a8c811922328ca638ce91a1e4972754c905072a2cb4300937722662374b8f88ff272e472c2448aa72e3a2a44a2992e50dde2e9c657912f191a2d9475492011de255b42c1953f2caa32046488ca3298e4cc49dc88dd0c023bb4a7d8ee10fc2343c6738ce9275a34e47f2834d06860d3c3eb91af1e56019477253b99dc645e46738ce91a1e497288dd727036206ac4b497350dde2374482911b277215642b08563241e1424088919f11fe045c0c594712c9a3b82907c9052e6a1bbcb93911b2772158c2b08559036206ac4b481b50c023d3c90785630ac223743d984832b6e3c52907c8ff031600d4377839511ba241408581112e4a51c47ef964d00d2229ca65945721763e9c3de8fe901ce3ebcb784f9391ba23f423b87af1f253c5e2448f169d2b23fc0409724a2f32134424968ca33f24142b185610f66120cadb8f14a77306c40d58969072a23741c989050c024b949bb971f23963c8c244811722824ee428484fd2c9a044477053b9822e3c8c0d881ab24023f7c8a18ee0ac9b23fc01a954907220e4c03481412996515c05c80bb1f4e59349dc80e7233e5bc27efc8ff00d20504a658fa702ce3f7a8a0c8ff006a2414300832125a2450c90e85091dc201a4a6580b901763e9c0739140a2375c9c0da8c7b226a5cd43778395174e32bc46e912f191a2d9491989050c02241c5bd91330ab25a1488d92372e3a514c8e5922d165a23fc5538a91091248bc59a939716e65d1cae98b892dd258fc9ad95812c6648eca898c3b2482439481e95e72492325465394e11ec245e437796c4a2f330c487e96551902324465194c72662042c8bc850909fa339c7718ce91a1e497667d925d26ea4eb47af8d3920a622e4a1c87d5202a4dcc7874f73a40245fc7298f72ae4f5cd4377839511ba24143008f4f121a229cb93884d10923a544868f4f2e6a5c9c4278c31072a2e9c5b2923327622c5c9fa922f16e648e47be9135120a142442688492d1a483c5538f7526de4f94b3193f32482241c47f818b16fa21440888d0f114e1bbc657839111ba0e4c8978c8d272e4abc88185650ac2158c69c96871dde516cbac5687ae4a51c403495492a5a532c63d9391017202ec81e8a91277246bcadf83412dd243c4b19811d18722cb459f90e524aa5a1a957c90516ca0e5489a890d0a122134424968d241e23fc9cb884f18622e9c91993f5245e2dcc91c8f7d154e3dd49b793e52cc64fcc9208907031621444538ce5195e0e4446e8393225e3234300832125ca5c74a2991cb240243acaa48a911fd256fcb74963318724394aee924929a24abc2448eef28b638bc4868d0f1e9e378c0d4954318f637bc96c95e71a7250dca7d8c95101e58c2957d72500d20504b7894cb06824abc878918f1f4e3e4408e816b1bf65d5a74ac8fd085e3e343c884771f8e1d447bd8f931d2a3f029dcc907012602449dc909102ca3f7abacd5b71e855d5e77e9400a41f1bbc46e86010f66120c956971f1e2a1584adb568d8dde241430085591e524ddc900861b0b0e16cc2c291091f821d12b93c905121a142445386ef07220e4c300832122da42344e4890f276245fcb938e5322fa3edc90d968d1d9e23f42ac8907222a0b5c9cc95d7085a4c54018821d026e4654907878d019a033c9dc57558f66120c89f573586425cd44b49188a33f) (ReplayFast.packedGroup 6 0x1bbc8978c8d16ca48cc46e88db12263824145890f120a0a1c48688a72a76042c58b93f5245e2dcc91c9135186214247d5935516fa241c67292191a1e34e4657973911fe2a94b0c92ad1eea4dbc9f28b6f247a2e149e2830d2226044cb358ba71736598cb1993f31872490487295dd24925344b4894e1194e2cb464a8f8929ba595487e95ad243e419c8add3672ada3b9a9e2c90d120a229c284908d278a456a6f2c6010a1245fa854c8bf1f6e42a4b444f29885a16029aac6ef11b6244c7048287121a0a2c48788d911ae4d5442489a11e1a241430085592e0a3ca490091090b6616147e08fd8a6ab236c4898e09050e243490c810b120a180428488a71e2e4d5484693c58c8a4b8a704c1e31c1223741908305231138260f18e09278a339448686ef225e323468788db1a72244c46c88d7195e23741908f0d2a8a3aac9ed8ba70216044458b8f9527ea31ec9179231120a2d943008509114e3794a9d8b731ca6192c61892392dd651d489a8f7d16fa2e245cf966327e6490481e924929a2518c4828601289210bc2b190eaa8c723f45488f7f26de2dbc5c28b9b2c6630e487295e7192a329ca7094691e3233a4a638ca319223204b2a87af21fa518c482890d0a12180472996eb120e229ca9d8c31210e1bbc8978c8d1a72586495695b31dce4b6459693672c7e5934881906519e5518ead6921f2e5f2a9c47f8b170dde5cbc9cb95bf20ce2a449b3879128c54196486891306fe47f485595b3102e20648324e0983c6243c9e2890d0dde236c48988dd06423c34aa291891d564f6caae81111f2a2414300850922fa486c7048e53121a2414453855921bd3826483837f222a550c0788e091bd206fcb948eeb1b6236dc6d68fa9289246448fe818d02fe23f46ef8e151c2e2474a80837106e6498493582e72d6a09849e691aca78b078c9e2890d11ba0c84786954502163aa474a88fd120a14246f2842f278619149b04e959d523a545538f75245a48bc91888dd0642042c58b936f16ea48e47558ba72a8a3c3448693c5210e23fc672912f191a343c46d8d39122632bcb9c890516ca14244538de52a762dbc729917d22fe192c6188b8b224e486cb7594751efa598c4838b7d27e63624af08b8519e62e6cb1995c918f608fc12187190e524fdcb7890eb2176087cb9496fb1d164cac7df96891cd2549a754c60112094f160f1973911ba243c46d891306423624483955d23125514786890d278a241428488a70ab2394c86fcf731d665bac76790deae5f2c5c5538f75165a3e229aac90d120a581428488a7085a430c86eceaf29714f1630089049d2b1bbc46d891311ba0c840f195451d2a042c4879619278a3efcb9c88dd11b624343d986ef03c63a5448790dd210e5864679832102163aac5d391892a8a3c348978c8d1a1e34e44ce88d911ae32bc6fd93552e5e30c475485d52a7e4b64ab28b2d2c9a31ec4828de527fa1c8c8a0553f82162434ad98e530a122412754c8d711b226743d988dd06421bbc0f1810b1d2a243cb0c973926aa5cbc6188dfb121a421c6798eab174e5514786912f191a343c46d8d39195e3aa496c953f0c022412a9fd1510c322cb4b268c7b120a43ac3948de49d53237419086ef03c6042c74a890f2c32243486e95451e1a56cc754860112093aa6729850912094f16786890d23f6241488186010a123794b1f8e53278945067209084ac9b2c5c9fa922f166a596c5ba93e5246248e491e8ce5121a559c8338f89120a3dfc28493c3152143764538904ae5f2434377878d0c9a5cbc84287cd21b94d56775844526aa5ca274ac8dd03c6236c48997391b12241cb0e89049d2f2af426e8abaa2b723fc48689050c0214248ad5449920a3c2c28488a7278651249c85361ab1a43aa832d06526c21d34282917f0a863a5aaa2c30d231158267db96091dcd456e8be8905121a229c861908d1d5e1914a5c8441260610b42ed85e92b1a42ec71e8e7322b558fe482850322fe3a2c9004f8d8a065baaaebce532bad36266c496e72e493e4e28994faa04710bc87555b3921a4b3c8c295b320455cde9e18ee2ae73078cb9c4fe19226159446d8fe0aa772434427953aa237244c2b2972191325c828aad157133645527fcc90d109e13fc3e98ff8ae733c34b9c55078316241aa76c9130ada53b2b9ac90f01e2517ab93d3ef25995ce6b9c97272e6a23f448986f3229550260978ee4ae735cd446d89129f5b062c7d65727ae6a244c3799727116a5ce4a7789049bf74d9cab69518ae73236c4895727ae6a244c37988db2e4e4864a758904ae4f5c9cb9c88ff2e6a244c46d890f0de60c846fd89050aca2264a7794092416378ca83890d1e563e9c88c88ff006a543c82480692e49541e48988db29d61594a8387d328b64462b9cd7351226236c48783212e720a044b4890512264f9cb9157398f665cd448988db09063c5448786f30642243448286010aca4ab4a75972325964aac9f38e4127f955ceaa992aaa79b4f340679572a9df244c2b294eeaca304ac48e52dd8cd2482a6f8d1090e8937ee6fd8df1121e03c48cc5727ae6a244c48388b90ada5c4c48256dfad06458ab9ac1e32e6954dea9b9562a76f05849db54d78f7256dc78a570582265c1496a4de5921a5cb445385092a715cd65b29233120a18047a78c8d225e5cd490c8de505160a1c4bd890f19e6))))) (q (q (q (ReplayFast.packedGroup 6 0x3ebea6b88ff1fbe24142ac89070316158430080350222045cb418f952dbe5ce4b3583052226085c10e8f0d0216044c88182871c120c84a85945b2a923bbc772972526f6039c6d885090c8a43c4a2b83410f7a5cb47d754d79fbe382424189050ac2158ca6b5683adbe5ce4b3583051fbe440c1438e092d063f7c7048905090615842b194d6ad0724142ac85610ac65a0c1b192eb2d1a5d62b41c9050ab2241c2b185610aca0c1488182871fe245841be83912d1a5d62975c559120e0e4c1be96fa9fbf38247ef8e09120a4baca8591189fbf3b3c47e52eb864259ac182828725d63f7c19b91889fbf3f7cb418e0911fe5b14b9c966b060a444c10b8f0d120a1804143937b1f4e084481c56c5a5d61bf4b6252eb920a1804b3582871c120c841828f0d25d64b948c452ebadbe5ce4b3583052226086410b8321050e3c3497589050c025a0c47f80351fbe5c14791911f0432087410b830511fe00d4143832104e2082c8e1972524364dec922812b2346465a88fcf3b01723e9c9bd9245072646228d1cdd31ba2468a90dc8ff1f4e3b9403294caa907520c8de56df8dde5b1299dd33b2dbd447628196e2ad0738242419119120940e647f803520725a0c79d4fdf9e1a3f7c1ca89051c125c7447e8601114e1424b35973902160bd488e87e10fca45f4377921b223e418437796c4a0c307fc1328f7320c14c568fa8ea7263144767ef82f5021638244828601072a5c7c47f80352e3a23f49bb8f2323964b941c985092cd60a1cb9c911d25d6444c10c931522f2241caa48f9101ce4f7c6ea812b1bba491415653158dde229c28486011ca645f48bf921b223e07fc13293150c8a192ca2d94fb1d023ee47735315914e200c98a90610e9e52e288ec6ef2d893f7eb35828706420c148c4571b8c0e5c6a767c4772599557eb58890ea47b37a4b92566b921a2414b3589130aca382488c8fe10fa21f4ca2d566b9e1a24144868e092cd6159491e828b2abe243a91ec905121a1804b35940f085e23f428485652402229caab923d1c125ce41908ecf061a213cb96911326120d3c9729377022e044410b94531e461be495594390b0e241c7ef95491dc23e4488e8ddf27d53b3e482966b0aca3b3ca31566ba47a243448288a70a121804b9c966b24320a2c14a890f2a76439418697251e121564aed88ff120e01a40c5803522260844a2b55db91fa10bc3c884772176576c8e891471ce60f5c96794489e1348f4b358905121a229c145890f2a76439408982952e4a3bac424884d061a14243008e092e72480488c97052e3a514ca858f2311fa444c10b8f0925a23f7a784ce91120e1614b5885870c363b8c78493390f564424332874aa1cb486491e88ff006a243448288a70a121804704908d0c8a43942ac85612b1a241c774818b212e01a4a2d810b22fa4f0c7209354a1cb243448288a724321424145890f0c024c0c0859566a6ab23f49aa9456acd734e491e8905121a3824b9c83212cd60c34427972d21ca0e4c1c891030ab215842b1968d2eb159ae69c966b247a23fc48689050a1218047048ecf220615642b193b122fa595c96c848b1c821ebc78a5657920e0c844878fe301e207049239724a117039c8454ecf921a241445385090c020c8498193b11ca658fc773864b22da272448288a7260652e475a8eceacd748f4482890d1c125ce41909463061a213cb9683930722439488185590ac2158cbac968d91fe241c0c5950b08ee516c47e8eef25d6444caa4972504323e4403480e721e20ddcba650e5921a213c6188b65246648f45538f75245a48bc5b9923926122e9c7be913506424ec458b936f16de2e2c893966327e64904b96830d1a1e212442688ff120a14243008e092e72480497293772e3a514c79188fd15224e5c88995bf2dd258cc61c90e52bba085c6578ba7226a2434482850916ca33947048c8d2d1a44bc4838b7d1fbe4924b35921f2e4a5344ad68eef21fa5954a6e9657192a31ec653948129c2243c6798f8aa8c71bbc4868905114e14243008e09211a430c757864528c61584ac6945b276224148be917f2972390476193d1085a3c543bd90bb0f621eac3c79066a8c7243448288a70a123abc861860126064ec4a5c50678b7a247ab53c6192d4d48f678686ef0906382448292ad247a1584a6b55679ca656caaebc90d2bae430a91ec9050c023824984971eae5f243432595a2ab373a048eb54bda14e52f2785d03d24915726377914aa5d70c0410d9112a6ab1ef478a536d9b16363cb94574b921e5d2c9b654378e4a1c8ca1b4f03917a3c0a704c1e311b6244c7048287121a0a2c4879219133a236446b89050c02229c9aa88fd0f2210bc96392eb21d60f5ca24d5f5286d4f1621390eaa6ab4d545be8b6511ba236c4898e090516243c4828287121a229ca9d810b162e4fd49178b73171248cc91c8c310a123eac483908719ca33cc90c8d0f1a7232bcb9c8c8d225e4f1408b9397212e3bac0a080692a5a31eca24830d2226044cb358ba7173e3df4b3193f32b9258cc5cd8b8516de4dbc7ba8f7f154e2a4478595b7269d512663d86ef225e32345be8b65162e4fd49178b73171248cc91c8905121a229ca9d8c310a1218048438ce51a1e236c69c88dd2186423432292e31ca652e4a2494752c324c0c5488b9f154e566cb97959321ea48f4af29566a78b) (ReplayFast.packedGroup 6 0x5104a38860128423f94a374e21920e240c7108e231c3e060485f93df0f7a3c1c98a546fae4a240a852c1af26d637d412b8e01233a22d484f54bb8f5e1d12750d6f1236e479c7708df91dca008ca8455d584164652b05c33b069a437ca74906d1ba2582c6e48dc128c9582e7208901072a24244828701069a0cec1a794a52c1652941ca834f068639044808905120624242b28701069a0cec0308265236e36f4a9692f32baa22e4750560b91fa11dcb058fe92cae24340da94bb2a41582e481890908ee506c2b293eb111e225c48691111e9952ee9538f4ca043062caa455d591fa01846cc94412ba93c46482830d060a3c444868f4f21da37667f491e6a0db390448083951212241447f94a51e1a5c8a6e8ce4112020e5448489050c0215941a1834f294a37446eb906d068625ec6e88dd9072a39044808905069e52946eb890328be437ca1289032e4a3bac4848f930aca514c3d790212b6e3fcca4494baa0db23fc24192ed20da582aa24c90d036a4deaa5dd52d11f9575647e8fa704ca51c4a6f8ee09d4309743d7890908ee3fec3a287491d42111c8354dd59ba237549ef51e58f663f6aa74d4e9072a24248f29553202553a68f294e8a86350c448251e58cc21c04a52868b23ca1c8c7fb5121a0ce2422a74ce4112020e54a5294e925da1c0448491212396180448251218ba23d34393872522dd53a686f8e4112020d0c1a7839512120e4423b84830912516c47e88ff25c63bb48c98f07120a180444c94e926ee3e742ca8ee1120e50946eb857721a23d447f48163203205ecb5a88fd04ca009489050df9c8224041ca8909294a3bbc86f95d5072a24242b28904abab4bb424492e322e2180448250df9e46390448090df0352363c7778d8d0e020d341a1834f072a24244bd94a520ce23f4aea94bb294a25ec1ca8909069e0d0c19d834d0e02437caea8f2303525124a52897b072a24241a7834306761c0486f95d520ce23f479181a91b1e3bbc6c6848328b617642ef88ff2326223c7838595120e43c403396df116a240ca2f82651f660c1414f90a4a893240c0f28f4d254e1e34182906711fa5124447946f053e4192a5dc90d2976122c241848928b617642ef88ff26823fe44478f070b2a43c4a12890704ca3ecc7f980671bae470c8518669061a402438c908ca97724244808f4d0f0e1c9ca5d94371d7e51244478ed91d8e55548b75191acae2412832d44b116a5cd4483546fa85a01841288dc927d5575644c8904a1bf437caea81ad121a225c48255d59206437c43c8eef0e023904480834d06760d0c1a78395121225eca5295d521be21e44398eef0e023904480834d06760d0c1a78395121225ec23b848928b623f497191931e0e09948f38fe927464ddc8f78f230b0643c47f987af0e7e19a43339460abab4bb47a692a723ce54847f493a323964b8c8ae8ff31fd23c8c43c88732baa47bc48685851cd2241cb9990c5121e416ca37957d2bb1437e7208901072a24249d189031c8224040d48eef0e020d3419d8343069e0e54484897b294a437c9b59065111e4644244945b25c6464c9bb8f070b2a3c8c8c590f1120e3fcc45a954f28be19a4ae890091de21d7cab890d0a323242483991cb0a62464488691e6a1bf06a448488fd08ee437c8c891e7254e3d328c8cfe922dd437e48488fd08ee5122832c5651209593684d86c09feb3f2c7718ff52421419e37c914aa7a33704a3151d380c2474a99ac06526693e2e44b92ab111d595e2b2860121d93e767ce952ca6ab3e748d74e41a762240a968d5212149504e44b8701282551262b8856f21dd451e78391f49d134c0c7448ee69fbf3f7c48951d18efe576e38b87489e13236c48994a511b657828ffd5c123fd46e601583d9280d519648594652371518e4858dc928ca518aba3d22d12062cb459a9746a1cb2dbc9f28b8b26b554ee6dc8dbd2371580e482860d2c053f1e47e842f0f223f1aa31cdc91b8246e27dcc12f120545e6a86910302da472a970cee31d4a4b82b3fc1b504a144067bf922d166a596c5b891012cfe2412830cd0727573d7c9d551a38ac64572922ca912d1559e69109678a4ab2df492a511f8f7611043a5567191fe01a4b3855f7abee16aab62c8ff154e4e5c7c153aba4564eac91488dd1f095a3621f915ca5af198c96b5629abce492cb144faf967e2d0448193712811535e7f984b922c5374e6ef8dd323194f4e47f8035207241049e94f2b922622d4abb520b8f7a44fab41c8ff21324c6c017818101823ceaae7cf4d0f0653ae345945aac5733d4b15890eacd7120cb534e0983c638227efc37f1fe138267048fdf12262414b3592190de653aab35cfdf12262414704966b0de6446ab35cfdf122624142b28e092cd64462b9cc1bf233959aeb35847711f959aea85890f1fbe244c48285650c0259ac70497390642573ca85890f120a3f7c489966b1c120c84b41890701e21bcca77934d24163caca4381c129ae3f7ca3d8912a9af23fc01a8fa7209201a4b9255cf860a3c348898217090623fcae795111e563e9c81c820b24155a0e7ef8913120a226470494ed1fbe1bcc4894fdf9fbe23f423b87911c121bbc7a64fdf9fbe440cb3582871c125ce4b6f83052226087410b968329ae23fc48285590aca15842b1890703165d64a85945b1f5e55247778337066a3b94b9280e71f51)) (q (ReplayFast.packedGroup 6 0x4fac45a90f128be51846ef80670cd237dc77290091de24c4c7db5355a94a0e54a10890b1c82240419d93552321582e2b8856f28b643ba8c8ce4112020e544849191072a2424a10890b1c822404b05833b1e3e52941ca89092842242c83388fd022e0d341a790bd02223b84a3893349e3f3c7c90e89050c0250c285ecf4f294a0e544849421121625ec7208901022e582c7ea8701069a0d0ca208ee11dd642f47fa906711fa51144824ff5920a1804a29916f09fa3fd285ec9091216419c47e8f4f217a2424485906711fa24340d88f41004e3d3c8d59445120946ae47e80b71de251c4485908f254e46aca868e871f6d42f685e944512093f56a52839512125084485897b1c82240483388fd022e1c0419d83431faa3fa46e194412cae3f547f494a5072a50844858e4112020cec9aa5657ac163b8477589052cae18047f2945311322434743921d09fa3c7c7a78df9238e3fd43b48767285e3d029aaceef1212241483985650c02516c27e94309fab52941ca89092842242c720890120ce23f4380834d06760d3c7ea935520e6045ca208ee0a0e73bbc48489050aca1804a29889920e63b8c213955721d6487496ec90d03563c7a9aac08126a9582e1ca89090aca24127eac39512123f542b289049fab50844858fd5113224127eac34f069a1c04a10890b12f6390448083951212543c9aa84890916529408b83432882504448787af1dc23f54b0597489fab3fcc7ea8755121e1d14804831d25b952eeabc91c2a6ab46bc9aa8ff30eaa52eab05d60b2af33bbc0d58de328b62434abc87d325bd582e7708fb3238619a43aa905ca8433904480834d06760e54484839312f6508443b88812c16122c23b950f090612247e588fd2556243c1329575121a56c4a249359036a0c14b3f91e72b12371c1298dbd1c12418c94994411e99582ea10888110ee3904480834d06760e54484960b022e0994a20957523da5104b058265022e508443d8701069a0cec4bd94a528363bac7708fb30352470c8f386690f5e4742a0dd41b28824484b05826528420cec1a1897b1f3a541ca1088811c8224041ca94a528a62412a83cfcb2556243c4869449036a0c14a83958903ca009ca8451ed84a206a47708eeb23d93d3613a90191ea155d67f493a31d424874a0795b0a837582c132942111023904480834d06760e54a52941b2aea506cb058061022e508443d88810e020d341a1834f12f652947a6871723da36f4a969427288248243d787d31dc21d248ae890caaeb54840da890d2556514c482515d8cd24ada8f6c26528420d3419d8395121259fc48695532555506eb05806104ca045c7208901294a5084440941b0e020d3419d8343069e38ac8f68f4d0e4e45747f994272cfe24343e4890f2a8e5cca8f6ceeb069a0ceca9081a928823b82a13cdc92a8e4bcab05cf9d11f9541e182942d040e36843e48dfd1e813e76a528395284222047678908a2431c04a5291210f5e44fa890c905072a2424890834d08ee23f402e96f1120e15b41a7950f1e6a3fcc7ce933509163bac3808e4112020cec1a18391072625eca529507294a0e54484834f224211dc47e8f9d069a0174b7887011dd6543c79a8ff3266a3904480834312f64874b058877243a241c2b68601284e4342a83d5070916241c2b68f8b121a3fcc7e591ed0f7a1cfcaba86692a9647d28f6c48b1f96243c18e89070ada3e2c4868ff308ee23f4241950f23da243c05d80a5016e5d2c9f651eda84e47b48fa8f231e0e3ceca43802f1e81541ea83944d09fa15cc77191f51e0e1ebc7ed873f0cd25182a13c48b1f9615b47c5890d0f5e55d6487873f1d4e19a498c9575210144863808395121244843d79560a2431c041ca8909294a4484a52839512120cec1a68e4112021c04a139429110221dc7508dd11be9448647e84770f2e3d326fac90d2e4a06b413291e69ba324243e987d128b61ebc89f54278f5e4874380833b294a44fca1395b09e83243c77290991e81509e1ca89091c82240427f945b0cc2509aa2ad4552089508672089012a0e0cec90e95b10a122412a83ce4112020e5448495070c022412a83c395121250a447f8e4112025294380944721f61a348098f0d2e3d45364848483227e12f497654298e023904480834f072a2424a52942910e621f4750914d2a0d4fae483818b27d5541e4848903289a541c9f54ea19fd24e8c8b7514d869e453447e94291f3a21f443982651c8224041a6833b072a24241c9897b294a241430090d12b8216d4a2089071f66059c0b581631d42555ca1082511ba23bbc8e192e31bea44848e54dd191fa0994a388ee11ba23694a6f542191fa06a40d794711dca3e9ca104dd19f6623f413294711dc2537c01280bb1f4e42840d78208a8530cecb0595b10e020e5448494a5120a1594a144ea191fa09948f381a91d4144869ac8ee4a29b0e544848477294a3904480914d224215c48775121872a390448089090c0e40c4a52897b2242582c380834d06763744ad887990f164a9c4828f1121da442c7f4888f21a244448f38ed91d923a447a7891f10924232b05d4a5072a2424b0588fd1c82240448285651e1a5c6a6e8c4771e99582ea5283951c82240448489050aca582c786971aac17582c6e8897b06860cec1a68e4112021c04a748905072a24242b2906d05ee42947728fa721be) (q (ReplayFast.packedGroup 6 0x243492f8305121a0c240fb81f503e6044c48481111de63b9c6cc8901235a371c6e48dbd04b2381c12e8e0b22ca411432f87bd04e2386c8c690e12bda417445f822d0e021c14a93822f23f6548487c8905220636cc85596b90a1218046ff51ad860a243441a8901270e044c4848111022e3c346cc91ad121a20d408989090222045c4808f0d1de6181c9068f95120a142471f93c32792581448690ab1f323abc3e5958cac0b5484af09605120d483648689130f92483448251ad91fa3e9c03091ad23525434a069179060a24347ca825123662414855864b216d45e648988db0f9252cc8bc94c52699497e92f8d991b8e36f412c8e071c1645941388e1b23364384856822d24ca0bba92fd25f1fe601940338db9120e4f547ca94e5236619a47db86ef2011497e0898909023a047c09081171b323ee4707925f1b7e3e9c6e280bf11fa11dc30396db23663f1c482525fa2ca380c6cc821121c208b4117925f1ec609d4a7390ad1c3a4a4aa73d4e728bd4f5648988db0e0253b44e593d49bff163486850b78a12558ab2ec911021624045968b3f16823ee49b38f75245a48bc9188b1726de2dd491c8f911f5e597485b8c451dee06bc6ff8df31a02449c488810b120255b49b38faf1dee3b9c6f981af167e2d047dc965d04ca045c8bb90811f2a5394b78890500ba241c12891b3215643a42ac932ea2ef244408589012ada4d9c7d78ef71dce244c8bb891102162404ab693671f5e3bdc77389131cda40fa8bbc90d060a4afc1409177121d449e47e8a8f21ce574c89388fd1222044c8098908a24f2dc45c591271222316c08b90811222042c480956d26ce3b9c7ca94e5265e23f423b931b19ca243464e891102162404687890516ca5ba4306947508521424ac0923b24863fb473693e1186234e44838b7d27e65b9c90f8c5119e64a646328c392bba3134b2a92a102262442950cba72b5a4a749508c832c5231f47e388a72d45525e48290ab066642ec2e3918ea1030444488531b92220c1414392be9cdb24142b289050a12180473654e5a9ca3b82b78c05d2de1404e48988db08ee2444aa98f450d16404c966503f9222044c484506791b6419a8bbc7af116a199c380934aa69b244c9a688950de645da9a6c913236646ec38590ab22ef45dc48390f1269a40fa8bbc913116e45daa07cfe9281d5b6e78681110226047c08e8f951212244c303847711b652cc96691032169483628488972309569e18295a6a7cf46249f391c391ba242273cc1bf2a85513664b924f29a2495c87b901524523d7c883cd0719f251a4a7094bbad3e32a29e2d3c512094e1e4289386a66b42ac44b95e0aabf0a1c145955f121950863ad8763123d50ae321942aa80737cca0157399f4e44dcb9c4e419c8224041ca94a51212508447f89051e1a5c8a839c2b3234d51068978c7ca843508448155479f6e1d227eac1a52a5d4d568809632a84352941ca89092842242c720890120ce23f41a6833b022e4d547f48fd52a8e241ca2096f120e63b82abcc7af20b9551ea10890b0e0252947208901072a24247ea95531e861a2c484856d2a8e14bcb9889049fab52941ca89092842242c4bd8e411202419c47e8117069a0d0c1a7950f1faa15b4abc9335297619a488354bba20e199c487946101de52ea883d3551fd252941ca89092842242c720890120ce543c47e9579016a441ca868fd50ada1c043d788b920ba548c38d8715289a573c73c852f26ee16148685579872a24247ea856d0912543c24593551fd25294a10890b12f63904480906711fa045c380834d06860d3c1c88393288255e48e18f23241a19a43d788b92db64174a91890d0e361c547f996ff2b9e46bc487852f1dc206f49bb8f412a1a4c6a906d4a512f60e541c98391069e0d0c1a687012842242c9aa8fd5288255e48e181811e4624242b684892a1e122c7f49067022e5b6c486920d11fa39044808343072a24241c8839312f6199c330890f21024b8ca4b972b26ed4c6e05b9106a38724242b684890906543c2458fe920ce23f48e186690cce22e4b6d890f28c2420448682c901d242647d38ef1004e00bc8d4904504c23fcc98d81311c4224128e1c4892a1e122c83388fd022e483424484832a1e122c7f481170f5e22e4b6d87490e7e243438d8ff32dfe46bc4878ee1037a3d0405b802f20894836b6d890d11721ebc7f487490e7e1c6c38a8ff32dfe3fdc8d7890f0d1e4832a5dcee11f6652eaabcc39512123f542b6848926aa3fa4a529421121625ec720890120ce23f408b834d06865bc47708fb31dde55e497191c30cd20e544848fd50ada1224a87848b26aa3fa4a529421121625ec833833b2dbe1ebc45c96db2a4624349bd859b060a4ddc8d3950d2c293f561ca89090912122c9aa8fe91faa5294a10890b12f63904480906711fa045c380834d06760d0c1a783910726241cb78818b28823b84777960b28b65d44483818b1212240483388fd0912543c245945b1dda406444a92ab20b2223c78390c527d622d4878945f28c2375c48780670cd237dc89b8ee52012441c778874f21aa4f8c482501991fa241cb788fb3022e3b8490e89090906543c4808e09121a0c140d591a723864dec6fb8fa7220e54344828f512402038c80c91ff24ce05ec77296b5005e388c9499040aea35d4496e8895255641644478f07218a) (ReplayFast.packedGroup 6 0x241c30c844926ad509e3e687af0cce528c96c95b72bc5528e38194a2a70318649c0550992260dfc81b5507920a15948684f9d834e5aaab70c50f2dc144860948547120158a677190712c51464610b9190a2f745ec4d19186a3a31df44e2877aa837425c965d21912263cac46d8701259547b696791dcacf32d94b3c530ba61623fa831d421193d5626acf912b28e959fe8f4849723dd55d648092e32783213c28493c0ab2b1a6c34c917ca05f1e5cb6f87af2a9a242c8179594aaaf4f1cb1bd3672c6e3eba911c1311239570e6cf8204a2eb42ac1b39174a563099401492b0a98b5314ae1516b9f9645aaa7fc42529fd4a661ef917cadd356fc5b2921f1efe4dbcb7489052532488cb0994751dee3ebaa71d4e3120950be481810b1e1a24028e3c84f22d937e6482860127893f96646912f1922329c65194e1298e3d84b155137a26e0b4416a9400acaf389471395b70f5e1b02741c18b01e24f7a73fce7f1d05454e7428e8b0b014cf6af6933c9d9f044c76789089d073a0c8685093a126454c72c8ee69b871424932525f8e1a1c3c48492e324bd46ae075919aa88b5734b2a4ff59e56243a965d2cb121d50c66268e1dacaa387462d564fad0a593a6ebd6131bad42f634790fa9e3f52a4480506199f249648305191835e08129e5cb2d1e365d1c5ba95c727ca2dc49e5964ea627269c8c04ebb8d823aec36452dd822e240a711c395294a242424192ecad6b542c3bc51ff91fe1eec78953e391fe120c3dc9092a1ab544445a958eaa6f4e1ca9b4dd7a26651d44838ef12b3e3b929f5c4430ea61d2a8f2c449117e4792ba7c5592e9d587e48491032c3e5c7aaf8d3672be23eba80cc70122d5409e813890ead5f5abca00575182763e3e4828b651f1d582e771866127f5585688185651f8538868a78ef11e415cae7db865b0dde55e2955d2ab12255a8ea8888b9206d58a6a42942aa5433f2c79552aba556225c8ba51af80b601948d75013a1560d9ca76503faa224b4a8bbc90508524f82893ccf3100e33d28acc5db0bd245626f9c91306ce0a0c7ef545f87aa0fbc7b451739c12042c48050efa58a4f72b49cce5192e493ca5d9692a4a33204883cc97249e534492b910724a1539e48194e711b624240898910a9cf539c7138e2521dd54ce36086cd1ed2087ca99516b916a45ac4d691729c3b5954ab486dd18b1539e48889030916044c4844f638886405c3a54fc7acaa3204a2656dba98e5b36b668ca49b8b48643e48fcb121a55f483e56d592265b548584dbfa2125084a3253d5811a023c8f34db99f664c6a932c90125c645f2856c9111bfe4d367048900a3a723f47d391d31dc95316ad58fb4a16f04fc0a09148a2f3472c4818f0d021a2402a88d5111182243aa86ce391c6e4e5ca9a88feac0b0f7c30384a6a79339d47359154ab6b078cada4f1b9e362cfc91793f516322c5c4af8b409c7f244c48488db0735483648588fd04ca1e8a7abc8fd00563d5aa4bc33d292d559eab38900a5c341c49705679acf22412880d72512055afe10696bea407480c48056e58dde5b92911cf6f2445570eae188fc9edf3dbc88053559ede4d52b1fd63f12015ca6b948910add75bac482540fa746503a810d02111fd4b5e3e592d6a8571f2ca15536da6da2442b91d7231211422e84589029e273c4c47f571dae3a24226ffc10b12215b9eb738912a393472448556b9a22e216a81bc913206e47ea8bac91322ea271c8b34f1d9e3a2422b78c2372de1535e79194d6a2ab455447f54b3a9662422972c8dd25c95c7eb8f8908a55b1bd49564f219e4232728b5d16b122536566ca8d911f5d4b166cd8d971f5d37b6791861921e14c36387930c9bcf379c6f691f6a743243467393a0a82b062ca0a92c4a1f3400c83f8fcead1b1084b4655ed922225648c450dba20642ac43c91609f7f3efc86d50e1860a36828b2cf2d194632948978c7d2545382e482958d266a45bab98d73112114de645f93789c0f3bd48a751ada4c6038a751c8b50e9155f6347957d257d568e34795bca42f24248ccd2e32e614676487919d12aa4662a31cdc91b7a46326e3cf4f23cd3c8664f94b71e41429e47f90a71dce11048ab540d821624029b8c9010c0e53648be5533ab560802aecc90d1fd2018484c95d8aa6354c4a9991989f57069ca974f2f9dca4acc09b8f2ea70b06a49c24e799cf2243ab80c4830f723c5278ed10513563c72707c957232d5976553965d167e24445a08fb9022e044c090811f1212383c90c9701121e3eac0328067212e241c489856d1e553eae488810b12022cfc5a08fb9154e5974090811f023a045c0888e0f2e02243c90c811312123c34ab693671de63b9c7d589110216240459f8b411f722a9cb2e8121023e04440898f0d1b324dc447e8fa7208a5034a388eef24be24127d5c91326363e5484b95a1121a016c48285090c023eac6e3805b121e48641998fbf068e518ca3291af216a09742ac92170cbe534c2c995269b8f371c855833d2b4643c48d78ea30ab2485c86885870b0647726e3d0b128ca36cc6e39044a4bf242446d856528a65cc2b80c1111b320a2c14689132e4a01949b8970111f94dc6089890911b611dc96685651209383e48881131212045c0888b3f023a047c090810b120255b49b38aa72cba3bcc7738b4102663ee47079371257e07cc0fa8309060a)))) (q (q (ReplayFast.packedGroup 6 0x50a29dcc90f05164204b0e8f0d120e4ff4b7393b8a85323744ce942912225d1c7bf904d15221c143b7914d2c0a5b7c48556058f721a0c48995972de2243484b8509109e4cd4a9c96052c9d50a65528f752e8d58161ef93f90c060fc42579605285210a4212890b2b2e243442792d925b5453648389112c3a240a92fc90302262442826cf751efe2a9c548879720994e8e35386a522f95016a02890302262442a02d40515223dfcba3940515223dfc916922f16ea2e9caa0957f2cc62d9487255d3974e3dfc916922f2e8e5504abf96632ba64e8aa02c477267630c43d79404aeab5214baa50a58a124b3c32688a71005483e343942b8dfe50aa9dac6832769593e34b8fce9b8724043008dc2a55f4cec61892af1212159446d964f241e5d1c7ba90a5154e2a9492f914ca41f4abc48488db2c9e2e9c5968f1b2a8255fcb31920f27465a149e5890911b61594786971ca7972a44ae984832795574e596890311fe2a9c9cb95d2a46f2e9c5968f1b120e2dec91b96852afe5d1c9ad52af9222044c481564f965a3c6c7b29541174e55fcb31920f2c9e4e8aa4ec7092939540691c9500a33f598cabf5501aa0255fa9add35b2cc5483e5ba93e4a6774cec5968f1aa67748c45b28b7324723df45d389110226240a9cacf7524594e8e5ba8b712b8d49565538f752e8d36964838b7b22663692ac4d6131b2a55b4ac45541a4622dd491c535b96ea2e249ad4ecd91fe2a9c9cb90f4a46f2dec4839231246e48e48998b6716e54c4e98989009d47199c7514ed591ba4f6cb4e540d9c125032b86d6552bd24f74962968a9d8f3b1c8c45221a4425c32a08cc45189a52b29d0cabd09be2aea999cce72496534499993a0a6471e5c23b91d0aab7556c4804d879b0e11dc47e51a1a3424c8c841543f860a4deca1f54558d221a7c8424d879222361ca2a945b1dde5c944815289a41a4a243d45455922251546c388b52a16120c48188db050e3904abe8ff71dda236c38087af213e513c7f982871c8255f4953856f1c4e38aca0887131d6e3b547d9856f1c4e38aca088ecd0fae5504143866724aa4e8c48582871c82445c42a8857211a41b4af692bf123e37ac0d68901061a17fc9ca53a3a652042c480852f2e5223fc01a890b1bd64adc10a93a326754e568da8905272a41a2994ce4f265150d69a6890aa4ab15bc08c87d7268e042c480545591b65152846d7251205515648689050aca504a79dcf3b0f7a5152aa0d0ab2a824234485570dae1a4952a1cc9051202180428192011d1647a2b38c8ff006a59c26c3cd871216122c45a8eeb1f961bcc46d94391209361e775848b1f961c0424188ff2de201746c38d8b1f2a2414483943504ca3f329d6cfbb1f824212895d3c72cf644ac873512799e633d4893880d0d954ee67d992bea4bb2434a6a8501101246128a0ce4111ba446aa9fc11312054cae34787809d93236c7644d89920604dc9a853618226240a707c903064603c40c580351c1d4d46481818b26a13a563d990849d5300ac014917ca31f463c4895171a2e226748a856cd98fa4a94b664e4f9c9e1b02a2ecd011a062114a2e95f112023a369b18902a95b52b4b2a4e859d0a3a34861529d9fe23904145835cabd35954af495cd2539427688c8910aa87243c0e09542a30733d464a924f19525344a70931f28d2531c9908ca326ca453a989d31323055c4e44b96d49b3b042c4884d9f9b3e36749ef4f1999ca33a49cf88dd1e3141363dc904ca6034c0480194729fdb23f42148feca987242423b94c2a58f23f423b92c69fc3244c7f089cd2e254e4e9c9909ca79b5bc484b526b9c1242047ca890aa4c324047148e25109e0f649324dc1aa2222d481b54a1957a2aec9e394a12b05569648681b5060a0a04a418fe71f22569298ec30d060a0c2c48689010c1a4c72ab8ce3b2ae1433e482860d219d53be48986f329dd557648881e32ab9463e14595089e07215c30e88d91e054186a3490609b9354846e48331231d37266e48dc12365540687296629c2f4e1c7a353eda7da243a88fc753223d3856a52877ea21b4c0c9674ff1a16225ec7f8518b9fe64022aaace691eb93f0e95c8fc29d8f0c5c18c891ca68b2434aa295ed268a54e2703ce071e413afe48083d7215d418e8318c9ca86f38f4b2b544f8cce513a920c90f037e0b248ce523fa47e4904ae68c509ff31ee433195b70d813e267bf8f88a68311243dd84caa0cb07940f396a8acbf11dcb2f531588ee1ebca025645a7e6490c628903d2c8942feb5694849c3f2434324883522f53e3ea42974aad533c9cb5492b91f1d51be59a965aaea3598cac09751174d45ee8bd890ca92305140a094912d51437e76a8eb71d9a247a852cf751efe2a9c2368a90a0db445c99e4f2b8f923caaa3ec1e728f953a630d9338ae373a04746905aa11b22d4379888eaa7354e44864ec9a8b63d12885d33923dd43b63d786610e7d511687e94449e23196432093faa9bf1e44af54da597122e7aab4c83f1086247ab33cc45224a599aa22d4452ad137d6489813b2a113d2e4538f4aabe355b4af84dd1ab06595297ac1a925e950a63c88fdb885e129a9f6d2cf204d5cee30389052b1a1424212916e9cdb1f244828e6d112e5cea72dce5b215d545646d9514ae971e5caa65299a5322402727ce4f0d95552e22487b31d4d45763019176a6af) (ReplayFast.packedGroup 6 0x4b6488194531fa2383c48054a98f92244c8b98ff3286a1f344888fd10f960e54484945b2952166cba48902a953244ca5283952952440c2c889131fe65d2448154a9a5da383c4805435a7964b643e587cd0f92244c48883951212516ca528fd122e63fcc483943529521f244898911072a24249a68902a953242ca548f1f220654b447e907f12024ec44814f1fa94a24441ca92ed12064ec44804ea5a0e24c8aa54c911072a52942c789032952514c48254a9a76224029a6c91127624d3283fd07f121150d69e592d91dd21f244898911072a242448196b31dc224449d8948128694f2e8b993cb0f92244c4889173072a398c3e587cd1212516ca5294a923963f4448286011c1e24029e5c447120d52a68b98e630f961f343e4891312220e54484945b294a52a42e89178a95345cc73187cb0f9a1f244898911072a2424a2d94a525da52a448052db92223f448b987c912261f343e584b925b64f2c75292d91cc6388c78f53cba5b624248b9891106361f24489921912065a14b928eeb27964b627e8c819102e23fc7e894a325b13f4647f88190f9a20547e888ff25b61f246c587cb0f9a3a948b94fd18f723f42752c9131d4a24247f989112a7e242ca1d837f294a3ba4484948125722414ba38903135604640788ded1ef550ee22489069b1723fc8b989931b1620543e6881911fe3f44488943b25b624248b987c924324f2ca134d8b9b1e362c488972512054f2e48881e31dd2244448995ed1202240c93596e70892241a7e8ce252b6e3f42a13c8151dd24b6c48487c91226205c7708903284e5a16856948112154b6e7558902ac0b24044279604a8770c744815451a3f22414855850928a1438e9f7860721c5593e6e194a52a89448e75589089bcb3794480553f9222503448153a9acf24f92826cca320994b8648983951be94d269ca922f19ca31f45be8f751f0e487c9f28b852c66598cb7b8c392d9e313464a9655249e3204a6894bb19225384a348f19298e5b34651961b229e4d24ad65747a232240a8b9c9110f92244c40c88170f9a20543e5917311fe5d1ca5287b91d4a240ca279429290a56dc1f9877d254e0bec17a810b023224049709532ae8f45cc47f8819102e5d1c48587cb0f9a45cc47f8ea50f721f244898817102a4864a2794270e0a521477483f3275254fc48853a992123c4c48394811f855d1e3dd9522a29b241428487cb27865cec96c5173a2e624244888113120541fe97194c2a2e7205ca2786ef12161f34a1495b7290a1ebc40c890322e61f2ca2d907f0f92206c40a9219229a5d1c791818b27522412ba3c7cd2b6e5214481891102321f2ca2d810b12021bbc48587050f5e1f244898819102a48641c894a507260bec17a877d254e5d1c0858901109e0f646e18904ae8f54cc84d8e3d2e8e5c94a4081a9257a1b2c10382b5056e08941148ff1232e24141b08601123a04cc857514d9222463c48391eb120a15648a692d4ae8f241488c8559120e03c49234f15a94a3c528b9c9051036440c40b917323ea1ebc3e697472b6e4b64891890712061f2ca2d89110f92244cb278395294a50ec9d88900ac9f240c8818819102e205490c914cac0b0f646e15707ae0e4c628a6c9110216046488c89010ba6517c98c8eb10d961b347a38e3d27f95d1e40b9428a2e7240c881907f12221f244898817028204ec09f92dd120a4ae47d9942924324ec448089110f92244c40c88150f964b64a2994a52a8a370ca1b948122e6242aa14c703289d4ee63d787030ef14136a3494c71e3141fe488831d12053d96223944eac07241421788a72c05501634781e30f5e393a837c74d221241bc2a191b0a7ff56a4a4193feaa032e14b8c548f98625b3caf393dd189a4b14acf8c392c86523a92fc903122237fc58b925f1eea2a9ca80940512224abc4898f6511ba37fc4808b1724be3dd4552811724d6078c856890b267630c498d890d109e1424300936d2de23b8484b93352a863c34a9c86a322f95406b0e89069eeb3dd4af28b2d2da5497e6ff8b1727ea497c5d3967916ca48ca746cf872c863a3458b5233a46654028cfd2272cf248e49f2919ea68b4d144885739ae72243a739c5bd1ce639dc2e2891f20fe46fa87ad39521e9579e63395e6a9bb319ca6e55dd98ce577291fcc6529b9544ea89923ea6df544c62953f3a7e648fa8d5d3f318a556065ce9580ac672e74b194f1b9e362dd2918cf1b246148be9178b72acf348bc5ba5227a45e48c2adfd5bf244d487eadf921e9f0f56fc5b84f7f9efe3e1a916cf7f24593dd67ba8f86acbb597447f50a5909e4292ad2c1e32b493c467888ee29edf3dbcb3c5537aa6e2432b82c1192e093f0e7e18912a2d745ac4894ff99c5e3fe2b9dce252e75374e483890f1ba646aa950d2a112255d3eba789089b7336e4488560bab6e582a901d20311f9408e8118904a1db1bfc876565facbe2422795cf2b12253a0e7418902a8cf228ca33572b9c765caab0fc13b2c3d406680c8912aaff042c4815393a72623f27f8cff112255b863e696e0a9471ecca5152d78d024b5aaa0c10b122155c671995709ecb3d945968f1a9ecb3d9492f8ba72a822d945b75541aa822dd4abf95c72cc53d967b289030c025014488899d11ba4abc489933b18624dbc0858910a6df2c5c9b78f751efe41345538a910e0a0f7c9dc8911022e)) (q (ReplayFast.packedGroup 6 0x3ecab43c14d1fe15b4662d8c452da14d6e45090cea84f18646dd4ded9f6656f2ba3c90b036a0d9c8da54d58f9a5352a1dc7cd25bd54fe48581b506ce479a6c5d67b2cd93ca647f8067016a4112737c90b1cde3ca283fc9111c820a1cabe8778a76b1c049da4f1fa43e56b4618961b21de43ca871ce271c52438ab1dc287051658ec48656c9991a44bc6488ca719465b22b09d61b2b3e584cac355af9bae56ba816c90b18f644bc640902c9c1f3edc8c54e639cc633a29e5d1352d9d51aea3593aaaaab2e14b195061992a492c65394d129c24182ab1c37b06ea24727fad21905023fd27d6cfad120d564614392caa16f4f1c7d7574d89a6034447e51ab987246aa7edc6031fb545768ae8904a8473b8ca4286652845471e8e3890cad0b52943bc51f98bce17943bc4dcf92064b74a02555d9f1244e4ad68c452c36528487953b58f2e4ed2891d5ad2b125a2a763cc3b21f947ee37e86f923f5428648890a11d8d57b646e8778aab324142ac8911219e240c2c297049eb74a9c3c05713a1565c4a837c90b00ba46ea954c64325514cbe08c8902aa334e5c87a962d2cc65c645d38b8502122c5c7c34f71ae1e5734aee5529ada644e2a1ad5f12271579eb6795e72b9b57346264f1598f61c9463e504791fe01a401a8fa70102411aa8ac4832a2951fe486850911462134a9c4eb5a66a54e2756cb6516dd390e46d899d11ae236446e85af0b623b9c2ac89010c023a9c37f86ef0e0a1c0c9718e431216244448985b10b5e3b9c480873920d23ab475a87572672078c6c7917f1d7a240c98d890d230e45b490c90ab26124584a3291511b56160cb92947f23ad390e32d87409b1f4874284890d06ce56c26c6cebd26713f4632d8740abcb240442792989eff3dfcaf28b2d1f1158ae6728c95249e53444868cf5192252eca2694e11a02340c9b2962b2c9f4e74731563396ca2414ac2963322662df489c50b1a156225c85854378f5e4ca28efd51106fe477ab0bd63f26063b9c96796169cc7531c7108ca2a73f23fc55293cf1f0558b6b2d8f371ee94cc6998962d273d398689c8f37243d4ace9598ee5025e556ab5dc4412d7539ae672904ca2e72414755c9031d56244448191731cd6398473187c9122648649d88901286e529488c4eab9d562422a1bc9111cba398c77589132e4a111c483837f28a237e411a890a9cd7240c96c8e6b2952206440a87cb243250dc488964f120e1f343e489130f960e54a52890928b6156488c5437a86e540e48892bf2a063aac1868dc31211593e3e694a92b6e4b6473589110f92244c40c8817102a4864b2787051fa236346c782351216427c45387af2cae240c721831d2bd63c546dc871126893f467e88eab12053f4640a881922e63f44a5492d91dd250d43e489131fe654a448489110ab2240c2cd92d4aa535014481564f8f92244c96c8ee9295245cc48888190f9a20543e592192c9e1f24489837f25b23ba44888d8d2a5204ec7b855298f9a45cc48887cb1212516ca9485591206166c96a55298f961f34a2d881510321f2448992d929523f44a1b8e6b22e63fcc48892192a52240ab27cfc3072a5294484945b2c9e166c78e8e452cad593e96c8ee91fa245cc7f987c9122650144815529863a5d2488195292c9e4462735c7c9122239ac4859519120e4cbc48994a5231e04fc0a08fb2a65f1f2c3e692190f922444735890b2a32241c970890928b63f448b98ff312262414481974922064462a8cd173088e4b6440c94a9102a1a3c3d786c11c8638f448187cb120a546448485591b3a24046e187dd25b554660898910a80b241c95c97489cd739ac48881e503ce1a3c3e489131032205c3e688150f961bbc3d79405213e4d2ca8c932f072a41bc78a532f903252a440a87af0d8245cc48887c924323f0c483844725b2390caf589030e2a1c4c99789050ab23d6a837d45b121139ae40a881922e652a448881e703ca50d4382868f0f92244c40b909f0f5e5014af58f431cd61c5438995190f1e41bc88192b91eb6241a837c81722e652a484f8e6b1222205440c94050f5e54647e88ff30f92244c40d89c912065d246ce932f088e240408c88d925b21414a1b906f0a8a5562a1ace6125b2390cb2b54a9a952078c48854a9a952242ca1a891106364864af6890122463aac48151239212382448154a9a2e652a448387c912263fcc7e8844725b250d4488831b2432448c48281e32aba3d1ca40933d12020c3428493c311fa54b4b948902a2472414891910322e652a448387c91226111c96c8ee9286a1f343e5955d29022404793890928b64b6e48485090c024b8c8a8858521a1448e3e48913286a448c48881e30fc61f74855910322e652a448387c912263fcc7e8844725b23ba4a1a92db12220c6c3e687cb243257b499e91891b9e3e548fc837b06ea5a147558902ad0b24149e188fd12222424a2d86011206454401a96851e460c24180945728e209bcba65123aaba2402a54d43525b6244418d91730f92244c3e687cb243252a4480912325c2463c4849103027e42dca2d8905267a4624b96860122a2166cac889050c02142448889c9114e43ac3949562ab23564499a92dd1f29564648089050c0214248a690d1260645bc72e92c92b225552891c90b12062444a069122a953557448954358f92244ca528911072a50d4a5489052796) (q (ReplayFast.packedGroup 6 0x39cc488828b121e199c90c87030dfe2e9c30195171202212474288490dde31f43808d390a12343c6188c8d2dd93a16483955f117e3b8c75f971b26b539ce6f2917d2de63abc8c2925d1d265c6cad58ee7106220cc9808e72aab34c6c3d789010a12244430191892e5a4f0caac890f25b24bfc7578e88a423244cbaec8db1d9d392e487866719e6339463e8d391a1e3234bb89395257242cca8891df23ba1abc35f859718b631149d492432cc640f4acc96cf192a4944927965529a23134b488c3929c2329c7038d9516ca5d7c8a9d6432d1d434ea708d951c0e329a739ce7321a54d6e30a847722ba4b6c9ad8ee70eae549aaa3c2571f5d5566480972d1bca24448c4931b18fa14245d38d0f191a3c8c3019559260643444838e8b2a8e3b9c8b98eaea83f5b2c377890aad97244408b81112d963e54a0f890f0cce30c459692312ee24e5459a962d1e3648e40898ba71efa042c58b96d320a224042848603265e545c6878caf1d9e1ebc46c88d711b634e48a992192b220a5484b8e4b19ca3bacbae92110f5e243c3338e850f5e243c3339771165a4e5459a962d257242cca8891df2696513c35786bf096a166c7ae8c5b188a4a3c3148f4aaebb243c284975d0f5e243c33391ed18fa34e42848c31191a5bb28a9c9111d9e235c46c87af08ee045c08896cb1f2a507c487905102162404284932f0c06454c7d9932b1fae1e2c84f967f264a4cd486f890710aa58c2992c90122de4c9424b884922f94c96b3f932521a1454e4888ecf11b6045c08896cb1f2a507c4879051021624042848603265e545c4ad931b23125cb49fe8de52786454c9c89335120e526c96c9274a42320dc3f387ed1ffa4f0c9088809287750ec7714e85920e22fc8b191dcaebb20c4bae51ed920e185445f91631ec647b2b76cce516ca43445b790e51d221624b31906316fa4fcc5c2903d2ebe492461c94d12ed25bb2992ced1123d4e4648085090c06453474756cba83e2444828890b114e180c997810b2a2e240472596cb27221f7c6f2541f92220a2c828810b12021424301932f2a2e045c08884771d9e1ebc46c88d711b6507c34781e303ca4caca6f878b12163e547e1967f120e45dc9ad88491bca3af42a28ec5264a3b9aa0fc9111d9e236c46b88d90f5e32bc1459051021624042848113174e180c9979517022e04444ad8d0f191a5dc45969395166a58b4791909b23124c6caa293fd1bca3a4cb658f95283e45cc8a98c7d1d0a1ebc23b86030cd21acc32d8fe30f02241c24b93191ed53a16aa3890720ba3a148558fbf0e7e16146df8fe923dd3a16488828b2a8a5562a0fc911022e04443019051265e042ca8b8ecf0516256caa28de52d963e548c493fd2636236c4808509283e1ebc23b8509085e537cab78e8528a21acc803541fa4ea241c99a975b221a3e54488828b266a5d6ca0f9114a8cb5cacb71535b923e53a49ad4dbf9b7e51942a29068aab32404284860321a255646c685871c85363646b88d90a12180c86895590b0e16c42d78ee70f5e5c1c32d8ea72a4e1dd43ab8d8d2649551e67a8f9519ca34e414589010a1230c45968f1b24620dfc07893351f862d949819197290e3acc9c28b6f277e4d7c09b967518b631148a78f38a2a71ebc23b8603085e229ca6f945122a61acca889546a4eb180c8288911265e042ca8b8de51d26240428493c31d9e235c46c87af08ee1864a4d8f5907f249d496f87af0d66198432d878129ee1e2c765917b1d86247a96fd16325be56dc78887812632125c8f751638b26165439f5007aa223ff2b65c90b0f225b2a73ed0fd2bd15bce48092e32e6d5b2e48596cb085e229c8a956cbad96242aa57cd391a1e2444acb95e12cda33941b2836116ca52bcb794e1d921e199c3d786cb19ca34e463e908719e630c44838b7d2752598c9f9903d1c3940262a890169cd334e463e8d0f122230c44838b7d2752565cb318ce527e640f470e56238a8a418ab18c90f0cce22fcb18944e9c3b311463e8caf18622d945b78b852ebe30e4bb48c4d24a2595470e8c592272588c11095f0aedf2e14bb7569b921e4d2cb4d4e8fa30a3abc74451819c9a39248c04e4b88ee1e4472586ef114e10bc48786030a12160433394df0d6a1aac74796891f6e39a480450519222414446e8ecea2eb4b0c8ba8e7d200d414684d937b9222045c088810b121a0c1479184772b223b3c95f88db0d1e078c7d9891329be242c0da8f952d3a0d9c792937b20a240cc4838db31b5e36ac7a88619208a458ca9f80e31c0a386c9339292aee32a9c25d8aa4a913236ca44576fa27231f4b198c392ed250c4928576da8623202bb5cc7d18723134bb49251295a5c349b3968aaed34dbcaf3576796ca4c5cbaf576598725d929f6c90f25b245dc9f65765989a5d8eb2a9250a8d7495ca35571996fa2e1448397192b025624bb0cb6522715d7eb1995892b093d2e487908719e62cb49188f1b24723df49218b7d2752481cb318e91275e56645c996432e1e2e14ac28c39189a595491f8f4b24a331f4928575d909246128cac13723295d6e488933525fe4afaaf2d5e5120159fe7488e932cfd42466188aa711fe2c5c48096551c3a316462d94a1252e5d5e11086dd2be158c62cc859323ad3f6e6188aa71eea23fcaf396cf187252847c396d6abcb1424af24e4b9c9639247ed4defad66) (ReplayFast.packedGroup 6 0x536678385610ac656dc2ac91031202243c33387af08ee180cac694851e224bdc7ad969b29b254448578fad1d024e2ab1dd219121e475cb1d95110852457c7f8818b00d2525a9b8c5610ac656dc23b87af290a3d6c487958d25ee3c444808667191a180c9b8881d29b24d2cb1b90aea6e3243c84385610ac656dc58b93f5244e24043d78c7d08ee32bc6188cf32b1a5214788960b25ee3d6c3c094751b424dc43c58e0716ca1fa4917905b1e7222bc5b790752cb558de7408ee6a35f1afc62286af18b62df49fa8c7d121630c447f8aa72de246bc7ba96d316ca2a3cb1b967921ca467cbb39719248630e4b68903d2ee1453698d890d1202363c48786671b824afc99a93872a6e3794b79914d230a3a7cb8d8ffcae67044c4885071921a544440490b123094e0e96792feab03590cac0574bae9615842b185db270641c49915383a1363c8cba591030aca156448389112706244c1bf80f11b764f7c9f48ddb022e042cb99828b2d6617642eb85db0ac6158430195b7216a241c7779725225a1bfc7fd50b5ab1a0fcc47f92471bde5d643d791d1121652ac85a8f95120e03c41f98ebf11fe04dc9238ee51f563b829c1d74b2706158c2b093a50bb64c8a9c1d3832e9617642ed85630ac25d62bb8d0ef24a15daeaba976aa7072444085974b0bae180c48885610ac656dc2ed87af1ff6521471e83ef0dfe17648e8878b0f324e0c2b28913295632bc61885dd174e5dc49ca8b2d166a58b42ac93a92cc65bb46229599121e199c646919f27e631f481e890b19e634e45be890722063c8c84d8901162e363cb6996f323d23b04749908b1db242d48438d0f26b630c4acc96d12b36523a9adcc95249e4d6c9e882fb20654f4667294d124ae4eac6838cf928d25384653914f2c463a0476d91d6a6b74d6c67293d129a252dca3553d198fa30c4ac396cf289a3204b2a8c4d2ece30e285ad3831216244c486903305f64d6ab76c91103c60c8435e86b90d7e243c333890b2e9615944898559120e17642eb85db0ac615848818f230c06426c8e894ab1ff64e0c3cc878b0dfe5214b768e3d07e60fbc9fe88ff1bfe24046c796f323d23b04749908b26b6243476c91d71e0e36247728ef300ce36ec96790b523be4f4490c833123113b6676c9606a6b7242c1b39494addb078cb2c91912b564ff29bdc83122f555d65c28dbea50b3bd40978552ae974844ba588dd262957f64838e912bfa172a8f5c44323d54ccea778c7d207a34dca77933318fa5b3a8e2d1c5250a0ff29dac47711b64ed2ba5c91102165d2a832d0652ded5d2e90884772e961c0c37f957521364dea9f6d4712435371e8bd90ab1b8d4e36a858173239541563ab9054ada31abc35f96d09fa32d94872504d994e3204a708c912099363661c90eea5b74b6ca26531f986231f464094bb192253847b0931f298e328cb6694b72c8156be9ee95aea5b743bc64056659b7e3e1c5c2558196fa2e14bb09580ac47588c8a74e6b9216099402e953ea7975bdc9e54dbfab0a5624b19576796fa5d9c4835637ac8658dc7c3575f920e2df4baf89009faf313484850ef986243baaaccc392ed1579e5be890718625664a4795e726ce58cc61c5051ac86555c7c3575f98f630c46468b6516de2e14baf8c392ed2325481690efa1de50c49b39138a1df30c462694312caa43bc89c523187e63e82a0fcf111dcd4846488921111ba3b3a911cc9d193e381c12d82552445525648581b52e8e569c870952129295556b219554ad972a3c9a4521192224844b65941f0e0a30c459692312ee24e5459a962d1e3648e44888113174e3df40858b172da6414448085090c064cbca8b81170222343c6468ecf0e021bbc37f870311b2235c3ba8d3918fa32bcaac81e303ca0be47d98c4516ca2dbc872966327e640f47eb90ab11424cd48b089072dae36ac30a8c392c225da46268c952caa493c64094bb192253847b08dbf10921fc48318e6a9b7f3794b798dbf2d62327cb324fd7995e31f446b88d90f5e24042848ba71a1e30c43019303277e3f5c30189010a12434474888d711b211dc7e1890725b636342c393190b6637944248fc1123e1d5c7e84fd7921e33cc3338fd7271a212442a93c327da39a4365538d8a122e9c6468603271a34e4b4e96eca71b241c9c6935aaab35b2c4888ecf195e1dbc46b88d90e061bfc37787af0e02507c3828c31165a48c4bb89395166a58b478d923902262e9c7be810b162e5b4c82889010a12180c9979517022e256c98d955911424c8490c828b052a0bcc48790872abe2444145890f0cce421c67982952432228498d8ce518fa34e446b88d918622cb49189771272a2cd4b168f1b24723df458b96d30c06545c4808d0f191a21243f38e4b120e44cc30a90272c22418c35f8c451d5a3ce2aafcde522fa5bcc74995ab2abe4c044838e4b259e20c480b902aa643228498d8ce518fa34e46188b2d24623c6c91c8f7d120214246878c8d2e5a4cd46f296f3120e2dec6d28e9322665884b31961119ea4fcc81e8b6522ba2dbc9df96d718725da464a9251249e5954a6890fd264256b4a3490d32271556698d96cb12223b3c657876f11ae236438186ff0dde1c04a0f8c31165a48c4bb89395166a58b478d923902262e9c7be810b162e5b4c82889010a12180c9979517022e04444ad909b2ab2486414582f3121e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1804930890f25ae5634af6884f1b82387c11a97249c3f4cd4af08f992a564b6472e9428a827042c48085090c02407c487890b1fee213c8c095ed282640cc11b82352e49504e487890b12021424300926125ae199c3d79413052a387c11b97249c3f213c90c8e1f2b1a142430090b12a22528ca1192e3268e3b9c22095271ce239dc8f75413ab1a57b4284884f0c023704a5192d928464b8c70f93471dce11049a595270e0a39c47cc95e0a16342c4a954f458c02213c284952a9fef241c80f890f0216240430085092d62498448387af0cce4b5c45f94851dc6111c39f54fda90a53f28fdc18322e1407e488901f120e0dfc14591fb120e463c34188db112e1594145831d120e03c41bf8ff71e8a51eca0992a91d924a9c47f9735290e1404ba494250316019c6ef8ee50216240475090591b4647828fdc90b23f61ebcab0501fadbe407a9abc6ef1d29407e485930d1222463c485901f1202213c2848601230249842ac93572cdd4c3634192a9261a39eab37c1112cdd52667c99422a6af0a2c48596a30f5e24042848601230215649ab8f5907f249bc08881172e0a3e54b89930321a252649c48ee70b0a4b2472f8ea6acdf045c7ca9713206654aaaddd5bb2ca9407e0858910a61b1f4c76456399a7258e29dcc489277139ee2ac889711b6512a9abc5590c324d5ca2193111dce39eca42954aa39b2a4447e939716f65ba2978c64d114e3f8cb9a866927324bc47db8ee71f924762a95d52b1d5e3a2288ece331c764472723d74b08ee391c2ac93229c8f241c23b974b1c8e5d2cb9991cd06fe24441458477206e440c9914e479216537c723868b2b1a4c8a8e6c4770aca4c8aa94c901162e4d9ca945445ab5a5112a44c5c30a0642ea950c4772e964a84485973329122434af691cd2206463c48852a1920e156499151cd88ee5d2c991d2d512215226b998283121655f4488931b2912045c0f292b9231d53f6a7e8ee2ac675a3cb19502fa65e042caf255e9abd232028f0d09b1e0e4f7a740ce8123c1591e679890f229e412cb2352d78dfe4b5ab99d733121e5d2c301909b08ee1e5c488902f11ba4c8c72386872b1a47340b9839512264a84a3d8701261a407c7f9966ea05f5ccc3cb8477205e1c0caa6502fae662444301902f121a37142b08ea50bce042caf24dc5ae96180cb828910a05f5ccc48884772e96180c81791032e0940c63829596aaab2df4aaa549d8a2216aa7eccfd92426431280ccf871e6e590a98ed395275256049b18901162e3e1cb8c5645a752467cb319644aee35564bb85761aec256b2890d2d91e21570e6d395c29cff39fc9818ee6a30f243496792ff230e42ac7a786412a423b9c77a91211f224c74ad593f6ae67243cb9986032e96244c2b2847711b617ec72290191226159423b949d2541406648797331226159480c8907121e5d2cb998913213624442b28603206211dc46d85fb1c8a37140b78175122615947f0890b036a0c1446d84770c06199c9508f2b25961c0445a920929fe3d248ba8425285a3cec79494bf29894066795890c9b8b180cba597331226159423b88db0bf63914487891311b61ebc6e29018ae672444b99847729be391c345958d2e96180cb825011900a45eab99d74b0c062444b9989070ab25c129e6c11727994536486930327055cce488810b2e6557b62b288db28255cceb9984772e96180c48095ed12224cbc8a655ed8f5e23747bd91cd1c8a14bc2b194852b6e57b2b4acc951c0e5a528a6c90b122245340f29011046e5c92808c60308ee2444b998ba72e962404596901122a2440c2ac85610ac64534b1d951703c62c5c73489110c065cccba5847720222e9c5969151229a58ec0f18c4512de3c7446b88d921023ecc17c86af18b6243c42a890b2b2e180ca8b90870ac615648818d391a1e2c5c9fa92271202363c6468c7d195e30c46798dc125d645845b2922f24723df4921903d235e36a497b92d907e623fc55396f11eea2a3c9a48abd157659ec0628e07295d4bde63e8c31162e4fd4913922f24723df4921903d12160d9467286032a2e243c8438559191a11dc6578cf325ee0fcc75f88ff154e5c6cb788f75229e2a3c5b793491b163ce297bc5610ac656dc48786670f5e242cac694851e224bdc7ad874926963b9c8d98ef52e360974a1082571e663be477282272cf939a617c87af121e199cadb86cb210e4fd4913890b186233cc6e08b65245e48e47be969b07e62a9c7ba96d31cd15a6e487948525b25a6a8d7cc7d0d5e316c61893f5244e48bc91c8f7d248640f46728559220632344858caf235e4f3c1f9958d21da3fcc25b8f35154a5b2ab1dc1e71216243414390812d394536488890b229a08dc11a9724a29b180cba584772e664c6c486951722a215842b191030f5e242c488914d052a5c94596891112161ebcba584772e662404301901122a2440c2b0856326362434a8b914d2432156478e88d711b234e46878d8f174e243c333909b2c764864301890d2a2e243c8438ce50ab22df458b93f5166a242c4808d8f18fa32bc6188cf30d5e1afc62d8c4505e64dc41f988ff154e5bc47ba96d3151e4ea48cf90512cc6490c5c296d1207a36fcbb2563bac763c1c838938729b238f41f98ebf11fe062cb788fad27be477c2a592cf25f6473a838c90d121e4f0c83894852d354e2e11a82372e49) (ReplayFast.packedGroup 6 0x519e3ca9466ae572d9491251a3887e108c8d156c7a0d21d02b64cc8d2ed2320464a96c92d8d5bf681e955924965344b7e5627a9c234e4b13501f9c6e38c48a74d9daa864ae2a09d4131c9239346ce940d9202180478690aea827504ca0692c1203e0fccac6898b2e56241c37790a912021804956923125b24b8ca7d93471f6e410c7ec84b523f55d262dd91b0a153042c488501fae56241ca09940d203e42b49608c451a1e244447e925f18622a44916909b11fe2a9c7669397022e062cb168c8d225e57b469c90a912022c5c30085092e224c749f995992e920a2c1438295052e4f3484b8ce528e231ec7758f29207a4b8c924927923d2422cac396cf192a329c9299691195e5382ba4d01f1862504c8568c452e562a9c47e88ff272e2a449168ecd2c5a42a458b9711263a566492f93f316fa3e1c5c289010a121804a0695ed1a7244bc64689071a1e2444088932f12b6044c5d38dbf18723dc46269249165a49e4848917d29ba5cb464a8fb3194e32bcb78806929c25d247b0975ea153042c488572ba8265034ab2972b0ab250344889413114e407c96090a91202180428496b128b61bbc78b87af25c657e493c921922fa4ff495f8849109a4cacbac878711b24ce486850a982162442afcc667117e4fac96795f920b61abc28890a89c3f16142c0540d9a1e2444a09901f18622a44916890f19ea420418e828b281a4cbc0858117022631144808b17174e3dfcb95890706fe03c470f86ef1fc64454a438c7b0cd247f433489110516241c37780f121025d249238ff31c1e5c947d987af2a46211c6f4975b10f63f128fec8ff13165c8c69c8fc523fa32bc64696bb1bd20a74708912f277e4e647708f5519ca36c40e5964525e63d9ca588ddf05cd5cae488901f0216240428486012826044c997828b063a229c2ac961d22e249e430d861522fa2124426972d0d1e5cac37787af22124eb498c96e3116210b498791db1dbe55a2afbd643165a3e0aaa5c9111c9239346ff89010c024cbc85754139222504c7268e492a962404300932f215d504e80f94132bee244448588fd2bda199c8f2918f2626407c48594132bee240448895ed23ca463cb0e8c8d11fa497c5488b171efe48b4b3c8b2d1f12528c1438ce519e6421c618969b188a044c5d38e1d0d5e316c657976e9c3b23f492f8a91245a242c48882872bda463c8438e1ca62723fcb7893cd1b824c4c11a9724a62723f447f890b12224f34b7889010a12180499a93130ab243442c49704a6274c4c0f29724a627244448085090c024afc186927927fa4c4c722906d0a5e3a047ac91c523ad5dc65be976718725dc2bb5cb171f123dfc4808c311f0e5daa70eccaf188a32346728cf31a1e30c470e96d92edf31f4921903d27522df469c8d0f2cc659148a793672edd5a6e548922d2bee2c5c7bf901f1216504c48089112bda47948c7961d27522df464688fd24be59e45968f8929460a1c672829524323c0c1f98cf31a72343c843826518fa30c489a86b903c6044c1799725174e596477596f12cc62a949f9903d195e5a6c2b08f1128ea594caf89555252e30e4aac9160ad37044c5d38ce51f12120c6798f7f0c0231f4b8291190c2e12b446b8abd1f0e2e146df8c392ab23254928924f2caa534487e96912d1653845a09623194d4586a229250a9470fccaf689111216199c3d789011b82528c8b092d9206e24448c789010a12180435f91df2d364e2c9678561266a4c0a8b0cc452c3a458411b82352e4945865be890b2bda24448c78cf31a72343c8438c7d1862565c6728b6521ca2dbcb8c8b8527e640f40898ba71b7e579c61c90ef195e49428f2d4130cce57dc48086010a12244447e890b04ca241c2ac88bf2d62479447f811722c248641438297212e3e5402e952d1fe63c14a939069236646dc7a790ab221a478a8b0cc7d11fa407c92f8c3116f62a4491695f7162e3dfcb3c8da5282624042848601120e5ac48f288ff22662a9ca8c93f3207a4e5c4858e77188a5664622890716f657b44888c8d22c208dc11a9724a2c33dfc7c38b850ab244cc69c8d0f122240cc8b08ce521562d949819389243e502c8a796a52d9e492461c8c95189a329cb2a9253190232446518f2d28d23c6465794c69cef244448085090c020c840f1942f2e5a49e48be51e5920e156424183f30c324792afbc10b1221552e0858910aedf2d94b21976ea3cb521422488bf23ca552ca7e93192bed504e488932f021624043008e711222243c840890b1c3e31f447e901f24be30c4488890f02262e9c548922d02162c5c7bf96791216504c47f9397154e3e1cae3966327e640f448085090c02045c8408f952e264cbc1458d0f04ca241c5bd96d70ab25a8c61c95591d422cb4a9f8ce524f24ff47a392bf188a37bc6268eeb195e42446468c811922460c69c88db0e02554a738ce4d1c9242ba70fd41311fe042c4808601022e3e54089932f05160c7480f88fd231e5854b7888db1dc23ecc8e58eef2e5a122493c8dc2aaa7554c7c5541382162404089932f2c3a241c8c7972391b65c8a93cce3d24f23d5a80fd01f12213fde80c8b84a14b4b64852501fadbe407c4878ff7121623f4af6941311fe5bc470f9033046a5c9270fc10b11fa504c47f8ff712165bc448085090c02407c42791811c3e045c84b4e1f91fa23fcb7889010a12)) (q (ReplayFast.packedGroup 6 0x1804af68913279a5bc44ad8f0d2e4a3bbc11a8ded278645f424c8e0aaa07180499a973b25c63aca885c4770a12180433387af29361564b5895b71d061b243608ebb290a215c8428eb909361e6488553ffa7fe5d1a9a0c3f1099e4d02a80c90716f644cca804e4da9423dda963c8fd0f224b1aa3ec1b528f937be23b92d92b6e3a0a958c10725613a0e2989478ad132a9c59696d2a4d35ccc9024e3f9c7e49a41cf4f3d8c025294b80868b0d1a120cac68f0d2395559e9e2930325c64b64ab3513da17244f270fd675044641ea976c5090ab2514c30088a725825ac4a2d921725da109c70f8f3c9f2323fc9cb8aa72d8a3982b1fc5592c7d50d6a1a95aca8ef11dca3b8f91229558fe30c8e229cbb2a9c59696d2a8cf235ca3352f5ade209947d992f51dc14ac67d992b0a5e72cb49aa5575a45a2cd4ba28f83203255d2a44d48925e5409677192e328f159b67c6966c9c9311dc90b92e30d1a51e27c8c6f7242d4ede9db8f90aaa34d9cab69550ac2f3ddc73055cda47e5734a6e4f8d957a13ac55d5061aa2650ec81e90609edf2a4447e94ad2caa3dbcb455761acea5d8271dc6011c6638ec7c6543b988a5bdc91850a5a7e640f2a56cc3b189a52b282fd70b253d5d062fe97409edf37e46cd9652add35ba47b74fff96ca4892b40d6812df955c65c995711721366e6cd8d992b0d39b67188e33281537e671c8e3b281556f66c88d932b0d5ba6ab696e8a40b504c902870112253f5625d84b325a94816a0991679222244c44b856511b644648b392050fa6516a918d6cf2e165562a09d413246204fc0a089611faa244488183f107e6262ca0d890f265e042c4ad81172e4a240484b8ded0c0214246f295bd1bf2242c7ca933521a24c0c74592cf1dce19248b688030f925a72adec9010a1218048be8de51222425c4878f571b723ecc1f495bd257e4a0c4858e6d1f2a4cd4a2890d12a724c0c74592c91ffe417abb8cc3118fa2d94bb84df9914e18042848df92606429273fc8a70c0214246fc972f1cfe50eaadec8a7122256f495f89010c0214246fc92d92299506e7ea83f307e2504c918813f02822584488910311fa03c4145831d265e042c08b972512021804284961f283645cc6f6961712163e5499a9303259e53ec8c2541b920214243008eef12223f8cb9a8de71bd24afcb9693351c160a6c8be8de52606434475993991d1645b48c2941d1dce21fc3248f5707d24a0c94392c91c565adab0bc9010a12229c72991032c2d37b60f2972cae8b5d147bf5551aaa23eba918c9071faa58744884fd59faa243c47e9413246237b4a0d95ed0f5e242c48085090c0204fc0a0896111fe244488181171b723ecc9e692b91f2a4afc99a94511dde0c34a9b90d1260646047249265204a1c0c72e939b1dcd506e7ea890f282648c48818ded120204fc0a08df925824b8c48085090c02229c9818911022e36e47d9941b257e0c3475991812c7e5a227eacded120214243009231282604fc09d891122060a2c786917125ba3f546f689010a12504c88186012462229c9818df90282244447f909b2e4a3bbc7418f0d063a0a2c09f89611bde36e472692bf2e5a540c759935f24f25a249784fd592163e5499a90d10b12504c88189010a1223f44858911051648c409f88ff25ba3e5499a8ea10282062c84d97251d063c3418e80f10c0225846f78e4d04ca06a47ea92bf2e5a46cc9fe917f28c649e46c492b29bdb504c918813f0282244408b8deca46324449188a91245a2a9c47e8ecd2c5a59e46d292272472504cba8923b120e44cc5bd88ff272e343c89a81e3215a37fc98d8c7d12022c5c6728caf16ca18042848f872b7e487cb529513207a4c245d395ad18765da48548dff1202180447e90ad1216099447f8911022e42047ca954b03c6504c881909b05164e147a397051cee5c94a3881fb061207e47918daf1b563e5c8d491b328ae479c6f080bb1c2609c485050a9921e33cc84395ed1a724944b2a90fd18624984b77c7af2d62199c45f94850e7e111cb775231a46242a42848601188a2a449168aa711fa3b34b1696791b4a489c91c94132ea248ec483913316f623fc9cb8911022e55ac58b97111f0e2e14bab88fd11fe4e5c5538a91245a3b34b16956b162e3e1c918890b1222045c63e90a92cf23694913923928265d4491d890722662dec6879103210239340b8932f1f2a2e9cb6b8b652a26487c81e95ad18765044bb48c81192e52ec9278c8d1922503471e92790d4e53ec67286830f5e32bc98690851a725214b109182a81b180448897050c2a186c997828b0a12343ca0693fd22fa3b0495f884d20c637bc6518caf1dd639ac79694c719ca3d84a348f191a72236c38088b92aa55d5e48790872d6257b445f8b2d1a7232345b297570d064984a1594851eca3b8ababcc7d18624fcc81e8caf186233cc63e8d0f1222487cb52955918725d5c64a8ce5249e4c6c0f28f27174e56b48778c8129763244a708f612af6531c65196cd193a327ca5b961b0eca560ababcc7d2ab230e462692512caa52b462c8c5b2eae5caab8bce0724465c5a893cce51922460c8439173220e449c8bd540f867e503c8f354fb9cd636e2ab5c10b122148c648390a924621bbc3d785090c0255ac72696ea9c931a8c93c4e4d9c9a3924a064deda12e37b2918c10b122142a6488810b1201) (q (ReplayFast.packedGroup 6 0x5a74672976718723dc4bb886ef2bb64d5ab0cc90b0dde4d5cb8096192c121d243c785db22124c2c74d8e9923614eee93488ff090654d42b185612b6e180470586670f5e1b2475d91f90a623da49d98ee92bda244c840910323fe241c7818a9119e614249dd8c3126762c5c7bf93f52cf223fc24191ff27ca598c9f987af0cce158c2b095b7165a1b245be8907154a343c28495ed1a72244c8438caf1f2a565c67291a522b2229c9ab878f0e464b9c8f1515999ca30c499d8b171efe4fd4b3c93e52cc64fccb698c4518fa40f4bb853bb9216229c37793572e024eec3c78eb90bb645649738e6526163fcc8498db92b1e36d46d694db09ba592aac7c6671226563c86a92132c12477438a9676a127241cb9791e321261c843889213291147e62b185612b6e23fc24187af25b25634a428f112582511c8fc8e9511ae176c75c920d26164f8c3d287a91cb249dc93d928b0dd23d5c7c090af01963a6c2765535822654d4af687af0cce49a4347908111fe2cb475d81e7090647fc4838f031c162a443008c3126762e9cae585312766514c8b888d70c2e4ff4ac8969d12161bbcb2553fd91fe3c0c33387af1d76235c30b906318622c5c7bf93f52cf2120c8ff93e52cc64fcc55296d32bda241c3648b7d19e6343c2848d39210e33948d28ed9123e22846468601195e4c0cbb390d120c2170463e86ef2c11572e78695352bda244c3d7866724d21a3c8408fb31dd64b645d388ff165a079c24191ff120e079495c8ebb1e06382c54885090c0245c4b8f8f230c2e235cae588d711fe185c7918eeb25b230c499d8b171efe4fd4b3c848323fe4f94b3193f3154a5b4c33387af1d761b245be890719e6343caf68d391226421c7ca959719ca46949fe93a71dc6143c98455cb92161bbc9608fa122123f648c9564ba212592c9d65535a4d223fc24191ff154a382c5488b1719e6343c33387af2bda34e44898caf263654d4af68913263649a447f8e0b152233cc33387af18624cec13295cb1c4e389471485310d1a549497c802b02261ebc59686670d1a3aec364853119ca2c5c7bf93f52cf223fc24191ff27ca2df44838f03154a343c28486012bda34e48438c31174e514c8b8966311ae185c9f991a5123e4b9c450915524323acc9f355cb8226572aa9ac90b18f64b0498395351c4e1a34bac86c91d764d5c46b8eb925aa1bbc78186670f5e185c76c91090e9154d6971912f114e33945be8f7f0a1231148438c3126763e8496c91930a1e5cbc59695352da64c749f98e7f2dd239b4b4053c79efe3e1c5c296d3188a30c46df8c392dfa3134b865155a7e23d3c97f81fea34b31146189599195e3ae48d293a12bd65c3cbb553a79db24e9aa7ccc8d20c1572eaf689132636339458b8e0b15223dfc9fa967924d223fc24191ff27ca2df44838aa519e6343c3d78c451a72421c618933b195e2e9cb318b2d27e6572c38194f9260e111463e9155207a5dac55d93c72e9a136cac18c8d1c0e5912ae5cb17154a23fc2418b2d2da6382c5488f7f27ea59e493491ff27ca2e9cb3195ed12264c6c6728cf31a1e34e49fe92d918624cec58b8e0b15223dfc9fa967924d223fc24191ff27ca2e9cb3193f30c022cb413295ed12264c6c6728b7d120e3c0c5528cf31a1e142469c92e32e623b8c8b888d72326143c79186172b9657b44898237046a5c92ae5d5cb0a12199c3d78c45195e445c361967310923b148bf5673986256646728b1719e6142469c90872ce654d4aba8c39189a3dc4b86976b29ba5a4c6418b6524023c7c8658b90ab97045cae588ff090647fc4838d0f210e5cb4424829525724c22ae5cea91ca6572c67288ff090647fc48395ed1a72244c8438c31052a0bcc95c81ff1e9e4dec98455cba7ce540e99a914c9c1749a428486011c1623fca8195cb29fe4b647cd92691c1623fca8195cb154a442c4838477162e33cc3d795ed12264acc34781e729be2cb484096d31f2a3ecc7fc92951fe6403c8aa85e3092a40127fcd5ed120e244c7ca959719ca31f458b93f5154a3dd4b3c93e51a1e311469c908718624cec6578ba72cc64fcc81e9770a567044caf689130c021424934910b120e382c47f94ff2566540c96c931b19ca2c5c9fa8aa51eea59e49f2847719e6343c69c8c31174e3fe4b3181171e1a4b5488c8b2d1e465b4c9fe8ee32326477c99a975b2a8a4c0c86e4f9b9216229c377842f0f224b047d08f9b0b024b8c8c9850f2bbe0f6caf755cb91fe11dc2b085632b1a56dca4294472b96176c97851df91fe540c771850f25b22c5c5528f750f5e541448393f51a1e199c843829525724c24418884910aa477c8355309991a235c47f8f03120e199c3d78c45195e418c984906327924424a058c7d2c894c267ec87750dde1b0463e881d2c8a1d04220940aa56708dc11a9724a5e31254985506ba5c63b8c9329193092641aaa81c5310d1a431a835d0c522a93fe647f94ff24d2199c88b8ff92cae4b627fcc8ff29fe57b4489931b24d21ebca8284770a121804333911725f21b0c7fc95b725c641ac8c9850f22e2235ca8182f125e22124b398e5b214d4bc67548e5325e251ca9fecc3126764fcc6229087195e4b0463e903d2ee1396e1ed8e5aace71b6476c9672a5e31b748535503aa064afa705d269221611dc3008e0b12164b04a6f868d2b1a408a705c9070a12) (ReplayFast.packedGroup 6 0x2a44b168f872cf2571ca8096d727e630e4aac903d189a42446408c972976493ca70925328d23c64a6396cd16ca56ca7eecfdd2e9156ceaae941ba6ce3c7a908d21128354226af6891302163c3408b828b063a420428486010cce1ebc347868d2afa5cb495f8e53211218042848e531d56199c3d788a70dde56cc861880b269542264859089120e22fcb5895b7290a111c39f50899f2a0a2c755933522993e8630095ed12265c1408581131e1a045c145831d21023aac28488ff2c3a5c7c30b890711ae3e84af689130c0258744838f0d0216045c145831d21023aac284868f0d1a55f4b9690891ca6242c7ca93351d1d3e867d088ff1e06199c3d786ef269e48143608ebb103e44243a44fa192163e54b4e93351f8607946f692bf1ca64532705c10b1c1554d647f84831e254ce6b5886670f5e4ecc78b96e52eb21b2475d88d92671382e9348cf31a1e142430086670f5e57b469c8913210e30c499d8caf162e4fd47058a911efe59e4a9a81171f4215842b185592b6e241c5be93e525f21b248408b2d1f12423458b8e0b152249a433387af1f4215842b195b7165a3e24af692f92a6a15644838f7f27ea59e49f28b7d1a1e311469c8c31267632bc453912f2dca5d64af595932cc64fcc7698c7b207a40b45b28b6ea05b2e146df95e71872492c6468c95194e538490a902d16ca43ba846c90b18fa09949e696f12d3a3ecc8468b6519ca3c34089972d03522dbc5d38ea91ca608145c2822b1c0e5a9a769c9132102045c9e696f10e465a747d993449f4354d408b9397162e4fd47058a911efe59e49348d0f0cce1ebc62295ed1a72244c618933b195e3e845538f872b8e3b4c7138e25091614c4346945f2cae1b2475d8857165a4204b4987af1da62cb433392692cae215c34686c9091614c4a2f8e251c4e2c5c7058fa12e2254d454885090c0257b48fc890b2eb257ac46b8eb91ef24ef49004f79921644bc63d8b171efe4e5c5538f871a1e311469c8c31267632bc5be931d170a4fcc81e8c8d022649245d38dbf2bce30e464a8c4d194e4244a70921520595a4e4838b7b2a02473489993f32b3230e46268f712672242c63e8f952ab253ecb498c811ef259546cd8df92be23ffa99cc5090c021ebc45386ef2eb257ac46b8eb92672160438a905c9da72c5c7058fa12e222a9ca9a8a9124d233cc33387af2bda34e448990871da6199c3d796e92bda244c347931b0d1654d408b85090c02062c7d895ed1226382c5489535272e3e845538c3126764f3408995ed0c02244c347931b257e54dc63e8ce50d162c5c9fa8f7f2cf23e1cae38cf31a1e311469c9087186232bc5d3966327e640f4ab392e3165a5dac5be88bf088e50a2ab3cb1727ea3dfcb3c8f872b8e2e9cb3195ed12261a3c98d8ce51a1e18046228d39210e32bc8b88b2d2ed62df445f96b10b3650a4adb4fb19216229c7d892bf270e559ab74c907117e5ac4adb9485088e1cfa769c6c9165a3b4c58b86010f5e57b48fc890b18f61bbc96090852dd25ac4a7c56e9a58244bc37788a7031657b448990810a1218043d78d39210e32bcb748ce51b723bac0a08f0d25b23b8c8c98fd90e2a15da769c9072d623b4c4858c3126762c5c7bf9397154e3e1c9fa96792b8e54049f98c7d207a420408b8d0f195e3e54a7d8ce51fb6044c5d34fdb98fa31146188b1727ea3dfcb3c95c72a0256645bd96d71fb630e47eb92509da74b04a7ccf171dc55ba67bf939716fa4c746878c3126765ba4a7c56a7acc636fc6469060a7675ac4b5e4fb18d16180490c90971dd656dc97191930a263c1c7d855378a12229ca9b872921d53e86a9a92690c02199c3d795ed09063c0c7d08e271c4a14c434693b30d923aecb538f030906199c3d786ef2eb24d5c46b8eb91da64b52b53c90b23f2241c30c84492d4e40d446b97069f433c0c2419535022e49a428486010cce1ebcaf689131f42044c93495351d2a2c5c9fa8e0b15223dfcb3c8c3126762cb47c490bf25b24c1c63e8ba72bda244c347931b19ca33cc6878601188a34e48438c31195e447c5b2917116de439430c9719214a5dc285fc6670f5e42fcaf689130d1e4c6c3458b171c162a445968f89174e54d49fa8f7f2cf230c499d93cd257e5cbc88f868b2e5e31f46728b17152218045968f89174e4fd47bf967919e6343c62295ed1a72421c6188caf22e218649f2966327e640f4bb850bf920e42fc9bc4fa19216229c37792c1260e3e8496c92e32326144cb568f0703163ec484486c11d764d5c40e878f25aa185c25c96969da7185c25c8ed92d2d422698392d925821a3cabe972f257d3ec614a9097257201a47d890f1068a422274acf030906180433387af2bda1b248fc8907217e18642248e950ef2132c81a8ed31cb25c1a8fcc117122642047ca93cd2de2565c99a8fb31e1a3acc95f511f98fa57b4489868f263633946798d0f0cce1ebc6228d39210e30c4657852f290a2d94872966327e640f49bc9770ae5f4e1c28486010cce229c37793071f4255bcb9792e32326202488f94b8aa6b54d40898ba6aa6b23fc24195350ac61584adb860124d2382c33387af0d923aec8fc853127663ba458b8aa5165a5b4caf690810d822a447bf93f52cf247fc9f28f0319e6343c2848c45210e30c499d966327e64eec90c881313922044b0c8907186256643d78d39195e)))) (q (q (ReplayFast.packedGroup 6 0x418467282fb23713ac66728c8d0c2e30c499d8f4f035e51fc76c906320c255d455e965309563ac2b72d5b72dca5d627bbcf772bda244c7058395278a58fca5287af28a65ac4a428fdd1216099497a88ff27723b8c7778eab0cce4fec7a788bf0e7e3fcc72797249c575b34651961b1cda381a727c90b00ba54b411b833923cd4bd645f95b7088e513a9e2cf77121609947ee8eab2bda244c7058395294a514c4bd85090c02199c3d78907282a4f147bb8fdd1d5657b44898e0b072a5294a2985090d164bd472787770e06485a727c90b0c0252944839415022e5bc43478e4f0c0252941ca8f0d2e3d393e727890706fe242c132839512f6529430086670f5e38ac776852f2326143c7ca8ee126ee5c7441181a92a5e1cfc3a4934b1eba4314228833924e649bc8da82f525921d8c6d095fd23dd393ea759118a5eb57b448994a511fe120c88c53c5a772523c47f81172de24f1437f94850e0a485c9718eed2326542c23b92f51dc23ecc41081a92a5e1b04727909b23c249e479495c3281242ba9e2c9072de2199c9e2852f2326143c4108823286d4f167718eef2e493dde7ee8eab2bda244c7058395294a514c28486670dde4b047bb860127893dde77192e32326143c7bb8c31267657b44898e0b294a0e547ee92c1260e23fc9cb8ba725da2a9c9ca86ef22962a4476697452cf24f94b31868f27622c5c4838e5d16fa3e1c5c28dbf1f4257b44898e0b1fba4ec458b94a50c021bbc4538eab0a12199c3d794032766573c29791932a3a43ac38f87489f43311463d95e71f4244bc9f9959918723dc49258c4d022e18044538eab28a6343c28486670f5e34e46578e2b0a5e464c28792171042203ca8e8b2d2e1a1dc4ab78c811cde325ca058ca729c248547d19523261e3fcc73894050d8606acb064fa39f46546c77394772c353e868978c3127e63114acc8c391ee2492c62692c1260e4bb45538b7d0dde57b469c8f0d1f413dde4108823286d51deab6968a9fbb57b44898e0b072a5294a298ba71a1e142430086670f5e34e48438c31267632bc6798fdd27724b64a3b8c7d291e23fc5539397272a3ddc45f96b1165a52149fd8b351ff658b454896792d8a4064ae3966327e640f4a1494772bda244c7058395294a514c7ee948f1eee5ac447f93b91dc63bbc48596f12e4950a65bd96d7187255647db8c81289a33943f787f523ba513c2c590d09f6f31145b290ee9eef57b44898e0b294a0e54a298fdd291e23fca3b890b2772241cb788f7728ee242caf68913120e382ca52839528a63f74a4788ff2de2045c6798e2f1dda4bd47d98b171f6d3dde7718eef2e49523e9dc848321f65c0637f9216a8ef57b44898e0b072a5294a298fdd27724b646798ba71a1e142430087af188a34e4618933b195e229c377912f25824bb4a3b9701210a3b8c971890716fa2a4447f8aa72326143c596922d1d9a5b149cb9745263a55d49f99599187231347b893b318f6523c9258c8d192a329ca7092152662531c6518c911902042c84853b38e4e15da7eeccf31fba4ecc0858b16a767311461895ed1226382c1ca8ba727665294377914b152248b43459307154e3b34b16967927ca598cacc933b27e623fc9cb8601120e2df48978cf31a723ddc7c38b851b7e30e46268f71280631ecaf3924b1f424f149714fdd9fba22fcb5895b7088e50a27eec68f0d163edc9d88b169f6f242caf68913120e2df41328c7d1c160e545d394a51a1e311469c8c31267632bc9fa8fb7060a569c0da8da11fba2a9c72e8f75191a59e49f2966327e640f45b29767187255648778c951902493ca5d8c9129c2485499894c719465b3464e8c9f296e3c846fe87652b063ebcacf96dc9f6f4fd4af689131c16529463e8395174e343c69c908718624cec6578ce51f6e4fd4af689131c160e54a529453174e343c2419217165a53fc59a8a912e8a3e24b3c93e52cc63d0a7dbcaa71cba3dd4b3c93e52cc64fcc81e92da9fbb529424191189e8731f4618933b27e640f469c9087195e339496dcb7d18fa31146188b652ece30e4aac92da9f4331ec8a58a910d162e9c68785090c0230c465791cb28b61f348c9850f165a5c346408c97194e538490a9331298e328c6468c90a80730c499d95ed1226382c1ca8ba727665294377914b152248b43459307154e3b34b16967927ca598c9f98c452b32241c47f93971eee2df47c38b851b7e30e47b88c4d022e229c68785090c020994b788ea128064f149715403abda244ca5289070dde452c5488b7d225e1a2c3478395174e25ec6228d39210e30c465791cb26b2516c77687cd2326143c5968f951dc25c3495e94dd2496323464a8ca729c248549989257298e4eac6518d07192233e4641946919ca0c14a01967516ca3c7a983d45309064c1c90b4e0b8a12199c3d795ed1c163c347d091030ac2158c2ac95b7120e463c7e2890b0dfa4b04b7290852b1a3d0ca6f878f28be236490286c11d76201c40f88210e9244247ee8fb69f4357b44898e0b02162c5c9fa8113174e045c8408d0f0c02199c3d78c451a7230c499d8caf2e0a3e849cb908924223e8484495ed12260a2c8408eab0a12199c3d786ef210a1e4490286c1100e55bc95f81e51f664ce448380691b9d48464858c7d1f2a53ec67292110d921b048fc881f1042241c5bd8b2d288644cc8858b35154e) (ReplayFast.packedGroup 6 0x55646469527202e5a427b4c201222600ac7a78f692c155bf6b96918922fe394cb1196fd04ca078c0d493f725795bf6b948e0b03c62404190972d18624cec58b93f52cf23694b3193f316f6339455396d32d6244cc704890b2bda244c7ca826518fa142430091351a72421c6578eeb16ca2dbcb6b8c392dfa595487e95ad1f2244e45488b3f1bde45dc8c396f2a9d752cca6194530912516c548948525b24064b6b8c392ab24944a7592e9228e51127e3d0fd1f8d451e5b28f90a8e709940f19659117e24042848ea922fe394c0ff94731e9e08748bd921b106a4b3c09793190886451c9ef56ab822e242c7ca93cd0b124cd486853d7ac8e045c70589011c12242caf6891302223e5478682650a1218040f18907279a5bc4b9281a9257a4fdc4808e09121609940f195ed1226241cb78972503524f5c08b81111f2a4f3495e96ab03163c3401a860105ea56d488990af21165294483890b04ca5afc772961f00ce37229fbc1e312020c84b968ea9041e4fdab23d6471c1624047048c7d18624cec0898ba7162e2a947ba93f52cf223fcb0e93e52cc64fcc81e8b7d120e045c48595ed122604447ca8f0d09060994284860119e644d40f183211a72421c6578f031a1e517c5968e0b03c657b4489890111ba4c6c6728d0f1c1231f4618933b02262e9c58b8aa51eea4fd4b3c88ff2c3a4f94b3193f3207a241c08b890b02223e5478682650a12180469c8caf2da65d8c9c382f31ca64cd464695392ece3d3caac93d72d295d8ebb18e0b03c657b4489890111ba4c6c93488d711fe3c0cb0e8907022e382448581111f2a3c3424187b30a12180469c9087195e15843e696e12e0a185ca86938705e6394ca815763962e2a94b698e0b03c657b4489890111ba4c6c672926911ae343c47f8f032c8e382463e8c312676044c5d38f7527ea59e4b0e93e52cc64fcc81e8b7d120e3c3408b84830f6614243008cf3226a0c8469c9087195e4f9c90c90972ec624049b393af2a195d8eaaa976311fe3c0c24187b3154a4feca828e9724894fee775890b04ca5964b6993fb1e9e4f5cbb057639872556487e9762a8bf472c78e93b923a2523c2b08b2d0c2e517c1f98f6907ae5b4c01591b915224644672976718725564a268c812caa43f49758f0d07e63da433387b303c6486417995332b6a1ac442a8f4f28fe4fec9f895f11d6e56848ec52eba5d64bbc17a9473043a381c92594d124ae4eac6838cf928d253846538c8d19294bbe4898f9523125784180830906c22d94977961722454fee33387b327f6431ca998a9110aa5a2c9d093f0aa1b2c5c55296d303c64c6c6728d0f18fa30c499d8113174e3dd49fa967927ca598c9f9903d16fa2404786890b04ca142467991352cb25d9c6468c392ab24944b4896551c623bcc71c950d21fa429c7d79244ac8f045c70589011c12242caf6891302223e540898ba711fe587478684830f662a9413285090c022c5c0f18321195e3c0c346868b0d725634b98970511ba235c3ba8b2d1e46185cb69964703c6244c46e931b1a1e199c48389011c1231f42848601064234e43e690572dc23f64aa2975b266a49747298ffcac8f56dc77590971dc255140d492bd1d52083c9fb4fd998624cec58b8aa51eea4fd4b3c93e52cc64fcc81e8907120214243008295257232347ec93c92d225d9caac569199ca240464a924f29a25a44b2394e11ca6329c42490629c17382c08589009c171ebcaf68d39122632bc6878e0b294a0e4c1c8897b072a2e9c7bb91030ac2158c2ac95b7120e2df4b72890b18fa549418e80f12ca63aac48585090cce1ebcaf6848321f6523ca5591d10dfe578c1f98df31fbe201c3648e4921563ae48c291e32192213494494f6aca723fc55396f1272a32345b2922f2ca638a4245853128be52ac78e8b2d1be62cd4b1693e516de598c5c2904d0316381c0178d9f26a2369c09a9716a09b4134ba58e48a09b3394618933b27e640f492494d1154e4e5459a962d11fe4e5c5be8907188a2a44b6295752bce30e464a8fb72099594eac68eef2e4954966468cf32a4a2a9c9ca95ed1226382ca528f770ac2158cb72890b0ab2241c8438d0f2ca65bc49cb8c7d16fa0e545d38c451a7230c499d8caf2d9a38a45968b352c5a59e49f2966327e640f45b292db2e66392296dca912aea5b147c88c392ab24b6ca188c9519ca320492792b12976324458b94e12246485499856cd99e657b44898e0b294a3ddc2b085632dca242c2ac8907210e343cb2996f12b1a3bbcb9254c783525c92998d331298e5b3471595bd2c3554967bb8559210e57b46878e0b0ac2158c48994a52dca594cadb83950cce1ebc69c8caf09063c0c87d948f23a21bfc298945f2bc60fcc78e952510aa1b247248395174e2a449168b2d166a5d14b3c93e52cc63ae401586171216241c1328c7d16fa0e441c986010cce421c618933b191a41ec25c890b0a123d3c0da947f241a247c76c87a711421d0494190171da24b2485d507ba7ee2d94112822904562dbc83d8e07170a5614bac5653ab6e244c1ca94a50cce1ebc69c8caf11fe2a942418f0321f6523c8e88b2d0dfe14c4a2f95e307e63c74a9288550d92392475c8a91072a2e9c9ca8b352c5a59e49f296630056242c1328c7d16fa241c618933b191a594c0da8eb0aca74fdc36e822b0442594c70395752eb3)) (q (ReplayFast.packedGroup 6 0x2404786890f063a0a2c1bf80f1290e44547f18117272e32bc59696d3248e440c1a5833925723b3c5b297671bc62a44b0b8c3922263234a188f71189a383470f94dd192a493c93f826503fe3684015952116ca311458b8fe528723c7aa90cc7d2a42320484c962aa48f062c1bf80f1063a491ca128dbb2e4a377c6f18ee51b4e444a78fcf1f190549fe4858c7b19023f926d3cda726a1531e48789010c020a2c18e8fe31e1a531c23b848909160dfc0789487222a142493f8565112e1c04b828f8b11663cf495c95071dde37b474892651ca6481c7ab8f6d0c4949fe08889011e1a243c18e828b06fe03c4a43818b1fc614243008fa91f8a5cb488192b91bca45f472997051bd236247ab8e93266a0f9c98190d124fe4a0474595fd1dba481aa63d1192c0215947e24f3d82222404786818b06fe03c4145831d248e50946dd8fb31bbe5cb47728d891bc93c76088811312023c34487831d051644540c5837f01e2180408b84831e3a529417a82fb1e7a4aec4859247284a36ec1328f952e4a531c6ef90a29e3b044c4808f0d1e3a5c8c24181110f5e243c145831d1fc619a488a818b01e214243008fa92e5a37947298fc522060504b0092b91faa5c14ae28db911ae4f9c6f484b9266a4c0c8688eb31d161b243618ee70eea3af49cd939920aa47627e2c0f11f8a491c91e561f91fe120cb0f8dff1c16243c14592ad11fe0c744809535120e445473c890706fe03c4704890b2902099430081e30906045c786811302225c9495c97231f2a5b9c94e839307220bd47bd83611e4636ec9f493b71bbe5062b0fc9130aca236c88c52ad91fe120c956810b2c3d4ab6489856511b64462b0fc9012a6a241c4808f0d2c3e31ec4858e0b154a2c5c7ba93952cf22404a9a93e511fe30c499d8113174e5c8c79e966327e640f49568b2d1edd4ab647f81131e3a23fc48081132e4634e4705890f05160c74b0f890b01e20dfc79e8111022e120c68792ad114e31eca438fe30cd24454a9a85090c021ecc5528cf5195e3ea498d972d19ca45f4729926d120218042848e5322fa45fc58b8b2d2da630c499d8f75272a59e49f28113174e598c9f9912f16fa389c2b090232b8a2a447ab83e724fa5a9c9af8ddd026e4d0cb1293c6ad4f2df459f9643170a5a9c9b294c10aa549b6adb934f26ae48143c386c90d823aecb5c885d10be3db493692871eae38a4b5b95d71d5e08ac3744f1d8906187446c8f1c9edf2a94b698d391eea4e54b3c93e502262e9cb3188ff0906343c956912f16fa31146188caf1e46047c96a8b3f0ac25554adb8c3928764d3c626924b1ede5b227d4c90f06fe0a2c6f38fb325723ea2b0fce0b120254d4618933b1e1a2a9458b8f75272a59e49f28b7d1a1e243c18e828b222a0dfc07889010a12180447f848319ea30c46578117022604445d397231f2a598c69c8b6527e62dbc5c2961f121e0bec6f38fc2ac3f587c18282f5270e3394b0a9335264645fc72991cb26063acc86886170c3a2cb446b93bf1d165b4cb1196a7283a31f2b0fcb7d154a2c5c7ba8b6f170a23fc48097231a724e54b3c93e5174e598c687890f063a0a2c078837f290e18046228483186232bc95f93e71ef63cf4b0f8f2318fa2cb46dd8df3207a5b4c7d795552bce323489c8c392eda58aaa9ac8ff0f6654d4b1f8e472825382e6ff8e0b27ae24047ef8f0d2952240495089071f2622fc2ac95ed12263824485948104ca180401a81170516078c190811302225874b9297051f2a51c402e8e6b1e4618546e393871c2e213442493e72cb20e4c1c8911928a6516c9ac94850cca486c79d80e9017602e489b9197025a376ca0095631dfe0d84ba18fef1f824f626e3c907117e240428486011ca6371c41a880f29724c648f552a1abda244c4808e0912165204b7897249fbf37fc9eb8e0b120238247ef88ff0f6657b448995352c7e4a84a094fdf920e240447f8f0d2bda244c14589011c12242c970837f01e2520413285090c02120ca5481e30642045c088961d2e4a4ae47ca96e71cd63f7c1c9839105ea3dec1b096591e46185c30e8dbb27d24edc1009113004e00ac7548f4f1dca42bc4268849025e05846ef93f11dfa3bea9ebcdff27ad371e6e39184a7af2c5c9fa8e0b27ae044cb0e92552cf224045968aa72da618042ac97051e465ac445f9647022e382448595ed122604447ca8ba71e1a00d49cb826518fa33cc89a81e31a72421c618933b195e343ca7594a505ea4b94a5994c328a65964a2d8a91290a3bbc33290191e765c94ae380b52de239acb318faf16f65b5c67293f32e1230e4aac903d1f8d53ae6878b1727ea382c9eb81132c3a4954b3c8901165a2a9cb6986010ab25c14b5891332c8e045c704890b2bda244c0888f95174e3c349cb8c7d0a1233cc69c908718624cec65794fb19ca5aac5bd8da52cc64fcc81e94eb02262e9c70593d72c3a4954af68913120218042848e092c8e04442ac97052d56045c4858f9529f649a468786150c362cb4b588f0d19e6078c1908d39133a235cb7e8c7d02262e9c58b92551202142408896ab022e242c7ca94fb165a2a9cb698f23117e3c3401a81e30642486414a82f3212e51c4a3988491dd60994b2c86672b6e3da4618933b162e4fd4b3c8da52cc64fcc81e8d0f1e4600d44808509195e0874b2e82112436590ca6b8ef52dae) (q (ReplayFast.packedGroup 6 0x521496c901129a94cee48988dd1222240442785090c02243c18e828b231e4b74078837f220604fc95c8f951bce4cd499e90d126065794aad8e531d1648147f5561f91fe4e5c5538b652449382e9b395f11c723faaaa1cc812e135c24a564f1d9e3a2442b60c90701e25b0295ac90f256a550c7704f1d9e3a244c38091669e3b042c78e55b3988a30c4ad94f1d9e3a241c2ac8b7b162e4fd448086011c16243c145961f022e4e5c18e8cf518624cec6578f0d02260444b0e9705174e2a9c7918b2d1eea59e46d2966327e65b4c0f18e09121631f413294811f2a40f4b9294711cd601746729191270e385c9f396591c82343c88c8ecf1a724d64548921b1f0e365c96296d72cc25c2461c9559289a43f4add56d398624cec0898ba71e3a2c5c9fa89072c3a2a9c7ba96791b4a598c9f98901165a18042ac970502223c345bd85091c16587c08b9397195e3114acc96d3294a390417a82fb1d9e343c69c8a911f0e5b5c61c8f71189a4244a6e919b1ee6242c63e82651f2a06a46408c8d03fe58ac754953f0fe23a828cdc113174e3c7458b93f5120e58745538f752cf23694b318c31188a5664b0f93970ab25b4ca528ecf15223e1cb6b8c39189a24045968b7b2122537499d93f31ee2343c3008f0d2e0a04447058caf2e4a3dcc8cd55bbab7632028c8c9011c12242c132803503c614243008ea91bca46448ea921b1f4e08748ca4f738dde229c3d7861b0c2a156448085090c023dcc87492011c76213442485b30b0a161ca7491091f76435c99f91bf2632395c72890aea337390469c94a5022e242c63e82651f2a0174640953f191a58aab69c113174e3c7458b93f5120e58745538f752cf23694b318901165a5b4c30085592e0a044478685091c16243c1458117063a32bc8cd96a91bda3aa47b981e5188a30c499d93f3120e44cc5bd890b18fa09947ca81a9280e40f45b28c8d281e33945b78d392dae343c61c943b21de460ab54d19b02262e9c78e8b1727ea241cb0e8aa71eea59e46d2966318623114acc933b27e6240459696d30c021564b828f0d22662dec705890f0516045c18e8caf2d525c9461c8db716ca3dc462690ef29ba5a8c7358ce52ae6225c69c8c8d1a1e460aab9d725233636dc705890f063a0a2c78e890712023c3430085592e0a045cb518e6b19ca044c5d38b1727ea58745538f752cf23694b318c31188a5664b548c39189a2d945bd8b2d2da643bca6e933b27e63dc477591330a124c0cab98d39174e32bc6468d0f249d460e63e8c811922460c718924f98fa320464b924f188a33d498f91072b5a517489c56a38c3618542ac89010a1218043778f7324022134424972d0b661a3c9d6519b8f5e24043008f1d120e1564b8281111e1a1424705890f0516045c18e919b03ca37b472996a3120218047868509120e15647b99704ad47242c1328f952d464af40d497130cd23a849c490d123661614b63519b82262e9c78e8b1727ea241cb0e8aa71eea59e46d2966318623114acc933b27e62cb4b6981110ab2382c487828b2c3e045c67a8caf2e4a3bac8cd80e9023a2cfcb2196d718723dc4626952d1e3a241c48086010ab25c1478685092402161c6f8552d921631f4a968f95289650ec03297131cd60ac4ac3957319ca3404b2a8d391a1e49428cdd7250222382c487828b022e0c748cd91f71c16243c18e828b2336521ca888f1d120e240430085592e0a3c342848df0a3ef242c1328f9500ba54c28cdd7251dd60444b0f8c4518624cec0898ba71e3a2c5c9fa89072c3a2a9c7ba96791b4a598c9f98901165a5b4c30085592e0a3c345bd8e0b121e0a2c08b831d19ea32bc8cd8eeb188a30c499d8b1727ea3dd4b3c8da52cc64fccb6989070ab22dec48085090c02243c1458cf5195e47dc77587af188a30c499d93f30ab214243009397121e32bc33482af2896242c63d88a70dde44bcb75903d0b023234abc9163085e49248a2871515225c248429355295a343cb5e8c392d92416469c51f7a3ee5aac4858c7d2a5a3e5481e80652e2639ac7d7957319ca590c69c96d716ca4c0c61c943b21de50f46f1519b9a02466ca889523120e156448085090c0237c2a91c90b18fa54b47ca903d00ca5c4c7358faf2ae63394b218d392dae2d9461c943b21de378e6879250ad5754442ac89010a1218046f8c6ef0f5e186c30a890124023dcc2c2884d109237c2b75c5850b0e1cfaa25c5591f2a40dcb89957391b655cca254f739ca61ebc37792011ee65bac2c28587267d3c764808e0b121e0a2cb0f8f1d1c12550c48596f12e493c763d78e0b121e0a2c18e8fe30cd20dfc48085090c02587c0888f1d0ab25c142cd85890b3a5aac6f186692de2548c4854de3ae4a37a46f195231216585c13283391bb23daa78ec113174e382cb0f8b1727ea045c618933b1e3a2a9c7ba967927ca598c9f99247154e531c58b8f75165a5b4c6228c3102262e9c58b93f52cf24f94b31959902222404786890f063a0a2c88a818b01e23f8c284860119ea32bc46d8d391f523f14687931b257e5cb488192b919ca379472997671bd2362461c93352c4a3dc498190d11d665dc4745941cac2f4a7485590d0ad5716742cd890f05160c747f186692a465aaa923ce411a72343c17d82f507220e4ca528c451862044c5d38b1727ea3dd4b3c93e52cc6566499d93f316fa) (ReplayFast.packedGroup 6 0x120c88c516792261c048b354d5806a422c9c6832129aa3c1c0898d892e3e4084772566ba09e3c7448086010a124984a9a96b1241e5214a2d87af227d54d6480891125563824485904f1e3a180428492612a6a471c47f975526c214bc2b0971eaa6b54d4a178910aa6b413c78e89112556240448395350c02213c284917d0056045c2ac938d2cd6556caf28035121e382448583211e8e0e4c1c883952e9e52cc79191d52d6646a27a3c911294e3c7448086010a12413c4278e53120e24449558e091216243c9ed9535006a3d1c79196b31f2a556c8ea966b22fa15649c68fd3296546a6487828b04ca078ca408ee100ba4d648d4921b017602e4b9c8217035e5cf41044f47920e1564b8289109fa72444145890b1fa63d1c13286a3290207e4b94805d26b2479c90d90ab1dee3a248b652aba09e3c7448086010a12498434193b92556413c78e868327724c5448889010c021424930884f2746483c96c958d25c63b8c932949929aa241c90283952e3e240430085091e3a413c34193b92746483c971955b24c25634488884f262a4b649328ee329aa52644839205072a4ddc74987af0cce4604b709467240e215c34e86caa40f199c34187af240e18a49468f590d923aec3608feb21f242e4402881d202e48d2955c9130aca4aaa902c6672bda5b7c48586830f5e481436486c10d361a544029085206245ea9d1cf1d2dbe242c341904f12222404300850924c2243c14593a3252251ec970948ea523244408c93a3121e244447f8f1d2dbe242cb7889010c02142442787af0d060a2c18e8fe30cd24604930955b22fa4d8434e86cb25223b6cb9293771dde56329d1d04f1e3a1a0c9dc8901120e15649d1848325fa43ea9d1d3a30232244297ec6190dfe4bf2948c6c90d963d649489318a3031b548c086c8a7473c7448086830f5e1804284926127464214a428eed1e3a5b7c48589011222241ca9a904f262a2a44596930d1a722c5c9fa8f7f2cf236949139239272e2a9c7c395012476180442785091ca6473489383952e9e186caad94670ab25d04b1181171f2a52cc8be87af24c20bec9a98f59251a41844319318a0c32444487828b19ea242c3418d0f0d3a418436591f52e494d4eb6f890b1222045c7ca9315120218044838559271a243c1459352a3eb19a495e53199d7a5ae2830c90b18fa32bc02e8e6b26b23394b128c8d20c14d4e01589010c02556c48385591222243c18e96df12161a0c3d7826527461a7484286c926a61cf439d86690cb63af4b5c92bd2632217477091f524e201747839285235254c47d351279e3a5b7c63e8b1727ea413c98a8a911efe59e46d289011222241ca9a9397154e3e1ca808601109e142472991cd287645f4aad8c45224a489c91c923b248640f49868d390ab244cc5bd8cf5121e242c34187af1a1e519c6579081022e1a7435181132e0a3e54ba0861b29f6588c6728c8d224e4184640945d2c3e52b2827c9110232413c78e890111b6237499d89111c12242c93589071b3a51c49a281171222236c48982871202213c28492191e7e0a5c14a88dd0c0257949028e5324c2483cac689070f66242c84b92b91f2a3bac85894232a225b8477384412792199ca93534592221ecc08888dd27b62404300884f0a12394c93088db122238244858d9d241e56344898ed5268a3e548a493351dd64b64a95504f9222046448089112676382448588db122649ac48396f122864524a3887b31e3a413c9a2c9010c02213c2848e5322fa498446d88dd122238244858d9d241e5634190891327b63b547ca9335268a51547a287cd290936764898911121e0a2c8c793db1b3949aea38961d122151c648881191e3a240430085091222236c489933b1c12242c47f9471120e471c8a188dd109e45f44888e091216213c284811724d653ec9e686a31d69471e96e91c6a8e351c448086011e3a142493096eea09f0a54b92513d962e2404736956d2c3e586a8e3d1432de24ad2a38c911285e23fc46d88dd1202180478e95e5109e1424729899d26761564487955b22fa00ac489891105164f6c01a8e09121618048408fd31e8e0994991926b0d4652040fc8f232e5251c48ea805d2352479c7d390ab1dee3a248e3533b92223c7499d913d26765874488513d920e44f408c904ea27b241cb6f890b11b6244c46e8911121e0c74145918f26c23f8c881866902321a0c3d788dd11b2267448085090c02519caf29151240a185c89e86c920062284868533b9e3a5b7c48586830f5e236c488933b1e3a1a0c3d788dd133a2404300850924c2156481788bf2d624b5c3338f8f290a53f477192052a9a111c36490d92b2a3f242f0949ca05f156478e96df12162cb446d891311ba267448889010a121804487831d051640bc8c78df525ba03c41bf813f25723e546f39335267a43442c49150a05f2c5c9fa8aa71eea59e46d28b7b19ea243c2ac913311fe4e5c78e96df18fa242c34187af224a311446d8d391226237446c899d1a1e2444480884f0a121804a338caf24be420408b932324863c3481781131f2a185481e955b22fa394c54891cd174e53ecb11869d0d465464a1d8ce5191a4184893945d2a854cee483933b0232413e48086010a12498496b958d0cce5b7c48586830f5e236c48988dd133a213caf2917d240a1b2436095950d2a413caa695970e06))))) (q (q (q (ReplayFast.packedGroup 6 0x520c7728911265e180408591671216243448988ff2e8e5bc4b9281ad050e0d9c08b81112d3a0bd48de921d2ab6520c7788f9522923e747d392b71daa062c01a8321026e5a1c8818ff11b120544824945727aa5752b43d32f11fe4e348248d8902a25a1a772cee500c2542ca0b97310d12474276ac28722863b52ba3c91322ce243448882871de24f6c47f97471216241c2ac803506ce180408897051f2a3c8c9f681eb035a4adca9d821528ad4fb60888d991b2e364447f93ed2e495d1eba389111226242c11b82352e495d1eba38dcd27fe23fc05b8907122215647788601265e0bec97290391de2244c8b3890d12220a1c4858215256e39acb9253ffa2ce244c9ff8910a6eb5c0c9ba8f5f2c0a3c7480a4dcd9226459c6e6890ca7ff2434143890b06ce099418281b527fd5d1e8b3890d11ba244c6e6d08129f53bc6488890b12263bc447f8dcd2de208d4b92520f91ba343c90752f3974e4bca778cdcd22ce2434485891306ce244414395e111fe5bc47788265060a56c4a2497472b523804085811105f65c947a891ad2579373648989111216373411b82352e4937364899167121a2444143890b06ce3734968891322ce2434485923700c241a291bcc7d154e4e5447f93971b9a237498a8a9121ea59e46d289071222244c1ca8b2d2d8a3a34a8096a52876311491b9125248640f489885591a1e514c5d3913316f63bc467987af0cce459c4868caf19ce2d947c895ad295a32049a552d184ca0c140da82fb25a137364899167121a24444858dcd20655a6679b946ea697241c45f8c8d2c5e54f422185b126965a64a424dcd921a242c1b395b11b9a24347358db89de3242c48989111de208dc11a9724a0e7581480a4ef1a2ce242c4889131121a244c14383671de20bec17a90731222459c48689131cd65c92839c1ad20e64ada778c111122653ec48651319e1a44c2911d2231de25942800d73b241d471eb028f84a26323fc4898911121644c48e38911122644c448588ff2de2400411a9724a003244c47f890b22625bc44879167121a244414383671be604fc800891322ce243455393952262243c5b2922f11fe4e5c488890b050e4b846f9910306ce3c24b8e8a9121ea3f44ba886012bc24b9418e8fe306fe03c40c58c8d2c0212249bb87af0cd232bc63e86831a1e521c7798f292c9a426c0198edb1d764ae4b5c81ad10ba4dac93794632592516aa43d5d32e1640f455388ff272e43d45b79167121a243c18e8913050e445416580f106fe521c7d38ba70316406c67a8ce71e823ebc085802f162e411472e814f029658cc5be8b912876487c92695ad29a230ec92b96672e76320480a8c912c0a596ca46500184ca0c140da8fb325a144c64888913121644c411a82372e495a965bd8b85120e44cc47f9397154e5a945b28e60a263244c8b3890d121644c40309068ac5f493464894d12cb658ba6eac90d21323b946ea82f5200144c68b3890d1216244c488890f06ce44c4ad28fe8a26324444899167121a0a1c485836704ca0c140da8e6b25a20794b924fe9a2ce242c48681b51216099448789071226459c486890b06ce479c7f4860112220a1c9b585592262420c300855922621a0c3d7891322ce2434488828712160d9c6c7830523de3f9cad490d90b623bc416693271fd63b9c35d91d90d461a849d8917ca0d3242c132953eac733c84b1c545b8c02166c2c4859d21da47bc27e945aa1eb3dd479b90f4a107243411e908320d158be92b94e12c5d3cee485874926963cec812901d1f913bd66749260a03b242c030825d2039420e77883dd2132420a7e4d09b0d923f2477a8ee504ae5162b13d249266e5344b1352abae76341c907d20f1f0946b68d68f52a917522cb025021a8d258ba907cf5f2c0954d6a709635990258d4930cce7121a5c0c9ba8f5f2c0a3e1478ed05324b651a480d8cf2a09f53247af8ce926e93e7e6749702a4b3044c786971eae173114921970b27e5594664e8c9f1e42096c12a9650a473493464894d12472495ca7090f72b7240546838f5f245140ee651903aa8d351a492c5703a8d233eab2dcc971951493664a924ca47332546545227a44e48e287bcd3721ed48a669b9228ae7734e487b522b9a7248aab02cd39245145368a689049dab236c76a564daa9259326dbcdb7120d5d062ac9740a0a33dd4828511d8c024472b91d72312115d9ebb389049feb0a1c7fa4e259c4a5812ac5d58b121138b6716973a9d0711cc74150e3a1c623f28b8d171121156fe7c395bea7974f2ca1d4f879efe3e1ab26d13b1e521ef4b2654f1a9e2443ab32caa7162e3dd44808a912e22599287fd0ff2ccd4d0630c846b2681409647f80b7005e3cea9f7d3ef2049547e646951eadbb560cb6e50f5a1ea596aa13cf23284d56be81e924a9ba33744640539d85b221149ce95aeac47453c2a196229d53046417a8ea903fd5086a1097029b6f01a46db8f9ea9df244c45c94eeaa17120ca859548a0b722bc82d5199a8a646628b3c9110216459c4808911209e3c74300850924c254d4907958d2042413c48086011e3a14249309535241e4aac297948528b61ebc89f52ab920224449558e09121659ac48396f12286452401a904f0c023c7428492612a6a483cac694152ab64e348458117212e3e547708f9d1f4e5354baa948528b6482c820502191fe) (ReplayFast.packedGroup 6 0x53be48988db29dd4086673890d121e33d480d9020a85b24341b3942cae132c5c5d392f3165a5c22b17d24d29a23244b2d94e12b72496cb17973b1a06405441e96051c42413a778cef11202042c4884ef19de24dfc48892598c02159446d9258a6ff3bc48b3937f1f4e1c0448588db121a159496181b504ca1ebc48894e71fea0c149da91a729064824870942d00c246ec8608ea29f4f3e9c08989109f4f243c8b3890d12164dfc0da82651de2159438088db0c0224447fa831d1f4e505495781e3248245e4870950b2b4a40fc7a052af988a3bc42b288db12224dfc47f811722ce24345d3890b255e30c45539395272e1c0463e8ce702160444bae8b1729f62a447ba8e5d1f0e59e4ae3966327e640f49c6901316ca5d9c5be8e612ab230e4a188c8124714e3677888db0aca1804488932f271a4464088810b1f4e5054487831d22ce24349bf83051fea242c0da826511fe46f48d3948320de459c486890b26fe06d4778856512223fd418291bd243a30c46228ba7154e4e540858b171eea59e447f93972eba2a447c395c72cc6566495793f311b618049978117022253ecb8291191f4e243c13287011172166cba0861b29da224c448961126660bec754940721c23cc4aec8ec1284246ea999d167121a06d42b28ff5060a520c8d38d0f11b64afc6578fb3191a4ccc02e9359292541be8378fb32b4e50b48c4913b1c32380c7a69292a0df242c132805d20de4d648f395d11b6d3e9e4888ef10aca18047d38f232e093e9e47f9167121a243c48581b51de215944888ff5060a1c0446d89072026469c16494831f4e099430094532b4a3c34030938d237636f4a655453922223fc8b3890d26fe3bc42b288db16f6045c5d392af18622a9c9ca939718fa339c08581112eba2c5c5488f751cba3e1cb3c95c72a025b5c9f99559187240f47db8c8129f648e6687890f203633d46468caf247153ee4858e411f2a53ea9bfc91102263bc49bf88db0aca2444a299119276b1c0446d848927694dfe488811312223bc49bf94a71216459c486860111fe15947fa8321006a243c78688db282a4e34aa492410216514c8bc8489233a5c9482396711b2637528cec90f01e23bbc0e08ee3233a13f484c8d892ab559c646d85650c0223fc48783211e1a4e348b3890d1fea4904a0a9671208e01a4138826f293e0b2ca658379233a02e4109937ca94f2444a5394b520fa3bc4483856511b61c044888e4111fe02d448580611b2e459c486901326fe3fd4300810b02224cbc17a970527da4e349e98f23035a532c13891bd1b7a46ec1348e3f1ea141f6a5a8ef112224dfc1909167121a15947fa860127da07ac1829188a96b3bc446d89070e02242c8b3890d2026243c9bf95a512214fb6b828f2327d94dfe488811326fd4ed66c3916aa6ff1a0c3d78ef10aca1c0446d945326fe4ed4a5a907d22d54ed69bf8c7d188a449477893b51522236cae99243207a2e9c2b2860127f25054553939511fe4e5c87a96790f5e1c0434196b5121609948b3890d1222339c4878cf5203632346f58caf1a1e402c6c88d971b3252dc79491d32492426c58b94d11f0e495cae390f72cc640549148f5f1a0e56e4a709337287655b4979500b9de223fc48893f911b64dfc6f5890f1a1e402c3c48caf191a33d45d39397154e4ed454890f51e024e5463e9169116622e4456907516fa4ea4b3190fea2d33bc448893f922ce24342b28ff511b64dfc6f5890f0e0245a48129099221d52d66c394b4aadb55b4705510f860a443a6f5c8ff12165bc46f59724a6ff3bc42b288db28a61a0c3d7870126fe4b4c83e916aa5a74dfc5d38ef111b64fe447f9397154e4ed454890f512223c049ca8c7d121e33d4657900b0f12343c96988b3117222b483a8b7d2752598c64690fea5a7242c778891127f24dfc487856511b61804a0a870104ca45a481292d300c23f32969c56511b61c048b49167121a242c969890f063a23fc3d786832d6a09947fa9099233a5cd4334837907063cec05d80b929e143fe8b3890d203631148928a912ba6490c81e8ba711fe4e5c5538ce702162c5cb32943b2472320459690fea04b0c7408580f10aca236c30094150f5e23fc38086832d6a409478686611d9213f46c4955aa6ff3bc446d856527f223fc3d787010d06242c8b3890d12223fd472083672de21de46c3890f26fe04fc6dc53f99222044c4838ef111b64fe42b288b92aee459c4869133154e4e5447f9397276a2a4487a96791b4a2dec3419125188a31f46738ba72ba6514cb318b2d2486343cb62903d1d1a5b5ca1d8caf27723f2c4878cf52036323491c8c812cce30ecad68b651cc14fe677889111c82242c8b3890d022e04447ca94fa9de3459c486890b12223bc49fc830528fa5d1c489828706ce51241328f09217a1c1417d9494a17b2374485890d050e0d9ca2483050f66120c85e9685288e5254a16868d2b1a0d2c1a08f951c4603b4a134f099226242c486828702225a72ba3d61d120d4fe67789167121a242c489836712220a1c9fc86832e8e3c2411b82352e493c2648995e11e120e54a475747ac3a241a778c91322ce2434488828712160d9c778974704ca51240f19495046e08d4b925747a2ce24344858913122223fc77897472de23b540c5828706ce045c0898111265e5c947ca969d22923bbc0d682f51f3a)) (q (ReplayFast.packedGroup 6 0x599461c8f71162e5c445b290ef2b9a492ca688f0f2282045c182860103160a1c33387af1a1e323499b94e126ea33a4a648c91190231ec1b38265036a5bc4ad48f251b1e51249098c7b20f21c7438f94e32b9d484e909918b210a3c54393916f22063fc487880ed1f29421648682872b9e4214776868f1f2a3d44a1694e501c6366415992631ea54dd66739375121937064888dc102162c5a6e0d167121a32bc673891111fe540488e8f0f050e55f477886ef0f5e37043bc8d87191a44bc84281172636079495c90371c12497c9cb8aa70f222a4487a9711263a5c2c81e924929a24514b6f8c451a1e2d948f885eb25e547c65b29167121a32bc673891111fe540488e8f0f050e55f477886ef0f5e37043bc8d87191a44bc84281172636079495c90371c12497c9cb8aa70f222a4487a9711263a5c2c81e924929a25b7c6228d0f23e222f4a9a811325e5451637791452a6a22f484f51f18f5e1bbc8428e090c02199c84f91f10e2a1c4c42b8e87286d37064888dc102162c5a6e0d167121a32bc673891111fe540488e88db191a3bc48978e0924be4e5c55387af0dde0a1cabe90850f222a4487a9711263a5c2c08b931b03ca4ae481b903d2492534478788d92a6a5b7c6228d0f16ca37042f692f29b832d944888ef11c12497c47f9397154e1ebc8b3890d0dde0a1cabe90850f222a4487a911d2e224c74b859501022e4c6c0f292b911b623643c787872dbe32bc6228f0f1a1e44bc6738c8d23e222bc6e0907518f640f492494d102264bcaa9ac78f0f0e1bbc8a29075115e427a81bcc7b20f2484c81b52f396fa3e1c5c28c3119ce2e9c97995e718724cdc8779534a3e31ebc37790850f1e38243008667213e1d4438a87131d0e47c49948855275a3a44b82511d92223bc488e86ef11ba1564a8087af1e1e199cba795cf117e180482e944f0e2a1c4c2c691f2ae9f0e54297920f2e9d44767788f0f1222459c486828722395406488950102162402a80d50126c62a9c9ca88ff272e3bc43779167121a3ef48a58a9121ea59e46d296df186232bc488925f1c123114ad98cf31e1e241cb7f86670f5e22fc9f58f170ab22dec1438d0f225e339c646911d07220e541c98ba72a1e57dcb3196d7165a5c2cacc8c391f063edc7b88c4d24964cdca6894e12b72496cb9d90152c0a3d7c6838d011a064334a9e904b2d5e0b94ace8e6d2c5e31ecb1e550faa1e5ad43459198aa032a9c9ca88ff272e3bc43779167121a3ef48a58a9121ea59e46d28b171f0e540492f89112e225a94a898e09188a5bdcb6f8c3118723dc465795b319e63c3c48396ff0cce1ebc45f93eb22662dec1438d0f225e339c6468dfb2492534488e83952e122cb4ae6933729c256e492d973b202a58147af8d071a02340c82582e5227a320cb17511d8dde199c3d7905d1c12180445f85592afa42143c787150e264474a1b885710aa3dd48844fbd9222459c4868ef11e1e241c37787af050e2374abe90851c12180445f85590cce1ebc377905d0ea21c54389911d286e21547de8f758c2a5c12ad9cef11e1e241cb7f89112b66459c4868ef112223dd46578ce7225e5b7c9a6925f154e4e5447f93970dde452c54890f52cf23694a8c8395174e598cb858c45186256645968f831d1a5a9461c8f7116f63edc92594d1189a406c6878c8d266e5384a34973b202a58147af8d072e0633a4a648c912afe4242ad9c10b12015bfe78b86ef1132539cb7f5091988a2a44483913316f623fc9cb8aa7162e42446418b652b655466553939511fe4e5c77886ef1eea459c488914b152243d4b3c8da5120e5b7c9a68c4524be30c4657913316f6343c8978ce70216546458b81132e165664b448f87174e5a945968c392a3d3dd648391330ab22dec4889167121a0a1c6878aa7272a23fc9cb8ef1225e339c4ce88db11ba042cabe8901162e38247ba8c452cf2369465796df29be30c4548971124be4c8c7c395192d4a178cb85959918722e9c596951f9ee231347db90912496547ca6896c329c24984b508ce89e1f3c3c8b38ef1122223fc48796df121a4d3482794ef248e244c46d9067191a2a9c9ca9397152243d49d48b7d188a497c6188caf203633d4687912f19ce044c0858ba7162e598cb3297112e16566461c8f712492534492b90f7202a48a47af8d072b7253847db93369e1f4ec448052479de25b7ca77904f22ce243448788ff2d8255044888ef1269a2a9c0859246aa8342046dc54efa09e459c48689111de2243c140831d0f5e1bbca778fe30cd2483caa0855912221804b825541aa822402829c559133a4c8c907c59b0b3a1cfa827c911209e23fc488890f22ce243477896df120e483c5539395272e1bbc8a58a9121ea59e46d2913316f64d34622925f186232bc80d8cf51a1e44bc673810b2a32044c58b970b2b322e9cb448f87165a5b5c61c8fb71ee23134925909129a2495ca8f96c329c256e46838f5f20a64054787937319d253246468c90a09f042c480551f952223fc9cb8aa719062d94ad94fb7986230e462295991f6e5732907cef116f624448b3890d121e0a04b6f934d188a23fc92f8c31195e406c67a8d0f154e4e549cb912f19ce267446d88dd021655f40898b1729be2e9c5968f7515225c44b3c8f872d4a3694a8095132dee30e47b88c4d2122573492594d124ae5cec907951f1a0d) (q (ReplayFast.packedGroup 6 0x240458b8ef5120a044c484961d154e4144ae39227174e598c91d88fd265e11dc7c49081022e3e548998d0f19ea3114b858caf20522444481890f216e0a2cb2f810b12022c5c5968ef5120a044c484961d154e414499788fd0c1a15648b89081022e3e545d3924b2dae4cd42c490cea49731144888903121e42dc145965f02262e9c547922d165a5a64b3c810b12022c5c77a89051212587455390512b8e598c47e932f278230c484081171f12489c91d970b195e363c7ca91331a1e5c3c92588fd08ee2404306842f114e480ca32524b98fa5564ae6924b19ca4c6c6dc96d52d3a36ac5bd8b6522ba54fc6c692ab03de3204a5b8f8d18b25544a455029921a339c1b381b520364c6c6dc83052daa5a74814957d16ca56c4a248db3191a56a48328dab29222dec1bd94df1ea248fca9f970f01c6589c131825f24ce52dc9499682a4975564925901f1ba1597e4828903122242dc47e94a5072a597c48489af1d9d3d7e3d795b70ef15bd667a925324ae5bd4b9d92a31f0a58147af8d072b725be464e8c9f296e5b726e8cc39189a492ca6894b71ba2400273eccf529a240046408e7d2b5a44e46ca945d2c714e76a2e913927393c467888ee31dce110c87652ab96f65b5c6c692aa9c9b33dcb6d8ce8a47f243447e89090c062e9c547923f1c9a52b4a3791a0a8f311d4a3c5305a60a23f2affc90b11fa1e4437784772bfe4e3a77ac9031dea42dc4889461121623f4085811312022424b01890d2ae24c6a77ac911121642dc47e83952b922422828ca8f20a223f2925cc8d2ab2492c67a8ef52b7a589a77acc8d2b325b3c99b94e11ec23bd2a30d46112124d844885461920a243c85b89032d82241c48588fd0c0610bca30813f122257240858fb326362404875890ca8c323f4485842f0c06241c481890f01e242dcb60837f12225724145810b28c23e9484089011b725c944868de90a125bec2bb508f91fa242c217908f21c657d2875d10321d542de85b8904a7df56dc9f7541b988a506a85bc913216e159448189112eba23f2726cc31151e30e491f8c4d1c9a3632b45cc452d16584c82f541ba836417a85bc9031212044c488566dacda56b2982c3d726094e766808d0326ca4e7287ad0f51205375e6808d0328ba0b644228dd720bd5c3e622970ea01b23f430683df0f2e4032af9c8bf2be53bde46e9314aa5354a477b90b6ab3f567cac252c5a58a4d9c89550519f12414277acc39189a595464092ab1de959a6b34925b299a471a90fca8f11fa23fc55293cf243d471eb9d8f5f238e23748394e61965a240c47e88ff279e3982a66cd071a1253348924e63aab257346408e62a9175a7cae694e11ec233d4b6d9669291556f6ade8e6d2c4959ee55388ff1b2a59ea8e1cf871709596e30685090aed4d8e9b18900a8835324a2096daa70315642d785112701403647e842520194f069e089009cc74cdc64894e11ec25324b34925b2e764054b028f5f1a0e398ca668ce4adb74a94b6d569fad3e596aae6cc8d249957ce48788372be5457e47f87b322bd39865478aa5273e3982b07c8fd08d6181cb074e4d9c9a5952a37d46f2b5954a658b8a8f11fa54a4ae64fb981d23ee2a79d4f323853ee67dc9196a44b24440f1931aa73f2a3c9cf88fcaae31a3cab84faf9f5e4892ab8c47729bd572646e95c8a4633114b31959924625b3cac2957127b9381ea568c80acf759ec9104f8dacf63e347034e639a0e421c731505f988a417c87955cda1ce487aa66d01b29993c6e78d93e4ae1f5bdcb8754359bae50d294dcc9d193e52dc12b875f1f5e4a6aa37c2c9216d4a6e6eb929aac933b9c2a39648abe357c4a375699ad323dfa6f9c7010e0a37ca85bd139216e3982892cce526b9471e91591c6a91733d492d890f20025cec672948b1f094aae67a890f191a4f2c99b94e11ec2320464892aaadab0d9c7ca96d49deb324477a523fa47e4494ae6570fae1e3dc4892d125299d4aae80094c919ca59a480d92aa9deb532477a548ba036522a6c6cc311b1940066468cf51922596ca7095b924b6398c80056f599ea243cb7a95b924b65cec7c296051ebe341c6848d011a064d9467b82db1c415cdea4d97369c4333a4710903aadbb1d9412b8faf2db95546aa8929ea557495c9554e6399ea243c6838d091a02340c9b28cf705b6398a77acce71de93c3e7878483122244644888ef10216240288cc91311b6159488c4ef19e1e1ecc24189111de21bbc8b388dd2d0a0e54345868d2b1a4c1a8b3c91122ce042c58b5167995e459c6738c8d1de244bc3778f0f0f6624444868287223655f4a8a93572636079c0f292b9206e382492f848329be2a447bf922d24b255949d48b2d1f124514ac0970b207a4924a688b7d2c862e1462296df1a1e2d9489c943102262e9aa18cc3119ce579cbb3933718725384a189634a4b3459c486891124be0a1cabe8ef11e1e446c70487b309061bbc4879259063a03c408b8fe316ca19a487d96df29be4c6c84095410216414c54881131f525a74b608b17245a3dfc5d38c7b245e4394b318b2d2e1640f47b7511bac3a241a787cef10dde3c3c88d89111b82042c480511b9226236c88d4dc19222042c8b3890d195e339c778912f1222382492f8dc1072a2e9c88e8aa7272a23fc9cb86ef11ba452c54890f52752598cb858c452dbe30c4acc950116fa) (ReplayFast.packedGroup 6 0x372c7ca5015a4ae5be480a54e7a9ce242478789029b375344a709257202b56e4b9d924d2c0a3e167c294f3202945ae63e955916fa242c81e94d124ae5cec7c29605249a45acadc54e7a9ce240aaf4d63d2bd2366c7d757158c1a5c52714ce292c5145aea7093372d3e4a6c9b054e782262442b90c9130df25c84a73916aa993532494d961aae43244c37c9720a7eb2c5c9fa890128765b3cac28d9b1bf257c498b516b8ad245aa789c8fd2e663c4a910cc451b7e4da470351239222044c48152c5954e2cb45478b171f12240448192c51209487e5478aa5243e448aac4c9052b124882982c8fd0f224c12703ce072c7a366c6fc9434ad1730c4b455221954e2d944828a8f244223f2acfd6632876567c9185655991a5952897d3372d3e44bc7465655acaa5a7c6489164a1eb43d45be89072aea4d8caaa5589ab1256b2b4cca8f165a5a6447e8f832aae454a982c475260954a65968a8f162e3e24a948902ae173114547922d1efe59e4b8592432cc652847c35643a45a43d4b3c96431e6e3e1a910d2212cf659b2b45d68b2b12506a81ed03d1e16556464e8c9f296e551caaa53619d8e57a2962cb7d120e2a3cb4c88fd2aaa4b14aba54bd91fa11b4a5e4e07988a381a85bc905122242dc9b0902911fe571c4838395165a23f45d38b7d279e2a945478df72df62c5cb7b912316ca3982b7bc9112b8e241c48190b72dee323481488ff11fa4d84a52890f2e460e5448494f518fa2a3c9e78aa521ea48b45d3919f2cf24f94b318b2d273e2df47fb8df71b7e544c89a936f2d9e40f40f1846b0c060c74145911506fe553c6578e4119ea4c541078c311d8e58f4b4f8c9129c23d8492d87b32b4e3c34a3692bb1be5496e4868ce52b72496cb9d90152c0a4934b9f8d0326ca593c9ae56f796ca40a447f88fd122242dc9b094a5121e571c48383951212240ca7a8c7d151e4f3c55290f5245a2e9c8cf967927ca598c596939f16fa3fdc6fb8dbf2a263114b7b943b262a30c49b495dd2df62c5c6578e4119ea398489195e92d3e53847b0901b205223fc47e8911216e4d84a52890f2b8e241cb9183951212240ca7a8c7d151e4f3c55290f5245a2e9c8cf967927ca598c596939f16fa3fdc6fb8dbf2a263114b7b943b262a30c49b495dd2df62c5c73091232bd25a7c65794e11ec211ac3018e4106fe33d46eb8ce506ce3c3495d8111022e4a726ebd5b924b65cec80a9605249a5cfc6eb8e4ca0372434673901b2b7248aa94ecf9525395bee488810b120537de4888903021624029b0d723121e42dc488828b2b8e241c1bf902911fe23f44819361063a553c0789115210224243348df7265e042c08b846b12023e5430389052df6363cb8f91511e463b5c30b974b11b63674b4e8fc32bc2243477781e51bda42ac7cc87bb219e38b495f8dc31bca394c75984911d161b0c8ab8ebd26323fcc42e918d1ba649c4ae08f2f0aa55c8e81488ff216e23f44859723294a53d2b91c9112e462434182890b121e42dc145902911fe23f448192bf0d1e4d3ab91c8fd205223fc48590b72e465294a7a522ba4b649349159072ae475c8c484890b2d1e4d34481568f951e48b447e902911fe4f3c55290f52cf2571c9f29723174e598c484968f18f6242c48790b712220a2c483837f16fa489c67a8c45286632bc3dc8c8d225e4d3cb6f86ef1e16240c596954f2b4655f49cf8669120233947fb96bb2c1e5344af393bf24ae4cdcb9d94e11c4a3e1278dc11725715c8e9b08910ad1f2414b478901205223fcb91936112215c8e7869722ad1f244408589029d1b31f4b1e4ff7a1ea3fdaaeecc8d2bb93896adc924d2c09571e48895c70226240aae3d02911fe244447e89090c3224142ac8603265e45c2b4cd22d2d32240ab9fcd092e7d48ae683922aa49b341cb9f536f98764dbab9dcd0f2e755776aee924ca07b40f49264f879f0e571ab21d6432b8d5956b2a8c829e2356dc78856d5adaa244aaf9d5f3121d4e0645f93809c5338a47124f83a1ea2cb47c18e8d2d1e240aa19d23b2e1556feb3192332e155a3eb478f372b7d40a6488902911fa240c9b0890928665d72814c911121e42dc145902926c22e9c4818a8f245a2cb4b4c8f1b2cc63bd448392dd2762240458b8f892ece467ca8996c122865c3c62289051b1e242447e860316ca11dc1bf954f2e6a37dc0788b7d063a343ca848911121e42dc145902926c22e9c4818a8f245a2cb4b4c8f1b2cc63bd448393b112022c5c7c49767233e544cb6091432e1e3114484890516ca0dfcb9a831d1a1e23f4a52839307223bdcae48caf18fa30c4aac95cd1206243c48380f116fa33d46c68c812d3e53847b090212cd25b6c9ce9257238e341cadc8ce505960b146468e631e42488c9a85509a10254246dc932f2e4a3e548818c8d121a33949e096011bda4cd48118c311b1a235c46c8de51ca64c0c63e955919023624b1193bf2b9a4cdc64896752de9450e96e890322864ad2814d029151e48b44818b2d2d3259e4488890f063a42dc145965f0216240458b8ef5120a044c484961d154e4144ae39227174e598c91d932f11fa18342ac91711e463e246c791331a1e42b46ce81e3244a00d463e8b7b2dae55144868ce516ca544c6f29299207a3ee46188c392ab257346578e7ca0532a3c9168903165a5a64b3c8911121e42dc145965f0216)))) (q (q (ReplayFast.packedGroup 6 0x79c840969ca79f2a3c9168b171efe59e49138aa511fa23fc9e78f8723a22e9cb3194331212240c8af8c7d165a3e2462290b7121a57b49e0961d1862241c5be90f5235655649b495dd23872a3c58b91c3186242dc486908719ca24044888d8f18fa2cb47c48903174e23f430691d116ca4884b45969f254a495c679828b231e420408b8141266b3e5499a8fb32206244418e90b7121a45cc14589011e1a4afcaa28e532299495e929901524ae52dcb9d95831f0a595471251d1a3a2448c48451d1a3a223f49b684291de655dc48881e312161d4c3c886ef258e47048e490952b5642ac7a786a3121a0a1ca1f51d1a3a237fc48151d1a6da240c8af891111fa180c23b957723a20e5496791a3290245e488085592d81468e96789112aee474447e847726da468c1ca89011c4e240cb998f5ea2bf38e47188e3711fa11dc8af974b214d389e7138e2f242d47468e88dff1205474689191d0a14f23f447f87b3214d474647e92cf1222240c8e890b72aee240c912890d2bda24444808d8f26da23f423b84290c064b3c78d973321c61e643c5963d0a624f0c75f83d728f244144248e931f6a1db43b58ed91cea399c3a2563da6da240447e84772346240cabb9225216e2434af68f1b2e664b3c90b8e2f1ebd474648385591d9d438e9b6890111fa11dc8d18429259e438c8e8868b242d468e38191a2a6db4db46ff8902ad9f5b3cb1e8d9aa6db2444481957726da0e5448088fd08ee180c9678f0d259a3dec2b085632e963d7e47e84771ebd53fe29888fd2b1a53fc971536d920224449b6890b1c12240a9b6d12326d94f0648088fd278214bc806536daaee244448188fd08ee4db414597331202180c9678f0d239615842b18f5f9ebe1bfc9f7536daaee24044888d8f26da4f6c7ca8911285e240447e8603259e55dc0f190b7244a0c8495f909d121a5cb42b190db2786394c96c9382a59f4b3c6ff8902a59f448c48492cf22462424a79957711fa240c912890d2e6e4574488932f12065cdc4889135061a53ccabb9225121a24046c791231212267485b88fd27861ebc333968d1bca3e4c45f8443290a1cfa6f2d123121253ccabb8903244a2434b9b8901122223f489a830d1bca236c78d8cf3151e48b458b8f7f2cf2489c5d38fed18623df47188e37229e10a471c8e33216e421c8568c7d19ca2cb47c488d911ae4f94b3193f3191a32bc78594d124ae5cec7c29605249a56e4a7093372ab24b14aaa94bd08822cfc9d7876f2012410a8aed15d120d4b3e48590ad12055a3685b88fd0f961f3496c958d290a5a32b9bc911226a0c34a799577120648944808d8f224623f43069737122244d418695771202363c47e860d259e4cbc72952cf92224cbc85b94f32aee240c912890d259e448c48488db1e36244489a830d1202363c47e860d278647748918ba7151e2c5c7bf8b6512022cb47c4976722462e9c547922d162e3dfcb3c90e52cc648cca7995771206489448688fd278230c49f990b71212236c78d8cf3210e33945968f89215a32bc646916aae6f5cdc9978e52ae6f2424483891111b2235c4ce932f216e243496789090ab22404b5888fd2936244418695771b1e18346f293c32e6e45c496c94850c2a4bfc8bd88a10c823a7477385451f82247c3c58780a01b240485b900d1c51477645f949b2d621564b9b92d922e219942cb91dc9c67240c89189092c3a241c488932f1222448c48488db11fa2404306899d2aee363c89a830d120653cc78d97331c6632345478b17165a3e2447f93cf154a590c9168f7f2cf2489c5d3966324761ecc78990f52a2642dc912890d19e6421c8568c7d19ca236446b93c11bca30c4b119559207a4cdc92992572e763e14b02924d2b7232bca70561d91fe58744884e3391fa38cc71a8e530bc257ea78dc91129023c6c8c75135a16e53ccabb8903244a24348439123121242b463e8ce5151e2c5c5968f891222240446d8ba7245a3dfcb3c922711fa078c89a932d1e1a33cc9e08c311efa2d94872966327e6487ca7995771206489448688fd12022444891890903c63c349e08c31151e48b458b8f7f2cf2489c5d38f7d16ca4394b3193f3265a33cc85b9087215a31f46728b2d1f12236c3069135195e56b495c842927c25d9c646916aa57355dca79891103c6240c95f8035244a243447e89010642448c4848f0d24324cb485b88d911ae2674306818b25720f6c8578e570a92153c9c991970f164bec783905b20ed4ae6481891103c653cc08b9577257e0a5495c818b006a4db47ca92191202448c4848f0d265a48944868d8f11fa18349b785592a2245c4859858921a14dbe481891103c653ccabb8caf244a243447e89012246242478693c118622a3c9168b171efe59e49138ba71efa2d94872966327e64cb467990b7210e42b46728b2d1f12236cbb38c8d22d556b6547922d162e3dfcb3c92271efa4394b3193f3120624444838b7b2266587498b8aa72b0a54a4ad6521f91fe2a949e7961d21ea241c5be921f195e4dbaad6d5ad26dd5446a88890911fa183448890b70ab2054c8b893df0b2e534cb245577aaee448c48455779226159485b88b511b655dc4818911216e23f43eb87d52e4d4dbe9b796cf1d8e4d846cdd5dd2d3e366a80ad253202944be9b4912f2c7a538464894692e763e14b02924d1f3e5324a204f259e4a) (ReplayFast.packedGroup 5 0x2c5c5968f8912062e9c7bf87af0cce244498b93f52b0a4da4aee8e072d3e494caf9917325aa3b3c76b974b0c2a235c9f78ebb20c61bfc974915b2aba4a94b7c94692e763e14b02924d1f3e40ec64692a29cb7244447e89130aca5d72773c91111fa5d2c96a507f8f5e236c380907ead3b244498d81e7050e4204b4e55f3a3a223f4a4d90b712025ac4adb860d0f5e2444b9993ef1f9e1bfc3e592e92be63b9c9978e5aaea723f4a4d90b712125ac4adb860d2ea64e049a0853129fe3b9ca4292d925d13df69e78b1723a22e9c547922d1efe59e49138909121a4f046188f7d2b7e2a9cb8590b72bda421c6728c7d165a3e2448188fd12021834622891116ca4394b4c96631b7e567cacc93692bba54a471b8e311de638e421493e121ce453ca3a8b7d2bd2506cb4f92a5202a33cc145918eaa5356fc48193cf121224349e090b72bda23f4480860d2a5247446228909121a4f046188ba7151e2c5c5968f89120256fc5538b652d3236fc9b4922d1efe59e487296632b324f3c9138f7d2e1642dcaf6908719ca244463e9219051633ccbb395f3281632bcb675529aa521564b58920f2e963c348b85529a3a231146188ba7151e48b458b8f7f2cf22d9487296632b3231f45968f8912022a9cb4c959f244e3df4b858dbf26d2577485b890d210e33944888d8f120623f43068b7d2a5248848e195892d3e5284b0d92a524ae5b04679520f91fa526c2ac87af216e199c48893ef0dfe483c96a55bf921224349e08c31216e57b48438ce518fa2a3c58b8b2d1f12240c5d3922d1efe59e447e89010c1a4744622891116ca4394adf96632b32507c96e8e371c6238e421493e1229e51d45be931727ea4884ad7969f191a324480a918f19e54b76486890911fa240430690b725ba526cba996b127024d0429895b722423b9a96ed41f216e242448695ed279e24044888d8f120623f430696c1121224349e08c31216e57b48438ce5151e2c5c5968f89174e33ccbb3518fa31e0dfc84092dd22063e54a2856c1a31e420496e96c12669507e8e88c45121224349e08c31174e2a3c9168b171efe59e45b290e52cc65664adf90b72bda421c6728901122231f45968f8911fa18341458cf3283e38dc7188e3908524f848a7947516fa4c5c9fa92212b5e5a7c80a8c8d1921507e488828b19e64864484890d278230c485b95ed210e33945d388fd12021834bb3949b2ea65ac49c093412b6e14c4a0f5767a3a23114547922d162e3dfcb3c8b6521ca598cacc95bf18fa24045be9767262e4f2c9b492212bba5a7c6468c9124ae4054a5b929b2c814f3e4818909279e2444143957d11fe587498d89072a2a)) (q (ReplayFast.packedGroup 4 0x53cc480890312225a14345868d265e5cc2baec9130aca5d72b42d4f312121ebc47e968527723a0c37f92e32e96562a741d4f312121ebc47e968527723a0cb804e5b9202240c48488fd0f5e42dc72d8d8f085e4c143c886ef26564c6c48688a725825634b2d4d8f920224446c78c7d151e2c5c5968f8912062e9c484922d1efe59e491388fd0c1a474462293cf20fe5a744838b7b1b4a44cc2ac966328664c5c47e8911050e55f483f969d120e526c85b88bf12025ac4b9987af12220a1cabe907f2d3a241c2ac88fd29364c6c0f281e721024b54b9296d51f2a5d2c6d593ef2a7e1bfc7ad5733ae6657cc9f78e831c6e38c43e58f10a62f2d9498b958527963b9c7e7842922513f3e8e8890920fe2d941b38911050e339c3d7957d2d3a241c2ac8b7b263607940f38caf060a31f45d390b70cce311447e8fcf0d823aec42b8f2525aa3b3cb9290330c2a235c6d590632a7e4444ad781f103de3954a688c3118b2412c646912ea79f4f3c48089111b1e31f44818ba712122a3c9168b171efe59e491391d10f5e42dc33388fd121a33947be890716f6369445f949b0ab25ac4b3195b728665d4cb8a93111146186cba5861527de3aec37f8f62aea72d944809753154e47446228909278230c4acc88fd293642dcb5895b70ab244ccaf69087151e) (q (ReplayFast.packedGroup 2 0x5d76bae890b216e3854489972111b6448c4844e158f5e5d7448586ef11fa1e4470a932b12064c6caff912312114c6e98d890cabff23f4bae890b085e180c45395ff0a0e1e4437789031bfe423c2bb4dff9bfe2402baed75d1222042c481575daeba23f423b912312115d768918903121223f4488975d1cb6) (ReplayFast.packedGroup 0 0x48294e711fa5d7423b91231211)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x40008808000000040000000000000000000044020000010080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x40008808000000040000000000000000000044020000010080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1.H4 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x40008808000000040000000000000000000044020000010080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 52, 77, 86, 90, 174, 207, 215, 219, 234] 0x40008808000000040000000000000000000044020000010080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j3.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j1.mp hpred)
