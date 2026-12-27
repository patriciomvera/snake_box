import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xc2d7e23c)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x12de54278)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x12e8ac)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x15eeb6294)) (leaf 0x1fa3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xdf5b724c)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x145683504)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x11161b434)) (leaf 0x1ba3646a8c5)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x15787e)) (leaf 0xea1cc32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xd1d9c244)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13a66d280)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x106e06262)) (leaf 0x1d636c6588b)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x16f6d729e)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xea5cd252)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x15069928c)) (leaf 0x1de3ac738af))) (.fork (.fork (.fork (leaf 0xde14427847) (leaf 0x11e635270)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 5 3 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 35 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 49 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 27 6 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 9 5 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 39 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 24 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 54 5 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 45 6 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xc9d8c240)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1346614c0)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x130830)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x1656c3584)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xe45c1380)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x14585a)) (leaf 0x1d638c5586b))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x116e2626c)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1b22644a889) (leaf 0x1622bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0xd8daa248)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x142854)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x10ce12266)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0x14224447889) (leaf 0x17aeee2a4)) (leaf 0xde19c17827)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xf25dd256)) (leaf 0x17e2dc5783f)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x149862)) (leaf 0x1ea3945a875))) (.fork (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x125e44274)) (leaf 0x1f637c6e8db)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xb9d6c236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 7 3 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 37 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(prev h 51 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(prev h 14 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 29 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(inc h 11 5 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 18 7 (by decide))⟩,(up h 95 [91, 87, 31] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 33 5 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xc658523e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x13e84c)) (leaf 0x2023846e8a1))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x12f82e)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x10c177) (leaf 0x161ebc576)) (leaf 0x85)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0xe25bd24e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x148689288)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x11462126a)) (leaf 0x1b23544a855)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x2b9)) (leaf 0x1ea3545a895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xd55a3246)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x141852)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x109e0c416)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x13e2444788b) (leaf 0x1518f2)) (leaf 0xba1540e815)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xee5d53a8)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xee1cc29833) (leaf 0x1546a128e)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x12263d272)) (leaf 0x1f23646b899)) (.fork (leaf 0x14227c48821) (leaf 0xb5d64234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 6 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(prev h 50 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 43 4 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(start h 4 (by decide))⟩,(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(inc h 10 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 71 [72, 69, 79] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 17 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 57 [59, 41, 25] (by decide)),(inc h 46 7 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 32 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xcdd94242)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x1376674cc)) (leaf 0x1161e3))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1035ff3fc)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x1696cb594)) (leaf 0x2102202402803004)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xe75c7250)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x14d69328a)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x11a62d26e)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1ba36c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xdc5b124a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x14267d4f8)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x134838)) (leaf 0x1ae35469893)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x181efc2a8)) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12d82a)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x14a864)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x1aa15429815) (leaf 0x129e4c276)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x16e2a4538a3) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 8 4 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 38 5 (by decide))⟩,(bitC h 48 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 23 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 52 7 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 44 7 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 30 3 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 41 6 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 34 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xc4581300)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x12fe5827a)) (leaf 0x1be36c6b85f))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0xfbdf025c)) (leaf 0x388350660c818a30842044)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x160eba296)) (leaf 0x1f63ac6d87b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xe05b9370)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x146685508)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x1358ba)) (leaf 0x1ea3646a8c5)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x18ff1862e)) (leaf 0x2023f44087d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x123816)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x13b66f280)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x108e0a264)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x1508f0)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x12a8a4)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x15269d28e)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x139842)) (leaf 0x1c23646b899)) (.fork (leaf 0x1c22844f899) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(prev h 5 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 36 4 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(inc h 21 5 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 50 4 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 13 6 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 39 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 25 3 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(inc h 46 3 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xcbd9031e)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13666527e)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1025fd3f8)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x1686c929a)) (leaf 0x6d05a)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xe65c5250)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x14be9051e)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x11862926c)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1b627c4d893) (leaf 0x1ee39c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x12589a)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x14167b4f4)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x10de14266)) (leaf 0x1a233448851)) (.fork (.fork (leaf 0x16224446889) (leaf 0x17e6f52a6)) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xf45e1258)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x159eac556)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0xb215429845) (leaf 0x13b8c6)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 7 7 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 38 3 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 23 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 52 5 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(inc h 15 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(prev h 44 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 29 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 41 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 19 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 48 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 34] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xc7d8830e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13365f4bc)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xff5f725e)) (leaf 0x38c398670c818e30843046)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x14c8e8)) (leaf 0x4f01e)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xe35bf37c)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x14968b288)) (leaf 0x1de3ac5586b))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x11562326a)) (leaf 0x1ba3544a855)) (.fork (.fork (leaf 0x1ae2dc4b817) (leaf 0x63e)) (leaf 0x17a2d4568a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x124818)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1ca1a432825) (leaf 0x13de744e6)) (leaf 0x1ee3bc73867))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10ae0e41a)) (leaf 0x3b06e0d019a3286208c)) (.fork (.fork (leaf 0x15e27c4780f) (leaf 0x1776e75cc)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xf05d9256)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1566a5290)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13a8c4)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(prev h 6 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 37 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 22 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 14 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 43 6 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩,⟨⟨(up h 75 [91, 107, 11] (by decide)),(finish h)⟩,(cycle h [82, 86, 90, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 50 [52, 18, 114] (by decide)),(prev h 40 4 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨⟨(up h 71 [79, 87, 7] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 47 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x122814)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1386694d0)) (leaf 0x1ca38c62865))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x105603262)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x19224444809) (leaf 0x16c6d129c)) (leaf 0x3f07c0f01c030040)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x129822)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x14ee9628c)) (leaf 0x1da3945686d))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x11c63126e)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x13e26c4b88f) (leaf 0x1da3ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xdd5b324a)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x144681286)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x110619430)) (leaf 0x1b635c698c3)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x15687c)) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xf85e925a)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x15deb4294)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12be50278)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 38 7 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 53 6 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 45 3 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 30 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 27 4 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 20 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 49 5 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 35 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xc357f2fc)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x13d8ca)) (leaf 0x1fe37c6d8d7))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xfb5ef25c)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x14b866)) (leaf 0x1f63cc758db)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xdfdb824c)) (leaf 0x1722d4598a5)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x145e84506)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x111e1c436)) (leaf 0x1ba3646a895)) (.fork (.fork (leaf 0x114195) (leaf 0x18bf102ae)) (leaf 0x2023c440871))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0xd259d338)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x13ae6e280)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x132834)) (leaf 0x1a23346288d)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1706d929e)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xeb5cf252)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14785e)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xbe13c25847) (leaf 0x11f637270)) (leaf 0x1b235c6a899)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 5 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 27 7 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩,⟨⟨(bitC h 9 1 3 (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(prev h 9 6 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 46 0 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 47] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xcad8e240)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x134e624c2)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x101dfc260)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x165ec4586)) (leaf 0x6704e)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1288a0)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x14b68f28a)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x11762744c)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1b22e44c889) (leaf 0x1ba354668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0xd9dac248)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x140e7a284)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x10d613266)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x1538f6)) (leaf 0x7e0ec1782b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x12c8a8)) (leaf 0x1fe2fc5789f)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1596ab292)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x126e46274)) (leaf 0x1f63746d89b)) (.fork (leaf 0x16a2b4548a5) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 7 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 37 7 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 23 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 51 7 (by decide))⟩,(filled h 38 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 44 3 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 41 3 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 48 3 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 33 7 (by decide))⟩,(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xc758723e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x132e5e27c)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xfedf625e)) (leaf 0x1ae31c61847)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x1626bd578)) (leaf 0x87)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xe2dbe37a)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x148e8a288)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x114e2226a)) (leaf 0x1ba35462855)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x2bd)) (leaf 0x1ee35c5b897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xd5da4346)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13d673282)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x10a60d418)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x15e27c4888f) (leaf 0x176ee65ca)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x12b826)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x1488e0)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x12363f272)) (leaf 0x1b235c4c859)) (.fork (leaf 0x1c22844f821) (leaf 0xb6d66234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 6 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 37 3 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(prev h 50 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 14 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 43 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(start h 6 (by decide))⟩,(cycle h [75, 91, 107, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 10 6 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 40 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 71 [72, 79, 87] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 32 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xced96242)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x137e684ce)) (leaf 0x1d2394718c5))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x131832)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x13224444809) (leaf 0x14e8ec)) (leaf 0x2402803004003004)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xe7dc8250)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x14685c)) (leaf 0x1da3ac5686d))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11b62f26e)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x14227c4d88f) (leaf 0x1ee3cc6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xdcdb224a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x142e7e4fa)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x10fe18268)) (leaf 0x1b6354698c3)) (.fork (.fork (leaf 0x16625449883) (leaf 0x184f022aa)) (leaf 0xda19426845)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xf75e725a)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x15d6b3294)) (leaf 0x1ee39c6b877))) (.fork (.fork (.fork (leaf 0xea1742a845) (leaf 0x13c848)) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x16e2bc548a7) (leaf 0xbfd782ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(inc h 8 6 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 15 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 30 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨⟨(up h 73 [74, 65, 89] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(inc h 49 4 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩⟩,⟨⟨⟨(up h 42 [46, 34, 58] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x11f80e)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x130e5a27a)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xfc5f13e0)) (leaf 0x1ae324638c3)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x1616bb574)) (leaf 0x2023f46e8bd)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x12781e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x1448d8)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x113e2026a)) (leaf 0x1b235462855)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x2b5)) (leaf 0x1da3345688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xd45a1246)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xd219431845) (leaf 0x13be70280)) (leaf 0x1ee3bc748e7))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x10960b414)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x1736df2a0)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xed5d3254)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x15369f28e)) (leaf 0x1ee3cc59873))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x12163b272)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1822844f891) (leaf 0xb4d62234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 36 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(prev h 50 5 (by decide))⟩,(up h 126 [128, 110, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 28 4 (by decide))⟩,(up h 106 [108, 98, 42] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(start h 2 (by decide))⟩,(cycle h [70, 86, 102, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 10 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 39 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 17 4 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 46 5 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 32 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x121892)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x136e664ca)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x102dfe3fa)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x168eca592)) (leaf 0x73066)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0xe6dc6250)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x14ce9228a)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13783e)) (leaf 0x1ee3646b8c7)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1f63ac6d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xdbdb024a)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x141e7c4f6)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xa611421803) (leaf 0x10e615266)) (leaf 0x1ae354698c3)) (.fork (.fork (leaf 0x16228448889) (leaf 0x1548f8)) (leaf 0xf61cc1d833)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xf55e3258)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x15aeae292)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x128e4a276)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x16a2b452825) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 38 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(prev h 23 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 52 6 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(inc h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(inc h 44 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 12 4 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 41 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 26 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 19 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 48 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 34 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x120810)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x133e604be)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xffdf83ee)) (leaf 0x1151c7)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x164ec2582)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xe3dc037e)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x149e8c288)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x13683c)) (leaf 0x1aa3144a855)) (.fork (leaf 0x1b22644b889) (leaf 0x17e2dc578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xd7da8248)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x13ee76282)) (leaf 0x1ee39c53867))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1338b6)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x11218f) (leaf 0x1528f4)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xf15db256)) (leaf 0x17e2ec5783f)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1576a7290)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0xc214427811) (leaf 0x125643274)) (leaf 0x1f23646a899)) (.fork (leaf 0x16a2a4528a3) (leaf 0xb8d6a236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 37 5 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 22 6 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(prev h 51 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 14 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 43 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 40 6 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(bitC h 6 1 2 (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 33 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xd0d9a244)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1408d0)) (leaf 0x1d239462865))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x105e04406)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14f86e)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0xe95cb252)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x14f69752c)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0xa213c2580f) (leaf 0x1388c0)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12689c)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x144e82502)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x110e1a432)) (leaf 0x1b635c69893)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x1887092ac)) (leaf 0xea1cc2a853)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xf95eb25a)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x15e6b5294)) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12ce52278)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 9 3 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 24 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(prev h 45 4 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 42 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 20 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 49 6 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 35 5 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xc357f23c)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13d84a)) (leaf 0x1c237c6d8d7))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xfadee25c)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x15eeb656a)) (leaf 0x1fe3ec758db)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xdf5b736c)) (leaf 0x17a2e45a8b3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x145e84286)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0x111e1c268)) (leaf 0x1ea3746c8d5)) (.fork (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1578fe)) (leaf 0xee1cc33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xd1d9c336)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x13a66d4d8)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x107607262)) (leaf 0x1d636c6584b)) (.fork (.fork (leaf 0x13623445883) (leaf 0x16fed829e)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xeadce252)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x150e9a28c)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11ee36270)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 5 4 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 49 7 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩,⟨⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(prev h 9 5 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 39 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 24 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 45 7 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0xca58d240)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x134e6227c)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x1308b0)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x165ec4298)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f817) (leaf 0x128820)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1458da)) (leaf 0x1f63ac5586b))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x11762726c)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1b22844c889) (leaf 0x1722dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xd95ab248)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1428d4)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x10ce12422)) (leaf 0x1c234466851)) (.fork (.fork (leaf 0x16224447889) (leaf 0x153876)) (leaf 0xee19c1b827)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x12c828)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x1498e2)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x126645274)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xba56d236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 7 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 37 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 51 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 79] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 29 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 11 6 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 33 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xc6d8623e)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13e8cc)) (leaf 0x2023846c8d1))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xfe5f525e)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x1626bd296)) (leaf 0x7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe2dbe24e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x148689510)) (leaf 0x1f63b47586b))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x114621440)) (leaf 0x1ba35462895)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x2bb)) (leaf 0x1be35c4f897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xd5da4246)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1418d2)) (leaf 0x1ee39c71867))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x10a60d264)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x15e2444788b) (leaf 0x176ee62a2)) (leaf 0x7e0dc0f817)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xeedd63aa)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x148860)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x122e3e272)) (leaf 0x1f23646b859)) (.fork (leaf 0x1822844f821) (leaf 0xb6565234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 6 4 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 14 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(prev h 43 4 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(start h 5 (by decide))⟩,(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 10 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 25 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 71 [72, 69, 87] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(prev h 17 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 32 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xce595242)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xce19431843) (leaf 0x137e6827e)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x103e003fe)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x14e86c)) (leaf 0x610a212422843084)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xe75c738c)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x14d693524)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x11ae2e26e)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x14227c4d897) (leaf 0x1be36c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xdc5b1360)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x142e7e284)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1348b8)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x13625449883) (leaf 0x15587a)) (leaf 0xba15426845)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12d8aa)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x14a8e4)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xba1642a845) (leaf 0x12a64d276)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1ce2a4538a3) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 8 5 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 38 6 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(prev h 23 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 15 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 44 7 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 30 4 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 34 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xc4d82302)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x13065927a)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xfbdf03de)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x1616bb296)) (leaf 0x1f636c5d87b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0xe0dba24c)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x144858)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x11361f26a)) (leaf 0x1b235462895)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x2b3)) (leaf 0x2023fc4087f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x123896)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13b66f4dc)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10960b264)) (leaf 0x1ba3344684d)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x172ede2a0)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xecdd2254)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x152e9e28e)) (leaf 0x1ee3d479873))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1398c2)) (leaf 0x1c23646b859)) (.fork (leaf 0x14227c4c821) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 5 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 36 5 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 21 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 50 5 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(start h 1 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 39 6 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 25 4 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 55 5 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 17 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 46 4 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x121812)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x136e6627e)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x102dfe260)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x168eca29a)) (leaf 0x72064)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xe65c5388)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x14c69128a)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x118e2a26c)) (leaf 0x1b235c69897)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1ba36c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0xdb5af24a)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x141e7c284)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x10de14426)) (leaf 0x1b635c6a8d3)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x154878)) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xf4de2258)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x15a6ad292)) (leaf 0x1ee3cc738d7))) (.fork (.fork (.fork (leaf 0x1aa1642a853) (leaf 0x128649276)) (leaf 0x1f636c6589b)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(inc h 38 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 23 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 52 6 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 15 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 29 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 41 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 26 6 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 19 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 48 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 34 3 (by decide))⟩,(up h 109 [101, 125, 77] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xc8589310)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x133e6027c)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xff5f73ec)) (leaf 0x1111c7)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x164ec2298)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xe3dc024e)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x14968b514)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x115623444)) (leaf 0x1ea35462855)) (.fork (leaf 0x1422644b889) (leaf 0x1ea3945a8a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x124898)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x13e675282)) (leaf 0x1de39c63867))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x133836)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x152874)) (leaf 0x7e0ec0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xf0dda256)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x156ea6290)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x124e42274)) (leaf 0x1b235464859)) (.fork (leaf 0x15a2a4528a3) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 37 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(prev h 22 5 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 51 5 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 43 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 28 7 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 40 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 47 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 33 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x122894)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xe619431843) (leaf 0x140850)) (leaf 0x1ea3a472865))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x105e04262)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x15226444809) (leaf 0x16ced229c)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1298a2)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x14f69728c)) (leaf 0x1e23bc758e7))) (.fork (.fork (.fork (leaf 0xbe1442784b) (leaf 0x138840)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x17e27c4781f) (leaf 0x1de3ac738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xdd5b3364)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x144e82286)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x110e1a268)) (leaf 0x1e636c6b8d3)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x1568fc)) (leaf 0xa213c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xf8dea25a)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x15deb4566)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12c651278)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x16e2bc538a3) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 53 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 45 4 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 47] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 20 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 49 5 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 35 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xc3d802fe)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12f65727a)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0x15e0fc17827) (leaf 0xfb5ef3dc)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x14b8e6)) (leaf 0x1f63ac6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xe05b924c)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x146685286)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x13583a)) (leaf 0x1ba3646a855)) (.fork (.fork (leaf 0x16e2644b893) (leaf 0x18c7112ae)) (leaf 0x2023e440879))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xd2d9e33a)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x13ae6e4da)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x1328b4)) (leaf 0x1ba3346288d)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x150870)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x12a824)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x1478de)) (leaf 0x2023c4778e9))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x11fe38270)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1822844f899) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 5 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 36 3 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 87] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [108, 110, 42] (by decide))⟩,⟨⟨(up h 75 [76, 73, 91] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(prev h 9 7 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(prev h 39 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 31 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0xcb58f240)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x13f8ce)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1025fd260)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14d86a)) (leaf 0x6a054)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0xe5dc4250)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x14be9028a)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x117e2826c)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x1ea3946a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x12581a)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x14167b284)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x10d613424)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x14224446889) (leaf 0x17def42a6)) (leaf 0xf61ac1d82b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf3de0258)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x159eac292)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x13b846)) (leaf 0x1f637c6d89b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(inc h 7 6 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 23 4 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 44 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 29 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 41 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [21, 29, 53, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 48 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 109 [111, 125, 77] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xc758730c)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x13365f27c)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xfedf63ea)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14c868)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xe35bf24e)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x148e8a512)) (leaf 0x1f63bc7586b))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x114e22442)) (leaf 0x1ea3746a855)) (.fork (.fork (leaf 0x1ae27c4b817) (leaf 0x2bf)) (leaf 0x1f636c5d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xd65a5348)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x13de74282)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x10ae0e264)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x1776e72a2)) (leaf 0x4207c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x12b8a6)) (leaf 0x1822fc5789f)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x155ea4290)) (leaf 0x1f23d4728d5))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x13a844)) (leaf 0x1c23646a899)) (.fork (leaf 0x1c62cc51883) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(prev h 6 5 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 37 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 14 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 43 5 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩,⟨⟨(up h 75 [79, 107, 11] (by decide)),(start h 7 (by decide))⟩,(cycle h [77, 93, 109, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 40 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 25 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 47 3 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xcf597242)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13866927e)) (leaf 0x1ea39471865))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1318b2)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x15224444809) (leaf 0x16bed029c)) (leaf 0x640a813024043084)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xe7dc838e)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x1468dc)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x11be3026e)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x14227c4781f) (leaf 0x1d239c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xdcdb2362)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x143856)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x110619268)) (leaf 0x1b635469893)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x1857032aa)) (leaf 0xea1942a845)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xf7de825a)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x15d6b3564)) (leaf 0x1ee39c5b877))) (.fork (.fork (.fork (leaf 0xea15422815) (leaf 0x13c8c8)) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1ce2bc548a7) (leaf 0xc05792f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 8 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 38 7 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 53 5 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 15 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 30 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(prev h 49 4 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x11f88e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x13165b27a)) (leaf 0x2023846f8d1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xfcdf225c)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x10a177) (leaf 0x161ebc296)) (leaf 0x5)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x12789e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x147e88288)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x113e2043e)) (leaf 0x1ea3646a855)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x2b7)) (leaf 0x17e2bc4f88f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xd4da2246)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x13be704de)) (leaf 0x1de3a4738c7))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x109e0c264)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x173ee02a0)) (leaf 0xbe13c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xeddd4254)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x153ea028e)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x121e3c272)) (leaf 0x1b235c64859)) (.fork (leaf 0x1c22844f891) (leaf 0xb5563234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 36 7 (by decide))⟩,(up h 112 [111, 104, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(inc h 50 6 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 43 3 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(start h 3 (by decide))⟩,(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 10 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 39 7 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 17 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 46 6 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 32 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0xcd593242)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13766727e)) (leaf 0x3c43c8730e41c630851062))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1035ff260)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x1696cb29a)) (leaf 0x79072)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xe6dc638a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x14ce92522)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1378be)) (leaf 0x1b235c63897)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1b235c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xdbdb035e)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x14267d284)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x10e615428)) (leaf 0x1e635c6a8d3)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x1816fb2a8)) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xf5de4258)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x15b6af292)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12964b276)) (leaf 0x1c23746d8d5)) (.fork (leaf 0x15e2a4538a3) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(inc h 8 3 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 38 5 (by decide))⟩,(low h 113 [114, 115, 121, 97, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 23 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 52 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(prev h 15 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(prev h 44 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 12 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 41 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 19 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 48 7 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 34, 106] (by decide)),(inc h 34 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x120890)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13466127c)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x1005f93f0)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x1656c3298)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xe45c124e)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x149e8c516)) (leaf 0x1f63ac7186b))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1368bc)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1722644a889) (leaf 0x1de39c578a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xd85a9248)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x13f677282)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x10c611266)) (leaf 0x1a233464851)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x17a6ed2a4)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xf1ddc256)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x157ea8290)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x1a21842884f) (leaf 0x125643484)) (leaf 0x1b23544c859)) (.fork (leaf 0x16a2b4528a3) (leaf 0xb956b236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 37 6 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 22 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 14 7 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(prev h 43 7 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 11 4 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 40 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 33 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0780b) (leaf 0xd159b244)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x139e6c280)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x106605262)) (leaf 0x1d636c658c3)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14f8ee)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xe9dcc252)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x14fe9828c)) (leaf 0x1fe3bc758e7))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0x11de34270)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xdedb624c)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x145683286)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x11161b268)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x188f0a2ac)) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x12e82c)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x15e6b5568)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12d653278)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 39, 71] (by decide)),(inc h 9 4 (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 39 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 45 5 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 49 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 35 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x4e43904d4180be0e6438f4d3f82861c8269ec4f50a9d333638f8399199934ee0cf819b18d934e602b83810e4d346e0d18d1a989f16c462785b69a6f03ac1354d3588ca11ac68e4d3398f20f7c21183d89a63144c2d84d2f82861db409e4d2d8b721ea42db4d2b899e134439d4d298e420c7408b80ff0271349e18182da9a4b180c302873a9a470c1c37c871e9a3b170468e4d218bea17bc39d4d1f9a1a168c68ec5c518e5346e0d08c6c9a331c7c181805d0249345e229879f0899345618183050959344e05d80bd18e1344637186d305c5343e2b6857118dd3436393859f18aa168a685c7170432014c04a4d098e2e086402b80949a0f079c0f28c6c9a0b07440eb8c709a072e245cc4cb7996e2752680ccb713a533fe65b89d099fb32dc4e74cfb996e2732657ccaf11dd33e665788ec99ef32bc4754cf5995e23a2679ccaf11cd327664e88e099e3327446f4cef993a2372676cc9d11b533ae64e88d8994332844624ce99942230a673cca11181339665088be99c7328445e4ce1993e218a66fcc9f10c1337664f885e99b7327c42e4cd999562102652cca51061335e652882e994f329c4114c9b994e2082658c8131962326c4024cd599622002669c7150a3133463888382999f1c541ad4ccd8e260182665c5f70e5133260c285070e55331e1fb8450998b11541f284349987321426784c109d133061e683cf0e7532fe39584fd0ce2190a65ec03f0076137c1de4bcf979e31b265dc0b10e3132e64f3851713d132de4e48c7b139532d646383ed1191325e25a84b7097212ec63985610aca1cea648c71f02c210042544c9380a6013a5dac723035e2ed40db4ca1917231e445d4c9d91aa235c64cc403080a1c7c076872c992b23c44798ca388421c6a657c8e319022392654c88d0142223a659ccb3113e22344478ca9196632b464f889f195e214c43188751966228443e88869953219c3ae8868995f223c44688490eaa212a659ccb3195e327c4328cad10ae32a44238ca5106e328c64a8c99193a32846498c91172e2e543e34c9199221f52649cc930fc5328665087ec993b32743fd4c999932202a64acc951035328e6518828995f327c6568cab194a329c43c887b10ce21a4431885310aa212442588431062208c6578c9b192e200c40287ff0fe630243f84caf9026203440780ab195d32ce43e888a996332c43f78c750fe132c664b87f2995f0ee438c4c9f90b231fc42d4cad995632a44224cab995632b464f8c9b192e205440b880f100620143ff87f3180e1fc2656cca7104932ae6528832995332a46538ca3104d32a66528834994f207463e881e994b20ac63b882c9947325464f8818992b326464a88089933327464c87f8993b328464e87ea994332846518b9517261f12651cc910fa5328664987e0993f325464d8806992b326464a87f69933327464c87e8993b327464f8b9317221f0a64fcc910fa1327664987de9937325464b87f4992b326464a87e69933326464d8b91171e1f0264dcc910f9d326664987dc992f32543f28c9719322e345c587bc993332443e54c9799261f6264acc95192e2e3c5c687be992f32443e64c958fb6324e38987d699231c3c3e44c8f80121e2c0054c8d80121e240054c8b80121e1c0054c8980121e140054c8780121dfc0054c8580121dc40054c83800a1d2c0034c81800a1d240034c7f800a1d1c0034c7d800a1d140034c7b80021d0c0014c7980021d040014c7780021cfc0014c7580021cf40014c738e2a1c4439b4c718e261c3c39a4c6f8e221c543994c6d8e1e1c4c3984c6b8e1a002a634c6fd0015319e363800a98cb18540054c638c26002a630c6110015317e307800a98bb14c40034c5b8a5e001a62cc52d000d315e295800698ab14a40034c538a4e001a628c525000d313e2918006989b14840034c4b8a3e001a624c4ed0005311e2758002988b139c0054c43882e001a620c415000d30fe2098006987b10440034c3b881e001a61cc40d000d30de2058006986b10240034c33880e001a618c3d7000530be1d28006985b0e8c0034c2b8742001a614c39f000d309e1ce8006984b0e6c0034c2386ee000a610c3750005307e1b98002983b0dc40034c1b86de001a60cc36d000d305e1b58006982b0da40034c1386ce001a608c365000d303e1b18006981b0d840034c0b86be001a604c3430005301e1a08002980b001c19f80049807001c19e80049803001c19d800497ff001c19c800497fb001c19b800497f7001c19a800497f3000c199800097ef000c198800097eb000c197800097e7000c196800097e3000c195800097df000c194800097db0c8c0044beb862a00225f4c31300112f9e115800897cb06640024be3832e00125f0c19500092f7e0c9800497bb05c40004bdb82de00025ecc16d00012f5e0b4800897ab03cc0024bd381e200125e8c0ef00092f3e06f8000979b03740004bcb81b600025e4c0d900012f1e0398004978b01c40024bc380de00125e0c06d00092efe0358004977b01a40024bbb80ce00125dcc04d00012ede0258000976b011c0024bb3808a00125d8c02300012ebe0028021000d2eb6002801f000d2eae002801d000d2ea6002801b000d2e9e0028019000d2e960028017000d2e8e000801500052e86000801300052e7e000801100052e76000800f00052e6e000800d0005) (q (ReplayFast.packedGroup 6 0x6dc3914ea9836a1c8a753c1b10e453a96321872a9d4719143954ea188661c6a74fc42d0e353a7621a871a9d3710bc38d4e998c8e1caa74bc54f0e453a562a987229d27073c3924e91838e1c92747c48f0e393a3631f872a9d1702bc38c4e8985ba1cba743c13f0e413a160a087209a5f34bc3904e8387821c62740cc7706f139fe1de87189cfb0efc38c4e7b89961c82647cc8f064d39e614182890e7139de38d841f0d6210ca73acc7908fe04441ec83fb0e3d39ce3d585529c4f1cac35b8de31ba532960168723069e1c6a673cce7194a22b445788a5114621f438b80c30e32223444988811c4e219c4348e5f875a1ca2652cca5111a397c38b887d1102389c433807b10d139c65458dbd151939be0d281a718d939b62378d1c9cd7248422e89229cd308e46364e67991e0c6c1934e6581661c62663c455198d37be68b8def08b231ca731c5d70bba1cea711ce231021329665288969ab7356c5b04e619ab62d7a72fcca51131385e70b883c9c2338444264e5d8e4e1404300859e9cb715443914e598e3a12e42494e55967a2cfc72a82c90e59395e16282bb0e71395659e86c3167d394e51d81d9147939464b884bd12e5393e54585c715192f7e39181af17be06c2726cc8318e1392e4d78e2f135939264bf898112e225cc4b2876f12b9391e253871e9c8b06cc3914e438e2e02543ab80929c8317dc2f98723033a06ba71fc0eb04e538f639181b70e9a06ca71dc71f025238541398bbf188938e62e185bf0e7538de2b785731a4f349c3974e358a7a38ce1a5854e9c63108c2128c6e9c5f1374390815902c21c7c27187189c5b046408b8c6c9c570e541de4e298802112a654c20b0b8e1c9a64fc359195b07343924cab8e5608d4157825c996709bc3964cdf98ea0d12670c429084e31ba650c71d092e1e6c2494c9d8e3e0fe425b84aa995f15dc2ba8c6e996328ec0f18a3c9c4b38946588caf193a33a44698ca119c2337c6598cab195a327c45a88a3116e219c43e8ca910ce228c41c80870e2d32a64208855195221a443388a511462124425809f07661c62654c86310a2218443b88871952226a66fccdf10e221f44424ce190fa3384443889d196622da658cc9511f9389647f890e994f325447d4ce999d2329c652889d1c4a33844444ca79166329444b888d111e22c4452875f11453296712887d1109389e66e886c9c4b337466f887299bb33747128e27194a329c7118cb09c4f385c41f4e259c22213a711ce230e32203c1ac880c9c4720346e3880e9c4326ec64289bc9c3f27d464189f69c3b1ca450185431409386e3948ac70c122b126f5c71b1bd61cac59986b9166937ae5998dcb1669356e6ad8b5d1bc62d6a6adc72b1ab62d746f58b5a9ab7356c3974cd996f232345bd4e199702323c5c14ce199be21dc6708e11195a214a66fccdf1c32385c66c4e199c22214270bc8390e3a20ec69c871699731c944f489e7197206443964e15824a1c7a709c3eb091d38464248d411095383e63f8c709c1b13fc2d34e0b87ee113a704c72b18a2312c31f4e078e4615442ab834d189631ca702c5ff0bfa1cea701cdeb0d960b92700c4950e3937fe1f584949bfb2c5c1498b189bf71ab43524df98c1a14726fbcb17050e2c626fac44d1bde30746394df38e56190c3d38644984f1c646138c2d077d37c6246871c9bdf112c619844c9bdb25c44b984c90e3937ae1798de30e5537a6170872e9bcf18843118c6e9bcb10c438d4de38dc21c725f1c723036e2ed4395826504ba2f8c5e98c709bc30aac158873898d7097c622c27d04fe31c2630cc61188a31ac39d4ddf80fa01fc6364ddd849609246364ddb8abe15a46394dd98e4e168c3d385a49baf34140d84dd58b3e1c9a6e9c6410e55351e2dd8d470b61374635886ad0d6a1cac0c081ae9b9f2c5c33a8b189b9b176c2ef8c729b970adc35987229b9309d43b0826e9b8f010c3924dc594c2161c5314dc388da11ac39d4dc18a6a31ba6adcb5b16ba356c36a87269b7f11443c7844e9b7b17542e78c729b77009c38b4db98c52189c6374db78a6e153a6dac1cb0e4936ce493893a9b63144c6d7c5bb0f2616d26d6c0b50e3136ae2d387269ae308c46b84da98b761e542dc4da782761c826d2c2950e71368e38c815b016d36861f083d89b3f0ff432f4d9d968e32245a44d9b8e32055405b4d47984e351a6ccc72102a635526cbc23505c9365658b8b190cfe1a046394d9382c602da6c8c0b70e31363e63984fb0b4d36363038d2c9b17137c2708cba9b1308c43954d878e321d4c0584d85883e1a926a0cd41072e1c626c1ca5f14e536065698c8715a935de5b38d769aff1c640ad80b09afb1df41714d7b89621c7a6bcc23505b9355e6ab8b709aef355c5b74d639ac61c9a6bac66f0cda1cea6b9c5390a9d35c617882e49adf19943964d6b9ad60f026b6c72318ae316c2a64d6b8f1e0f0a6b4c71f023635a438e4d67830e359a6b4c4b70961359e282872a98731c6c2188c39085d35961f38c729ac707fc3bb82009a9730ac6a54d6188ae11426afc45708b61cea6aecb1705022c626adcb5b05f22d726acc5d10e75355e5b58c8b16d9355639081111a85354e28b872c9aa330b46394d4f8e3610bc3d0842c9a9b09843bb82629a9731546394d498b721ed42d94d4798ba31ca6a2c13d0e41347e68f87269a87) (ReplayFast.packedGroup 6 0x337a7d3c62d0e5e091c315872c9f4b3a9c3ba8ea89f1f1c9c1be86df0e4e14047c74fa38e563a6475184fd07d231ca62bcea318ae374a7d0c5f10bf235d2668c3e91e352f2e3938bcb19a13e7e27b8f109f3b19c43398c729797015c38b4e69846e39a26b8cd710e5d2f365e68bcb1e4d3e6e0bd8ef89f3309141218c6c9f2f0bc41734dc99b921cb26f1cde305f21caa7cac02901fa3b3a7c9c21f0c021c9a7c8cf910bee086c3934f918bf61c8a664ccc90a061c8a7c7c7270be637527c6c7171db21d4476a4f8b80aa3c027c4caf516193e1e57a8b089c2f2b9c55d8e169f0b2a445534f839e8e2a0279eca6715013d165338a7a99fb290452b4cfb9c3a28aa67bca171455387e50b8a309c43388470f4f4392ee2632725c97713253d2679d89609e9b252c4b04f519296259a671cce312753d4e482891a992b325448a4f4f920a245270dce1b1e9e3d4c5744e1b9c362bda7a7cf4f1c2e3d4455e4f4f9e963d3c5544f4b9e963d345494f4b9e8e3d2c53e4f479e8e3d245344f4799723d1c52c4cb99972392c5214cb99c3a32e45164e1d9c3a3d0c67b8cfb13bd387670e8a189e873d0c67e8f4513493d0e7a08f43131d3d0679f8f4112f13cfe79d8f3f12c53cee79d8f3d12993cee6718f3b1279338e6758ce3125133ae64a8ceb122d324e63b8ba11a0e324a64accf3192a241a7c0cb9d173631d401d8d3b00493dfe63b807d00a6043c0274d5b8d8a142a66cc6fb0a3537ae0b380649c2308a40314cf999f2224c7088deb115533ce67c8cf319b222526cecd9d1ab53d6e6ce8f5a9eaf3d5c7ad4f7d96262c927bdcb1516453de65898b229eef2bbc5814f7595de2c027b9cab119353dc65448a9e9edf2a1c54f4f6d95122a727b5ca8715393da652f8a749ecf28dc5264f659472293a7b1cce5144532de4cc8cb69ec3266c65b4ce992de260a673c96d130533c64b7898499bb250c4ab4e259c4a24ca67cccf919ba21ba67cc86b1105340e5b98d02994f2dcc5bb4f5f9ebe2472712cf5f1c4a247a67accf512113d7e7af8ca719f233c46738ce911a13d7e67a890c9ebb33d44854d0396ea340a6abcb691aad356e5ac8d5a9eb72d5c6ad4e6196aa39827accb531cc136765988d9c9eaf2cbc6ce4e23965a388a7aacb2b1c4533565948cd49c373d4c5724c9b9586326a66bcac119ad360655f8d811c362b326c0cd8115b53d4e7a88f531572386c5644f539b022b5a7a8caa51e9f2a3c7a6ca791e9729947a4ca551e8f28fc725ca291973387450a4ce593ca3392676c9e319d933be4f08cee9c3f277467b4e1d99f6387470f89db197227aa70fce1f13f1387670e8a06996f26ac65b4d019352340267fc9a719fd38864d18cfc99f73d1467d8e211342392c4d84e219c4226fa7a2c98b1e8725d47a0c95f1e7f252479ec9391e772494671c91319d732544814cf39152384264acdeb192a33cc67588cb114e338a64acc9511e937ae4488cd990d621fa66dc7ff19b538663fe8cda9a07340c70c8cd916fd386670c8b869a07340c6f58cd916f937ae70c8b849b3b36745a28deb167536766ce8b4e9c47388c5a18deb1671388e6ce8b4c99ab33545a08deb166d33566ce8b4a9937326c70d8ad09937360456f4cd799ae386c5674cd79b022b7270bce171c362b2a70bcd8115b133966728e17197227ca70bce1f1401339670e8a0e99db33b46728cb913e1339670f89fe99db38745064cef99de33b465c89ee99db387c4fe4cef9c3a282a67bccf719de32e44f64cef9c3e27ea67bce1d141132de65b8cf71c9626e267bce21138d34066808cf71c9626da67bce21138933fe67f8cf71c9626d267bce21138533f667e8cf71c9626ca67bce21138133d667a8cf719ce233c6774cf5992a23e2708ce1119ea33b467288cc9c23325447b4cdb99b6384470b8cd7193633547114f39994a1c5a79bcab7156a3cdc55a821b156d3cde66587269e6b182c38c82270e49382e22a8e0a9e6731dc03a805d009d365e39782f11b2d368663c8da09e6331ec0bc823302e5321e64385d70c2d3cbe63c80f501d203826b4c1111ad135b635486bb0d493316662871a992305546484e7398ae1c8c62d8e731ad93cb63908da70eca04fa795c71d092e1e4424a4dad8e5e0b943b682de9b0f361c6d64d4d9a9a1caa794c2e30e5d3c9e16d872e9e4b0b943974f2384d61cb2790c4af0e3d3c7e255871e9e3b124c38e4f1b89221c7278cc4ad0e3d3c5e254871e990b32142744f15886e1c6a789c1fb0e4d3c4663d84ee9e1f32243644f0d8cc21cb2785c6690e593c26331872c9917322c37f4f07990614ca782c65f0e593c0e333872c991b32341924f0181321c5a77fcc7f074d3bf62d287269df716843934ef998f605ca77bc5a30e4d3bd664386169de7155c3914ef18aaa1c8a777c25d0e553bb663c80e09dd707e43934ee983fa1c9a773c1ff0e4d3b9610187269dc7321c1164ee184021c9a76fcc8108313b7663b804e9db7024c38b4ed9813a1c5a76bc0950e2d3b5604b87169da7026c38b4ed1835e1c8a767cc7500493b360d687229d9717b43944ec984ca1caa763c2610e553b1612f872a9d87098c3954ec184da1cb275fc2750e593af6139872c9d7709c43964eb999120b3275bcc7d00913ad663c83d89d67049c38f4eb1990a05aa757c1290e3d3ab60e487249d57))) (q (q (ReplayFast.packedGroup 6 0x3cde79b8f72a01f403c79b8e1699ab395466a4e1b996a403c79b8e19205e386c5864d819e6e36027aeccb51eb938868178e209c3b32d48178e191c3a28c2677d02f19dd3d0665a8e191e82264a676d02f19d93d8e8178f6299eb32d467a4f5f996a3d7a7a3ce19205e32d47a38a7a99f7386465a902f19f53d2665a8e191e913cfe65a8e191e7d32e670c8cb5205e32e452b4c959c3232d464a50db9c3232d47a0898c99c732d470c8ce299d732d470c8cea99e732d470c8cf299f332d470c8cf89e7732d470c8f3b12cd33768598cdc9f0732d48178e191f053d5e72a8f569b3b39546ce4f5b9caa3d6a711ce551c453d5672a8f549eef403c7bb4f75a01e3dd266bcf3719ad326e79b8ab3193543668078aea9acf403c5764cc99992359c39350d781ea03dc63650d581d63aba869c0ff020231b2868ce49128a253a867c4c7098a31ca866cefb0f4a3bda865c72303ae00ac75450c98d821cb269ccd390e39431e1c685b4a18b1c8407c81531d09430e2e28c250b6d430658b909f163142fe390815500f23a1a85ece19196a33ac7358db2a177074c0ea873899bf0d441a38cdea173289c3928a49149642de7298a2f1422286a85aca45148e394c5088cf69c8f3c5c3d18e469f2711e438e50318cea0a443964cbd997a3b3a712c4f91ba542ce65a88ff21663892807cae11f4e2b8a65ac71b196a1c7272ace550e49386670c8716a05f40bc393900f20621c8a79bc7171e6e3e4c39150b399ea3d7a7e0cfc10e4d42c61d4838f1d013fe67fc841f0e35314e391834b1c6a314c72d50af857a0a9a856c3ab06ae3ea2855ce6b120142a63828728a14f052480f8e8ea14b07c40f68ed6a147313462c85b89b7700c46dd8ecea143315462585b8a13f1a3c3468c72a13b084c10e8738a13731bc670909987560d5c66f5097914a030c4515073a0e63c0a84ac03d0e49424e395872309fa3bcc62d8e8c9ceb31bc1f18ce10e3a31bc6f38e74a1231cac1f484f71ba5302660f8c0918dd423e38c908d87520eac63750218e4e40843914ffd8e36116420f8ffca11731bc6dc83ff1a654226047808b1e253f567ea871ea10f1bb437c8f24a10b303c60c8e7c9fa73f4c39150839f223b2a840c3df1d353f666048c071cfd30367418c0d1cfd31466288fd89f471cac3918c731f4613f462d8ef2a0ff36ec0178ece99a31c7425b8cd0a0fb1c7425b83e91c0141ee38d86b707d6353a83ccdcb0e5541de0bd90749e3b1c6c20f906a98773a3c61d8f1ca0eb063477c507398a23c12838c3c9078e1cea778cef11de541be0ed8c70a0db0c0c173506b8e3611541f28cc50f1a3c52805c72102a6402a834c45518e5419e37683950b61419658f8b211aba2c14585506389e23c42830cb0b1635417e15a9058a0bb1c7425c837f20a9416e38e84cf096a3caa82cc2f71919415e5358a7f1529415638e8f1b0f323c7267cc87d19f1336e6528ed6a03f407c38e4e199c32329466d5053948a414650d8a2ea09f24842348922a09b2c5c3478b1897673c045d98ed6a09734746d78d2d0a220e2c639504987ee3c0c620845099671cb465987791d793f3e1a68fcf1fbd411e2e2838b0b6d411657c8b0aa087144463950419ff63a827fcc1491ff1408e7148401204540fe4a3894ea07b056c6a24c299c62409a6e6ca8b1b9a2a32617cc2f18523bda61acf19186a391a6eacdab1856375281dc14f02be3fc281cc1490e361ac466250378e3a12dc80e50359242118c49150338e5a2c1c6ae8f79161e2c7c7f9503193ae359c4ec4f93956a3e4c55b502f93ae33244ec4ff184f63fc2816c5010c9140ae4b884c512e540a60a381450e71409e1ed8eb4a04b10043608e292047303c2285017896a405a810c4fb1de631646d54ef18f1a3bc280fc3eb0e3537fe38d81491bfe1c7280ec71d029238041f2871aa037229445180cd01a631c261ecc3d1c01406638c815b1d15405e25d873aa02b29bc809ca831531404654c8aac9beb2ffc5fd8c111be9403e4eb8fad13b14036390815b201703e46a15009831e3be2803cc13181639f27f1c71b1ff63f8c39050059a3a16da801c1551aa9305674d8c151d39400635486af0e753ffe1a686b108b23ff673b8ffb8f3237927fcc71b069a1ac422c8de49fef2bf47facb0f163d32a66548c709fe73d5c7aa8d571eb2329c6bb8d029fe309e439c4c1b9822306c73e4fef82221c7c7e587951f653fb625c8c729fd7057439c4fe9883610746374fe78e361ac41f584f71c623a827f2c94f12c93f8e74f8ea10292328c6974fdf8e460d347ef4fe18d62396a7efc6b11fbb396c3d28e949fb70df47404fd998ba16e26a8c719072a16dc6278d511d053f5e1bf85a89fab12e41c68f189fa713f42ae8e949fa3374c61e8e989f9f30746f24fcd8692337a7e5c71f07ea12dc7904fc9988630dc7904fc78e360f9479584b7187e1c7c74e8ca31b313f1639186ab1f8714046c7ce97182e3bca68fc7271a3e34741bf8d8e9f83347463984fb1df93ece0888fb30e3d3efe1c88e809f7b0ae41534fbb883e1c6a7dbcfb705520ba439c4fb98e4205140a68d2e9f6f1cac28083eb1c4d3ed6390814502963a1a7d9c3f51ad13ec638f8401072a1bcc7234de38dc6378c3934faf9d1e30a47004e5d8e4e1b7c72e4fad9992060c3934fab81ae035439c4fa98696) (ReplayFast.packedGroup 6 0x473e38f84df08020e2472351cd81d609da8e5c719008240628e4c62322a140fe4bf8e491ca240fa8e3d0fb206231c2805d0cf0e39431639090c50eb2402a8e2c92108de248a815d02b0e39470e4be89451e9943c681890f0a27b305489e8e9ca3831cb478287b71e1946fe30391bea1df2c5c58c868121dd32c651d8a3d196241ba8dfc729211a31bc29d8ecaa37b3c543c68e9ca203440438e51bb88ae116c69250f1a1f643c28dcc08d011e3b428dbcd1d230e0e3469651b580f21c628d9c72b19560abc5e9cbd31d9133c68bc8cf0a3630d5c7144f0b9f3a144478551af8e0a1ca28d6c05b1cc946ae38287289d271c94749874f195946a623e848118dd376e51d8ddb1479469e1f284b708aa3b7a8d2c725058e010474851a38e5a0b1c69b4dcb9b961cac356871aa3431c6c36f90a6a33f12ec78f4f5f933e423c4ce4f779eee3d7c8ce89189ebf3d7c497519d9242248c3b48910a1df2c5c8778b18a3371cac1f585011d1a1edc6e9519987960f446394d378e5a0c0c69b4fcd8a763f328cbc47b0e3946562d887af0b65464e3938ccb1ded400e8018720987730ec639519189ea32bc788518f9c5e054c78c518d88b635662e48d58a3171c6c22a83e71d39371e1ac8dc70e31462639684010d823c128c3cd1d18e614442dd4e2989be38a28c2cb1b1c4533c63908da70eb63a12674cce919e225c44b9896912ba1dbc4ad4cef9d1e0bc46d64d67822242fa634cdd318d23a927dbca3b147a394c2b38722a1031c6c63a8ecf18de32948404bed97da3eda7e3cfc70e39453e8a7872a9c7738ec3964c9b9936359a7bacc9b1ee933fe67f8cee9eef3d7c4984d679ace3dda672cd6715fd33b6676902f19ca28928c1cced144146066768a1e99af2abc66b517f9e7210da8aad1550d821cb28bec6f906161c7a8aac2c90e49423e38d84d30e3943e687c8721010235140ad908ea2af379c8ab4ba39746455289acbf722694126824872c9fdf3e4c7f74fbf8ad60df47df50ad883a42b28bdc149203e3a728bcc149203e3a6a8bbc23320ed3e560d18f949c6b38d43914e3f8e5a0c0c71f4c939736324a83ac1a520e9422e5fc908aa227090c88951038afa3efa6fbcb17163237dc88150ef853243ba883d1070e4143368668726a2eb11d41bd83871d013f767ee8722a0bf085c82f4fa59f4a1c8a8b9cfad0e2214227a9cf5d1ea545c671784db1a5d3e2e7c58716a2df38bc0aa8e479c8e1c7a8b6c5410a7e31ba73ace750e3945ae15a82b30e7145a639586cf18ad459e3978ddd1d114596397831d1d11458e6ee8ef8a2c314043915075848241d28afcaad19ad45767d386251d11456e07b9159807a3b3a8abcc6f19c20fec2399150a2ab3e6483a51539f3631b28a8c3e31d694096288902518e5452637991490e59453e7628ec92202372c74d506d822241b28a6d08b18dd3b6e76987591db53a3e11d823d18d9449638e91251d1d429e38e84d307d6449485351278e361cac89390dd084a379a8a5d1270e55452637c86ed1b5a08c4397508b97ea2fc4239908aa28f020c0428c6c9cbf397c38b4f379e6e3dd28a2cdcf0e59450e898912f0e7144ee89d8e4f0e4d399638c8e650e9e36426c0ca9521b343645558d80a2831a1458c4d7f8e3201046bf506988b241a284acf35212a181c6bf4e6d9242248c8278e6ca27f16542cb8dd2a27b3104639513b951608445465139975a2eac80d8716a0232a0c8088cd6a26f35746ca872ca25f28ec8978a3ca26b379c27c8f10a26730446395131947a28ec0ef8724a25f07843924f859f0a403a6e0c53b1b8144b618f87210e161ca2895cf190f3a3c7a6f1cde30e3944a6396827f01ce32ca893c3eb0d5a374a892c7a31be1448e7f880cb01a231125f0cbe118e1448638f895b1ca2447e4b2897a99e71c5c43e8cf29fef3d546b38ff6a23b2c7c7aa4de1a176378288dc45507ea114288cc71d096e415288bc71f181a30d46a851158af215f4637511383ca44460bb819b20e9443e38b8079014e3e32886c1011736068c0149104a21700a47684e79817e030473c8d12a21302340478bdf1a2539264c08e4912b62592883ce850eb2350a6b5cd6b0e3144166368ddf1d9d440e14687389b4b2c5c58c8dfd1b49354e4b890cf12e53dce7b98d529d4f1c8c72287731d4d375e39182af1bad44061f6871aa1df0a0414b872d18e219fc87750ff95322c7c5568b0f19ae43f66b38afc9bc30aac6f090e1042a088c77150fb851e19d439650f987620ebc63750f78e4e05fc87a4cc99a8216c2773cf910be63b9a7d6cfad19921c8a87ac7271dca1d4477450f38e5a3c2c3cf8f089b0f00d46c34d399a721c5a878d09f18fa31c26ebc723033a375a877cc7d18e52f8e391872b03022f8a876c5131e2143ae64e8c72a1d3144c8744eaf8e3e3abc3a98eb29f3f14d47cf50e98a2a3c8a873c5130a2a3afa872cf910be63c4a745c5351e212ef665d8bbd1d15397e03d8e5f0e312f0e7798d8f1785438e39185010d563bcc7e28bc398b231ca7dfc3a91f7d3e4e7c981130e3d3b5e76b8bc31da93ef61548fbca1c302fc060873897cb2f9463850df8e360abc39583eb0d723a6a86ec71b07d61ab474d4d798e5e0bc46bc4e179c5e05547414f7383221c92679ccf919e6425c44650338e5613dc7134e559caa40ca7f9ce551fe5)) (q (ReplayFast.packedGroup 6 0x2fcc89a4ba3973e2e8a710cfa70c5d49be2bb926ea2a318748a84e5588e63952926c077249935be6b7872ca2ff44048bf4ccf9b8e333a669cf7319a54a7e94f8e20a54736e495152b59d1e4a9a6c3c719017a361a959ce39098619ec6455283914a228c941901aa0931cb43799048a05f40bc58c52b183123be27edc3931fb5436e86d8e20a4ab495458b51c38cf22c62947d28f23854abe53b8a7e99ff350469650ff94ee43fa7a0cf4119fd4ab65de8d04a5571cac35585011ba54aa639485f30c0e4a5a953c2f11a0e487a812c1e51d1141268249024a45725c44b98ded24554a9630c872b05e2341c8ae52a3a3c248fc63752a19d1e487a6d9cdb31ea148e66009238a4ff298493f529f928a436a94ec7050e514a6e3948607211a4a5a94ccfed1e3d4a5e94b8728a3131cb437985130c4e462294bc7ad1d954a561c88d6aa5271c7c379839509be10047235015a44240548af529190fa32e26fccdf90c61489e5239226a42743f4909528fa51225ea78ccfed1e3149ae45288a324d6406a946c5410a7e455a945cc8119614a26728895ca50f1aac30c91da9e873d0c7104e0f962e2c646ca8299052e383a942c6ab23b14a0e6419198a5031c848838d2f00fe38b293fd05721b139364b889731aa604c40978e4ca4fb25c44b98131025e341293dcce5161d3d0e6bb8f42a2a311cc8a8527994261c8c3928a271ca6490293bca2f24d949d60679122a4e7265468051c7962e471c58c52719256488a937c37d24cd49b65229226a4d732048cc526592f64992934cf4f1b65499e23a90b0a4cb28bc4c88cff1435495692a8b189dbf0fe433983e9096e3b7a87fcf79150643fa931cdb312a135de6d98f4c9f6f28ec51e8fb70ac61cea730ce611aed47e68fc8cfca4c32874517525f94fe3fce522922714d542d685a9226a1ff43fc7f9525d94fe360292dc99119fd49666d9895112c9495e6e38e290e31414e82992269feb3de487e8ff51fe5495614b829918e1494e58b921b1631494622a83e71d4145461ff91509f2b00e403b8f94a48714043559242a49f0f94795524d80523e02925d2411e893f361a98fcca4931b7436d873aa48f1cac28086ab0dbe374a67dccfb197233f4922ce531421490e1f48648a48333dc67e523f89ea43b291ec14704423232617c71d06fe30bc82a50258e5a1bcc8129188a47711cc23a8c6ea4732fec68e838b1b1948de2e290cc97af13fc3244e138e3a1b7c709520b92e2482c4b94d439a862f5c6d352358f3a1132919d101182948b63968511245948c67c98d42a45f0e2c73e50638a1e418a75ac3fb1d69462e38d841f0d5a462a6f7ccc718e60d546f7522d8cfe3c32915c4c10e75431e2e290c6a45338bc88351258e3a1b7c1f59124a0a7289c39287231426394c8294e55884e0fec8e44c21984231ba85aca270e4a287451790b4996b2be465a51fb8e5613fc8fd4f4b86aa31ca65acb0b230934366868c2f18e5386667d8cfca05f19e433e873a9d8f3b1c396500f8cfe31ca792c72f05d20bec7924f599eb235da7afc72f05d20bf479452099bc61b7c77751978c0e3b2a908d211232e48247af900f205e386465a8f4b154d42f690491972179484e9098e549fe7484c7f94e1ba42248248cb8f5f1c3533f69088cfc9c3b48248cb8f5f1c393d068cb92091e813da69088f689b0748446c14f47a422465c9048f5f1e8d33ee8cb920919f53d268cb92091e913cfe8cb92091e7d32568cb8c94a1b7465c90490da99c7465c9048ce299d7465c6754cf9a32e33e26d9d2091b653cee90491971e7533769048cdca1674824859894312b13e0e9089209232e3d7c7c14d57a426355a6bbd2131aed489e9088a5aa44b48244a05223a41224fa910d21114b9487e3978f250ed63a2290ec72d07ee19cc6b74fed896e3fb2763c6f323112fae7778beb1d8d32e69049211232e289c65c521ba38e31fc84f4e4b9c9633fa766c77b1d99486635691da9cd3346c7345217869a31ca90ac50123b9484e909872d16c61bd45b2521396c645f45b2521194a21ca42bf8a529c9325ac724520f9ee63124669520d993245f432e8cb2987b310c61e520b897a04c438f5209926a3e4c49b50d18e3e25744b490d0a3bf1cbc8ef8f26a40f2c6c902ca7f23a72c2c54a91d2a407075c7495201a1fa2c3a79ccf391da147fe6908daaa217086488551fd8d6236128fdc72b0ce23a628f9c21923e532ae3958181195547e667b91f79e8638826ebc72318e200ac6eb4ec98e5606041788ec8a3eb060475551f3805606e28f8cf451f0931764b8812f12e543ce396851121e631746d751ef914a228c1ea83d30e7547b68cb8719111e425c67551eb8b6a1ecc2d951e998de44547884cf399e6465e4338e5f10d1470e4a8896523853e4e7c991970e41479e8c08a32a3cb0bc411a8d790ed63c92745c5791d15478e8af8ff6a3c314dc29e8c6ea3bf1e046f451dd8e4e17cc6d551658e423e4c8b250ad8a7642b28edc7ad0d49476636086190d493cbe7cc8f2e9adf35bc3d48f029f631c7c26f8fb0a3af440489251d599fe25ec4c851d3a1b22be261dc4010cd5396672c8c3a978b3c4c5e28ee499ff3d7c67f4e219ebe3882680cf5f1a013d867af8f60996f3d7c65b4cfb9ebe33ea65ccf5f197139a673482af054d474639081531a854316390831d2189) (ReplayFast.packedGroup 6 0x2e866018c01212e4b3c38c4f398e46067479c4f219eee23fc67a528f8e5a1c7c37b830ca3ff47fc39351fba3f61c6a978d2f10e4d4bf697e871aa0df41bc3924c1988d63062725ce4b0e394c36986871a9dfb3bf43934c2997ea30a2671cce3251d45665cf915897ab1cb438f80e71d5e2f54659534199c64d02982d3050e354bde3dc92f6a4871b7c92150c9846a3e9c11890c923f94d2e30d934aa2cb11dc23891649f9330dc7e45315833a4c527edc5711fb548de91b8726a47f15b491f5215a42a1c9a6bec72f1afa3c9a895d12b0e3d3cce0f38f329e63066c79852cd8e3e4b34790530fa61e1c9a5cecb9d174146465f99190995332a45454bb1883e37ea909c72b15e6484a8eed1dd0e4d2f765ee8bb1179d348e6918e02976b0abc5da53619f26348c3668f26a6bf32047384c218c9e16c2618cc3118414d763968ebf0ec63aea93acfad1e2532a6546913b19513c2e6018bff0e5a1b047854d9f9b3e1cb2891d12324ea03246224c4b9896313474a535b81763e2a614c3f118514d6673f80c307894d5e3908e2d228e40328b1d16318d93cce0298f32a3eb1c8c15791f49e6306347984e139c261c7283cc6b920f14d566f186d1243d49a6488871b11fe39ac9345353951a2a2c26784d1269d4d4689687051d11367e31486c11b3d4d3e2e585d30e754cde30c9336a37f2fcc5f78bf1237e1ca29a6cd230dda3c9a9a5c4f721d94a8e6898e7925454d261be9054a68f1c9415e818d1d213d1e7a38f8524224d167278a62a63f1cb498f8c70a6871c5c01580bd1da94d06947925a999333246c8533f952e43628d9c72b030246ca99ec6071a614c667d6817b02ee374c98c872aa677344c7c653398e3e136c72351ff9c7247fa64bd08f099a336c6ef8720987b3ebc61e8c729ae71c8c3558d72a5d71cac2a0916d1bce4baa990d3210ab6325a99bc6c123b53ba62398eb4a2b3435c8ac503f929e43444b5903e97772eec5e08ee8a433328c90c533583020812947ccf31eba246493889511e764a3c38e53339a8216da725cf3f1c954cc64ae90daa05f40bc58b532f8e32223c84b8c94a65b3e9c11892aa9f1f1c9c2bb8f8ea6571c741be9124a513181c94453299cd61c6a993c7190c0e4c9638c8d2306061c7c1ca8d50a647478489a8c6ea58341849608b1c986b30d4802519ba3361caa990d0170aba325a756c7230d6e4582837c0bb1a2641bc0c58eaca63f3114951c18b1d7d41be0f1906e9a1f343c9514bd397a63bba98ecc4f1fd94c6e03b8ecea6331adc39151fb982a47ea989c72b0d5a186498953179b063daa98ac2ab03aa38f26a8cc0d1aa13f2662192cd1f912ece5d9921a9c270df470953138e560f9c3398df29fd705347f552f1a5e23752988ce3318dd4c3e2b586d70b86485296bc61b25ad4c36395871d224a0fac36f837f1be6315c89e530b88b23a827e1cfc30e454bf62e192fca61344f4324519b8dbe466a983c3950e3d4c1638e83e51d3a30fc7954d65993243a28fdc72b1f3a3a8c8fd8d64a38b44f4751519b8e561adc8cd504fa09e47148c35303a3ee49e45364e099c1244f297ec5bf1a3a0d3497e525fa1b2497c54a4e338e4614ec71953018ad63f5a830c72d160e35748304efd9a3e347477e4ef19de21c8a97fc4671c713b8e0608ee2a5fb370c6f25141a2822c5a97dc3951a3a144437985bc99fb33f439552f9a00e421475052f79c6a379a67ec3e71e2e3a3295cd2b919f94bd666f8c6e9e2f30dc6218f16a5e70e442d852f18e461ec42bb8caf1b8238ca80ad18120294bbe38f830301d638528e6c3032399435638f830321a94bb64a7911fa23e496a975c3e11ba546b638c80bb2359381639680e504fe32ca813c3f3204d470e8e18b16983311b46e18c19183a38e470252e9869a15842ac52e792f6340280aca3320294b968478f8ca5c7438439c8151017147b638b887d23d94b86524922099a3334463952dfa3ee394438e52dd8e3a3d2472891f6a2c3458474b52db871a3c7a7a0ccb118fe376a890c94f22414a261ca85b6a4ef1c945138e5324ed35ee1c48d7a9c97392c9448f40a46f0dfc91b4dd59baa2f0c6d54cd7952a335a96cd1831465405652490149c872a5c66b528ba516376a799c1151e654b4e38f83f5096e4b4a7ebc5c51fad4b363ca8d7aa04710048118451259a31ca83ed07d19a2423c69c8e42a5af13e48764d03987e3472839c40120e5355e6ab8d02a5ab0fdc78652d39af61e547e552d1a242496a967c8a52332228a966c45f08c21cea965c37f071a3bfa964c7831d114b1e67c8f4ea58b292491252c394ee3d127d5c8a51f56228a960caf11f0d397650892ba9db33b6476a8f8d1a7239728e0cf7323814afe01a8eb6a57b2a1454c4e059c0a3bd295dce1f244e4ae65138cf69a33045468c51dd8be6477477ec7911df9346638f81631a31474e8e98b1a9ed325c44b98ded09823492878cb1721e22c62676c35508993cbe4a28cb89743045c5d08f2ea32314d45fc9190a21b2e7c5ce910c9ec33d846764cb7996e33b27b1cf611ec5329e65b8f629aaf355c6535221a4423da295bd22114e148969108a6e9eef3ddc9124d01932e3402911c92d244537861588de0a54f4a9c3974c2f985e1c9a677ccef0e5d426e8b6909aa4a3494438d510ba2161c8a8f2d1e50e5d359e6b38720a26b)))) (q (q (q (ReplayFast.packedGroup 6 0x33ce6798f529ebb33cc7ae4cf999f23d4a9fcc6b727f14ede9db8c6ea3a347443904fe9a4763fa29cdc19d2735338e6718e4aa6b74d6c38b53858dd64e1296ad2d50e594c1e0ad9306a2b3067c8ac4c2997f230a276dcedb0e2d36de6db8722a5e7181c979523f8a6e48fa7e4cfc90e3d4c5698a8722a5af15b496b4fdb88ea3f6a805cbfd20154ff62e0850d1b514fee1a6854b0a923bf279dc719111e425c79d53f987d63e7428086df0c914d2e29a857926954fde6888d1ea7eb1c143944cf792324ca493853d999d24f629f2d3e5131233dc4aa8cb724e6251481f53f3a4e632da9ecd3d9196d4fc667c8f5ca64f1c7c4ad8e51264d4fbe0be8e3ca7db3ddc67bd0b312aa33a29c0d3810e0e1ca29c0d3811312329c8598ce9128a254a5d4cbad175e2ea48be86f3263d4b7e79f92dea4272bcc7b68f372022484a8ded1bd0e352f265e48eeea663344c664ccbb1e6a33229d5c165044a4eaa96fd2df2661442e391818122153f866008bfb236d43963918e951cb63eb48724c85899e32128d6c71900f205548d6539fa1a6441a6c3c71900f2361a6d8c56d1b613a6e6528e9aa7731cac36f93b8a7bb4f74397502b872a181c2d84e7b8f2e39ea6f2c34d1bc9436e8fb90db20564e7a9dad3b50e3d449638e837f2249478639191e11fc1366e38c80791a26366a7f4cc6f07be3fa2913d227144e33da647c225058a323a9f5c34d1fc54fa6396818d234537ee30c8dfaa7cf1b4496453e59eee33cc7ae5295a52a1c629f1d08f099a3a1a9f0d17d0dd635f29efc3211aad402e602900a9ccf055415e82250612399a9eec23f2759491651387251eca3d9c9229180a13310a42a09098a7b7244473593c4a7b340fc93953d7928a40fa6dbc6ab09ee36da9eac7050e5d4f4e6208c37089d474686b91d0a0af43648299056a4d349a47a653d18a2647a29afd35f19514d3e9a78a8aa79f1cb40c5827d26b93d967b28a2714654f365d190090e5a186476353cb928a40fa7a7ccf31e9d4f267d692089dc31c9c02a820704263b829e3c72b09fa19c474c51218e422624890925aa78b246493853c3a4e6340489089869d333a6439553c1962e373c126872aa77f135c6b053bd8e46068c885506d846241b29ddc14b02ae1ce29dcc72b0c3638925dacbb50e4536ae393856b1b553c263968f090f763c329cec19d2739380e5f9871909be426c3038e02a76f143427991e8a76b137c1ca8e46a64f25a44bf4dad8d061a2439d53a39ab241a2888c4d709ca1cea9d9c71d0e5e1c849d9811718f21c5c3948e5f0e5a01f403f8f9900f244449d1912d1af94e8e38c84df22fa0c0c9d151a787ea469a888c71f0e5e1c84396871700fa01fc7cc912d19a94ece39087170e5a1cbc03e807f1f324ecc39087171bbe01fc72f80790e3201f41ca872d0e5e3e64683871909be1ca439291110e4631ec3038e2b181a0d5c6d6917d06064c9c38e4dad8e5e341c3948f990e4233bc6d6872b1bc61c7472a86ab22ae44548ba8475225a33549698c7318a213f474683eb0e354ece38f912d19a94c9e72383f507f64c9a9d1c607072a38ac723835707ea4c9e88a932699ab1cbc08893ac9c571c6426f8e2aa64f1c6426f93269e071cb430c86c11e0530ee3608c3a9cc345f42d84f718e0e1ca285cca27230628cc7b290b91b0648945418f711e6e3de454c915f21fa2c3c58f8f551b3a355c7308cd516362c2c57c90d9152a4e8c53f51a58e4a06348d253b1872a181c62753af98e63fb41c684b2a04b1cbc7518df31bc6409439352f38afa4bca9d6c72f060635f2958c17525614e869d0872ca6e331bc6e09370a7570b2c64753a98d7a1a9c8ed4e999d321e6c75253a394364e8a9d3c3eb08714e9660a8f9ca74749dc535534fa69e2a329d0c6c124394e7e62e9282a73b0abc857539b855e0b0c1534eeb8e4e0bd41068eeaa73345f43768f28a5ff34d497f53978d6e3a3273cce79050a0a2c8705073a0e61cb275ac4c721dd3fa67f48eb4a72b47dc9c5d20b27154e4e535928b24d94e465d68baf0e4a0674682818b057a3a4a9c7d17d0dd6477a9c6cc7320d230442274ead86963ab29c5ce511aa61c7c63e8c5d18e14e263958619229548a622c8353089d345e1aa84591a2d485e38d921720814b5634092d4a6734ce49148e46a70f1ca42f9929a9f633e4c0888fb0a5973fb468e92cb18e548fe313923ea70b1cbc8be86f31e52044438f5383871a17142de53819eee33cc7ae515980fe00a48ac533d872a1bcc99e537f9c6236e48ed4d85855e1b046c2537d8e5e0c04397831902223ca29bdc7050e514486088871d128a4482646c147191936166e58d850e354de636f84bb0bb21a1c64550418e36107c8349040a6ef39c463e8ca8a38b1c6c39583eb0d5a4d9c71891c4a6eb38bc26c8d44a6e745f43768d7ca6e344549a5536f9f3a1444335536d8e5e38b46bc4edd80a2016476e536b8e5e38b49645369960a194458351618e4617cc8b053678e560fac3568c569e031c5c7808ed3194a45e2759cd41072a3aca894c72d060608c4894517b8d5a45ea9b2c6c1198d39fe39090d71b314c1e38c8e2f02a64c1c73f4c39a11e30e2961d0d925862a5a9b1cf93220d380e1ca8fd8a5931cbc9648de8979f107c99b526999e649a285ed0bd0e3545f68be86f50e59464e8c98fad1da1) (ReplayFast.packedGroup 6 0x529658293929c072bcc3958a7f19d2457c701920115f23df46c08f57151a355c2ea911d9eb243bc88e50659eae4192a51cf591aad41de0d29076a94329fca3f8ff29cf71c64020872700aa02ec6b18bc11cf639929c9d45b14363dbc5178f371ef23d5c6ab8f591eaa2c7c900915f2026339c5468a7f0baa4e4a87bcebb01ca43daa4fc72b03020bc40eb81a917a552767118f58a9372be47014e7b9b4638bc73d54998e4e01541088d62a1ef31c410590f6a8eb404c79b9474a5ff3d5c58f9065a0ca355a97ec71b25fa0f9497f91bca427484c7aa4ff79eae457c7fb8d56a0cb3d547ac4ff79fee3d628f1cd572026478c7ac4e0395e61cac70190651eaa3d646ab8d9d292f3df487e940b9aba2c12909cb1f1ef72be47015459a8b242daa27c71b1ce25154a274f879f0e2c72672cce51ef545666728b10a1fb43f47bd4e03a1fa2c42674ca8515353dbe5418f6e99cf2a0c54d50b3a166339a66eccdd19cd3d467a88ce8a4eb42cc6744f5796a23d5a7adcb511eb53d665a88f589d0334e47404fc99f921caa7e8cfd10e453f3e7e787229be737cc93a53d1a7a231ba5e6cbcd0e5d3bae775872aa8c7518c3934d7b9af61c7a5f7cbef17e2380a9cec22f2739330618b8cc09cf739ec3905223834e488a761cec30e5542f67a990bc97372e6c8ac545fa8be1c927a9ccf31ea5340644788ff19f221f48f68d009f9f1ac47e74f6396a21c7c728895b1ea2339c72593271ec63d9c6c19213258a479ca058945129d525638c80bd00663322a32c72d058e5192a49c39322994b5696a8a6aa923360c7b653e98e5a090c9f454559ce21194a2a4eeb89fe1a347465305982a3ebc9828c729f930fa47e48e8c991f0bfc0b28c8e9a0b341485d80551dd5467e38f86e9233d523e02080fd034e4c6aa46c5e11de5346638f80eb1a3151de3968f9927d231b26f0c2091bc149d693a8ea2a5e74f84979540b8e3e256c728940aa77b1c8c0c093bca8373054a0d4cc1855a0bdc10e8c8ca86303e416181a724e145068a09431198251daa15d42b23ed5166a2c92d0a5072c5c58c904d05224a0aa45c95b1e85522643e92dca90f29ac8fb90b4a0e71b048395427a84e4adaa42d14128621ceaa3cd47d175e51e2a41cbff259d52068fb8a1d24ed402e4b9900b12e12ebe5d78bad196151fe5fd8bfd1bb551f66018c051bb52e965d28ba7196130d638f856f0dda30d25f2cbe50e4551ee5088e5d1c3e4ada9e5ce4b27964f0aa3cd26b1e99490e7e49242a8ef2c5c58c914121821a2c8384d7b897235eaa3ad15f1feb2d447fa5473a226509286dc87d1e9e1c5c6bb90daa8df4454a3754719b5a31ca87fcb5121fd302e88a93b0982330446054fa39f4e187c6be4fd18dbe14047e885f30ad63f0c7eb8fa2979b2f345ce546fa2ea31ba6d9cdb324b551b69138a6aa88f2574a2352e7986631caa26d44d1ca24b9aa26d26328992f8639382f117c151ae27a8efca8d349b495b5467834a45da93ace991bc649d2950c72f05e24a82a32ce05263d3406a2e8f5312c951364ae8965289a3402a2ad4551ce1518e0c082f117895186a12944b8e4e0864029944aa8bf4b6485b545da652496aa2dca1b28a15166994926297c31c9c39181811dca47d45da8bc517c1511e9319446a8af498c6d9545588ce4d3aa29c88f07762232925d24b1f095146a019428a89f0f948de544d928a35da772c72703020bc4772544b8e4e06041788f12a89325cc242871ca1b3436457c50b7a58a42dc912544792ca496aa22c34d1ff9510e17f82fb0e713e960ec8fa4a88315fc394543fa64e251c81f5401943650029cbd3970e554e6e11a939aa29f3eb48a7543d8232434aa1dd329253d50e650e8e1e9817302c74a54379c5a441aa1acf3321a53b063968ec10f063aea81ec72100f240f2a19d2410baa4a2a9f3cde327cd34fe3908d3f0ece3a1aa18cb170d162c626edcddb0e46394c3924cb199621c92a17d427244150b667993db120150264889408a8574ca46bb5429a44a509e5138a2ea3f329b47a691f89b271c6402e80411a2601d46c95425a2b231b29f7c72303a24fba722c723217639128ced08f099a369a911c1011b7549c618e8235054d403e847930c97d744045f553d582224f52655d10107d61cac1788caaa5ab47548294f0d8e5a3c3496a900e99e733cc9389223233a3d3a92dc9450e3a475492d8e5112ba35daa11c49f1fb248eaa10cde30da237a2a0fd0471bdd507617e83012175506e9828faf17af31cc7ce8bd6a1b343649bb8a94a83323fc67c541791fe3d3262cd08f203e37c2816c6b720593ab6756872298ab315462c8e949cc7398c83454159a3a47aaa09ce4b21a15046397831d19a9322e64585d10b9a31caa07c34b20f550367a78d7697cb14042f98ef29d873b0c3ba8ec497a73b245e98be4a8172594973511fa4c6447a67cccf924e2488c8ce92c6a8134fc448c922327b6240496354078696379a9ecccdd27b14fce7a88e4b19d24c9c9f954059ea2392c67490d127e54a8e951872ca44b292c91252b794964ada910ca4b24413d9652492b6a307460c7b25403a30628d28c0d1811ec950068c08a349a0325f4680525b92fa496a790cf2112a54ffe7908954a1673c848594f779eee254a725cf7712a93d467bb90b2a17b42f47a84f4da17a3d327a9d0bd12a1)) (q (ReplayFast.packedGroup 6 0x4a14a534d639ac63b9c0478ef31b224c846a0912a9b7b36f492a928723952eee39494a90e321c6c836871f2116327463a91150e423b740ad94610e461c943938aa100f234bc0208a770de628441788a63111e43d45dd90891c0633245d39255250d3276a5487211dba1c640ad906d0e521c6ca3087230d6244b488387250e4e2a847c987030e0201e4697804114ee1c7c37981471f7228441788a63111e38b40bd90f51776422465d8d91044a088c6a08da5193a36f494391ea9dbb52a438c87270e4203d407b912d1a0e3b7479992a09dbb1c9ca54872120da1ca438d9461225a1c7c76e8f911c6a518450894a91312223c38c88ff19f21c8403c815b20da1ca438d87230d6214e407d912d128a253c9688a1b01ee1c9c07a8d070e4a01045138a2f27e2392c81f927314c6516c7a88ca72302360c53b8f6f15421c7c84587030e020bc459390f5181e52a438c872102b61ca4836946101f603dc39380f51a0e1c9453b8edd15423e443a8871f0de61c6c84587230d6214e4381870114220bc45318079111e32045d38bab1b7a495494391cb23d644541c68c53069631cc60e8fe2981f2eec6588e0324da44542f48a6b06963ea453f8fe319d2303c8af9455193632a271ad08b01ee03d468387230d6214e41788fad02f638d486b8e2d222a31dc8ae90ed229932a66c0928529352eee38c80bb17763642701d4a91312223c38c88ff19f21c8403c815b0a7244b44a2894f25a2286c5138a2f27e2392c81f927328b63d4465391811b063dbc38f86f3164e32c49368a6b14fe33a48af8c9b250a380ca4d8b051b02357465492872929307660e90e49dbb518450894a91312223c38c88ff19f21c8403c815b20da1ca4391853901f644b44a2894f25a2286c9f88e4b207e49cc531945b0e3e1bcc3928f51194e46046c1872701ee03d468382f1164e3b747c98e2d02f62a8487a8bc514ee3dbc5138a2f294a52a438c872102b61c9c394906d28c203ec38d87230d6214e407b80f51a0e1c9403c8b27225a262444788ff19f24fc47258945207e49cc5318f511422329c8c08d83129e4b4438f908b1dba38b4178817b21ea29dc5e28aa10de61c0c3808c81174e36f492a928723d6472c1c691150bc617a4629834b1cb644cc7d454a5996249b45358a7f19d2457c64d92852936380c6c08b05151a32a49bb8d5d193a4a1c2d59494a50f289c4c488ff19f24fc4725871b0d6214e48968945207e49cc4a792d11ea2329c8c08d83164e1b0435292870cae2bcca5251cb8b7647ac79a91ca9b7b1c6c2e98dbd0b96370c9f54edd8e46284439382f114c61c649a892c91d1e2c145138edd00a629dc6b18f13049e4f045798aa12725518639494a90e321c8403c946126621c246cc5331a9521c8438c815b00f25184697872526622e6c02087270e522fa40f28e2d0e12441a5f4c72703020864178871900f23b94a25946319de42245f48cbb1b2208949478ccc9a0b1c9c0c082191a094a3e9478deb0621518639487ad29521c9c17887210e4a2e6c07a8d0728c208ec3948709243e1c94a54872101ea1c9c5cd8d0714ee298c44793f10e3223fc67c8e4b131225149ec903f24e61c6c394906d01f608647729463248a360c513894f25a24b6485b8f6f15424cc45828b270e1245fc39294a90e421c6438d872720da03ec5cd80f51a0e08647729463289633bca30823b03364cc402086c11bf6527c7088225059636d28bfd05314d629fc674915f1936380c3569336a6630104393818104321c6c390815b00f20b1c99891131a5e518484780e9173a107c085910108ba3a748de917f20f23b346e84e1197d20604178871900f24a3c1878e11199a40646d18be7017a02fc8b58bd2a86f2a2c5468209041e40a2a40ccf9129e1c7c4ad92d11ca23d34a40506da0da1c24394506d8e521c1438c872d29521c8403c872720da1c9464782c70082056ca1b871b0e461ac4394853904622c9c5139433144e1c9ca5487210e5a08c41788a7714c6223c38c88ff19f24f944c493f11c9601e44a2903f24e650dc50891811b06253c66a92d128b63dbc50d895b20da1c947288d5d160e2c9c84b80f501ee341c9b5817b154243d499f91f710fa3d32a19d03d1f72441c0a38117154250cc2bf82d11a0e381495190951afe088c7f88dc91ee607146d4931b20fe3294a328c5518fe4102a19ca1129522624447871911fe33e43908079128a253c393872d046233549688a1b145e29dc53193e527e2392c81f92732302360ca2d8f6f12b6323c8368e511aba2c1c792914324da29ac53f8ce922be326c7bc8f571aae3d647aa8b1f24f63604545933f265247dc8f68d76a67f28443918e5d14d629fc674915f19363de47ab8d571eb23d5458f927b1b024cfc546913b28663d12836c2f10e421c7c68c906d03ca39faa58c71b269e4d4ca27846b27d550dea5487190e42056c39687250e4e1c845cd9113266250daa57cf7925fd4366583872d163e2c8458b8b19209a2c2c14890d8a9372bcca4d54ad894612942d84d939b2651da959d24925661cea9e8d16d1a3a160466f8db927a14cd61789334a9571cac1788be2996b32d47ac549da0c25272a54c7070e5151865cd87271a0e5182998c0f517361c9c8898d072896435a641c7191906144499851cb9a82472aa53caf31ede3d1479b933f2935) (ReplayFast.packedGroup 6 0xc74806811901f234bc7ca8d1b1ff24f5ca548721219603e438c815b00f20c746aa871f0e4e34a4697900d02321c943798e6f008210043948f931e1215fc0f29105011a39946648d410a224a62784d4a90e421c948a887190e364f5c86580f902b601e418e8d550e3e403408c8d291cde1c9c6978f950e56422c68d86b1046a3ef49cd82f10de6010420087291f26051c8478fb91b2e510c78482350e3e1bcc390831d1ee614442898f9b1fda4d5c78f8c7529253c267848f05198a39cc393871900f232941a59105222a05ec8448cc89ce739cc7f692db18e53c1635086991e09454638c8079044603046bf4f95a19652a4390831d01f21c9438c8079201a04640ad8d291cde355438f87271f2a432ca548721063a03e438c8079201a056c9eb87291f2634bc6aa871f0de61c6c200915107263c7c7fc84b90c321bcc7f68f9d0a2230ea7cac7231f2a50940bb8d071bba4f328a8d34b1c62454268dc72b046a1c9c17887231f2a086468d91b31a0e2f829b8cd812935454635b917922a20d2c9b853d7a1961cb411f82bf160e298c44794a90e3223fc67c93f11c961c8407c831d27ae01e480693c327ca44848c18d8302b6355438f8e510e4e34a408c895b1a5e251484b89891cd2432c392871b0d5a1a8c53b8a63111e52a438c88ff19f24fc47258721219603e418e93d700f240349e193e52242460c6c1872702b634a408c872d28e62844a2d8f6f14363ee46978147191e39e46aa871f1ca2256c4a290971312518465a4e698e562bcc6ae8e6914ee2a84508945b14363dbc79b8f790e4a39bc6478fbd286e404c8af9201163e3d6c9ef8f591c46418457c8d8114fe29ac95d91f710fa3d3265aca7729521c8403c831d201a04640ad8d29154239bc020871b07d61cb458380f91a5e423c8bc8c15198a3294738948f220a404c68391772226457c5788e5d1936480487e8a6b163e29fc7ad8d81196a4f7a734cf951cd1432e394870529521c8486587190e5201e49b48edd0e5641b4a5487290e4203ec38d86ad266d4da63848d989fef3de48098ff6a0db52a438c90cb20da1c8403c8d990e121ca2836d0cb0e5a1c643938f3329521c84088872901ea03dc6838f990e12349a865c7290e12298ca548989111e4fc438c88ff19f2392c993927327e61c840ad8079219634bc4a2894f25a2460c6c18a770e4a3b74395906d1b9e2bc43948b270e4e441c08b811915424da438d841f21d54da63918a13284a516c8898f6f160a3cdc7bc8f571aae3d647aa8b1f2402457c6738a7f20a629aa875d08f0e361cac35683eb22f2305487550cb8e521c2453194a91312223c9f8871911fe33e49f98e4b264e49cc83687291dba1cac38d86ad0e4203ec9228d83144e186490c86bf0d761c9c07a80f71a0e29dc3928dcf0e3e39444ad83eb15e22c9c0ad8079212e25144a792d128be3dbc8658a770e5618646e7871b0d5a0fac5788a63211e04cc8bc8c1521d6414c5358aa114fe3cdc674915f21fa3d5c6ab8f591eaa2c7c9b49200a1973cb408c8e2d15423cdc86589450e361ab453b8dcf164e23fc4c4870110fa52c47a6901323ee457c85a90fd2425432e3918a13043234ec8898177160a432c85c935f26a63052909ca6b1eae29fc6ab8d8124263d629b4cb0526d24f9c75150eb8e3e1bcc39586190d5a0fac65f934b06963fb48a6923b19420e4c1bd90eaa0db41b438487289cf31c6403c8b171bee39e41118d7ea0db29dc53194a91312223c9f8871911fe33e4725932724e64fcc4a2894f25a2460c6c1871f1ca2256c76e872b15e22c9c84b8a2728be3dbc5508f3720ca29ac85a91f710fa3d32a30d1f710fa3d32832ca77160e29fc674915f24023df486c906498631c6c39586ad07d6423c0999179182a4f9c1a590a7186213dc27e923b1fda37fa618c72b0d5a0fac8a58e8d1f4e188c3108de718624d3488a8393189e30f276ec7290e0a1ca4a5487190e4201e476e94610e123662a30ca6328c2284438d87230e5241b45508a771ea21c6c20f94a90e421c6403c815b0e521c9c83694610e463b7464e857f0e4a010453b8aa103ca2844531912d220e38b463a8e030e5252a438c871b28c21c8c358906d0e061c04390807902b61c7c3798c9d0afe1c9453b8aa11422298c4478c81174e2eac6de4e039c062eb46414f519516107ca548989111e1c6447f8cf9128a253c96893f11c9640fc939945b20263d4465391811b063dbc8af8c9b0e3e256c84b912d1ca214e459392852936360443e8a7f1e9a521a64ec71b083e3272641c71f0de61c646898c83197636446648f351a822f0428985b718e248ec2ea8c7d21d53276a5487210e32056c394906d28c201e476e8d2f0e4a01045088989111e23fc67c93f11c96251481f927314c6253c968945b14ee1c7c379871b0e461ac429c872705e244b43808703220e3e4c5508c9d17763eb46b1872717761ca4a5487190e3641b438f908b193a31d488a87211dba056ca3087230d6244b4883872515423e4c381870100f234bc53b86f3211e2844531888f03e639ec7018c81174e36f26b1ca8b2026457c6b18a270e320104a548989111e23fc67c93f11c961c840ad80791a5e251481f9273129e4b44a2d871f1ca2256c7a88ca72302360c59390970122022c43e915b19763d340dd91f7147642d49208a6b1e7a))) (q (q (ReplayFast.packedGroup 6 0x2c9c38c92011efa3d5c6ab8f591eaa2c7c58b8b19052e0a646898cc91fea193c3525371911e52a438c88ff19f24f944c493f11c961c8403c815b128a40fc9399245144e51943798e510e4a2e6c5508e53129e432c394856b1c9e29dc8a8908f028e051485e8d7f1cca4ccc11285c725fa369450991e725c23dac79b91e39ef23d5c6ab8f591eaa2c7c900915f20264b147b28a6120a60864683933525a22edc95050bd99f24fc4725903f24e6425c05d80bd24aa21f485e91d525b24b847b58f3723c63de47ab8d571eb23d5458f920122be404c9628a61239b3ccc95a53338e32056c6bf8e651e6a4cca8f1ccf927e2392c81f9273129e4b4496c9097017602f492a887d1ef252047ab8f6523c534667de872b29521c8407a872522a21c6403c82c7191e08c468c8fbd15e61c9438c94a90e4203d455080f9164e1ca43d687030e021c147298989111e23fc67c93f11c9601e44a2903f24e6253c9f290cb1c9e29dca32871b1ca21bcc5139245239a1ac450991e725c23dac79b937115e61c9438c94a90e422e6c07a8aa12196393c53b8e53111e23fc67c93e513124fc47258945207e49cc9228a271426479c9708f6b1e6e1cac07c8b27212e04cc9648a61258a404c8af949b1b0229fc535905323aa21f485e53719ace3cb4968811920a651cc7b28a6126e1473644794a90e3223fc67c93e513124fc4725872100f2251481f9273248a289c579872501ea2a8407c8b271ca6253c86587290ad6393c53b9465212e4d248e690cb29521c6c736888f11fe33e49f2898927e2392c3908945207e49cc9228a270e561c945798b9b01ea2a8407c8b2701f6394c4a78e4f14ee423c09992c914c2360c7b58f3725fa284c8f392c52026457ca4d8d8114fe29ac82991ed1b6547366b38f2d25a2046496c947325c229847b5945f1e6e404c8af949b1b0229fc535887d2901346638f8d190222359c7da9425028e06347f891cca69303ec07c93492396195c3524fbda9521c8407c80fb0e521eb4a32871b0d5a47629a4c6590cb6472a5dfc71b1c72133c69a8e9ca8cb44b4a32872329521c9439485390e321c8403c8bbf0e361ac4865934929521c6439080790e4a2efc3968c8f2196393c53b871b28ca1c8c358888f27e223fc67c8e4b131225149ec903f24e628448c0894f160e45440ad82311aba3ef43968d5d29521c6439080790e4a2efc72890cb1c9e29dca32888f27e223fc67c8e4b131225149ec903f24e628448c0894f160e425c07c80f501ee2c9c6c9895b25a2286ca01942f1ed61ca494e870515e62a8479b8f791eae355c7ac8f55163e48048af901328f647dc43e8f4c9f7b3ee46978d55220e423c0a392d11f26045c08c8fc71fe2286ca01942f1ed61ca42f985390e0a1c043818aa1144e28bc7de8e2d21c62bcc79b8f79251649b47b2901322be480458f8f5b1aae3d647aa8b270d3e1a8c73790af291e2fb4652914f1d2d4d263958fd11c67188434d87230a021b7c35885f30e021c0c5f28e3325ee4c8491d9348a5171cb4118912f1e82510c70250e38e460fac5f293211e553ef63968719191e3fc46ae82311c9e29dc5838c7b031a37248be82fb2886450c9368f652026457c64d8f791f7a15ac39185390be61c6c35891251c26438c5f28c4d23953ef65799201163e3d6c6ab8f591eaa2c9c7378fbca53b432ca5487250e5215aca3287230be6393c53b888f27e21c6447f8cf91c9626244a293d9207e49cc5089181129e1c8407b80f51b264b4450d9403285e3dac4ad80f9164e1cb46ae8079177e394458390970dbe4a74280887d1e9a47dca3d8e5d202635cc7eb8ca5144e2a848af8c9b1ef23d5c6ab8f591eaa2c7c93d8d8114fe29ac5368a6124824b24945813301763b626c9c72d04620b1c9e791291b255196a5487210e4a1c6403c912d177e1c9438c87290e0a44b486594a90e42056c03c9465164e03e49cd869f0d461a4c8078d2e977f1cb4390871f1a3204449f491d0a8cb39448658e4f14ee1c64392872d191e394ca5487211312223c47f8cf927e2392c4a2903f24e64f6458391510e36056c03c909728ca1cac57886ad10fa42f48ea9183144e4b649708f6b177e441c74393e301f6051c0a2932b261a45e46fb8de715420d2c79b90531eca43fa5dfc7251ca652a4390872d0e3223fc84b888f1312044408b8119290251cc7b28aa114c250a679b8a6b20c9519672890cb1c9e29dc38c87250e5a323ca5487211736262444788ff19f24fc47258945207e49cc9ec894f058e2c1c8a8815b00f2425c1188d5d154251948838e8701ea051c0a292c91fe221f45308e3f12b64b447a6918323ee360c50e8f6b280650a4809915f19363de47ab8d571eb23d5458f927b1b0229fc93b8a6aa8cb1cb41188719191e1c845cd82c722a201040ad80791c5a51940c68f31017a075c01582d11d6e3724791810d04f6040c8148d2ea8cb1cb41188719191e1c845cd82c722a2056c03c8e2d031a3cc416882cf28ca372479180bb04f609e47329029177e34bc0818eb11fe245ac91e52c985e2341c9644e138e360fac36f8e132019506e38d83eb0dbe1864356941a9feb195c3258b0516323fd29b8d01314d6457c53f9370a49f12dc927500d8e3638c43569304a95f41946c08af124f63574a5750cb8e521c1486594a90e421c6403c815b1a52) (ReplayFast.packedGroup 6 0x3cdc8328a6b24da2e94a3f8ff70e361ab4088871f072a181c58c904d18a239d490b83a922e951e6583906522be29ac9008e5d1efa3d5c8fb8d571e9a3d644528f5522822c7a85ad0b524da51e48fb512795e2411261acc350e3d501e38d914b280e449a7e4d1711f9146168c294a2a5cf348c8814c3588ee30d278fd31d222e4be4211908c9e330e549d88f18a2074ec4944871b07d61ac41ca90dd182a3a741a58fed22063c7c61592e69f8b1c6c1f586b121ba305466d834b1a72440aa51cf5b294539666398c2b1cb13556396823105ae2bc48324fbda4d63d4a6d0d26d2402463e535949d963e29fc7ad8d811aae2be4a4e4c29985231ca76dcca51db53a7e2b593730b0e4a22a57cb070e5a29dca2f901322be326c5358a7f295d4a86390811102a61c9c883946501ee341ca2592a0a00f42148038e9ea63b4c748c74ca19f5e47126cece4f14ee341c5308d831ed6367297ad08d25e936767278a7715423cdc7bc8cf32242517c809915f24022c7c7aa8d9d1aae1c147ac4ff7a6be3fda881d1031942379c7f693b7276212646d04e75a15a39d2a32c72101ea045c88350cba25a432ca3294a90e421c9438c815b00f21ca47de8d5529521c6438d90cb28ca1c94394856b1f7a1c8c2f985391f8a2bcc44788ff19f24f944c493f11c961c8403c815b128a40fc9398a112302466c358894f1c9e29dc07c80fb01ea03dc59387050e021c0c8e68719295230e46b394a90e323ef45088989111e23fc67c93f11c96251481f92732196519439287290e361c8c35885390e021c0c51391e70de63944382856b0be63f144a78e4f14ee425c4ad92d114364b24728894511fe51ec8fb887d1e994b26550901322be2bcc7278a77111e23fc67c871929524f944c493f11c9640fc939918123ce253c9688a1b285e3dac79b8a2f12b61c8407c8b2701f61c6c8cd856b0082056c03c909729364b246c08b0514fe4d242e192fd099e3edc43e926d23f1473638f895d0222359c7da91ad239a25949f1814714c23f3c97e8d8323ba3dac27d8d5323aa286ca2d90131eea289c517924f22fa4eac550915f24fe49b4658914301c604b4757524f81f603e438c804102b601e49a48b0525922a848af4d559a5e3554883908f0e3e3e4c38d924f0de61c8c29c85f30d6248fc2b587010e06472c718837d1fb60e4c2f38fe1236e34b48ca8e071b1e4c842c49054a3971c0c38086f30e4614e438d86b10ad652a4390871900f23f3c97e91cb2666144406192ca9873519437994a90e4a1ca438c871b1f7a1c8c35887210a7203ec3818701219648fc2b58079211e3f3c97e91cb2666144406192cb1f8e30e41a5923a9f8b1c8c36f86190a023f147eb93f8a4ff1cac8e6927f29353ef6a5487210e4a2e6c86587290ad61c6403c815b28ca1c6c38087031f7a3ee46978d55220e423c0a3871f1f26045c08c8e2d0de634ec63d941b0e563a3c0bc939b0d6241e43548e3d237235fc99982251c7242ec5f5905aa7371c947de94a90e32432ca32872100f2056c697908f1aaa1c7c8838f93173638b463d941b0e564e6c59381191d1e2bcc08b8d3b0e36493c37981471f721ca438187010e0a15ac8a8841f26e22c146478ff11e6246941678f351d8648cc8db541b8e364cac718941a9f7b52a439287290e0a394c3908b9b1312223c38c88ff19f24fc47258945207e49cc4a793e52196393c53b94650e3603e407a8b2715423ef43958af31a322c14a40871f12ba46b44b291cd14c240543588a132302360c7b58f37144e479c962901322be526c9008d811efa29fc7ab8a6b1aae414c7ac91d51eaa25c44b98eb5163d405638c94a90e421c945cd87290e0a03d47de872b29021c7c8e68a611ace051c03c8111111e23fc67c894512ba3ed468c8b0515e62a8407c8b2701f61eb4381870113124fc4725903f24e6432c9f28e4f14ee454484b8a27248a360c7b58f37202a45f49d58da51ef23d5c6ab8f591eaa2c7c900915f20263404a2f50158e4a1c64a54872117362a848658e4f14ee47345308d831ed63cdc5938e531312223c47f8cf927e2392c03c815b128a40fc93987290ad65194020901529521c6438d872100f2056c08893e30e4a2e6c5508e5321961ca42b589451c9e29dca3288ff111e262497e91cb2666144485e8d531bda0d347f1846d1ed2306280ad2c914264052a40cd19160a3ef4579872b0e4a1c64a548721173603d455080f9164e1ca43828e531312223c47f8cf927e2392c03c815b128a40fc939894f27ca432c7278a7728ca010438d8e510de6520435890791426460451391e725c23dac79b94ab0e4a1c64a54872117362a848658e4f14ee394c44788ff19f24f944c493f11c9601e40ad8945207e49cc5099181144e479c9708f6b1e6e253c394856b22a2051c0a290bd1afe399499982250b8e36948f154ab9ace3cb496881191c5a414c69d8e8f02f23d9471e901322be526c6c08a7f14d6298410c8d0729563be40df8bbca90351943798d19160a3ef4579872b0e4a1c64a54872101ea2a8407c8b2701f61ca43d687030e021c147298989111e23fc67c93f11c9601e40ad8945207e49cc4a790cb0ad64f947278a770082425c513924526e2359c96892d925c23dac79b92c922be404c44788ff19f24fc4725903f24e6253c96892d91ca63d9443e9480a593)) (q (ReplayFast.packedGroup 6 0x41c8828ed91f6e32cc87b8af104a6448c10e90589f8b38bc3948723288214e4865871f072a181ca548721260e4a5c8418c0d1d061a8c7e28c611fa63fb422392cca1f3188494d4d339bce1c8c38085390e3e4b34699932121f24edc27b8fed069a3a527dcc72929521c1439393b31f7231eca12872329521c8486587290e3641dc2be8e74a0ef3ee43939077164e2e7a83bd0cb0e4a509439194a90e421cb471987290e360fac121818d18f61aac088871f072a3e4c30382c720ee41d47d686a325ce423c81e8d4522e23c7c97c917d1a46421c75f939703ea07dc5d952e78e360fac29c871f072a181c9738fad0e364c649cb8faf0d42314489e4b9fa1965094a5487291f722e7c7fb4f1f82b638bc38d871f072a181c78f4fb9a9521c84a1287230e52432c38d8fb90afa15e473a4fb9a952262439081110e3e3944a128a1111fe432c391872d0e5214e467991211436298c53b894512b633746538cf51eee4c9c93991811b06516c7b78aa10e4e1c14881917d1ae22bc479b8fb9047e2c9c6aa8a6b1f4e1c6c83d8f9302221c7c1ca84df1ad235ec6ed926d144e28ba83dc44917613ee653b8a6329521c84088871f1ca225144ad8cdd131250945088ca711fe33d47bb932724e646046c190cb0e4a1c8c3968e330e5214e443e8cf32242516c7b78aa10e4e1c14881917d1ae22bc479b86f10dd2286c3808e2d1f721aac1ca8607160e348c84382ef05d641ec717815b02ba22348a18c1b14c643da60dd15b1b7632946448f4d23ee39745358a7f19d2457c9008f7d21b2528c71191d318364214606507ba9521c84088871f1312251447f8cf51eee4c9c9399425142233cc890945b14361ca43928e330e461c6c1f58e2d1f264a0484790371f5e376c87b915b194a41ea8e9d25326be474a644cfab191247ba87bca7702221c7c728894512b633745088ca711fe33d47bb932724e646046c18f6f1e6e1c1408c81171cde2c9c8328a6b24da289c51751038e3652a43908e33284a1c8c35587290a72432c088871f072a3e4c30391031c5e056c98e9117069a306c84251038e3e1c6c29c9281211e107c8815085a10a0ea47f38e94a9331c9c396823105e2421c81592891ee6526462290f6a84b52a43908111128a045c3968725023238cca398727284a416c3958f311eba3ddc993871f1ca2256c66e898924e63d845cd939d164e35745798729160e23fc67991212306289c6ce505ba9521c84396811702321c94a3987270222432c3948f931736509436f871f24de063463d8f991a760e54163871b1c620fac82e905b2556397c03c8cdf05a23c8c64c91c917de31ba955c71b07d652a4390872d022e046439294730e4e3e4c088871f20b61b7c82e8e330d5a1ca4865926f284a31ec7188b9b255615ac0c68f991a760e541638ba305a20b3c5ec8f231d7e32648cf91c9253645b497a8ccb0e0634846448fc90e42094c13d8e3d1da232340e98ca51fd645e46974fc99f923bac2c98cd0974731ec7988ba31f5a3f2266fc6070ad64a5c2fa85ef07d61ab463d8e310dbe3cc45d18fad25d63a348a58c511bce1c0c66f94709f931b7c38f926f0ad60e54303871b1c621ab41f5905d22964bac746862318a244f497a908f1f9231ca955d4a90e421cb408b81190e4a51cc39386df0e5215aca12818d18f62e6c7cc90cb0d5614049c383e30c464aac3248f3105020b446e44e3390fa52a48658b070e521c8407c8b271c662bcc396872b1aba29dc39281110e3e39444c4894511fe33d47bb932724e6256c66e8f6118521c8c508937b01ee04dc08c90d71f32319c2b5872705e215fc0bd90f5144e33bc17f918114c6360c8bb8f25154233cc8908a1b28b64e4c7b7933f227644e47708bc1178a47dc7b18f4d043a28ec897888d037a06ec9714c678c0e1c8c29c871b0d624dec3908111128a23fc67a8f77264e1c7c728895b19ba26249398f61142246045508b27022e3e4c53b8c671c9e17cc67991211436500ca178f6b1e6e3de47ab8d571eb23d5458f920122be404ca2d8a611a0e2f0a633d37b0e4204444a288ff19ea3ddc993871f1ca2256c66e898924e63d848c08aa1164e045c53b872714c6341c0bd82f11b0643d48439289144e33cc108912127252f0e17890872512411c2c7858d0b2244645e14c298e5a1c8408c90d7031a03dc7cc82c71e620b440828f229c6752a4390811921ae31ec396871b022e1ca439290cb1c6615ac2be872728e639d43914e33a9521c8407c871b0d5a046486b8c7b164e03dc86581110e3e0e547c987290c0e38cca5487210e360fac39480f902221c7c550894511fe33d47bb93271ca2256c66e898924e63d84392872d0232435c0c68c7b01ee3e6459381171f260b1c53b90cb28e61c9c5308e4f0dbe416c67991212306360c7b58c290e4e140498793870e021c0c31191ff2432319c8164c299426286ca2d901322be326c61482d1020a3c8a614c7050e5a3cc4578906524ee29aa719c7230a723fdc36f8be50be64e1c7e1905d214638cc6144ff78e4204444a288ff19ea3ddc993871f1ca2256c66e898924e63d8450891810e4633cc8908a1b280650bc3828aa118f62c1c53b8a6328b63dbc5138a2f1fee045c3938d070e461c6c35681110e3e1c1408c8f9319de05ec178917d21ea4a249d885d509be3f2c90b4ff795e2) (ReplayFast.packedGroup 6 0x4ecc6d353e7a3ee39727cbc7270e5a50943948f970e561c149f394a90e422f2c883815b1c5e432c1ca86071fce15f42bc8fd92766369a7f3c71b1f2e1cac35683eb0e521c14396942527ce52a43908bcb220e056c0a98e2f21960e5439386070e4a3f9c3918b9b22262f347cb8af1154229dc53194a913121c84a128bcb220e054c0ad888d27e223fc67c8e4b264e49cc9f987270e5a1ca43958705128a253c96891831b063f9c509945b1ede3cdc50d87230e361ab41f593e71c5e432c1ca8607211e401c6ff8475214e4dcc11f8b2720ca49dc53550a78e56429c356839526724a249d8902b185631cc67e8c33188e38c48bd4bcd9b4e397c03e8ddf260e3e6463c8bcd26e64c9499c902b222e33f46198c4708ea38c46378c071d41328671194a29fb31c6c718872b0d5a0fac84791791fb248ec6f38ca09fcf1c6c7cb872b0d5a1cb4a1293e729521c845e5910702b6054c71790cb072a1c9c39486071fce1c6c39586ad07d652a4390815b1c5e423c8038e591bfd3f9e6d38e5f00fe01f494b8f9926e64ce46a8911719fa30cc23a85471fcd3e5ea548721284a2f2c883814d02ba054c86583950e4e1ca430387250e5a0b1c11882f11f2e4dcc74482fb267215ec23b906719324c747b98c7d1d82526413c909c9797432c1ca8aa114c61c9ca1287290c0e1cb439294a913121c8407c80fb01ea1d9438d88ff26ce1cac57893e707d61ab44a28bcb0af22edca5487210e4e1cb4a12872921964d9c38280fb0c0e30c49d98f2c976f1c8c5099113043251cc6ef8c93176e3cb49f19179182a3a6c76980a318820c0c7d18df318ae508c61e4c41a70233d47bb8cf3207e49cc8c08d83129e1c145938a7725a2286ca2d8f6f1e6e419493b8a6a97971c9c39694250e5252a439090cb0e4a4d9c395871b0d5a0fac9f3876501ea03ec1ca8607179652a439087270e5a509439490cb26ce1c1407d860718624ecc7964bcb8e46444c10c94731bbe31dc6498bb71e5a4f8c853917b22f2305474d8ed301462f2c8be8fa31be6315c6e98c41187a352c8cc8473093a36a47418c4718112f2e38d872b0d5a4a249d88c2b179644f41c28ea31d1a356c3109172a6cf1c9c11882f126a137fe39594a90e421c6c6ff931d1fda45f47d193669cb311d4239940709ee38c4637834b22f140de84790371cb1509639494250e463ee42f994a90e42044438f90cb24de15ac7278e51128a256c66e89891422329c39687251c6614e47c982c7160e29dc38d88ff19ea3ddc993927323023f441188d5d17860b641688e051faa2f0ca12872329521c8408b871b0d621ca47dc85f30a72044438f8f9303da07940f887010e063f1c64b8fdd1d2e4c846914fc79f72393c53b94a90e42044438f8e51128a256c66e8989284a284465388ff19ea3ddc99392732302045c3968725023238cc8658bc319e6448450d9403285e3dac39487230e061c04683803d03ca377c550926f0e363f4411882d11c0a0b646ae86b10be614e47c98b071f8e438c5138f4115e628bc79b926d1ef23d94809915f24022c7ca518f55164e39bc351915b2102329469e4fd594c2360c7b58aa1255221f438087031cbe33cc8908a1b28b6404c8af8c9b1ef23f545d4901b1b42423c81e9171111a3d348fb8e5d14d629fc6c0927b163e528c711906115f22bcc36f92429b431cb4937871b1fa2357439186b11c9e14e45838a771f8e438c5138f4115e628bc6d04d238b3a166c82a4bc38e5a1ca4a5487210e4a38cca128fb902221c7c865926f0e363f446ae82311ca225144ad8cdd1312284465388ff19ea3ddc993927323021c8c35885f30ad6393c29c8f93058e2c1c53b8bc314c2360c7b58aa121524aa443e8e5f19e6448450d945b2026457c64d8f791faa348c5d4905d20423f3c935903d22e222349218f4d15e647dc8c7d2011cba463a7eacfd50e45490e39186b10a024bdc9218dd49f9f1c8c38d86b12042423c81b8c731baa3f3c27a8e3097871c8c2f9856b0c0e2f0a7e8c7230d6217cc29c872b1fa2140497b4fb98e5a3ee439582310e4e52a439081110e3e509408b872502321ca4391853921960e5430382c70e361ac46058e6f1896510416881e51a0e38146ef922322b64c7c6528c7f18aa4102625d4a90e42509439187271f721cac17887292196044438f91491fa9315662890a3214231546258f069817298ca54872102221c7c728894512b633744c494251422329c47f8cf51eee4c9c93991811b063ee43958af30e4a1c8c53b8b2718160b649c98cf322414e4e550872d1aba2c1ca2d8f6f1e6e3de47ab8d571eb23d5458f920122be404c545913b144e4e4a605d4a90e42044438f94250e4e3ee439582f10e521c8c86591491fab1c6c35881110e3e0e547c990ad09be3ecc9da8fd507f6302c90b4fb98e4e52a439081171f72341c63a81e51bbe510471994250e461aac392811902221c7c7c9872921961c6c88183eb0dd21bc48828e6f22b6329426f841f1cee45e421e903d25023f141d48d32a20b52a44c487210222251447f8cf51eee4c9c939871f0e4e3ee40f2944122061bc43748729022e1cb439281191c665094391871b0e020fac683803d1bbe2a8416882d50d56298c50890cb083e395467991211436516c882841f1abe110c2f890f923b544168bd8e77237a4a0465284cf02ba))))) (q (q (q (q (ReplayFast.packedGroup 6 0x15ac7278725058e29dc4c4871b11fe33e472593f3264e49cc99c917d17524d349b993991a22381480d8a6105da0ba4a2089451ea6450c7a692d123ee460c50e8d8328a23dac809915f19364e748ce8e5f1bbe4aa40c68bdb17b21c8c6e490bb04a238f29ceca6115421cb49ce871b24de15ac850869d1c6213d48c885ad23b94e763918a13273a387c593926d28ed4ce6a5489890e42509487c910702a6056c44693f111fe33e4725932724e64fcc3968d5d26ce432c43e8aa11c5e0e54394856b1c9e181c39282c7160e29dc99c9195251232647b98ec104fa09fc80d8f5325a2460c7918e5f25524a5c60687231426371461a939d1436289c93b8d83164e3dac85c94af15e53c8ea5489890e42509487c910702a6056c44693f111fe33e4725932724e64fcc9b390cb10fa1cb41ca933919321c9416387290c0e46547b98ec104fe09f480d8f5325a2460c1188f2305f615ac944871b1542256c0a6815d1ca2393c53b8f2d233a25140a38f4d228647dc50e940325c23dac7b2871b0ad64a2420f8f969ecb1c8c5098b9b273a387c593926d1eca404c8af8c9b28ee29845e585910b1e475c77654778e5a35747278b0714ee29ac53f8d8124f6339458f8f550e0a528a712c6211c49510639680e91dda095465950f9a6ce1ca4865856b284a181c392872d058e52a439080fb01ea1d9407b90f929521c8438d80f70eca03d407d93670e52432c937856b284a181c392872d058e08c45e5944127d203ac18194771a6e38fc6ef8d111ee60a0479693e3205636a4a5686e90de24d3424d84a10b8216fc5dc90371e56415409583df0b0a162c8b6929b1e221c0434886951b863f8c60b8c131e1e330c8ff54418e5a52a439080f504621c94163944122fa3ddc6ef818d020a3c8a7bbd3671c9e29dc865872d0e525094a54872101ea03dc07c8bcb14c2262447f8cf528821bb48be89451eee4c9c939823119e64fcc4a792d12306360c7b58aa11a22357438d8b270eca03ec58393e32142284ca2d901322be326c7bc8f571aae3d647aa8b1f24f6360453f905314d543e687c917d1c1201f46ef8f99031a04147914e098e361cac35683eb0dbe0e54a5487211e5a4f8c98691a1224a1884311929b0b0a164c2dc8e091d1943e638d872b0d5a0fac36f926f0ad6181ca548721208e4a249d885bf21f2397c6ef929718f617d42c0914b1d1a4bac311913d25ea133c3819304a1f31c6ca5487211e5a4f8c87c53059b5a3472850c71b072a15ac30386b10be646fc7cb91dd214213d49c3923b07be4c12a20d0cb0e5a1ca4a12936729521c8407a80f701f22f2c5308d5d11fe33d4593876501f615ac7278725160e29dc4c49289154251043918a1319e6394c9c08e4b264e49cc8c08d831ed646bca39901322be326c7bc8f571aae3d647aa8b1f24f6360453f8a6b128a41964a792d120a551ce67a8e4b264e49cc9628a2723cd43e638d86df23420fac35693050b0a162c89e847321f21922a20c71b0ad64aa47cb8e5f27c53e5e38d86b10e021c0c97e4bcb8462341c1789350a6cf5094394872d0e4a52a4390872726ce2f2c578872b2952262439094250e4e3e5c0f381e521ae441c0a9815b111a4fc447f8cf91c964c9c93993f312b605747288aa114c61ca4396872514ee432c38294410dd21bc49b98245047e377ca398b271e5a28444a281470e0246044a78d8325a221f450d945b1ede3cdc832947914d6404c72e8a8b151a47dc1078c891e9951065e5872b0e521c1457894a913121c84a1287271f2e079c0f290d7220e054c0ad888d27e223fc67c8e4b264e49cc9f9895b219639445508a630e5a1c9453b9441048a08fca398b27142225148c0894f1b064b44513887d1436516c5178f6f216a50a2a20d425219652a439087271f2e079c0f290d7220e054c1ca933919321c9439682c70e5251048158f731d822f2c3828aa114c635f417d8c7929521c1490c928929521c848838153072a4ce4395871b0d5a0fac0ad8e2f0c0e423c8038f1908ea11cc98383ab211a379c27b8e99213e111c6135307888e4c1a90cd3b31b4d31e6391947318f24864a5489890e42056c44693f102a623fc67c93f31c964c9c9398a132302360c391902b1ee61cac38d86ad0e0a0fac578814d02ba38bc1ca86070e5a0b1c53b908f028e401c85d89451e32253c23a92d128b63dbc79b926b075642346f38c4720a63a64535921b20ca00dc593819d195949ae2239306a4334ecc6d353678e3e054c9f490c5060651948838ddf01f603dc38d8f2d1a0e4d9c3958fa322f6110c90c4bcb91fe2f2c86587290e4e3e5ca2094250e5a08c49b993b129521c840f381e521ae441c0a983952672326439282c720563dcc760827d24d6057413c8f2305a626240ad888d27e223fc67c8e4b264e49cc9f9895b1ca22a845318a7704b2094c5ce8ddf28e631b47968a1128622514a1b9181164e253c43e8d83144e4b447a68f6b295e286c9f34bcb90fa2bcc86587290e4e3e5ca2094250e5a08c49b993b129521c840f381e521ae441c0a983952672326439282c720563dcc760827d24d6057413c8f2305a626240ad888d27e233e4725932724e64fcc4ad8e511542298c53b8f5325a2460c6c18bcb0e5a357458389890e4250dc4a28f6b1e9a3cdc8fb8f79143a514487f9013164e457c9ce918e9797) (ReplayFast.packedGroup 6 0x4dfa97ac72314264e048c08aa10e3615ac3038b270e4204447298e4f14ee4f4497a916d187e36bc82591ab099e289c98992b50e06479c53092b325c24b1435d8d6d1ed6404c6fd915f15e6326c7fa52efa3b21c8c50993812952262439092a50222054c88388ff218a4d9c8658cf319ea313c1ca941324e646046a092ef160a25741c894250e5215ac91c871b154203eca328b270e4a394c5cd8e4f14ee4f8c4a2894f12ca4b5435686af0d521cac57990b90e0a40442d78d9ea02336bc513851123ce4b847b58f372022324c53092c52026457c9008d991efa414c7ab91d51aae482c88e52d58e3630fc5f886c126fd4046356872b0e46394c69d92b514c24b1480892d49b331caca4d8d8114fe366453550b9931223fc6798cf5282649cc2b592390e362a8459387210e46284c9c08e4f14ee4a6c97a85ef1b2a46ac93f90b91b3336645304c3f8e3615ac303929b25ea17bc2fa904b07ca1c0c74e846508ce4aca627d4a90e424a940888153220e23fc8629367219621f46798aa119ea1c6c07d946523b21c8c394856b0c0e2c9c50993810e4a394c727942514ee26246c68c4f144e3d9c61f8bf117ea422c1ef895d282649cc8f392e11ed6471472f807900fa4a5c4468d3b0bea160c2c08dc527124b14809915f235e326c7de937f0d7e1aec5df51c5a84a52a439092a5022230fc3148bf502a61c6c9b387290ad6432c91c93e3238a52a439092a502224314a128153220e1c6c61f908b12ba23fc9b390cb19e625144a7896527c6393c53b872523b21c8c7298a1327021ca42b58a271ece262467a941324e6479c9708f6b0c522fc46c685c7154203eca328b2717364c0c805902723aa46a450d9053284e404c8af8c9b26721ab4a4d8d8114fe4cd45355303a9521c849528111284a054c883871b187e422c4ae88ff26ce432c679894527c6476450987290ad6289c4c48cf5282649cc8f383df1b1a16fc3038c4f01f6412c9678c150d5a1abc35490a8a38b1cac36f91c4a66b298468392b50432014c99a527fa3aa1c0c91550a9a6ce393c53b872523b21c8c7298a132702289c7b392e11ed62a845798f3729521c84952811102a623fc862887d19e6253c4b294650e522c9c5cd898921521c0c91591d51436414ca13901322be526c93f8d81111a29fca0b9302987f47643918a1327021c94729936729524a94394856b284a289c7b390cb0c0e313c6c687210222054c88388ff218a21f46798aa119ea1c6c07d9465164e393c53b89892536160c2c08dc50b0a4e246c18f6b27a231dc7df926f1a7612044ae941324e6479c962901322be326c61f8079111a3ef47938799090625cc4a2894f12ca47548298a6b14fe3604a4d861923b630843244f2794ee393c593871b11fe2a8443e856b0c0e313c7de8d8d267223fc38d8e4f14ee412c9678f5312ca415c96a8c14987f1c6c7278a7713124f8c4a2894f12ca415c6f892d51d3a305461f4fbda0f24b549f78fbd12c930fe61f904aa5ab1ab483c949b27de36049c592d514fd415e1f594492936475482b53d18ad64a6c2c1871b0b024e24665908d0b7e170c391872127a20f943818f2700fa377c69d81791a6a133c69590010d7619dc2338ea11e1e32947d24d358e360f942df85c3267241e48008ed11a6a3c52793c71b07ca16142c185bf0b864f8c6f89339097e400278acca51e2937a638d917d0dd64e3c6f48f270e56378c7d383eb0d5a47ea97ad16d25e94ce638d83e51d3a1c043818467177d4a96a129293219538c68b68e3125e94766a54872123b20444862871b0d6250949b3923f21961ca42b585f3253646fc5fa86c126fd36666838f7f2569476638d94250e3e422c9b3923f21961ca42b593869d0b2c7c71152eda78a4bb267bccf7282530863268c20a54315e499e5185964246129b3d4a90e421c9c39487ad0e0a44b4a12871b26ce01fc3ac807d2542054c08890c528ca3a1495a80fb0e561ab48ec52a1a1964a4ca1253678e3652a439087290f5a1c14896942526ce0444862841f254252a439094250e4e4d9c08890c5225a36640a994650e3603dc20f87290f5a4a9435886c10d494a8639192a10e561ab48ec5367a1964a4ca12d12d21961ca4303872d0e4a52a4390942526ce15ac99c871f02a64fa4a32910725de435486b8ddf0e36350463b8bb91e5a4f8c80f942529521c8439293390e3e4fa40a994651bbe3cb439692ef220e435c5dc8d4121aa0c0c075936721961ca430382c7046238ec8ef8d371a2231f47b991951a921b342e08d1d219e407280fc72b0dbe407c3568e252346349c7d391c506fe131c62c4d278e561b7c38d86ad1c4a349c9b0861f22d2384a8d1c72b0dbe46548238f73238a3e9c8d153398e524ce4395870526ce1b7c57890cb154252a4390942521f2441c0ad888d27e2054c717926f072a15ac7278607160e1cb43928a7713121c6c47f8fd107d61ab467c8b9b1ca6392c9f9932724e638947ec8e5f00fa4aa494b8e831f32284c2fa8e9f230229846c18f6b1e6e33f4378914128e63de4809915f24022c7ca518e2316362c2c57c8d8114fe29ac4a2888d19f2419267ec3950ad6181c9448cfd1aa13f66a5487211fb23cb267ec58119f93896712872aa6731cb41189367219621f455094a90e42509487c910702b622349f8815312b605340ae8e510e52)) (q (ReplayFast.packedGroup 6 0x25c44b9900b2416131c9bb90ef20262e6e7bc915f173551f6579945b1c36414458b8b191fe61a0414c92af14fe4ddca3e52f39f4e4bcc6dc5195a32a16cc2ea8ee4a7a3475470d4b9ba40242a67ab927f99423d646d8c7091aad4b5e11893ac97f3360ca2d9329288d49766eb925c9f0f29fc93c926ca8db50e4a364e499c9e39229cad0512729502e58d940b1f0d461e8619186a72b3fcc9ca525fa2be289ca4b926124bd51f68af947c9bd343bc6f4539594fe51f66c094978e562bcca4b4f5587ba3ba2a4bcf7b292e3d5c6ab8f5919423d546ae8b052089331e7ac90451ea9382e705878f198d362636f8d891a212ebe5d7947d27293dc67b893b2a197457c9008f7d1eae355c7ac8ca11eaa494c86590449c37479c828946925c2387479b8a631ef2393c70d4e1d9fe648849578e1ca5ff326c97f541394c63fca862ca63224d499658d8e22a44329dc9104bb994ee2ee270ecf371ef238727bad1e7258a404c7ba8f791eae355c7ac8ca12402457c66b8aa314fe1c1c7f9898924c94bfe7be92fea24f500c962901322be326c9308ff314fe360493d8f7d1eae355c7ac8ca1224e3d528f8d1f1258138567c2927b25812ee67bc8e1ba02638767ab915f1aae48046f4cca11eb143c653f8ce922be48046f28f571aae3d646508f5521e237a48224ce399c64b7c50e8e1ca5f72ffc60292faa423484457d8e1a9eb72c847ad4f5596423d52711cb211c4537c658f8f5a99432c7c7aa4f6f95f62c2a7c4caf91f11500e50e94029eaf2c9c7ab52e1a5c23dba910d2211edd360e6c18f6e9ed74b847b552b7a4423daa7b6d2e11ed939269108f6c9ea73d4c7245263a4c63922913d227256d375e9138a6ca4db49b45364d479c5e04246a34cfb99f61c929dbd28d276d31ae635872a9def11c477b5407a80e1caa8c9d0cd2325492e9258dd6a5534aa43944f3b9e761c6444790971ea5480e3928b1724a6099c9015465963e5192960cb0715f62c2c59092c11941343638d871d0e4e1b7c1f5918b1a1a37c277dca2728bd464e8c98efa9cc7115c22d8e629c331c7c4ad8e511c3152763968b071aba3de49008a77293937a689d8d80a76f39546f393b69f3f3e7c7f45127a28a449a8ecc677234d47467a9896499db33b468e53459b024d1496152498e4e38e49245073a0e61cb271bc72704620c0c71b93f6a2571c7c1c684b922553bde379840109b24eba924d2491ded4cf68a28af0a5873cf496152afa55e33a28a3c721228e400a8e9cb17163237f492a8295018a474a925c723055e06740be81d11d55351e6e38452a3872c5c58c91c30d0219f43258d251a8d3ae6a0691f69caf395c75c51d3818e1ce2670cce123615036488940ca1b3360486c8af919422c2c8e98f87174a492aa06c71b11fe39aca06504f83ca079c8695465a3a632828accafb22b1436658f8dcf21b1379687e8f7d1b9e2c1a8a2cd5d228950b67ae942ca6cf4d9c39787050e5147ce0eb91f2a8574e2ca15542595162a3410585cf26525092635ce7118fa2a2c89d81e918d5513e38d9353269e513c2358de4a84b4e2c7a152ff964e4bfa9c1c5132705432e5d2925e97af0fac3568bd6a5f7181c2b592fa979f1ab45e7505586f64152986d19d26194a962f88d2aa55315ac9544cf391fe33ca7aacb271ea952a669c91a0a6cf44b49b394a9254a1ca42b590cb284a48e4390811102a6519488380fb0e36413c63d933d1bbe47449f191d922fa37a45dc81051c29476686594a923b24a9439493670ad65094827933d12ba1c840888153220e23fc8628cf3128a253c4b2898919ea504c939862717ee2fcc5fc85130a7e47a438d80fb1ada4b5c3038a131b6234c42df8581252e0ecc38088a524fe286ca0190a8a09f52a439092a50222054c8839425209e45f43798b9b1a82041470a4b9ba3b21c8c50993812952262439092a50222054c47f90c526ce432c6798cf5284a413c379941324e646044ae86eb0dde2a8438d94650e5215ac59387251736393c53b8d8d0b7e4f4435686af0d521cac579922b271e341c5308d831ed63cdc4a28cf31426253c4b291d528b6404c8af949b1b0229fc8298a6aa7a34d9ca5491d9254a1ca42b590cb284a36342df8a1327022624390811102a6441c47f90c519e633d482786f3282649cc8c0895d0dca1bac3778aa10e3603eca328b270e4a393c53b93d117ea3efc1be929b0bea160c2c08dc51b063dac4a2894f12ca4c242678d2b090640bc35d897323b6475430c865328b62bcc5829474a6135094379895d29521c84952811102a6441c47f90c526ce432c6798945129e25947278a7723b2284c9c0898919ea504c93991811b063dac38d87290ad636342e086eb154203ec91c8b2726122bcc79b8e9d28924754a2d901322be415a74ecc151d3a340c6f853d18e364f445f883df26fe1aec3808bbea6131c6c30c83eb2611413ea548721254a04440a9910711fe43149b390cb10fa33cc5508cf50e3603eca3291d90e461ca42b594252472181c5938a1327021c947298b9b1c9e29dc4c4904f189e35041c88395282649cc8c092ef1cbe01e403e8ddf252e223469d8ccb0bde17d497a86ad20f21cac57981791da202244518ceb288e286ca01942f0e0a3dac95a8f3714c24b14809915f20a6366297ac98911fe33cc67a941324e61c6c97a8bf10d82) (ReplayFast.packedGroup 6 0x244447f8cf51cd64f14725943f24e6284438f8e5112b642cc65391810e4a289c19086970d461a4c38087030d3e4d8c2b591971c9e1cb46ae8b07288a1cbc11a8d1d14ee313490b92cb06fe433438f838d18fe34742b5872d057a1cac11a8cc105e2505439582f10e5a0af411a917d26e62ea48a4811703de341c9118c71188a32cc5e88ec4a82b44ac944941521863e4c8b287191ee63cd488381ed03d645bc64c8ebb188a464481d50cda19a29846f186db28b24c5c8098f3722be3de49008df127be3d647428b1b208a360453f8da9233a4e6489590c3091246ec8de4da9944e244447f8cf50e3639ac9e2898912b62844890894520a250346cd519183ba3b8a626c56b0e4614e42f984fb18a63bc462691911b523fa42f38fdaa6c71c6c395872f046a1c8c39485390e3e17cc9b38401211635842b591970de64d8c39184fb0a22526c7785363a6c60a746488c01234e410433b867b069638e46928d0f072616da648c723288a1c7c7f692930e3248fc379871b2116485c965912b06fe0e347c98475247632441a593e323c23f8c6a78c6508b64404244873b2492353433e8c8aa6c71c7c379871b26ca4d8c90b5365a6ce40e49b28e0b236a4dd2a22d4450e35358626a8d60a8b3284447f8cf512221c6c73593c51c9650fc93991e71e9e5162984c7290e4e298c98487090e0e1c1438087031d724d9c395872f02224b5c39686c1160a0bc453b89890e461ca429c8af314222a84488871b11fe39ac86491fd19ea4f149be921f1ebe4e1472593ed0afe329c9798719111e01e46b392c71f6a25140a3926328ae450c939945b2302360c79b8a2728f94bce38d86b1083e1b043038e0b215a4bcc6dc85110caa0e4490b93bf1b7e46342db4eb98e561ca498487050e0e1c245318af31d724a4c38c888f25213ae63968b071aba29dc4c493671542251450889110e3e39444ad90b3194e23fc67a871b1cd64f14725943f24e646047f291d528b6360c79b8f791eae355c7ac8ca12402457c9578eb928d94a4639493090e0e26249b390970e0a1c245318aa114ee25145798a1112221c7c728895b2166329ca0c9409287e49cc8c08dc523aa516c6c18f3711fe4b1c38d8e6b1aee47dca3692af22be525c94892c2a6131c9c395872926ce4c24879c3210e0e1a5c38286a30e021c0c34f872f23ca0bc411a81110afe07940f38cd51e52434c396917d220e38bc0aa871921e61c6c6c6c7190c0e37bc1c58d8d1a62172461685d11abe35ac22883fd2119366e7f98baf28d937f638c8079235a2c5c58c8dfd24aa0a5c14a8299006a361c6cd8223044a04748148d3ea6131c9439593090e5e08d439382f126ce244438f8e5112b642cc1908a6315e628443918aa10e5229dc38386970d461a4c38087030d3e2624653904922fa45249b9938503ca079c08b872d1ee250f471689451cde0af46dd8f210e3623fc9938e6b19ea49cc9e291812242516c6c18f3718d600ec7678ca51ffa4d7c809915f26da5272635ce6b0e5a1cac393872f05e239445318af312221c6444684df258e446c6bb91f728da4abc8af949d20a64ddc6358bd11d79412638f87270e561c8c8248a770e4e1cac15e94671d3a1cac39394671aba28449b3871f1ca2256c8598989194e298c5798aa125261c64447909700f25024a0c8945287e3f9493991d52302516c6c18f3726c639449b394091fca47545318a1112221c6c47f8e6b10fa4b7465c946d1e7a3d149578e4321fa39449b394091fca47545088a630e3639ac48888ff258e35dc8fb946d0e462a8443e8cb925863d147bd8df127be3d647428b1b1f123e145458a8d0ba6172c2e7902f20453a767b88a1126ce244438f8e5112b642cc4c48ca70e4629dc5318af30e562a8438d88ff1cd633d49e28e4b287e49cc8c089451fca4754a2d8d831e6e3a745798aa11422244438f8e5112b642cc65388ff19ea1c6c73593c51c9650fc939918114ee298c7f291d528b6360c79b872f0e561c8c39493b5215a32641fd911520563dcca068ec123ee335a74ec88f258e35dc8fb946d255e457ca4e8a8b151a17542e79475242d41267638f731f3641ca9b6d46d281a47da7cdc72f046a040407f82a51a0e3e6c9b65073a6ce1cb4949871900f21c7c8399363205e4122a3ad03926ea446a66bd46d20a64abc53f8cd729394d8e94987190e3e12e41c6912b19224d8a817d21720724dd2a33c72f020203fc683946726d94c2638287289b8b5024488871b11fe39ac96392589f7f244447f871b1cd61c7c4ad887d25b9465e39480791cbe465c38c50db911a1c6499490daa5db23fc67a941320a24ca4976542b962e2c6414b867f2855414e13f8281234e4dda711c673234d436673890d8a8173e247ad93df1eb2502c7114e659cca3a12903d2071d09526e62d866aa71f092412582a3228d33869378ce122ad4cf699e8af2a4eb33cc93a53d19e4249d292dd3ff24e933ce67993fea83350649ff4db59b024bfa956d2ad1b69515ea2b925a9ccb484458d4ce18d82338297fd15f24f64bfaa09d013255e393ca095425a5863604a129278a72b457c9ca51539d1e34ec683915299ff289c70d536ba2264daa854d0fd1ef642a28cac38d232938ae38c8e2b06ae455a8e9d0ef23a6171467f8e64974f2e9c62e925527a14b868f38af3258a4b8479b947d23aa))) (q (q (ReplayFast.packedGroup 6 0x441a984c71b2612393c394856b0e5644b49ea8bfd180244dc9b3903519024d8c39185f315e6284455089110a721c1c382841f232e50b44c4872f10fa40e49ff925b022243246b38ca71f6a3a1c7af8719111a055c835872d160e1c945138cd5060625145308f29207e0bb493991431f5646048f392c5192a3db4a2b8f3720a23de47f992bd22be48046f88d571eb23a1458d8a7724093eae396901b1f560aec9e7506b883e1b047054ca382aa044480193e3194641aa896d12d27ea1cba9eac71b26121ca42b593630e4617cc3958a1126ce244473593d50a721c1c38286b1232e50b44c4872f27fe496c653811121923ed49d687230e524f5429c93670e561c1439790c926c6044450893090ad650b492d87071312329c9ff85f30d621c0c3808e4f15e6181c8df92a907523f7c382872f022235f466a917d0e5a51148254fdf94c248fc39683031c6e25146888fdf207e40842b2856124e625749158fe50e5a3574583872f14221c8c3928a2722523d047b391e714ee3dac7ba53ad8e32359c4a288ff288a051c81f8f4f24e6515c8c093ad0e561cbc0888f5f0e521c8c2f9856b0a72465c7278af314222a846f1871902aa1cbc0888f5f0e5215ac5508d7d19aa0c0453b8b0522861c9451391ad1c3649548e98f351b0d378e5308d1f28b6378ca48937d1e6e29dc8a19013144e4e529d6c72d275a38da91fc6b1247e1b049bf53d5a6121ca42b593630e4617cc39593670a721c1c38286a30d261c0438190f3232e1cbc9ea8235288a347c71b8efd1bc61e4436d872d1f5a4e147e092390e32055480193e3053a482488091bd1a9e357c8dd8545230e321a9fbd04b22fa4f849fb4bafa8d22ebc91351e58e5e044411a91e51afa079c0f28121273d408639185f30a721ac48109399083e49bc8568fe9247631bc34a8c2f07f64e329ccc7230be614d427a8dd49c9749bc8d88db8a6c7289c508936712221c7c728895b21661ca49b187071312329c382872f0e121c8c29c93090be62bcc3958aa10e3623fc20f8e6b0d6233d49e28e4b287e49cc8c091e7273247f4360872d160e35742b58e4f232e31346008c05190240e48208ca51e9e496453b91d520a24adc79b8f791eae355c7ac8ca12402457c809922528d22984898912f19623e348528ed7019235c410e9442989b4c249b3872b15e61c7c4ad93630e521c24382871b0e4614e448888ff19ea39ac9e287071312392ca1f9273142239448598ca723024e648fe86c11c9e15ac3968d5d160e1af451391e70d62511438187010be62a8468e8a77189a485c7f692cb17423efc38f838d18fe29dc394856b26ce1b043968d5d160e455450889111ca2256c8598989194e23fc67a871b1cd64f14725943f24e6460439787230a724324513872515420bc48cf8c991e9e49648ea8e1b174a31149068ebb1ee6431a8cfca770e521c8c2f985390ad6465c9b386c1160e2844488871f1ca2256c8598989194e23fc67a871b1cd64f14725943f24e64604358841f0e5e2a848cf93731d124a2472381f103da1c64717843f01863b6c7f14fbf94c2347c98b86db20e2223c6e28fbf23aa50e4913946d241d467e38f8f93233e1354966519f944e1c943978a110e463e4c890919f1f6e386a9ccca2714221ca49b18707131223fc67a936712221c6c73593c51c9650fc93991e70e3e39444ad90b3194e4604382841f0e124c245798aa10d2a393c9cc83f508aa446c43e844f1b7e3ceca29871923aa425c4a2905125ba32e49138dd71c924af479b915f292e360453b8a7ea7331ca439193090be64d8c29c87090e0a1c04381870713121a542b591971c9e28449b389110e3e39444ad90b3194e23fc67a871b1cd64f14725943f24e6460435894450e5e1cac8648aa114ee4e642b587230e361ac4a22841f0a721c7c2f9840125261bcc8db87191e6a179c7ed8db918a63ea490b92cb1b8e0e340618d8b1c8d4e663968b071aba4e64395872d1aba2c1c53b87290ad62844488871f1ca2256c8598989194e23fc67a871b1cd64f14725943f24e6460439787230a72432420f8a270e4a2bcc550911f18fe312437493732242386c5d28fb7188a48346b0511f942224448598ca7230223fc67a871b1cd64f145508ddb223e386a9ccca611dfa347c98b84fb1bc6485c6249399224236a4a2d920f94fe4af46da4c4998061c7c89590c708e631249078df91c41447e7a7911ea71b31cc9c68fdea6c74d9c3918693288a1c7c39487070e361cac382872f046a1a7c38187010d461a5c29c8321261217cc39293630e5a0af42b5919728ea0a94a2c8c01180a40e41fa8455234e446c9e98f55208236fc1408e2f1b8e0d2c7438ccf287a0d7463d818d268e33646378ebf1e6a334c1c98e60a8b34c2419087290e0e1a5c38286a30d261c04381869f26c62c1c395872d1aba2bcc5508a1126ce244438f8e5112b642cc4c48ca711fe33d438d8e6b278a392ca1f927323021c945138e4f28ea519c530872f046a5164a488f371ef20a742b58723288a17cc68e8d1f1dfa29dc6268de31f5a13d480992171dde457c5d0910124023ba46f8929b10fa4f7c4478f4926823d648288d9b240d502e579940b0e5551d63948723261217cc29c93670e361c7c19086970d4615ac8cb94750e521c8c98485f30a724d9c550872b15e61c1438389890e36) (ReplayFast.packedGroup 6 0x41545e7870514ee1cbc86491451f9a2ec420f8b0714221c1c4c489111ca2256c8598ca70e061c04735912d15422fdc5f993b7285a21f463993ff287e4c049398a6323024c5c68a932f24b2475477d901325fe360453f8fdb28d951bea378719111e5024a0c943f24e646048f38f1b14221ca4383898926ce1c7c728895b2166329ca0c9409287e49cc8c0909726122f3c38287230a7229dc8a28b070d6e39ac8968aa1069645845319235262e3bec80992ff1b0229fca44946c9e3744547f4887d265e49648ea9051256e3c6c36f8a631df6404c97f8d8114fe366c4a292689e3739c498493670e522f3c382871f1caa29dc5088707131239444ad90b3194e5064a04943f24e646048f38e6b24b2475482892b7160e0fac8968aa11e364c447ed8ddb218952264ad871f122223fca444d1589ee3a2c2bc91550d6e0fac73b86d925261cb438f84df18e63fb468a8f93090e4dcc8de92890b92357a82ad3090e461adca228a110e463f3498483eb20aa491c53187290e0e26249b38df5111e5064a04943f24e61c7c728895b0e3244b43828baf128a3f948ea945b160e2bc48598ca72302425c7358aa11ce2524479b926923ee51b4957915f2402379453b8e5128123f948ea8a11122223fc43e92dd197251b496191f0975f1adc1f5940f197e485a82aca110e521c1c4c4936712221c7c728895b2166329c6fa888f28325024a1f927323021c6403c90970d2e4c2439185391caa4bc47e687050d6e39ac8968aa1228a29dc4a28fe523aa500482a898928325024a1f927314221c7c728895b1fca4754a00872f0e461ca429c90c9228a42cc65391811caa4bc420f86b707d62a845fb8bf323124d2c27b8e8b276e0af4a338b07144e41449348baf244247dc873905304a60a0412b825904fe404c32492091e82457c53192411936366c9618e14a1cf3dcc8738ec122fa3264895906918e630442275055a0aa1c7c9b3841f245233c43968ec7281e410a82ad1151fd248ec1c9887d24d247dca1c8baf2442415438f86b7281e1bcc200944526de485a82acb0711fe511465c8e7120aa375c80986df14fe457c5318d811936385282ac7230d6e0fac82a84fd0c92314462d948c99e31cbca338cf102f6079483a4e159e8a3de470a512b8e3e0e34895916f246137d634b872926121c8c29c93670e3e39549788fcd0e0a1cbc20f87030e021c1c35b83eb225a4a4c85684df0e5a3dc488a823f057a51bc5fb84f71d164edc6fa8c731fda34547c99373251217442e48d5f22f646f46d3848728ce452a6fac723069a37d474a4d158e3e0e546bd8d151ac951be39187290a7239548569115072a181c26f841f0d6e42347f4923b253651bc8418e810be23c048518f4b26b139de949872d09ee3a2c3248f730502439c7608ef7a2fa3bda978c7230d6e1c9c36f85f30a024bc282acc731fda4152678c6b718ea0d2c7168cf09f9b3f3498486190c421ca438f8e550e0a107c38187010e4614e435b90ad09be42346f3923b1f1e0e3c7b88607222a51bc94b90831d023c042f8935906aa428c6394fcd9f9a2bc450887290e0e26249b389110e3e39444ad90b3194e223ca0c9409287e49cc8c093090c322c1c34f87051cd644b45508e7710fa4cbc92c91d51f861b7c3198a7714c62c64a2d8d831e6e3de47ab8d571eb23284900915f202639c4a3f8cfe9f872844a0087290afa1c7c1c98af10e0e2624728895b2166329c8c08619160e1a7c72a841f0e061c0438287230a721adc1f5912d15423c6c6ed8fc30e461adc1f584fd21263a342f08c509f8731cc834834d1f864e9c5138a63099e4144a2d8e1d1632521431a85f125d139de7e68af1111e4c24310869f0d2a1c7c728895b0e521c1c4c49367083e1c0c38087050e460fac8969157069648a473892351ced3c6e38f847509720dec78d53118e461adc2809310a46b50244c491d5128a3f92914c45924520d4c91a4e779542284439487230a721adc8b08a63111e5064a04943f24e6516c4ad90b3194e4604a488f370e32425c43e8a110e521c8c29c86b722c2298c4889419281250fc939945b0c322c1c4ad871f1cd62a8447f8e7725ba115ca3692af22be48046f28f571aae3d646508b19290a18d42f892f69f9b1ca4984870526ce1c7c72a86190c6e29dc31c914514221c1c4c489111ca2256c8598ca7111e5064a04943f24e6460458386210d3e39ac8968aa11f9a15f443e932f24b2475495c87230d6e336a95cca6328b6360c7ed946d255e29fc97f8d81268a39c4a3f92b89f9b1ca498487230e0a4d9c38f861914ee18e48a28a110e0e26244888e5112b642cc653888f28325024a1f927323022c1c310869f083e39ac8968aa122ae4bdc2f985e510fa298c7e6932f144e39c492c931723aa516c828901325fe360453f8d9b128a35da7edc707131247dc4a28d7699b73f0c98850a38e4613f4303841f0a721adc9d890a30dd23a546af917b19b53b666528ed89f671c7c1fa93b509be0e547d99372a6170d349854fc38e4617cc7e185eb1fb63702988c7230be6347498885f306fa16a2a07c71f071a4a4c200934b0de61c648b7912b00f23e4c91d93e3281d45966e291d49def32649da53018dbe17cc28093009e5f1c6484b888f13123cba601d2930e321c7c379840117f6300c895838d1dee3e4c8b2916f209e)) (q (ReplayFast.packedGroup 6 0x5114a50907315e60a7c9008e931efa075c7078df11aae3d6493290451b0229fc7f9926110fa4b72a50c5010d6e388c7fd8efc981330248204f0d8d62511439684011e1a485c32591a6a8cf1cbc11a831d28ce42ba673ca6128b6414453087272026339ca508dcc9ff71c6c1a684591ff64c2a92ac719163249543258035017a33226ead283253d4c2e985871aa1571c6c738944f0d06469a994d32924c55046397823f28214746447940912224cbc8e890ab24b14c2638d9309225a1c8c394936707d61adc29c87070e0a1c04381841f0e5e375422a90391dbe359c38c90ad17ca3b7c39487050e5e4d9c6ea8723083e40e489687071ace1c64835872d06062c1c4468111142226244889275194e50b47ae9309209a402c5fe87030e020fac55093dd25ae3e8c9d48af1248e1c945138a63174a1c8c397906b0e5a0c0c7d183eb25ae491c53193dd144e1c945788b0714222624488887d24ea329c679904d1cd6469c34488ff1e3a47bc7a99341099e49cca009051216e3edc8c08e1c974b257467b9273230229dc5d291d5128a3f925d2d1e717492f963938f8f0dbe14045f28de70c9215ac61b868918861a0c90a8c631b5a44446428453076a4aa276fd3671baa115439487050e5e107c38187010e4614e498486b707d61c7c1fa91a71caa3b7c347872d1d5a1c949b38dd508aa4c2438f8edf0e521c1438393b325ee28444c489110e4621f493a8ca719e650b4a1f927323022c1c4ad841f207241348058bfd0e5e1c0c38085390d6e0fac735912d15424dd45d88a2723ce4c8c9b38aa1225a4c241f587290e0a107c38389891baa402c391887d285a256c4888cf3287e49cc22a871f1dbe1cb45838a1124ea329c8c092f70d6e1cbc81c93b326ea289c8f38539176245548d386830d120fd48268c810e061c0473590c90c7a18ec7d98a770e324cbc92c91d520a2351c25b900b0e5e28443918f931fde380426a894526a63edc93492b728d247dc809924124ba4bfa6a3ce871a8e3c749288d2b194a17c47c68ef1014a41ba991caf1248e298c53b932308aa1c7c76f93b3234e1a0c72a841f0e5214e435b84df1d964b4c848848723154c8e997925923aa2e92756c7271f1e1b7c2f98be51d5a32bc991932d242a3dcc6318dad1ac213548aa8ebf22fa16bc78b4ba5a0a242dc70d9221174a3cdc9af8e80a6eb4d9c22a8edf0e5a0fd4640841f225a1a5c11f911b1b7e38bc9ba87191a7e34a408082a5287a494468392b1194a4cea97bd367234e0fd422a841f0e061c0439185390d2a18d43198d611b7e36b438c85f125ee35cc7788475194a317c88c907d183e308c8414dd59baa1c928b2c98922c9375639487230a724c2435b8dd50e464c2435b87290e0a42cc89692f1197e511453b87230e5244b4984870525e20fac397811126ce2f3c39692d7248e298c5788a27160e1c1c4c48e6b14222a844888e71128a23fc79093d1194e50b47a7903f28ae49cc77d934a9bab1c9c36f85f30a0215ac6ea534b9d024604a488f36997f1ca4382872f02224d9c20f87030e021c1c35b83eb225a43cc9ee872d197e4d2c38c807902aa4e3c6b390031e6634a49f0917b22f2485c08082a521a6115c22d8d0722ce40947d08d751ab24d547138603263215148048ef5184a47aa9a5c3eb0d6e4d9c39490f3225a1c14397811127ba1cb465f92170e52181c89687050e5e04449ee872d26ce43cc34b841f0e061c0438386b707164d2c5fa83fd1ade4efc336866f1f4235d46ac90711dea34b42bf85e91ad6385c03c938f1ace4f8c9aa91790a8a501a9a5c38b0e52181c856872f02224f74396934b083e42347e6911518de17c469685d1185a357c94a917b1acd3f3639490ad222a4a6a978c7230a723e9c30c86230e5a335497850b38e521c14383898926ce107c38187010e4614e498486b707d639ac8968a111542244438f895b1ca239548598ca71f9a4bc482a8bcf17624ea45838f71144e51bc578924714c6405c5fd947f069a11647b393a710fa4d4ca168cf3287e49cc8f392c529223cdc87887230d6e0fac27b8db718d24a92878cecb265e49648ea90511fe629dc87850178e463f3498483eb28de491c5318af126ce1ca429c90551762107c51387050e3e39549788bcf1ee22c1c9d48a110e0e26244888e5112b642cc65387030e0239ac8968aa11ce2405c738872326120fac9238a6315e24d9c20f8a270e522f3c58393a90a722ec438f8a110e0e26244888e5112b642cc65387050d6e39ac8968aa117ee2fcc2bc84f71d164edca16887d22963a946348c731fda4ffca1f92732302432c38f838d1ee6455439687050e5e107c38187010e4614e435b84df0c0e41c49668c99088a10ec7608e7d078a45ec87d82910bca344c76c8e96a59b1c7c26f838d276a35ec2d6848b1dfd432e997925923aa414477d94911e6e29dc86550179d96223ca049419287e49cc8c0887d265e49648ea8efb29223cdc53b8e81a0a23bec8654ecb8e3e1adc39490ad09be181c1ca908d222a3fa491d8ecb21063a042f88f01202e4d6422292cca197404c865546fa6121c8c35b944526124d9c3949055179e1c1439185390e3e39549788a77228a3f345138f71160e28443838989122239444ad90b3194e1c0c3808e6b225a2a84738946f0e524c24391853926ce1c7c72a92f11ce2) (ReplayFast.packedGroup 6 0x4c24a1f8a1327021c947298a271ece26249b38e6b0e5e0c74751872d11fe33d49ed89111e9e1cac394887d19e6498c93991e7258a524479b8b070dbe0fac3568e251caa1c043818e51128a515c8288ff3257a457c9008f7d14ee29fc6c092c1208a3e147ad8f451aae49e47ac91f724ca2c5c58c904d1dd60a4487d901b1e7e223c93791411c624b2a751c7270e561b7c1f586ad1c4a4d9c72a87290e021c0c20f856b08024e2436086191ac213fc751866f0cda348471c8d25252e37641bf8c08a7974d9c73593cb1f621cbc9b393090e4a067436082af083e50fc50993811ca6289c7b38e511cd61ca43938e4f14c20c744c48aa1122225147908a77283e4c5c38c888f212e01e4a04903f11fe49cc7a791e728ae4b1482890131fe6457c64d8a7f1b0246146ae8ce51c8a23fc84b898926ce244443e92de9c8b49e47a28f8522b237c4a058d5707d61ab47ac887d24ca48444ad8f5f0606399c6b38fb51e52423c0a3825b1d3639128c2c7271c9e2a8453b93091ca62984a1f8a13144e4d9c7358729083e1cbc360941f111e50244a28989122223fc7a7945720a23fcc53f8d811e4240fc93991e7258a404c8af93811ece4c5c64d871908021bcc18e8b05230a49ec4ad8f7d1ace05548478dfd1be2355c7ac9265208a2bcc1f586ad1e0644949d253cb91fe33d49ed89450e5a35745838aa126121c9453b87271c9e394c5308a27287e284c4c4936712221cbc18e88ff1e9e4ffc931927323ce4b14809915f27023d9c98b8c9b1ef2067415793ef1ca2515c8288ff314fe360493d92c11be23e146ab8f451eb249e493291f7208a35dc579895b02223d7c181912910fa3ca480d92df04b6223498a8e3d217e399c9e5511b89be446c6764f498e32223c84b8f48a797074c8144fb18e5e4d9c9848725287e284c9c08e53144e3d9c7288e6b0e4e393c530831d13122a8448881111f62256c4a28719111e425c9f8940922ca29dc9e5945b20a24c5c8098ff322be326c53f8d81230a357447f8ce51e9e35dc8fb92791e8a3e148ac8df11aae21f47328f58a30b29dc72893671cd61c9c7278a61287e1cbc18e898915422444582927b1efa23fc7a78d7723ee49e47a28f8528163dbc8a29184a83f1bcc2b584df0c0e4beca0f53b98e560fac35693b90c324d9c20f831d26121ca49268ce11c5a1c6403c930ca49b493492b910ca87f1ca429c871b287e1c9c9b390ab28221c94879872b0e5a18649d08cbea1e743cc39450ab8e5e4c24a1f872719564d9c7358a63063a2624550872912221c7c4ad8e510e4a394c85593090e4a067438f943f0e4e1cbc18e8729055e0604a33841f23e61cb420086c128961ac49b28c030c32503c3798f0b242d300e396871f063a08d498482af083e1b049b286b108021c9c1788ec90de6300c839922d1e1942ae3958af10d6e107c72a870121561cac35b872f0e5218649e3871f1c461adc18e940f242d42ae3968b072766444c47f9445128a33d4790940d27b63d3c99391f727e6515c939940323064b1438190ab1eda3cdc53b901322be48047be8eb7215a445434f8697288642bc08080ff21a6341c63b936b2066455a857c7290e56395485691150e064c24889831d047e1c0420f819d195642bc0d591bd072a1ca4303936709be42b4381872b0e02395420f86b7261206748868cbd1b8e0ea4846844d1cfa4edc27b845b20d231a483851bd9c5a46749b991bd27624a2422d84572745510e39791130432510c869943d00a6324c0518f00a8871cbc889823f033a0c74857924d05620aac7168d7d1a864dcc17f82fb288637849444eb790fa107c7298e6b0e4e08645318719111e425c6718ff314fe519401581d7017a00d49a18eb708ba45eaa31ce2d287a4932a25c7270e5e0bc40c08235055e086418e810101fe341ca2594631b2e3b948b18bd322fa4702a32d25328c950fe38d943f0e560fac36f85010d6e1a7c6e9543f8e364d9c394943f21e61a7c34986a30d2e1c94651872f063a08d4088856b0be64c248568607255251141d48e0b0e5a0c0c15e8d891c6e48dc6028455208236fc2a48c9907de47a4874908c9c17382c9fb4ca38e5e0c7411a87290ad64c2415785f30e3201e48018d67020203fc38d908f254e328c9fd8693288a353c77e8d1f22024f22a1fc7290ad64c24392819d0e3e0abc39485f326ce50fc93784df252646fc39694670d2e1a8c349869f0e36511488d946b1fd150fe9848725033a1c7c39782af063a1c64447871b083e1a5c349869f14ee50fca33872d1d8e1bcc7b98f9b20e550fe727898926ce2444a0c9409287e49cc4ad872f063a1c7c7289165144e4b649848e5327e24fcc8c18f6b0e3639ac84b8aa114c2517c809915f19363a4c6ae88ff10fa4b749308ff314fe36046728e0f1c9e289c9b3891128325024a1f927314c2517c80992d92612394c9f893f323063dac550915f1936357484b895b0e3e23fc735887d25ba49847f98a7f1b02339420f87290be652845798a271ca6256c38f887d25ba49847f98a7f1b023deca058f851e8a251470c4e0f960e49ec9608f851e8a251470c4e939c9e289c4c4936712225064a04943f24e6256c397831d0e3e39448b28a6128be404c96c93091ca64fc49f991831ed62a848af8c9b033a1c6c20f8e6b212e1ca42f9872d160a3b1c3798f7311fe)))) (q (q (q (ReplayFast.packedGroup 6 0x4f2c38f831d022235f439290bf111a5064a0490d124e6284c39494110e5a33043958a2723ce45f430c8f0b1b9e2bc49c091811ca629dc582895d195639ac550894511fe4b1ca23905128d24884a098f3722be3de49008df11aae3d649329045284a1cac30c86ad0d82107c38c87030c0e15ac38086df208e36348f291faa84b298c7f98a7f284944fe394856b227e4a5a660c19d0e5e0c740888d7d05fa0864157818119824ef48fa9315254e074c07f93bb220d42fe0ce811104320c7403c8f3302aa42fc7da900327c6051ca0e842b21a605dc7558ea9194a437a949c72f26124f2c65593671cd650fc5099381063a2624550872912223944949872d160e4ecca08895b128a3c8499392732302107c3928e53222623fc67a93db1fca4754a0094670e562bc43568a2720a251a49108f3714ee4bb48af92011efa375c26f86071f660e547a1872926ce2a844c4872f063a50fc9e5929327661cb4a08895b26121c9472994670e562bc43568a77160e24444a28f21264e49cc5098e5111fe33d49ed8fe523aa5004513905128d24bb48af9201270246049108f371efa375c3038e55083e32ac2b586df1c4a510a7a1ca631fe629fc7a19367083e1cbc9848cab063a2a84a3190d917f62ffc22c8c15208245ec9f18ca5221d436647f8cf527b63f948ea90511ca63fcc53f90d9281a47da7a1c88d25f24b1c7a190d89baf284c728894511fe33d49ed8fe523aa289c8288e6b12221c644479097258e35dc8fb92791bae29fc9a292c110fa3d1a95fc02b03ae4afaa21d26f211a510c7155467833a0abca3351e59c5e4f8a949c72f26124f2c18e9293022247946be872b0242048c8838725020203fc0ce8d071efe434c0bb93cca52739449b38e6b261250fc50993810e5e0c744c48aa11222256c9498719111e425ca0c9165128a4c9c939918128021c947298bb50e562bc46e7944b176a1cac6e78af1261250fc3928e5326ce3944949888f0e5e0c744ad871922ca284c4c4891128324c9c9399401270246044a290971cd62a84727887d281a23fc8fb8f2f19c6489c9368e49255e3cdc8af90fd144e3e0c6c08f7b1be2355c7ac92651f1229dc7a3544b94c6516c51390511fe648849578f3722be43f447f92c71aee47dc93c92c31ef637c46ab8f5924ca3e2453b887d1e8d2ed6984943f27961c940ce86c1083e4a4c38c807908020864397831d055e06041788cc1277a47d45da94671e72512c9e593671ca24a4c447872f063a256c38c807922ca50fc50989891cd62514488872511fe4b1c6bb91f728725064993927328024c249c09181244e48840ce82af28ce2c1410c81811e7247d49de8e53083e425c5508e4f144e49e493692af22be326c8a98d7914ee07940f38a7f21a636048ce927b10fa43747be8f472815512ea2582a70582454c6a1919d1a0a43748d9515385e20604157819d022e04647168d0722a64f340e081c3037e46cc938813525594f2e38d93090e4a394c3938e4f14c250fc50993810e5e0c744c48aa126ce244473593cb12ba33dc3958af126261cb458388ff19ea3d3c43e93db288e496467990d1289a4604a2d94911e6e2f5438c888d144e41447f992bd22be48047be8a7714fe360482292c11eb63e146ab8f451eb249e46ea926497ab1ca435687270dbe107c984831d0e5a1c7c18183eb022206742b5807902aa42fc5ea900327c645ec14e918b1d3630548848d1d232634e41bf8f0120d23e44706531399ee1cac39386df15e24d9c9e5895d0e3e39ac98487251ca6393c530943f14264e04397831d13122a8448893892626373c27f8a77144e3d9c98b8f3711fe33d47a793db288e496467990d120a251347f98ce714fe457c6c090fd1ef637c46ab8f5924ca41147c48b051f0a3d1493c93ef271625149c890daa7df26248fb89451aed33de39793cb0e3e04444ae93671cd64c243928e53033a1c9c7278a61287e284c9c0831d13122a8448882af14ee33dc984943f0e4a4f2c38f8a770e5e044418e8f5f033a0abc9f7895d26ce39ac72987271c9e2984509938113122a84394891111fe33d47a793db288e49649ff90d1289a516c75191812922404c6ae830322be326c6888f29144e41447f98a7f1b0233948ac927d18ba482c9c58e3d249617047d68f911b55456651393671cd6244439388ff1e9e1cbc18e89451aee357453b9309055e0444729819d0e5215ac7278a61287e284c4c48aa123ee49e47a28f8522b237c4a058d570c32096c7ac93151c7a499443e81d3242242fc7339028a4231c64446923920d64844a418bd699ef1cb45838d5d060623fc794894519ea3d3c6bb93db288e496467b944d2302516c98b901322be326c7bc8a2720a23fcc53f8d8124f637c49608d571f0a3d647a2926524f241148fb8af324fa096c71e4ea3a87e284c9b38e6b27962624984872f0e4e1c9418e88ff19ea4f6c4888f4f288e29849ff90d112ba4964a26945b033a1b0453b82af27de394c727938115422c145138f67262e41447f992bd14fe457c64d8d8124f63df475191450dbe18646f8921d1aae3d649328f6f1f0a3d1493c904d128a35da826d1f712e225cc9c584c717fe2f5a751d36712221c9c7a78e4f14c250fc397831d13122a84579940b208a3e147ad8f451aae49e47ac9265128a50aa9e5d3cb15e22a8453087271c9e) (ReplayFast.packedGroup 6 0x26249848aa10e524d9c8968725144e394c9f88f5d285a33cca0290d11ece49cc98b945f1e6e404c8af94971b0229fc7f9905114264aa485683a9247e1cb45838d5d17354fc698487251ca6289c9b3943f0e4e2984a0f8a77225a39ac7278af312ba262455089110e32223c84b93f1281250644a288ff1b8a50148688f4f289a3d9ca2f931720263cdc8af94971b0229fc7f9926110fa4b7aa2ec95d122223fc6e292c728b9507ea0f871a97372a843948f6728be360c8098b9a99d32c143968af30e562a843948a7f19d2457c6f49496a83f1c9ca1f872f0e52507c38c926f1c962f3c36f83eb0d5a4a343968bef0ad6455c6f3913509f238945d88f730c9208c48aa828126ba3afc77b8eba9c974d9ca0f888d28121ca4393871926121c94a1f8e6b14c22a84488872b15e6392c727887d144e4fcc97d912d0e5e44a418182310222506472989891ebe3ca44a282ed207e4f649398f671aae515c64a8fab20360b149e74d57960e3574a2f94911e6e3de47ab8d571eb23284900915f14ee404a97dc6070ad6137c20f86c10de64bec8a693831bdd4fce39691892299392e8969367283e256c44694091ca2262472591d5128a3f92725d3670e5250fc393941f0e32289c727872b1c961cb46ae8b0713122234a0c932724e64fc4a0493f315e62984550918328be524479b8bb89c9749bc26f8701083e1b04200908b1c9646c43818d17229a36fc8b68d6d195e418c7318def1fda0dfc8e783891dfe1b9c838541f8e5e1ca4a0f9269225a055408887270dbe15ac38180790e02107c6b393e322f6449422d845720d213fc8ff86e926f149a6896941f0d5a0fac72a87270dbe1ca42b58079083e49a426f926f0c0e0e54846898926ce50fc393926919e64c9c939942d1eba4fcc394895b283e2f3c583872d1c9e4c243928e531ca229843978aa1228a08c453b8a27248a4c5c96287290e4e49bc35683eb1caa1b7c2b587030e02107c90a90ad270e17047318de72236455473b52c59426479c962901325fe360453f8ff320a247544a28fe4a11b389494d908d2136455c7c88ca5180e4d6476a94a91e0149a64ad898926ce29dca1f8729283e2f3c583909726121c947298e51144e49a48ea887d23a149a64c49367111e5064993927328124fc49f9895b0e4e393c530943f1542460c98b912723ee2514934541fa25a507a95fc0bd257d507ea0f81550e5e0444579872b0e4e393c03c93671cd62984a1f898915421ca448893e311fe251467a8f4f1e424f6c93193e528ae49cc8c18f1d0e4e1ca49b38e2910fa1c949b3943f11fe33d49ed93e5131239ac48887271e9e2514790926324e6515c8c18af31c9e425c9848e5314c22a8444792df28064b14a488f3724bd3c763968b071aba3c74509945b29223cdc7bc8f571aae3d64650920122be29dc8094f1d883e1c9c35885f31ff63c7471b4e298d82107c26f92fb20d638a468b83b72595438622e90e122d6395a92fca772026497a8a6c6c1083e49bc8d8914ca83f44b4984941f160e373c53b895b0e4a394c728943f13124d9c7ae942d19e64fcc9939273279647544a28fe4a7971cac6ae8af30e4e393c7288a6113122a848c193171e6e3de47ab8d571eb23284900915f20264b14a0191f7128a49a2a0fc95b212e4d9c20f8e510e4e262439486c1283e4f2c8ea887d23a14f2e4c493670e5250fc39393cb27fe4c9c93993e50d82107ca0f8a7712b62bcc72793090e4a394c7288a611542460c98b8f371bbe47dc447909710fa2514a0b4dcfa6ce1ca4393872d0d82107ca0f895b212e39444c48dcf23aa21f48e84dcf93124d9c394943f0e4e1cb49e593ff264e49cc9f286c1083e507c4478a7712b62bcc727909726121c947298e5114c22a848c193171e6e377c8fb887d128a505a6efca770e4e393c5308aa128064b14809915f292e360453f8ff3144e49829e5ce6b12224f1447f8cf49bd348046c08f7d15162a3489d8f570bbe37a46d84b9b9e6e2e6a9c0cfa704622ec4395543f93121cbc9848aa126ce244418e943f14264e049e58fa7046a0924125823f0e562bc46ef872d160a373c9dc8219249a1c7c4ae8111286a1c6c47f8719111a39ac655940928324b1c6e290d1288e51348c082a105460a6c7dd86ad20d6467474d8945182a2f7c7538ed11aee3eb49c48e990dbe19c4531938b14ee2fe4a2d91f70e4a39c479b901328da075c7bc915f14fe4804a32524da7721cbc9e5943f26121c9438d829b054608fc39693670d82100410c82490496377c11a872b063a107c356924d1bba38b46838c931b4e441c6a091791c5e047c7238f3922fa3eb4a109388a86b0c74a1a9146a7731cbc9e5823f0e5a09241258ddf046a1cac7d3831d0e521c9c36f93b90e3e044438d83eb0e4a107c151829b0d5a4e248ce8c1523f63a6c7d6837f1c8215ac68653b98e361c9c39793cb047e1cb412482350e4a1b0415193b8a7971c6c9e59309287e284c9c0872f063a2624550872926ce24447358cab25261c7c4ae8111282235f43968b0514ee45f43928e53217e1c64446860720d65024a0c90d124e64604660872b15e2373c35686191e164b3c51391e7284a397c47f92c7288e4144a34922128263cdc8af8f79240237c46ab8f5924ca411489f8a631fe64b0c93c887d253d50964c4929326ce2444984872f287e)) (q (ReplayFast.packedGroup 6 0x1ca46b38e87221e029c0568ca500523c0464990991d4234e47cc911524ce4dcc6f392c32769468684787290c0e39542b591a1224a166463993fd25354b0e21d91da9fe73fcc9615409a25a1c649b3888f28124f944889419212e29dca1f8bfd0e522f3c58386ad07d6107c735898926122a8443e932f24c649cc3928e5311fe4d048c18a2725b2500c847917b22f2462c60a89451ce24b7c7b59261224e51a4a098a6326564494860906925fe4edc6c0834b1f0d500e4c4888f10fa4d9c4888719212e39ac984941f287e2ff43948bcf27661cbc3968725280623fc9a0940928324cbc93192731542394472993e52306289c96c8a77160e1ab41f5841f0432359c9ad8e872686256c8e3815f029e4b7493094692442504c8af8c9b25fe3de47ab8db11eb232849008af105e208c482f8e891e520bec9af90bb04324d6c9a18c45214a07c46528f011d420304870535f94c63fcc9af92c31ff649e29afccd512b62624447887d0e32425c10c935f14fe3fcc4a28ce2a8074c24397941f287e4d9c5fe8729179e1cb439291131ca62624735888f28122444a0c887d265e498c939871927ca425c53b93b3160e394410c8aa102224484716895b128a23fc8c180291f024b746718133280651a4910941326b64d0c8e392ff144e33ec9368a7f26894d7e9ad9343238e4d7c6da4bfd8e364c243928e5326ce2ff493f8a630e562bcc72889890e5224447358a77144e23fc67a93db27fe496c8c4908b160e4b1c8969367283e1ca4a1f8bfd26121cac93f908b27662c1c3979189046223fc67a93db27fe289c53b87251ca6298c728898919aa4f944ad932724e6414c8ea89451fc94b1e44692c724c649cc65b92450e5e4d9c4c4943f283e23fc67a93db1aba08c448892c71cd64ffc931927324b632dc896841f1cd61cbc5508cd512b63ecc92c91d51c362e6c5098fff1ce1414e7b3872b1aba107c579872f15422e6c70d90531ffe284a845c41f09be1b0420086f321164a848355189883e137c39691890d821004379908b20d741ac68b91b1247644549d893ae97fb1c6c9b3888f0e3201e484b927f14c6507c984943f131224447358a770e4a23fc5fe872b0e5e4d9c984943f283e49fc531888f0e4a289c4c489112812496c735941911fe4b1c9319273196e49146b08b0504623944a2f91d524b2256c8968cd4a8bf4d9c984943f283e49fc5318719111e1ca43928a2713122444a04925b1cd6506447f92c724c649cc65b92451ac22c147298a7700f22bcc7288aa128be360c79b90a923ee44b4a3e4bfd97fa21f49a04bfd8e561cbc3968d5d160e2444447940924b639aca0c88ff258e498c9398cb7248a289c729871915e63944550872928be2e6c6c190531e6e2ff4854937723ee44a443e895b1e9151f6395872f046233544ad89451aed42a63958d5d144e107c579872f24c23fcca098a7f22be42a46c0934520a63ffc93c4d618e521eb420f86c1080235844c489112812496c735941911fe4b1c9319273196e394c8968e6b04322624a3e894528ad51f63608a770e521c0c579872b0e5e2a84a2f8d831e6e51f450986b123fa511438091d90de62c648e18d950c9615fc3d99194a3b32e6c73891d9269d414e3958231083e414c738935f1d9200ac05e8dcb25ca331293fcaf30e564c24a0f943f13121cbc394936712221c6c47f8e6b19ea4f149ff925b1e9e498c9398cb724fe4fcc97d8d5d04622c1c3928a27248a394c8968a770e52393c38d8e6b1ca22a8466a895b24b2475496c8f6b1e6e3de47ab8db11eb23284900894522be35dc80991f724c251a293fc98926ce244447f8cf50e3639ac9e2925b27fe50fc7a7926324e632dc727941f0e5e1cac9848af31ca22a843948719111e425c89687251ca649fc3968b071aba08c466a8a7712b637148ea9183144e4b647b58f371ef23d5c6d88f59194248048af901328d2498443e92dca4ff2bcc550898926ce244447f8cf50e3639ac9e2925b27fe50fc7a7926324e632dc728888f0e561cbc38c912d0e521eb439293091ca649fc118941f19aa256c6e291d5230629dc7278a2725b23dac79b909710fa4b7493094692026457ca4b8d8114fe49b44a28e18a4ff1c6c379888f0e322624735891111fe33d49e293ff1e9e498c93987290ad6393c43e8989122223fc67a871b1cd64f1492d8cb7248a289c53b841f0d8210046b0909715e62a849a092d91ed63cdc93f894525bd49fe5138b0514ee1b04394871b0e022bcc550926128d2404c674915f24da480493c8f7d0d6247f47ab9445238649faa0fc98926ce507c9f8942d12221c6c47f8e6b1e9e511a9f8d3f1283e25745308727287e26249848aa10e524d9c4888e4f0e3623fc7358bcf19ea3d3c9e28b0724b24ffc8689405289a460ca1d8725144e394ca2f949114ee404c8af8c9b24f61ca438d86ad0e4e1c0420f856b0dbe4c3c90a8f8f0e0616fc97e93a91a5549ee50990511fe629fc6c0927b225a3df497f8f57267a331c6d8543b931223fc67a941f26ce244438d8e6b278a50149ff90d1287e1c9c7a7895d24b251348c1872927e221f45e78b071c9e29849848aa10e32223c84b943b0e4a289c729945f292244b453b91269f1f3e3c8568de6a7e31c6ca0f898926ce244473593f1285a511c47f8f4ea7e329dc3938e4f15e61caca0f8a61287e) (ReplayFast.packedGroup 5 0x3e9c8ae937d1afa3d7ca0e916b04463b8c0f58a63144e4f926e2c88d1b8a51745138ba71c364b848778a630ad648e2856c6c10e3642b486491fd1b724f842be92f2a35b1cbc5fe871f02221caca0f912d25ae2c141788a770e5250fc3d693090e4a394c4c49367122223fc67a871b1cd64f149ff90d124e650145798aa10e32223c8d6807902aa3ccc801945d23062f745fe895d26ce2444984943f283e1c7c47f888f0e3639ac8968719131233d49e2940527fe4344939945d23061cbc6b3815500f2425c39291ad02221cac96b8b0505e229dc39487ad1ca61b0420f8af315421ac486491fd207251149a893e11ce215fc92a8a2725b23dac79b8f791eae36c47ac8ca12402457c809946924c221f494f4bdd94262f8c6c28fa722ba4f842bf9255144e386a5f1c72b05e2060410c8be317ba2f2469d4be38e560bc45f1910b1d1d479e5098a2723ce2c14579872b15421ca47f291d525c2414470d8a6328d233a47a7926d285649e29f2cba725c150269238a6297fb1c6c89693670e5250fc5fe940909be4f94513888d26121cbca0f8bcf0e5a1c94729891110fa49d4679942d0c0e0e5453b8703160e1ab41f5841f1cd639444c48aa111fe4be47a7932924e632dc92291a72226423c8c589452342515c531931723ee449c088948aa2274d9ca1f8bfd0e521c0c397941f179e4ecca0493090e4a1cb488993e509be1ab430383eb083e0e5497c91a71312244443e927519e62234a1688ff1e9e4ca49398cb717de49145138e5314ee2c1c7358e5124de39543948bef222a181c1ca84df26123e4c0888e2d1fde00a47c68d0924ce4edc6f38c732332476c6bd84451cf949be9378a63262e25148fbd275196e3d3c3978aa128ae449c8fb92df1aee4a0c4ad8b9b25ae2bc28d3ca8b151a39c42e585d3234e1a0c695918aa4df395488a8607072a1cbc36f926f22ae389411892d726e63ecc80253e5a25a289c9848729287e507c5fe9367179e4ecca0487251ca62444679942d14ee2c1c39686ad07d6107c7358e5113121cbc55093e51ece23fc7a7926324e6443c4c493671cd650b44888cf326121cbca0f943f17fa1ca45e7872d27660864a04872511fe3d3c9319273144e394c9f28f67222629dc58386ad083e39547288aa11f26044408b8119224238b44ad8d3b128a4b6463a80291f0200eca069115026647dc9ad93431f1a342493091c7015242c4a34922128264a346f3915725fe476c8aa8e911ee644d47cf8a6324f23fca887d10f211e30548c589451ce2515c96c8f6b2342298c89391f71aee256c66a92d720063ccc7d38bdd15e2476c5cd91552405443e72a93090432))) (q (q (ReplayFast.packedGroup 4 0x2e6a70dca1314ee386c58b8b1924a609a487d903118fa4be47598c71178e3e2a929c719162e494c860914104ce00ac0eb838b1a1639f469d8c9e9e674c24a1f93670e521cbca0f8bfd0e3e2f3c9d9912d0e5a335438d8303022246b47d186ad0e4a394c4c488ff19ea244473593c5280a289c7b393ff21a249cc3d6938122aa0fac12292d715e23eec3818701160e257455081551e66359c9f18d3b22f6251460a845d28aa3f9490192bf1c9a29dc8ea8e1b173650245094bcfa35a50fc3948bcf0e3546b63978bfd0e3e0444a0f872b235a1cb489692d6a35b26245fe936712224c24a1f941f0e3e23fc67a871b1cd64f149ff90d124e65014397872b0222257439487251ca644b438087030f5a4b5c53b91ad215a284c8c08dc5175644ec90589451426244467a8e6b278a2bcc5508fe523aa50047b58f3723cd37164c48bfd26ce2444984943f283e1c7c47f8cf50e3639ac9e293ff21a249cca0287290e5e0444395912d0e021c0c3d691ad215a284c8c092d7160a29dc3928e5315e625745508dc513122ff49b38911261250fca0f871f11fe33d438d8e6b278a4ffc8689273280a1ca439781110e5644b438087030f5a0bc48d690ad1426460496b8b0514ee1c947298af312ba086455080791e66359c8018fb5028e2f8c4a28d851fca) (ReplayFast.packedGroup 3 0x298c53b9126a4f349e493692af22be48047be8f571b623d646509141245e43029d9d36713122ff439493090e5e507c38f8bcf276644b43968cd51e662234a2e87190c0e46b4a1f871b0606044435687251ca623fc67a89111cd64f14a028a271ece4ffc86892730f5a4e048aa83eb048a4b5c5788fbb0e061c04583821915423a1c7178e1b26ce507c5e793b30e5e2ff438f8111225a3a1c717943f0e524c243968cd50e360c0c8d68fa30d5a289c4c4891111fe33d473593c527fe43449398f33111a517438c86070e4a394ca0287ad270245541f58fbb2752091496b8af10e061c0458392472616513c531925314ee)) (q (ReplayFast.packedGroup 2 0x4c24550872926ce24444c4943f283e2ff438f895d022246b45e7872d160e0c0c89687010e061eb496b8cd51f763e8c578871b11fe39ac1f586ad270233d49e293ff21a250143928a2724e6394c7b38f330e322234303945d25b24ecc847917b182a2514a2a843f0882436c930946924423cdc93c83eb248e) (ReplayFast.packedGroup 0 0x1c7438b872926121c1c3905309a6121c143945309a6121c1c39453098e5e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080000804000000080001000000000000000044000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080000804000000080001000000000000000044000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080000804000000080001000000000000000044000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 86, 90, 156, 175, 206, 215, 235, 251] 0x800080000804000000080001000000000000000044000000010100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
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
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j9.mp hpred)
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
