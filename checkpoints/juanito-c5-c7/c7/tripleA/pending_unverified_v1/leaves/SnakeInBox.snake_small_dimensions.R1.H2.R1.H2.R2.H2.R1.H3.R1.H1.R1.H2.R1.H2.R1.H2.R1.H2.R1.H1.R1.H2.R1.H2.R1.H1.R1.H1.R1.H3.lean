import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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

def mult (z : Nat) := (adjacent 6 z).toNat + (adjacent 40 z).toNat + (adjacent 48 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 0

set_option maxHeartbeats 5000000 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 40) +
      (l.filter w.contains).countP (adjacent 48) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 40 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 48 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance


set_option maxHeartbeats 5000000 in
set_option maxRecDepth 4096 in
theorem geometry {p : Path} {w d} (h : Sheet p 7 w d)
    (sub : [6,40,48] ⊆ d) (b : Bool) : PoolCut w b ∧ ∀ x ∈ [6,40,48], 2 ≤ w.countP (adjacent x) := by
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
  have bound (x : Nat) (hx : x ∈ [6,40,48]) :
      ((columns true).filter w.contains).countP (adjacent x) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (h.degree x (sub hx))
  have h0 := bound 6 (by decide)
  have h1 := bound 40 (by decide)
  have h2 := bound 48 (by decide)
  have h0' := subsetCount (columns true) w (adjacent 6) (by decide)
  have h1' := subsetCount (columns true) w (adjacent 40) (by decide)
  have h2' := subsetCount (columns true) w (adjacent 48) (by decide)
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
def ports : List Nat := [6,40,48]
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


namespace TripleALeaf
open Wedge CertH7 Q7.OrbitH7 Replay
def leaf (v : Nat) : Replay.Store := .tip (Replay.readBits 16 v)
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xdb5af24a)) (leaf 0x16e29c43827)) (.fork (.fork (leaf 0xea15429815) (leaf 0x13165b4b4)) (leaf 0x2023c4778b1))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x106605262)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xf0dda256)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x157ea854e)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0x11b62f26e)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x16e27c4c897) (leaf 0xc458123c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1288a0)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x143856)) (leaf 0x2023f47d8f5))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x134838)) (leaf 0x1b235c64899)) (.fork (leaf 0x15a2744888d) (leaf 0xb956b2d4)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xfadee25c)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x1528f4)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x13b8c6)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x1ba2744a88d) (leaf 0xd259d244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 12 3 (by decide))⟩,(up h 83 [91, 67, 19] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 36 7 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 24 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 18 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(prev h 47 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(inc h 30 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 126 [125, 128, 122] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xdf5b736c)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x13866927e)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x10a60d418)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021fc3c841) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xf5de4258)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x14d8ea)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x120e3a272)) (leaf 0x1ce39471863)) (.fork (leaf 0x1762744d893) (leaf 0xcbd90240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xeadce252)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1468dc)) (leaf 0x2023fc788e1))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x114e2226a)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1a62cc49883) (leaf 0x11d88a)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1005f925e)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x18ff182b0)) (leaf 0x1b634c2d853))) (.fork (.fork (.fork (leaf 0xba13425845) (leaf 0x12ce52278)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1c23045089d) (leaf 0xd65a5348))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 13 4 (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 38 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 25 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 32 2 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 16 6 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 22 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 46] (by decide)),(inc h 35 5 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(prev h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xdd5b324a)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x1346614c0)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x108609264)) (leaf 0x1e234464891)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xf35df258)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x14b8e6)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11e635468)) (leaf 0x2023846f8dd)) (.fork (leaf 0x1422644b895) (leaf 0xc8589310))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xe7dc8250)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x14968b288)) (leaf 0x1fa3b46e87d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1358ba)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x12223c46889) (leaf 0xbbd70238)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xfcdf225c)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1558fa)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x129e4c496)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1be27c4b88f) (leaf 0xd45a1340))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 37 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 25 2 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 19 2 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 31 4 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 43 6 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 21 7 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 34 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(prev h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x12789e)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x13e6754e8)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x10ce12266)) (leaf 0x1b235c69897)) (.fork (leaf 0x12e23c44887) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xf85e925a)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x14f8ee)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x124641274)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xcf597242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xeddd4254)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x153ea053e)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x117e2826c)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1aa2744c895) (leaf 0x11e80c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x103e00260)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x104a07) (leaf 0x63e)) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x12f65727a)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x15a29451885) (leaf 0xd8daa352))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 20 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 33 2 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 17 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 29 5 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(finish h)⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 36 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(prev h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xdc5b124a)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13365f4bc)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x107607262)) (leaf 0x1c2344668c9)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x2023f4788ed)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xf1ddc3b6)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14a8e4)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11d633270)) (leaf 0x1c237c6b89f)) (.fork (leaf 0x16e25c49817) (leaf 0xc6585308))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xe65c5250)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x146685286)) (leaf 0x1fa3ec7687d))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0x110e1a268)) (leaf 0x1c236464899)) (.fork (leaf 0x15a2344280d) (leaf 0x11c888)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e815) (leaf 0xfbdf025c)) (leaf 0x1131c5)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x17e6f52a6)) (leaf 0x13225c0c817))) (.fork (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x128e4a492)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 37 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(prev h 18 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 49 1 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 31 2 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 42 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 46, 78] (by decide)),(inc h 21 5 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(prev h 34 4 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xe05b9370)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x13ae6e280)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x1338b6)) (leaf 0x1ea354698c5)) (.fork (leaf 0x1021f430841) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xf75e725a)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x14e8ec)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x122e3e272)) (leaf 0x1ce38c51863)) (.fork (leaf 0x1762744d81b) (leaf 0xcd593242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xec5d1254)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xc21742c821) (leaf 0x14785e)) (leaf 0x2023f4788c1))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x13683c)) (leaf 0x1c23746a8cd)) (.fork (leaf 0x13a25449885) (leaf 0xbfd7823a)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0x101dfc260)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x2b9)) (leaf 0x1021f43c875))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12de54278)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x1c62ac528a3) (leaf 0xd7da834e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 13 6 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 20 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 32 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 17 2 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(inc h 23 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(start h 4 (by decide))⟩,(cycle h [58, 60, 62, 64] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 35 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(prev h 11 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xde5b524c)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13f8ce)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x10960b414)) (leaf 0x1aa34c49853)) (.fork (leaf 0x1021fc3e879) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xf45e13c0)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x14c8e8)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11f63746c)) (leaf 0x2023846c8a1)) (.fork (leaf 0x1b22844c895) (leaf 0xc9d8c240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xe8dca252)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x14c69128a)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x113e2026a)) (leaf 0x1be36c6989b)) (.fork (leaf 0x1a626c4a893) (leaf 0xbcd722e2)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xfe5f525e)) (leaf 0x1ce32463887)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x15787e)) (leaf 0x19a32c2684b))) (.fork (.fork (.fork (leaf 0x1961342580b) (leaf 0x13c8c8)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1422744c891) (leaf 0xd55a3344))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 13 2 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(prev h 19 4 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 31 6 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 16 2 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 44 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 28 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(inc h 22 3 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 5, 101] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(prev h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xe35bf24e)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1428d4)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x10de14266)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x19226448889) (leaf 0xb7d68236)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xf95eb3d4)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x173ee02a0)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x125e44274)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x13a26c4a81d) (leaf 0xd0d9a244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x12b8a6)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xda19431845) (leaf 0x156ea6290)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0x1378be)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1aa2744a885) (leaf 0xc2d7e23c)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x105603262)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1c23745089d))) (.fork (.fork (.fork (leaf 0x1a616c29813) (leaf 0x1306594b0)) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1ca2b452885) (leaf 0xd9dac356))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 20 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 36 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(prev h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xdbdb024a)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x13e8cc)) (leaf 0x2023c4748b1))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x106e06262)) (leaf 0x1be33c6388f)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x2023c4708d1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xf15db256)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x15b6af55c)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x11c63126e)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xe5dc4250)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x145683286)) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0x10fe18268)) (leaf 0x1b235464899)) (.fork (leaf 0x19a27446885) (leaf 0xba56d2d8)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xfb5ef25c)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x153876)) (leaf 0x1322540c815))) (.fork (.fork (.fork (leaf 0xca13422805) (leaf 0x128649490)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1ba2744681d) (leaf 0xd2d9e244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 120 [116, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 30 7 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 42 5 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 34 3 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(inc h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xdfdb836e)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x1408d0)) (leaf 0x2023e47a879))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x10ae0e41a)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021f43c861) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x12d8aa)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x1696cb29a)) (leaf 0x5209404805))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x121e3c272)) (leaf 0x1ca38c51863)) (.fork (leaf 0x1762744d88b) (leaf 0x121892))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x12a824)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x15069928c)) (leaf 0x2023f47c8e1))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x11562326a)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x13a2644a893) (leaf 0xbed7623a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1308b0)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x2b5)) (leaf 0x1ce38c33863))) (.fork (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x12d653278)) (leaf 0x1e23b45686d)) (.fork (leaf 0x1c22844e821) (leaf 0xd75a7248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 13 5 (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 124 [122, 128, 60] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 32 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(start h 2 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 35 6 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 11 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x12681c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x134e624c2)) (leaf 0x1141f5))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x108e0a412)) (leaf 0x1ae35469853)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xf3de03be)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x1626bd296)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x11ee3646a)) (leaf 0x2023846f8a1)) (.fork (leaf 0x1422644b819) (leaf 0x120890))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x129822)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x14585a)) (leaf 0x2023fc7d87f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x11361f26a)) (leaf 0x1be36c698cb)) (.fork (leaf 0x340580a012223044010) (leaf 0xbc571238)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x12f8ae)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x1568fc)) (leaf 0x19231c24847))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12a64d498)) (leaf 0x1d638c658ab)) (.fork (leaf 0x1c22844f89d) (leaf 0xd4da2342))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(prev h 37 7 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 25 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 19 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 50 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 31 5 (by decide))⟩,(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [128, 125, 63] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 28 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 34 7 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xe25bd24e)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x13f6774ec)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x10d613266)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x18e23c44887) (leaf 0x11b886)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xf8dea25a)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x1706d95b0)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x124e42482)) (leaf 0x1ea394718a5)) (.fork (leaf 0x1422744d88d) (leaf 0x122894))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xeedd63aa)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1546a1540)) (leaf 0x54028))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x118e2a26c)) (leaf 0x1ba3546689d)) (.fork (leaf 0x1aa2d44c895) (leaf 0xc1d7c23c)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1318b2)) (leaf 0x3943a86d0ce19832c6108a)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1422744c895))) (.fork (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12fe584ae)) (leaf 0x1e23bc738af)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xd95ab354))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(prev h 40 7 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 20 6 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 33 3 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 17 7 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 19 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 29 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 36 4 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0xdcdb224a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x133e604be)) (leaf 0x1fa3d4728b5))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x132834)) (leaf 0x1e2384688cd)) (.fork (leaf 0xfe1dc2f83f) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x12c828)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x15eeb6294)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x11de34466)) (leaf 0x1fe3846f85f)) (.fork (leaf 0x16e25c43817) (leaf 0xc758730c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xe75c7250)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1448d8)) (leaf 0x2023f47a87d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x111e1c268)) (leaf 0x1f23846c859)) (.fork (leaf 0x15a2744680d) (leaf 0xbb56f238)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xfc5f125c)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x181efc2a8)) (leaf 0x14226410819))) (.fork (.fork (.fork (leaf 0x18e19c24847) (leaf 0x12964b494)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xd3da0246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 37 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨(up h 63 [59, 47, 31] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 31 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 126 [128, 122, 62] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 21 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 34 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 10 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xe0dba372)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13be70280)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x10c611266)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3105209411822042804) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xf7de825a)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x16ced229c)) (leaf 0x6a0940a805))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x13a844)) (leaf 0x1ea3a4728e3)) (.fork (leaf 0x17627c4d81b) (leaf 0xce595242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xecdd23a2)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x15369f28e)) (leaf 0x2023e478881))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x116e2626c)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x13a2644a885) (leaf 0xc0d7a2f2)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x102dfe260)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x2bd)) (leaf 0x19231444885))) (.fork (.fork (.fork (leaf 0xc214426849) (leaf 0x13d84a)) (leaf 0x1e23bc758af)) (.fork (leaf 0x1c62ac538a3) (leaf 0xd85a9350))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(prev h 13 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 39 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 20 4 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 29 3 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 23 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(start h 6 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 11 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xdedb636a)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13766727e)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x109e0c416)) (leaf 0x1ae34c49853)) (.fork (leaf 0x1021fc3e841) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xf4de23c2)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x165ec4298)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x11fe3846e)) (leaf 0x20238450861)) (.fork (leaf 0x17226444819) (leaf 0xcad8e240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xe9dcc252)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x14d69328a)) (leaf 0x2023fc7e8e1))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x11462126a)) (leaf 0x1b634c6589b)) (.fork (leaf 0x1a62cc4b893) (leaf 0xbdd742e6)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xff5f725e)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x18c7112ae)) (leaf 0x1aa34c2a853))) (.fork (.fork (.fork (leaf 0xda1442684b) (leaf 0x12c651278)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1c22844e899) (leaf 0xd5da4346))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 13 3 (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 38 5 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(prev h 19 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 51 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 31 7 (by decide))⟩,(up h 112 [128, 80, 48] (by decide))⟩,⟨(up h 76 [68, 92, 12] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 28 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 35 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(prev h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xe45c124e)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x14267d284)) (leaf 0x3f43f87e0fb1e43a86d07a))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0x10e615266)) (leaf 0x1c23646b8c9)) (.fork (leaf 0x113189) (leaf 0xb85692d0)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x12e8ac)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1776e72a2)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x126e46274)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1422744a88d) (leaf 0xd1d9c244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xf05d9256)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x1576a754c)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x11a62d26e)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1aa2d44e895) (leaf 0xc3d8023c)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x105e04262)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1e23b4588ad))) (.fork (.fork (.fork (leaf 0xea1642a853) (leaf 0x130e5a4b2)) (leaf 0x114a27)) (.fork (leaf 0x16e29c51827) (leaf 0x12589a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 41 6 (by decide))⟩,(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(prev h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 18 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 47 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 30 3 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 36 6 (by decide))⟩,(conC h 9 (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xdb5af35c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x13e84c)) (leaf 0x2023c4768e9))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x106605408)) (leaf 0x1de33c6588f)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0xf0dda3b2)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x15aeae55a)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0x11be3026e)) (leaf 0x1c237c6d89f)) (.fork (leaf 0x16e2644b887) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a03405805) (leaf 0xe55c3250)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x1438d6)) (leaf 0x2023f47d87d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x10f617268)) (leaf 0x1c23646a8c9)) (.fork (leaf 0x15a27446885) (leaf 0xb9d6c2d6)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xfadee3da)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x17aeee2a4)) (leaf 0x420740c815))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x128649276)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a2544681d) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 12 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 24 5 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(prev h 18 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 48 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 30 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 38] (by decide)),(inc h 15 2 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 126 [125, 128, 62] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 27 2 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 21 3 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 34 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xdfdb824c)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0xf216424819) (leaf 0x140850)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x10ae0e264)) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021fc30841) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x12d82a)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x168eca29a)) (leaf 0x3205404805))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x12163b272)) (leaf 0x1d639471863)) (.fork (leaf 0x13a26c4981b) (leaf 0x121812))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xeb5cf252)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x14fe9828c)) (leaf 0x2023f47c8f1))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x114e22442)) (leaf 0x1c23746d89d)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xbe57523a)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x130830)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x2b3)) (leaf 0x1ca38c32863))) (.fork (.fork (.fork (leaf 0xba1342580d) (leaf 0x12ce524a2)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1822844e821) (leaf 0x124898))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 13 5 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(inc h 25 7 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 32 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(inc h 16 7 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(start h 1 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 35 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0xdd5b3364)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x134e6227c)) (leaf 0x3e83f07c0f51e43906a074))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x108e0a264)) (leaf 0x1e238468851)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xf3de0258)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x161ebc296)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x11ee36270)) (leaf 0x2023846f8d9)) (.fork (leaf 0x1b22644b895) (leaf 0x120810))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xe7dc838e)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x149e8c288)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x112e1e26a)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1422444788d) (leaf 0xbbd702de)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12f82e)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x1857032aa)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0x19613c2684b) (leaf 0x12a64d276)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(prev h 12 7 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 37 7 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 25 3 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 50 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 31 5 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 43 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 28 2 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 34 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0xe1dbc24e)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13ee764ea)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x10ce12422)) (leaf 0x1be35c698c7)) (.fork (leaf 0x14e23c44887) (leaf 0x11b806)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xf85e93d0)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1706d929e)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0x10413f) (leaf 0x124e42274)) (leaf 0x1ea394718c5)) (.fork (leaf 0x1422744d895) (leaf 0x122814))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xee5d5254)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x1546a128e)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0x11862926c)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x16a2644a885) (leaf 0x11e88c)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0x131832)) (leaf 0x19a32c4584b)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x1da3345688d))) (.fork (.fork (.fork (leaf 0x1a615429813) (leaf 0x12fe5827a)) (leaf 0x1e23bc738cf)) (.fork (leaf 0x16a2b452885) (leaf 0xd95ab248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 14 2 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 40 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 20 5 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 1 (by decide)),(inc h 33 3 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 17 6 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 29 6 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 36 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xdc5b1360)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x133e6027c)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0x10760740c)) (leaf 0x1e2344668c9)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x2023fc788ef)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xf25dd3b8)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x15e6b5294)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11de34270)) (leaf 0x1c237c6b85f)) (.fork (leaf 0x16e27c4b817) (leaf 0xc6d8630a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xe6dc6250)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x144858)) (leaf 0x1fa3ec6e87d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x11161b268)) (leaf 0x1c236464859)) (.fork (leaf 0x19a2b44e88d) (leaf 0xbad6e238)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xfbdf03de)) (leaf 0x1151c5)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x1548f8)) (leaf 0x16e25c1b817))) (.fork (.fork (.fork (leaf 0x107145) (leaf 0x12964b276)) (leaf 0x1f23c474869)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 37 5 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(prev h 24 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 18 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 31 3 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 21 5 (by decide))⟩,(bitC h 33 1 4 (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨⟨(bitC h 33 0 3 (by decide)),(inc h 34 5 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xe0dba24c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x13b66f280)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x10be10266)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021e430841) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xf75e73cc)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x16c6d129c)) (leaf 0x9a11406805))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12363f272)) (leaf 0x1d638c51863)) (.fork (leaf 0x1b62744d81b) (leaf 0xcdd94242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xecdd2254)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x1478de)) (leaf 0x2023e4788e1))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x11662526c)) (leaf 0x1c23746a89d)) (.fork (leaf 0x16a2744a893) (leaf 0xc057923a)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1025fd260)) (leaf 0x3a06c0d019231862088)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x2bb)) (leaf 0x1021fc3e87b))) (.fork (.fork (.fork (leaf 0xde17c2780f) (leaf 0x12de544a6)) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1c629451883) (leaf 0xd85a9248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 13 7 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 26 2 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 20 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 32 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 17 3 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 29 2 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 23 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(start h 5 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩,⟨⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 35 7 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xdedb624c)) (leaf 0x15a2ac5288d)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x136e6627e)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0x109e0c264)) (leaf 0x1b635c69853)) (.fork (leaf 0x1021fc3e861) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xf4de2258)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x1656c3298)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11fe38270)) (leaf 0x20238468861)) (.fork (leaf 0x1b22844c819) (leaf 0xca58d240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xe95cb252)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x14ce9228a)) (leaf 0x2023fc7e8f1))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x113e2043e)) (leaf 0x1f636c698cb)) (.fork (leaf 0x1a626c4b893) (leaf 0xbd5732e4)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xfedf625e)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x1578fe)) (leaf 0xfa1b42e84d))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12be50278)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1822844e899) (leaf 0xd5da4246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(inc h 13 3 (by decide))⟩,(up h 86 [85, 82, 70] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 38 4 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(inc h 19 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 51 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 31 7 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 28 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 22 4 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 35 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 10 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xe3dc024e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x141e7c284)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x10de14426)) (leaf 0x1ee35c69897)) (.fork (leaf 0x3102a04c09011221842008) (leaf 0xb8569236)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x12e82c)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x151872)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x126645274)) (leaf 0x1d239c718a7)) (.fork (leaf 0x1ba2744d88d) (leaf 0xd159b244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xefdd8256)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1576a7290)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x119e2c26e)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x13a25442815) (leaf 0xc357f2fc)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x105603404)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x202384608a1))) (.fork (.fork (.fork (leaf 0xba1642a853) (leaf 0x130e5a27a)) (leaf 0x1e23bc6786f)) (.fork (leaf 0x15a29442825) (leaf 0x12581a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 41 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(low h 68 [67, 66, 72, 76, 84, 4] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 18 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 30 2 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 24 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 36 6 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩,⟨(up h 82 [86, 66, 18] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xdbdb035e)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x13365f27c)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x106e0640a)) (leaf 0x1e2344678c9)) (.fork (leaf 0xfe1ec3783f) (leaf 0x2023fc708df)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xf15db3b4)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x14a864)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1388c0)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x16e2644b817) (leaf 0xc5d84306))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xe5dc4386)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x145e84286)) (leaf 0x1fa3ec7a87d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x110619268)) (leaf 0x1f23846c8c9)) (.fork (leaf 0x19a2b446885) (leaf 0x11c808)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xfb5ef3dc)) (leaf 0x3883906a0cc18a30842044)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1538f6)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x128e4a276)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 37 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(prev h 24 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(prev h 18 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(prev h 15 3 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 42 6 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(prev h 21 4 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xe05b924c)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x13a66d280)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x133836)) (leaf 0x1ba35469895)) (.fork (leaf 0x1021f43c841) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xf6de625a)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14e86c)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x12263d272)) (leaf 0x1d639c71863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0xccd92242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x12a8a4)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x150e9a28c)) (leaf 0x2023f4788e1))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x115623444)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x16a2644a893) (leaf 0xbf57723a)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x1015fb260)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x2b7)) (leaf 0x1d638c35863))) (.fork (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x12d6534a4)) (leaf 0x1da394668ad)) (.fork (leaf 0x1c230450899) (leaf 0xd7da8248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 13 6 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 39 4 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 20 2 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 32 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 23 2 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(start h 3 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩,⟨⟨⟨(up h 38 [46, 54, 102] (by decide)),(prev h 35 6 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x12689c)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x13f84e)) (leaf 0x1161f5))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x10960b264)) (leaf 0x1b635469853)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xf45e1258)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x14c868)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11f637270)) (leaf 0x2023846e861)) (.fork (leaf 0x1422644a889) (leaf 0xc958b240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1298a2)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1458da)) (leaf 0x2023fc5f87f))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x11361f43c)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1a625c4a893) (leaf 0xbc5712e0)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xfddf425e)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x188f0a2ac)) (leaf 0xf21a42c849))) (.fork (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x13c848)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1c22844f899) (leaf 0xd55a3246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 38 0 (by decide))⟩,(bitC h 57 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 19 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 31 6 (by decide))⟩,(up h 112 [110, 128, 48] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [128, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 28 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 22 2 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xe2dbe24e)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x142854)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x10d613424)) (leaf 0x1be35c69897)) (.fork (leaf 0x19226444887) (leaf 0xb7567236)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xf8dea3d2)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x150870)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x125643274)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x13a26c4a88d) (leaf 0xd0599244))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x12b826)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x148860)) (leaf 0x5602c))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x13783e)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x16a2744a885) (leaf 0xc257d23c)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x104e02262)) (leaf 0x1131cb)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1722d44c895))) (.fork (.fork (.fork (leaf 0x1a615c29813) (leaf 0x13065927a)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x16a2b452825) (leaf 0xd9dac248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 20 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 33 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 9 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 21 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 24 2 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 36 5 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0xdcdb2362)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13466127c)) (leaf 0x1fa3d45a875))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0x1328b4)) (leaf 0x1e2384688c9)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x12c8a8)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x14b866)) (leaf 0x7e07c))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x11e635270)) (leaf 0x116a2b)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xc7d8830e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xe75c738c)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x148e8a288)) (leaf 0x1fa3d46e87d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x13583a)) (leaf 0x1c23644c859)) (.fork (leaf 0x19e23c4580f) (leaf 0xbb56f2dc)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xfc5f13e0)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x15587a)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x129e4c276)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 37 6 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 61 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 31 4 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 43 5 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨(up h 71 [69, 103, 7] (by decide)),(prev h 3 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 21 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 34 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x12781e)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13be704de)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x10c611420)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x11e22443883) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xf7de83ce)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x14f86e)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x13a8c4)) (leaf 0x1d2394718a5)) (.fork (leaf 0x17626c4581b) (leaf 0xced96242))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xed5d3254)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x153ea028e)) (leaf 0x2023c4708c1))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x11762726c)) (leaf 0x1c23746689d)) (.fork (leaf 0x16a2744c895) (leaf 0xc157b2f4)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1035ff260)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x10317b) (leaf 0x2bf)) (leaf 0x13a25446885))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13d8ca)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x16a2b4528a3) (leaf 0xd8daa248))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(prev h 26 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 20 4 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 77 [69, 93, 13] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 17 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 29 4 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(bitC h 60 0 1 (by decide)),(start h 7 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xdf5b724c)) (leaf 0x1da2b45588d)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x137e6827e)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x10a60d264)) (leaf 0x1b634c49853)) (.fork (leaf 0x1021fc3c861) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xf55e3258)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x14d86a)) (leaf 0x2a04c02803))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x139842)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x17627c4e89b) (leaf 0xcb58f240))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xea5cd252)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x14685c)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x114621440)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1a626c49883) (leaf 0x11d80a)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xffdf825e)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x158880)) (leaf 0x1ae34c2b853))) (.fork (.fork (.fork (leaf 0x19a1442684b) (leaf 0x12c6514a0)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1c22844e891) (leaf 0xd65a5246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 13 4 (by decide))⟩,(up h 86 [85, 70, 118] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 38 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 19 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 16 5 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(prev h 28 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 102] (by decide)),(prev h 35 4 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 10 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x128820)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x142e7e284)) (leaf 0x1141fb))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x10e615428)) (leaf 0x1c23646b899)) (.fork (leaf 0x15a2744688b) (leaf 0xb8d6a2d2)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xfa5ed25c)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x152874)) (leaf 0x3205c0a813))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x13b846)) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ba2844e88d) (leaf 0xd1d9c336))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xf05d93b0)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x157ea8290)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x11ae2e26e)) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x16e2644b893) (leaf 0xc3d802fe)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x105e04406)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0xb215429815) (leaf 0x13165b27a)) (leaf 0x2023c4778ed)) (.fork (leaf 0x1ce2dc578a7) (leaf 0xdadae24a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 41 7 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 21 2 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 18 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 30 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 36 7 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 12 2 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e6a61ccc3518721e2a61acc4f186a1de2627c7710ee631266248673069a19da624c0470ce20d2433b4c43988e310c4314c4790aa305442b4c439886310461e8851107e313462387f30fb61f743e487bd01221eca623cc3f188630d461c8af7187a30cc4288c4d10a620ec6258827101a311c3bc878b18921e6c3d587be989b210441f86cd0fc5312e420883f102a1b4440b4c49986a30e457b8c33108220fc406880f0ff61ff43f787d9188e1de43c5879b0f561eec3d987b5017e0ecc3394c478ffa1fec420883f0ee21dcc06083b50ce5310e61f8c43107930fe4178c0d1061310e6218c3d188220ac4168815102e30fc3de87dd15ea2034622c7fb0d9e1ff257acaf50fe530fe40b88150f661b1c3da4c41987a31043e14c3d987a30cc3d64c3d987a2bdc3ce4c3d987230f43c64c43986a310a61ccc3518721dea61acc3518121d9a61acc35187630c43a887530e8e1d2439c87250e3e1aa43904c43988630e461e8c4118662bdc4098af50fe620443fe87fb0ef61e343ce87ad0f861f743de87bf0f661ed43d5879b0f161de43b8877301860edc3394af5988230d46048c39187a2bdc6198b7715ea30dc3e087510fb61d9c3fa877b0fae1e343de879d0f5931066208c330f5d31066208af70f3d310661e8c410f1d30f661c8c3d0efd30e661c8c090ed130e661a8c390ead30d661d8c350e7530ee3998c070e6930de61b87e29887310c6198af7188230f46048c390fee1fe43f18b770fb62bd43e087af0f3e1e3c3bf87690eaa30de3a386b10e912bd63f187b30d8a1ed25bbc7e30f921b243e54c43988630f46208c3315ee302461a87df0fc21f243e58b770ed21dfc3c7879f0f5e1f043e187b30f5a1e743c6877b0ece2bd439d875101261d1a57ac73315ea1cd25bbcc39186a1d543ab87490e762ddc39a4c43988630cc57b8c41187a302461c8c3518621f143e387b30f5e1e7c3c7877d0efe1dc43b487550eae1d1c39e801f0e3e1c9261ecc09187a1daa604c75f18121d82621cc3318861ec2619c7a318261e92621caf718861e8257bc79318161e52621cc4118861e42620cc41187a1e043c187710ed61d7c57b87609887310c62087849887310c619876e9887310c61b875c9887310c61d87449887310c61f873098872bbc576871c988330cc61e876c986730dc619875a986f30ec61b8742987730fc61d872e987f2bb4575871a987b30cc61c8758986730dc6198740986f30ec61b872c98772bac5748718987330cc61a873e986730dc619872a986f2ba45738716986b30cc618872898672b9c572871498632b945718712985f2af43448aba9847308c4d54c2d984626a2615cc23134d30a661189a4984f308c4d14c259342308e340899e98430024373800a983f0024372800a983b0024371800a9837001437080069833001436f8006982f001436e8006982b0024369800a9827001436080069823000435e8002981f000435d8002981b000435c80029817000435b8002981300043598002980f00043578002980b1a2c341869c98071a24340869a98031a0c345869897ff1a04344869697fb17540054bfb8ba6002a5fcc5d100152fde2e7800a97eb17340054bf38b86002a5f8c5c100152fbe2df800a97db16f40054beb8b76002a5f4c5b900152f9e2da800a97cb16cc0054be38b62002a5f0c5af00152f7e2d6800a97bb002c2d5800897b7002c2d4800897b3002c2d3800897af002c2d2800897ab002c2d1800897a7002c2d0800897a3157c0034bcf8aba001a5e6c55b000d2f2e2ac80069793155c0034bc78aaa001a5e2c553000d2f0e2a88006978314ec0034bbf8a72001a5dec537000d2eee29a8006977314cc0034bb78a62001a5dac52f000d2ece2968006976314a40034baf8a4e001a5d6c525000d2eae2918006975314840034ba7800e147c0024ba5800e14740024ba3800e146c0024ba1800e14640024b9f800e145c0024b9d800e14540024b9b8a0a000a5ccc50300052e5e2198002972b0fb40054b9387d6002a5c8c3e900152e3e1e88002971b0d840034b8b86be001a5c4c35d000d2e1e1ad8006970b0d640034b8386ae001a5c0c35300052dfe1a8800296fb000c1a7800096f70cd40014b798666000a5bbc33100052dd6197800296e70a4c0044b71852200225b7c28f00112db6142800896d70a0c0044b69850200225b3c27f00112d9613e800896c709e40044b6184ee00225afc00904ea002a5aec00904e6002a5adc00904e2002a5acc00904de002a5abc00904da002a5aac22f00092d4e116800496a308ac0024b4f845200125a6c22700092d2e1078004969308340024b47841600125a2c20900092d0e1038004968308140024b3f8402001259ec1ff00092cee0fe8004967307ec0024b37800a07e40034b35800a07dc0034b33800a07d40034b31800a07cc0034b2f800a07c40034b2d800a07bc0034b2b83d60002594c14500012c9e0a18000964b05040004b2381fa0022590c0fb00112c7e07c8008963b03dc0044b1b81ea002258cc0f300112c5e0788008962b03bc0044b1381be0002588c0dd00012c3e06d8000961b03640004b0b80b20012584c05700092c1e02a8004960b014c0024b0380a20012580c04f00092bfe026800495fb012c0024afb8092001257cc04100012bde01f800095eb00bc0004af3805a) (ReplayFast.packedGroup 6 0x1a5270ac0350265384e04080850d2538466de8d409c1f11f433d4e0d8c9e0bd2705c67318920d1c6b880650ce1382660d8c009c0f110c0ae867a9c0b2b1415f8ac69c0711bc33c4e0195b62b726ffc2bd05ad37f66a2867a9bf72b146688ac69bf32afc6588ac09bef1a3411082d29beb066433e4df396122ffa6f8c67f065606d26f7c11502221a4a6f5c68d064a37aa6f6c117024a300a6f5c2ad05a137a66098c009bcf01e41014de584861a3a6f1c68709fa1c0c27d4de1846e09045ff4ddf865a19c26eec21f0d1933962e58ce50d19376e6048c4e9bb31a3411082d49baf26b426289ae9bab2d146c14dd38ce635c406880771b8137461bf83851801373e27e86869b9b35c403a86709b5f19cc03080b301a536ce6d98dae9b9710ec21b81ba9b93095412c8bfe9b8f05b433c4cf59b5a33d46e2cd910116029a6e1c67900be32e26e0c0b1016a2ffa6dfc67d032a2c240cc4dbd823a044c6014dbb8856109c5fc8cc69b7317842f28db785f21a3a6c8cd85014a1afc6c84db58cf2052c0b64db3835a128c33e4db1835206bc33f8daf894a19ea6d6c07d00ba02b26d5c67f064606840db4da9899a13546b24da78a8215146004da5817633fc5ff4da38ce6033c36180d09b4300d402e80a89b17362c30f867a9b3f175c6024d9d84421a326cdc127180536661e786729b2f08745ff4d958d1a022c03e8bff0556087416a4d439a8619ea6c9c05d1b2301bc5ff4d8f9b1e0bac3484d8f8c5e18ec34782e90cf9363657e86a718d1362e66882c50d192bf63388afd160e008a6c4c0d50ce5361e33d8d830892057433e4d679ace352c65e4d85814e1a8c0554d83830e19ea6c0c2d30d1935fe33d8aff15f6061a6bec43d088635ee0cb867c99630abc658868c9af31a1c0f681bd03d135de34881a1057a32da6bac5430a7a30026b9c673079a1bbc1e54d71819a19ca6b7c06900b62ffa6b6c67b087a12b423f4d6b839e1a126b4c673079a1bc41e74d678be217a46024d65873e0e9434a4d638ce6342c60083a10799358619f83410d29357e34782ad05f53576337867e9ab70f941f081b89ab31c1c2cf4d5798a601b42374d558ce20d1425d832c9aa71a3c18e82df1aa30bf436d82fa9a9f0c746a6c19d0371352e2fb85ef1809352633d81af1a75351e33e83b7083212526a2c1a9033a34346a1c43d0cf9350609a86749a7f1a3c11c8d169a7b19943464d3b830a19ea69cc6710d5634d269bc2ff0d1d34d6012867098df1a1c34284bd18dd34ae6958a449a5334a45494d339a56291a698cd2b149134be6948a949a5b19cc2b183a7079534ae5208c19148534a65478c1f1521349e33d81a1030934966858c01088211ba66ec40d19b9346e33d81a11a35348e0d0867b034206740d4867d087a11f2676cced14b134866768a5a9a3f33b452e4d1d94d209745354d1b857a061268cc1670cf1345e16e82f89a2b1a3c11a831b05ba0bfa689c6731a1630041d083c89a230f941ee80ac9a1f307413d4d0d893219f2685c36b06fa3002684c57d0af61a3c12786869a0f305c15582029a0b19dc213842f17ea3372681c679055a059a680c1370ce933fe1d480bd0cf933f617a868e99f70b7c17c4cf98762300267bc677084e10bc5fa85e7180933d610c821117fd2d063488b4116860c4a679c2fb0d1d33c617b868e99df10ac33b4c6d8cfa19ec2258c6c99db295460d8a5699d70ad4674c60f0cf1339e33f80eb036933961468674998333040b2846699c7162c6004ce18aca15d46004cdf8cea04040898c5e99bb101c6024cdb887a11b266cc675026604d458a8cd796d6300a66ac675051600ec0994cd3977a2e0e5c18c0099a3186c30c867b058e1a42667c06702cd3336127857105e9332e12282430ce633261a58686998f0fd41f78c04998b00d403680a499870b8431d869099830fdc33b4cbf8cfa18cc1d88498997b0c543484cbb983e300a65cc16b0cf132de1898690996b0a341694cb38bca19da658c60b056e19e2657cae115e12bd657a8a20995b2bd450f4cab95ea2872654caf51435303e60788e0994f303c46f4ca5981e2372651cc0f11b5328660788d8993f303c46b4c43988621d2623cc4710c13276623885e9937311c42e4c99988e216a64bcc4710b130fe61f883a992b30fc41c4c93987e20da648cc3f1069323e61f8832988331044144c8d9882209a61ecc3d1015322e61e8808987330e43ea4c8998721f4a62acc550f71321e62a87b6986730cc3d44c8598661e9a57bcaf70f31320e57b8796986b30d43c44c4f989e1dda640cc4f0ee93026604876498ff30243b14c3b98761ce263ecc3b0e6d30c6618872698f730c43924c7995c61c4263bc68b0c7931d6345861298e71a0c27a4c718d120bb2637c681039131b63448160975f2ebc2b08c0098d705bc33c4c69805619c2633c43d18c6319615e867a98c710f42248c61831219ea62fc1390ce931760dc867e98b71a0c3388687038e131a62cc685037a07b40e74c578d0a14342898687037a073a57aca1718222862607c8d3181e2352620cc3d101e310457a4c51811a023c33d8bff071e305c6004c3d987230f46284c41987a31043ee4c3998aa30e43dd4c3d987230f43df4c558f661ed4629c06b0ce60dec038867098a31f643f787f116ee1f4a61ccc3918661eaa61ccc3915ee)) (q (ReplayFast.packedGroup 6 0x303a653c8cf194d389e4668ca6994b232c6524e6991923292651c8c7194532864628ca29ccf399c6504db391823282641cc831b65399e4618c839906229a694c8ab1907320c4484d2f912a320e641887a9c4321fc641cc8310d13266641886c993b212c64e4c9b9092326a731ce631931325e4228c989907320c64b4e639906211a64ac8251929387e4118c94992720846494c91903e324a730ce611921323e40d8c909907320c6474e61903a320e64187fe986f320c4014c39987230da644cc89186d320e64187e49c0b1fa4641cc830f99376e64187d0987730ec6ed4e979d2e376a657cadf195d31f63868c7c985f1c3c63e4dfb9bf630bc7024e659cca3982711ce231c3d39967328e629c47388c7104e659cca34ba711ce231a5139965428e649c472a0c7114e6b9cd6399a736ce6d1cd138967128e269cd739ac68f4e6d9cda3482712ce2519d939ae7358a529cdb39b45284e259c4a293a735ce6b1a6139b67368d329c4b38946954e6b946a39aa736ca331cd938965188e24984b26246124e739ce6397273ace751cdd39de73b8e709d133a247424e8b9d1638a2741ce8312a63a1a746c92b1d19303e6078e5e994f329c73f4ca5994a3a02651cca31d2532866508e949b6736cc45f8c9e992f210c64b4c8f9032323a61acc3518a9320e6418c86986b30d46194c839906321261acc3515ed320e641878719021d2c63f4c7d98fa31e43914d8f9b1e33aa78cc54b0d093c5e3048f1599621a3a692cd250cf139461fc8e509b7736ec33b4e0b8696382a6f3cc171bcd37361a58dcc9c9f0dbc7274cb5996a1a3266dccdb0cf1315e2878c569e270b443464d4f9a9e19fa69ccd3918d13c4660d82309e1f301c0184f0d861e1a42785c49d0cf93c2621686769e0f10a433b4f05885619da606cc0d07a53c0e24a867c9e03125c33e4eff85a21a3277ec6590d213bee1e686729df3009c3384ef7804619c277ac1330ce93bce23c867a9de3126c33e4eef88ee19ea776c4810cf53bae23f867a9dd311ec33d4ee788da19e2772c46b0cf13b8e1e486729dc3304c1b14c5180fe314276fc4e70d093b7618886909db70c5c3484ed989fe1a1a76bc5010d0d3b5627486849da730742db4ed18ca61a3a767c1690cf13b360db867e9d9706ec33f4ec985ae1a32763c1b50cfd3b160dc867e9d870bf43474ec1885e19da75fc3cb0ce53af61e386729d7703443394eb988d219e275bc4670cf13ad606986729d67305c1014eb1819e19ca757c0290ce13ab601086709817302c1aa4eab89ca1a12754c4e30d0938e65fc8e389d4f0544225867a9b4719cc1268da29d4b13e43434ea3806e0292661cd8f198619f2750c07d01162ffa74fcc170a553a760cd81a10cfa18b43484e9b8d1a0c846c5c2bd1c9538e65f78e3899a333446c54e998cce1a3a6c3c43d1b0d30ee61d874e9d2f30ec3a64db39b66239a74acdb311d13a4e6d988ea9d2325044a24e8f9282251a746c94112853a2e4b4896c9d1325a44b74e8792d225aa714ce2912f93a16714897e9d0738a44bd4e259c4a28ea713ce2714c5388e7118a8a9c43388454d4e1f9c3e2a8a740cdb311d939fe6d988ee9cfb25044a44e7b9282252a73cc941129939de4b489709ceb25a44b94e7392d225d2738ce29130139be71489829cdb389451e4e6b9c4a28fa734ce2714c9399e7138a669ccb388c5464e639c422a72730ce1f1549397e6d988f09cbb38a44c24df99bf22b4a623cc4710e538167028ac29bf737ec5644c439886222a72dc4110812301272cc0ff020e300a72bcb4b168602aa668c2bf19a21a3272ac29d0542300a729cb4d04ca2ffa728c4bf0bba16da727cc5306ee0294726c0350ce1392e16a868c9c9301940524e4785a21a32722c07717fd37363398c49068e3732720cc531c81390e2b38dd09c83118408781669c7f01cc5ff4e3d878e0f2c5e58d0a9c77066c0dd4e39972a301271bcb871712343271ac0e31c67019c0524e31887a11ba717cb0317fd38b61d083a7180135e66248343069635e43384e2b834612c433d4c8d8d1a0a2c1684c4185ba0c4a63dc68d05a20b5467282bd0c0e1c2c3484c318ce2008434f8026989b109c33b4c3f8cee101c2164c0982ae05c2627c3e107ca06d2625c0b917fd30de61b87ea9887310c623cc47189630e462a8c3315ee30d46278c0918761d343a38c3f109a20fc64480950f91312e6258c3d187e213462687ea989730fc4278c95109a312c4114c37986e2ddc64487ec986f30dc61d874d1812313c61a8af7186631545bb87ce987730ec6188c790e1e1c3463d871f0d421c8261fcc3f1882322c3fe87fb191a205436788169b6719dc472843b11c538a6714867d1b6619fc4bc819f12ed38a6714869112f212bc4bb4db392f236cc4bb4e2992f236c44bb4e25946e305c51c4e279c4e1a1c712868f0ada2982712ce250ce6297c1298a609c4f38943398a6104a2297a712ca611a12297a711ca87183a2a22710ca9919ca2a5a70fca9f18422a826fccdf90cfa387c3478ad119862b3a70fcacf15a237e4675c6350cf937e65688d8f159d381655f8e050d1a37e43478ceb1581381655f8ac11bf218243474dfb958a2b1c6fd8d8b9b161a426fdcdfb1c0a1a3270ec14b02d538366588e0c9c37048408c86929c3326b425e89ae9c2f26fc4e084dd09a2) (q (ReplayFast.packedGroup 6 0x3f264e086d5137d3f1e4d681c7135d3f1633f83211f8706847624f5d83363b12790c9c71e42277461989f91eb93ee679787fd0ff60eac7dc4fc18ffa0ea43fd4f639d1622b47488f63122d3efe5348a6b1f7b09941318bfe9f773e3479e4f8f8f9202343e54fb98fc632247dc87c8971327bc36c89ec9de73bcc5c48f8e9f731f8c6448f2f0f961fec67f8c509f6f103420385c50b8e30127dac679020a34627b8c687068e3dc27d9c9ad098226ba7d8c9ef13da07640e986929f5f0a1c6014d97842a365a7d0c03b1f413eb637f8eb89adf02e46b74fab97da35b2628c38918a137066e08fa29f530f146b84fa7896e3a927d2cd710d9e035a7d1cd890d6a3ad27d0c22301493e7e11d824917fd3e7631886291ed13e6e0ce8690978f2f1c2c289ef14d23cf27ccc9ef03ae27b27cbc7c907121f2a693cea11a4d3e562f086769ee31a1c2848f709b87053c6e14f9387e619c27c8cc1918013e3e1c78c009ca330747284e15820a38527c6ca690b1a29aa7c5cc4918993e260478bfe9f0b3e1475f4f878ce6314c0368ebd068619c27c2c41f1e053e0e6d28d7a9c5738ac3484e09871e38245ff4f7388063dca7bacf2f1922326c4378f749f03019c6b84f7f93de07544f64f7d84be1a4a7bdc36906f230027bcc8791bda21da7bbca6914d6095c12d8bfe9eeb220464b8879191e11d43e58e969ee70ff46024f7189763a927b7c151029634327b6cab11caa2aba7b5c673180238b41b48d989ed31a447b3c19d0cf93d961d583a318013d8e65088fc97133bcc5c48eea9ec332046fc4f5f935a06fc4d74f5d9d2a29ec5148af69eb710542098c049eb319cc1a1836d1d793d5e3428343069619c43438c598072316272dc8a51cb6228a708c6a5021238427aac09d1a313d4e5588aaf054a0a8c3494f518e8e00f43a44f4f91e6381c47a4e6793de27b473384ed0d293d365588d4b155d3d2e43c811f10ed390675e8e4118993d067848c3f1e813cee3fe80b70ff5399e4f784f313d931c64e081cd137d30f661e8c709a3f36f469d4c79963a335a63fcdcd1899398e55885f9155d30ee7108c3b1922326c4378e63192e225c7148ca118fe32744388885113a311c6218889113e303c45a8e2718f2347c4588e69120e240c733891f1236245c7428e7b1cfa3c8c73f8e711cde3a2c6758e5f1d0e309c4dd89b9136e273c4e589c713ca27844ee8c5513fa27e479d4f49852e3d1e0e28d0e9c3738e43034c3d987a06ca6f7cdef1c36300a7a2c4d9099e1a527a1c5d9081a33ba7a0c40d18093cfe4f784ef13d93cf64e889cd1e3a27944f089fb13ee3cee64f8e95145628a47908af714f630ca79cc2c31b013cde01c86709e6b0b0c7254f33844a15343464f3193b627d261ac9db13e130964d989c2985326cc4e44e839d0630a272ece5d18493a3e7418c249a4334847474f2392263a3a746c9131d1936ce6d988f89ccf399c47f4c99912622a2697cd2f115d38a644988ae990721ac43e4c9790d6220a730ce61192d323e6478c969d033a046418e291cbb3974676cced1a43348468fcd1f1ccf399c694cd291a5f34bc710ce211932398e7308e629ca3171c7284e61986e398271dce3b0cfd30ee61d8f229d2f3a5c61a4c899d2e322261cce9718713cbe74b8f229d033a5c7404c839d2e320a714ce971c51397674b8e5c99db3a5c6764d219d2e348268fce971a3d399e74b8e669a533a5c6944d2f9d2e34ba710ce971c41326674b8c989cc73a5c7314e619d2e39826edce971bb5381674b8e04986f3a5c61b4f2d8b1e132a795c5fd09ed3ca62fe84c89e4f17f419e4f25854e072a61ec2f105dd30e661c8c3c9e4730e44024c8999123c8a6edcddb100138167028800986b30d44004f23986a201a61bcc35186d37e66fc8ad69bf72ad46fd4c81956637ea732ce65155930ce6198aac9cd739ac6404c87990e3202790ce6b14e53c7e6438a7295eb280457a4c559402315278ec9ff18a93c6e4ea89e899d7274c4f44e7393aa27aa611cc23137939fe73f89bc9cf339e47394e859cf23a12695cd2b1d0931e648589229c3f24244914c9592122492607c8b9181d310e62188a09917322c64a4c3d987a387a63fcc8b1c3d376e6ed87e6986b30d43f34e05986a3812642cad915b931f63908c7c985f1c846174e239c462aaa736ce6d190932067368a7495ef39b45374e259c4a29b2642ce2514e130d661a87ce987330d461c4ddb986a376a6fccacd1bf137ee55c8dfa9ccb2a047324c3394fe3992735ca2f1cd5321e5168e6a95eb285457a4c5594262bd2656ca111959327e5078cac995728346554e95941632aa654ca0919513a4e5038ca89d033a044e24c83990626d2740cc831361308e4ce8c229cff266c6114c2d933230b272fc997185930ae4ca8c2a9d0f264c6154c29932230a2613c98f185138a67148c26984b262c6134c8399063092714cc83131939ce4b38e729d0b25947394e7592c639d2738c9611ce939de4af8e769cdf257473b4e8992b63a22745c9591d11397672e8e8a9d0725547454c8399063a0a72ecc8312ad39e649f8e789a5724f473c4e7b927639ea699c9391cf539f649b8e7c9a6324d473e4e8f92663a3a748c9311d1d33b66768e909d1b24b47484c8399063a32676c92f1907320c4884d21922a320e64188f69a3f320c47d4c0f91a2) (ReplayFast.packedGroup 6 0x19cc83e8067047a41fc1258d891f42411c34280351ffd2e0633b867f01da3b1c762908d201631342868b8106960d1c3398671047a41fc12581051aae05c46c48b09031a2ffc7f6867d16861a1467281310c0e416c756859907ae12f45bd8ed71732401a847c67718923e2c626908f212319fc0768ec6a11f10dc33b4bf597ea2ff46f1508d887619da715c3431c55422e66e8f069f870c747e14c7f98fe19da844c2df1fb1421e0338d570ce63f3c3385047815a416c8235015806a19d26fdc6731a123e92711ce231bf5311e623889e987330e480a50858f921f2c7c78c510cf5420e0ae814b1d7142061fd8671021e0fdc33c507f8ae6094c347507d81ca19cc1f180ed0cfd38ae71586729c23384433a4f419e8219da83dce310cf141a601a9068a0b341643485063a0c619ca667cccf0cf135366a6867ea00b40143395009a01219e27c3c0671f0d3f3e7e786769fa33f443464f439e8619da776c0731dd93e2e21d8f8a9f473e8c339507985c60c0283bce071be941d633e819d05be37d2839c70b0c0d41c62228eb8a0df40ec6db506d95aa3d8282bc9dd13be415c4ec506b8d1a0af46ca8d84a0d3403c01d8d550d09362e34682211b15419e32d868ea0cb1a341959048a0b306ac82c4ce38b0a338a831c377068a3af270ccfc71c321a1a830c67307ba3af2674cf1719d1417e7128a7c9c2b385433a505d91e63a9c47a4dc19b8219ca82dc0a5168a02b2776c21d05663aca68fcd1f0cf52e0e5e08b831dd9416615e8cbca0af275c7e48c24a0ab3b7c3818eaaa0a731246265051945240aa625c0b31895413e656902b1452413674a8cab171227ca80fc631203d412e09e8cba98b3316434250138d1a404c77f50498d1a088477f504796022ffa822c6771c9a3c1a5e0ceeb17823bb25bdcea916f63b525b6cb6d16d632f25a1ceff16863b22735cf1d13f6327c51589f71d2a28a473589f31d26289c7368e6514f6347653e8a771a3a38926f3c2b3042e08fc0e18de6a0871ff43fd8fc11b4a19f2820c2b91d9132ee72d902319753f7e7458e8912a23a3481b8fde99ff1ff467f87faa07f19c463e801b185d405e3e4807f0f95326e64d9016a07b038c0768ebea0772d445a68d769a1f07146875039838e19c281bc8a5081e228a815ca2b1cd62bdc8155033a066270281ac67307ba3d6258fcc03163e34e257dcafb160634e2819c4db137d40c66d884b31d993f7633c81051fb940be6de814d18c13d7e33c83f306ee409437f8eb69f8f3f1c7af8670a05b018c5ff502b94f630ca814ccd11c1d409e43c8f7310ed39361fb83f31c9a3bd2724c0351c91409633c83f306ee3ae280fc679203e30127a7c8f311ea3d3c224867ca04722944519021881e04fc33e501f998e1114773501d85823b2280dca7b1bf629e471150199382135c4df4c9d8cf610f47764c8d843e3232607ced1083a3bc27baccc31a19369e1d083a71b4d3dae7da867098d711846354b879d7a2e1c6cc4cd799c23afa58dcb1b19ad3dee69686731ef63dac2b58ebc9f77353c33e4ff98d0e142c6f18ea5179e12dc6004fb98d1e0b6c14a8d369ea33d447dc4ffb9ff63fe47dd4f3d9ff23fec79e4bc79ff63fe45e34fb39f663d447ba4c3b9f663fec7a88ff9187539b67fd8e6c9d033ecc7a88e8099db3ecc7a88cec9a533d447d98d289c433ecc7a88e209887310c6074e979ea23a5a644cf511911376e7a88dda9c0b3d447024c379ea230da697cf511f6634ba64bcfb3192d39867a88e60987330e464e4f2f9ea23cba643cffb190d34867d98f511a4139ae7fd8e6a9ccb3fe47324c839f66320a619cff91865388e7fc8e229e3f3fec78f4af79ff62bda712cffb1c4939767a88fb31cb9405e7d9886ea02b3ecc4384c47988e22227eecfdd0cf12e1e5c38bc51801404e1128f189e2f3c5c15a868ca023314c1bb8d18a01f00f433a500d80261a4a805c67708763c22658ccb10c8e330c679500986de12147724fa58ce638b477d4d6f8ce63aec6b78fa49feb3fd43474c3d987a06c2803c40b080a1a52802c045049a35c2715cc49068e38ac6b850038c5a3fc266bcb7319ad400633e8f010e023c0a7ffcf710ce13ff60e084bd0d09322e4f784f113d9311625b8e9e986b2e2461a4fed8d1a323410d8fec9d4f0554753867c9887311c4478c4298733d4461c8817102a31146454b8994062e245024ffb94963fec3428f3314993fee525854b14993fe65548cb3154d311e6238fb39f6619c433a8867021621927d9c67710ce0fec4324f519ea219d2645cf2f19153d7e7af8fb30d093ea66248fa89fef08741598e9a9feb0ab467e4ff38dae3b227f8c68f19863b0a7f7c10302e13fb61098bfe9fd726b40e089ae9a1f04346874fe985be32f27f3c2231dfd3f96347824d19f93f8e09e867c9fc302940568b45160a2ffa7efcc991b653f7603a8d18971b19c40de8eac97172e2c5c68d0c9fb33f6433e4fdb8d1a395c10a8d809fb333747784fd79ee63baa715c24d0d0d36c66d88e2a9fab06fc3424fd398923ab27e8c22319193f3e1a183f318993f365dd8d229f5f0a247d74fcb86421a425c2cebd170a3afa790c67306860ddc75e4c719caa32f27ddc9d113ca31547c68a77139a3eec4f089ef13da27f40eb8c9f180628ac6388f209ecf01ec5ff4fbb94ee3eea6b6cd6d1ecd)))) (q (q (ReplayFast.packedGroup 6 0x28a474a89f913ba271c4db8c271d163f1e7488f23124e36cc7a58c831931417666e84d9200d310e62388bb1885311e61c888f188d3d3e7a7905d0cf1386670c86851f8e375c3434ef59dea337c7d74cfb8d1e0c6c67d4c3998723fae420907d107d375e6eb8feb0ce1434633c843d2011433e6a58f0ca19b3d1c6014cf98cfa314c1b383751d6a33e468650cb8c8e3fc2864c67d087a38b468650c798fa007461750c594d2338c53550c3876219f27e4c9d113ca279c4eb8fc913953e4615d8cb6a0cf36c412290670d2235140ce80b3197e3e446f04f698c6618ac7b44c7198e21a4281cc4c12071430633b8cb3052a313485fc3470d0d41464fb89f3195a32ac82850bd87f2313283fc6730af241fa5c8cc4d17223c1285dca250a26288a817c2890cf640bc7d74b3f967e3a8405350b9851642c285bc23304aa09aa85ac295180542ce65986491fe142c62878684a15f334467286231d9142b633d8ea11a3d2f9e7828c4d17ce3372840d0810ced37ee3398ebd1bf635a2822c677211a108420b8423208942ae84684371d8d42a633c806d1f69429e4e38e9513c627da852c2df1d853c5633980651ae13d767ae867e9adb06846b64ce999d23c52851c68d0446398a850c7fd0ff6421e05c90469ec719f44a790371ec52c7e339856f20fd394e33e8cdd1ca63f625a2c2ad0cd61a326aaccc305be34325c6c5631a153cde62483431e6e2e32844ccc3211137f60d08dfc97ef0b8c6db4bf997f22fdc7784c4599c23112807d00f006a404c33883f31aa940363388c6915e64032580cb011af537ee2ba8e2c9ca72f447854f0f9e1e1a4a722ce4519e5355e33a80391aad41a61108e489c6b00d40524dd39ba637b27cac68f05ba08d4679501386ee00d43385055a0aa1a127ffc03500763ffa83fc34b1d793ffe7ff86849cc71a341458d80990b1a446428e631ec13426684907f0ce53c5e00780150d25343e6878f1708c61194849866f0c4a2ea433a867f0cce1a3c1938cfd1d86404c684828b0d0a14f42a585491f0e3e547f28e3520d21a1a7cacf211f4a19c433e810505ca05c40a98fae9a1f19bc33f8675212611942318f171a1e00d483486710d0e199c347832719fa3f946848f209673038c7634d0f9a1e199c3474eeb87060e046b04fa399a236c40bc8fa30cf63bac6e9cc211ee5343e337867f1e2e0c9c687864d19f9343e337867f064e189433a909308ca3c5c684864d1d863fc45a886610e0a1a4416f82db1a1e0a1c7d78e591ba60c147258b39042a2ffc0ab8f9502e219c40648f209ba7305433a828b19ca19f48498d0908ca374c2cf86910cde19fc193862508a23c5c7628dcb1d96031c0968ebd1e423bec1a0834b0ce21a1c1238f9517fe394c60c82bb1e1a37ec725861117622d146a58b7b1daa34ec3038b9b083e35942538ef09f2b055c7ca4d0f85b62d44684867f064e19d477f8b431d922ce45ff82b9060a39647628d01018e3af4790834b0ce21a1c6878063163d39161828ec89f3f03fc7d74fa39b7a37b47754b3d99c23af26d7cc491b5d2e661448dbc9faf3f5c33d4daf9a12032c75e4dd39a12414e66582451d79317665985e3213a1a1a604c9d91f92275a849c66b21261a3460486670d1d302618c86610d213e066089006a12319f45ec86311fb1424e849867321221a1c78b8f8119661c247f24f818cd63e0433f8f1718122d0c77f90930ce641f4763908d18ba4244343846308a2414c6e98daf17322cf47d18ebb00c23e7a59ec673016602e47cf8bff167a35c26d7d07d21221a1c849866b1f0219fc78b8c091686374c339909708a21a3c84d8fe50db634346b88ebb1b5e02e47224c09a1263e0483e866b1d8e4244343846308a2117478b8675025e04c433b867320fa1a34763908d1b82414c0338fa302e22c2460490871ae2392c10a8f9e98133e8c33980a520b608747cf8bff1ae22d546dc90529f033c5c84886872126118c7c084370ced3e0633b86731f0237048294f818cd23e026e0ccb30bc23f927c0c67320fa1a3c7f286db1f01374e3398dd31f3e09240308dc0a12741f484983e11a9a19843484f9580c605c2849d07d212642341f08ec6a13f141c7555093a1260f8433f50938cfa4244343866b08c6114478b909721262f8c84c8d0d076a356c84f867519661a347ca868f1d8633f469f8d05060a0b6c1238c1f1c963b2472c8faf042a2ffc02f8c08a13f1984348509da13a1a3a84cccb30c8a3fc2849d0910d0e118c2288f172126426c84c509d848633f284dc68f19621b6c7f85099a12e34341da8c4ca12f41f425a90959b623b12849c46308a231341da8d5b1b6219046864ed78d0a2dec76b8ed4973336c43208d0c9daf133c80350918cce42426abc28b1de9423e10e8fe09703131433850918cd61a343479091064e1bec33f50918d1e19ac231845108ba3c5c8488cfd0cea2e041f08673049a423c2f18676970333f483e8ec7211a19dc2f18c4d211e0d2c7f28672972b3b045ca8cf6a05b01e4816508799a219fc83e8ec51b623b1c84683951c1e19d40b9812f210e05c2848ccb31e2e19ac231845108ba42440f3908f0ce931fe15d8e4aa123118c8488c7f07c219cc83e8f8098ff19fc0768ec7211a31fa848c67718923e2c62684372121395e72b82151c95423e346868f0cee423c5c083e707c2) (q (ReplayFast.packedGroup 6 0x438c6448c911fd6220444b88ad194a43a448d8d311cde3a1c8728fc9188634ac73f89d71e363d3c61390ef139a37c44f08e8f13fa3a3457a8db31932320c6478e970ffa1fec1d783ad20a133c63758cf0a0cf419c64150f9a1f2199c34750f98cda1a34193866f0cfd387e70f8e8e9c131f243e5808f1c1131866de8c0302b2318287bc13d1805411e71a8035043a411a704c7c90f963e5c80b8e08a1eb3efc60990c4a1e72c2c5ff4e1f9b663a32735cc831937415c74650d3a1a619da74ace9521c1435e6478c829a0f070c6835077a0ee19f26aecd5d06e619c486b8687008a0dbc6298c9b049a038c6b84f918d220b7c7c84c9b8cce1a3a59dcec9167636027b1ccf10dd236da6f0ca050d0e2d7c7cc8f6d1bc12ebe0e28eac95fb310c7978c911fd630e444d90eb1c4e439c48f8e851cfe27447398e97191e325c44b8c831c52328487889171d223a2c61390ef139a40ac4f389ef13da37c40e98e8f215e3a346948db2981f32646138db321de3a344e68e8f181d434e66e90d29b1b0b0c1098d80a0372bdc712901a9e7b27346f84c9d993a3c225dfd0f1117632826f0d02b1901407e31b8fd8981f279c6f850af8ce230bc63e8011002e1a4a6f8cc2913c63864827c9fd209d431e8638670a09f2bd48274c9d8de63b02749ce9321d92fc67078bf119392e0e7378cbf9d0e43927adc8a51eb6228a828c68513ae385c8284cf98ffa312c3fd505193c24142806c1292019401665090f0a0cf3a5c647504b914a412c4514fc79d2e323c7e34e53857a36026a1cc2721dd302e19c8c0a9d3b3a740ce8d429e773cec3fd5057993236ca731cd670c0d3236646868c9c4719ec6e886211c1d413661489e31c3227dc82689f321c23a4c57b90ed14f6389453c8ab71c45435e86b8e6320ae039c72982450652419c0d0867b033a19f433b85e318a60dbc6b88c4906e619c48028db10dee14348558c4d1e8633e46638621070a348a833c6610d21394e86b90571b62398c07386f706de0dd4629868f0bbe394c3488323033a068433e867b087a19a4331868d20ce35c475a8c490cee32fc5c18dd11a4637c45f890ab215e3e2a833d05721ae394c348819d0cfa068433d843d0d1e36c437b837506ce342433b906708c2117c1fa8c0f203e3da46008dd10c42348a833ce6320ae1a3c33b86630d1a19a42ef80e720ce3e2c6f85067a1ae398c82b868f1ca61a4433b819d0cfa068433d843d0646177c6d880e706e619c437b836f06ea0d9c6298d8920ce32fc3208c011706374460c8d231bc22ed45f88bbf21562c1c7a086751e7a363457e8c690d0a130c01e850b0b8e13aa857cf43198d394e32d868ea0af19bc33f4cf9889a0dbc1ba8367180233e45e68bc31b9d398e86b86f706de0dd41b38c530a1a19ac333866f0cc21a34347867f0d220c9c6d8819d034219f433d843d1cc641f41cc83970722348c64e8cd117e23b1c846867720ae300472983f51dce3fcc857868509723aa282bc6770cfa1a3460c8bbf20ae0aac77383f5198e33747a18f0b1892312c6c4505799a21a347f990af1d55398e337867f21ae198434881a10cf6067433e843d1b62199c347866b0d1a0c9c28686f706de0dd41b38c530cea398c82b8d09175e30641c28bc11a462fc45df86771ec60aac77383f519ba3c2c62580e31d693d8e668868f0d1a42bc7f98cf31daa1a1425c9088a0af415c2cf8bcb834219ec5e58f62a0af300482b853f0b3d398e37b85490a9e0e4c3428e6319a2348a82bc1a10cf630046e88fcc9ec72f246a24f4f9e9e3d8a70cce1920ad3fae7f58c9aa17742ec7354fdf9e9e3f7a7fdd0bb1ff52f1e85d8bc69f673fac7d94c3b9fd6386485d8c3a9d033d3c7f58e191d0133b67a78feb19d934a67f58d289c433fac7104d2f9fd634ba730cfeb1cc1323e7f58c8e984738646114c259c323092643d0bb190d30a670c8c289a433d3c7f58d209e3f42ec78f4e5d9e9e3fac72e4e7f9c3239fa6d9cf4f1b65310e6218f4f1c3d32567a78c43192943c67a788fca1df38644db50eda176289a623cc47116930e661c8886a1d7311c45b50e99e9e2402873cf4f1209439670c89b8a1c738644dd50e1a17628a286fd0bb1455437661c88849dcf33a41568ee6a1b72adc64250d99382137c4df4fcb8202042460150c3803231a278bc2a31e2d3fce7f98e4a9e771ff479d90c298eb33a463a4e1b88be31326c6c671160e36325f5cbeb1c35435e33790d70cfe19ac3308fcb0d19435e33f80e31d89429e5a28cda963333cc5b08db6962f2c5c58c8df49e7b42040828eb90dee3b9a71fc05f1c7d40ae85d89d1139a279c4fd8c9f15ea40ac79e8a291812429a6cfc5dd1b3d43563e486cb0f9541464e389dd209f42ec8274c5d8bc231726ebce5b0ced413e4fc904e9f8f30e46218c471e9e386485d88b51c4e241448f8c951d0a39fc4478887113622c47348901123639ec7388e5f13763c6c64b8897115a328447e89171cfa39bc74389b913a2279433a8fc71d16309c4db89cd13c227f457a8dd7138e2e244ee90509f8f3d3c7e350d38cee34143798f089baf30e46238c43217638647a78e1f116a389c482891f1d0a39fc675888f110e226c4588e691202246c73d8e711cbe26ec4e789e518aa19d464b8897115a328447e89171cfa39bc74389b9139627844fe8c9f2056) (ReplayFast.packedGroup 6 0x38fc5ff81571d9d302e288834118153b7e3428edf1daa0cdc88c4c6ba102314c63551218ce615dc1b88ebc9f073e0c33e50bda17a19da88fc67317422e941b28fa4a04f409c33d8f4b0ce9447608b86749c8715dc7214f3d9d1e3cf288dc671006a006469c51198a0e359288bc34306da366288ac6851b5243fa889c67d1c5a30043198f009fc7103c7f14fc993a23f227f3c68d05163f9a7bac6610d21319e21e867b0342319a625cc530d1e36dc6258f749e731a3410a8f389dc3111c7704ee599d22d147724fef82ae3fba888d09308e1443e6748b451d6d419e8338c989cd727dc64c8e951b6630cc7468a7b1d1e39ac7364fdd98523f7287bd033198d327664e8676975f19c40848baea043408487b4e4d9c9a19d2735ce93185227ca751c2231d45320e58180ac963b2c746c14f3fa1ba43bc48f8d331ce2397c6218e791cfe22c4734891b1a6239bc65f89d11ce63cbc6ed8c931102225c4569005122e3a447458d43139a40ac4f38df11e7e3a3c8848c829917311c48f8d331ce2325c4588e69123634c47378c2d188634ac6118cbf13a239cc6478897115a401448b8e911d16350c4e6902b13ce37c46458e8f204e39aa6f0c6911c0243d46f08df8995f40cc7a68c25195d443626990fea2171a4415e8d66971333a475c4ccf806e315a87fd0ff0d0942fe82386749c0f381c33e4de99bd22ffa848c5850b0232dc0d586909a3310f47724b679dfe2d9c7254fe597fa3bc2708ccbf1a863842657cca91901312e1dc8c4a9ff73fec65750dba1b632ba642cc85195d38067008cae99073a34641905696732c2c7574fdd93f232a2657d0f9195d2dc645890eaa1d3220461c4c7f842a31fa873d0e70cc21a42873c67521ce43a45b88fdd0cde2ce27eec66b21f2423433c8fdd0ce23f9465986671d6a3fb433b80611a3242048488c4d052a42fa5b8cb710cde2ce25b8c6750cd63f9487386850cf243a47ee867121f2199c33b8b71199e4246346812f2082396275ac23d1fd70b746794b7199660a545b88f711a1233ca874c67921ce0ab4335868ca1cf199c3474fe59fca19843484fe58cea199c7f2868521ce43e487486791d860b6c68b866b0d1a0a2c7f68ec900c20ae472c8d189fcb43a487c8cfd1fca342434390e91fba19dc33885e31ee143a633c90e7055a19ac3464ca99e6232a27d3c50914d643d42c88fa6a1cf199c3474ebb914a228c81190f6967343e459c867ea0f30a5483c4dc19b82178c34350e396aa438c75d4df39ae2362411e824b1be5395e72b868ca1cb373412590e4987742bc61d50e5869631246e68d89047a37ca871cc491899387670e867897c319dc1a58be09f131f243e590171f11438665985e119f9437e33b8e2b1c4f42ac6264fe1996617846db4fff9a1208f41258fff1fc12f865f086769a2f08f468b4e199b6e2dbc65e4c29985238625f0cc4d1e0a2f8466e505da0ba133c66e4ffb8d223fec86d4ca7915a38a48118f7921ad3c661588efe9bab19ec34682c31baa3602654ccab186629ec7368c359d2630d46544f339e663c62876cbff1f7e43f2732c21d0566392a78fcce919ca189c764505fa0be3c7a643cc871cc93c7e78f8e649867321c6194ca9995243b2875d0eb194d311e6238e26a1df43ac7134c399872227264bcc391135437686e889a9cc3398464b4c8f991e325a641ce6119053a0e74190ee995b32b486f4cab99564382616cc2d21c530ae61590e4994f329c8734e279c4e439a652cca521d139a673490e89927324c7f54c4b8ce6312c75a500da11a317a6f0cb591bc12c96592900c9c472e8c7114c45973a31125f3cbe70ced38c671886789aaf355c33a4da38686368a6c6cd8d0d19394e729868ca14b0c748524fc39f8619fa5eacbd521213fde7fb868c998333a46604f639ec61a3a878c6670d1d3fce7f9868ca13733a484d4dc39b8619e2706cd091c19426667490989efb3df45ff4fc993ca3f244ec4ca3994643c264fcc9f21bd397e72f90e29c2327344e389cf13ce2784827c9dd209d3bd67cc902a99bf337c77a8faf1c2138c62428e309aaf04146ab4e059ce63cf25bbcc1d1cb5376e6ed8b771c092bd66108dbc9d0f3a1c8714f2d9e5a185a62acc5515ea2e244fd50fd8d0e281487e4da398920d1c6d18686a2133e5c60091078f920e3c3e55071998e41c2613cf09091a3ae2650cc81181f3db460a8f4c9eb719f44a78f5b1d16303a7d4cd091f513a1e7388e5e9923311c71390e7123e310c6998e791cfe43747978c911fd6220444e88b11cd243a448d8d311cde3a1c87289d11ce6225c4568ca121e2245c7488e8b184e43bc4e6902b13ce37c47478e8d1b6632646418c8f1d2e1f243e5838b071a399a882cc8f184e320c8778c991c3f273470f50fb988e389c87390dd1e5e32447f58881113a22c473490e912421f8c6ed8c8f190622644568ca121e2247473d8e711cbe438c64c8db3123239f47378e8721ca40ac8778c271d163a446908f8f124d2d3e5018b4f21f539ae6478e6aa2071a1c5028fb12055374e43c8dd310ed37be4f789ed1f3207640e98deea20332447f550ff9daa1bb475550fd9efe40aa60bcfbf182e431287dc9ed20553f1e7978c911fd61f8c0478b490f9626fc7e34e1f9c3e37c2828c685129e437444d90eb0cfa40dc4588ca721ce247c6998e711cbe))) (q (ReplayFast.packedGroup 6 0x10f46248da31c5619c401a8e49043a3624823908716aa08f46868d5f1e2a32c41e18db9184d362662480d71b1209346644da39892439c33e86670d1e19bc33f866b0d1a19ec33a867721f23b147638147211a42545ee843d18a6019c0328eb90ce233a41a183471b46370434380c51622426c67990c11a1a438c6b78c7f187935c6873867b0cfa10f45ee86771ae238c4589867521f2199c347866b0d1a3b9c6e090ab189a312485090df0ce2041401a817118d23ab45918b0b0cc231b434881631d6a3c947dc86871b9a43941258b43051231ba6b8d0f90cee199c347866b21ce19f45ee868d0cf610f47738dc12156313462490a121be19c46b883c3229e11c26b8cd891ae22d4c85f514fa1f2199c347866b21ce19f433b914f17ba1a3433d843d1dce370458986852142437c33890ab189a3ea484a8b27081a101c8888e03175218445d88c050cea17145f8913d20d2167c7548ed5171e2dfc82e4e03a1ce19ec33e843d0cee2f74701911121f2199c347866b229e1a347738dc11626428486f8671215631347d48e5718924254593840d080e2f7c602867517e2041401a8171015a37cc7ff838f196243225efc68521ce2f945ef90151c663ccc110821d0cde1984762850f0d22167c76a8eb517962ee46f44b138cfa19ec5ee86670d1e43e4335868d21ce10f47738b1297d72fac6024b139fa219d27f2c00d1d5d3cb67968c7497f72fec7f250a198a6019c7014b278cee37048558f08a22344447015155890a35742384e319aba38c25eed0f90cce2f74335868c97bb19ac873867517ba19ec33e867707e619c4347843d22aa3b9472482cb164d3b962428d5d1dc92c9e33a913921461a1433d867d17ba19bc4c3894f124e19dc81b88bb188e1a3c8aa9135123e34cc7388e5f192a34ac73f888f21ce0fd41548dd321ba22c4734891b1a6239bc65f89d11ce60aac56583f30ce200d403283ef1e9a3b1c0a4908d1d8a2c9c56a8705156e42048348e4920b642840568a77059e3cbc58986611a021a447008df9190238bc59b82dd1a2e08f47058d431e9e225c4408c931bb642bc863825f1db62dac5b78c029c173efc4eb86850cee43b48958e0b1e8643dc8274e2f8cc21a4405690a120b61f8c33889270cf62ffc717903f160631240228d350d0e280c25e85e31d4a3e9c2b48f3ea2ab2b2c33a90e722722f7433d867d0cde19dc1f98671006a01941fa83ef1e9a3b1c8468ec5130e425456a8705156e10f46e0915514ee19843488e011d6a37e46409029042a087467c8bff1e5e40fc6ed8c931c8a3b24672860717f2331c7d58bed17de1214777807f015939163478eb50cfa19dc81b90e707e60fd445d867b0cea42544479081129e249c1668305061a34047228ec314d209343438a0316c6115c242890d1c5e322c065881696c7334433d843d1f463f5c5b18fd31e8540a687383f30ce2019433d90291f25455601a80650cf6439c1109069205302bc7258485070e40a25eec0e322713ee63478b450d1a09347dc81c317fe3ebc5a1511d90ee447443c4bd797ae2f74813515397a62f64813512b939a44aa717cc6920b638bc05650958942425289ed13d22a3143c3424ba186d62e82605c43918153996732868c9e772e7c79d4f9381c6439c7c98674971719d43388035067531de3478cc318ed3ffe1268ffea1c72d448714b2582562c92767cecf0cf12e865d08b8a9f4f3e9c3434df39be619ca605c3d9181531066208690a25b44b43384eb59d6a1a3a83cc23920f1345e68b868e99bf337c33a4e23973a388a622cba11889432e67490caa14b4294347514f8cde19fa79dcba31e753eae5f78faaa29b3de433a514b911e325a8a4cc4919dd451e0758e4ea13f427c34251459efe4132735d0231f3239aa8a1d07d1e660e6c0524f3b9e7644cc339514198622ffa7f4c19d1fd135761b78d5ca27f44fc6404d5d9aba19ca89fcd43209d44f60328ea29c0b27446a18e04960319fc0d08ecaa0373cc46558c3520352c165828b00a1e71a3c6788171048e43ca89dce8f1cba3f044a84f939c923e4a59ec67306962cf289cc66f0cfd408e8118676a117422c33b4ef58d0e281477a51378fc63e3c6945135968a2432899c7fd1eca1fea898c67f01d60c8c6a6512fa09e3202896c1c300de3ab2827c9cf138e27948274eb3838601bc759512b93c6278460489c6a25301f46d0501d8d1a3ebc80e8c02969f08e45a751278a8633543424ee1a2461a4279ac68d042a3cd271bcd091986192c6794feb8d1e0c747f550b5852e42d25c5c67d171638dc7168ee0a20b19f47e09037220944961a58ea4a24719ec87c91230cd637fa620c2551881448e891812d0cf643e4337867f03423b2a891d1230cde19fa891c66b0d1a43e433d82bd1c96068468d866f012e3b1282fc6570caa343269bc2dd047234da600c6731802158c7d24dff9bfe1a3267bcea71b8d419e7979101192e22c47348881112e22b4802891d1a6239f449389191b663e3c8335105929e3cbc8808c9716e222c473489211102225c4569005123a39ec7388e5f192a3a1473f89171cfa39bc65f89d11ce63f2433d89291f1e3d3c74b9104a1a7434c5eb8cf699e31a3c6788cfc99af19cc7168cd69bcb37947dc50c18d1e430467e50ff9aea43fa749ce951e623a4c7368f8d20bd44663568cb89d9f) (q (ReplayFast.packedGroup 6 0x335a7c1cf831b7d419e6dc9066a227444c6df4c01a2723002882cdb9220a36fa899d1331b7d329e6dc8ca697c32f846df50d79b72435a647cdb9191d44066dc91009f8f36e47e350fb9b7243ea828cdb920a132466dc8c9095fb36e457e50d1a1a236fa83fd13920fd43268648dbe9e6f3cdc6df4b1fa2722c7a622cc451b7d404e8098dbe971b2e346df4dfba27237ea6d7cdaf1b7d418689c90609dd73bac6df5063a272418a687cd0f1b7d33fe67f8dbe970f44e45c35025a04a36fa81ad13920693d7e7af8dbea087410c6df4f7ba2723dea627cc4f1b7d40468088dbe9f4b44e47d25009a01236fa75ed1391d793d467a88dbe9f833f046df4f85a2723e125c2d13917093f3e7e78dbe9f6736e47d94f59a2723d62720d1391c813a066dc8e8099db36e46764d299b7234a2710cdb91c4134be6dc8d2e9a4336e46904e5d9b7239726bccd791b7d393e7278dbe9c5b38b46df4bf1989e36fa6d4cda91b7d36966d28dbe9ae744e46b94d5b9ab636fa6a3cd471b7d35a689c8d689ac744e46b14d659aca36fa6b0cd611b7d34b689c8d2c9a2334446df4d13a272344a685cd0b1b7d2ea61a08dbe9c070cfc6df4efba2723bea670cce11b7d3b8e89c8ee2a2230f7c6df4b27869636fa7d4c56b1b7d42fe2b18dbe96a715bc6df514f8ace36fa637c5711b7d2d0e1a18dbea1cb0f046df4dcd86fa36fa7dcc3d51b7d3c9637c8dbe9d6b0f746df4c6d87c236fa86fc3bf1b7d42861de8dbe96270f6c6df4c3d8dea36fa6b7c36b1b7d438e1bb8dbea1830ea46df4b11873e36fa664c3b51b7d309e1db8dbe99630eac6df4f15877636fa5aac3a71b7d421e1d08dbe9b3344e46cc4ebfa2723afa823d1391d7933366668dbe99ef33dc33c4f1985123c62787c0352172315a582cf330a8e392a790d1391e41369e6d38dbe98af454462b51259b7e1a1c2f19124987736fc33b85e30696313271ed1391c7a36fa5eecea717b9375e21b8ecaa0df401465188bd206e326283ac2971805435633c8dc71d863fc4753818f1de1451e6df8221228d2ce619480eb1b812db60758dc097bb10f465c4b4b9b0a38d45a58d92a18719c41108e4b0576364c8618bfe9da712e42ed8ed29a4b36fc5d28ba71a4936e689c88149b7f19cc89cd1391b7e1a44333868f1b72197c3464dbf8cce1a3c6df831d17ba2db26dfc66f0cfd30ae79980a8961f00dc0544c7183363702598c327165e2cc41558fec987f19dc1f78c3e95eb331c57a8d009dc319847704db9864e2db45ee86610d213366718867896bb22ec7344b578cf236d43568e1ca22f445c3394b5b8cfe067418e8eca98cf0ca46734b699cd2329445e9037115944be55b8bdb20663d348974f578d0a087c1458f56a11f423c0524c65911e225a6c3cd87087a31926acc5090ade356263ccc4d17c634127b5d08d086e3b32873cd5d21ce19cc629836d1ed5349e693867a96db038c6e04b658d1e1a4415c832105be32f45b28b6d0cd636025b6c69106421a3c16f8b6d18f22da4156867918ce370467482b9197a2d9465b8b5b16ae038c04f8b5d0ce6340466c9081211a19dc6dc8eb896bb099c799907d0cf2038c8a8809f0ce6167c680858b0b0a42046858eb896d31a4415c83210d1e0b7c65e8b650cd63b2263cc6910642370463c869105720c8434782df197a2d94051866b1b0131e6348832118f2372c33b4c798d1e31e434882b906420b7c65e8b69053e2d945ab8b5d16da2b547b68c71124e19ac43b80e30ce63d4440a910121d2220407487e30d220c8416f8cb7161e41f44a88cbd16562adc7008acb1d922cec6c08df919d20ab489a8b41012e026c04f8c8120861f2474b90d7113222cc875891f1a6639c411189d7137e25446218d2b184633ac34286791e66312c53b88150ce621dc33b88bb1ebe39a4857891b1a5e34c48028e6f122e30b47488e8b1856272c4f086710ce626fc33789871a86413c53590f51f7e16441be8c451b7e3af474f86871af631240e38b3898e31a3c6258a7701c6205433980e90fc61a4419082b905be32dc587907d18f2254465e8b69137e2db443b829f16ca2cac55b8b5716ba31c456a8f6d1c02307c86a90750316052c0ad8679121a19ac5658b3b1b023ce46fc8fbf1f7a410c799915104462ffc640859f0d0a275c837866f0ade32cc4c38a051176181c2e38fcf111e375c61d507582ea384c83a8af91af531e634882b906421a3c16f8cbd16ca2d5c5ad8dc118f2025c3358d809b7f36fc5828af9160e3c3a89dc68f052a34fa61bcc3721ae32646d98e8d227536260a381a51d95392621e8cf69c571a3c3848ed098f334ec63c8d829fb71a3415e8d951b0d312e19580eb1b8319bc76250539a12414a584c0631611381e2248e069ddb070c1238eec9b7334241e08db918993e866298d5d1f4135466a8868e9c331a4434782db1c31368e14b8686a2a3088c8a84eb18552300a837c6910d1e0b748374d038cf238fc6814bdd834206745ee4b09989205c45858b0918d20d0c7584bdd97ba038c89c4d71a1663bc25eec6670d1e2f74873867b0cfa10f487c866b0d1a35c4242866f0cea19fc7639095211a19dc6d18c4d196637042f18ce9168a0aac3438eb9049a314c6258fdb0262416a6d1d0e70cfa199c3478d710cde19fc335868d0cf619d433b90f91d8e423484a848517ba) (ReplayFast.packedGroup 6 0x3da4347866f1d8e41f466b8fcd8d0e426c8538d509c6710f4719907a9f3736c424f8f0b0c6e3e6a669c66f1d952f2e6e68bcb19a63f346854e2b8d1a0ab47644fd782f63f5a705c90f2126243272dcfc90cde261c45d86771fbe350c4e6912b1faa37c472d8db89da317847684b37966e382c1568e989c172cdc19586770cde382c673908d1c5619c462e8fce9c572cdc0758221198a19d2705ceb51c1537666778cc91e15382e6ae8e0b166e0cac33b866f212631746ec8d0920a636bc7ac90471df638ac3478671164e198c3438de71602353433a8f57189636c40ce8f9d198e06846ae867508ae3d643388efb0cfa369c01a911f208e106c2279081164e1a1c8498e2322263a7c81c806d1d59312e6258b369a9b330c7058b37065619bc8498f09091e19f46a6819d04d23a6c725867b05763e0c8aa4b01a12642346e5842116023a748aa867a9bb32cdc195866f1bb242346734dd99c162cdc6ec82bd0cf619dc898867d171e10f4242832b18ba35746468687164e35a46fd8f4319de12247118cc6991b2cdc6ec9131191a312c59b86771c160af433d867d171e10f42428cd11aba0cac6d883051ba233cc89086431689323633b8b37226219d47058dd9057a19ec33e8b8f07e619c45c08c0b087a1214668832b18ba35743478663191a3bac6d88d231ada37445ea8e43070615146638efb0b8a0ffc5f98d651926427a775cc4b166d44c6705866f2261376659b832b0cd63762649c6771aba19f460590931e262e3c1fa8c9307020e147758b7d0a0e42242e28f450c0e42342108d57208e36645c38bab1dbd422633b8d5d0cfa302c8498f13171e0fd46498385087a33748448efb2002390c75450898cee0fd466e8d5d212638b484484211e2a181c2708e9ea11319dc67791211b961a3c6a88db12111324e6498c050bd617b47754c938be617d4775c3831dd635946cc4e0b966e08847054f13887e0fbc8aa4b4588363bc2705c677166e0cac3488e0b168a317433a8f1301d6312c8558db11f9e324c33886851eae331403680350516313424282d9089e43ca649c50f20e633942e48dea9c17196c3474f138d223c4c33d4f0199ca41ca71bce371e2a3c02789cb371e260ab432d868e9e2719bc59b832b19ce423411086770cea197c62e8f1318f742e463d4d17894e35828a4c67707ea0fcc8a98dd319ba45245d74b378cd61a32717c8b11cd137a633086909cdb3cc47364e33a12611c280acc531aba02927ffc59d1ffd30268048f5f181219c27ffc597208d433e145868519ca19dc0d082bd063e095486786871ffe32cc2f08d3e9fff0a2c342850f19ca068415e831f20e63104333868ea19f19dc59385e30a1631345c890730c0e0fd48674afb95fe2bec0c54aff96162bfc69c4b818d0a087c5c04c099a9208840758d849e371bf47834e739ce63c6c60489ce9fab2f4c8974dab8cfe03ac6d54fdd967a3662885ccc707de17c48854e5da0ce39bc65f912b1f1a3efc842903f1cba3a047ee50579a6239f449389191e96415a884d1091f1e19ea635d08d18d6313281cd0391fa92e06342828b18b1335e5938cd69ffb3ff45c04df3925205dc4934bdf84720b9c7f04e578cde19fa59fcb3f014941be7378e7712a23a4483789169b3721e443b911d1b352dfe5938b531d7d2c266c78df49dfb1a443838efc975b41f46384b8f887a424c8aa4e319c6219e2687c87910ee048c33a4e6d995630d47364f67810e3d9a7c6ca6b14d2098c7c686909e3f1f2404487caa0df38a48374cf5806a33d27f9d0d7193132a68198c249727253c45d90270cfa3f0474b90d70cee40dc64c8db31d1a3a3c7408c25185e40cc6028b931a0939b67368ca89def01b40828b4502e13ade33c83f321c63ada70dc677164e386c58f4eed9c4222ec33b8e29200a245c7488e8b1a8627346f88e8f1d1a36cc64c8d2922a6396a82bd0d720ad3fbe15c82871bed347658c904a995332a468e8c869a93022c7508d93043a341e1238d06961f088c5874b1d963a35227c1ce071f05434e59390d29b1f2c8c69c4d878d2232f46c38d549987330c6c7868e9baf35443434dd18cfa19ec7078dd1070a43245e18fa4a1e7334405280af02fa1b247074ea99c6e1a3a849d0930cde19fa849d0930cce1a3a849c6610c9a19ac34690f9212611942318ce90d2219dc75482b9057643cc8238d091c1a33cc6598305189a42346eb50f398922c9c5a186870ce2354416d82dd205a43cc6018fef1dda2ffa879c671205a043414b81c521e63bda754c6770d223aa4326866b0d1a43e422e909308ca11442318ce91c963fcc7648f1f0cea19bc687828919662e3c3388035020a2eb459386871aa21b6c16e8b091bdb1a3410a8e6517fd2eb667490471b3231347838d09175a4234806848919e638b45808bc105b637b25c7cf330cee424c2328b431e423f3c6cc8bad22a210e421a91151c593aa6326909308ca33a475486610d213aa633e867720d3354c58f8686a27b32cc20f8e0d208d3eb67d68eb6967b2d0c3384cf799d2114467b8dbf9d4e446261bd0f9215536e66dc8c371b7d35666ac8dbe9eaf3d5c6df5139a2722cf288bd139222d390e7218dbea26f36e489b4f659eca36fa807d00f1b7d445688a8dbea23f44e488f5121a2724482605cc0b1b7d3b7e76f8dbe97432e846df4cd7a272))))) (q (q (q (ReplayFast.packedGroup 6 0x306c5aa90bf18da19d46708671006a37145b686870cd61a346a482151b263442670d0e319c1395e72b866b0d1931b66ae8eb51df5395e33e8e5718da066c87c866f1d9531b6337867e9caf43e433e8e5718da1a3c16f86610d21453e0848f4698db19f46368e57229e1934878514fa29e3b4416f865b0d21395e333866b0d1e2db43438e570cfa354489a8c43055a0aa41558ce90cde3d7483e8ad5130e066c846895120c63cec79791010cea223c7a58c97110222ec44b90ef11662d7448f891b1d0a39ec73f8e711cbe39cc841908107e60fd482588ad200a245c73e8e6f197e3d9485f8cb112523a447458d43221636f46bd8159180619845b2510b94ee2b2c55b8b6d173e19846f04cb1a17e418c1f9867107ea420433a867d0336306c6588c21221640246fa8b730cc24162804c15d02b605dc0ba900917fe085401a8f0f196a02a43038c53084a411a658c6750cfa418c60d8dbd1af6056c0ac8bff1f5e3ce26bdc6751bea35ec6588ebf1df63124629901318d234045908fae9ecb1a3c33e819b1671420e3478b6d0d0e395c33e8d51055633a43378f5d20fa066c59c867d0336418c60d8b9f174e42fc8418c531aba404c3308ea11aee02a46718f3322a2167a841c67d173e2e8c77d90831ec92c5e33889ed1f323ec40f181e1180600cc0078b171df131b663686610d2131b66618c6d16da1a1c33e8bc317a22d5c831832718e241f4790867118363bec6ae8c531a92190c6a882a90556066c15e8655197a32dc5958e1302b62ffc5a080a9202619d25abc66f0cfd384e6e08df51af62ca458d8af9031603a47095063a1e2418c33c866f0cfe0c9c1568b570cfa2d547e286391c4e3dbc6d88d729c4f19dc7138d0921c2437a6b9d0630cf22d5c33e866f0cfe0c9c6e0907d1ae619c4036867916ae19f4337867f20c60c9c6e0907d1ae619c41568fb50ce93f16348867916ae19f4831866f1f8a41f46b98671055a42a433a4b57a0c619e4156866f0cfe0c9c33b8b5718e23874338907d18a62d0c6da8bc5208d36d633c86770cde19fc8318327055a36d470e8c7120fa3f72831c66b0d193d967b28d7a9c4f19e465c8dc718a61ab459e8ee2a1bf19dc33c8cb91b8e42047ee907d21be389a6b9cb55217e35ca7eecc530d5a3f72670cb43187931b6333868e9b8719bc0cd8eca987b2d547714b6d96da30f40d086610d2130f6337867e96db43c45b6866f0cfd2db687c8b6d187a43e43358dc30d1a31b46ad867517462e9c6708c1b0cee418c59391390ce2143471e8c5320263524615859e9b871a3460d8679055a370c79a8bff1fee19843484c3da1f219dc61e867d0cde36647ae4c3d96aa30f26cccc6d1b3219dc2f186790cde2e7c5d18ba720fa335c33e814b1c7631ac330866b0d221a3416f82ad0cce3542635cb270cf21a3c635907e9b3336645aa8c3d0ced366633e8d5d17462e9c33790f90cee44e483e8f5c98db19dc6368bcf17462e9c6708b0c96af19e41568b569a8b225c44c888d1e96435a636cb2717462e9c6708ebf18da41f48788fc30cc21a4261ecb2717462e9c6708b9f187a335a586cb270bc614346e74ec7864e1a3261ecc3d1dc534f6156868c9f3710f46698f9b1a7a068433086909f3710347cd4d3d924e10f481b8fc11e5e44048a58b71192a22c46698db11a7a19bc2428487130e3b1c3f1888f0d1a2b2c83e8b0d01d603a47d98a77112e22ec5bf88ad16d240143438a05124224746998d311cf239d473f8e5f1ce635146618d991ade438c6e6845b173a43144868d0b122e306c7b4863917922f346968e910d1e2b546a886911c0227bc5d48e031cee0aac0ce81a51bf232fc7c4894f1e163d3c7e48e97080a350c4fd89cd2056327c8268e8f1d1a36cc64c90d71c4221e443b90af08ea10046088c0d0d2936666618db11b323c2c0ce86610d212e7633789871f82223c24287e31f66225c33a84871d8e10f4871845b202624343338c53111e334c6d88b9d1e1606743308690973b1a34347907d01d62dfc3438cc31aa20aac1548ad5206e3f04797910122962dc44588b69124234cc45688bb200a24746988e751cbe245c7488e77197e3f248838e97174a2e748628c951cf239fc7398a0514ee2b2c2058493129e3d3c6a189cd225627f464f8fe51b6e0a5455b914d21ae32646d98e8d1d1e37c486d905f15aa2e945ce90c5174628147008c771bf218fc8268c811e5627bc5588aaf0bf631ca7f2c94f0ce22e945ce90c5183222ec0758a7701d22c3483e8d0904723afc5ff8c49207e388464c8db31d1a3a3c6f890db034a417c7008df9209a27b47d881e11fc936666cc8efb083634246378cf31abe2e226a2ccd31a8a19843484d3d887a334c69e8cc71f563932589d07d16263b1a726c3f30ce2331c1fa90810cea36c401a8e4d18be33947eb861d0d2206747858417083a1c143034d3d8cea10f46698db11c66438c80986711a7a3bf462e8fcd17823dcc62f81050c82336a77ec43d1b62351424f869119ba3eac30e8efc9a7b10f46698db11a7a35146868691032619748534d3d9c66438c338867519a631747e6860d0c5a336c3488b371c2a2f2c5db8d3d189e31bc85c859ea14f1a3c3378ec720fa2dfc3438d5119d2429a5dbcbb7176a348a7e6ccc30d1e19bc763907d16fe3f3262eccc31c6637346b78cd31a16) (ReplayFast.packedGroup 6 0x3f244fe826b1902315464f81ed13ae27744fc90bb1cda3dfc7c48b9299f719dc2f0868f0bc61a1c1218cb319f63dd27aec66f216219d4346912304420cac07586770cce1a3c7ae867d18ce32cc2f186fd0d0e090c7fa86791ebe451c21e86711d72302401a8d852102060468090cf1bd1319e85886750d1a19dc075832b0cce1a3c110912318ce3d7c3388cf51b0a31040bf81830b363dac65a9072a24742c433786750d1a19ec333868f064e448c07582210cc21a446208daa98cf42c43468221064e19d46338deb055a423463d4b37a162243c59b890ca0e319e42eb90711b3d453e1548289229d322658790b10cea1a3433b85e3140a1a1c2ee8cb30d1e0c9c56a88bb111e19ec7a590dd21de1f8c7c78c892202220444b88b31cd2248464a89291a6639e473f8acb0d2238040d082bd1bf2370c33e894f1f8240dc7388e9720ce22b472f90d71cde40147398c99197e36cc7e4891918aa3a447458d43225627f464f8ca11b2a346c7358d1f173237fe1548dfe9cd72c3c34788bb156e223c16d8e6b17462432650d0b10d0e1a3c1938ab71f1a34dc87e82a91941370e85886750d1a19dc2f18687064e2f7c6e15123a1621a3433d86670d1e0c9c33a86610d22068415e912305be2d946e1903b1c322c646304dc3a16219ec34683271b860af40d08d951a36360c096815b1e722cec5ff5123a1622c3c33a867b0cce1a3c330869122461a3419382bd2146275c5658ad51c0237e453b88bb111e3d2c86e90ef0fc63e3c64491011102225c4598e69124232544948d331cf239fc72b8677156e19f44a78fc1206e39c474b9067115a397c86b8e6f200a39cc64c8cbf1b663f2448c8c551d223a2c6a1912b13fa2da47468e8f185227e4656910514d229ac7c6858b04ca36547bd8d1b0ce2044c01a8d930152087472e8c811eda0aa47705105a1622c3c49486750d1a22ec447867b1e96437487787e31f1e32248808881112e22cc73489211a66253c7388e5f0cfa3f0433b903720ce39bc65f8fc9115a401474b90d7193236cc48c8e911d16350c89589fd139a325473c8e7f1ce6199c3478327057a428c4eb86851faa441480d51238cea44d4891501ba1622c3c33a868d0cee0c9c33d82bd2146275c34281a11cae24a455b8c8115622abc2f7829d205e19e44868cc71d1a3a3c61489f9195a406c61290191a1641d475c8687140a45147ed502fa1621a3433d82bd03420c9c8178e2a96d342c43468691034241f45b44dab9b56362c59f8e529b5b36b46cb4bbf915a2efa587c66f130d42c6337867ea04b37346b790c49c3f32647e48e1e9cd72d647358ca09de73bcc33d4bbf9cfa2efc48b51178cf219dc5a19117204a0fcc2458f1a974333b47474ba5974a2e82620c691057a06846208e98999f333c8584f1b8cee3c6c7604c239f523a7a616c425208d432633e90c91792358a5b4c66f0cfe0c9c6e050cd97461a3a831c22120c5368e1fa83ef20d62c9c3438cc718420fcc33890811b4643325aed1532066435c4e38c9913ba36cc4fc8e8d195a3a3c6128b5c9b470fbc1fa8cc720d630845938da3180543ae7979101192e3a5c6478c65116643ac48f8d33129e39c433e8b69123634c47378c2d197e3f247a78d43225627f46218e79184639cc62a83ef07ea3d341f990370512374c86b8c991b663a347478c2913f232b45ae8c251d0240cc8638cc718423eba5aece6d190237e43308e00974f0774788512f8d0a275c89750638cd61a327f9ce971fe542f65a185dd217934165a18d049b8b35748304fa59f1e382433d4ba38cde19fc19382ad1aa1346668c86789a0b34141f8906b99ba367c7824c678cde319c33f4f7b96863dea83acb271bf541e616e907920ea0c026cbcd9720d5450611c8daf22813f862128fe11a12411a6bfcd7f15fe34e45818d829caf395c33b4b9f973e2e8c05480a718a641f47d24e579cae19bc33f4b158ce2057c00c818b162a34e272bce571b8a41f48318b9f17462e9c5ae8d5d18012d7687890631cae371407590bf19c219c45d1907d173e2e9c6008c530cd61a345ae82bd21f2306c6ca8b0f0d0a143c5b68bc90b3e3ccc05480350ce92db65b68dc501d642fc5cf8ba720fa2e8c72b90631802314c335868d19c219c487c8b5d057a306c6ca8b0f0d0a143c16f90910b3e3ccc05480350ce92db655b8dc501d6418c72b8b550cd61a3487c8b5d03420af460d8fdb174641f45cf8ba71802314c85f8ce10ce2365458786850cce2b5428786611a5a2ea462480e101d22db43438f031a1a3e146a38407080a106c45d8f3b1c963b24582809f19ca167c3038ce30b0615fc78690071a960a8c1528c0716f6307434990391caa00547574f3b8cde261c72b90371e763cbc88087e31f1e3a5c6478c3916e235144598b69124232544a78e851cfe22b4802891d1cf639c472f8e731c0219ac5658df91746371483e8b9f20c62e9c0758c0118a61a3485f8ce10ce243e45ae82bd1836365458781a11fb634b45d48a7716da431489a82a905563b9c48b84731cfa24a458e8e6f1e9e3db465f8d43190237846cd90ad111a41425aec6610d213b4601c8674967f04c459f505b95623d826a4c66715a937168318e57217e33843388b5518da306c33a80351b8a36b46a48c5320b62ffc10e866b0d1935268788ba31cae2e7c8318ba71802)) (q (ReplayFast.packedGroup 6 0x452c877867721563a64732890d123e325444785d70bba409c4408897116639a448d8e7b1cf239fc2f08cb30cc21a44852894f1ce2397c739867d206e1f8c7e090671cde32fc7e48c55115a401448b83211fce275c34285e30d0e34dc55b8acb1c022b546fc86791ebe19c48a78c0f1902281453b8215043a2ffc7c4903f19da34847448e831d1e44ac4e68c2913fa37c44fc8c9f204a39b465490709ccb42c434686610d220c8433a8677055a3f9c342850f1cca199c7288c2116b20b6c63790cd1abe3b0c7b88687224a32cc5b78671164e12e480784b71ffa04140368ef71d5a34d45858e411c963b6c5a68dec9c8319bc85886750cee3bdc703806d055a0c8466882bd1c8241f462790971a22353c61b908f1f1637645c88c1b08ae2fac7794e41a16219d40828677208e390422d8dcb1f464032728d0b10cea1a3433b86610d22399419082ad1fce1a142878e0122462b2c56a8df91ca231bc8668ec31ee244943438cb30ce22c9c25c900f1ffa04140368ef71d5a34d47038b231f5e3b2470a8d0119a242347c58e4119de115c6ad909717ea3f5a728cb0f216219d43468677215619843488e6506420ab47f386850a1e29dc45d91231ea244048a590ef192a330c16e82df0cfa253c7e09037116239a44908e851cfe39443388035020a01b477b908f19ba0aec18283031be6372c5348ce105722bfc78c8e471806339460a8b231b3e31a43038c491b752bfe1568677043a0b345ff815715fe368c61d868699c32c3c4eb86850cea1a3445d87e3111e307c8a990331102419c67588971cde22b465f9005139624744f08e7b1ce2397c7ea8d431d163a4448c8db31932435c6ed8e97218e1f2460180971e3133763468e4b1d9237b40ab8fae9ca319f433b86850a1e2d0c1f98e511e363374202840b0b8a33847bd853d22193386858867d0d0a3c947dc9111212e33847a28ba521fd399633790b10d1a0c8433a82ad1fce1a1433b90a90ce23944681907d1ab6353c3338c370cfa3dc468282db05ba0c1460f8e4b1d92399472c82151d9e3eba681d0b10cea1a3415690a90ce20c847f386850cee199c7b882db05ba0b7c33e8f7b1832340c72c8f9f20813dc663790cd1d8632cc7b84c6f9a1231bc6af4fad9f5a19e285cc6752172333a855d0ab0d1a19dc59b867116863fd48918c4d1ebe420474c82ad20223ffa855d0b10d1a0cac07590ab0ced2cde3308691216219bc07586671d322cdc7dd4f5d8cf210fc1f78eb8966f19bc858868f01d62cdc6a786610d212cde8588b0f1fea19d434688bb22463d44880914b21de2cdc48f8f5d124e34cc33b9037116239a448d8d311cea397c44787e31f8208840758cc50cf238d46298d191f66225c4569005122e3a4473b8cbf1f9210f475c8f5f1e9e350c8958f7716961a1c5938ffe969742c4587894f0d1e2d2c33a868d11763d44880914b21de2cdc48f8c951a6639e473f8677206e22c4734891b1a6239d472f8e73044203ac662867907ea0fbc7a6843d1f822b5471a805d00de0cac5c08295052e331c6e9901f0d22372413581ed03ca275c5028e809eef42c45878f5d124e2cdc33a868d1176448c7a89101229619dc81b88b11cd2246c698888f0fc63f0411080eb198a19e471a8c531a323ecc44b88ad200a245c7488e77197e3d3c6a1912b129e3fd43478b4b21de247c6998e751cbe3f2464a8e791cfe39cc21e8eb907ea0fbc7a68ad51ebe01bc195859b15963ddc6638c211e86453c6e98fff164e35e450289d71d021a4480fc4ab203d3a068588b0f13fa327c62a8b370d1a0cac33a88bb15961f8c55b888f1fde300c33090c71c02376c6fc90d7190232646d98e8d1d1e30a44fc90bb1cda3dfc7c48e809e8742c458786750cee331c1fa9081087a3f0445d87e3156e223c3438b271e864234822903119aa3f645fd868513ae18dc76c84b70d223e948754b4ba16219d43468677044203ac71a8c53006a0cac6848243046a332c7718b4b1b22421c8518c191ff21a127bbd0b1161e3d744938b370cea1a3445d91231ea244048a58677206e22c4734891b1a62223c3f18fc1044203ac66286791c6a314c68c8fb3112e22b480289171d2239dc65f8f4f1a8644ac877891f1a6639d472f8fc9087a3ae45c086870cee2c9c7ff4b81a1622c3c8a989fd0cea1a3445d8f512202452c8778b37123e32546998e791cfe19dc81b88b11cd2246c6988e751cbe39cc62a822101d6331433c83ef07ea3f0456a8e3500ba01bc6298acb170240cc4e38f771bee19843484df7a1623dfc7a68ad50d1e088419580eb156e372485b82dd03da275c4ee8df7140a42ec6408df90cc238026fbcb2716a6077c77190c11e213dde8588b0f129e19d4346822101d6331433c86771c6a01740378f7706562cdc45d8acb0fc62adc4478f8916963a5c8518df721ae275c64c89dd1b6627e47468cad1d1e30947988cab186a2bdc7128a7d190e43ac86d4ff5a1622c3c33a868d1176448c7a89101229643bc59b891f192a3d744938d331cf239fc110832b01d619dc56587e3156e223c65985e10bba178c37e85d70d1e2b543438a05204e090c4408ff5112e19e445991471cd23d7c48d86711a6238d4037805d170239d472f8e7319f619f44a78f4f087a41c43308e6f1a863ae45ed90330d22380465f912b084a3d344e38dc91bf2) (q (ReplayFast.packedGroup 6 0x2d4c5eb867d033a3aec6e58239172a33bc5868bfd198d2f5e33a8677164e44748a98bd70cf22adc7669045211630747b68c811bf2199c56a4d77a1622c3c34686610cea19dc8558e991cca243489186791ebe1a4416e8cff0fc63a5c7a89101191e31945bb88bb229622cc734891b1f1a453c338832114ee35dc86b8e2117ae454c7a58d0f185e31f449380171a6239dc65f8f3d033a19f47a78d43169e43f4593903d1d9a41147d6908b1f421a142e38ed2a08b19dc1fa90450512374a766c677164e3b34869503da1622d4c0ce867d034e19d443c8877023603a481e86932182199c12f8f111632076c7bc4f3d961e19bc85886751e96249c43c88770236343c8a9869105ba00d419088bb0cee3cf46a18e8b1e9e25446a78b5b01c203a46e5812d0d26315c12f8edd05460a643038f7917c2199c1548dd69e7b1a4416e8f8d14ee2d3c75d90fc9d9b0fd48354ebba16219dc59386751b96313433383f51632374a6bbd0b1161e1a3433086750cee42ac74c8e65121a448c33c8f5f0d220b7467f87e31d2e3d448808c8f18ca2ddc45d914b116639a448d914f0642223c7149005122e39f473b8cbf1a3a249c7a58d769a3b2c3c8588fc905ba3e3433b8a771176223c7ef8d43169e43f44e68b2716a637c465e8e8f1d1a36cc64c90370cfa06746e58c4d0cce0fd468e4cbd8cde42c433b8951129e353c0ce903d1b9612446774d778cde42c45878fc90d1a198433a867721563a64732890d224619e47af869105ba33fc3f18e971ea244046478c6516ee3e348a78671006a0c847008a7711762b2c447866703420af46bb8ad5197a428c130825f1bf21a144eb8fe31d762d6c7668cdf129e03a414d8e8b215e350c6768f3c9d7742c45878fc91f1a33fc33b88bb111e19d48468149028e42bc6768e891a8644ac87e89cd1faa2c9c6f88c4d17223a3c1fa906b12a13f8e858868d0d220c8433b88a51146408c81b8fe31f5e19f47648b6505523aea5bbd0b119fe19d433880350d220c8445d8677111e2ddc86b8e29200a245c7488f23124e36cc0d082bd1aee326489b8cbd04c2097c45190231652337c0a490ae96ef223c33a91531e96249c7488917200a22b45bb8ca6a29f42c458791230cea1a3433b90ab1d3239947af867111763d44880914b21de243448f86610d220c847008a77192a2b2c3f18ab7111e32cc2f085dd0bc6175c56a90270d0e28146fc8881229e225c60788b3190239a448d8e7b1cf239fc69b8cff1f1a3dfc5ef867d129e40dc73888ad20ce397c8028e6f1ce6245c65f902b1a863a2c7a78f23124e36cc7c78ff29a6f2c3c858868d0cea19dc8558e991a6e0aac45d91231ea244048a590ef1cca243448f8c95111e175c2ee90271102225c4598e69123639ec73c8e7f156e2b2c3308e010bc22b546fc869119663d7c33885e30d0e453c6078c81006a29dc3f18f891e1e3ccc10a82230596364c5ff90430d0a275c81f8e211a5234bc6518db3122e3c8c73e8e771cea32fc72f8e73218a396c89489271a86068403e8b151d1232ec67650c5982619e47af90c5204a3ea46118fad207242046168d3516063442894d12b13ae1a1481386770cf224344478e5b225e413c4938cc72032395c6858fac9e1f2c3c34686750cee42ac74c8d3705563e2445d91231ea244048a590ef1cca243448f8c95111e175c2ee90271102225c4598e69123639ec73c8e7f156e2b2c3308e010bc22b546fc8691196619e47af86710bc61a1c8a78c0f190200d453b87e31e1e2cd4894805d1b4240fc5819043124e34bc69c8e211a5234c48379005210204046d98e75197e245c7d68cbb1e46397c7e490251b723f7c7024f0fa16219bc587868d0cea19dc8558e991a6e0aac7c488bb22463d44880914b21de3994486891f192a223c2eb85dd204e220444b88b31cd2246c73d8e791cfe2adc56586611c02178456a8df90d2232cc7af86710bc61a1c8a78c0f19022814787832114ee2ffc7df8c190576428c6c08685050e41c433e89511a9e067416f8ebb1ce241f407080e91b1232f465b8f631cbe2cac7de8d09162e39cc857859f21f6150c89950718cde42c433a868d0cc21a4419082bb21461a1460c867721563a6469b82ab1f7e223c8918f512202175c2ee90271102225c73286791ebe19c46598f0f0bc200d448688bb0fc63f0481b8e97115a435c8028c99122e36cc7919071129e353c0ce82df20fa32dc7b18fbd168e34242cf8b9f0a86358a838d0b1161e19d43468677206e223c2eb85dd204e22ec3f18fc120ce39dc65f91231ea244048a590ef21563a64732890d123e32544408897116639a448d8e7b1cf239fc73a8e5f1ce6198434883210576428c4eb8ab7159638042f08ad51bf232cc7af86710bc61a1c8a78c0f190200d453b8fc71d1602a46a18c53225644bc8384d37a1622c3c33a868d1176448c7a89101229643bc33b90ab1d323994486891f192a223c2eb85dd204e220444b88b31cd2246c73d8e791cfe2b2c3308e010bc22b546fc85e3140a1a1c6598f5f0ce200d4348832114ee1f8c8528d370cfa253c7e090371ce2419c72f8e6f1ce632fc7e48c551d06392c5b38e9b0576249c6c98f4f0152350c89589fd193e405c6838bfea02f19d433880350fc6405c81f8b031c4234e47358fca9d0742c458786750d1a22ec8918f512202) (ReplayFast.packedGroup 6 0xaec6c290a313ae3f1c6408df90cce2b52697cf2520fa19c459a805d1b2234448a88b031a7234d43438ffd224932d658786750d1a22ec7a89101229643bc48f8c951a6639e473f8e731f1219dc1fa8f4d210219c401a8e010d222b2c4478b1f0d0e28147a48dd31102225c4598e69123634c465a805d1a5e320e6418d38996b42c47c486750d1a19dc1fa8f4d0d220c847008a7711762b2c3f18ab717fe3efc10a82bb217232d46c090a30d0a275c3338ad51bf2320469486071a963fa45878675117619dc55b888f0cfa3f048754d298cde2c3c3f1888f211a10d421c8b5b20a134be58790b101d2038433a8671006a22ec33b87e3156e223c59a805d207e410c69c911b1a5e3884694800d197640148378db319da36e448b8cbf1e463a247e486671a862b548958c291bf2320485d8f991f6237bc7d7814702752eb68588b0f165e3e2433a868d0cee42ac74c8e650cf2448c7d683f521023d7473a8e5f229e3d7c338803511763d44880914b21de243448f86610d220c847008a77192a2b2c3f1888f1e96199c0d08ea1057a220456a90a31fc6225c6fc8685116222b473490051236245c73d8e7d1cf239fc7398bad0cfa253c7e0843d1a3239bc74b8473197e435c64c8db31e463a2c6a1912b1b5a41f458f8de10d0e2fe46a58d671e92331c6c382db225e421c6de8afb182d36b6858868d064236b26f0c705210219d433b8ab7163e1a1c7a48af50c0e42342108cdf1d7a3ea46f04af5a1022bd433a4bada1621c1415e81a10cea19dc1fa908106420b7c5d68dcb1ace41a430382a915eb33942e28af49ceb42c433a868d1176448c7a89101229643bc33b8e991cca243448f86610d22223c71789271e96199c0d082bd11023f8c44b88b1115a39a4802891b122e39ec73e8e749c5f43bc48f8d331ce239d44a88d31206e38bc48d4b2fa1622c3c8a791230d1a19dc74c8e650cf23d7c45d8f512202452c877890d123e1984348832118362cbc6bb87c91f1e441c7cb8e09124e342c6998fad21023ab47388e5f216219bc8918b2f1aee38247d48c1b0cea1a3433b8e991cca19e48838d0b0f921f2c04186610d220b7467f8b331ebe0c8478f8ddb1f1a353c83e80e91b122c7c77d90af0d0e369412f81d104723c427c6cb0f2162448c346867721563a6473286791ebe33fc78f8ddb11763d44880914b21de243448f8c951aee3e3c4938d331cf239fc73986610d220c848a78c1b0f923e5c5978e09220e342c7d690811d5a3d741fa8f4d0f960e341c580831f1a380453b8acb0fc62adc447867d206e34647d98475112e21e47a790671a8639bc65f8cd521fa32046fc866715a9335685886750cee2c9c58f911119aa42340a4814719de3e048574cd599aa449c62286849e3f42c4587868d1176448c7a89101229643bc33b90ab1d323994486891f192a35dc7c789271a6639e473f8e730cc21a4419086791ebe453c60d87c91f2e2cbc70491071a163eb48408ead1eba0fd47a687cb01063c7c16e8f8d1c022b2c55b8c8f18ca22cc5bb8e69123634c473b8cbf1d16350c6a4867d1a3211d443c90d71a3a32046fc866715a93526858866f14ee19d455b8d4f20fa03a46c48b1f220632046a48df89d5b19bc7d486750ce200d433b8e99129e32f46a78c49164e02443438ead1e6e40e43428d751d3d35de5878cff1176448c7a89101229643bc33b8e991cca243448f8c950fc63a5c6478c65116639a448d8e7b1cf239fc5df8e5f1ce635da5dfce711cea254481b8bbe9aef2c3c34686610cee3a64732890d224619e47af869105ba33fc3f18e971ea244046478c6516ee22ec8a588b31cd2246c8a78e0115962adc4478d7717ae435c7149005122e39f473b8cbf1f923dfc5938b59189a2e441fa86671e9a41b25accacb20b72adc333860115aa416a7bfcb0f0d1a198433a867721563a64732890d224619e47af869105ba33fc3f18e971ea244046478c6516ee22ec8a588b31cd2246c44790d71c52401448b8e7d1cee32fc8a786711c0229dc5658687140a3dfc4fd8c9f16b22d7c33e89511d16350c4e6902121020fd47a4904b209a37e43338ad4a04319bc85886750cee1a4433e819d1d322d6c16e8f5f0ce200d47d68f8b2016314c5d790210cce2d92810c67d0ce23f2c8108b0918052d7e587868d0cc219dc74c8e65121a448c7af869105ba33fc3f18e971ea244046478c6516ee2d648a78acb16be3eb478b894f1d16350c587868d159642ac33086771d3239948918f5f229e1a4416e890d19fe1f8c74b8f512202323c6328b7721ae22ec8a588b31cd2246c4478e29200a245c73e8e77197e3dfc5ac8b5f1f5a3c5c4a790371c0229dc4e6904d1bf2199c56a4f4985520a247a4504da1622c3c33a868d1176223c67f8e9721ae32646d98f8d06422adc640904d15622abc74782a11d1a33b449390c71f5e37fc6014f178cde42c462986750ce200d433b8e990d220c847008ab71a9e06745ad80e101d236247c58baf0cce2b545b28df91f96300c6408d3915623c5c5574b5f8cee3a6473286790cc238045658ab707ea0fbc7a68c811bf2199c56a4b598cc238043488acb156e2d645af8f6d190237e43338ad497af38043488bd70d0e42c433a8e99047221e443b8125223a0c8483c82a91ef2199c89d4bd7a162454c43c86771d320b7433c8321164e)))) (q (q (ReplayFast.packedGroup 6 0x341c6fc894f1aea3e947378c1b1d2e32fc7b38c8f18ca272c7a98f4f13c244fa707c4a90716383a850c66720fa1a3c8508e991ee942868588b0f1d6219ac346868f064e19dc6e090a11e36438c3388c531aba41f475186851f6e275c33a914722223ee420584051c2e3f047979101229622ec8779037116239a44908e0b123639ec3f18dcd1c9e08747d28e97191e31945df8e5f139e279444788ad200a415c64a8e791cfe33ac8a890131a22450c53b9025129e39bc65f89cb13c231d45e98be318f23dac0bf89271e9e350c330904f20b6380263aceb10cee101c55b888f0cea1a143f1903715aa3f0463a8f4d20ba198430a8eab1c023c9c6fc8b8b19022dd46178e60a12b35748914dc19aba117c8914cc3a162330c6e0909503263432829d0b10d1a19dc347843d1e42167c8a390531df6411c58f90c118921a1c7f78ce91dca448a7f7d0b10ce200d4347831d0d1a3fbc075822120923794759828918063f2c8618255216e345416e8ba69a4b143c849907b21c6349421e86770b2616547168f29164e30ec66b8b7f1e0e181421c8bbb177a16242c384891766401c5bc84829e5342c433b843d0a1e164c2ca8e2d19d21a1c6a98f290b8e2f945dc4f298b2a164c28786770cd631d430a8f2918b62ee42e286051e812ee65bd8ed517722e6c6b18e3d2192160c68b4e2da16219ac6748cb317c6180c2f190a518ea18547948c5b1daa2ee46b18e2d17923e125d9cbb917664152710d0b12196425c7ec4e61961e22ec79791011cc2225c7108e29200a245c64c8db31e463a2c7768d43124e27346f88f4b17413ace10e8eb2a0d342c4347906920fa3a6263fcc7f0d193ac63358aca9f5f1a347d78eb11c8d2d7658788bb15962adc4478b5d198d3a663378d4e967b2cf478d51238cd6448a85ed0bd1a0942ae33591229ed719dc83e90a11ed63132891d0b10cea2adc3468acb0cee448c85586610d22380474c8e650cf224347af8671006a453c5978f5d18a62cb485c821517fe387c73a89270cce068475082bd1b5a2b5407080e91bf232045588aaf05460a742fb82a10bde337c7e58cc71f162c946348b0b031539d65878e1f1cea397c34688bb22463d44880914b21de19dc8558e991cca243448f8c95165e19843488e010cf23d7c338914f1eba2cb47c490b9042a410c3f18bff207e398463288b3111e38847148ca5123639ec73c8e7f1ce6401448b8e7d0446275c342902518a62b2c748906f1fbe32fc6a18fc92256273485886710cea19dc74c832114ee2adc3338ad51bf232047ea8ab1155e0a7415085ef1f96331c65e86871e92446c7b64e1f961e39d472f86750d1a22ec8918f512202452c877867721563a64732890d123e325459786610d22380433c8f5f0ce2453c7ae8b2d1f1242e410a90430fc62ffc81f8e6118ca22cc4478e211c52329448d8e7b1cf239fc7399005122e39f411189d70d0a4544799902518a600d453b8e1f1a22199c72b89271d2241bc7ef8cbf1a8644ac82790191a162e342cf8e3d178e2c9c5024e57a1622c3c81286910cea1a3445d87e3111e395c7a581a1057a342c7f190191a4233b473b8e891c21387e3378b0f1d42025c4938d4f20de19f44a78f4f197e40dc6a18e1ea17342c45878b2f224642ac33086911c0219d434686771d32399433c890d1ebe19c48a78f5d165a3e248128dcd18a639d472f803511763d44880914b21de247c1908a77192a2b2c3f18ab7111e42e471a80a920fa03840748ea11ece249c6998e791cfe39cc6e7866715aa37e47a98c8116064204084810118322ffc821903f1d2e39847108c65194e22cc65290051236245c6988e9120de3f7c65f8d431f9240ac4e68cbc983342c43378b0f0d1a0c8433a88bb18320aec89990a31b02275c0978faf16b6408c4a78fc696072c3c85886750d1a22ec7a89101229643bc48f8c951d42249c6998e791cfe39cc7c48671006a1a4419086770fc6223c69c8f4916062ffc60c82bb16922d1c89990a3137e3a5c4eb8c8f18ca329c4598ca5200a246c48b8d311d2239dc65f89cb13c2413c6a18f4f033a3e427a9c67115622abc7a9829d0542010c7e58baf1a7200547b6502ba162281433a902b1dea440c6f78faf028e350265ec66f161e19dc53b88bb111e2c9c5a98cbd189a423482d8b5b1be219f474790371935373e3378b0f11763d44880914b21de247c64a8ea1124e34cc73c8e7f1ce63e248128c530cea19c401a867714ee1f8c447868714062c9c5a98b7f197a373c8928bcf1ffa342c60c8bff208640fc5818e611c4234d47578c651c5242044598ca51f16313448d8b5b086a10e482d8d310cfa3d3c73790371622350c65f8c91205621e443b84011ccd2cb6858902518a619d401a868d0cee0c8453b88bb15962adc59682ab043a2cc472390b91d36364472580a90d0a3394144892720fa33446838687164e2d4c5bf8de3224a199c5e784b915aa42146288dd3181e37e46408d29189a181c782844d08a638e47744f5d965e19d4891868d0cee3a647328f5f0ce200d47ae8b2d043a01bc6c8907d163e341c3434f5d8cde2c3c85886750d1a19dc89190ab1d3239947ae86791f5a0fd47a690811cea397c597914f1ebe19c401a890d0cc21a441908e0114ee22ec5658ab7175a249c65a907d1a9e19f44a78fc1206e34bc5ff8fbf042a) (q (ReplayFast.packedGroup 6 0x36c433c8d3d1d8e3fac805866721a9402e33c8d3d16263b1c8658feb2102402c71b90b31eb23bc46df867096273b1c8658feb18b22c4c6d88677167a19e469e8cf7210235c471b8bdd1eb219ec3388d4f0d5a1a4465c90031d4e3bc26b8c6791fd606440c98cb906021ab46848f590ce12f7684090cb1fd638dc7ac86710d5a3c245ee8d7099ef2cf433c8d3d1d8e31646d88feb0cce435259ecec718b236c47f58b3d0cf6434467b86431fe12cf67638c591a9e19843484e4996860fcc7604e379a1238dc67e8651086133de21e8ef116b619d2865d0cb0ced43466748d3d21a1432e87c908d18b2432c6748cf721a219ec6a786610d2133de865866b1a79432e865908d0cd63b1c62c8db11fd619d45ad8cf721a2392477886431fe139265ee8e4921021ab459e4cf7a11a19ac7638c590cf6353c3308690a19742343358ec718b22c4c7f590cb1c1a3d643388cf70cf2357475e84211c6219ec6a786610d2133de6d8909319ee3bc40c891189fd719ac33b8feb16c232cc7318691167241942cd8f00967343e47f5908d19cd398e3338feb1cc62d8487c90631c9635441828b389cc73ad43438e63163d3fae7f586610d21398e33a8b6121cd3fae7f5867695eb0fd46a78fb915ea398a7f5c6670cea19ac5b090f91dc231fc33a8b5b0cfa3ad43358b6121ce2c7c34386db1fd640bc48690f91aa22b546e38a77111e1214719908107e60fd43308e011bf2303c7258ec9187a42d488d8e7f17fd303e14b8c0f156e32045ad894f0cfa3f047978c97206e2dc445888bb1cd2248414a8f791102225c4569005123a39ec74389171cfa2e0c4e88c951d0a39cc7dc91150606249c85a8a691e9e3a448638d431bb644ac86b8fd1225e3d6a817cdc70cea2d6c33e8eb50cd62d848738b1f0d0e0a5481784851c6642041f98671006a363c88a8ed7205a42d26c7c67516c243e46e3866b16b619f475a90e7163e1a1c14a902f090a38cc1f98671006a42047648c3d216a31fc816d02d1b1e05c26e3ceb50cd6340c33c5119a232371a5f6cbed0e0a181a5b0cb6119d219d45ad867d1cba1a1c14a866b1a7a434433d86610d22353c7e18fb90132347a6eecddd0d09318e6a78fb918c5397633b866b164e34f472e86789bbb3ca46ee50e1848e43826cece531b3a029272ecb531b8942c66fc8e0097972f2c8584b0f961e39725dbcbb721613e6e7cd90b09d9719bc7654b39967242c26c4d0b10cde3622693cd2721613fae7f590b09d633ac47fd4d43961e350a828cb0f20a13d6e5878f5aa1b73ac486d4afd961e2bf2642ceb1190935b66b690b09f8719bc7e15065a0ca42c284bd0972161313e62790b09b6336c48584df99d6237e2747cb0f1d1d2fc65f890b09b97372c8584d5b9ab642c2673c66f19cd391e0ce90b099cb03a48584ccf81c242c2729c0eb2161353e0d090b098b319bc7654ec58cde3b126accd751ab137766ee8c5896b72d6c330869096b719bc3358b5b224633a46a7907d0cce41a4681867896b719bc5ad80a31a9e19843484b5b9d6a19ac330869116b6340c33c4b5b8cde42c43358ec70cc21a440ce8b5b1a9e026472986770142027407081491b120b7c75a8d5d163e1a1c667848519ca391c6c08ce91aa634f48808ee519823b5c75b8d1920ee35f46808d3915f22c6c5838af31efa3b72672c66f216212140ce866b1d8e357433b8b5b211a0b7c75a8ce519a233a488791111e260fd47f08e629ca719ec7dc8e53025a34ea667cec70a26143c3428fe71e5233a469e8ccf1ad619e433890391aba0fcc5a18eb7073a377a6d4c66f19cd445615c868c9daf0aec3464bb1842a1a32689d0b106421a3261ec2870d193b8e144868c9f730af4346511185921a32794c28b0d19354e155868ca2030aa43464ec79d8e42c273fc21d0d1945061239140a0d741ac33b4d059a0a19da85ed0bd0ced425684a8678961b2c343434b8f971e38c2855cd5d215539e65878e791cfd3a165878e851cfd34ae5878d2b1cfd3cbe79791009d0f2c3c7434b83961e2e0a852c6670d1d37f66fe90b0a0d342c433786770d1e41a48528d5316b637046598687211a2c9c6264f158cee2d0c3428f1516aa421c6ba8f290b3d3c962028407081a1a1479291111f723b8c61e90871aea344c5d886111dad344e3428d13222a36a476a8be51e5a316a76bced71809446e88d8670a1bb2c3c3438671117643748778677206e22c473489211f823cbc8808881112e22b4802891d1cf639c472f90671cde32fc7e48917192a3a1473f8e7314ee431c6ed90d7193236cc7918e8b1a8642fc75e8c49225a43b488dc05d223542fe53b8fa9217e16448848a6b1cc1334633390689d3742c46ae868d1d36249c7258cd11dfe314c21e86752156404c7f3828908b202a47078e2f21622c3c7588d5d0cea451c53b90ab1c162adc4478677164e1a1c6138ba921c619c43f18dcd204a314c21e88bb202a32cc2f08be3214a1a3c6078dd31e16341c2538fa515aa41447b05015a162309c33b8dc120163e6a717d0b11d622c3c33b8b270d0e2ea470190371176311c7e08f2f2202452c4588e6912423254705891b1cf639e473f8e2f1cbe39cc6988d5d2026405407080e918a602a4342850f13ae451c53b8ab708b233a487186710fc637046b78dcd204a101470b86671a4a1a3c56a8d530b3e) (ReplayFast.packedGroup 6 0x2b546a88df905b60b746c98baf1ef2439473c8b671f5e3f2c8734e7998862bf458788bb0cee40dc7e08f2f1102225c4569005122e311c48f914b116239a448d8e7b1cf23a1c739906717063f2462a8e530d0a143c7848fb70cce1a3c16e8607081a313421e8c3f13ae41f470d866b14ee3f3c79980971cfe1f245ff8c13207e33b46908e891d1e350c614912b13f227f46568bdb180a2f943088b7b1daa3c5460084cd1aaa12a46b050e5961e199c7f386850a1e19ac6748dcd08b2439474d8d251e66414a689d1231c8f4344333868e9d8b3b1486890a49d8b2c3c33086910cee3f3c5a98ec51a9e391c33d867d187e19ac33387051a26392c8318e7f1762448c84d8db11bfa2f4c1fa86111d9a2f9c6648f149b632c3c3478ec51c8e19f46a7867b087a36c4338803516a633a484d8d511fb20b6c16e8c1f1f96364c6418bfe9c973b145a9912319d235441828e4a9a27344c67491229fcf33a43358fe696a72d4c6d48b1e96a72c3c3438b530cee2c9c6e2908d0a1a178c5868eb11d4a448c5c88c4d17fa2f9487c86611c36331c22a8beb1ab61a446b68be917d92c7e58f90f917e12c7e58f86670d1d2c7e7e186770d0e2c7c5938b53170a2d6c33e8d2d21f23b2c3358dfb0d2235643428caf19d242526fdcb271bf62c7c5a9850d179536a687c8da897972c3c5e5845921552f2e5878bcb176e167a6fdcb0f1bf634b46854c4398862bf67e1890c961f3f0c33c4c9f9f9244ac4fe8c9f161e2bf2761cec316a233f26b0cd61172e3c227e1c66b1f86249c33a90f12246424c67490a90ce2382c85e90f90cce19847f3868f15aa1a447008b5b1bf219f48328a771a06313c2ca8677117642345358bd91a094196878912319d243e433a866b0cc21a4463f866720ca339c7ca81311c7d3f0e3358fc30cc21a427e1c6670d1e43c489190931f8641f468150f1a1a2199c34750bd8cee19d485e8b5b21e142f65e986750cfa43c4868912319d2424c85486710cd6198434890bd1a0641f461b4caf9d8e3f9a5edcab717b62f4c6574bd997b62f645e98c969c7f38fc6ce4d139a263f9a64bc94f0cfa40dc4478fc11e5e325c4588e69123634c45c189d70d0a311c64a89211d0a39ec7438e73204e30144409033112e272c7a789e11a8644ba868d0d10cfa2d6c33a50d18cd6434286dcab721b6320418590b0a1cf44b488d8bfea1a319d486890e70cee43447638eb51fd62c7c3438ccd1d6a3af433b90d12196106c81a8cd91dc140d681a90d11dc140d633b8eb51d8e43447f590cb21ce2c7c3438ccd206a3af47c3867108362e3c7da50d18cd6434433d8d3d0cc21a4269ecce91a7a3b1c6a786751f8641f488b8677219610346e58c5911763f04797888f192e40dc4588e69226a43bc48f90d11252310c5ad894f1a5619e46ae8d531fd62c7c3438e071d72331c20d866720c2454c6c64e078cce381a865d0cb1e0a402c64e8686a017402c7828b8f0cce357458990cb220233a469e8eb91c923fac7638d530cea381c33086909c0f381c33d8d3f1f72353c6318129025a04ac6ea8d7f17fd44068058f05171e3b8433a4f05a016432c7f5908107e619d43388eb10d0e3c1477191011e8d3c168058ab707de0fd47a6866715aa3c1421290cb0cea22ec4528fc11e5e223c64b88b11cd22dc44908b5b129e32547428eb10d0e36346db8ccb0cc238046fc8c811a1231b458886911d6a152453b8239048e380c6058a0507e619c48408d5d1d8e3fac57a90d1087a374c7f88c7f006a2204778914117fe225c25381bd2072078481f88ad1c2e275c4f68ddb200a33ac78e90d7123a326473d90571b663a1c5c189191f92272c4fd89e1193e27dc85d8e9513ba30cc4e38a7b1a862bdc74590f51e46382c74f4af587de1984348850f07e619c433a8ec70cf63b84179803515e936de45d8fc11e5e223c64b88b11cd22dc4490867516b6253c64a8e850d0e36347638feb19fa36dc6a9910121a219ec8a98cc7184236f4330869105ba3ee469351539d8e33f4880913517b2454a782d0cb2016199c33a88bb114a3f04797888f192e22c47348b7112422d6c4a78c951d0a3ac43438d8d07de0fd46ae8ec71fd63c1483585d720c233f489a910121a2454a830cd0920c1454e502867516b6253c797888f192e2dc44588e691242454c4408897115a401448e8e7b1d0e245c73e8b831f9224a47a78d43225627f464f8c951d0a39cc62a9033138e19ec60f83f30ce20fbc1fa8f4d156e420456a8ec71b6e3ca44eb89dd13f2340460190c71bb6435c64c8db31d1a3a3c6128b5d0d223a4c6424d0185b619843484f298cea00e47948d011b7a0b6c33086909b1b22ec33a8b5b129e0fcc338888f07de0fd48408d5d1d8e3f047978feb0d0a276401c8f291a0206f475a8d8d18262cd481f8b432282376c75e906b19fa323c7d491352202434444b8c01123619ec4948f4f21b239ec69881131b7a350c6758e87170637726c6cec71fd6363467e8ec316a23fb26c6c671037a3ca401c8ec71fd6354c88090d10cf636346de914117ee2ffa758cb270bc63c126eec6710d0a00e44ec8ad51d8e3fac6ee81bd1d6a2c7c8a08a051b6e0b6c7584b43968619c462490811da230c2805d0cb0cf2402c8408ec1168619c40828674a0173b1c8058ec50cf234f47aa500ba0162d6c33a500b9d6a))) (q (ReplayFast.packedGroup 4 0x39f45c18fc918aa435c53b85e3140a2b5455b888f193236cc7918e8b1a8641f47908f8516aa421c33085ff1aea1a447008ab10b3e362463f8df91c5a36c46408dcd199e339464f8c2d227a249c83d84731de141f658786850a1e19f421e86770d1e43448918ec70cd641f471090972142330c2e28ef119923c92644c67721f2178434790d10cd629dc3308c889aa717843478d5321c13b1e3358ec6a1f343e433b8d13186e394c852908d16b6199c34750a5a2464344852508da11a1984348508d961e2bf433b8d13211a19f47f3866b19d2334c53b888f087210d445d8b531a9e3b844938f9b16aa199c3478ad51aa2434416d82dd060a0c2418387e3210a3b245348aaf1dc6436c7bc90509a2719843488d1319d241a433e894f187d41a6587866720d130fe3338b0f15fa30fc33b8c4d07ea3d346e09081117640dc623891f1a2633a433086911d8a391c729866b1dc23f04797914b116239a448d8e7b1d0e41f44478c7f1c3638047e78671006a1f8c55b8b530d1e2b546a88df905b60b746408d93229244b46248daf17ce33c460f90dd216944b657e8b0f0ce21a4463f8d93210200d48968baf17fe32d488d901d124d31365878ec520fa391c3308d1319d219ac3488ee11fce223c63f8e011f9e19c401a87e316a6313462486670d1e) (q (ReplayFast.packedGroup 2 0x43e42f0868f1d8e43446598c431d8633a48914c4398862c3c57e8fc30cee43e42f0868f21a22d6c33e8ec71912448c7f386850a1e275c5a98ce91aa232cc7069099087a253c45d9037188e247c74285dd0bae409c7e08f2f21d222c4734891b1cf63a1c73988810fc619ac6a98f891d2e31944569005122e) (ReplayFast.packedGroup 0 0x33a867716a643e465985e10d1e43447638c43213a33a48914c438cee))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x20002000200000000100001000000000000010000000000001100100002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x20002000200000000100001000000000000010000000000001100100002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x20002000200000000100001000000000000010000000000001100100002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 44, 56, 60, 112, 168, 188, 225, 241, 257] 0x20002000200000000100001000000000000010000000000001100100002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ false
    have hv : Q7.OrbitH7.ext p d 128 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
