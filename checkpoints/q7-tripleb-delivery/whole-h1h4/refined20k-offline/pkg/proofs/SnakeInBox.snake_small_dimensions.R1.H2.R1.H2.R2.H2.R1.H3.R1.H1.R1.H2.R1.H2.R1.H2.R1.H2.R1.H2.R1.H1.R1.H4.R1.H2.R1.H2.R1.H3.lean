import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1fa3b4728cd)) (.fork (leaf 0xd219c32849) (leaf 0x145683504))) (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe05b9370)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1da3345688d)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x11161b434)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x79072)) (.fork (leaf 0x1ea1d432855) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xca12422843) (leaf 0xfb5ef25c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11f80e)) (leaf 0x17e27c4b81f)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x13d84a)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c03804006804) (leaf 0x1ea3946a8b5)) (.fork (leaf 0xda1ac2682d) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x12a824)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xb4d62234)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x11ee36270)) (leaf 0x1ea3646a8c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1422741081d)) (.fork (leaf 0x13224444809) (leaf 0x1538f6))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x105e04406)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xd45a1246)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xda1a432845) (leaf 0x13a66d4d8)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 27 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(inc h 21 4 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 79 [75, 95, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [8, 2, 14, 22, 38, 70] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 1 3 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 31 5 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 24 4 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 10 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1d21a432829) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x820e41b835) (leaf 0xe5dc4250)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1da394668c5)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11762726c)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xba1340e80d)) (.fork (leaf 0xfe1ec3585b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1005f93f0)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x121892)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x134e6227c)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1e61dc3a873) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x12c8a8)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbdd742e6)) (leaf 0x13a26c4681d)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x126645274)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xda19426845)) (.fork (leaf 0x19a2b44688b) (leaf 0x1578fe))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x10ce12266)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0xdbdb024a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x1428d4)) (leaf 0x1ca38c62865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 29 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 22 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(inc h 37 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 3 7 (by decide))⟩,(up h 78 [77, 70, 14] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 33 6 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 26 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x10d1ef)) (.fork (leaf 0x1d21e434867) (leaf 0x148689510))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xe35bf24e)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da394568a5)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x114621440)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x12620c09803)) (.fork (leaf 0x108177) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x12f8ae)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x120810)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x13e8cc)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fa3ec798db)) (.fork (leaf 0xde1ac3384f) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x12b826)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xb8d6a236)) (leaf 0x1b62ec4f89b)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x122e3e272)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xee19c1b827)) (.fork (leaf 0x15623445883) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x109e0c264)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xd7da8248)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x1418d2)) (leaf 0x2023846c8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 14 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 28 5 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(bitC h 58 0 3 (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 2 4 (by decide))⟩,(up h 77 [79, 93, 109] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(inc h 32 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 69 [70, 65, 85] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 25 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 112 [108, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1fa3d4798b5)) (.fork (leaf 0xe21b43584d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xe7dc838e)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xb0d5a2b2)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x11ae2e26e)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0xea1541a815)) (.fork (leaf 0x1021fc3d877) (leaf 0x151872))) (.fork (.fork (leaf 0xa212422809) (leaf 0x1035ff260)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xd0d9a244)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x137e6827e)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x5602c)) (.fork (leaf 0xea1cc32835) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf75e725a)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x11e80c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x12a64d276)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0xda1ac32863)) (.fork (leaf 0x19e27c4888f) (leaf 0x2bb))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x134838)) (leaf 0x1a233c4784f))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0x12681c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x142e7e284)) (leaf 0x1e23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 15 7 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(prev h 0 2 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 30 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 23 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 9 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 20 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 34 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 41 7 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1da3945686d)) (.fork (leaf 0xe21a433829) (leaf 0x146685508))) (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x12789e)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1ee35c5b897)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xc214427811) (leaf 0x11361f26a)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x640a813024043084)) (.fork (leaf 0xfe1dc33837) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xfc5f13e0)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xc758723e)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x10615d) (leaf 0x13065927a)) (leaf 0x1be3746d89b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1fe3dc798b7)) (.fork (leaf 0xe21bc35867) (leaf 0x1488e0))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xeddd4254)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xb6d66234)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x1398c2)) (leaf 0x1aa3144a855)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x15a29416825)) (.fork (leaf 0x19226444809) (leaf 0x1548f8))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x1328b4)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xd5da4346)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xea1a432825) (leaf 0x13b66f4dc)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 28 3 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 21 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 6 5 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(bitC h 45 0 2 (by decide)),(inc h 36 5 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 17 5 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 1 7 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 10 6 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(prev h 39 6 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1f23d4798d5)) (.fork (leaf 0xf61ac3182b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xe6dc638a)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1ea3cc6a8d3)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xb215429845) (leaf 0x118e2a26c)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xde13c1780f)) (.fork (leaf 0xf61ac2d83b) (leaf 0x150870))) (.fork (.fork (leaf 0x101147) (leaf 0x1025fd260)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xced96242)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xce19431843) (leaf 0x136e6627e)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x7)) (.fork (leaf 0x1e61dc39833) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xf55e3258)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xbfd782ee)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x128649276)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc1081f) (leaf 0x1a233c2884f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x2b3))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x10de14266)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xdcdb224a)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x141e7c284)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 15 5 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(inc h 29 7 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 23 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 19 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 4 4 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 34 3 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 47] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(inc h 12 6 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 41 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0xf21a432849) (leaf 0x14968b514))) (.fork (.fork (leaf 0xee0fc1b817) (leaf 0xe45c124e)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x17e2ec5b8b3)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xb615429843) (leaf 0x115623444)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1322240c809)) (.fork (leaf 0x1021e434839) (leaf 0x14e86c))) (.fork (.fork (leaf 0x102145) (leaf 0xff5f725e)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xcad8e240)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x10aa13) (leaf 0x133e6027c)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1f63cc5d87b)) (.fork (leaf 0xde1ac2782f) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xf15db256)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xbbd702de)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x124e42274)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x720dc1a833)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1568fc))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x10ae0e264)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xd9dac248)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x13e675282)) (leaf 0x1da3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 14 7 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 28 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 22 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 7 5 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 37 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 3 3 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 33 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(inc h 25 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 11 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 40 5 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0xda1ac3282d) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xe9dcc252)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xb2d5e2ba)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x138840)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x13a26c0e81b)) (.fork (leaf 0x14622c41803) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd214424809) (leaf 0x131832)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xd259d338)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x140850)) (leaf 0x1c237c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x6a054)) (.fork (leaf 0xf21d432855) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xf95eb25a)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xc357f2fc)) (leaf 0x1be2844f89b)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12c651278)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2023e440879)) (leaf 0x10d18f)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x110619430)) (leaf 0x19e32c4784f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xdf5b736c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x144681286)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 16 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 0 6 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 20 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 5 4 (by decide))⟩,(up h 79 [80, 77, 111] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(bitC h 6 1 0 (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 27 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 42 3 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da394668ad)) (.fork (leaf 0x1d21a433865) (leaf 0x145e84506))) (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0xe0dba372)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ba3544e895)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0xc214427849) (leaf 0x111e1c436)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x610a212422843084)) (.fork (leaf 0xf21dc33837) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xca13422843) (leaf 0xfbdf025c)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0xc658523e)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x12f65727a)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1f23dc798b7)) (.fork (leaf 0xda1942682d) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xecdd2254)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xb5d64234)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11fe38270)) (leaf 0x1ea3746a855)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x7a0d416825)) (.fork (leaf 0x19224444809) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xd613425843) (leaf 0x106e06262)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xd55a3246)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x13ae6e4da)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 91] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 27 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 21 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 6 3 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 17 3 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 1 5 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 31 7 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 24 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 10 5 (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 39 5 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0xf61b435863) (leaf 0x14c691520))) (.fork (.fork (leaf 0x720dc1a819) (leaf 0xe65c5388)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1a233c668cb)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x117e2826c)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x7e0bc0f80f)) (.fork (leaf 0xf61cc3585b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x1308b0)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xcdd94242)) (leaf 0x14227448821)) (.fork (.fork (leaf 0xd619c32863) (leaf 0x13f84e)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x5)) (.fork (leaf 0x1e61dc39863) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xf45e1258)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x11d88a)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x13b846)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0xde19c27847)) (.fork (leaf 0x19a2744888d) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x10d613266)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xdc5b124a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x14167b284)) (leaf 0x1ea3b4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 53 [54, 49, 61] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 15 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(inc h 29 5 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 19 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 26 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 41 4 (by decide))⟩,(up h 114 [116, 118, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1d21a433829) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xe3dc024e)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x17a2ec5a8b3)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x114e22442)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x18620c21803)) (.fork (leaf 0x1021e43b859) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xfedf625e)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xc9d8c240)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x13365f27c)) (leaf 0x1f636c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x1de1bc35867) (leaf 0x1498e2))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xf05d9256)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xb9d6c236)) (leaf 0x1b627c4d81b)) (.fork (.fork (leaf 0x1b61742d853) (leaf 0x13a844)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xde1ac1782b)) (.fork (leaf 0x15623c45883) (leaf 0x185703604))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x10a60d264)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xd8daa248)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x13de74282)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 14 6 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 28 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 22 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 7 3 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 37 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(inc h 2 6 (by decide))⟩,(up h 77 [79, 109, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 25 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 11 5 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0xfa1b435865) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1298a2)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xb1d5c2b6)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11be3026e)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x13e25c0f817)) (.fork (leaf 0x20220430841) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xd212422809) (leaf 0x103e00260)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xd1d9c244)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x13866927e)) (leaf 0x3b83f0700dd1b43504e05c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x5d03a)) (.fork (leaf 0xea1cc2a835) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xa611421803) (leaf 0xf85e925a)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0xc2d7e23c)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x13c8c8)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xf61cc35863)) (.fork (leaf 0x19e27c4780f) (leaf 0x2bf))) (.fork (.fork (leaf 0x19e17c27847) (leaf 0x10fe18268)) (leaf 0x1be33c6584f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xdedb624c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x143856)) (leaf 0x1f23a4728a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 0 4 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 30 6 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 23 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 9 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 38 7 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 20 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(inc h 5 3 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 27 3 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 13 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1da3345686d)) (.fork (leaf 0xf21a433849) (leaf 0x1448d8))) (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xe2dbe24e)) (leaf 0x10e1b1))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x17e2ec4f89b)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x113e2043e)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xca15424845) (leaf 0xfcdf23e2)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xc7d8830e)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x13165b27a)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ee35c5b877)) (.fork (leaf 0xe21bc3382f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xee5d53a8)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb7d68236)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0x121e3c272)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x7e0dc17827)) (.fork (leaf 0x11e23445883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x10960b264)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x124818)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x13be704de)) (leaf 0x1be35c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 14 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(prev h 28 4 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 21 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(prev h 6 6 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 36 7 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 17 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 2 2 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 32 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 25 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 39 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x14d693524))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xe75c738c)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1ee3cc6b8d3)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x1aa1742a845) (leaf 0x1378be)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xba1540e815)) (.fork (leaf 0x1f61ec3583b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x102dfe260)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x122814)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xd619431843) (leaf 0x13766727e)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x4e01c)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x12d82a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xc0d7a2f2)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12964b276)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x20238440861)) (.fork (leaf 0x19a2744680d) (leaf 0x2b7))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x10e615266)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xdd5b324a)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0xd219c23827) (leaf 0x14267d284)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(prev h 15 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(up h 42 [46, 34, 106] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 23 5 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(filled h 13 (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 4 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 34 5 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 26 7 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 12 7 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1d21e434865) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x128820)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f63cc5d8b3)) (leaf 0x3283504e09812a24842014)) (.fork (.fork (leaf 0xb615429813) (leaf 0x1368bc)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x19222424809)) (.fork (leaf 0xfa1ec3585b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x9e12423843) (leaf 0xffdf825e)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xcbd9031e)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x13466127c)) (leaf 0x1ba36c6a85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x2023f47a8dd)) (.fork (leaf 0x108a0f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xf25dd256)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xbcd722e2)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x125643484)) (leaf 0x1b235c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x20230440841)) (.fork (leaf 0x15a2744688b) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x133836)) (leaf 0x1da374668cb))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12589a)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13f677282)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 74 [73, 76, 78, 66, 106, 10] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 22 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 7 7 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 37 6 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 18 7 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 33 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 102 [101, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ea3cc5a875)) (.fork (leaf 0xfa1b43584d) (leaf 0x1478de))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xeadce252)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x11a804)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x11de34270)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14624c41803) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x105603262)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x123816)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x107163) (leaf 0x139e6c280)) (leaf 0x1be36c6b8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x72064)) (.fork (leaf 0xf21d42a835) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12e8ac)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc4581300)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x12d653278)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2023fc4087f)) (leaf 0x14224447889)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x110e1a432)) (leaf 0x1de33c6384f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xdfdb836e)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x144e82502)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 16 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 24 3 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(bitC h 48 0 3 (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 5 6 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 27 5 (by decide))⟩,(up h 103 [99, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 13 5 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 42 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xd219c32829) (leaf 0x145e84286))) (.fork (.fork (leaf 0x7e0e41b817) (leaf 0xe0dba24c)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1be33c4f88f)) (leaf 0x16224446889)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x111e1c268)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x2102202402803004)) (.fork (leaf 0x1ea1d432835) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xfb5ef3dc)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x11f88e)) (leaf 0x17e27c4781f)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x13d8ca)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1da1b43584d) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x12a8a4)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xb5563234)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x11f637270)) (leaf 0x1ea3646a855)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x14227c1081f)) (.fork (leaf 0x15224444809) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xb613425843) (leaf 0x106605262)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xd4da2246)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xda1a432825) (leaf 0x13ae6e280)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 27 [28, 31, 11] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 72 [70, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 27 7 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 21 4 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 79 [71, 95, 15] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(inc h 1 4 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 31 6 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 24 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 10 4 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(inc h 39 5 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0xf61bc3686b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x720dc1a829) (leaf 0xe65c5250)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1be35c678c7)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x11762744c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x13a2340e80d)) (.fork (leaf 0xfe1ec3583b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x130830)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xcd593242)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x134e624c2)) (leaf 0x1ba36c6685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x2023fc60881)) (.fork (leaf 0x1e61ec3a873) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xf3de0258)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x11d80a)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0x126e46274)) (leaf 0x1ee3646b897)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xea1942a845)) (.fork (leaf 0x15a2744888d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0x10ce12422)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xdbdb035e)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x140e7a284)) (leaf 0x1ca38c52865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 53 [54, 55, 61] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 29 4 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 19 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 33 7 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(prev h 26 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 41 3 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023c4768b1)) (.fork (leaf 0x1d21a433849) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0xe35bf37c)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x17a2ec568ab)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xe214426811) (leaf 0x114e2226a)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x14620c11803)) (.fork (leaf 0x10a177) (leaf 0x168eca592))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xfe5f525e)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x120890)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x132e5e27c)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1fa3ec798bb)) (.fork (leaf 0xde1ac3382f) (leaf 0x149862))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x12b8a6)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xb956b236)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12363f272)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x620bc1682b)) (.fork (leaf 0x13623c45883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x109e0c416)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xd85a9248)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xda19422825) (leaf 0x13d673282)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 14 5 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 28 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 22 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(inc h 37 3 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 2 5 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 32 7 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 25 5 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 40 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1ea3cc728d5)) (.fork (leaf 0xe21b43582d) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0x129822)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xb155b2b4)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x11b62f26e)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1021fc3b85f) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xb212422809) (leaf 0x1035ff3fc)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xd159b244)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x137e684ce)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x5702e)) (.fork (leaf 0x1ea1d439865) (leaf 0x160eba296))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xf7de825a)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11e88c)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x13c848)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f80f) (leaf 0xee1cc33863)) (.fork (leaf 0x19e27c4788b) (leaf 0x2bd))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1348b8)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x12689c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x142e7e4fa)) (leaf 0x1e23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 0 3 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 30 5 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 23 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 9 4 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 20 4 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 47, 79] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 41 7 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1d21c434867) (leaf 0x144858))) (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xe25bd24e)) (leaf 0x3603c0600b115c2a048030))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x17a2ec4e89b)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0xe214427811) (leaf 0x113e2026a)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ee1dc33837) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xca13424845) (leaf 0xfcdf225c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xc758730c)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x130e5a27a)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0xe21bc3582f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xee5d5254)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x11b806)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x12163b272)) (leaf 0x1ea3544a855)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xea1941a825)) (.fork (leaf 0x1922a444809) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x108e0a264)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd65a5348)) (leaf 0x10d1a7)) (.fork (.fork (leaf 0xd219422825) (leaf 0x13be70280)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 27 [28, 59, 91] (by decide)),(inc h 14 3 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 28 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 21 7 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 6 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 36 6 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 32 3 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 25 3 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 18 1 0 (by decide))⟩,⟨⟨(up h 50 [52, 34, 18] (by decide)),(inc h 39 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x1f23d4798b5)) (.fork (leaf 0xf61ac2582b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xe75c7250)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1be36c6b8d3)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x13783e)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x7a0d40e815)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x1025fd3f8)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xcf597242)) (leaf 0x14e29451883)) (.fork (.fork (leaf 0xce19431823) (leaf 0x136e664ca)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x87)) (.fork (leaf 0x1e61cc31833) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xf5de4258)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xc05792f0)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x128e4a276)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xf61cc2d853)) (.fork (leaf 0x15a2744680d) (leaf 0x2b5))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x10de14426)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xdcdb2362)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xee1a433847) (leaf 0x141e7c4f6)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 15 0 4 (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 23 4 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(inc h 8 7 (by decide))⟩,(up h 81 [82, 83, 65] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 19 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 4 5 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 34 4 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(prev h 26 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 12 6 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0xf21a432829) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xe45c1380)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee3cc5b8b3)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13683c)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x15222414809)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x105145) (leaf 0xff5f73ec)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xcb58f240)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1021842f859) (leaf 0x133e604be)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x10ea1b)) (.fork (leaf 0xde19c2782f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x820fc1781f) (leaf 0xf1ddc256)) (leaf 0x17e2f45d89b))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbc5712e0)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x125643274)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1722dc1c837)) (.fork (leaf 0x19a2444688b) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xba14426845) (leaf 0x10ae0e41a)) (leaf 0x1da334658c5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x12581a)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13ee76282)) (leaf 0x1d2394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 14 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 22 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 37 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 15] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [94, 95, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 33 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 25 7 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1da1b435865) (leaf 0x14785e))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xea5cd252)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb355f2bc)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x1388c0)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbe16c0f81b)) (.fork (leaf 0x18622c41803) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xd216424809) (leaf 0x1318b2)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xd2d9e33a)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x2c43883906a0c818c21022) (leaf 0x1408d0)) (leaf 0x1c237c6b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x6b056)) (.fork (leaf 0xf21d432835) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x12e82c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xc3d802fe)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12ce52278)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x2023f44087d)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x110e1a268)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xdfdb824c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x144e82286)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 16 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 9 7 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(low h 49 [50, 53, 57, 33, 17, 113] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(filled h 42 (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(prev h 5 5 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 27 5 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 13 5 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 42 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1da3946686d)) (.fork (leaf 0xe21a433849) (leaf 0x146685286))) (.fork (.fork (leaf 0xee0e41b817) (leaf 0x12781e)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1be35c4f897)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x13583a)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x2402803004003004)) (.fork (leaf 0xee1cc33837) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xca15422843) (leaf 0xfbdf03de)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xc6d8623e)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x10215d) (leaf 0x12fe5827a)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1da1b42682d) (leaf 0x148860))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xed5d3254)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb6565234)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x139842)) (leaf 0x1ea35462855)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xda19416825)) (.fork (leaf 0x15226444809) (leaf 0x154878))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x107607262)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xd5da4246)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xea1a432845) (leaf 0x13b66f280)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 27 [28, 11, 59] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 21 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(inc h 6 4 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 17 4 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 1 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 24 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 10 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 39 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0x1f23d4798e5)) (.fork (leaf 0xf61b43582b) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xe6dc6250)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1b235c6a8d3)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0x101153) (leaf 0x11862926c)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xbe13c0f80f)) (.fork (leaf 0xf61cc3583b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x101dfc260)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xce595242)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x13666527e)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x85)) (.fork (leaf 0x1e61dc39853) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xf4de2258)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xbf57723a)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x13b8c6)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xf61ac2d84b)) (.fork (leaf 0x19a2b44888d) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x10d613424)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xdc5b1360)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x14167b4f4)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(bitC h 40 0 0 (by decide)),(inc h 29 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(inc h 23 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 57 [59, 41, 121] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 19 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 4 3 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 26 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 12 5 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(prev h 41 4 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x1d21c434865) (leaf 0x14968b288))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe3dc037e)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x1a214426811) (leaf 0x11562326a)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x12222408809)) (.fork (leaf 0x1021e434859) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0xfedf63ea)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0xca58d240)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x13365f4bc)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0xfe1bc3582f) (leaf 0x159eac292))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xf0dda256)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xba56d236)) (leaf 0x1b62ec4d893)) (.fork (.fork (leaf 0xf61742d81b) (leaf 0x13a8c4)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1622b41882d)) (.fork (leaf 0x1962ac45883) (leaf 0x15687c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x10a60d418)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xd95ab248)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x13de744e6)) (leaf 0x1e639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 14 6 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 28 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(prev h 22 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(inc h 7 4 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(prev h 37 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 2 7 (by decide))⟩,(up h 77 [73, 93, 109] (by decide))⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 25 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 11 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [114, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3cc72875)) (.fork (leaf 0xda1ac3284d) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xe95cb252)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xb255d2b8)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11c63126e)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x4207c0e81b)) (.fork (leaf 0x12622c41803) (leaf 0x152874))) (.fork (.fork (leaf 0xb214424809) (leaf 0x103e003fe)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xd1d9c336)) (leaf 0x1ca2a4528a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1386694d0)) (leaf 0x10e1dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x6604c)) (.fork (leaf 0x1ea1d439835) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc611421803) (leaf 0xf8dea25a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xc357f23c)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12be50278)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x2023c440871)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x63e))) (.fork (.fork (leaf 0x19e17c2780f) (leaf 0x110619268)) (leaf 0x1de33c6584f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1438d6)) (leaf 0x1f23a472869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 16 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 0 5 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 30 7 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 23 7 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [81, 84, 114] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 38 7 (by decide))⟩,(bitC h 45 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 20 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 5 4 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 35 3 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(finish h)⟩⟩,⟨⟨(up h 39 [47, 7, 103] (by decide)),(inc h 27 4 (by decide))⟩,(up h 103 [101, 119, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0xf21a433829) (leaf 0x148689288))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xe2dbe37a)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1f636c5d89b)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x11462126a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x11620c05803)) (.fork (leaf 0x106a0b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xca15426845) (leaf 0x12f82e)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xc8589310)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x13e84c)) (leaf 0x1be36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0xfe1bc35867) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x820f41681d) (leaf 0xeedd63aa)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0xb8569236)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x109159) (leaf 0x12263d272)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0xde19c17827)) (.fork (leaf 0x13623445883) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x10960b414)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x124898)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xea1b432845) (leaf 0x141852)) (leaf 0x2023846e8d9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 14 4 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 28 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(conC h 2 (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 6 7 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 2 3 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 32 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(prev h 25 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1fa3d4798d5)) (.fork (leaf 0xe21b435865) (leaf 0x14685c))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xe7dc8250)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3cc728e3)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11a62d26e)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x13a2540e815)) (.fork (leaf 0x102a03) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xd212423809) (leaf 0x102dfe3fa)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x122894)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xd619431823) (leaf 0x1376674cc)) (leaf 0x1ba3544e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x4f01e)) (.fork (leaf 0xea1cc32855) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x10210418821) (leaf 0x12d8aa)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0xc157b2f4)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x129e4c276)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0xd219c32863)) (.fork (leaf 0x19a2b44680d) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x10e615428)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xdd5b3364)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x14267d4f8)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 15 7 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 30 3 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 23 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(prev h 4 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 34 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(prev h 26 7 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 12 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(prev h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1d21a432849) (leaf 0x1458da))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1288a0)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ba354668c5)) (leaf 0x10e195)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x116e2626c)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x7a0b40e80d)) (.fork (leaf 0xfa1ec3583b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xce12423843) (leaf 0xffdf83ee)) (leaf 0x1c631c61883))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x121812)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x1346614c0)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14a864))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x12c828)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xbd5732e4)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x125e44274)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xba15426845)) (.fork (leaf 0x19a2744688b) (leaf 0x15787e))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x10c611266)) (leaf 0x1ba344668c5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xdb5af24a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x142854)) (leaf 0x1da39471865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(bitC h 9 1 0 (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 29 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 22 6 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 37 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 33 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(inc h 26 3 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 12 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0xfa1b43582d) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xeb5cf252)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xb4561234)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x11e635270)) (leaf 0x1ea3746c8d5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xf616c1d81b)) (.fork (leaf 0x18628c41803) (leaf 0x153876))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x105e04262)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x123896)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x13a66d280)) (leaf 0x1fe37c6d8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x7506a)) (.fork (leaf 0xea1942a835) (leaf 0x14c868))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xfadee25c)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xc4d82302)) (leaf 0x1be27c4d81f)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12de54278)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ba3344e88d)) (leaf 0x16224447889)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x11161b268)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe05b924c)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x145683286)) (leaf 0x1e23b4668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 16 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 31 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 24 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(inc h 21 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 5 7 (by decide))⟩,(up h 79 [77, 111, 15] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 27 6 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 13 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 42 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3c4457c8811137129443f40f190fe03c402e801f003614be254852e8f9b1f3443d46b78bc2224a263c6b710f9131626384c50bdd12f625e88708a5f14bc44d887b10e621d434a8217842e114c0dc453d8a7a1432078c86f01e2017400f801b10e62124229887e913b21cc22c8848913721cc2298848913321dc37189250dc112fe6638541199112f625e84bf0bdd225e254887e912b18a431384e2911f1cdc44748938cd224743374891896613e2441c6250c46138a10bc153042e220a25bc4b70be1223e39a84e2837b06f443948898e121c2c446470390f61dbc49687688e031c0c4928700910f187c44045c58b8a21f2442c53110f5220e30f886290d713e442386bb0e09219e439815108a6174a269c76709a61db2431c84b0c7121260db8872908f1c3438384f88ae715cc43645758aea21b2422c103020a13da3ebc7d710f9204e18e831909b91f4617d830109ed1f0e6738cf68bbb17745a947a38bba2d423cec5dd169d1dfe2ee8b4c8ea717745a5454b8a9629aa38fc54b14d11b762a58a668db7152c53246d98a96298a2d8c5b114b91b5e2d88a5a8d8f16c452c46c58b62295a361c5b114a916ce2d98a3e8d7316cc51e46a58b6628ea350c5b314711a7e2d98a368d3703b451746998bfa275a32bc5fd13a9194e2fe89d28ca317f44e8464f874226d22ecc5d9134918c62ec89a28bb7176c4cb460b8bb626522e6c9870c1617344bc46198c1625d22e4c86b0b911476433851c8c2f1ae443e45dd968e14045a445d78c8a191c324864b09f21c7c390888c8ba706cc43945cf935a26bc28dc51b011621e2297c52f10f516ce51984ff146916c65288a5302a7054c43945af9482232452145ab94da29bc0c1c18310e5152e52f850b14c103162a580c510e915ee50f8a1d13e223044f940e3940e038c50440ed81da28645038a090b0603b42e885fd143215ec4e389d713d203b42fe83a1143215ec50d89ff140227c44f989e513aa185c4e2458393b622f44ee457b9412281c4de88b5137d03b630c80ed0bfa27642e889cb0bba26ec2ec89ab0af616bc2d885b30b9e16ac2c18cf519e624ea2c1c583129116ae2d589568b9f174c4b045b38b9e25ba2d8c5b312fd16be2d7898e8af7175c4ce40ed8bfa17441d085d90bb627b44f789db13ba275c4e389c9137a26fc4db89a5132e03b42e685b112ee25e44b98967074e2592076c9871302260c076857a8c3317f42e883a1140628144f889f30c1a27a44eb89c90c2f26d44d688af135d18364f989f113b622e44ee460b8c16258c27d89648c1716c44b3457b8af621ba2fec9cd0a0e273a2e8c3a10bba26e21d0c5fd0c1617442e685b11312262c4c1897712f225cc4b383a112c9182e2ed89988bfb17644d345dd8bba176c2eb899a8bbb17644d445db9322140c4c945d9933e13f44d045d78b5e17444c645af8b6616bc4be45b38b9e16cc4b645cf8ba6173c4af45d38ba6175c6798cf11271175e2c189468ba716ac4aa45d18b5e17344bd45af8b6616bc4b545b38b9e16cc4ae45cf8b9e17446788cef126d17462c189448b9f16ac4a945cd8b5e16c44b445af8b6616bc4ad45b38b6617346778ced126917362c189428b6716ac4a845b18b5e25642d885b319d633a449845b38b0624fa2d8c5ab129916be2d785b119da33ac49945b18b0625022d7c94f0b5721a44a5458390ca24f22b2c00911fa002a2afc00911f6002a2a0c00911f2002a29dc00911ee002a299c00911da002a28bc00911ba002a28ac005113a001a285c0051136001a283c0051132001a281c005112e001a280c001112a000a27fc0011126000a27ec0011122000a27dc001111e000a27cc86b10ce222227bc86910ca221a271c86710d6221226ec86510d2220a26bc81300151356363800689a71b0c00344d18d4a000a267c6a10005133634f800289971a6c00144c98bba001a263c5d9000d13162eb80068987174c00344c18ba2001a25fc5cf000d12f62e68006897716c400144b98b5e000a25bc5ab000512ce29d8006896314cc00344978a16000a24ac507000d11ee281800688cb1404003445789fe001a227c4fb000d112e26b80028847135400143eb89a6000a1e2c4d100050e9e267800287431334001439b800e132c0024355800e13240024323800e131c0024321800e13140024303800e130c00242bb800e130400242b7800612fc00042b5800612f400042b3800612ec00042af800612e400042ad800612dc00042ab8966002213dc4b1001109de24b800884df1254004426b87420022134c39b0011090615d8004843f0adc00241eb856a00120f4c2b300090796157800483570ab40024195855600120b3c27700010596137800882c709ac004416184d200220afc167000905760b2800482b7058c002415982c200120aac15f000904be0ae8004825b056c00240ab82b20012054c1550009029e0978000814b02ac00240a38152001204fc0a70009026e05280048113028c0024077813e0012037c09b000901a6037800080cf01a4000406380ce001202fc0630009017602f800480b70174002405980b2001202ac055000900860108000803f007c000401d803a000200dc01b000100660028019000d005e0028017000d00560028015000d004e0028013000d00460028011000d003e002800f000d0036000800d0005) (q (ReplayFast.packedGroup 6 0x25ee06b886c81b7036c436402389f6008a0dcc1b910e525e62858168836b06d443941a7834e21c24bbc1a110e125d6216887e8b6b13fc2da42718a2e09c24b7c2ed10ed0b9e17388768fdb1fb443e47ef8fde21f22fac5f510e117be2f788708bef17dc43848a38be221c2410c55f10bd1fa637388768edb1db443d47678ece21ea352c82111011a5e40c88808cdf19b443a46698fd221f2329c81f1101176e40d88808b17162c437450d89fa14322c7c58f10dd16162c2886e8b1b163443745878b0e21ba2c4c66f10e913be2c4886e88ef19a443a440d8cca21d2203c407081a222a01ec87d100a11dc3f5403b807a00ec43b84ef10e102d635280b5144e28a450f8a1d0af6194c05a8a270af6287450f8a290b3621bc5048a0d13ee176c4ed80c513b9194e436810b140e28344fb85db0b07276c05e89dc816b1a5c3298a09140e160c3298a0712de1a5c05a85db13f2277c32886950b5618c430586e50c3225c4451897292df194c503869710da27cc4fb80b50bb5160e4f889f70b06176a05ac9db016a27724b3cc0b11ee30320cfc19f10e1257e06080bf09b9230e439817d0296174a07dc0fb10dd218e43f88e708591b964b789848ca7194c50846998d3232f234dc69919751a5e3298a128b5716ac4d8469592ce2702326c6e510ed1836578864d15e517f6605877d18191796409837506d1174628a84f68b9f2cb41308b2a8b8b2bfc57888db15e516ce5dc870f177516c6174887681a721b406a88b701a513d633c866680a7014c27a886e8b5f211c4af84f8837706ec4394577906220ac446455b90da037445080d88a9714b4431426184c2152c13388728a971a54437426190ea098434b886e87270e441c9886f09b314b42c243a181da24e2186c3450efa21e20a0c4fb09b103b60a085c510e1038e5dc830d177503262d788c30a9616c42ec8a4f0b6617942e780ed074217442fe8a2f143a28c44ed860d01c627744ed8a1f143a26b44d780c90ab621b2071c9b51392038c4ee89db143e28744de89bf01c215dc43740e393ae27144ea89eb13fe038c50a45cf8b9e279434d857b13f5179634d857b0bca27fc50b80ed1461230e0bc8a788b5f2a3454588c314f616bc53e48c38bb2292c36b871f0d7305e453b45d98d72230c3298a170bb2179450048c3945a194c5088a07141228ac50f88c31439194e2ec89fd13f618342edc5cd13c117662e685cf13cd1736329897512ee17642ed896f0b9925de2d589b292eb259c4e1496f92de21bc4c084f5130525be4c08053130525b659c851716751b465b9851516e90b265c086d117020b245c146d190ee1b445c147cd8f9a21bc61d839718791f3661d87cd1879111e223887d1936201c64c444790ee111c43e8c991012326a223c8711932111c64d469990fa32e423b8cb68caf335c2af8cd88c9f337c2b28ce08bcb173c4f5869912ce17444e345cf8cae173c2d5864e8b9f259c4e245ab935a173c4368087135d05e6536817914da16ac43a85e514dd05e64388a6f02f221fa4b5c87b16ca1afc5b34969828e07040dd4967937a22144df4965943a287c2d285a309f1258e27c850709ed258644088350c2620824afc6af0dd525763248647108d256e39885110a190c5618a870f10ed256663f840b19011d363a6887892af0c5c18784f69253220440c89291041255623b887c906f17cc43841838306179443a4477906e11dc44044b190de162425889538b2a13e24a8c1dd03be13724a7c8b103fd2536438817110e204e40e081a49297088c09c82009293036406f867f007221c24a3c84509ee00d406f494588fa089c0fe494383be01ca4a0c0b310dd014e02988728e4710cc21f888a8e3b1c7439184f8896321bc2c484b10b0924fe3e882e68e9f1d3c43c47eb8fd621f249ec22509ed1a0e33f868310da0dfc49dc08501a924e60fd88ab03fd24de43a85e10c4e199a3ebc8af10fe1f5c49ac02710e2009443684a9099721d433f84ca8faf007400d805b0fae085e10b80fc8faf21fc254802510da009c43887d7126721d433f853f10b224c643a868f0c3e19aa3ebc4fb003a006c010801f00b60094436802710e203c40148877005620343eb8872924b114421647d790de03fc43f84c504ce21d430f867f10b221ec336884b0bc2223c25288190fae2476229842c920719fc33348f78f0e1e0c27c402b804e21c4012886d005619fc466402b8056009443684cb119b225c43a48c9919a06e2265c53f10b21a3c30f88970cd500ae27d801d0036140c015805b0052009c012886d01e221cc43780ff10e221dc46484c504ce21d433f88590c3e21ec335866d109615142f084bd072e223c27188f70d961af42658525108e1b9a3b5c76b10f523f65548abe84532bc41148af291f7240c2c748f98ee2241c3b540fd81fa21ba265c87b0d52132c27c85250ecd233e43981bd119e212225bc4b9096d23de43d884b09a61db43b384f90d7a12cc441863e898b21bc12f80fe897b21c425e84c50c8123d62f088ed8b7616d246ecca90a7632aa430c85510c1232643788c184c603fa40ec81d123a208a45ecbdd17e122e66238533189122d666188b4842f21fc10b852f894a220210bc87f00ba007c02d801d003603c4297887310de03e4442825f04ce21d443f887b10e6085a25fc4bf199922d625f8cca81e3) (ReplayFast.packedGroup 6 0x2a4442d457b8b9a15ec3054a158cae00ec2d54a1397322eb2508caa30bfe2a92507cc7f0ff63202506c0d900b60352505caa303922a92259c4b310f523e647c887a940b319463a4a0395922b42500caf10cb22bca260c63f098218e24ffc091015927f65aa84c716ad0e0e6178383186112ce292876d096618fa325c84b0a5a152c260863e8c8b191432549fb943e287408ec11d024613da2dac5b509c5192e325888c92fb300c60b407580ea25f2232cb5505222d5a0b7c04f02dd113e232844f0b0d11ee451847b0bed27e6296886e93ef0c3427b49f58c9213e248fcad115c9241e326891f0fd1143e287850c8c831324261864089df163c48384ee8e9f21bc2c985230b151c5643c86b310821d3a389c7150e262232108c20f0422174a30bc0b701721372148c617052221e24f7c9d90375049e0938125111527b620689131311050626f814093d7178c2f084e293d313840a047ef829a260a28ec13502d6260a26ac7ef09aa1faa045c879011614722d7c5af10ed16260c0817110e219e40c1858893cf017402f80da93cb13744a8813093c706040b888710306240a4f0c87313b2219a28dc51b10d9277e130825d131100de43881c5006e0682464c8731192212249dc86d04a224ea4ecc25904ca222a0b7c02d017205bc01149d78382071427b486180f221824eac253049224c24e9c02f030a008a1c1c3830f5a21e24d1c2d705b213724d0c7d30faa138a353c7d30d7a1a9a06ec86d01ba22b44bd499f98c631ca36ecc5718661b724cecc0f1841266e5f28c0093332f945fd4997977e2f52164c2c9175126565ca8ba88ea72e545d746d18ea61b424c9caf7161525ce57b8b1092e31b0c570496d959a2b824b5cacd15cd1a7e34f8abe82f305e454d496395022a6a47ac1791529216e5408a948f871edc4d18c108f6f1a844d08bfc8d431a844cf8be68d4318c44ce8bd68c63173c4b68bc08b9f0b244b58baa85930b2431886a10b9e2d72164c2c9172d18c63db863113362c8a3dbc6d913322c3236cc6d7132e2be236bc6c3132a2b8a361c6c313262b3a361c69f12e62b0234fc4f50db22aaa27ac1790d862a5a0bcc69902f22a0a18bc18110ea05c40c384f510e10c3e18b87110e2e0c3c4b1462789fe1f5431388f48a3f216c28f439990b61eda1a7c399069d04ae1cc812a877b11741de45cd8b9a1b5a305c5cd141a182c4b88a248d33173434f87c3141d111e2238698934b269434c49d198fa32324e7cc7b1919273663e8c8a939731ec64549c998ba31ba4e3cc5d18d92716615877e9387302460e49c1980e30724dfcc09183526f66038c1a93772f745f949b9976a2f2a4dbcbb7179526d65db8bcc93671b6c5d045dd962e17724d8cb190bb926be5778b02935b2bb458149ab95de2c124d4cac715b103260648ab68e3f032455a46d7941a1a7a2e6c6d70b9a278a36bc9df13f1193e667864e8d73333c66940b5816a2a7a30cc0b51539032605a80c91541176630c8a84816b26a435c871f0dae02d42ec8a4c9353186454449a78c322a1a327ccd10c9d12fe66284be8d3332d434c469b99661a6a223cc97088d269664a84468f47324c3d148b999221e8a3bfcc390efd1b9661b86e48f9b30d445c87cd188122e645c8c4c93472fe44d0cbe3133f2f4c4cecbbd12db2e9c4b5c2c917251b6e5b186da8d8f2d8436346c596be1b12368cb5b0d410b262e782c90da22d644b58b688da31b445bb42c985922e122eecb290bb91a5659386948ca32c943284753964218c22e7c99b0ea625b458f85cf165d25b64b68b3c93372c244cccaf5132f2b7c4cacacb13272af44b9caa70db32a4c361c17914fd1a7e511860a82f325c40bc86d90d862914510869e82f305e4538497194161f0e4ef89f48b5725cc2d5465792e216aa327c7c30c9e195c66e464f8c9e33923e1c7c31326195c66d49938c9e338a223c8dd194e111c64f48dd91ba32ba3d1c79d194a111c64e479d91ba32b23bfc77f0f9a31123bfc8b918a11b9637287cd18851b9645c8c4e8dbb1b743e68c3e8dbb22e462546db8db61b744b58b708dbb1b445bf46db85922e32363c6c70db625ac5b746db8da22df2363c2c917151b1636286c712d62db2363c6d116f51b161648b888d431a84362896b16d51b163688b788d430b245c345dd8bba1a842e78b368d4325b45a246958f461a542e78b348d2b25b45a146518f3a19442e78b328ca325b45a046318efe18c42e78b308c6325b459f46198c321b7405a8a490d8d18660bc8a748c17182c36d86c50d42291a305c17914e516ae32886950b5618c430586190dc913ae275803b10d92646650845519450dee618837b185d1f263e4887a928713f40498942826313fc0be814b0261263e27e80af012601ca4adc4fd12b5253e1118139129e252a476c4ff11d9218627e89428acb1594430453d89fa14f240dc881106a1f4c40d41a190e2068446281a2896f12dc43844d389a621ea449c89310e902b628380ac8bf317e4438498d866221e2353c5010d4d213e2a0884e81b30364436498b8ade21b24c4c66b10e9199e33388748ed31da443d49878ee221ea2e4c1530b912616280827c8a13140c28446eb8dd621da374c6e910ed260e27f813093030cd443c4339867221e24bfc33710f1177e28585de92fb13f403940dd81ba21b206ac0d510d9))) (q (ReplayFast.packedGroup 6 0x2d3e0a985b48e3b2ee438e8bba969b21b4081855a963b220439c869696372c741298b1a94db29b45a5ca91153116d64d085b48b3f255441989808b3b16742cf84f8969314fc4374b4783ba0edc0a74b45810a094446cc1f911b207da5a1c055034d25fe0ca81ab12fd2d0612081eb12fd0a7e14f8984967f21b41bf803901a52cf62a6854f09c52cee0e381c311151436288850c813f13dc49e808300ef027c052807701592ce66018c77182e2c2c56f46718a7e19c235fc6bf10f51ce639c887a916307fc4588200966f020c27b4b3595e208d457949af90f225fc458833893571a3c20648db935e26ac5788af315d2236c56e4b338efe272253fc65114fd29ce5398ab094db29b455949c993062722598c98318d529de53b83830db71b6c5d14a5194ee2e7a426ca7717391f363e68a508dcb30a4372468b909a21ea129c25310e2095c345886c8aa702f42a9886e959725545654a8f890e2a3a353c7350d4d2cbe16589d2961b0b3c58648df98fe32044ac88de898f0edc26348d591aa21ca596c90710ed2cae4f6887496532a0c4b14b2790de024407d4b259072194a591c84b0ca52c861da8b1f876e137258cc6150bb52c5e27286e8962320cc4404b0d876a1eba585cc270dc903163938880817b02f4062886c96130dec4e3431597222e62188c311062a222a51eca3d10f617f443c407780de01dc0fe455b90da01fc2ad4b0598262c0e5288c230f991fce3f98c8083b32a8c0ec8aa4814b026c05281fc813f022404f81fc8c37187430d84e293ff005c00a800f127a27fa51ecc0b06963032515c017002a287c50e89fb021a21b4523886e93a3317c6328c7913a2269425f8a2b116a1a6c51e88b896031a3c4374af988ee2464333431597720c545dd431197762ee41888af78b6621da57acbb90b660b7443b48e9977223a45dd499d933a195a33bc8750d1a19dc4c44aef86e221e2485c875081a242c33746118c2214ac2874a4f949e21b2576cadd0c1a2b9457d468790e213a43434a8990da27cc544496992d221ca4ffc84513fd24f6111893c83cb0fc40f283f8857b0a0c15e87ae880f041c08484071089171658085c515ba2b92573c28305dd2b8e3058a0109f1237e208888a8b6321dc2d888df05cd2246260863f11221daa570cc17190e309c63b86e515bf260c6344aab90e205d45554ad98cfa20044104acb90662b2a567c45307e12b3622983f88fdf15642ab84e2898f05f43f742918522131c43b4acb90f20dfc0428980920721d44f58902958314cc4464ab585660ab455a8874957f1a3c31c4abd8cf614644c54aab90e211045554ab7944a140c27b4ab58cf227ac3334a9b953621ca555c039033d2aa601a893f90ee0b0449f4aa7806a22aa550c873037222940dd4a9f830625d2189c87706260dfc01a82e6953b017402a81b89537011c54bc2630ba52a56041898095272e945e18bc50b662e444ca4a8f9102122c4a9c87b0e66194a2c9c59312a525de0cf812f12ed05560fc815503f92a3643b828912dd2a2e083810911152a2652b8a59150f288c50349e98a9e178c27989e8950b21cc0a381c1037127162d586dd952221cc4388a7d1416176454c8aac86f70dec4e246578cae0dec36e47cd86f61f32541c5ab134d2a061c186d094ff0e0c3624a798b561b6601f86d9162129de1c186c694eb0e0c4d94a738b561862538c5ab0bb129be01f85ab02f129b62d580b48d4300fc1c185ab0d422fea535c5ab0706173e01f85ce859300fc2d58383059129a62d58971807e25c2533c5ab0daf00fc36b47b7807e0e0c2d587b694cb00fc2d583830c6318c45ea4a63807e16ac47a4a61807e16ac52fc6d9161529762d5869f807e1a7a52dc5ab09eb00fc27a4a598b561a6601f869894af16ac2bdc03f0af529562d586c3807e1b0c5734a538e3e26a24d2c4651349111e23284468f4711943d148b988ca22e24e4c6571391271e32b89c68dcb0dec372477f86f630b43bf4a518cae31624c1c65718b51ec62a2854709c505fe3d88820829f053c4c1417b82f605fc26e4a4f81b6227c06c4a4d83d213da488c8710bf2244441b48d5836a23540de430f97720c3c5dd4a4b95e208e45794a499102187c4258696948f287c2cd8a1c8b07276c4ee85830a8621b2522c0ed0b86080251fc8750c3e21d4498868f1226199251ecc8918e231d2343c687114528ee01f85ab14732a4434f4a3785fa0bfc4454a358f7a1e5a455c86d12f622ac06d4a3390fe11040b88974946321b401c837f127528be0a881ba945312fc34d8a15916a28aa4fec6cb0d9e138a38fc5ab01931c7c4fe8a8f132228a406449fd8c3203224c8ca0b14f5195e43f8c53077231522d5ca4101da290a232c99110fd00fe01f85ab09d6195a01fc871007e16ac50a886d09da195a01fc8770cae00fc2d5438388ca27f443b437b986230bc516837b070621da516c38110d928ae66a864e9453176405a4a2788a20fc2512c7fb0ff213e2511ca1f021628722ccc02d0045115e22b84950b0d165e2cb8599111912c643784f909e212c2403c7d7008b011401145278a4e14f23d9c80710f91ebe151898487031ebc3d9838110ed1ebe3d78878944300c40114a1b90ee211c27c86b10dd50c1e18384f680eb023c03a4a1990f6212c2968766942f2a8c0eb8aa48c172bc432a8af28b9b) (q (ReplayFast.packedGroup 6 0x73c27b441184c20974627440b8822102c4454c5b92be0da2592c8810c2a2c9262cc1cd0397072c4454c5796062ea46094c558c2e0da2629c88b16a209340fe4c5182b207da627c67f0a7e224a626c26310cd213e427888c9873061461c412d825a05745504c4b82a6174a11bc2e105c622aa119c237046613da624c5bb114530ee61d8c4793222ab2622c68d0cdd310e64788b89233073c46a463b8c76246431e47f38fe631fa227c44f08ae17d203bc07f00ed31060f4893c987f014c0288584987b094c33f80d498772ca42e6c5cd155d136634784d8987305f426e4c3784c2130261ac1cb03a213da619c6150cf230c2593c86f02062c9a618c667121a19ba617cafb0d2930b632a8b5f047130ae255887e9853295c4ed8a0917aa27ca2e3c84d181116de2e385b70b6918b618185c10c592af643685471579309e296863e88ab115443f474d924e1d32612cbc71375220e44184b90a9530865308a691841308e2d98b90984318345b9471d974a16cc38a40e381c6141c38e46b98a061f32327c6b90c9d19a62e08668972b2e5450f4bdd888200e45ee4c1d8c1625925a3ca511761190e484864282eb05d45a3497792ee13da316c60f0e9e18b260dcaed172d304650f859d14392af643687ab09be2af2607ca5710b530265d88c07978e2c52600cbf51331049e50f812714392ff65c78bf897972b24568896b17952fee6028c1697f31d4c2d98bbe94c32b24117ca6716e62e0c530422d845e08b451b450d8a8a1432221cc7f088632024e8cb3113a12fce2e085de94ef26c453b4bef8bba29da53ac9b114e92e1e2ee8a748d732e1c35c49bb94d626ea5f2ca6b17dd2c565358bec94e729cc5624a6d94da2b1234acb150d292abe5578ac2935726ac43a4bd797ae21d22d7c5af10ed186e30d88749293094c4a44bc1978221d25bbcb7711010eee1dc83ba97ab2f9443a45198a3221e22b9c57310d927a636789e8931f01e44c74abf943e28745ea89fa950314b455f429d853a26124a1c07d128512c6437868f096129865308a8097e32bec5bc4a7f97ea2ffa53cca7914fd2af655e886c97cf108c2714bc595b625aa4e2c9c515852e165e28b8497cb14fc3478bc097c7183457d4bdd86f20bba5edc37106d12f6650f811314392f5e30789ab967a26aa5caca1d022a2e525eac5150b392f4e5988c768d372ee45dd8ab70d352ef653e887110e62a445058bbc95272e144748a9297a32eb45df4bcf979a02cc5804bcd8aa602ec2064bcb970208a457d4bc3846a25e2589cb130d292d8e63f8b6319012f06307867b1311186e30d868f12152ab65568ac2977f2f0c5c24bbd90b62b6a5dbcbe917fd16be3d585ae918b07ec46281fc976b2b6c5694baf95b625b25d5cb9b17592ea65ff8ba797862e145f44ba38f9a14545714b8195a62e025d0c51512c92e0656e8aed15ca2e025cbcb0f14fd2e5608b888a8b5f211c2d74b9389ca1932512cc7f144a32025c4c04d01622cba58cc3110e2b26545c44713910220e458c458b90de1f1c296858a8c3b2ee43898bba8a1b1874295850c8a33146438a4b8d814613da5c5c05303792d1e09a8b468f9b2bc411c8af28b5f2cb427285ae8f87141c27c42c985922e2234dc71109f1195e34d88b48b571cac31085830f990e0e39585830c422c6c32b8383007e16ac3e18c2093a32aec4e84a3b8c42160c51d4b898e56265a53cc5830c4229e24ddc72b137522f639588bc94df160c53746a18e56160c3108b1b0d410b262c18621059129a62c1862114d1299e2c1862114cd1ede39586210b062c6c3db4a638b06298a530c5830c42298252ec5830c42297252dc58314b5295e2c18a5695b7188447e4a558c42160c52a4a538c42294a38fc6210e3e2b1e5638ada970f2aec25f48b5957622d25c2c72b17b12b163108ac4958718845614a6b8e562f6a38ac7ab0e2923ee47d858a93eb1ec4308474f8c8e27d2258c86f0a7e1f1c3a784b094cb1884395858314d6265c5ba8a6494532aec2238a28970708a456e4a2596c6141c5124b8195fa2b244b64b7f90662df6042887896f718842c18a6311fa264452e4b7992e629fa5bbc653125e2c720d3c15d02b2069a5bac8e917492aee65f868b19811cae5e78abb179e21ec3958bd0957721e418f8bd095732bac2e245738ae623fc2ba4239847208d427b462195722aec0f3c1e70c4221d25b8cadf18ed253e4a78b7096e7264c5404b71927a13dc041820095df239c1b44a89895221d252cc39101660da24eec7390e661c9c577836893b7160c52c8a888b07276c4ee8583017a21ba5b7c84d17611d3643c87ab0a321d32117c7d1045e28da52cca5914ae2db65238a0893f31f241c8870313f221ea3f5c0ed0fd50376436810501b92dae5dc895717752da653f8b6795f62c3a3e6cb1b0f9a16ac1c1803f0f86309253fcb1b14fd2a0658d8a808d2b2c6c34a49b1963626c22eecb1b0bb929ae58d8a6a85932c6c1644a65963629922cbc8270b2d0306060804d00450376436803301b92d962fe8bf694072bfc2e2860d14052d8e209841509ed0ee61dc887e96c32a8c3038aa4956f2ee438b8bba8887105455b430788861ecc43b40e397722eec071830696bf145427c4ab788262ada5aec07f01bd2d6e09683fa93ff01fc4ff4b598faa23b25a9c151159d2d4611382211115) (ReplayFast.packedGroup 6 0x1c9c5924d3b99da174a5c5cadf171534d6082803301bd309e4258c2696bb040c5ae4d09998a2c4a0a2c14510e52f0e68489f694cf299c6054b93838204e45e145df936a26dc5ba8bb08b83191c2e08d350bbd2c5e4ed885a8b2314b43e385909437286c43b4a9790fe11044ba4a1b908e2e4c50d492190e6054454b44e5962e1c34272892096ef2a645564a8f906a2a3a233c68b0e72119c5bb4ce790da339c06c4d39895612a42064d3795d22bfa69ac7f10fea2232699cbd917452f465d285b317a12afe4f586708f872d843e1468590b62afa2c9c68510a605fa2b9ca9110e621c453e85728a27164c2894d318c3e1a92697c955037b2dfc4c64145828a07040de4d2d831206ea289c67b0a25347e68f88708a3b1a3c29684c0853b204c67f414b8296147213fc27f053934ae0e485ff10e134a653d819314f9349e2e185fa89df13bc4374a678f0230322b9ca0b14cd144e28985729a4b21c44f588050b861a1a691c1d1111533f643981c519f9348630f8a809a3f13a445149d196162c0c59989d0880f101c204840f15152486490864c997f175c3264ca38b86345a5decc29177931be6518874971731dc4e68cbe94432a445398c3b15ae2ae45698a3f177917be48985ee924b0ee449248a990e606140268d14832329f453d8191032e25e226cc86f0f8e13622c3c177059628820b2cc6f10ed0496083812502ca2e2c2c341bd90e606ec45481bc8f8728443e18a169a3b259c28189f69a37346c4404ca191021c9c6504d1b934220d44964ccb86ea332a1b5c38d06d62bba231c95508c61a9268ccd0d061d11ae0f3846a98032c0c2cecc01182911ae235869682530054008850b10de1674094463982a6054431c4d1790e227ac4514c7b890e31ea665c86d108a332c27b4a2f90e6114c5174cf790ee33dc37541418d9e0502539ca73154629b453888d794fa29ec46b8aa49a0f21b443c83750f69123643d8881109612325a1cb4310e131ee683888098c731ec4394a8d98d621ca52eca8d10ed295652e8a549283318c43a462d873618b23dec7bd12811f763ee887e9a2b31344394cc9999221ca689c2d110fd2c5e58b88768993130c2644c4f986621d248cc91910e5136626c886e97bb313c43a480f858e2f7222ac455101d24b644086a5125a176a48ac91510e9207640e88808b0f161c4374c2d95f221d20b7c2d302dd196632c8c2c9a2330c443a498f83be263a394c7290a1927de4fb8c0a9a1f004c0078a169a1b006400a8a1680d318d4595406780ce01a44624bfd97fa21da685c6e5182630542fe8be1133133fe67f88789a13142c4b34597905a165a683c48b151e24bc34b4d0585a233a25f3c70d0a1112e625c8be686e70dcc1b58b3a92831f243e3894115dd330e5c680d893ef303451e89f6957f27cc4368a0710de2b6c51d8aa3154a28446618abe9a07185441a86a4951b21e41448a8d043e26ba680c0e701bd33fe141898c99fb012c4244cfb90e605c426e80c1009a063c4674b4189ba0ed467c497f968225fc1fb4cf984fe0a7a67bc8ff0fd12d0e4eb84f71686212254ac87908fa0d1c54a4caf8b76054c6578cf583922a82654c1c5195133ce22085b098b70e4462d4c7b919206ec0258c7a99e306ec02c85d2922b11dc48a840c99df312c676c8d3036933ae2a9854906d133a61ba8a5899c7338c4404ce78b0a042c2c8403d948a00f2672c88110ae1ccc671cb23125e2922670c9a1110105ee26e817b009e06fa116c7d1045a020c4624cdf94fe306266ec95519b711d43524809901221f25adcb5b07e11e1666881f702b602ac46a47818f021e144464cd9984230745b946a18d4226741c18cd78bfa2f8252aca55172d335660a8b0299a70a241774cd1815204bc46a4ccf920621b2666c87313ae13dc0a38aa0999702045274cc9838205140dd4cc7906a26844124a338f6625d2427c87302e2116442747dd88a628ca38cc251127a01dc09c89388c8b21cc22c80510fb9175e32287190bad30ee541887315222a6461d4cc595a22bac5014cc3839e21ca2dbc2af0b6d0586029816096b32d646314a5593b62a0c54c8aad15a629545f18a6699830edc1da8616997f321c514c8b9145132be27488050bf5079643981bb03ca275a656c68f0c952c5e3868b1699570e541c68b3a818313744d180c098bb21bc5048a2314c528b62a68b2a8e3b2e3c38e4a29985628a21bec37d1459285e5518aa510e6285c62e4ca983ae20da427c1c50096232218dc31b163915de2bb884e96f31c9c43d4b3f90da02141288b3e94f327cc436886f1412288c5304a6793b62a0c54c8aad10b62b6c5e58ac914ce29e45c18b788e372cd455f46458c8a1c6c2eb4ca393d630ca650c88110663232649c9e909c532364d085da991712ec4d54c8386860cea0b0c1610ba5312e1308c4a9233051448c46718d1e187c338447b99021f6423d4301917a26f2116c2fb060208b263ec2a105f60be263dc14509ed31ce252887d185621ec624c8811066190e3938b228c83121454544c98992190c32048c393d63122116c23304591f7613188c288f7320451287dd08f5163629f89f282c305840dc4077927a01dc27b45878b1a24342c34c6f8f5613a444c4c638cfe318a338c67f0ce12c8e440861f164531b60a88acc98d730e426e804f10cd318e3d8866698bb)))) (q (q (ReplayFast.packedGroup 6 0x28a62528cb1191e28a26e4c8df0232110a6e3c9fb081e049a6e2c4a102e2114c6368863087e101a570cb091626272c57085c7971e21dc5d285b30b8d31764f98c5c98fb2e645e84b5f80a6219a42ac85518f9144e5088b6116bd0c8e436853f0646144a6e1cccf1afe2f92665c017002a003c43680b3199537063f987f711192e2e5288dbf117a2e2a6dfcba51b672d1c6db49ef967627ba6afc9f313b62c5c5da8c1b10da2b744378a09144636cc6108d5e9b7b2dcc6aecb9b1ab90b2661182c8988b19cc6224af78032005c57b4dbb801e004457b4db98d1e2cf42c4481b90fe220441a861510ae0c5c2ed881b0faa1fba6dbcc071846366a6aac9a11aa936d644086150bea346a6d9cb99167e2e3a5afcb5f142d36c630b80749a4f19e44028d269b5f183c29286490c7536b659f871c9b5312946d48da6845708ac1384ae79b1205c45734dab932a2fa26b7ca991add144e1aa85129b5318544404da7985612a44c44da58c1e21ec44d888110fe369c32f84230c2236926d3c87b185621fc254889b110219ec33385470a8a36966a9887c86e7020c54a83729b472f846034da1977e2f923d3c67b10a620c40bf464d8f4e1c243264d8d8a92215c6c64d9f98160d246064d9b9732366a691cc0b181a2f0c1a483411a4536765da8bc49b37331c6c04cf390fe2c843ee4ae790e2170c6be46a78d961a9a4adc44106e22b9a3b1ccf310ed1d664ad85110ec61d626c6c7331b1934665a18b73172221dc38a8d1914c936665bc88249b2f2c0c6324ae198062b845144b8b980626fc60b8b0916162e2a6cacac91ae9364e5158a169b2335a45648cc498772e6461d4d8f90f61f1c50c45138a2621b26c6c7a1092d362e5cd875298fb1a445e048f387e623cc1fb4c5182be3142356c45b00a20e4463e46a78d5a1a9a6c4c18710e500de4388171088200da3fbcc7f0fee32025b5c881111e338a57bcb6b15ed361e4408735149136166128d7f1a05360e29f89e310e50dce43c8b3b06e60cfc4c04d81980e34bc6bfcb75175918ee31f8c4b0c7535f643888051a3d24ee4368375127534ee4f98ae515a2276e4ed8aaf15222c5a0fac1f303ea035231bcd3b10e5166e43780d501be14fc2cd86369af72dcc6bcca17175d35d65e28d7396d22e5c6b0c2291ac12c0e5818d1d182535c64378a07148e298a6b7caad1322295a6b1cbaf13222d0a513c3b50546289a48ac871100a358a2c2c585084624526b3cb17175d358e2708ca29ac32b745d74d5b95ca30ba6a9c615094a30ac68d4a5794ae2abc5488c0e9a8b29ec60745198a3221e26a1cb2910832ed43a6cd4f14f5146635988410e9a1462529ca531add29be6b68a6e9a5f2f2458a4be597922f92681cbc91375333e5e38be494a329442ef4cc794a22eca426c84d0bbd30ee4268bb298532bf434a4b9795fa2e5a57fcaeb15fd29ce5398ad48e3f29cc38f4a6d94da2b525f7ca6d15ad2dee536871e947728ec4b54b43947625b2594ca3b15a5276e4ed8b289507276c5414a5794ae2ca2311cb4310e504960b181248187030c66745ef8f9217ba2dbc6230b6d2b6666388749443354c43d48fb9a8a21ca41fcd0311011c4e4198d2e8d0b20fc56c40bf817e356a31bc8fb10dd143e6a18872829707740a5446b877211aa034c069115d125e3668a3480d3125c44b8b07119a21fc163887318562ef43428897185630a45de8497160e233430a8a9114e621cc5118069112e30ac5de8497119a185443f8c4f0bc21c4c30a853f165616042878c6f0c6d1c4e4f989db14422cf431bc4a51ac101a65048a571876359c5f78b131ad62dec4f9889b198e18dc2a280690a1d1a164378a0714ae28842a9853f0d0a29ec6b98a3110f2226c3894cc78a8e2ad231bc6790c2a358c3378637198e21f26b1c9eb1ac3206c43e458d8b1a2822342ca9114e621bc503853f14ae1a1461d8d74892f30ac4668897160e18545488a73177a30a433c8d63092e21ec39a8c6f13d628243378a571876359c5f78b131ad618cc6b089f310fa151c2e185b49ac72ef449b8ab51aed328e4388679194528865488a731876359c5838a211ae13586548887310de28245118b7a98532c1c5488a7315ba35846148bef1876358a342c9f313b61a125deca9114e627146b38b0717de2c4c5de8d6a9aef223c43d46118e6e18426b7c8db1add35d66b58d671ae135ce1dc87dc9ae32c4c5f74d6f9a122fba6b1cd63162535b652b8a829ad72b5c5698ab89ad32b743068d369acf1c7c6b2cad711b5358e56b8ae91405358656e871f135a236c3068ac915a9017602e8870999f21d40598553199d1c7638e88769abf2e946aecbad1525356e18e89429ab312a4615890a99df21cc130815319dd17465158bd90ba225926abc15f127133b6439845b02a2351c131805119d935564408727109620724bbc871051211044bb4d538a5a1f043b3459d97c2266c2ce4d5191021fe643a853f147d104e63f8c810ff2104c3e188711a9f282c4394a9395262efa6a6c873167605c45504b858e7222024cacbbf170a2dd44ca4d4b96e635266878b611745351e439805108b624822fac8810e6e338a2f7c52d0ed101762f785f480ab017402a88d49a8b014444e4d4382e2006400a801108a633324a5c2511295350604289449a7f21c415982ad100a138468b4d3d9102) (q (ReplayFast.packedGroup 6 0x343c3dd4a8f975a1616603858494df2c1466b8a6494d31a9c6924a659336300252dca7f08cd28ee5fa8454945323144c08c411319246651488728f0328244378ac913e221b43c08d7512322da2514c1c5009606e2461c8c30f6127365648a7b15ba2d0c4388d4b14c127066dd82330621269643d87c70e6a18b24cfc37110260da215dc84b111e0aec323495d8b6e16aa4adc59509e313c45f34947830236245ee491994c6182c5d0459d9b6616720c7cac914f6276c5688871031e296c5b48a4b159235d45b489119402144a45ccdbb1b9d21565648bc50fe9206e1c88bda902329b421f459d973225f45d68b0b177e2edc4df8b0516121672401c9f11ae221b23b2cac913e22c5c5d7876510d91fd66178d6118511fc64198d548fb735745f447d9934236622cecc650b391eee5ec822e8ecb3364190876482cb21dc359880502c91ede63384d68b3b135c26d859c85932e941648a64896731c44e742bb86aa0aec43d884b111e1494259892311211e066ba8b6914c62f643e6476595922dcc699822e8ebb220442587270ca515de63a864f191215da382cb470e0916164df8bbf1612272c5f483eb17f6193c58585848dbf0fac36f471f84c230fa385c68513b51c265d78d931ac51c166128d85062b16cc18a441598e2321c6448c7f1902283c63a84151b2d1c065f08879160a33546058c0d147a26641a28d7b0e3916ae5fa85aa8b3b0fac2ce46df8aee193a356c9cb16e2321c514468593222dda33ecd230a06072a096ca57132204b22c2cb710b0919a62a286108987319426146578302060c688464d974a26e4611884c80d301a443e464789a613e20e5cc0b181a27dc1a48341039518b635e8a188b6f21dc5c7871e8b5711545ff8b090896272c58583eb16e216763278585990e15de45c82c48a3f1edc60a85aa89cb267c64244db9662273226bcb3118f1132656f89cc89872b7c63c4467980a306222acc031381112e6018c18888f2dec4d6443f96f6236a1f5ccb113490f166588446858b32c432b42b7858a256a06fc0df10e5093e42a88748457193443b41f589ca21da0f9c2bf0d59066615b85b6831f28ec4ed8b2882ff070c1278259023208aa0b5c68f0a7e372a034c06910fd04b65378aac81bf05ac0a68aa081a721dc5c78c7c80d321ec25288810956066425584a510f617d443d84a5110218542558835125a034c43c812d00d21f543e98b3d1aa613cc26c406990f612944408615095620d4496845307721f543e98b3d062e218c1ba806902a2239c059826302fe185406f8d15010203cc0f283c508ce0da2096c87b094a220430a84ab106a24b41dc80d310f20dd443780b300d205fc229817110c6098c0a8808501bf06ec0c7818d01bd034e069887b094a12ac43886790b8634fc6da40d390f612944408615095620d449687d30faa0ee425488e710ee1f7443880d3167a28fa069c12d11ce21ec25288810c2a12ac41a892d077221dc3ee887101a621bc5c4806904c602cc43c80850b8619e41ba815108a61f4c3ea84a9060e202454f817d12821794409897f131e30e467f81f503e600ec5a680d9128e17e40738918825b129444088e710f618542558835125a0ee443b87dd0fa612a42fa88710c2a354c65183a71569034e034886f04c602cc43c84a5110202141ba887b0c2a12ac41a892d02a2114c1dc836306be034c547897f164e04b463643c58e66215c63d417f82e2114c431843f086612843208dc481a7220443d87331035022e0a98cf480d321ec30784ab094a239c254888119ca36d42fa819b10960abc159883f08a60ee41e284a5095621ec440884b107e0ee40cd887906ea114c5f08ce30e7236d41598c7119ca307c25485f51962239c3078a23016633a41b48bf50f92022c1dc82b3191e2c1c307860d10f601a43ee887114f619e42e18c6f156a2b642f18a7114120e9c4f9866f188a295c594891111461a445f78aff1ab6306c26b88030fb2317c5338c811715022e43b89150b66282c0b888631466022c505887b094a36d46728c1f191e12a4583819b1962183c1f584f308462ad45488d3914fa36942ce408b81162b64069408b8116141c32485251b5e18f40238ccd02a602144bf408b94fa317c43b86cf0b660acc48a8be10e7231c4647883510962c1c307808b05221f6c640817f0e161c244ae88470dbe32b43428a910b3a151c33b88550aee26ba0bfc8770b662e945c78b070c1a2b7453e8a7116f626b45c389b9117a1c143ae89c5181a2fbc4de8d6915c1022e43b86cf09b619a4323860f09921fd43f884c30d221a3431e87650e021c1422a8889102219f40bf851f011618b21e2c86f0a5a1a3c5ea8cad0a96153c6dc8bd718de36a431f85c90b0a218c22583c510e219f42e587bb0f960c1c3ee839910ee341c65f45778f0215da26dc8770d9e21ac42384da833722040ccc84b1a79034e042819b0332034a4e8c2fb19a51fde6e3840913f51c7e5cc8bd117d116764f98a8315322ab45f78d69162e2ed46ad8be115ba2b943068a0914d22fc46df8ba50e3e26b453b89b9117a21e46af859d13e630846d647f38fe61fdc56088de8b3b2fa42ce8c0519be270c4e84809901225d2096ca9b025a13da6e7cab7178534665088d189b9b30ac4964bdb857e2f6a6e5c4f10b2a16426adcadd0c1a356a26dc4db0fd1) (ReplayFast.packedGroup 6 0x2c5c1278da90cee0144676850f17de2ed41308cef119e2b746c88d5b1836070c0e4884d1b362e643f988bd0b562fa45fe8c21143e28742e885a90b8115de43d84f38cd222020a0c14110f512c63fc8a0883cb3654505818e838f282c6b3414190fe21b4466814110ee3634297414190fe129443f81e5119a12c4439858502e2282c43b85b3174a27c45418ac910222e3c4498b07170e26e45368a910e1633145898b6f184a2b44440887d0d4e307c045886d08a630ac4738ce302821ce43938c8f14fa21e45f08b170b8e365451d80d317d2296c5858b3318be15dc532871d09e612c4440887d119a30ac671872710f2307c5f08ac910e627c45418a910e162b444498b070b0a282c43688770d4e05c40f28453028229f458b8d95191e29b46628b130b662e944088b8f170e26e45b78c2518be1274250884b0116079c347852d02d618e455081c7038a19f45128bf50b3913ce50487bb0eca08bc56e8a2b03be07744548b411999079646684b110e6161450588770b662e944f88a83159220445c78893160e2e1c4dc8a6d15221c2c6628b1316de3094568887d10da21bc401853f1b2a13645cc80d309e6370c0f288b08b0b23344368881112621dc438887d15c112c643f8c7110da022c0f3887d119a224c439875908b612c46158c5f159227c45418a910e162b445838a0b165229f458b8d95171e29b46628b131102338c3938be11b36212c0b8850f19da19844088b87109a2e646638d8515ba21dc2cb888110fa2334671872717c2323c4f88a83159220445c78893160e2e1c536887315221c2c6628b13109a2b445058a7d162e36545cc8cc71b0a21b4045845b096233b456e88770b66212c60f81e70d1e14b40b585c30c721d4c48c8a250b09165e504876517f216d2258c8731102212c0f3887710de21fc29f868f0a5a1f1c168817109b2162c61f82110de21be437f851d0aca12c43588cf70f661ff449285971b991d6644088770d4e21c427488051856230a359c8810f561c9c41986b3194220042a287589287317c2c248b1983e323c6388a689127022c12188cc9003220445886968f4f29943c0408b811621fa3c0cb0b1666317c2bb475f91021ada045c86d119a022c394c89b110221dc35bcd8d10f5022e045887c8b2720b440085928d5b323c62f8c2b0aef319426b84b307d631c42bb45c3959221c44398a0b14fa27c45488b17175e21b45b9876515e22bcc504868f02d618e432c81c51541079644087290fe1022e43d89f11506022c53e89db17de10fc4388c1f119a226c4408b8f10da21cc548817114162c5c5da8ab914ea30ac25484a1093a2c1c589884d1096338c3938c8f17c222f42e185c70d5a19ec6da8bd512c2151c4378a0918e20ee46d4845304c2218c62f8433118a306c52a815114562e5424281e48d5b21ec44d8881119a30ac671872717c2170c045887110e6282c4f88a7d13b62a4458b8bb509522c1c6ca8b8f15062fbc55c8b130b8e10fc53a884d117a31c443d888119c61c9c5f080d30b6b2fa42da45c3971e27c4541808b14fa276c5f7843f10e221cc5058a91162e2ed455c8a7509522c1c589884d10f6226c44088cd1856338c3938be1117a212c30f849d0942239c0b88bf5183e21dc43684590b8619ec6da8bd512c2151c4378c71077219dc6d4824f1a8e143c51982611836198462f87a711f6366c4de897d1612070c58587f30d59170e615808b14fa21c443984a9160e11640b886b718e221cc5648a0b13e22a4458b8d4715ba2ebc43d889b11022334671872717c22e3c54189db17de2ed455c8b131b2a366c5cc843f14ea213445e884b0c3e21dc43685b517d22fe43b28b7314121a3c296816b0c72170a35bc87b113622044668c2b19c61c9c5f08b8f13e22a0c0458a7d13b62fbc438887314162a4458b8bb5157212a45838b131b2a366c5cc843f14ea213445e886d10de281c5238a6117fa2fa463885b48cc330344fb8d1d0ebe30dc67e45c392322e8a2dacbf510f6307c6478c5f0829062e4388873141627c453e89db15222c5c5da8d9502cb12a4583414190e619fc44085f5153627ac3d88caf0c4d022e4e08aff10e6282c0b8845310f627c45418a910e162fbc21f8b8f09522c1c5c3887710da13a460f88cd113622042d981650d4e21e45f08b29174a26e445e818b15ba364435b861f1626171c6478c5f0f02170c1da81410a8a151c33085b50116349a3c0cbe1160e226c5648ad115ca1e0463888c48283170c30f86a710e619fc274861113d6349c44981c91b4a2a840a08b4e876b220430f85f515b2346a0c5c87302e2114c13188a9145e064c0c584c71026218c1da8b2112be250a594c88110ee1a9c439817108a6014430f8c2b0bea2a6c4f587b11216312c31346b78c3e27a435b4aff90da226c43d84a9119a21dc4408ae18d4e201433f84e90c3e30ac2fa8d1713d616ec4a048c38bea19fc4618a9a958321cc13180bf0c8a2a3254dc8810c3e17d44814a6997c2317c46246b790f61f1c29f867f195a05ac347852d0d6e0aea4e0c86d1136220446684a910de14fc497c67f185624c2462c0d317d22fd443d8c2b082919a63348a68916324bc32946df86322c3220acbff1476296c5848b0b16e2273c20a86de86232bdc6dd8311138211f445888c502722cda441c7351106223a3ddca0910de))) (q (q (ReplayFast.packedGroup 6 0x16166448c428aef32243d14573990e310a28fcc6718e914665cd8cc687d7323c1f544f3984a115226fcd0308a912b645e845488c730944de44159a0626fa1b9cbb515710c8e4ca8bea85772efc5f541e5857621ea096c12d03c90c463f88880856b358c43941c99856118a0ccc2b5033104b60968d4283272c4c529864c80cf30ac033888110fa050643c883310f62334321406780ce21fa045cbf50a3d019e439808b058e050403388a9017e071c03384a910fa062e466887b10da220430f8ce30bea1cd44f58b590c66242a033c067064621cc4f88a8315221c2c5648a6d09522c1c5298cc5162619340c98a0902822e94045887d119a21ec4408add19c633943938c8f183e2f8445e818b00ce0c8c43989f115062a443858ac914da12a45838a53198a2c4c326887b1102233443e8ce30e4e2f8445e808b058e0dc439c8c8f0e6a2b4456e8ae50bea187c425819314122e94436867f153627ac2a387b116b2242c4d085bb0c5e1a4434686a515e6209c4168b690c3a36cc51d831102e2109c53d8d7d162e2e4452e870916e6357438a8be914b60722188c067174a0c8c4398141032628242548b0715ba21ec44088cd10fa338c6478ce5183e022c16383710e721c9c5f087350bea27ac4368a9b19d6187c5ac890b17ea18bc57989f115062a443858ac914da294c6628b130c9a22f45688ae516d236cc2298c711896317c0738415143a2fa45318d631b79062e4388a7d006e062c505850f1b661d944fb8a3b1aba2fa452d878104cb2c1453f4193828227c45418323159229b4033887315221c2c6628ba501160b1c2548b0714a62c4c3268193115202fc1b981c799e621c20c9c9f115060c8c5648a6d15221c2c6628b07162621b44668ad108a621f443d8c711102022c56e884b0c3e338c672816b013e14b4572851d1b061c9c6478c1f12ce21c453e80370b862f8428781c71746289445e830f17e2317c5a38192828321f4466887b10da21bc0a0822d813e21c20e4c8810e4e1ccc5f08c1f0f4d05865d281c8828321ec033886f10da233429f8a471522200c5038323159221cc4f88a830e162b445368cc5174a022c408887d18e21274505885514ee19341168a7d006e15cc0a08b4709522c1c5308b9b175a129c0a8817110de14fc229888119c6339426c816b13aa1c9c6478c1f00a62d7c0b08bc3144a2f8410882650622250a253c86f1102212c30f8ce30bea13643478d210e6a12e4206422d90da2334437822c876b1a9c6494067919a220430f808b058e21f4466887b1102019c43880c306e72334436822d90fa07ce04f887a818721bc1c88ce30bea1cd406189dc813f220467185f50e6a2afa033c87d110221ec04582c7088221cc0b88925125a20cc4aa849d08a206341b888cd109633942fa8d87163a128406f887b064621f44668ce501160b1c1b88441110221cc0b8892510962c742508d870bea338c496883312aa1274228818d10da14fc55f868f13aa00dc4a68a971a720edc62d81f300630ed45468b2106e611041078205013e08b4033828905de00c45904373809e161a0f9c52d0d1e21b429f884b011606266908883184e12e427d858f072633cc4cf85950cb2019a06fc86f1036316c0f980c301be0dcc0c443b580fa077c514432390e621f44408c2b10da233433d861510f6022c181c83510fe24b41dc87d30faa1ec416387dd10e2090c2f18db4848712a4333422b91021cd43e9881c8393346416441c390e6116c542871f12d1064e5cd8a8e831b0a0c36f412d825a21ca0c4c87110e6143c01b84f682832e94382408b913621fc439886d10ee21ec4668c2b0116079c11581410cf615dc440818910fa1a9c41a8ae7125a28bc1dc87d51a561ec46d3815107360c0c10a874f0c662b343fd8bf28313226c436887710f605040c6886d10f6233443b8141031213cc43e418d8a3221f20c4c86d10f6233443b88810282022c0f3887d106a30ac49687d503121b3c1da418990ee070c2d98ba513e22a0c4398a910e162fbc21f8b8f119a022c1218b07170e26e4505887f02e221b443d888108a6050443e883503ce30ac49683b910c608ac33d8577145e34a458b8bb515722c4c5b78c2502a2072431b805311ce28cc4b48c5f1b1a307c647818910f623340e1814110ee21b419187c7143621ac47f895a831321bc50485d114aa034c5c78b991b8622a44398171145e06240c6819308a621dc519896918e2077c0ee8cfb102633e43118507118a16bc5f0422b8456226a1dac6cb111e27d44fe422b90fe21b443b81c310f6233444088e713e22a0c4398a910e162fbc6c8808b04862c1c58981411856066c5f085c70b662e945c7860d15ba111c53a89b9117a363460f884b0cf6079c43e8c5f0cd2164c57383b51b6a20fc6478a0b18e229f426f86cf0a8e0ee42298b17049e19dc5198bb50456306c6e0895c838f21cc54881c68387226c0e1887b10ee05042538abd10da022c0f38c2b0d6621f2253c87f10ea12b404581e70282070c2c284a710e9161644088390eba21ea0e1c1c310fd15de1318b4913bd070e252887d10ee21b40e1875f1199070e439808b1512090c24e886d10ee05042bb8a0b160e21ec64788810cf62b9c2c98459183e2f8404581e7171e27c45418c5f185612846da8bd5076a2a44638854710de282453e8bbd138a) (ReplayFast.packedGroup 6 0x30ec3fd480397ea200a408c4150f4d201e62e886c9007164c45c897c8fb30c8c3ec457797a6273c2bb82c48cb30c0425689f71b362cd45b44585974a21dc5c785b314261f52259c4c30966161416244e58a3e012c46a42b59522161c4388a7d0cb104b656482b5025a284c27287da8cb321cc5488a0b0cb11ff601d84e901b519c656e86711a751c6e347871a8ff721ec5fa87ba8fe71afc5a947f1858a283c2b947d997fe19da3eacda10b251eee23184f30bfa368a3d9c4c907d51e9e5f08bf509591e8e58b858d181d1e0e5068cc2853b077414e40e381c6347462b47818a5a1f1c2c8856919cd0a7614e89508ecb21c412881351555174658485d08b87272c2e145d1939617422e1c5c3058917462e882c487d715cc16240a5814a2632162c2c511360faa313c2530ad60362016c0b10059070e0e1886c82b7189c0ad88808d631ac4436412d825a21ca2c9c59310f50b1616286688ebf0c644a8475b809e2cba3acca9110e601a45648a728d431a8403342c591360b12053c0a7110105ee0bd88808ea71bc4440459d8b3a22021dac3b511011d3e441888083cb0794440471f934a220238dcc2711011c4e4a388808e17363c44046a78d4e2202384cabf11011c1669088808e071c4c44041c98392220237ccb791101104620888808ce319c444041998332220231bcbdd1101189e5bf88808b3f277444045978b3e2202268cacb1101124e51f88808923152c440448d9262220223ac627110111a6425888088c3223c440440f8e062202204c73511010ef63e9888087771cdc44043938c5222021a7c82d11010d363ea8880818f154c063887484d736c426e40a582aa029211ec8730c8a098c546422f90e219fc68f41e3912a22020e1c105154d05ee41987d882ef05ec544402d82ee00b4680859882f705ec43d41b98172165a0c9c0b31a6905ee43e84a519c9058e0078015002e01da0adc59f03d21c4a095c827110104a65cb8b690c6e2d0a052c981141a029452640ab81562202092ccc5032502ae3788d30814f029c43940a9815602a40fb40a7814e21fa034c06900cd029e25280a710fa339443d40a780ce1bc430f80a710de30ac43f84a51a0a1ce40f140a78d1e187c03380a70197094c128824b10e230ac0dc8d110a9a26944f540a79856019c0348085019608f40e1861f0de208bc39c80a719ba21f426887d510fe225c59e89ab1a0a21ec5b5842309b1029e0338069010a05540b180a703860dd430f868f08b6032c11e822f0e721bc41dc8929131a059c0a3815b02f6260410a8c510726185c13d826f0e720dd400c80150ff2344c06c8ce918aa09ac43d848d0f9214b42488493077a04ac1a783bb069a10a43c1812502510e4e4388b9305e3309c43d41638196019c034808502aa08540ad8c510c3e1a3c22d823d045e1ce40e18375028e0fdc35f82a310f61c9c39b8735184e260411a8b9304de25e44388133157e185c06c8d1304d633a462a827b05e627e40da848d0f06058c249812b025108f6230846902a908be37881e3900221f20e1c06700d202140a3845b0d1e187c37888570aa206e40e1873310f5070e51086bf0386314443e84751001070e47983f707721a5a0dcc253049626220bdc23d03c605ea0adc12f02b5032e37886f90d7e21ec06581a78e662882065c6f9028e116c43f870507f221f462f840f02ba0564204887f0e0a225c58382d100ce0dd460f86f1054621ec2968c2b17ea01a459a8ac9028e116c638868f0c3e343400c84a5093a128440085f50fee1ce439387351a0a2f8450380cb010a1a3c30f86f10716222c1268c5119ba1f544d08b3d1356108c1c940cb95de315405c80b7179a154c0be89e513d624c456e887114fa271454881b904a6247c0e182f1034e2da43ad8bb9019630344f9822e8e0b0b4403383750de21afc6158085028e116c30f83b919820ecc66e86ff863612841b4892913020e2c17989f9093a10a41a48c5903711be60338069028e116c5ad83f31856057c0ac83b9010a187c3788cdd08d731440fd825304a2092c2358d1110e2178c2f08d768de3212c43d415b82b607da359c5070236372231bc60b0e3516762c78587096312c44f9459785b206144034447888e10fc3068ac914d9104e0598b5c845f2a0c4ed8bef162e0dcc21f8b1314ee29441808b09045e1464603897d08262c2c22886370b3a2c145c785968d6302cc1ba80d8882736fc4be8b0b0c6e2dc458289cf17fe0fac2d58669045e0b1420985728cc305646ab451f83aa147a034c89700d221d2155c26f05561982350c89710ea01a4439467794de21ea334cc2b0c9d1986134888a8b0b16146388a048cb3303c2e0464d81020cfc08d80ac8bdf23dc2f7464390ee16cc5f08ba90e0118e626f8a5b17fe2c2c59986370b6b2c145378d9f1631147e0e684f689cb2e9c2da8b72878b147c4e783c509ca193a31bcbd3139e0fac32782c50aef161462f8a0489cb0b142bb8c5f09c9188e5b48d490b81174658585c396e215ca2e0cd9d1ae516d657b8dbb0f99164e4be8a5b0bfa164a15dc2bb14b62ffc68545af8d4226646878b611786267226fcd8b1b55105620a8b6509bd16ae5d287da8b3b0b0454b45979b1636ac5ff4595974e308c6d5459397c22e9a033c87f094a019a2c7ca830e1621ca2c3c8731ada35ba1e2cc890789)) (q (ReplayFast.packedGroup 6 0x2ccc5098c710aee190c548850f1a89058642287fd1132189c3378c2d0d1a1a442b18889149e1fa468b85bb13f903a6033887502ee0dd4054886f016621ec5fa8c2b0d422b243c18b07141235b45368d91162621f4458897912d22354682812501a22e3c4498be10b8e21dc2d980e70f4e2e945b78aef072a250c20489eb15ba247c60f834d18e22504074810502061f345b18b691426174462f40e980ce27cc042817706ea21bc0598a231412307c58386b1149e093412a818f1522273431c40e7916225e44b488930f4e05dc60f80130032005c4fb8b6312fa2c2c6388b3313960b142b98b7118bd03460338c2b0d422b240548783160e28246b68a6d10de21d40bb88b112f221f44b488d51a0a049443d8943081227ac4498be11b222c4c5fa83751446307c62f80d10026006400b828902b627dc5b189af01560c0410f834d161231c44078941139627cc162818f0ae636fc59c40d180ce30ac43a88b112f221f44b488d502ee02a443780b310f6250c20489eb06ea2bbc350808502c2211407380e9046e03444a08785069a337211bc06710ea05dc61586a1015221bc059887b116225e443e89691126235462f8c1f15921e0c5838a091ada29b468281251b222c4c5f08add123e058408287cd16d236fc3d38b09174a288c4f98a3114f62d0c5b987db17561464585806710de05dc5fa8bff0206285c62f8a231412307c5838a91059219dc259416180ce2c1c0548a091ada30ac3508ac914da1e0c6c88b1310de21d40bb80b310f622c44bc887d12d2224c5f088d51a0a0dd40428add123e0b1c548858f1b7e2e945a38943081227ac4a4866f0d221a344398c2d18be12745778395024a307c638845308f602ac095834f0c3a058411b88050fca2e446408670846f019c3d884750ac221cc2fd8171096d058603380a910de21d40bb8c2b116225e443e896911aa3414059887b128610244f583750d4202144a4866f0d1a2e945648783160e28246b68a6d024a2bbc1ca82c7093a21cc5488add123e163c6c88b13168e224c5f08dbf08f602ac1a78691025618743818c7118be307c3d38b0917ea288c4f981c3146208dc4e087cd14f62e440b08bab05761f642d783c48bf7019c43987b10ac211d42dd85fb02a633d425b49c193e628c44e6447b80ce31c443d8875116225e44b488930f4e05dc1ba808510de02cc4a48c2d18be2f842048bf51446282460f8b0707720d343ee87b113e6070c35889cd08f609345d58639184617422c7cb0716d21ae42c747839412058a338ca130ba1188e033887b0ed61da446a87bc8b1f019c2c38b0716d2188c5d18c0f047329ec1288192815330ac4f28875116225e4462887b0e0a02a445c889312ba12ec3a18b3d099a23e2054c06710ea23142a7854d0152154c4f2887b014e22c44bc80eb02d602141ba887d0323019c43a868f116225e44b488c311aa1d3c05589811a22056c1298782815321d445888c50a9a02a4094cd110e3e27aa054c97910ea22c44f288c50a9e1534075858f015205ec43e40eb99ba230c43e40a980ce279443a88c50cba213404283751302019c43a88c50aa62794350808502ee0dd40b5825301b2028c5068c3d0cba2e9456e89f31506111c5838b8f170e21dc2d989b913ea2b2443f8c1f15de263407581e9140e08e427b89c118a202a45898c5f18fe06445b78671025227e2426c875116225e418d887b0e3e322c382458f9436019c583816b13e62a0c3508ac914da21d44f2858f1b222c4c56e891f14a60214462854d0a9e154c1ba88b112f2094c61e8949141a21f40bd89691186235466e80ab131a26040ad82e301461f345c884f716d221340538a04943721d4462854f116234442f0887d128e21ea502c067174a2d1c042817706ea307c458897902f625a446188d519ba26344c08c5f05c62bd40518b9116c627e65098c710ba127d643a88b10e3621ea2c7ca910b1d279643a887910fa07960f28311985623120f2c54f0a9a0c4443d416b90ea1a3c47985e10bc61a3c458897910f61f1c28e852d02d607924e0cd6d14da33140b1ca910b0d00f60338085044a00f40b145d197ea1fec3ea85d0878b2dc41e247f198be21f45fa8803161612cc5b880e3139e1fc2234c50103c611a44b4417790fe05da4d2c30118e62f824cec99d1b3514662ca85191b6e296a408cda1102126761da8b908ce3226c338471b91361c6a053c89b014d02ae44d80aa82b7226c0ad417b913605ea4bcc89b0ea5167644d859c878b226c1e24639913618e2356c89b0d590ed644d83b48457226c1154969913620023a7c89b0e9d079644d81e48e3f226c38f496191363542389c89b0e25257644d875c8623226c188495b91361c2a353c89b0d4d251e44d8b6a9287226c2fa470991361c22382c89b0e091c0e44d87028393226c0e449199136338a47fc89b125923de44d86f88823226c208419991360662479c89b0c6d167e44d859e8b2f226c2cb44d19136134246ac89b1709231644d84929187226c67044919136124245cc89b1251123644d848c88eb226c23a4469913611a2230c89b08c1103e44d840e83c7226c0f14409913610221dec89b07790eee44d83ba9163226c443439391360e4a449c89b018904ae44d812a869f226c1a7434d91360d32441c89b162121ae44d865290ab03ac06c481d909a) (ReplayFast.packedGroup 6 0x39e0bb8067011601a4128816f03ce350424e817108b20b441ba80e71026128462a838b16760bdc4644203909e022a01ec067011621f41ba816f057e00f40f381dd12a2204c141870310fe05c42208c2b124a23fc43d403d8116019c0348085129600f443f8067011601a41288d41093a1f4417e82ff02fe1284445403d80ce022c01c816f04a2080c43f8067011601a4042894b00720afc3b1806701160dd41688039088227440b8806910fa2494128880f052200f442784f6840721fc0b882b7101e1d9401b8977102609aa0bfc06702fe022a0ddc067011621e40428375152a1d7c4a241a190ea23142a7894681db04b4280818d09c627a443b40db80ce03740458c7110fe21cc2548b07031e281c53d8a571ada2fbc0348ac9198a2c4c5298a51010a317c0a8845905a22f841ba8bf510f604b40d084ff03ba0edc263817d12fe20240768133185612740fa8a3d152a269458480db161625f44a1899c834305dc033808b01ba31c443f887309522c1c0c78a0714f6295c6b68bef00d22b246628b1314a6294462f84a108b20b445f0837517ea21ec30b8c55093a0e2c0dd808b00ce21fc61584a910f604b427e886103be023c0d08955116223fc1de834d13d626aa0d0c08b00ce22141c5887f093a02144398151094201a422c82d106ea26344c0829103d20684045887316a224f410184e4834307f41d0824d0342019c034808503fa094c615812d1162195a0d0c1a1011621cc15582190a3e318a0d0c1a1159e0fcc1dc84250cc2102c13b84f70fda222c402831283772a3426e8c3904b21d6c02788df171e23246cd84ad1612272c162857316e22c2c4be8c0b181a28f433e83450a3d036e0458067001e21cc0a8887f094212a422c808506ea04b45b889cf058a15cc4ac8a250d66036c033808b044a276410d864c81b706ec303805d0076036a0fac067011621fc43984a908b202141ba812d09ee012c54e88c900be036a0d0c08b07161f2443984590d7e0bcc20788c90692147c4f04193872628b20c7c17700ce022c43f818f0323341418c831d0479063e43f818e825b21fc096818f98e621e2096c87f02ee022c03380e990de341418c8ac081cf05d404540db90ea23144b0855301b5037660f817681530d04629408b90fe12a443a887d116225e4074887b011602a443a887f01ba039c437868f11621d3c6ac40e9985625a2073c06710ea21fc06e886f0a7e1a3c458887b01ce15a46d340e790de14fc34788b109de108c6ac40a9985603a443e808b0152039c096887281cf21ec07388770d9e21f443a88b112f225a4267808b031e1a3c3a7861a831f019c5d28add015229f45388447160e2e3c5c388770b6626e443e8875116225e44b4889317c21a845648a6d01ce0eec4e28d911626171c3d38b6f11aa05dc43c83750d9e230c055815b010a2a444388251183e21bc5048193056a303c5fa81a081cf019c43e808b10ea064443d80e70a7e158c50481f5046d039e033887d10ea22c44bc80a9011606446158969031e21c443d889310f202141ba8409077602cc128828900ce022c43a8b07015221f456e86a11592271453e8a7114da36445898191185621c40c78ba5171e2dbc43b85b3024a2a441288177183e1eac1be856b10f22f8424680850b8e21ec5fa87fb1412064c07382b5181e06863e68a130b0a190c58581a0851307d411b8a090d1e1234248890b09721e0211bc067032221dc2d98b07015229f453886a1159229b44e28d9116262e945c78b6f056a284c6d0812510222a44607887110fa21d456e8c2b031e05dc458897912d2094460f889310f22f841ba80850b6e064c5fa880317fe2e8c585870103432ccc356418f80ce21d40458c2b031d064643e80a910e603a40458c2b025b019c43a887f10e205c42208039034222c40bb897912d204b40338875031f21bc347853f091a15a42c5887a825b019c46a803906f20944059841311ee0da44eb8879093a32ac144808508fa320a074c8e710fd022e548808a81bb30ac033887d10ea22c40bb8979031e25a443c88d51a09022e615887d00ce21d40bb818f10f22f8458380a914fa29c44f989db17de36445898add088e29dc58b86a101d2294443f8ac9123e21c41288c1f116225e44b488d5032221bc5048a230166037459f8ccb1a0a21ec5fa8877171e2d8c5d28dbf187619642d9812d0b0a039c5ff8b0b0f9a285c0458b330706136c3db83ea8323019c43a868f116225e44b488d50d42063c43c808502ee0dd4054887f10e2094443d83bb08121c1429681910e9e12e42a782370166136211bcaef0f92339a0c8c06712f221d4382815311621c6c4b483bb0d1e21e40428375015221c41288bcf081a153c0758873032231445c9418f90ea22c443e888312ba21ea074cac9015229f44ed8871160e21cc50585c0815302a443c80d190ea22c44bc887d110630ac47b886a815321fc033887502ee0dd40548a091ada21bc05988b1160e25e443d8bf518561a84564808514da1e0c6c88b1310fa250c4b488d5112610246828be113d6049406888770b8e201407380e9015604ac1a787030522058403380a910de21d40bb8bf5185622c44bc887d12d223546828b07141235b43508ac914da1e0c6c88b13174a03445c78b6f15ba247c59a8b690b0a049443d889317c2171c3d38c1f1616))))) (q (q (q (ReplayFast.packedGroup 6 0x11842938b5f0ace164206dc08b00ce2334128887f10e62a4425481710f46303c5048a0704c630ac4668067011621ec34788b1015221e4042837510fe26245af8780814f21fc54889c5095230ac2ce402d90f621f4053802d14f621c443f84a91522038c4668a91015221fc1638c2b01a2250c204859f01ce036a071c8770d4e30ac0338177119a02a443c837510fe03444a188d501b6039c57740a790de1f1c0318067005a29ec4388c71140e295c2e080a704a6092c466886f1162038c05dc5e118563442053c05500c6019c01e80dd0116233453d8a7114da281c52b812517c221fc0538db30f4e21bc296868f10e202a443c808506ea166c01d80bb005e1f5c00f801b10ee16dc4028a5b1616219c599820f040a291402e8c5f08ae2dc451287b281cf094c33f80670d4202a443c808506ea215453c40db8d42233404589eb11623444333866f14f2151c3d88633118623b205dc8cd10de1a3c43888b112f221fc05d80e309fe17841a684a91856072406d40e390de21fc2548c2b034102ee466886f10e221dc4f480bb119a05dc350806710fe21c42548a91100a21bc296868f140e29ec4bc80a910f202141ba84ff0bc206641a685bb102623cc2278aef13e6298460886bb09aa17bc2cb40bb9856251a016c067119a02a443c808506ea094405d817700ce022c43f817510f2127412880a9010a0dd405f8d350942268c61580d111aa2bbc1b5802d1642137467c88730a1e054422984f7152a353205dc86f140e1a3c296859b00c6015401e80dd0d42019c0458d6d14da10fc01c8b8f170e21dc2d9803310fe21e462f808517c221cc548817108a6161c5fa8cc50b822c4c5a385b7103a16145ff8b09161612cc58289f71296083c66440a998e221cc07380bb119a022c03386a110e621f443f8453016621bc43d87c71982038c6c48879010a17842f1886308c20d84076868b090a1224615849d12d2079c1c981e3076a1af41158877130e25542688431015103b6439808b00ce2334059886f10f6038c2f085e308c221fc66087f312b502ee438803d00c6022c033805501ba21fc05b8175134602ec58380b3140e35b45368163198a2c4c5a38c5f024a02e4679812d10ee2e3c00880150b66284c076412d80c6022c033803d00aa03745fa887f016e05d44d18c5f01762c1c0598a071ada29b40b1812517c233145898db30f4e2c245a3887d10f602e46798877171e16dc2c285b314262ffc58585d10966283c58140ed96c61742073c063119a022c033887310fe02cc437887b0f8e330450380e31b1202ec58380c7056a25e426c852d0bc2178c5af8461043a1fcc3b340e3919a019c059886f0d1e30ac4668067179a22c446640db919a019c04586a1014b23cc43c808506f22f34688868304a600bc14e8813014903464668979116225a2053c0631ada29b452b8069998a2c4c0b240638d422b2202acba5007b21cc0338c2b00c6015443e887f007a21c4254887518e621e40428375025a21ec4bc88b112c224640d080a711aa0d342f081c9015634444c0815b04a6330a031c87f095200f443a812d018e21c41884055811600f443f84a910ea21c443e806300aa31cc43c81511b12004c008800f0269018e0338011001e21fc01e8871095221d4639887906ea0c1c4028aa910ed0156045887f009600f443884a910ea31cc43c812d08b20b440a880690cfe104402a8cf1036a018c654842709d216c2034c0670116034403380dd007a29ec43f84a910ea063c5038a57160e343c0348ac91522303c2e0887118e621e4008801313f636ec2818c5f14e229b46628b1314a62f840968bf510f606340768c2b10ee2e3c4b3881d1b3625f45848b0b0966038c6c580e714c10346068803d14f621fc2548875031e281c52b8b071a1e01a45648a91181e1704438887d18e621e40dc804b010a0dd422c89e7119205f440980da81cf25844f940d180ce037401e8a7b10fe12a443a818f140e295c5838d0f00d22b245488c0f0b8221c443e8c7310f2004400989fb037236ec62f8a7114da33145898a5317c221ec66080d109fe16ec4098617057a039a068c87f095221d443e887b0272034415683bb185611a209cc067011621fc2548875007a21c46398879016e05440098011001e30e409acc2b03e903b603380dd10fa00f443885bf14f621fc2548875031e281c52b8b071a1e01a45648a91181e170463988790022004c4fd8dbb18be29c45368cc51626294c5f0887b031a039e43b8b8f045e20746cd89f3161229846c58c710fe1034643f84a9007a21d44388c7301da21e201ec03d10f221fc25480d0807b21fc033808b00d200f40a8816f0772052c40982d1094205c4492849d08b2021442780e704fe289c49e8485026a04e4033808b04a2084c10c8d2d129d04e632684f7129608340a24135886605c422c872302fe022c43989d9111630d463140e782ee019c0458069007a05440b783b90296204c0b882d1124a10cc250849d08b20dd4128895118aa35041c589ee807b30ac033808b00d205c422c887d010a0dd40b7825110f600f447f895511062d1409a8139102612840ad85970e06080c51484f712a206ec0bf833f02ce1c8c431403d80ce00f4034817108b221dc0b781e70406039c033808b06320034168825116421b7c67c8a3305221c644a789550fd5) (q (ReplayFast.packedGroup 6 0x2414115401b8036011220ec2870f5d04e600381390ed5105e120834b09ed00960128508873b0e7437543ad90ee1c341d64413885e222a208cbff1825103e01d84e901a9102e0e8811f04e10fd619a83e687d70fd447283f8878b21c42de85ff0bed0ef63bd85230ed90a5e43c829310ca0a5a1ddc10510dd0ed609f83e487630a4c06e42d385a60b3426e43ad90ee139c40689068747011c0da43a196aa0a545ab4387870e21ea1cfcb5505262d5a19ac3ff0669039e4c380e70ecd0e7648086e887270e4c437439789f2058c35d87728727097c07a4387870e058c3b6438790f624242928312870720140b7433798d231dc643433587fa222a199c6490c7d0cc61fe844d07f10cbe32485250c7d0c4e43d816309f21aec4c3415b8d76056a174c08d01f9037615780dd0dd50b9e0b184f90d5e0ba215ac2e711c20ad2148c2c70172274a141c3ad0521067e1418984833b21c4222813f033a234c0cf4311810a263213cc879090221e4409837104f10a4e14986b510ed05d63cf855f0d1205d2183c437058225d217fc08101b1035e009801110da02cc06b417f82fe21fa021c45d00850a6e247829a853312bc1c34247895e0a6200ec247003909f613e801d996a0072100ccb30401091e64b824684fb32541234275992209d2123c8dd194e091c64f42758f3a32941238c9c84cf11c4241847f04cd01ce27e807900e5070641a883d107209d41f340ff8a020a141d4827c804f21b42a2802680b321bc02f805901fd05a64368571120a15d209dc50b0806051c0e0813b02d10bde44088eb08d903e607c80fc85e714ec40a42ed8ada21b2175c57110d90ba63aa887885cb1dbc43d42c98ea221e2162c32f10f10afe1998878857b14cc1d142b985ca21da15bc53b08bd06760ce88708347068c43841a5834a21c215ac2eb10ed0ac63708876855f1b8c43b42ad9046220207bc0f710dd03d607a886e854f21d433f8936853b0b3c16a84dc85230ebc26e401d803a32f2100c01d197507f60fe88cb04010a262a8866484ff21dc17688a105d109e6147833084eb0a3c43c4273851e11fc1ef426d8ef21dd4446426b851610041f14267903e1c9c43c4247993200ac64d401d803a32e42398cb6803b0074440423b874a05da0dbcaf104762bca0d9cbb3178e2f246bf407190e606cc03881b6847b1ea43d2888c842f31fc20b8c80800b21dc176805707ce0f7c002821681af211401a80d6842f056427b41bb886210f444540f187c2016e200840309ed00ae21d887e8053169c2d4888c804f14442b740258c0a180444640218c061824446401b803622ba00fc6d309c5006e43f801b1269007665b8cb9037620ec43c401b803a006c02d821710fe12a4012886d004e21c449984fb003a006c010801f00b60094436802710e203c4014887700562034439886f01fe21fc262826710ea187c33f885910f619b442585e1111e129440c83b1123908de23f83308407080c43b422f8d561d52115c75710f108763b889090edd086e20e888a843303fc43740f990de22cc07c420f90de097c07c420d90ea152442b866a840b081443c412d90e217cc09685f0840b0cd44718336840713e442386cb0d521b9a0e4c53b039107d663f84051901072621783fd0892117a0ddccb7090232e20cbc19710ed06e61f188e307c9063e436867f031d05fe406817e8343150424d4199848e21d20cbc6cb0d561b8a0c7c86d0f4215242b7409590f614c404a417f874a10b20bbc3df07ce056420084f682eb2144418880b10bd05be43b84e70e1a1b9a0b1c7770ef613e20adc39710f61ddc3b8415790d20a9a04ac869012901064328040829703e4437405790ee0b9402b82ec8017217400541458f9e002a003c6c9000d04e6360800680071a8c00141358d3a000a096c5d5000d04962d6800281db14e400340eb8a6e001a073c535000d037628280068013002425a800a81b7126400440d1873e0022054c39d0011001615c8004814f0ac4002400184f20002050c275000102761398000811709b4004407182ae0012036c0a1000901ae04e800480cf01c4000406580da0002031c06b00010186032800480af0184002405580ae0012016c87d005a00f661588f701a100b643f8165005a353c01688711856019c0bb88cd14222d8444b88b112f202a443c808506ea21fc43e80d111aa2bbc01e8177119a022c033887906ea21fc05480d111aa2bbc5528aa310e6074c0ec88971a1a343c4588979010a02fc1b5839510f6250c20489eb02a2114c4548b2112fe211427b87c313fe0d2c1a386bb0c46222c31a82551216036201ec86f0d1e23140c9854f01d626044c681e910f61f0c35d85ee805b036c0318055007a2f84016887b014e17043ac8cc5024a2c4c6d987a710fa015406e8be1175614645858b3318be00f402a80dd17c22eac28c8b0b0b5603742598bf517fe2c146058c0d147a1e1c2218c710b85036e073887d185621fc25488cd01b629f4068887b0812250c4f588b101da233404586a100ce21ec4a180d1081222c44bc80a910f21c240d0893b055e065c0758b4481db03b404588cd01b629f4458887f069a23b454886331ab2201a076c9411522201a073c8cd0116019c53d8871116221fc4398a9109521e8c6078b1701c7282450389f30d1e098c38988f310f61c7c2f085e313d6) (ReplayFast.packedGroup 6 0x147e4d0851e8bbb2b8c35c45d98eda248c3b545d598261b920ccc87504ba06622e8c51b1761173e60a86e48b8f287c0148a1c8b872bb42c145c19796160a2dfc923086516f6227885a8b63142c42245af95921186234857717061182172c77b05c916b624180448b1f2bc457981b70b1d10462088274873f26c41cf45ab8bba0e7a23dc9b108f513f62ee847a88ef11dc56240b5816a2b12144c28910e9104e27e88768753005c0098412847f154c11f42cd87520b3221fc43f10e5055e35f81568353300c0d4453d8f3628d2299c86f151614f444542bd8efa0af20cec86f15160672024c86f020a012212bc07904ad14a660b8bf51805123e422814a88fb024c07a446188c2123a20fc41f18fd10865848c17084111ce5838582882329ac299424988e611f20ccc8750492066207ec52901f9069620886e48347069444f81a287430e8456145a984c219ba2d1c84501f5167e1f388c707c1167613180f48b37011c0a542898d1e0a22206c553048a10322ccc11f0235165e28584f684b30964138441f883e32022c1cb0f08f9108658589cb15be31dc64382750039107e20f842109ed14f612d814a89ab13544374527908a03e225cc87b0f8e14f2243c371097110ce43d877b086512062888526855b122c24382ac88eb04fc23a4201840222d223ac48310660f7a216c6210b0610b2239c5830c42120201fc583007d11b62c1862108e511a62c1862108d911962c1846488c3160c310846088bf160c310845e88bb160c22e444f8b06113a226c6210b06113214ac6210529032631080c9158d108e310872b0b0611d44cb8b7508d1007655d801d08451646310858308ca23f44c8845e8b1f08c4445458b92e611f202ac05500be233a1e8c3d107aa26321c6c86f00b603741c68395066908fe130823f13110f8e1f388cb07c503de08980f68b0f0de452c41a9982e06a227ec37f09f915ee1bf82ee8aef264c24744f590ee13dc01a84f485df00d417745738b0621bc5048a2308b903be43d876b12561da2070c58301de03845048a1d08b90dde09b8130838b160c1bb81c48ae314645d841a9961606a21dac4390769115e09f8b4486ef115c2278b6c84d70a2c13588cb07cd0db61b683768adf13dc2b6c28d02ed0ce623e8b6685932ee41648bba83b715b434b419983b6066204dc98d01360ce223ecb1b08f9123e58d848e88eb2c6c23a4469963611a21eec47f027e0f7447783de8adb245c156456b90fe0e942b4c43912e9159e27488708ac321b43d584e91315157e44088570e661a5a2aac13d08060f922a1c87b0d761ddc10e45418bf224042fb453d877a0c4a29cc15907cd125612981548123024419b40b5816a2d2a0fcc49509f1022e0fc808b03f514de43d8767124e1da229ac05500be06d2299cbed0a63321c59c437786ee222a290c79b0e5a1e5a075c2eb01d6262a0f0c4831066078228fc8810bb6246c15644fb8aa6199a199c59910e213ec01184e300760cca1bdc37b139112363bf89c688fb1944246447788ee2ac205ac0b515650e7e23e839f0db5146e23e8b9e8a3311f45ce40bd817a150c4374509817a15544374279907209e2166c2cd06321072272c4e510fd0c4643c847f062112ce12f84b2887f05f421f4307860e21fa164c71112ae1c5c16442b5856a21da282c49112c50bfe17f886c843b087443d449990f61c9c425876c857313a427582b881fb144429e40fb90de03ec45280fc866f21bc07d88a70431083e33f8af880432a8c0108aa4824321bc028820e803f1b5400f410b8216168c436411b866a046c090805a85ef302c20b8c0c838b21b44f98498835309d44c18336806700cc0e281a883c3220424381e105ed13f601782b8882711fc146823a843710d4209421798fe320410b821a831f021c0c7879b16f913d643b8437127d13be05780b109b9139622c8306898b21e414684c489ab03d445b80f689a322143b344cf90ea156455a44c78c3e212c41244c590f20ce445682be897f029c18484f68093012407c4087810e146a117c8790f3608ba25cc877051e001225bc30b1115095e12b81f8896b221407e44b390ea098430f89ec895f00d427b449b8aa221ba0c7c86d09d2063a1ddc5490aa20eec43640dd829601ac07a40078dd6037400384f881130354044897a83df10dc13941ed83de07b41ef4499889e115c54342c98a1613e2022c879008a0b221d0c3a10db912461d089a6891f0e7c368448d873e1b12240c3a10db111f61cf86c688f70e7c4d94477874218620bcc3a10bb100fe01f83a102f102d61d080b488eb0e841cf85ce88e70e844b8446d87421b5a234c03f07420e7c3184465807e0e8447a4461807e0e8452f445f87421a7a22ec3a109e9115e1d08698889f0e842bd444d87421b0a14ac0c9135109f6232827c803b119400e427588ca09d2149c293052a21e2223c4f700b60a341f0419990ea22fc0cc44438e5e1cc4271443f88a605342e9419d90de02cc07d403990e200e4128819c887b21b41bc802f01a90a961528986887721e4042847f058910ce292876a886321e41ba8204885b00fc1d08a38877b0ef443d442590ea11dc337854f1129108e25f82011429032606483a19482050c521439f873e21e41d042e785ce21e2037c06b00de03621d8c8770f360ec2199c5b9114508ae2908332808b))) (q (q (ReplayFast.packedGroup 6 0xac2528881185612a4250849d001a30c4129867910f6054402f8267078e122c566405f82a2116443d87270aaa040404b838b05ea017a080c84b020208544a8809d16a50406080820b044208941138b5307d60cc408d888b0d7e0dbc25f82bd11f104060fe81ff00f20f2c26e809d00c50346154829680130024252888681132e640d98bb3162a26d460189bb1386108202fc0630796054a004c4a5110221ec02f884b10ee1eb422c800d012e30ac252888110f61c9c2548c310cf219d433f825309421274329826710521cfc47c86bf00c60f2c20281530012046c37986ed0dfa2cb427585e911560bcc20686930479017e252888110f6212c22c800d012e21dc252888110f61c9c149805f140e014413180b30722226427387c70972142c4228101110a14dc37980d080bf21dc252888110f61c9c615800d095230c433c808906ee017a0a9c3ff07fa100c19a8b5113b207dc03f840b09ed034637682dc819b05c42b5408990ee1294440887b0e4e30ac2548c310cf200340ee805f88b20334630805f01122f7c0fa809718e22c1c5c78ac9052a19fc4f981c5092202d456a88db09fa307c2fe8bf51962323c07784e70bda29ec09c8ad115d61714589851901a103be149889881a323a425c89b70a1622f44fd89bd085a2c245e589cb0b0609f45cc864f03661042044c32b065a0a1c62a405f894a30ac4408459012e21dc43d8727095230c433f82530942127414987c907160d441ae83bd1132054427384eb081e02244558087010a0b9c28584f700be047c03081c90236028444540cd91021c9c1ea83cd07b20f6c4198063013a0544566868b055a194c3e987e312ea079c30a889502e230e42708257114502a6242847d0a6607340df40a1890a2b3204bc1eb032a018a033c853105e2082032c8470561018e0a883f6801b1294440887b08b2187c425800d10ae157c1dc8065012e1294440887b1096187c0068065050a018c437855f0772116403380af18720c1a033c067094a220443d884b0c3e1c9c00688570ca620cc03288e100c621bc02884830abe0ee422c85550142097c30140a191c20a2c437805108b2189c2aa890b0cde211412982db0ab60be435f8600812f21b42a489e3060d0196252800d1102215c30f8097094a0034031806700c9025e436867f0a92090a032c87b094a2204425872708b20a4c437805110ee1e6c1ce86bf0866187c42b8653106617c4241855f077202cc032802b0c3230e422c886f00a2029c31385550c0221141744067894a0034031839110dd01964378051014e0a4c43b879b0be602cc2d184b301ea180c442850b01de14dc3c6800680c7220430f885709520a22006c87b094a2204425861f0e4e003441c8c2b0ca5003643d84a51102212c30f872708b2188443780510722029c61584a90942292432983b9090620cc00688e1050a018c14288e11102212c30f8c2b0ca6120c52483b908b221bc1c88051014e161c05983071872019403380fb07ca2112031c86d0cfe242c122826101ea052c06e8307110a30e4032855506d21f4402584f70d7e140c29a805f021e1dac0b1815307de0fb40e4877d0c7a0db432a81a0801b1294440887b0c3e1c9c3108c2b093a12a422c886f072201440538877001a129443d88811096187c39386211856194c24184a908b221bc1c88051014e02cc031862110de02cc43b84a5110221ec425872709421274254839105260dbc3d684b505ba1294440887b1096187c3938c2b0ca620cc2418a49077211644378051014e189c437888110f6212c30f87270ca620bc241866f04a619d437986f50dee14dc4c38565110a09b407d853b020a21140668609027a08ca031ca5901420cac14b8247064e0c94031806500ce03d407d8261092a2112006c86d0cfe1eac485824504c203d40a580dd01a2003404e80a1050e025417c8369012e02a414c838481a303441b4832b00ca08bc14b429b8b5203d2117c22f0649034643b886d0f560cb4068829705360e1224ac4950cdd189e05382610c06123c2138554846708cc0fb44b590de02cc22c839100a2029c27d86bf0866211c28586ef108a12d429b4623813a028417c83f706d202a419a462190f61294440884b0c3e1c9c540852d185612a45248a3f09762cf4266861b8f8e14da2f8c293013a0a142f8404b89ee1f4402582f88be321dc3cd839c8b1306042f885888ad305c42b44619805625d21cec87705f21b3438782dd873a21da16dc2db05ba22aa304c86f1516222c12d83368c0b04e46234411882208021c4cc8f04e9073e0a38acc836b073c0a381b485370a6c1c445a390f61c9443780b30f261e3c1d889870a6e058c442850b0b450aa612382a88563058c27382b08b9b10b45c0422f848e0c9a09cc5050b9903b643d80fb11562214196863f098204e40b184f901da08ba247c86f00e2123a301c86f014e123a1f2c13d1272057c1f2452790de029c293460190f621bc42284f701f6140c44288910eee03ba2ffc6bf0ecd029e0ca80a705f102464378103012117ee0a3840307d50a46111829088fb21bc0c2817d09ba257c23e4291827a24e2027c04f052113ee02883910e1e0be2122c24509f517de28c8c088ae721b44f9857288db16bc236860d0aed17ce43b86cd0dda1baa2f8c90f0cdd17be571857687d310e409f847f07d1) (ReplayFast.packedGroup 6 0x13f45688aeb0b8a2c4c28c80730d7e286447c857f0e86281c5ef822e80e7018c5a983c300bd0036012845900e61294615802508b21864025800c80e70c1c43b4057860a04c2025c4a50df10036486888110f6152c52484bb112e139459e86ab0019009625288810c3e009443b80090a7e21b421b827f05fa0de40c181810a9a153c2a984a5110230ac6188253009621ec39384a103c20f8c1ff82310ab6046424e8100809730ac0c08183004a21dc21b80090a7e21b41bc805704fe0bec3e68b07159227cc0e28491016a2b540b88a7b02722b4457585c516262e4428c829511b60e7c0be81850aa2307c4868553094a32c44408add15ca31c45bc8afb03ea084c06785830bca31845ef8c8f044d009625288810c3e129444080090a7e21b4012887b0e4e30ac0c081831862094c0be81850aa2307c2a98cb108b22c8c425852d019e120c0a8804b0f92286435f8b53042a082c0fe807918720d6c586404b8bca2f7c039804b12a2085400083f080970a440258a0700a215fc50c876d0d7e1df439f874105f213ec4ff86f30fa20b72025c86d0522323c25081f518c231c456489f3038a124405a8ad502e229ec09c8ad115d6171414a88db03022c1c589839f08b2109c24e835307c60ff420080a100ee10b40078a0d179601e42c18c390a360004113804b171d01ce0c28b0d1872254403c8073041207f2118c4030fa20bbc02d41e191020784646422f885a17041134025985606040c18c310cea1a0448684a511022de443d8a491646192c2a5884b105212ec4d584cd11f228643ba81630f9615f42bc888d09ce1c84012422790f62fd42fe8088842722043e4887b143229242a584cd191507fe09b84dc839321bc42284f7011a0cda0ddc53907bd036e0838109108a04f41ef83e10836086a056c86f09aa03ec12d8109020a211409e83df07c2086c20d80db04ee106442280ad09ed06de1c9829a83670f1442441a1827a08d40fb412190de014409085a90295059e2a489e2816302c4011415d80f21372067c881147e033c2a7808e82a705c44eb81be80cb21dc3bd806482632bc457981b70f9a08c418484b680cf1a04033412f94222d8427c412382f22ab45a540a182a2287c50e8a2b024e048c02d80a0820328dc0dd896e80130b4400440fd87a60f3c49c40ef83ba0dda056c07f015903b626e895106ed033e2a68a3e811f2204419851e80130e94047886f00a200240c18c4d08b2002454f84a510f630ac47088810e4e00ac1498a49019e21dc3d584e90a1a0abc00189ea819f21ec25288810e4e11640048c2b1492187c54f8183011e21bc0288c4911c22e3c504844f092202d40648a911532181456b88db10962c945648ad115d6171423d83c118fe15a453d8c61005632c443689f31446117c5c086950a3203bc4368c71171e30ac4378c8f10f617f45fa85530cc6197c5838583173206cc5d989b5137626f4067855710ee1e6c436886f00a20a4c4f58003099a10cc1af83b1055e0b7405384eb01da16c442340ef89660e4405380b3091d033e60f8b09139609f4327820104ea321c63b8adf1616305c6018b1517be0cac1968a58811f1294440861f0012060c04780a9874a1392047c3a5185621ec252888110ee00242f081830e4e0a4c22c8a9f112e18641e083d3079e003404780fd0f5613a44f582af000624a42458c6c811f21b4440887b0e4e0544566868b164a017e10a820b12710036440887b0e4e212c3478a49147e194c3258b3d0006133447c84330e7e001a004c3a50012003405484a500be21b4615867f1102187c04740a990de098c0288285072211f4272408f895230c202fc009001a017c04783a480bf013c437826300a20e4426a809300be059c58f408f894a2204615808f095230ca047c4a511020024615828508b2003404b804f06f202a40a8887b0e4e25440778285009e25441bb84dd00f212a46158459012e12841bc815110f61c9c241829109ea023c11281fd1272094c1268255079630c40318acd102e1afc24288f9146e1df406782b481df03bc566868b0c3e194a077c3cb08060f1c49c822509e9033e06780ac8153002400682df01de1294440887b0e4e30ac05484a5110230ac2548009009e0b8c170800d050a25441bb84dd0c2e01e461e861f186103be4378b8910de098c028815108b202cc1c884d50a4e0be4049809d187213740df83b702ba04bc56682130261019e3d4806680131294615888110f61c9c00480a987722922004c293094a2204004886d0cfe116400680a910de014443b87ab0722098c2748027185612a407785490be224dc23e801f0c320aba077c4a5110221ec004886d0cfe0034054872710ee1eac274802702021294440800910da0034054886f10ee1eac1c884831066187c07741018c3e12a4440886f0722054433f8c2b0ca6176c333848b0a8e0fac4d083c701df128424e886f04c601440a88459012e21dc274867f1856091406e80f901de00ac30c855508fa13dc0878622815321b4615853f095228fa004c009001a017e02f815110de098c0288459093a1284059839101f2180c2f88109015217ea02fc15110de098c0288459093a1284059839101f2180c08381090bf6188c0544009985621dc252888110f600242a887c10d9a1482004c4a51102187c22c8877001218640be8185100a)) (q (ReplayFast.packedGroup 6 0x5dc3e8857a85bf0a2c27b42db911233da165c43710fd0af6150840104790ade0e2885a852311fc14842b590ee0b2c209415790f2055c18842b182ea22220dec483037903de437804701ed0ab65158a111742285a154c87908f20d1c162420b9962082a113c8710bc2089a0a7c137029d059e0c0816710e905260a483f885370e94431429988920ff411e42978bb221ea144ca4b166a08ca142c48308de2c8a111c28d061a0b12105cbe90415055e14380a881a31f8c3e987df1a2d027604e80d102ad07e643d85250ef6212c39385bf093105a627b805b044503ae0b480eb03f106fe1318051037d09fe00d84dc810711fc04142778aaa238400441738cce2624439826100a2174c0c1817310e1099e2388267110109ae23b8aa3016a05e446b404190da21dc2768040818330e4060406588be0192050c0a110e104c6098886e84b7114c06642578ad221fa030c72500c10226130808880cf202c03340ef875e03ba124cc2b0489035601d80d4848f098c24d89de80f301e4440424390f20a3c11b423d87f623441fb423b8c0e20da111c28d0b3d04ee111813a84670e9427b805b051a0fa2118c17110e108be43c828f0621046e040805b07c5046608d85990232016a113c8710b721a1a10cc86f0722014406e4217874a0cd40dc421382060bfa03dc87906ea01ec4c64083810607ea105cc0513862c244e5827d0c9e080413a8c8718ee2b7c5858cde8413120c66d41fd82d215d4175808706fa26320f0c26104be21d430f890a839f11b460e857680af015c27b41ad89ee0a2c0bb41a3880209aa032c0650b05057627b805b039d04e626882188263098c048400581360012092c8750ce61a344c44121892221cc5488a990c0903b64388439027e275c0b880ec821f0a3c19d41099546285c0d680dc80cb07142488a99155a2b4c2268be300c9007613a801c820f12ac2528928820321bc049859c81db068c43840db90de28245118464819f0e9402d83b4815b114c0bf40a9850603b200ecc2b0039023e18582b6811322142c080f480f3187c34b40778c3e0482039c86f00a212cc1c8814a80df21bc02d8335008e096c087814a80d727cc436886f1412288c2d74065838a124454c8aad10b62b6c5e58ac908d209245c1858a80c71afc1f8400185a2000202bc05b05420fea000c4a50002012e615819b10f5009643687ab09d20bb2004c13d08060f82000cac9052a00040258a09089e124405a8ad511b6002454884a915322c1c3028ad115d61714589839f030601940c1891300d621bc0288183094a30ac43d8c4918c222042598459094212742f085e308860e44059814b091e041c0848061042e307c1d282a1153e0c1c17c842f171e015c28c8b8f10f621bc2528cb118561164638802505422b7427d8b2315ca01cc57d8bdf00c501ae43685610a2227ac1d287ab09d211641838619032d019643b80a8801330ac000800910da19fc2548af880132b2414a804b1412113c24880b515aa236c000886f00a230ac252888109660e44059814b020a037420f81071446127443d87271412113c658800908b231c41d2838d004a2b7430f8b2310962ba4133883304760f84630859f086e04f453d8877171e13dc09c82a1140613ec23d807317be018460f8897160e199c589867f0a3227cc2e68063991e225c239822680c31b3429e404b800212944408c2b112e28fa000c3a50001003609e81f68003154c0068001004b21bc1c8805104c603d404980dd01f203bc22c8025054631aa012c06305f2018402d400195920034504844f092202d456a8add15d21294440861f052a236c437839100a2154c615800908b215a444b8a7b160e04e45688a0315ca2c4c1cf806b0aa61294440861f009621bc1c880511856002422c887b1646120c4198001094a22042a9861f009630ac43d8b2310663184241884b112e2c1c64781f518e221bc1c880511962002422c802b086e10bc21a8b8f0a32109c25080250bc2197c03786bf054202b4442806480df2e3c43b887b0bfa2fd41c8805105f213ec02b807315f62f7c2c18089183e1e2c1ce86ab0fdd009625084a5110230ac43d8b231066120c425861f10de0e4402885530012009435f82a101b602b409088850cb60192012c4a1171e21dc2528881185621ec591883318c217f45fa81f50c3e21bc1c880510aa632c4004845905f213ec02b8afb0b0601cc5ef8089183e155c2ac87930f160e741b18359004a2cb43558b0d110a13ac27181b7004613fc03b4001953e218c1f1855507fa10041ff849d09422114056853302420dbc129867f01b201bc03c817718720c24586800105f101ae436867f0a8a151c0678a9f036e048424e84a100d621ec44087271646023c24183e302ee043c0888334819f1294440861f185600ac21b80a112521bc2050c8770f5613a406786ab0141033e2a2867f13d61ec409288a28143000c15740658ed613043a0873f00c901de0ae8c3c80e71d0c3a3874505ba1bcc37a821c80af015c2c7402590f6212c43b84fb05ba1d043b586fb0931003625288810c3e00342a6854f094a2204615887b0e4e078463084a5110221ec39384a103ea31c429f886d09522c1c0128ac9052a27cc0e28491016a2b5446d8551183e32c461584591646212c2418c8f0ad225d42728a7b093a10bc5c781390142) (ReplayFast.packedGroup 6 0x21fc066841110e2002c0008be1112e2c1c53d817914120b5c1958469074a0b344378d05063a30e42728b8f09fa35a45898337117a30ac3078a910b7a1294440831f10f62c8c415883110962fd402881f508a631c460f8c6101121f143dc8021176a170c15684551612272c00e8c8716e22c2c315897d0c761d84606408990f621fc066800b059a21bc682831d1872014422980b3094a22044258daf082221c444b8c2b0c1e0774015842f074a139443b8bf5063e1284511839114f607d46388c1f18c2022407285030026041424780fb04c22214260864681cb00045f08b0702f2282416b832b08d22e3c27e8d6916260cdc45e8c2b0c1e2a442de887b10de0144229884b1b5e1274072814713ee26f458489cb003a321c5b88b0b12fa0ab42e18bb5154606bc28940e58bc200045f08b0702f20b5c1958469171e13f46b48b13066e22f454885bd10f601444258daf005619e41bb8aa1039626f458489cb003a321c5b88b0b12fa0ab42e18bb505de2a945b08a1113e6179c10187b0811321ec4378051109636bc438867900ee19bc0db80e5011223ec0d984d3047613e2005c00b185621fc43d822b894a066a005c87f095221fc297887b001610444388c2b045621dc4f48c4f0bc20ace44787c7061a18b2115c41110e221fc1d584a90306313a005c87f001621bc1ba88a901de204c0ab4145971e21dc6628ad11626110c22a844b16122fa44e58bd104fa2e64327847907d1002e615887f0c1e0dd4208887108a60e9443d88af10960acc3e38cad0d1e14b41ea822b0952239c2528bd5189e0c342f08a9f0d7a1cd46c3813507e2172401586530ee6000c00385cb0732002c0a2873f0f690c3633c89310a9a31ba159cbe118562e9443f80cd082229ec0bc81f518e2323c60f8c6110f621bc50482d7065635a425484a5160e0c345898a910b7a2fd41598877171e110c2d983370ae23094225845517d22c245e889cb173209f42e1864f176a11e61008d0f1a1a09d44fb8530856721fc11783ab17120aca225c45517fe2c24225847793962c2c239c27d16e211c63278c8704ea0802237ca99155d032606489ac88d3032446d427d996209f2100ccb10401108642b888086ef0ddc43a42fd85fa22021fcc60f18890eae210887e82cf0b5c0b3423b847621c2161c319058505b60b68874864f0bbc193414f8756053a177c1c505dd034606883f880cb144c0324157931e055a22fc86f020a011c09c405788b6015a218c86f016621e4081808101f601b421840cd819a21fa01fc03f15590e9e45e89be856705f440940d18d1617fc11e40cd894a12ac43d8881109620fc2298db5056612a42fa88e7019a0ee430787dd10e219e455a83a701a1033643b891501990676442819c889f026c02d42d58aa21a3c59540b180a2061416a80b0889b11b46ae42b590ee0a3c15a401d894a32c4647801c88930a4c1f04443971e21dc5d285b30bed10d64f980da886721bc5118a0901b60662216c6911111108621b81dc8837287c2d28a1c88332e94169c5d1082509fe169827e87370d541cd869a8827301c61182ac882321fc207c453074a08da206ca8b02710fa65e283e8871b2a641c6410b82162efa080c86f12be040426e440b817e02a2202c4ef0391015e2fd805685870b0c0cf43fb94222592156cb9907f5059e5da82ad05dd044642b816680df21bc02d811100dd0fee1a38d80846321cc1188d46821f11fc08743f190fe0b2e1658d8903b90fbe02d83c487d308a419c43e595920ec217dc45105f50f7e2fe8bf717fd0f662aa856e86632e6419843d59a4214ba1e7c251027e10e40b8803287270e4c43c429f89ba204c14f40af90de0e44024409390de024c0288845015e23021e3c18312410f161d283e2838b07145578a91056d0dbe43d852d06dd08ee273823a878715dc6bc43b1978a0e8e19c832d1ac10e4e1ba8310871b2ab44c882d683332ebc4c882fe82db05b40cc438588fe2d12172c87b0a460b921bbc173160226221b7c87b0c350db643a855112610b5e16b8aaf06bb2a442de435394f616f2185c2ef10810a5614a830a861b032419588db1ad20c3201fc309007d0d4628d85de868f146c5d943378a32177a198c51917650cb657e858284d709ac56a40b5816a2b52195c0b515ad032605a80c8864f10b44b542ff885a25b2177c42d15a507160e2850485c3071424842d7889e1412160c2c105c1061e0c385888447088c43c429b886e0bba11bc2d710fd077614d887e837b20cc0de414f83ba053a109c21310d9076e0ed8880832b1cc411b409d832a027212dc25b10fd048658381c5092202d409082ff0b562c4c6b58a9110e621bc5048a230b210c9607783048617236c185430d962616aa185cd090b550c262278490860b21e4409822e85ff03246b242fd911e292217dc3a50579095e4f5825710e108c6000823085eb1504438410190de0e4408042f38f9203ea09cc14b0f9204e20d7c1af04310406437805102010bbe43b802b0872159c44c41eb83d60f7a12ec26104ba2caa176c87303ae21cc13183a285d320dc0a1802b07bd0b5e21c817110c50a061d282d705020a7a173c18310cd0a6e229829a85c715dc6a4422f90f20dfc11742378c4a120203ec87900fa08da164c8750a92083a085ca1f143a28ac08582c885c30a3c21b83a50376)))) (q (q (ReplayFast.packedGroup 6 0x1f345ec82fe82370b5c56889f110da2b9419c832d0c16046a0bac813021d05ce243887682d302d42344157874a10dc515841b17b204e41f7829302ad04865cc897d175a2c2c5df8bb70241021e14980870e920afa0b1c2e905e9055e43c850b04ee058c2d64121937e2c14584812081f32b244f882b7175e03e4436415398560702022c293008904866328120827310dc5158bd905be0fba041c225010503e60e7832101f104c623f843707e9045e1d2847f056e119453d8a2b17b210e41ec40f1943e28740988115022e25f458580f082632f6420d8bc28243135c037c4db00dd046e4b282fe80fb21e418e807c81f32b242bb8d3308c103c663888df0361036e440884b111e076a007c419001d02be5fa887b1a1a28441878d1d015d024e5d28bf5012621ea066c86f1412288c19340b192ce140c6058a3d065203c2057cc07001d024e5cc8419175a11542258b0917d2272c5df827d1b762adc3278bc301f1003e4de800e81232a8c55281d9142e074c02440819156156c257407b8d0a071202ec04909ed01665d78d930331015e6678dc30629012619e8343111500865f08879160a33546058c0d147a26641a283c30e39003e58481308017003c005887b1136220442b819a803f098412f866e801f003c00ec3a510fd003e007887110fe05c421c845310c5003e005800f115e215c33c836d112d003e43f800f10ee002c45786150cf20074130818707550076007887710fe0e9421b845310c621fc43780cd10f2003c43b828f001621ec4578615074a10dc3998857050a0f9c20081bb108a212c5c4867902fa362412284a50ca60074023811b04f100761af814a801f21bc00e805110fe1164005887b115e18541d2873310ae19e4007824702a20f1c122801f0302127c25181bf004201240e880590f920e3c442833501a1007e43f800b10f622bc30a83a5003a1164007815110de014442b8679048e0f1c122873310f205cc02b80cd0cf221bc0058615074a116402883c710ae091c1228091057a05440a984cf02e6155c00f8c39012600440d940578122116443780af0722218c24e878f00b610bc058402181220af4437805100ae016c27b868b090a08f40e686bf0819007e0a885010546138c11e85b900b60bb417a400f912e008400588af10f6212c43f801d08b218541d2817510de1ccc42b867910f206dc252855f00ba003c00a801702060484183807b04c212cc11f866f0aae17844f5801f099a04d404087c90f7e1e2407d82dd110a055a03dc86f00a2002c43d873310ae19e421f84ef00e6072409c8557053a137426680ad035d017600588af10f61854425887f019a21bc00e805108b219e402e887f001621ec457873310f2033442b8285003a18541d281b710de014422c867902fa362418b8427030e13bc13081b907760e4403b405d9b5e017442584a50abe215c43784b30aae098433789eb026a178400f873310f20a14160807b020a21bc1d2884b04c2215c259823f041a155c33785e1003e12942af89eb026a21e41ba80da80f721e4160886f00a2116416883910f160e7416e82a10b2e211a02ec00b10f622bc30a884b10fe12942af80cd10f20e9400e81b710ae133c399828510de014422c8679087e2274277805d00aa33f422f81d700e613342ab89eb00f6138a0abc5d70c7d020643c837501010486005818704c2072a06dc45905a208dc3c580ad05ba036c423407b8b720bd202ec05108b201c444e843f10f206dc02b84f7037205a413d828d005601ec02e40db897a00ec45540b1894205442298c6d01a212140ce401d8042007443f886f10f20dd44548156803b0074010c3630015007643f84a9004221fc457800b10f6114c0668be114120c244378a231b1a27cc01f832b1ad22c1c5898a9101b60c2c2e18419174a16cc09089b9117a2b741d28c6106be10c4058801c84072fd422541c1937e2fec24684768363272c239406f84fa11c2010c87f115e002c43d86151136215c010886f0e662c8c4158879050a1b340598679030a05f46c4842b084e061c1fc82610d220ac400580cd115e0e9443788790f160d7c250849d086201bc16e829300f60a7c0dd8177108a166a037c86f051e07040bb806f0b35008600588af10f6185444d8be114120c244378a231b1a27cc01f832b1ad22c1c5898a9101b60c2c2e18419174a16cc42b8121137222f43998b231056033456e887f02ea318418b849716561e643488021003b2a444378a2314122f8463881f5075610445c78a7b173211b45e8871d17d2266c2338bf508aa266424685cf13962dc4643801c8163002c43d88af0e6621e442b828510962a8c6878513142e016c6d784c5035606c41fb405d853a21e427784dd0162006c01d84f7051a13141208343067a0f8410d814303a60172040c0810439072e0be8017002a003c4378405187106e60d9856c836f0b3c20e41b380b613dc0388cd1084e06e201fc2d7132200fa040c87901020d2c10241af93d60cca0d4cc0b181a0d041a48532826325f423b40f983520802072c1f50991002e43f887b001621e4615822a81132e944dc8c23066d002e20888710cf221fc43d860f112e002c6158d110bc2178c29782b28017002c166887f08a60e9443780b30722014468284a1063a127461c81dd085e022405782bd026203e4320815c8113) (q (ReplayFast.packedGroup 6 0x3c443d405580aa019e438802880bb04fc09d80830465015e4388873141627c453e81c515220adc5da83e502c9015657f8028809b21b46a38c2b1b0501065858b3317a630ac0374027941621c200ecac914f62b7417f887105c616ba002c8af10e60014007c41110e1001644b800510da132a002c02910f6007443f887310da00944668871112e0eac0be81851136323c4f882e1159202d453d81c5198a2c1c589800f172200140008ba50ae20b1c21b8453153e30ac2fe872703ea05a423d83370cfe28244378c610c3e212c3ae82c90cde0914548826718e220bc4148c1f0d1a1a4415b82770c3a009c09c8c2517322eb402a805702a62fa45f58bdf0e2a267c2d781f90f9228445b08312800b21b4439802510e2003c43f887906e20a3c23f886f086e114c1d28043058e2a7c6158173000a04dc0f083191026257c026804080ab29ec4388a0910de042c0c3400f805221b44388c2b001e21fc25487f880870e940f7400f90fe21cc012800f058e096a007c87f10da21cc012886f119a30ac021805510f617f43938bf513e20b8456480b514f6071466283a509522c1c589829510e200040448ba5058e10dc2298a9f03ea307c33f84e9141216cc6308c8f11360eac0c2817d0942127402e8c71001e0b8456480b514f6071466283a509522c1c58981f5183e318423f828f10260dac098827702c6074c09c8aa3033a174461289bd1612272c13e864f040209d46438b71161625f46678d5d152216ba007cbdf02ae22f40ce800e80bb0e94163843708a62a7c254867f017a30b202ac871074a0b1c21b8453153e0784254867f09d221e423f828f06e207bc1f3816300fa0eac0da805d0942127418c819f0aa6026c67f83ed06d606c40f681f10262075c29a8270808b18a439b8696808721b435b402793e2009a020c0dd06b6026a012c8af004a00a64398410804b21fc012886d0952233429f8871125d009643f852f10e61044012887a804f06745158042804b323c4398c2b004e07740c08d89094a2334020887310e200040128bdf13e20b8456480b514f607146628b071626110c013886d10ee363460f85fd0e4e16cc5d28b8f02d211ec4dc88bd00ce19fc504886f03ea318430f8a49185a242c050869118e21ffc01481b902a5009e466804110e221b443b87ab0cfe13a4013802b032e27ac0758727014212945244029943e2874393810d0226169c01483ef04da20a4022402590f630ac43688cd10ee363460f80410bfa1c9c64785b310e621c40008ba5171e27c41708ac902d202d453d81c5198a11ec4dc80670cfe282443781f518c2187c42580250e4e21b4438867f10ee1eac015829b0e8e1d2426380a10ac100961d481dd030236244f18b07121607841228b1315221a443468571184a129403c8b23014220a43a58c710ffe171c4468025033a1684069805702a62fac38a8461025e056c08440418a5e21cc208804110f5010e56489f114f607145688871076201540a24041919a21b443b886f10f212a461584a5191e2f844f88a7b160e363460f8a0903ea31845488117012627c4504886f10f2233461584a910da2a4408b8041084e0ea44398d8903c2061402184a5191e2f845c782e1159205a405a8a7b038a331423d8b0716260cdc45e88771b1a307c56881f518c20e44166810908160ec456e8b99055a03e45fc8c71041501766c48871041d01561aa85128083233461584a910da21bc43c88771b1a01042528c8f160e307c53d8be1141207d463089f11522045c049404190e6114c43b887111ce05fc1d288630086127425084a5119a30ac6478be1171e27c41708ac902d202d453d81c5198a11ec2548b0716260cdc45e886d1b1a307c274887908fe282443781f518c20b346a38add02362a445cc82ad022e017418e80410a8a021c03b829b0d9631c42ae87e902de080c50f870717d20664096404190de0e440288871096601cc10c80f5087e015404a80c10082026202ec86f10da21c4274867f08a605fc1c8842f1b1a11fc1d2836907020a6c14980870012151402e408780ee04d46c3407790de0e44438867f08a60e9412b8d1703c220dc03b814300aa06ba02ec86d09d221bc259807313160bac10c80870226045402e4043919a30ac254886d10e219fc05e80431b1230b2021c8cd185612a4438886d017a21cc43784b306ae0d8445d849d094212946478be113e229ec58388771b1a307c33f84e910f211fc22983a503ea3184431842f01c20b3402140e1974a2fd4090895f05020a1c004809b03fa13dc07b80e1012731c40494121960e21b446688771b1a307c53d8be1171e27c41708ac902d202d40e28cc508f62c4c19b88bd10f221bc0fa88770b6621cc630814d029e2a8456e867d023604820a2cac913e229ec0e28ad110e221b40ce83fb0761024e4f882e1159205a45c784fd016a07146628b13066e22f45fa8093028a06da096c5ef17f903ae43687ab00560a6c09688370d5e03aa0ddc68d085906e60ce85b6836f2b7408d408f83aa023a0dac87f036730e41d5412185a604820d8c43707dd010e43f8051087e257a020c043008106be437805108b608640da8446833b2b2453d81c515a221c4193845d0672292c56483b1067224420c3cbbf15262bdc1cd87c30b5d046e5648a0905ae2b44572886f13e2046c19c832d0a2a) (ReplayFast.packedGroup 6 0xee40f740cb8d1e187c00180cb08fe187c34780030016021406e8155042a04f40fb823505e1037637880dd0d7e21ec0d380dd10fe17ec168800306ea1bc435f8c2b010a051c22d861f077233041d982090dfd0376001800b028e116c5ad83f31856057c0ac83b9010a187c378820908d5009e06e80270fe9037e43c8287072503765648c2f1a921fd206dc41114f501ee03d80770961006e16c8185003500de43a8857006d032606484690c1a2b2405a407f80fe040c06c40d788fe033a04fc301013d002e44b800b10e9035644b8875001621ca04fcb0912fa272c585805d16e2027c33440d388060522061c38310ed030621b828f01ae05da05ec52d10960e5a057c5bd010d02b65fd83df08cd008643b85b317c22ea401040a189be296c5ff8b0b1666026c2da4059974a174402c409b97a6273c02e809b0c9d027e03982008137080404cc07303e9025619c8d49010d024e585808996e201ca043cd9d0745020e5fa82ba80b32e9402c846300af308c5094055974a2eac02a403f85c200fc19583731322015a02acda11846015203ec2e1007e0cac02b8b13055a25f452d8c0b181a28f45d387870a2616bc6c5406585c200fc195846900ae11ec5898337060212b46058c0d147a0ab43c38064800721fc252800280f70b8403d887280ef21cc184838c80e7321c1c4406f97360d1a02ecc8f04f9016668189bc80af0bbc55c4055932a2f92026c2530496199a025c0d510d9011624187e7089100c6018804a80830114440403785aa21d2018c03f061500961cf8088800b2c4c14a8088800730ac0018881009a00140a0400390fe21cc00182c700aa009445480bf038e009402684a9000a062a012c031009a21cc4f882e1152201ec56480b509522c1c14a8cc51626022402e8a0900aa2e940018005119a21ec638888115ba338c6728727191e307c5f088bd004a00c4026887313e20b84548807b159202d42548b07052a3314589808910f62204466800519c61c9c5f088bd00060b1c1b88739191e1cd45688add15ca17d430f884b00ba28245d28c7110da19fc54d89eb0a8e1ec45ac890b134216ec31786910d1a1a945798827105a0ce430e82d3147600dc0b8842714f635f415b8b9114ba01642bb8d5d0e2a2fa452d8040806f21cc00183aa804b21c453e803700ae282c28782d301f227dc51d8d5d17d2296c012826480bb21cc026886d119a001443d88810006187c04f8d8310e211040ee4055809a0014466887b10da21bc02a822c80832204393873317c2307c020405590f621bc43688cd0a7e01344398003000a015401b84a9094e05c4437853f08a61364029821100b90156026886d119a21bc02a4031919a220430f8003058e013400288cd10f62204018887101862334436804d00ab00140f94031809a0014440887b00060b1c220887302e22494496883309061274228818d06e223344258ce50bea361c58e84a101be21ec0268005119a339400182c706e21104440887302e224944258b1d0942361c2fa8ce3125a20cc241849d08a20634436853f157e1a3c4ea8037129a2a5c69c83b718b600c4296868f10da14fc425800303110136615887b00fa000c439806f051e233443f8437074a00a4440887b0c2a30ac436867b00aa013413983e302860f24039404d800622044668615185621cc43f845300de0e9421b807710da07746c1886f02fa0614409867b005221c41638a9f0492206c4f882e1152201ec1958a7b056e28240b38ab908d212a45838b13073e02245f088bd093a128460f8c8f03ea31842e1804c80fb015443c407790fe000c4368111058e25d2039c87302a2000c147887f086e0e94229887110da0b1c0ee8371153e0ae46c1817d030a17e4437881305da113a037c881185621b4466867b0c2a21ec001830280ab220441c86130eb9013656e8be118e2000c4f8886d174a10642e88a3b040602bc5848be900de113201fc03f10e5012e1f28a0b0339010653280248007000c43f4025808207d2001c86d119a1ca4439841113e20b844398a9100f60cac2348055004a233443d807710ee000c2d98ba51136220430a8c61183e2e3c436887114f60adc61584a911ce066c5838bd510f22f8427e8a091372059c64788bd15722c4c2218a3b1612012c63881f51396080c13e8be90c9e034c10085c304ea22a46438b7116160134280840a809b21cc22983a50a8a239c2548c2b10e221ec12b87b107f2356411386910ffe202c53385288097220430a8ad910f621dc30889e3049e0494153890313fa036c4478135164602b4418882b05b5000e0148c2b10ee226c4668055004a21b433d807700962f844f882e110e62a4403d832b08d22e3c168887909522c1c27e8073141221c453d82b702ce2ae45898337117a13a4440887b109618546308c1f15b2128424e807d017a151463881f5009a2b742e18b99055a28ec5848c8f04062fa45fe808304c2078419781830bc227ac05682fd026a000c3f484bd108d020e63881f5139609f4327820104ea321c5b88b0b141208644f8886d17ea01bc4be846d0122302a03ec8810c2a2b6443b84e910e621ec16886111782278c153890305fa223c09a8003164602b4418882b03761fa203bc86d1136233402a802510de01ce29f867b110218543478da6809b1914439804d059a22a4080406f97ea))) (q (q (ReplayFast.packedGroup 6 0x1e644d807880f7226c03d4037913600da04dc89b0135028644d80a08083226c02040f1913603c2088c89b02222202090c89b1b0d039e44d80e68237226c67240c19136030202bc89b00ad045e44d8b1c815b226c05640a79136029a046c89b0119020644d8080813f226c04f40499136012208ac89b0841044e19b83310ff50436599803e821710d4436403f97a6273c01f4109812629ea083cb8f1b16137c1918be100021c72080c10110f5040e4378b3d09b1018e1de806305c9039614181ef058607fa04ccc610986039401fc099007d01763a988870a3a0172080c5fd0a5103fe2568b65074d018e345806281f71cec3a2865281db1cf43a386528127000c1e7408996160dec036405598c2015404984f30111024e5d280551756164a044cb09161601b66308c7103ea0222019c06d112e21cc019841114f62a4403f4033960e03ec0498b07110e21fc4f1803310e203b46a88a0881f721fc0b88032812721c453d84930ae500ce43c800b08fe000c43f8457027e10e41288add0066024a076ca7b06b9024e48f8289067101fe15b858d0b7901b643d8bf501f6318403f8b8f10fe10dc43c828f00060dfc07d83a508fe0ea41e283dd04ee08bc21d8871170a225c58380871a1e285c3e18417014601b443986bb06c21c2c179821c80ff2e942b8809315ba247c03f8a4b174a15c443f809315ba247c43980ed012a059207dc0d5006221fc43c80871a1e343407d887908fe21fc1d2800315ba338c5c2839307b60f34439805f18d903ee48f83391402292c119851310e103b6001887f10f221c40768013003208ca049c87f095207d40018c7117c221e458380871a1e34344fb83011612272c06a808508fe115c4388a1110e6054407d85070d36301c4be809281f721fc229875310f2000c1ba83a5142e01e45c2897e81eb054410383ea818b21e418c80de80ff0ce4018404f809e0c12039c07300fe194a05ec22104b10276584809c8113272c044409d9396024a044c089007d01166d0804514262f840008ba48127024c01f405d818a1f1c05e403f81ea226c02e403b807e21b200ac03b000500461bc808502e9002643c8019002a03b4000801108a6051c1d2840302ba0fdc3458887001230ac133400984ee027400440f985ae071450480eb13e5018600f8060815f111405740eb90ea1a3c07589eb0c6d03d607a866881ef2a44439800b159209aa06ac0d5000503d644d8200806b00d44404007800e220203cc079110101ee03d8880806f00dc44040bd817a2202078cd8d110103ae0ca888081cf06f444040c183f22202057c475110102b624c8880814f12cc440408d884a2202040ca19110101fe421888080e720a44404049905e2202023ca91015d00fe1bc80808077040c08281ac806b30ac51f80388063225c5834027814e0dd4162821f03560be200fc52f003e187c544401f803e1bc4297401f804e007c1b1822e804f21cc00f87910f2a1e3c28484a509520d8c1af81070ca6200443a83b9090615442a4843704ee0eac0d1886f06f20b1c42280fb1156221401a84f7011a1d9c61c86bf01fd007e3c887950f1e142406e8a7b02f221c443b8b8f094a194c34b880109060ee4630887300162b2405a8469095221d458385510a9213f44378a090ae627cc511803f00620334013833706620d64250836306be0d9400f8001174a16cc5098da1082a00ec2138555008e2f7c3a183a9108a03ec442876c808f21dc2d981f518e2011a01dcb8f01ba29ec0bc800b159202d423484fd0a9215442b989f3019a28244378a23007e009c19b887710e200042d9803106622e945098da1082a114c0fa8c7118c21e4c0ee817f085e0eb4039855110de152424e84830f221e4c3c5878f0a1202143a3807f055e093401d804911562114285838680e72f7c023cba7015a12344e5805d0cd208040398b710181007e1b2835f06c612841ac84530aa221bc2a4849d090621dc3c987950f16142406e887110f20e4c04280cb051a260400f81dd02fe10bc157803b11560eec0818a8b04de057200fc86f090605f46c48185084e039c2aa8253108a007c07d814b00da011c1ec40c1818221ea073c48306ea02141098813141a0f64065802b00fd038643b871d0b66020a065c2930e8e0c42060cbf50bfa069203fc07f010a030406540dd881e21ca06bc13f0709006e05c801a8197012c15740b1887204fc0f583b480930a34024833a813f1ccc440407990f6282c4388a170a2607e42928879052e02141ba822280e3177419c40279592009a02bc8810de201e2022cc071a5e2dd402b4005998a0012003c8730016001c43f400b8016000a003c003094a021404f8857019621bc30f86f1000e01142418952808b215c22c80510c3e006400a80ed09661e1403881830099001e378861f013e215c22c80150022142c3c887930f1e1e2c40086970ca60ee4241813d03de051c20183d907ee011401586bf054a039c003409f8006002c378861f019621bc615887f094a038450484a9160e307c00c80151a0a1ce418d887b17ea20041dc80dd171e03b40008be106122b2405a846909fa04f40088015083e318459a850b18e217ec06b80b100be29ec56e82d71a6e247c5898339066e0ab404f40e18906194c00187391a09037625282d1072202cc5c48ce913ba267c18d88010266) (ReplayFast.packedGroup 6 0x30ac4588979000e25a446a8d05160e282418480d5159202d40258d9116262e9400b8b8f0ae22b7448f8b3506721614002887b11262f8422187a7183e2c2c5998a1318e200fc0108a910a1e0d4a00cc00310ea00541ba802b10de02cc43d8bf518560354564804b160e282418480b51b222c4c00388b112f225a446a8d05000a005c5c7889317c2110c43b85b300261e9c5d2857115de0e544a1840913d62b7448f8c1f069a31c44a089fd0032041442287cd0a160ce45098585174e2c2c5ff8b3301361f8458280c312cd006600189f3010a21d400a837510de02cc5118a09183e2c1c3588a4f049a09540ce8a91003a0282009c8b112f225a444987a7174a2f8400a8c1f002600644fb897d161631c4599809b160a2ffc5d38a130065005e0018c2b10ea22c44bc800712d2235443d8893010a0dd41214007800630ac015886f10ea005405988b112f211fc24e8007058e10dc1478873171204342f28305072a22e41dc83e7080e005c0018c2b01aa21d4015800710e621bc00a80b306ea21ec5c4810d10261ef418288f70a8617743e188b112ba0b1c1b5849d0bca0e5421b828f08fe25e445c83b907ce0cd428b80110efa261c35e82970a5627ac0578a7b009e2e940248073160e28241848ac9016a012c14a8d9116262b7448f808517ea307c4a48a9100760d442e885bd0cde2ebc348861d0aee0152003c00315ba00ac504830901922c1c5c784fd1856035456480b500963644589833710ee11fc48f808510de0dd42d98a91000e01041dc80430226025401d85bd016229ea021c00310e621d400a802b15ba0354564804b123e2c1c5048309016a364458980c9171e13f419b804306320c7461c8a9110ee16cc24e886f01662fd460f80890822077453d842f0b7a025419880450b0a00e41c88051094206a201dcb0706721ae401d4043800621bc43b85b3171e21d400a8bf510f60dd468287bd174a15c43dd8b8f174a15c443a801517ea307c58380890086161430583388083000c43b84e910ea00545fa887b06ea307c45889790156010408b88b9024227ac4818d0501962f84485856308861a3434888990f4e202c3ff8a6712fa0222003ca9110e621dc2d98add0056282418480c9160e2e3c27e80d518c22b2405a804b1b222c4c48f8875002a307c4f9810b012a0cc408980451612000c548887301aa00ac4378875002a2fd443d8a231412307c58380070c162cd468e897d161602645828bff020e104400e400780062a4401580d515922b744398433171e21d400a849d10de2fd443d8a231412307c58385771b16041c4018bff161602643ec8b050e3a302c51e8007094202444fb81090845012e5048a9100ed010e5d28b8f0ae211fc43a801517ea21ec60f8b0712f202242c283391496280459a8d1d12fa110c5f088f70626140c02180cf14f5010e50482d701aa2b24583809506b900ee0018077160e0ce404a8ba30b7a08e2015cc2b10ea22c4462854d0252000c4bc8875116200ec462854f0a9a035423f816b13ea010c43b80850aa60dd443f8253009a0364506804b117203b407d817b0772226443d802b0bd606841ec83a9023a141c278805c809b000c01d8875118a1974426808506ea26040018875118a154c01d80d5010a0dd40b5825301b2028c50689f5131a07a427b81a080870184001816b10ea21fc01d8085118a15342a7855306ea094c4a4843d141a010c026406190ea21fc4588d1110e60b2a021c003008611fc1d28437026e0f640518010809b000c0428375116225e40bd896911aa090a01dc87510f207945ef887902d627cc170887510fe005460f8b0712f22b7443d8bf50bfa00ec43c887510fe0004439403b81aa0dbc56486bb016a00ec0028d91123e0c0458980890202110c20c801700e100ee43980db0389005600a8872806f2fd43fd87d501390036001847f010a084c506800d09ed00c64b48088804f079c0ef825d1519007e0018879051a100421d81ab07ed003649e800c802b000c43f801f000600dc437811500ce029c4bc88b110f600ec0058267013e2fd45648a09061202d45118c61002a2e3c43b887f01ba29ec16b8cc51522225c5838b1300c216cc078849702222f844f9818f009a019401884531b120ab403e848d00da01ac001887910de02cc43f805107220b44013848e80d72e945098ba701c22ffc03585d5147a01e2088c00300162b2401b8a09061202d443f80dd14f60b5c662886f022a019c44b8b0716262a440598979116221ec01d8267013e2fd45118c61002a2e3c43b80610b6603c424b887917c227cc1be818f00ca00c45068213055a01f403c848d00d6041c6c58bff00da03842ea800713ed00de03388b110fe12a401b403b823621ea018c0310339005600a887a807325f404487a70002016200ac00312f222c408a826710fe0e9404f8919007210dc00f82c7112e23141b3886f08a6005c1d58555002a2a7c088803a823f000c21b8879056a0492027c0030002013a05ec003049a074408f80bc824b0c940014017802e004c14581b08077013401d410d826e0ebc0f7406f8b2a01bc2098a5a81072f843ed8bab14b62994041810c80bb226c02e40fb913603ea076c89b01d901ce44d80728013226c00440af913602ba019c89b006500d644d803481d7226c07540f9913603e2003c89b000d)) (q (ReplayFast.packedGroup 6 0x7c0088a09140e00144ff877d00290016466801b000e007c0018453074a004450487c711260544031800d0012003c63881f5140e02cc5ef8b0718c2144c0098a7b02f2048c05a852d0e3e001406880eb06f2070c02d4015803e1f1c01340138872024c0094011802200a2009c00708a60e941f7809709ed001600d801f0002331400280188023007c003800300362c1c4388a7b10e60b5c06080110f921f1c43780b304c62c9c28980468023007c00d80c114f60b5c58388711126150c0978046801b0044006887e8023035400f80070036000c008886f10fe005c5038a7b05ae2c1c43988710f8e127444985430102030438f83a50d7e1fcc09780eb05321214244808713e6049c22e40119856035400e801f0006006c00388cd116225e443f80bf160e0ce400b8a7b10e2224c4ae805701da03ec3a183b9052e18d429680cd10e627cc077845312160a6c4d18a9e801b0034437801510e6000c009801f000e043416380b3017e224c5c48011133e03943be87c90d7e087200ac01b01aa002c000801f002e29ec0068a09005617445fa85850bfa2c1c0bc80b508d216ac1a88059002a0222006c0d5119a001c00b8871004600bc43b89e910e603bc0064023800621cc0188023018e00d2018c0d50036002c5038b07002e29ec0bc80b508d200ac2d583510ba22e3c5098c6103ea005463888770b6600da006c8cd0d1e000c00988cd000e035405f89a310e6098c059801710e20dd41d288a91026179426e8cf901e630ac2808d1505ce078c0468d8304a60032017c0030166008e21b828f078a004c001837500460d6c06a8003000e23341fe83ff093a11fc0428375021e09a461584a1066a314c08c824d03ce03646c183ab10e5008e577831d063206cc439401f90fe05940118d4f00360004011874d02f22a441358871008611bc6628005162630ac00388731a1a343c43c887f17c20114077887b17ea27dc180802f000623340008015000e343c686887b13ee2fd443f887301de21e423f8897116225e401d808506ea2f84347896103261c7c4f58d110072094c22180d912fa00c41d2815108a6235400f8b8d040900be43780bf11521372011c0d510f2008c00b80428047006c005801500022f8401f887b0082021c5d580f7198a001458982d300de1e9c02480890002002c00a8be105a621cc02580d5000e000c4668879002e21fc254803b010a0dd4092811f005e2e2461e8022809721dc38e85b318e2020a024c0d510f221c400b4043919a001c0018a7b10e222c443f8873152212a403f85bd056e038a020c87f15220e842548c2b00f500fe02080d50006001c43c801714f621c423f837510fe21bc50383a510e62a44254815108a6007c01f89fb0b5e27cc6158960808321cc003887f10f202fc02288a9015100fe00380d5000604f402f80d28047233443f82d910de21c4458803b0d4e21cc0c2802300a6040c05d403b90e6000c00380b9016e21fc02280a880732334001800701aa0292015c01b061202d416b806880332c4c2218018804f14b4056401d8452001a00dc0d51591002e5d2800190e6000c003800b008221c443f84a910ea000443c80ef093a011430b84a1003a0c7461c827f007e10bc0218003000e21fc01f88f101de010443884a910ea000443c801d008a0c7461c861704fe006c250802b140e013c5c78be100762fd417d8c2b004e14fc4f98049000600542548b0700162b2453d8179016a0b5c6628b13052a0cdc24e887510e2100c3fb82f7033a0ab401c4049842a31b2021c2fb000e000c43c829108fe02141ba893d09ee03f421d82a9067e314a01fc87f074a21fc0208871095221d4000804510f2007418e8c3908b2218a00ec0130006001c005887f01de010443884a910ea000443c8375008a0b4462a838b010a08141c9801b0c2e128423f849d08b20e9401f800700060e94005849d085e0f041e9801d18d900fe2aa81dd030a30e44a88075007e15bc1e580bd011e0aac636403f800602140458216803b007412682aa803721fc0208871095221d400080450026000c003887f0952002c020887510e203bc000887906ea0214021803f05a21164615847f0c2e31542f288d5003605441d281dd003e0f5c49e897903f6079c4b44045818a000a021c007000621fc0208871095221d40008879001611fc07781850852204c06f83930152185c4a883cd07b6218407a89388083001c020887902da21fc000800e8083002c00b403f800621fc22c82d106b60c441e883bf12e900ae0098003000e21fc0c8887f005500ee43f886f007600ae0158878807721fc0098007000603a2019c2d3003100ae11880068043104c00c401d91b2001a00cc01501fe040404e40178006035c0034015983e004e43f80151511001e43f84a900ce001c43f802b160e2b7406a804b1592247c04a887311ce282454885bd04b629ea003c0d510e6104453d802b1412001c43c8ac910ea21fc0008b07061202d416b800517be3644589841901fe21d400a8c1f116225e447b8c2b12d20404044400790fe000c43a801506ea00ac504830910de02cc4588b0712f221ec5fa8c2b01aa2b2404280b5009636445898007128625a446a8893081234145f089eb000a005c43b8b8f088620142d98013003202ac095834f01ce0a4c0b08003005621bc43a801517ea) (ReplayFast.packedGroup 2 0x18002007c01e400190f6225c43f88730036007c00281f518e2003c001800d17be2c1c630841114f605e405a84690002331438f80f880030004005801f16260094019400598e2000c0068bdf160e282400d800b003e0c2405a846903ea31842088a7b005616ac2e883510041000e4398003000e))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 22, ReplayFast.get4 done.1 0] = [0x44000008000008040000000000008000090084000000020000000000000, 0x440000080000080400000000000080000a0084000000020000000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x44000008000008040000000000008000090084000000020000000000000, 0x440000080000080400000000000080000a0084000000020000000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 22
  · exact hg 0
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch1 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44000008000008040000000000008000090084000000020000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x44000008000008040000000000008000090084000000020000000000000 (by simp)
  refine peel_all [53, 86, 91, 100, 103, 123, 174, 183, 207, 230, 234] 0x44000008000008040000000000008000090084000000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
private theorem collectiveBranch2 :
∀ z : Fin 52 → Bool × Fin 64, Function.Injective z →
 (∀ i j, ((z i).1=(z j).1 ∧ [1,2,4,8,16,32].contains ((z i).2.val ^^^ (z j).2.val)) ∨
 ((z i).1≠(z j).1 ∧ (z i).2=(z j).2) ↔ i.val+1=j.val ∨ j.val+1=i.val) →
 (z 0).1 ≠ (z 51).1 →
 ∀ l : List Nat, ((List.range 64).filter fun x => !l.contains x).length=19 →
 (∀ x,x ∈ l ↔ ∃ i,(z i).2.val=x) →
 (∀ x∈[0,3,63], ∃ i j : Fin 52,i.val+1=j.val ∧ (z i).2.val=x ∧ (z j).2.val=x ∧ (z i).1≠(z j).1) →
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x440000080000080400000000000080000a0084000000020000000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x440000080000080400000000000080000a0084000000020000000000000 (by simp)
  refine peel_all [53, 86, 91, 101, 103, 123, 174, 183, 207, 230, 234] 0x440000080000080400000000000080000a0084000000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 (by simp only [e0, iff_true, iff_false])
