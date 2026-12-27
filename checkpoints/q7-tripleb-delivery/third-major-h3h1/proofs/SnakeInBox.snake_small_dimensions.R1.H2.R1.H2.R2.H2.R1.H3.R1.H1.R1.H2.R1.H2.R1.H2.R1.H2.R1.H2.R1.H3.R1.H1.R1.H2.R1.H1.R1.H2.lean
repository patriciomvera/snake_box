import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1a233c6588f)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x12581a))) (.fork (.fork (leaf 0xc611421803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13de74282)))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1c23746a89d)) (.fork (leaf 0x1021f43a83d) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xda1ac32863)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x1558fa))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ba3544a855)) (.fork (leaf 0xee1cc31853) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0xda17426845) (leaf 0x610a212422843084)) (.fork (leaf 0x1622a453889) (leaf 0x15a6ad292)))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x16a2744a893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xbc5712e0)) (leaf 0x1822f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1ae354698c3)) (.fork (leaf 0xda1ac3284d) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1822844f891) (leaf 0x14968b514)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x3c43c8750e61c630851062)) (.fork (leaf 0x11718d) (leaf 0x11562326a))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x1de39c678c7)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1dc39867) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c456891) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x2023c4768b1)) (.fork (leaf 0x13e2744d88b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xcb58f240)) (leaf 0x388690ca18c31061842))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 103 [104, 101, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 62 [64, 58, 30] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 48 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 3 4 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 59 [57, 63, 51] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 120 [118, 128, 88] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 7 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0xf21a432829) (leaf 0xdfdb824c))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x142e7e4fa)))) (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x19226444809) (leaf 0x110619430))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17e2dc4b837) (leaf 0x2b9))))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23646b8d5)) (.fork (leaf 0xf21d439865) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2b45582d) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1e23a472869)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x12be50278))) (.fork (.fork (leaf 0x10aa13) (leaf 0xc3d802fe)) (leaf 0x1fe2fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1e636c69893)) (.fork (leaf 0xfe1bc2782f) (leaf 0xea5cd252))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x4e01c)) (.fork (leaf 0x1c62ac51883) (leaf 0x150e9a28c)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x14224446889) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xb355f2bc)) (leaf 0x1f62fc5d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f636c6985b)) (.fork (leaf 0xfa1ec3986b) (leaf 0x105603262))) (.fork (.fork (leaf 0xe615c29813) (leaf 0xbe15c27847)) (.fork (leaf 0x1e62d459893) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1e634c59873)) (.fork (leaf 0x1b627c4d81b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xd2d9e33a)) (leaf 0x1ce33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(prev h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 111 [107, 127, 79] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(start h 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 5 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 16 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(inc h 45 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 0 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 9 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x19e32c4784f)) (.fork (leaf 0xe21a433829) (leaf 0xdcdb2362))) (.fork (.fork (leaf 0xca13422843) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17e2844f88f) (leaf 0x140e7a284)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1c237c6d89f)) (.fork (leaf 0x18622c41803) (leaf 0x10de14266))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1ee2e45b837) (leaf 0x15787e))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1b235c69857)) (.fork (leaf 0x1e61cc29833) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x18620c21803)) (.fork (leaf 0x1762b4558a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1d239c728a9)) (.fork (leaf 0x1aa2d44a815) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xc05792f0)) (leaf 0x1822f45a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1e635469893)) (.fork (leaf 0xde1ac3384f) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xd216424809) (leaf 0x2023fc60881)) (.fork (leaf 0x1822844e891) (leaf 0x14ce92522)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1ea39462865)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x1d239c728e3)) (leaf 0x17e2f45d8ab)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1f63746d89b)) (.fork (leaf 0x1ee1dc33857) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1622b41882d)) (.fork (leaf 0x16e2d459893) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xcf597242)) (leaf 0x1131c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 103 [101, 71, 39] (by decide))⟩,⟨(up h 52 [51, 56, 20] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 41 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 91 [92, 123, 27] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 107 [108, 105, 43] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 109 [110, 125, 77] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 8 7 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1c234467851)) (.fork (leaf 0xda1ac3182b) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xae13c23843) (leaf 0x1fe3ec798bb)) (.fork (leaf 0x14227c4e899) (leaf 0x146685286)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1e639c728e3)) (.fork (leaf 0x15a2444688b) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x17a2ec568ab)) (leaf 0x2f85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1f23646b859)) (.fork (leaf 0x1ea1d432855) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0xe214427811) (leaf 0x4207c0e81b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1de39c6786f)) (.fork (leaf 0x1722644b889) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xd619431843) (leaf 0xc758730c)) (leaf 0x2023045f8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ea35469895)) (.fork (leaf 0xf61d439853) (leaf 0xee5d5254))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x6704e)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1488e0)))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0x1ce38c63867)) (.fork (leaf 0x13625449883) (leaf 0x139842))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x11b806)) (leaf 0x3e85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1f61ec3983b) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0x1a233c2884f)) (.fork (leaf 0x16a2cc52895) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1422744a81d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xd65a5348)) (leaf 0x1d232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 104 [103, 112, 40] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(up h 125 [127, 121, 93] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(prev h 6 5 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 106 [105, 122, 74] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 47 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 90 [89, 82, 74] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 78 [80, 74, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 10 7 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1de3446784f)) (.fork (leaf 0xd219c32849) (leaf 0xdbdb035e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13f677282)))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x10f1dd)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x2023c440871)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x15687c))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1e61ec39853) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1722c454889) (leaf 0x14a8e4)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x1aa2744c895) (leaf 0x125e44274))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x11d80a)) (leaf 0x17a2ec5689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1da1b43584d) (leaf 0xe65c5250))) (.fork (.fork (leaf 0xa212422809) (leaf 0x2023fc7e881)) (.fork (leaf 0x1c22844f821) (leaf 0x1458da)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1da39471865)) (.fork (leaf 0x19e27c4788b) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1ea3cc6a8d3)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ba36c6985b)) (.fork (leaf 0xee1cc33837) (leaf 0x1308b0))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x620bc1682b)) (.fork (leaf 0x10e1b1) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1f63d4798d3)) (.fork (leaf 0x1762744d893) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xcd593242)) (leaf 0x1ca31461845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 103 [104, 119, 39] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(bitC h 45 1 1 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 49 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(up h 128 [127, 126, 64] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(pinD h 44 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 109 [110, 105, 45] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 121 [122, 125, 105] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 8 3 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x1c2344678c9)) (.fork (leaf 0x2d03a03c0700d219024028) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xce12423843) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x145683286)))) (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x2023846e8d9)) (.fork (leaf 0x19623445883) (leaf 0x11161b434))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x17a2d4568a5)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x63e))))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1c23646b859)) (.fork (leaf 0xea1cc32855) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1da2b44682d) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x12de54278))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11f88e)) (leaf 0x10d1bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x1021c428831) (leaf 0x12a8a4))) (.fork (.fork (leaf 0xb613c25843) (leaf 0x5a034)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x15369f28e)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1d239c63867)) (.fork (leaf 0x1a228448889) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xb5563234)) (leaf 0x1f62ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0xf61cc3585b) (leaf 0x106e06262))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xba16c2684b)) (.fork (leaf 0x1e62dc598a3) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1422744d895) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xd4da2246)) (leaf 0x19231c62889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(up h 104 [103, 100, 112] (by decide))⟩,⟨(low h 52 [50, 56, 60, 36, 20, 116] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(finish h)⟩⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 106 [105, 110, 122] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 17 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 46 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 115 [116, 99, 51] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 1 4 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 10 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de33c4784f)) (.fork (leaf 0x1d21a433829) (leaf 0x12689c))) (.fork (.fork (leaf 0xca15424845) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17e27c4b88f) (leaf 0x141e7c4f6)))) (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x13224444809) (leaf 0x134838))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1ea3545a895)) (.fork (leaf 0x17e2dc53897) (leaf 0x18ff1862e))))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ae34c4b857)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x19222424809)) (.fork (leaf 0x1da2c4568ab) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f23a4738c9)) (.fork (leaf 0x13e2644b893) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11e88c)) (leaf 0x1822fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1b635c69893)) (.fork (leaf 0xfe1bc3582f) (leaf 0x129822))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x5)) (.fork (leaf 0x1c22844e821) (leaf 0x1468dc)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x12223c46889) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xb155b2b4)) (leaf 0x17e2ec5989b)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1f637c6d85b)) (.fork (leaf 0x1021e43a859) (leaf 0x103e00260))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x20230440841)) (.fork (leaf 0x1762d459893) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1f63cc71873)) (.fork (leaf 0x17627c4d88b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xd159b244)) (leaf 0x1ae33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 103 [119, 71, 39] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(prev h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 107 [105, 75, 43] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(pinD h 16 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(pinD h 45 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 0 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(up h 121 [125, 113, 57] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(inc h 9 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x3a03c0700d119832048050)) (.fork (leaf 0xf61ac2582b) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x1f636c5d87b)) (.fork (leaf 0x14227c4e821) (leaf 0x148689288)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e6394718c3)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11462126a))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x17e2ec5b8b3)) (leaf 0x1722dc5a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1c23646a859)) (.fork (leaf 0xf21dc39867) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x1a214426811) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x114a27)) (.fork (leaf 0x1722844c889) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x120890)) (leaf 0x19631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1b23544a855)) (.fork (leaf 0x1e61d439863) (leaf 0x12b8a6))) (.fork (.fork (leaf 0xba14426845) (leaf 0x73066)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x157ea8290)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1de39c53867)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xb956b236)) (leaf 0x2f85e0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x102a03) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbe16c2b853)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1ba2744a88d) (leaf 0x13be704de))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xd85a9248)) (leaf 0x1b633c6588b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩,⟨(up h 53 [61, 37, 21] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(up h 125 [109, 93, 61] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 43 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 59 [60, 57, 51] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 57 [58, 49, 121] (by decide)),(pinD h 18 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 47 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 2 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 11 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1be3446788f)) (.fork (leaf 0xe21a433865) (leaf 0xdb5af24a))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13e675282)))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ba3544e85d)) (.fork (leaf 0x1021fc3d83f) (leaf 0x1338b6))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xee1cc33863)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x1857032aa))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0xf61cc31833) (leaf 0x12c828))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x640a813024043084)) (.fork (leaf 0x1722a452889) (leaf 0x15b6af292)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x1aa2d44a893) (leaf 0x125643274))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xbd5732e4)) (leaf 0x17a2ec5a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ae35469893)) (.fork (leaf 0xfa1b43584d) (leaf 0x1288a0))) (.fork (.fork (leaf 0xb212423809) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x14227c48821) (leaf 0x149e8c516)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19e2444788b) (leaf 0x13683c))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1be36c678cb)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1ba36c698cb)) (.fork (leaf 0xfe1dc39837) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0xde19c17827)) (.fork (leaf 0x1e22c456831) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1b627c4e89b) (leaf 0x133e604be))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x121812)) (leaf 0x1ca324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 103 [104, 111, 71] (by decide))⟩,⟨(up h 52 [51, 50, 56] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 63 [64, 61, 31] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 48 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 3 6 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 109 [110, 105, 101] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x1d21a432849) (leaf 0xe05b924c))) (.fork (.fork (leaf 0x107145) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x144e82286)))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1be33c4f85f)) (.fork (leaf 0x11e23445883) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e29c4b837) (leaf 0x2bd))))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1b235c6a859)) (.fork (leaf 0xfa1d439865) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xba1540e815)) (.fork (leaf 0x1da2c45688d) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x1d239454869)) (.fork (leaf 0x1ae27c4b893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1021842c851) (leaf 0xc4d82302)) (leaf 0x17e2dc4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x1021c436851) (leaf 0xeb5cf252))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x5602c)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1478de)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1ee3a4738a7)) (.fork (leaf 0x1a224446889) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xb4561234)) (leaf 0x1762cc5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1f636c6585b)) (.fork (leaf 0xfe1ec3986b) (leaf 0x105e04406))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xee19c2b847)) (.fork (leaf 0x1762dc59893) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x140850))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x123896)) (leaf 0x1ce35c678c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(start h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 5 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 106 [105, 108, 122] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 16 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 1 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1de37c6788f)) (.fork (leaf 0xf21a433829) (leaf 0xdd5b3364))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14167b4f4)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x18624c41803) (leaf 0x10e615266))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x17a2d44e895)) (.fork (leaf 0x17e2dc59837) (leaf 0x18bf102ae))))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ae34c63857)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x19e14427847) (leaf 0x1322240c809)) (.fork (leaf 0x1762b45582b) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1e23a4738c9)) (.fork (leaf 0x10e195) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0xc157b2f4)) (leaf 0x17a2d45683d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1b635c698c3)) (.fork (leaf 0x1de1bc35867) (leaf 0xe7dc8250))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x2023e478881)) (.fork (leaf 0x14227448821) (leaf 0x14d693524)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11018f) (leaf 0x13783e))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x1ee3cc738e3)) (leaf 0x17a2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x106a0b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xe615429813) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2d459833) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x1ee3cc69873)) (.fork (leaf 0x17627c4d893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x122894)) (leaf 0x1ae324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 103 [111, 119, 71] (by decide))⟩,⟨(up h 52 [51, 60, 20] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 91 [89, 95, 27] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 107 [105, 99, 43] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 103] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 55 [53, 51, 119] (by decide)),(inc h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(conC h 2 (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e234467851)) (.fork (leaf 0xf61ac3182b) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0xce15c23843) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1822844f89d) (leaf 0x144858)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ce394718a3)) (.fork (leaf 0x15a2744888d) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x17a2ec5a8b3)) (leaf 0x1822e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1c23646a8c9)) (.fork (leaf 0x102175) (leaf 0x12f8ae))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13a26c0e81b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x10d1ef)) (.fork (leaf 0x1422644a889) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xc8589310)) (leaf 0x202304588a1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1e61ec3a873) (leaf 0xeedd63aa))) (.fork (.fork (leaf 0xd616c25843) (leaf 0x6d05a)) (.fork (leaf 0x1ca2d452825) (leaf 0x156ea6290)))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x13625c49883) (leaf 0x12163b272))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xb8569236)) (leaf 0x3e85f0bc1762c84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1f61ec3585b) (leaf 0x10960b414))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xba16c2a853)) (.fork (leaf 0x1ea2e45a895) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1422744681d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x124898)) (leaf 0x3a06c0d019231862048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 104 [103, 120, 40] (by decide))⟩,⟨(up h 53 [49, 61, 21] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 43 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 108 [106, 112, 100] (by decide))⟩,⟨(bitC h 57 0 0 (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(bitC h 54 1 0 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 6 7 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 17 7 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 47 5 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 2 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 90 [92, 74, 122] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 78 [80, 70, 14] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x19e32c6388f)) (.fork (leaf 0x1d21a433865) (leaf 0xdc5b1360))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x1ea3545a875)) (.fork (leaf 0x14227c4d897) (leaf 0x142854)))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1c237c6d8d7)) (.fork (leaf 0x12622c41803) (leaf 0x10d613266))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x2023f44087d)) (.fork (leaf 0x1722dc53837) (leaf 0x1887092ac))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1e61cc31853) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12620c09803)) (.fork (leaf 0x1d22e454889) (leaf 0x15deb4566)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x126e46274))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xbf57723a)) (leaf 0x1fa2f45d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10910f) (leaf 0x1b635469853)) (.fork (leaf 0x1da1b42682d) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xb214424809) (leaf 0x2023fc78881)) (.fork (leaf 0x1c22844e899) (leaf 0x14c69128a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1da3a472865)) (.fork (leaf 0x19e27c4780f) (leaf 0x11762744c))) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x1ee3cc6b8d3)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1ba36c6589b)) (.fork (leaf 0xfe1dc2b837) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1762744d88b) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1ca1d432863) (leaf 0xce595242)) (leaf 0x1ca35462845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 103 [101, 99, 71] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 41 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 91 [92, 83, 27] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 4 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 6 0 4 (by decide)),(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(up h 128 [127, 120, 64] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 44 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 109 [110, 101, 77] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 114] (by decide)),(inc h 8 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1a233c64851)) (.fork (leaf 0x10a169) (leaf 0x12781e))) (.fork (.fork (leaf 0xce13c24847) (leaf 0x1fa3ec798bb)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x145e84286)))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x2023846c8a1)) (.fork (leaf 0x19623c45883) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1ea3945a8a5)) (leaf 0x3d85c0b71642984b036)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1b235c64859)) (.fork (leaf 0x1ea1d439855) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13e25c0f817)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1e23bc738cf)) (.fork (leaf 0x13225c4a889) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xce19431823) (leaf 0xc6d8623e)) (leaf 0x1161bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1aa34c62895)) (.fork (leaf 0xf61dc3a873) (leaf 0xed5d3254))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x5d03a)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1546a128e)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1de39c71867)) (.fork (leaf 0x340580a012223846010) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xb6565234)) (leaf 0x1f62ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0xf61cc2d83b) (leaf 0x132834))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xbe16c2784b)) (.fork (leaf 0x1e62ec59893) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1422744a88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0xd5da4246)) (leaf 0x1a232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 104 [103, 100, 40] (by decide))⟩,⟨(bitC h 51 0 4 (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(up h 125 [126, 121, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 112 [108, 128, 80] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 58 [57, 42, 122] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 6 4 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 106 [105, 98, 74] (by decide))⟩,⟨(up h 57 [58, 59, 61] (by decide)),(inc h 17 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 46 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(inc h 10 6 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3b86f0d019e3184704e)) (.fork (leaf 0x1d21c434865) (leaf 0xdf5b724c))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x14267d4f8)))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0x19224444809) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1be35c4f897)) (.fork (leaf 0x17e2dc53837) (leaf 0x2b5))))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1c23646b8d5)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xba1340e80d)) (.fork (leaf 0x1da2b45588d) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1d239c64869)) (.fork (leaf 0x16e27c4c897) (leaf 0x13c848))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0xc357f23c)) (leaf 0x17e2ec5b89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1e635c69893)) (.fork (leaf 0x1de1bc3584f) (leaf 0xe95cb252))) (.fork (.fork (leaf 0xd613425843) (leaf 0x7)) (.fork (leaf 0x1101a1) (leaf 0x14fe9828c)))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16224447889) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xb255d2b8)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1b634c6589b)) (.fork (leaf 0x1021e434839) (leaf 0x131832))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xda19426845)) (.fork (leaf 0x1762d459833) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x1e638c69873)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xd1d9c336)) (leaf 0x1ce35c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 91 [95, 83, 27] (by decide)),(start h 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 86 [85, 70, 118] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 5 4 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 16 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(forced h 2 0 (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 45 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(prev h 0 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 9 5 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1101d1)) (.fork (leaf 0xe21b435865) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0x110a1f)) (.fork (leaf 0x1c22844f899) (leaf 0x148e8a512)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1e639c718c3)) (.fork (leaf 0x10f18d) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1f63cc5d8b3)) (leaf 0x1722dc5a839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f23646a899)) (.fork (leaf 0xf21dc33857) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x106151) (leaf 0x14227c1081f)) (.fork (leaf 0x1822c456891) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x2023c4778b1)) (.fork (leaf 0x1b22e44c889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xca58d240)) (leaf 0x1c631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1ba35462855)) (.fork (leaf 0x1e61d439833) (leaf 0xf0dda256))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x79072)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1498e2)))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x16a2644a893) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xba56d236)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ba36c6a85d)) (.fork (leaf 0x1021f43d83d) (leaf 0x10a60d418))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xf61cc2d853)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1418d2))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xd95ab248)) (leaf 0x3943a86d0cc1963084504a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(bitC h 39 1 1 (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 2 (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 7 4 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 106 [110, 98, 42] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 48 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 2 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 11 6 (by decide))⟩,(low h 101 [102, 97, 109, 117, 69, 37] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1a233c6388f)) (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12589a))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13de744e6)))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1021fc3d85f) (leaf 0x133836))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xea1cc32863)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x184f022aa))))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1aa3144a855)) (.fork (leaf 0x1e61dc39863) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2402803004003004)) (.fork (leaf 0x1722a453889) (leaf 0x15aeae292)))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1aa2744a893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xbcd722e2)) (leaf 0x17a2ec5a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x1da1b435865) (leaf 0x128820))) (.fork (.fork (leaf 0xa212423809) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1c22844f891) (leaf 0x149e8c288)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1111e3)) (.fork (leaf 0x13e2444788b) (leaf 0x115623444))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x1ee39c6b8c7)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1be3746d85b)) (.fork (leaf 0xfe1dc39857) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xae15429843) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622b448831) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x2023c4688b1)) (.fork (leaf 0x17627c4e89b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xcbd9031e)) (leaf 0x1aa324628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 103 [104, 99, 71] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 48 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 3 5 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 43 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(bitC h 48 1 2 (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 109 [110, 111, 45] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 120 [128, 104, 88] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 7 7 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x1d21e434865) (leaf 0xdfdb836e))) (.fork (.fork (leaf 0x103145) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1438d6)))) (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe37c6789f)) (.fork (leaf 0x1922a444809) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1ee2fc5b837) (leaf 0x2bb))))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1b235c6a899)) (.fork (leaf 0xf21d439855) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1622b45288d) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1d239464869)) (.fork (leaf 0x16e27c4b893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xc4581300)) (leaf 0x17e2ec4f83f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x1b2354698c5)) (.fork (leaf 0x108a0f) (leaf 0xeadce252))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x4f01e)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14785e)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1de3a473867)) (.fork (leaf 0x16224446889) (leaf 0x138840))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x11a804)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1b634c4d85b)) (.fork (leaf 0xfa1ec3585b) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xde19c27847)) (.fork (leaf 0x1762dc598a3) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x123816)) (leaf 0x1ce35c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨(bitC h 33 0 1 (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 42 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(start h 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 5 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(up h 106 [105, 108, 98] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 16 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(filled h 14 (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 46 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 109 [105, 77, 45] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x19e31c4784f)) (.fork (leaf 0xf21a433849) (leaf 0xdd5b324a))) (.fork (.fork (leaf 0xca15422843) (leaf 0x1f23dc738b7)) (.fork (leaf 0x17e2844f81f) (leaf 0x14167b284)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x14624c41803) (leaf 0x10de14426))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17e2dc59897) (leaf 0x1578fe))))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1b235c4b857)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12d8aa))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12222408809)) (.fork (leaf 0x1762b45588b) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1d239c72869)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x128649276))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xc0d7a2f2)) (leaf 0x17a2d45689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e635469853)) (.fork (leaf 0xde1ac3382f) (leaf 0xe75c738c))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x2023f47c881)) (.fork (leaf 0x1c22844e891) (leaf 0x14d69328a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x10d18f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x1ea3cc728e3)) (leaf 0x1f62fc5e8bb)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1f63746d85b)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xe615429843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x1f63dc79873)) (.fork (leaf 0x1762744d81b) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x122814)) (leaf 0x19e324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 52 [51, 60, 36] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 41 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 91 [89, 95, 75] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 107 [108, 75, 43] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 105 [106, 121, 41] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 15 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(up h 128 [126, 124, 64] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 44 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 114] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1e234467891)) (.fork (leaf 0xf61b43582b) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xce13c23843) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x14227c4e891) (leaf 0x146685508)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ce394718c3)) (.fork (leaf 0x15a2744688b) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1722dc5a8b3)) (leaf 0x3d85f0b816e2c853096)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1b235c4c859)) (.fork (leaf 0x2e83d03e0780ea1902a034) (leaf 0x12f82e))) (.fork (.fork (leaf 0xe214426849) (leaf 0xba16c0e81b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x1b22644b889) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd619431823) (leaf 0xc7d8830e)) (leaf 0x2023045f8b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1aa34c4a855)) (.fork (leaf 0xf61d439833) (leaf 0xee5d53a8))) (.fork (.fork (leaf 0x1961ac2784b) (leaf 0x6a054)) (.fork (leaf 0x16a2b452825) (leaf 0x1566a5290)))) (.fork (.fork (.fork (leaf 0x2542a81d02e0580ac1100a) (leaf 0x1ce38c53867)) (.fork (leaf 0x16625449883) (leaf 0x1398c2))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xb7d68236)) (leaf 0x3e85f0bc1762a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0xf61ac2d83b) (leaf 0x10960b264))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xb215c2a853)) (.fork (leaf 0x1ea2d459895) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x124818)) (leaf 0x1d234464889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 104 [103, 120, 72] (by decide))⟩,⟨(up h 53 [54, 61, 21] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 42 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(low h 58 [60, 62, 50, 42, 26, 122] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 6 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 106 [105, 74, 42] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(prev h 17 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 101] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 47 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 21 [22, 23, 17, 29, 5, 85] (by decide)),(up h 115 [113, 83, 51] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 2 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c4784f)) (.fork (leaf 0xd219c32829) (leaf 0xdc5b124a))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x1ea3945a875)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f6774ec)))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1141dd)) (.fork (leaf 0x2022043e861) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x2023e440879)) (.fork (leaf 0x17e2e45b837) (leaf 0x1568fc))))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1e61ec39833) (leaf 0xf45e1258))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x11620c05803)) (.fork (leaf 0x1d22c454889) (leaf 0x15deb4294)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x126645274))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11d88a)) (leaf 0x1fa2f45d8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x21c2382702e02003c05006) (leaf 0x1b635469893)) (.fork (leaf 0xda1942682d) (leaf 0xe65c5388))) (.fork (.fork (leaf 0xb212422809) (leaf 0x2023fc7c881)) (.fork (leaf 0x1822844e899) (leaf 0x14be9028a)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1ea394718a5)) (.fork (leaf 0x13e23c4580f) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x1be36c6b8d3)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1f63746d8cb)) (.fork (leaf 0xee1cc2b837) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xb615429843) (leaf 0xda1ac1682b)) (.fork (leaf 0x1101b1) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1f63d479873)) (.fork (leaf 0x1b62744d893) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd219431845) (leaf 0xcdd94242)) (leaf 0x1ca354648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 40 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 64 [62, 48, 128] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 7 [8, 5, 3, 23, 39, 71] (by decide)),(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(up h 128 [127, 124, 64] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 44 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 71 [69, 79, 7] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 109 [110, 101, 125] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 8 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x1e2344678c9)) (.fork (leaf 0x105169) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xae13c24847) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x145683504)))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x2023846e8d1)) (.fork (leaf 0x15623c45883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1da394568a5)) (leaf 0x3d85f0b816e2984b036)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ea1d439865) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xbe15c0f817)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1da3945686d)) (.fork (leaf 0x16e27c4b817) (leaf 0x13d84a))) (.fork (.fork (leaf 0xce19431843) (leaf 0xc658523e)) (leaf 0x1101bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ba35469855)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xecdd2254))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x5b036)) (.fork (leaf 0x16a2b4548a5) (leaf 0x153ea028e)))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1d239c53867)) (.fork (leaf 0x1a22c448889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xb5d64234)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0xf61cc3583b) (leaf 0x107607262))) (.fork (.fork (leaf 0xea1742c855) (leaf 0xda1ac2684b)) (.fork (leaf 0x1e62ec598a3) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1ba2744d895) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xd55a3246)) (leaf 0x1d232463889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(up h 104 [103, 100, 120] (by decide))⟩,⟨(bitC h 51 0 2 (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 42 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 6 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 106 [105, 110, 42] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 17 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 46 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 1 5 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 10 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0xe21a432849) (leaf 0xdedb624c))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x17e27c4b81f) (leaf 0x14267d284)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1be36c6789f)) (.fork (leaf 0x15224444809) (leaf 0x1348b8))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0x2b3))))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x7a0b40e80d)) (.fork (leaf 0x15a2ac5282d) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1f23a473869)) (.fork (leaf 0x1ae2644b893) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0xc2d7e23c)) (leaf 0x1822fc5d89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1e635c698c3)) (.fork (leaf 0xde1ac2782f) (leaf 0x1298a2))) (.fork (.fork (leaf 0xb613425843) (leaf 0x85)) (.fork (leaf 0x340380600a113826048020) (leaf 0x14f69728c)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x14224447889) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xb1d5c2b6)) (leaf 0x1f62fc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1f636c698cb)) (.fork (leaf 0x1021e43a839) (leaf 0x103e003fe))) (.fork (.fork (leaf 0xb615c29813) (leaf 0xba15426845)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0x1f63cc69873)) (.fork (leaf 0x1b627c4d88b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xd1d9c244)) (leaf 0x1ce33c648c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 56, 36] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(inc h 41 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(start h 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 86 [85, 82, 22] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 5 3 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(pinD h 16 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(forced h 1 1 (by decide))⟩,⟨(low h 80 [78, 76, 72, 96, 112, 16] (by decide)),(inc h 45 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 0 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 60 [58, 64, 28] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(up h 121 [125, 105, 57] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 9 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x10e1d1)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x10ea1b)) (.fork (leaf 0x1822844f899) (leaf 0x148e8a288)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e6394718a3)) (.fork (leaf 0x10e18d) (leaf 0x114621440))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1ee3cc5b8b3)) (leaf 0x1f22e45b8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1b235464859)) (.fork (leaf 0xf21dc39837) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x2a0340380600a213824010) (leaf 0x1422741081d)) (.fork (leaf 0x1622b454831) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x2023c4778d1)) (.fork (leaf 0x1b22844c889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xd619c31823) (leaf 0xc9d8c240)) (leaf 0x1a631461883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ba35462895)) (.fork (leaf 0x1e61d439853) (leaf 0xf05d9256))) (.fork (.fork (leaf 0xda14426845) (leaf 0x7506a)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149862)))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0x1ee39c638a7)) (.fork (leaf 0x13a2644a893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xb9d6c236)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ba36c6a89d)) (.fork (leaf 0x104a07) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xee1cc2b853)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13a2544681d) (leaf 0x141852))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xd8daa248)) (leaf 0x1b633c6584b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(bitC h 39 1 0 (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 43 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 36, 48, 56, 8, 104] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(inc h 7 3 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 106 [110, 98, 74] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(filled h 52 (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 48 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 2 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 11 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3446788f)) (.fork (leaf 0xf21a433865) (leaf 0xdbdb024a))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13ee76282)))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x3b83f0700dd1a83304e05c)) (.fork (leaf 0x1021fc3b85f) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf61cc35863)) (.fork (leaf 0x17e2e45b897) (leaf 0x185703604))))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0xf61cc29833) (leaf 0x12c8a8))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d22a452889) (leaf 0x14a864)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x16a2744c895) (leaf 0x125643484))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xbdd742e6)) (leaf 0x1fa2f45d8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1b6354698c3)) (.fork (leaf 0xda1ac2682d) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0xd212423809) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1822844f821) (leaf 0x14585a)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x19e27c4888f) (leaf 0x1368bc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1ba36c6a8d3)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1f63746d8d3)) (.fork (leaf 0xee1cc33857) (leaf 0x130830))) (.fork (.fork (leaf 0xae15429813) (leaf 0xee19c1b827)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1ee3d479873)) (.fork (leaf 0x13e2744d81b) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x121892)) (leaf 0x1ca354628c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 52 [51, 50, 60] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 49 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 3 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(pinD h 44 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x1d21a432829) (leaf 0xe05b9370))) (.fork (.fork (leaf 0xae12423843) (leaf 0x112a23)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x144e82502)))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x116a2b)) (.fork (leaf 0x13623445883) (leaf 0x11161b268))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ee2dc53837) (leaf 0x2bf))))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1c23646b899)) (.fork (leaf 0xfa1d439855) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x13a2540e815)) (.fork (leaf 0x1da2c45682d) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11f80e)) (leaf 0x37c3f8600bf16c2b84f03e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ba354698c5)) (.fork (leaf 0x1021c434851) (leaf 0x12a824))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x5702e)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x152e9e28e)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1ee3a473867)) (.fork (leaf 0x16228448889) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xb4d62234)) (leaf 0x1f62ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0xfe1ec3585b) (leaf 0x106605262))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xa213c2684b)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xd45a1246)) (leaf 0x1ce33c63847))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 42 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 91 [83, 123, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 106 [105, 110, 98] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 17 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 46 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 115 [116, 123, 51] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 1 3 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 10 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1be33c4784f)) (.fork (leaf 0x1d21a433849) (leaf 0x12681c))) (.fork (.fork (leaf 0xca13424845) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x17e27c4d81f) (leaf 0x141e7c284)))) (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0x1be36c6b89f)) (.fork (leaf 0x18628c41803) (leaf 0x10e615428))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0x1ba3544e895)) (.fork (leaf 0x16e2cc4b837) (leaf 0x18c7112ae))))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ee35c69857)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x19e17c2884f) (leaf 0x15222414809)) (.fork (leaf 0x1622b45588d) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1e23a473869)) (.fork (leaf 0x10f195) (leaf 0x12964b276))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11e80c)) (leaf 0x17a2d44e83d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e636c6b8d3)) (.fork (leaf 0xfe1bc3584f) (leaf 0xe7dc838e))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x2023e460881)) (.fork (leaf 0x1822844e821) (leaf 0x14685c)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x11518f) (leaf 0x1378be))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xb0d5a2b2)) (leaf 0x17e2ec598ab)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021e43b869) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0xb615c29843) (leaf 0x1722dc1c837)) (.fork (leaf 0x1762d4598a3) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x1b627c4d893) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xd0d9a244)) (leaf 0x1ce324638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 103 [111, 71, 39] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(inc h 41 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 91 [89, 75, 27] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 107 [105, 123, 43] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 103] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(prev h 15 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(up h 128 [124, 96, 64] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 45 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(prev h 0 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 9 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1a233c48851)) (.fork (leaf 0xd618c2582b) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0x1f63cc5d87b)) (.fork (leaf 0x1c22844f89d) (leaf 0x1448d8)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ce39471863)) (.fork (leaf 0x15a2744680d) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x1ea3cc5a8b3)) (leaf 0x1722dc5a8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1c23646a899)) (.fork (leaf 0x108175) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc214426811) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1822c4568a9) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1121ef)) (.fork (leaf 0x1722644a889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x120810)) (leaf 0x3045f0bc1702c050040))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1b235462895)) (.fork (leaf 0xea1cc31833) (leaf 0x12b826))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x72064)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1576a7290)))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x1ee3bc73867)) (.fork (leaf 0x16625c49883) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0xb8d6a236)) (leaf 0x3e85f0bc1762c85503a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1c23746d89d)) (.fork (leaf 0x1f61ec3583b) (leaf 0x109e0c264))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xea1cc2a853)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1ba2844e81d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xd7da8248)) (leaf 0x1b633c658c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 53 [49, 37, 21] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(up h 125 [121, 93, 61] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(pinD h 43 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 106 [108, 98, 74] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(pinD h 18 0 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 47 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 2 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 32 [31, 30, 64] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 11 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1de33c6588f)) (.fork (leaf 0xe21a433849) (leaf 0xdcdb224a))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x1f23dc798e7)) (.fork (leaf 0x17e2844f897) (leaf 0x1428d4)))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x14622c41803) (leaf 0x10d613424))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722dc4b837) (leaf 0x188f0a2ac))))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1e61cc31833) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x14620c11803)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2744a815) (leaf 0x13b846))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0xbfd782ee)) (leaf 0x1822f45a8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1e6354698c3)) (.fork (leaf 0xe21bc3382f) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xd214424809) (leaf 0x2023fc70881)) (.fork (leaf 0x1422744c821) (leaf 0x14ce9228a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x104159) (leaf 0x1f63cc6d8d3)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ba36c6585b)) (.fork (leaf 0xee19c2b837) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0xb615429813) (leaf 0xf61ac1d82b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1b62744d88b) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xced96242)) (leaf 0x388350660c818a30842044))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 103 [101, 119, 71] (by decide))⟩,⟨(up h 52 [51, 56, 36] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(pinD h 41 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 91 [92, 75, 27] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 4 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 44 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 1 (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 8 6 (by decide))⟩,(low h 98 [97, 100, 102, 106, 66, 34] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1c234467891)) (.fork (leaf 0xde1b435863) (leaf 0x12789e))) (.fork (.fork (leaf 0xce15c24847) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x145e84506)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13583a))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x1ee39c5b8a7)) (leaf 0x3d85f0b816e2c84b036)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1f23646b899)) (.fork (leaf 0xfa1d432855) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xe214427849) (leaf 0xee15c1b817)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x1422644b889) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xc758723e)) (leaf 0x118a2f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1aa34c62855)) (.fork (leaf 0xee1d439863) (leaf 0xeddd4254))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x6604c)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x148860)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1ee39c71867)) (.fork (leaf 0x12e25449883) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xb6d66234)) (leaf 0x3e85f0bb1642a84d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x1f61ec3985b) (leaf 0x1328b4))) (.fork (.fork (leaf 0xb215422815) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1722d459895) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1ba2844e895) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xd5da4346)) (leaf 0x1b232462889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 104 [103, 112, 72] (by decide))⟩,⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(prev h 42 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 6 5 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 106 [105, 98, 42] (by decide))⟩,⟨(up h 57 [58, 59, 49] (by decide)),(inc h 17 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 47 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 1 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 90 [89, 92, 74] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 10 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0xf21a432849) (leaf 0xdf5b736c))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x17e27c4781f) (leaf 0x142e7e284)))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0x1be35c6789f)) (.fork (leaf 0x15226444809) (leaf 0x110619268))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x14227c4e89b)) (.fork (leaf 0x1ee2fc5b897) (leaf 0x2b7))))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12e82c))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13a2340e80d)) (.fork (leaf 0x15a2ac4682d) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1d239c54869)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xc357f2fc)) (leaf 0x1fe2fc5d8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1e636c698c3)) (.fork (leaf 0xde19c2782f) (leaf 0xe9dcc252))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x87)) (.fork (leaf 0x16629c51883) (leaf 0x15069928c)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1a224447889) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xb2d5e2ba)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021e42c839) (leaf 0x1318b2))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xea1942a845)) (.fork (leaf 0x1e62d4598a3) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x1e638c59873)) (.fork (leaf 0x17627c4d81b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd259d338)) (leaf 0x1ae33c638c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 41 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 91 [95, 75, 123] (by decide)),(start h 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 86 [85, 70, 22] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 5 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 16 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 45 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(prev h 0 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 9 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b635c6a8d3)) (.fork (leaf 0xe21b43584d) (leaf 0xe45c124e))) (.fork (.fork (leaf 0x101147) (leaf 0x2023f47d8dd)) (.fork (leaf 0x14227c4c821) (leaf 0x14968b288)))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1e639c718a3)) (.fork (leaf 0x11318d) (leaf 0x114e22442))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x1ea3946a8c5)) (leaf 0x1822e45b8a9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1f23646a859)) (.fork (leaf 0xf21dc2b837) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0x109151) (leaf 0xda19416825)) (.fork (leaf 0x1822c456831) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x2023c4768e9)) (.fork (leaf 0x13e2744d893) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xcad8e240)) (leaf 0x1a632c61883))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ea3746a855)) (.fork (leaf 0x1e61ec3b873) (leaf 0xf15db256))) (.fork (.fork (leaf 0xda1442680d) (leaf 0x2102202402803004)) (.fork (leaf 0x15229c52889) (leaf 0x159eac292)))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x1aa2644a893) (leaf 0x13a844))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xbbd702de)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1021f43a85d) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x20238440861)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x1f23d4728d5)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13d673282))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xd9dac248)) (leaf 0x1181cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 43 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 4 (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 7 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 106 [110, 122, 42] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 6] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 48 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 3 3 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 11 7 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x66c645423f833632220d8c1b1190508f60d88c80847306c463f422d836231f2115c1b118f506d60da8c64845306d46314225836a3182111c1b518bd08860da8c5c843f002c62a4217838a2ff2106c1c517f5082e0e28bf8840f07145fb420583662f6a0dcc1b91795080e0dc8bc8837706ec5de41c983762eea0d6cbad035b07240d6c1ad173d08060e48b9a83ff297c2a841fd94be153a0fcca5b0a7107de1bb81f791fa29d20f8c21f03e31f3453b41ef94ea07be47481ef968a23b20f3c39701dd079612b843a83c70dc41b141df9226239a0eec15f03bb16140eec84b0af103ce0798a6283b7363c0edcd9103b31f9c0ecc23914e1073e6b881cf800235ca0e6cc67039b19cc63441c780ea01ba012ca6f004b0a14012c025051906fe5e981bf97aa06de2c78a68836b31640dac16318b506c663b81b198f204fe533813f827e06c633e8a788347319c0d1cac118d10676649816782ce299a0cdcc85033705cc64340c98ba603260648a6c81db3114076cc4301db305c076cabb183103ae61680eb81d630ba005c00b01db30fc076cc2d01db30bc076c18901db002c076c1c101db0714076cc3f01db03b40cdcbed03372ff40cdcc0f0337002c0cdc1c5033706cc0cdcc3f033703b40cdcc41033730940cdcc270337305c0cdcc190337302c0cdcbfb033707345f541899802062655c8c0281db30bc076cc2d01db2f8c076caad17c9002e0e7800b81da002e0e2800b97fe002e0e0800b97e2002e0df800b97c2002e0dc800b97a2002e0ce800b8336002e0d1800b8362002e0da800b8312002e00581b79e4e06de7928b608017002c5b7418983122df20dac1b5170d06c60d88b948347068c5d2419b83362ed20cec1b7178503b60e280ed838203b60d980ed837203b60dd80ed982603b660a80ed980203b660180ed97fa03b65f680ed97de03b65f180ed97ca03b65ee80ed979603b65de80ed81da06760d6819d833a071e5ce81c7973e071e5cc81c7971a071e0608b8a81db2eb4076cba701db2ea4076c0ed038d073e0e281cf8382073e0d981cf9852073e61581cf982e073e60c81cf8396073e60781cf97fa073e5f781cd97b607365e981cd954e2f520e5cc190397305c0e5cc0103972ad460141c98392072e5c481cb82b62e2a0e4c19d1719071e30a8a62838b2fcc0e2c17117e907060d981c1837e2f7a0d9c1c1036707140d9c1b3038f06b40e3c19d038f2ebc0e3cbb1038f2ea40e3cb9d038f2e7c0e3cb99038f2e340e3c0bd171507160dd8bbe838306e45e641bf837e07060dd81c1836e2f020dfc1b9179d06ee5db81bb80062ee20dccbc50373057c5e341b7833606de0d98bb28337068c0cdc19b1745068e0d881a383462e4a0d8c1b5036306c45c241b5836a06de0db81b99e4a06e67918b5e836f002c5b641b583122dea0d9c19b036706b45d0419b8346066e0cd8b90834706c40d1c1a3170506c60d881b3836606d679181b59e422d720d9c00b16d506c60c48b78835b066c0d6c19d171d066e0d1819b83362e020d1c1a3035b06b40d8cf2103633c7c5ad41ad80162da20d1c18916ed06760cd819d96fe06760ce81a3834606b678e81ad9e362d5a0d1c00b16c906760c48b728337066c0cec19d03473c7c0d1cf1d16b106760058b6683372dd40c4ca5d16e1002e52c8b6280130024005cb0f0015061e0048187961a002a0c1c00903072c2c0054179801205e6584800a82eb00240bacaff0015001e004800795b2002a002c005000f2a640034173800a05ce54b800682e300140b8ca95000d000e00280039526001a000c00100072a4400141638002058e547800282bf00040afca8d0005056e000815b9516000a0a7ca5f029f296c542414d94ba053652c8a828297296c0a5ca5f1501052652c814994ba29fa0a3ca43001505164dd800a828724ac00541419252002a09ec7f3000d04e63f8800682671fbc003412f8fda001a096c7e9000d04ae3dc8002824b1ec400541238d1a001a090c68b000d047e3448006823b1a14003411b8b72001a08cc5b7000d045e2d78006822715dc001410f8aea000a086c56f000504262b5800681f715a400340e78ace001a06fc565000d03762b1800681ab158400340cd8aba001a065c55b000d030e2ac80068183149c00140bd8a4a000a05ac007016b148c00240a5800e029629080048147001c051c51d0009028600380a18a36001204fc007013f1464002409d8006027628880008137000c04dc50f0001026600180998a1a000204bc5070011025626e80088127135c004409188d20022042c465001102061d2800880db0e8c004406b849e0012034c24d0009019e125800480cb0924002406384860012030c2410009017e102800080b70804000405983fa000202bc149000901560a2800480a70504002405182420002027c11d0001013608d80008097028c0024043813e001201fc09b000900f604c800480730254002402f80da0002016c06b000100ae03380008053018c000402780b60012012c0570009008e00280238046001a010c00500430084003401f800a007e00f8006803b001400ec01d000d006e002801b8036001a00cc0050033006400340178002005e00b8002802b000400ac0150005004e00080138026000a008c00100230044001400f8002003e0078002801b0004006c00d0005) (ReplayFast.packedGroup 6 0x2aac07c40e9867a03a619c8a86819f29d4067c8eb019f2d1c473400b8346002e23c800b8336002e0d8800b8372002e63a800b836a002e102800b837e002e00580cf8366033e0e080cf838a033e62a80cf9886033e62b80cf9802033e0e580cf81d2033e60180cf9802033e62280cf9886033e5e980cf97aa033e06780eb8bd22982074cbdb01d32fbc074c0eb01d3300c074cc0101d33114074cc4301d32f8c074cbe501d303a410fc60d14c503ae5fe80eb97d603ae5fd80eb982203ae61280eb81d630ea0dfc1bf043f302c10fc21f08f703b46104205843e08160768205840a11ee612847b987a11ee0058c5688f3057464e41a39962068e65781a388f2068e64f81a38346328223cc1b908f331c423cc23d08f30914114c15d193506e611481b988f206e610581b9987a06e60dc847b840a309a23ccc5308f3082c23ccc3708f330b423ccc2f08f3314423ccc4508f32af4621420b8372082e611820b9842082e0e581bb835a301a0dcc1ad037306fc60641ad841606b623c81ad88f606b60dc81ad837606b623a81ac88f706745ec447988c62fa223ac47908eb11d423dca6308f72e9c23dc54d175111e6538847994ce11e65d4847980922e9a23acba708eb011c5d4446d9ac611b60038d6488d73674235c0051b3d11a653784699b5611a66d6846988d211ae1318a7488d336ac234c2731b59119e233846994c611a67328469873a398a233ce6308cf0d1c732444d94de1136226846788ce11a653b84699d7a11a64d58ebe889b2994226cebd089b113475f44679d7a119e1838ebe842f29f410bcee9042f0fec77341879e12061e0c38f0a841b3c44106c0091e2508160df82059822081610b820588c608160e08bec837f08340dfc1bf040b067410241bf88c62faa0cecbd3033b29a40cecbd5033b06fc0cec07b14c105760ae819d833a119e53684678d2a324a0aeca6502bb324c0aec15d14f5076e6c881db83b6119e53c84678476363a179ca7705e70e9c17944658ce21be2231cbe308c7023c5f244619886118662284618caa1186327814e88af29cc22bc2c308af083c181444f8a661802221c14f087b05c40a64437846210de135820884b7000412dc25b086d10a64148428886f084410444358b0e1c0a217c6ff14d10e1633886fe86ef29841bbc377070b0dc41c2c38505d51076752841d883a3a9a214c82f029d108e53b842392b2108e59f895a8837221453944078dee29a2202c2b9080b0ad40a641e594f6079622881e487f712ac1fdc3f114ed0fde24c8a7c87eb1abc53243f394ee0fce00283f3934610a20b3c16707e71a5453642e9909a0ba61748a7487e3282c534411794c6045e3138117822e01ae319814e804b29bc012c28d004b0094035ca7700d70f94035c3dd00d701ac1f8c05702990fbe21f83ef888a2a1a1f6c60714c1011e0238a6687cf10241f3c40b02990f8e1e283e387860522139ca7b04e71fec139c27314e1045e53181178c4e045e08b862287b3221c53943d589520f561d7849e87a3255453b43cf91da29d21e6c651079b194c54443cb93220f2e4c683cb93160f2e4c783cb829e0f2e32583c98c9a2a221e3cea5078f264c75343bb91760eee460814e876729d41d9c8ef07672c9c4784307888629ea093c127060d0eb653c83ad845e0eb620483a588020e9656283fa864f0b1419343a3921e0e8e48c8a888733195c1ccc65915110e5636083958d7a2a221c8c4ef14e90e062288380871b1e243b8438791660e1e456814e870b1624539429d853a29c21c1cccd19c50e0611b82a286ff2c4c31640f781ee298a19bc3a9066d0de64c08379968226121b7c6670cc505e6768817982f23b4a1b2c3af09390d8e71a8363868238da1afcea506bf3a9c1afc99d06bf267c0a7435d81f2298a047c08f06bb16ac531435b9c12387a1acce6f06b305d4738434d9de60d321abca7506af0b641b04355876e124a1a9caf709350d461d78494869f29c41a7c45b0539060e0c18efc869b060c77d434b931a0d2e4c58a88868f24941a3c39914e10cde254849c8667260c53c43278952125a190c66d029d0c7e1b18a74863b3a9418ec40d1d4d0c6e4578a8883073bdc0c1c1831df10c6657e8368823b2be41b1411b8236047608e814e86270d8453a41d983b229e2188c36514e90c1e1f0830795be0f8a17bc3fd05ef2b941ff42f5892e29f212cc25905eb094c0a4407b80f60bd62c88a7285e729dc179c3dd05e70f94179c05705e710240a642b784ca0ada178c13b07f10bbe19f82ef86760532176c81f05db2d0441142eb8c0a2982173c3b705cb132424942e3921a0b8e48a8a88859f227c16742dd91f20b7647a8a8885b729d416dc37505b70d8c168c2e505a30b9c0a442cf9146053a165c60914c10ade12e814880ef01dc37c42af876e0abe53c82af875e0abe1e382af94ee0abe50482ae856703f4159c0ff02990ac62658492855f1f2c157c98f12ad0a86249829585c20a5616f814885270dd4530428f904229c213fca7304ff221c13fc133111509e625686f884df0b3c137c2cb0291099e53a826784be078a130c2d504c30b4c0a441df94ea077e41f81de84a30a94128c2ab0299093e78c8f28839f073c6be424d839e35ea125c1cf1af109260e78d76848f073c6ba419b83363242122c19b191d090e0cd8c8c8483)) (q (ReplayFast.packedGroup 6 0x91c22ec46d08bb352422ec45d1ab111b62368d668a4f34cc292cd1d0a47341c290ccf10a3f338423acccb047f32dc115c15d1945088662481c882bb11340aec15d044308fc110c22b044331ac110cc47044105760ae8c94889b30c4127cc05183506765cc819c841b2e5c0ce4187849e061e1068187830e3c3a106c20d1e2d093e127844d889a11d60c38f0c889b083478a417982f21136767844d889a3b120bcc1791db1118e23184759d9a11d62268ec288c705e476b424d849a118e2338e6c849b0d6473c424b849609362338e6a84970d6473b42498492092e2338e6684930d64739424384860926124824b83b6366a124c46b1b51090e2348db684830904121c2430493076c6cc424388d6369a120c4691b6908e611c82418482090e0ed8d96848311ac6d2423988d236ca116c22d047308e4120c1db1b2908e62358da2845b11a46d841cf839e08b6116823988ba3582116c46d1add088e1268223844608b622e8d5e844711b46b642078496081e103822388ba3572103c46d1ad5080e12482038406081e22e8d5a840711b46b442018402080e12182038312080e63782388403057464c41c9839208061208201845a08061118c6c8393057464b419d840e0676231819d833a072610181c98392080610084748a3b19d453443bd8a6e0ef601a8a60876b0ef41daca79076b0ed428ec93714ed0cf6763833d867a3b221cece59073b395c1cec39d0a3b395c28ec37d1cb10e760fb8a72868f0d1c1cec39d14c50a8653e82a1898e0a8228dc0010a371fdc28dc7e10f8112760af849d8afe15e219cca790673131c19c4437800210da1e6c15f079b02a41e6c08700dd0d9653e836589520d92193ca7d064f0b14193c4a9064f0c9c1e6cad509390dbe1938a7c82c7058c1b7412794ee049e20581268797262c1e5c98d07970f341e54209800208261088209875608220bac1750a3722dc497451982be146603a8519858e01ba173c2e714f9145e2f185178db20772197c335065f2aac197451594c214563018515962e0b2a289ca690a271c04289cb190dfd125e53e8497893a125e56a8496814f05c4053449b893629f2249c49314f9144624e8a7c87f30fe453c450f8dfa29a2286c6fb14d1142e3808a688a131ad453242fb85f629ca283c0010f8114164ab8a768a0725fc53c4501930e29e227fc98114f113f600287f489f725f453c44f9903629c2071c0e314c10dae1b58a7486d30da453a436786ce29d2279c60114c1139e3018a6089c71dd453644df8ee229b226ec0010411136e0ba892e85db0bb453844d9904a29c226bc82314e1134e4788a7487bb0f7453b42f985f229ca17ec2fd14e50bfe17f8a7286070c0c5394301860229ca262c1730d1d130e0af806e81c3038453040e581ca2982142c28514dd0a0e1418a6e897f23bc53a43e587ca29da1edc3db14ed0f861f08a7687bf0f7c53b43ff87fe29e21fec3fd14f106160c28a6680bb000c02e41fb82c6198a003c00703f512f64738a7485370a6c538428d851a29ba145c28b14dd0a1e1438a6e887710ec53d44bb92b229da25bc95b14ed12d63558a6489671acc53244af8d5a2992256c95d14ed0a6614c8a7089571ddc536449f8df229a224cc95314ed03c60788a6281df03bc5314495892a29f2248c62914c5123e0af8578890b188c53144138ef229b2207c77314d908963b78a6c8013002428441bb881e06ee2098a86806b00d45374189844a06260c481bb989a06ee62781bb988a06ee62181bb81da06ee24281bb831206ee62681bb81da06ee62181bb988a06ee62781bb8c7206ee53181bb985e06ee61981bb983a06ee0dd848f9802123e0648c02890b2984242c105090b298c242cc2d090b30cc242cc1d090b06ec105cc010417300c05dc5e1017702ec53a4189890a06261058189985e062661681898312123e105848f985a123e248848f890a123e24784998376126660f8499980a1266103849988c612660ce8499840612660e4849988ea12661008499972e126654f8b988923082c248cc2d09231214248ca6109233064248cc1d0923123c0dd4189982e062660e8189831206ea247cc01091f02bc60143879c6a0e1e1c38e3684e329d4138c8fb04e317440f7426b84d609c61388148891b0314246c0bf0291122e530848b8f0a122e2c682ea81eb03d4531447588ea2eaa105c20b186d085e10b8eec8913085c7754485841630e20cec19d17ad118e2318be6890729a4241c58b090729a4241c7390df912066f28481855a379a23fcd1908ff1cf468d447d94d211f639b847d8cd61c0223dce3508f7229471b4479800a053222ecd5708bb072c6aa44559a4e115668c84559a362b5a1b0ca7506c30d8422acab306d510063c18770867b117419eca71067b26c419ec45514f10ce611b840085cb04ec1ff428994de0a261468289953a0a2214fc21b05f5011e023829f8a9a298a10fc367043f2ba41b042059142081644e8a8883eb0b9453e41eb94ee07ae10d81eb89520f720e5c1cb03d707ac0fac1f514cd07ae3d18a62839729b40e5c1eb03971e9453141c5835607160d48148838316a431141bf853e29c20daca77036b0ebc0dac44107b906ce0ad852e836329a40d8c70103632cb437e41a38cd21be20cdc67903371cdc39640f9909603e6423814a81d7298c075c0f301d7) (ReplayFast.packedGroup 6 0x131c19b433b934a0cee4d1814e845f08bc19dc33b065d189e6228627820a310a2edc5d70bb7176c0a5437386e629d2242c491090b032c24241b7836e189e2c6830089cf2c5427343d98b1a0f622c8c6250b232c542c8411794c6045e0a781178a8e045a2ceca630b3b18c42cec59d0921164653485918e6e1642312ca690c4b1cdc312c66f085d0c1e1838a768c4708cc26e437d8c460df61be8a6e8c472414539462194ea1886136836187160d822dfce050b7f38742dfce2d0b7d187e2d4873280ff01fc038461d9d3e18762b7861d8b72186e755861b9d5a186e18e861b9d2e3a6a30cccc70c330664664461794f2185e098861788160bda30accb5048d184e53486138e72184e2c581ac8a1b29a4286c78f0a1b1cd428941c99c2e07267148e3a835b29a40d6c50d035b2ca428740ed835a03b607681c88c2337bc307cdc31bb11836663860d8d763322304cea50c1326947534607998e181e0c58cc8868b38d41a2c3451c6d18166778cf68c0703fc53143bb9c6a0eee1dd8e368c0308d41fc45ff8cca052a2fdca790bf73a642fdc31d0bf715a42fdce9d0bf73aac2dc45f9800205222dfc5610b7f14942dfc5630b7f393c2dfc5650b7f092c2df45ed8e6a17b21d2c3a514f104563388a6482233114088cc430223044408ac11502990e9611a83a48be71f6444d45ef82ce29922f6c73b151101c603884c28bd738fc72745e99afe17a60f88d808b8b059453645c188a210ea1b9c373063d037625780dd81ba12ca2dfc5690b7f3a0c2dfc5b90b7f3a3c2dece9d1d5516ee1c983608b73119c2dcc4630b73060c2dcc4890b7308a42dcc34d048912d633884b48b6f1ce40a745b599ee34322bbc57714f516ce39c85b38b421cba2d8c581091d16960b28a7a87e31694247437794c20dde2c683778f2613ca09ec16514f504be0a7812f827a04be097849881f7283407dc3f114e5037e07d80df81be139a08cc49f023304642174293906a0a4e4188a88843b29dc10ec447043b299410ec671043b26ac25b40b7852602de1ba80b78c620dda059c0b3016f02dc0a441f183e2087610e8a728b5f23dc2d7c8ff069516b63e4851a8a53069c294c1a50a5116ae3e584988b3f08942cfcb3109c516663e285998fa6141a2cbc38f0b2f02b41b6437986f229e22cac6930b2b1a440a5452b891a14aa2c9c69102c504e625b813982720f422c8c66f0a19163e499858f926a052a2c4c1650b1305542c4ca650b131e0c2c4c167082515fe22085768af324cc2bc4193831a064e0c982ee8afb263c2bec991029d0e360b2838d82aa0e36532838d82ce0e322bdc1b714c115e63e3851a8aef2b3421d4575841e13722b9c23509b90cde19b8a7c8ae329f42b8c4cb0ae3124c2aac1a70aab06940a44537842613721e0c3c10a6f0efc0a4452b871e0db2258ca6f0963086c258c44b05090e961d28a7887e30fc4258c4b114ed14a613a852984ee0522293ca6f0a4f23f4293c37d14e507c60f88a6e8a4b38fc292ce410a4b0d8c292ce290a4b383470b42ad855a29ba124ce7f0493396c12445239c72392a116c22d1c5514867098e2a8a3f384c71244d59bd6380223acdbf1ba911a66df8dda88bb1174234446d9a3e34d2235cd1f1a7508fe11f8d08889b33cc684444399e6343a115c22b19c505760ae8cbe8857329465f440182ba32e2123cca5197108b611682478a563852116c203045b14a4701420383b6080e2368dec83b7076c101c46b1bad076e0ed8203840608b61168247848e361a0edc1db1b81080e1d08203840610062938d4c87430e84200c5251a6d0e861d084018a4634821d0c23f07431484685423f847e0e8628f8cf4847f08ac11fc47519c908ae0e3822b847e333a0e3c15d038f08ac65d419f82be067e009819f84c2071a0aec21702bb057465340b182ca02c653680b182aa02c60b580b188022992037c15f00df02c4037c07500df067c03742b985720e8641683a1906e0e8615a8442857f28f42aa424f87420afa110c4d5085506b60d68536839306b40e4cc3303930724110c44d1895085e0d682178442085e1278c3482f305e410b452d82f214b2233c4670a5915be7518eb08adb3a84758456b9d463aba2b4cea11d5d159e7428e948acb3a1474945639ca609322b0ce331c89157e7188e448abb38cc721455b9c62390a2acce091c41155e6f08df68aa7378c6fb45519bc237e22a7cde31bf115361218dca839f35040e7454b9a86073a2a1cd171a55150668a8d2a8a7f345c696453b99d633fa005c00b19b514e60058cd88a6f30cc11041ad8a6e06b60d68c088a6f301460f41879e02061a122ceff030d08f67808f0484533bfc78241898312330a100c1891981002e0c4800b801633120dcc2011951062629b8189845206261228189847a06260c481b9837231ca29bc201195914be1008caa830f3c0c0c341839dea060a10bcee5042d14b6771821689133b7c24441799d7605e2233ceb902f1118e75b8462849b3984126424b9cbe092a1acce5d06b30d64233c4671cd10d661ac8e748a5737fc294cde908db374c235c1db1b79090e6c682428483362c12042399b1208e2234cd850459076e12381db88d2076e23581db9b06076e0ed8d9288d711ac6d0446988d236ba0e7cd53039d088e6a88222840f353c103445d9a96080a123c527048f))) (q (q (ReplayFast.packedGroup 6 0x10aa27bc4f714f51b2e36886ca8dbb0f8c26e46db8cca127a36ac2b714dd19a6727824a8c470f0431141fb8cd207ea369ca790da7263c369c7dd09fd101e5348407880e127a365c585037503261c9836c815f02bc064c0c914c11b262ca839081eb298c07ac0f50d932a8407b452f8a5e1592363cdbb1b85011e0238a668d8b298c362c0f50d8b2a8c1ae467d9c760d6633e83599c9a0d62360c7890d690486090814e8d7f008435fc01f0d7f311435fcc430d7f044435fc1070d7f298435fc63914c5196e53b865b9d0e196e745865b9d3e196e2b7865b88ce196e0c1865b8c5a196e1a6865b8912196e32d84628d6b103c35acb3909bd17ae71685eb8bd6092a359c31d0d670d7c53c45239bca148e5788de68493148c12446b1909a1ac61628a728d5f1924533449b94fa126e24a849b95f6126a278ca6d09e31e64278c78109c513be27884ef89de1abe53686af947229d2327c1050c9f193c53040fb81f629a22e5c5cb0d5f1604357c6d10375038e0718a60880f2ccc20346ad94ea1ab616286ad94e61ab6426827084c7098c537406980d20532355cd030d5711fc355cd0d1a451aa653c86a988a61aa61fe86a995ca1a5a2e9ca610ba730642e946a794ea1a9e26986a7964612f21ecc3d914e5115653484558f2611f2129c85504a721640a541bb90b206ee2d3848e82070b4c081c20f0207094c31141018202040e08181bb83760aca1eacd2907ab11541eacd031a190a76162829d89960f520dfca71037f06fc14ecae1053914de1188537858614da352c3b90ae51a8e29981b28477346411dc23b1a3519ce2208a6e853f149c14fc8fb053f29bc14fc29f14e502ee05d86738ce62992301c089098502ae05480ab81560522206c40d0c071094301ca790c070534301c99d0c051a8671f86a19d561a8672786a19d3a1a86125869f8cee3a3a17fcadb05fd1a6653c869988a60fe234bca790d2f114c1ff4417882e1a5e4c98a788d2b179434ac5e302951a3e077868f956203c2343ca6d0d0f1794343468d8f06127a345c7c7029507c60f88a6e8d0f0274343c0990d0f1a1c53646898f3a1ca2282c50514ed15ee3c2857b8b1a13ca03dc07b0af5000e19d800380060532343c7830d0f165426f45058a0a1a1e59584ac8d0b000c342c343029904de09b83f88c07000c0a745e794de179e53b85e78436009228ec7e30a0d04a62e881298bce04a6094851d94c21476018851d86f60392042c081010b021454341298ba204a62ee81298c06298205dc1290177147453b40af815e02ee05d8a628baf373c2ebcdf10baf36ec23a43f18bae0fc2318c08d065501ae318806a8d0729bc341c21b0d071104142468194de1a0610a828c8cff040433fc103150d1876161861d846a15d228cca650a33110428cca770a3319c428cc9ab095d0d460458518809329f4024c4a906a1011e0248047808e29c22fdc37b14dd174e07685d3842e174e3138c2c850729bc141c2830ba72bac14542f994e60be617c85d395e60bea2dfc91b0b7f177425e45b982e6053a1c8c4ab0723104c1c8cb2707210e760e9839d88260e762e9839d815e2982106c39d041b083430e439d94ee0e76106839d9d3e0e762b7839d8cb616e219ec20d067b0e7419ec33d0b7f37d42dfce070b7f37bc2df4563841a17ea2a6c20d0b7114be1ce856284930cf4124c39d04910d661ce8358839b0734297445d8bd2117211cc5e9047109062f48240840317a42a641b9839a08020cec1cd037105760ce815d839a05720c4c1cd0311076e0e681db8bd2076e0ce81da847f073411fc19d047d080e0ce8203839a080e2f4820384063802200c19d0803073420043a1839a0e860ce83a0838f07340e3c19d038d085e0e68217833a085a076c1cd01db0674076453b801614ea116c1cd045b17a4116c19d0459119e106846682f308340bc452d841a14b2231c20d08c5159e19e85668acb0cf42b2424b873a092a126c39d049b3954126467d867a3a0233bc33d1d0519d62e486758b9a052a336c2350655199e0b6866782de0522331cacf087508ee3a4823b8e8a053a0d8ca6903631b340d8c7390361076611d81d881c70394071ca9b01c514265318509815a03d21faca6507eb14241facb2b07e9198656681848cbf379432fc2b91bcd19760b48a7a87b323ec1ec407b80f629a210fc21f14e918e662286398c72310a105cc010417300c105c20b0cbb171c53041c994e6072670781c986c6072232dceab0cb73ab432dc3c70cb73a6474d465994ca196629986598f2612ba32bcea50caf0cec753422b833a08ae0e6822b996a08aa32ac2a70cab0aa4543464982aa29ea323c20d0c8f3a7c323c61b0c8f15bc323c52d0c8f118c321c1830c871224321c34d0c591906395864196661ca231ec6d514d118ee4c9863b883229e231bca750c6f097c31bc375023b0474188462b8f0629a229cc7c707a1002e0e6800b8a72002e31b800b9966002e31a800b8c56002a31bc201001518d63038c9e867b29ec19ece7b067b0ed473e41cd98ce073619e81cd98ce073663481cd8c6a07360e68a688c6b04a4532433d94ee0cf628e8c68841b0cf453d419d8c6a06760ce820d877a083231aca650c6b29bc31ac20d0c6b00dc0ce45e98bd229ba1cec39d14dd18b678381868c5706e40c4462988a20fe219bca7d066f) (ReplayFast.packedGroup 6 0xe0e3a78382845b1d3c29d400b8e9e002e005822d99d634020ebc2c903af1d3c0ebc0af03af075c116418387aa060a1a6c3d506991d961648e048ebf1d3c674475d8e9e339a248c2c91c0d0dfe1bf84908eb729f43adc5110eb72b4c24a406b8b8601ae035860a84ff298c13fc3930625046e13f811a8eb30c7c3accab706d516de39b85b68eaf02ec24f4643891a0c4a101c38f06ad076e3a781db8592076e05781db83b6080e26a82038eaa080a2cdc3d50b3714b432144cf899e166a235c46b040d1d566e787558a4637421eac3d50eab29e43aaceef0eab289477843d59dde0f562688ef0832f344c1ea41938326065e0cb80e88bff14cc2ff411b893e046e08d850e8e9f33743a7c63d19bd1d3653d874d888e15da156cde5055b0ab46f3474b9c760cb23a4c38f14c51d1e34f8e9c8e8b1fdc3a2c7f902951d0653e8741875e1d12051c0a50147028c3a0c57d0e8326743a0ca770e8311043a0474594fa1d16265836e877b29dc1dec98f09590b1e53b82c7843606d2045c46d08b900de1de8037806e2992037c08b00df0b1c037474394ee1d0e4c785048e8312a43a0c21b0e830ebc1f2436985de0da6162830481c72984071c07901c70dec071436794ea0d9e1b4836795de0d9a39fc0af0e7f298c39fcc2f0e7f189c0e3421794e2085e1cb8217808a085a2e9ca7b0ba70ebc2e9c4e90afd103e2e8840e8a0f052c283c2530a0d085e538821788b6085e12b8298841702bc105c2170ba502be60080af980602be10580af815e298a399c6ad1bb91cc62548731875e1cc6024873195a6144236cc0ad06cd18e636b86398db2052a2a1ca750a8713a42a14217842e18e607686398c7230ba207c789081d1cbe0af814a826f29e409bc3c1026f08dc09b472782c21c9e0b482d08b730d0c2dcc8bb0b7118c62678630880b3794202c4051bcd1c9610387259a4634e21d8cde507630ec46f346e78e7e1312196c3591d15088e195822395e60cb2021c2fb0087010c181420783ae081a0e7c1d7039f14fc0e7cd13039f073c111cd2704470804111cd3d0447155c111c2230dcf0d6c373c6ad0dcf156c373cddd0dcf14bc373cdf30dcf15a4373ce070dcf1b9c2a6445d83ae1172390c1d70445152e0eb854a8e37075c0e741db83ae076a101c1d704051c5e5398717829a1c5e1778717842a0c022dcc5b9029919ce3398a7a8e23089c26e470d86f629ca380ce970e0329e4380c2430e033a74380c20d0e0315bc380ce8b0e031534380ce890e030f1c75546ff94f21bfe11b86ff86721bfe02a83f88dfb0a5417a41238272048e091814e866b0cd437ec03d06551bee1b886fb85820db2316ce170c5b38bc316c5610c5b14bc316c5690c5b119c316c1830c5b18b437dc34d0df7122437dc4630df73aac37dce9d0df71a7c37dc6690def38fc37bc5250def11ec71146059a4e18161ea860588fe181231dc4170c7718ec0a643b5876a29ea0acc15914f51bd666386f58d863322379cde50de720dc6f346f19d0e3a2a281c4490a07110424c40038c76000a090c0dd024304842594449889229ba27dca7909f713ec281cb510a050b0e75282c39d4e0b0e4cf82c28ca329ec328cacb0b8102ee05d8a688c9b00140a74003882e000a02bca7700af06d402bc44100af015c1f246298c5229e22cdca790b3704ec34c449d8b361272325ca710c97117c325c045053105d6326817485d3192c174c65106bd075e6a381d783ae35120c4c18905d332d465e42c99bfa0b266fd82c985920ba653e82e985d229ca161cea505870b0c753437389d20dce16683728ddf1264376cb5107a116ae53b85ab941216ae39c85ab8e6e16ae2be85ab8b56053a322c58d0c8b0ddc322c4f30c8b2994322c7850c8b0564536463f8c7e1916322814e890b16a424242f194f20bc626482f08b830edc2e045d58156067a2c1c5d50b0717640a5448f8b06123a375ca890dd71cec375ca030a1d1ba61a386e992260daa373ce1b0dcf3aac373ce2d0dcf3a74373ce3f0dcf19a434f454394ea150e16085438716150e53a854384aa150a370ce3b0dc338f4370c47b0cef388c28f45e994ca17a629a85e88637229c18d45e9819a0fd22a1c37106d5065e0c78197832e0bba29fc5430a7f14fc2f4cd190bd3346c2f4cd110bd32b5c681456789d6159e1f18492817302e42b2c5df09bd09361268566847309342b24207840e08e20dcc1b919a906260c48cd68acf19dc2b342438cee3a42120c241048717a4121c2431b991b7e1208dc88d5b09046e3424b9ca2092a2e3c0af0b8f171c53145e1815e17862f08a6283af1ab40ebca6903af1e5c0ebc1d714c11ab653286ad8f2a29a22efc0af0bbf177c531412f94d204be53b812f94ca04be338812f935604be08c812f896604be217812f821204be08f812e8c47005431140e594c2039607f80e581560392331c2d90d590e461c88a6c8a33111c28c45bf8b7e29d22c8c59114d116b649985ac8cc3055453d421d888208722bfca7b0aff097c2bf42e594f20b9626482e4833f00340cf4103877e040a206c25d081b0ee430e43f190b20fc21d8c82d076310141d8c8370b710b0e213840c84270ec4109c2c30427084c21b43ab8cc2299a16bc66314f5096e1d5825b85ae096e11a825a8b3f167c5364579908e15e21fdc4ef07f70fec1fb442b839a)) (q (ReplayFast.packedGroup 6 0x37cc3af479b859a1e3e1b8863e8de70b64379476f8a9a1dbe71d876f8ede3aaa379c4c7092508ee3d5823b8eca08ee379823b88ea08ee11d808a81ef022407b478b8af21a5238dce2f1c7d175604680f48adf1a54365454b88ea1d92247c5c9091d000e752800380063a9a1abc24306af196c1abce9d06af0c741abceab06af15bc3c7432d94ea0cb61c5835683ef38b4196413791f604de0fb8a74801f004c007c00f026d14ee009853b802a1752120c54b048108f638d824084031c6c1004183830608f2114c18304511246248853a8ecf124470e475f8922386a0dcc1b90ebd06260c4875e8e4334fc390475d99a61d72268c4d10ecf29e451247598ba21d6616c879a87930f2475247318f4e29d213fc5df04fd19163228a608acf159c53e41e383c629d2336c66d14d91b8e3c58a62899f133c53c46cf8e6229f21b9c37314e917062e08a7a8c470044311467b8d9e29b2276c4ed14e907ee49a81fa8c7f1d6453a4175920205d217bc2f714f118b60b08a668b271b8c2c9c9350b2719ec2c941fd808e07f2210c62d03910cb671f832d9c2e0cb6334832d9c520cb634f832d9c760cb220fc41f0843108415943db87b629da088cc450223310c088c63f02211a263b38ea6879716a4344434b87960d2e26d834a81e70acc07947cf808e1f3e1a380ee8f9b0b643d3477f8efe3a923bdceab0ef73b743c743199a5e1e52188c6cd0ef507de0fb831186320c4236cca750db30b6436c47c99a4611aa1e4cea707930d7c1e4c2e90793265c1e441e3859a078a2bdc57b14c11f0e254849a8f83156c3e0ce2d0f8314bc3e0ce3f0f7f19a43c0ce970f0329e43c0ca770f033a1c3c0c3c70f0116f62b485bc87070e0c22147bd92e61ef64b786408ecb37c43b246cf8b861b3e3ce866c89db0b64276c4ed0d9d156634f85588f77370c3d847b988fe348a3d4c6690f530d643d4c24d04190cd611b833482173114085c10b18851bae1cb87a887cb0eec12443df94ee0f7e1f283df957e0f7a196c32d0c8d11b607d846d8952046a22ec6eb14d110f6236845c884b3a94212cea7084b0d7c212c427084b109421e463f800a18fa3dbc68f14c51dde3bb8a628d1f0234347c1ed0d1d1e4674e8791867a1e462b787919d161e467448791878e1e423dac6690f6b1a7c19e46d9871e1b623d9c2431d391e6e2ef879b8b861e6e3a4821e83ff011c0ff46cf8f3629d2236c7a108d90f861ea83e19c2e0f8629283e19d4a0f8675383e19c520f8633483e1884e0f864cf83e18d3e0f8634283e18e960cf20fdc6cf03f50f6e1f083db96060f6a380cde50e03379c380c6f30e011dbe74e876f84961a7a2ebc76f09e5148e3b285238a46175a3d8cdd90f551ebe38d87af8402081a3d6cd3d0e4118ee752863b8c763a9a336c6cd0cdb1e142714069898e01a60a48069852a19b2013c02700d11a06668875c8c130a9434044199d0e106671184199c5a10662b084198a5e106653b84199c2e106629284199c52106633484199d0e10661ea84198d3e106675284199d4e106630484198cb6106620c87ad8d0a19f23d4c2e10f511eae6f7876486c329d41b0c2d904e70d8453a426384c609ce1398a748da31b440ee47a981120caa3bfc77f1d4d1e9e1c787a7891a087a3d2c6790f4b26443d2c66f098b1cdc26247a3870633e23d0c383089916e671a85b99c6e16e61a285b88f370e3c3cdc0c7043d135623684d588ba135623a84d5876213522dcc8c10b7108ae6f7822b8eca385a103ce23040f3444103c605040f34f4103c721040f1ab4103cd0d040f348c103c553040f3774103cd39040f37cc103c20704571244115cdc3045714ec115cdd904551e5e00284608f2b34e410347919d561e3e231859a8f1b08c426e4335866a0942308c6110ec90e861d0845c8f1702fc3c3c08901dd1e062b487818d3e16f62de854c8eff10943bfc4270299047608e8a748d4b0b7c352462d9c3218b6714862d8dc218b63168e3a83f719ec0fd477d810603d23bcc2bf0a79122624481488eef0234347477588ea1352142c7cb12bd034e3478a6281a3034c068c0d1050911965348465941211923abcd190eaf1cf468d42939bca0a4e1498de68b2f0b642cbc3750b2d1b961f286e587c21b9607d875685630b64158448f8dca123a3b9ca690ee728243b8c671080d1dbe06a82ea834716340d1ca09034518466e8861194e2184653786119b76184624086108edb29f43b6c4c70edb15cc2cec1c50925123e2d3848e84ff170c13fc5d104fd0c461be831191f60c421a1ce3506870d0c71b41178b3a045a342ce350d0b38dc342c3450d0b1a141dd43bd94ee0ef63e583bc8ed719e41bc476982e2053a3b3c9970ecf266c544474f8f8e0f62380c82d029d1bc653a86f1907e1bc648984be8c5b0d8c70644a58e72129639b84a58bda1296415814e89130a5421b434d89120d32250c4a1094b12945434203840629d22b1c2d90c410f561ea862c85930f54380420d87aa0836121820d841a0b262b186f0839f0b240e7c3d5039d196e1ea865a8c8f0f54106433d87aa191a115c2c904570f5419e40af8e9e02be057822a8ab30f542b1454d87aa153226ac2c909a914ee164855886b70b241ad415d815e057211fc0af047f1d3c11f4401815e10021d0c0af07431d3c1d041c7815e071a076c0af01d9) (ReplayFast.packedGroup 6 0x29a41b5c78306d7068c1b5ca7506d729f41b5c05b06d729dc1b5c77306d716341b5ca6106d70dac1c5c25714dd0dae366836b8f060dae0b3836b8cba0dae0b0836b8db60dae14a836b94c60dae3c6836b808a0dae1cb806084d329dc134ca6904d31dcc134c67104d32824134c58b04d3108c134c1390241068e53e81a385b2068e0d18269875e09a653b826987de09a6593826984d20dae0d1836b878a0dae1e1836b84da0dae3bc836b87160dae1b58a6e84d32984134c78904d30554134c16704d31454134ca690e55068e1f781a391c2068e13681a38ef2068e22d81a382ce068e31081a382aa068e0b081a38caa068e53081a394de068e2e981a394ee068e13481a3904a068e0af81a38716068e0d183d98db629a20d1ca63034712340d1c6fb034729a40d1c1a307b319c41ecca0907b319641ecc68b07b109a6393826980b609a232ac3ef0cab059c32ac6550f9b01143e6c3930f9b1f343ffca690fff1e0c3ffc6cd0fff1b6c03047cd8e4e1f3602d82688cab0fbc32aca630cab1b6c5344621889210ea1f7c77907df29bc1f7c2d907df18841f7ca6107df1e241f7ca6907df1b341f7c58d07df11941f7c5d314ed047e534811f8cd6047e259811f823e144a1dec66b0fd10cb62c68464864329dc190c57d064312dc190c3bd06410a6632c814a851b1954146c3ef0519016e02d8a7c816f06440a6405b80b602de12b8a6e80c3298c030c36d00c3208c030c1cb00c30224069405b82ce016e05b805b865a016e030805b8532016e02d87cd89d61f3653487cd8d9a1e2e531878b872e1e2e022878b8ef21e2e3c1878b903a1e2e255878b94c21e2e0e5878b81a61e2e044882285330844537406194ee01860b3806194d201863668061865a01865318061872e0186022806180b60186583806189d601863bc8061816e018653480618f06018622d8061903a018626f8061895601860ea806194c201860e5806180c20a6606982998dfe0a66044829983f60a663c58298865b016c196c4eb065b29a4196c783065b1de4196c32d0d991bb63768502865b059c2b2405b816e016e534805b865a016e02d87cd875e1f3653b87cd90461f363e687ff94d21ffe05b86da8f9b298c3e6c0450f9b0e5c3e6c0890f9b1b343e6c1670f9b29a43e6c7830f9b11943e6c36d0f9b16343e6c1cb0c2b034c530432d83e20cb6196861588b61856537861595ba10ea1b6c16506db1ffc2c4432d88b60cb60b3832d94d20cb63c1832d94ee0cb6196836d90420db6504836d8ce20db653c836d86720db624c836d93460db6366836d8c260db6328812086d702cc1b5c37506d90cb653b832d90420cb650482818ce21bba05bca69016f1e0c05bc1f1016f29d405bc4e9016f0b6405bc38b016f0d8405bc32d016f0dac05bca61016f177c05bc37d016f163405bc48b016f13cc05bca6f016f035405bc281016f0ed405bc05b016f0edc05bc3af016f0f1405bc7cd016f29e405bca77016f298c05bca09016f02dc30a428194ea0a061c5828186d60a06140883588b610ea365c5e30d95091628982458966091606e824483bf1d140ef483394d220ce3668833895620ce38585128db7177441946d78dae1b6a419c6cd10671e742c448318d9a20c63ce8412904705a441143918f060e420f0ca6303c319fc0f0ca8703c30784362482f838220ae31a86808dff29e437fc4c70dfd1dde5318777808a1dde0f687768533058414c4829897220a60988829882a100a413ceb308c51a5e09886968fb304c43ecc19107551cae3c4872b94121cae338872b855e1cae2c687d88a2b14d428ac5150e57039c1fa46fd8e561bf63968b388b7729d42ddc26d0b7518562be850485471e0c151c63909bd070621581c18c2a1d72079c79d0381019626586fc80c3298c030c06101e5003e53c800f898e003a030c06100cb01941514821935610ea14cc82105311dde5318777872e1dda412c65d1045190e1c98642904705840a4482180b220860b48148903f0ebc21d47b999da1ee667b87b98f7229a23bcca390ef31de453a456589be159659284aa83ab07542b2481d8f0a20762e884de8fcf1f9c534481b9a461c823bcc4f514f519ee39c84348a0303b4280c20b0a0330bc280c67b18310cce2808333965e0cca0ffc77903fd19be050866f8cde1f6208bca63022f1e7408b473f94c21cfe60c873e902b37cc248480994d2202611f880988fe022a134c2690f19201641484a48fff2c9c25547b186ea18fa2cbc25f0b2d1e3e67b86aa84df29c4137cdd104df12043d8418784de1e3a0c1c183030d1a862b486a19c2e1a862a686a19c5e1a823fec63d09251fb60d587ec8edf08e43b7ce290edf15a43b747fb82d20b6a3face3b04951fce12f874c819302b406447f18dbe37721e6c1a70799067e1e1819f878a067e1f1819f8156067e044819e8c070a5430147ef87c612223f6c1a9056d1fae24680c88f7f14bc3df47e98d9a1fa62db85128fcf16343f3c785080d1ee622187b88fc3069417347dd834e0b9a07bca6301ef02a407b451d8bca14762f1851d8d2a14762c7851d8f8e14723ecc6cd0fb316dc3814245823e0b3a114c22904891f5e53887d79ba21f5e24082068adf1fdc2b7c56f0e891f4e3d38e2c8f2b1aac3ca4495960a12520d1ca6903471b5c0d1c78503451f4607682468f4f)))) (q (q (q (ReplayFast.packedGroup 6 0x1e4c36ec58703611b160b08a7a8d2f29ec34bc4410d2f0ebc2bb468b8dba0522344c0750799061e0c38a748cbb058432ec26114f90b5e21d82d785ae19563bc8a6c8c8738bc321c5610c8714bc321c5690c87119c321c1830c870d34321c4630c833aac320ce9d0c831a7c320c6690c630d8c71f438b871629a2183c9ab060d18ae07d875a842322a4108c8b11511038653080e18062038607f80e0836b29dc0dac211036916ee53c85bb829a16ee1f386968b3701ec2cdc62b093d159653b85658436015a09dc13b0acb07b40de407180fa01c228dc0890a75009602180248663055453342ff8f3a190202dc05b14f90a6e573829a84b3083c12cc2590f1900e6025803980720cc217eca7305fb0bfc17e44d3839a134e53384d3996a134e65e882e899f33dc267cd130c09128600f84a18032128604184a185de0cc224cca6909331e4c3b842eb94c20bae2c682eb91f60baa1edc19114cd0f4e19f83d381060f4e07e80a687a3086c18243b994f20ee611a83b98772133a1b0c2350c610b4675582d188c60b421abca6306af03f43be433b8d123a92188ca63062330bc188c62708010b4629682d18b360b461a682d18ef208a2154ca69055316143b942a7876e1a6205bccc7016f332405bca67016f186405b427f858214aa139c3d114e9068e0f781a389a606363fb8694824b3a64092c35714f1014e029812584ae29ba030c5dd0621016e26482f480a729f4029c05300b729a4366405586fa18fa029c1a300a709cc029c05300ab1224530405380a601560b4805582c20a52029ca6900a71e0c029c12500a70ebc029c1a300a7116c029ca6f00a71104029c16700a7014c02ac1d50875014e537805380b6014e09280538882014e1448053875e014e0b380538552014e53480538f06014e13f805384e6014e168805386da014e0e5805380c2014e15380538556014e15280538882014e5318053808a014e1d7805388b6014e1cf80538522014e26e80539046014e19c805380ae014e2508053831a014e0c2805380aa014e02983da8673298c19cc2b30673053419cc07d0d8901865318061808a01863c6806084ff09cc13fc1a304ff177413fc0b114d109ce0d1827394ea09ce274827384fe09ce53082738e4e09ca168c16705a30b4419cc1a3067329a419cc783067313ac19cc5650673049419cc3af0673016c19cc161067305a419cc4e9067329d419cc4eb06730a5419cc78d0f150b4653482d18f060b460d182d185a20ce60928339875e0ce61b0833994d20ce622d833983460ce60b2833981620ce634383398bc60ce619d83398b1e0ce621d833987a60ce219dc45b0677049419dc3af0677208419dca69067719c419dc7830677055419dc0dd0677282419dc1190677047c19dc14f06771f2c19dc33b12bd0b4653082d189120b4219dc57d06750b460b282d185a212662b28a62891317441c642d194ea0b4639382d184fe0b462dd8a6084ff1c9c13fc27f0719049653e812582ce049653481258d9a049667681258cba0496617812581da04962448125960e0496534812594ee04961db812594f204965378125893204960aa8125993e04960e0812599ee04966dd8125845a04960e681258312049667d81258a7e04960b281259a5e0496100812587860496411812582be04965318125878a04960b4812585a204967598125934e04964d481259d2e04961da81259dba049633881258f060496743812583460496289812586da049640e81258d0e0496530812587b20496723812590660496092851b878e146e681851b88fe146e383851b8b26146e384851b8f3e146e0a5851b81f2146e2f6851b8f8e146e28d86438fae190e4868643840a190e3f1889a893329a424cc6cd093329dc24cca690933282424cc3b5093319c424cc3b7093329e424cc7830933046424cc1550ca90b4653a82d185a2190a244ca6909131264244c4890d991266345849994d21266366849994ee126653484999412126633884998f06126622d849982321266324849981ba126608f8499829e12663e5849989321bee5a8833b94d20cee504833b82320cee06e833b86760ce2345ca690d171a2c37dc4890d99077e0ef8a74891329dc244c65d09131694244c45b09132084244c4e9091329d4244c161091305a4244ca690913016c244c4890df700543c5468b94d21a2e366868b94ee1a2e534868b94121a2e338868b82721a2e211868b8f061a2e08c868b8c920482188c79d062119760d1865d94d219763c1865d8d9a19760b3865d8b4a159232ac0dd0641123653b848d8f961d0a1f7c4e907df29d41f7c83f04e10d8653a836189d20d82154c43f05530aa4144401380260fbe00b882487b30dd41ecc2d1019107ce0f9800887a302cc18f438b8b0a11921b5c60d06d71bd40a742698f0609a633884b28347068c134ca7504d329f4134c36b04d30ebc134ca7704d30f14134c3c304d32c9c134c26907172cac1c5c823071729a41c5ca0907171b341c5c6db071716241c5c7e70717298c1c5c1cb071729841c5c04507170e5c1c5c0ab0f0d09a653e826986d609a61d7826994ee09a61da826994d209a63c182698ce209a650482698ee609a61e882698b0a09a63e3826982aa09a62ca826886d70dac1c5c25714dd0dae1b5838b8ef20e2e22d838b88760e2e2208a6e86d7) (ReplayFast.packedGroup 6 0x1d5a345c6d714d11056533841582aa10560b38a64882329a4208c78307150496334812586b20496126812482030404208c411082b105433f468981321a2604d86898e8a1a2648984f88bdf04b42f7448982ca12262448a6c8c03180453c46738ce20e7a337c7550f550f7e6ec82d18f560b461ef8de685173a74145c56b05a1085610a828a828b13e40a2c14509ad19ae0b48a668cbb13ac32ec4e90cbb13bc32eca6d0cbb167c32ec5dd14e9190605686418bbe12f2314ca630c53247c0794355898e0d5230cca7b0c33110440f45d5860e1bb2262c66b098917162d085c59146226a1c8c6cd0721156630685598ed202da199c33314f1107e20f867e8a9b0684298ca690a6333b43c7451d829614763ef85068a2b18f40fa422f94c208be07e80e2824f131c093c2c5045d024e0938092875b29e41d6c3a7075b114c1d6c617075b298c1d6c3ad0a2b16ec28ac2b30a0700ec075448f891e080a261c0fb0a21125653484958b0e06c2247c3b7091f13ac247c275091f09dc247c1c5049d0d461a88148891729c4245c397091708dc32544779d2e11de4b18e9888df14c4237c545036510b6029842d82aa29921ffc17d0cbd0ff674383fd9c5e0ff62b083fd8c621efa1f9ce1707cf38bc1f3c56107cf14bc1f3c56907cf19042a643df8f560f7e11d83df905a379218dc5a106370c6c44d43db8f560f6e70b864287b30d641e9c3631c75053653e814d892a0fda049ca7701270534049c3e701250ee615b8696873f29941cfc595095d0e7653d839d851a0d9e0298a64823729cc08dca610237174408dc8fb02371e1408dc58d0237046c24543538bbe0d4e2e183538e920d9a01bc03714dd0d2653e834989d21b3a182c1a5060b069c135415789be055e533815782ce055e0ab8a64837306e4182ccc7060b0624182c19d060b3284182cc9f060b2b4466441f994c207e601a81f885ef09541ec42bd9046299a15dc51514c90ae641f851c823f047c53241a3834629d2153c82514f501960328a7c854702d4337429b8fd229a2148c2a714f1004e0098a7a81e703cc531428d82aa29ea13ec7dd14f909ee3f08a7c849f1bcc53e42218f3629d210cc7f314f5082653e820986a6124a0eac2d50d1101c6054807080f301e41e941b78d6a29b20cac77903a9061e422848e82ff29d40bfc4e902ff097c3cd401d803a05fe00c80b682fb008c0bec01f016d05c653b81719d12156209cc5d514c5046e2eb811a825b29ec096cacb087501ce0398a72820f2984083c7890bad03c61dc8822814f0a8c53640a384c6028e3398576812f29b404ac5950545024e10c83de812307c417d408582aa2992040ca77010301ec040c07901030f9c3724073841e0bea025ca7500971774025c91b019d00fe11a8208807b29c401ec45f007b011401ec29b0c95009e013803d810600f653d803d82aa00f6532803d998e00f6013803d82fe00f60be803d82d200f60b0803d807a00fe01f804b94f2012e1da804b82ca012e536804b82ce012e37a804b8c1a012e0b8804b829e012e53e804b8d2e012e130804b87c6012e051804b94ee012e039804b94d2012e338804b8f06012e157804b80960206039808188de020619f82fc8097012c040c0fb010311dc040c7430103130c040c12d01031b34040c39d010310bc040c70901031c1427f404b87ee012e17e804b805a012e025835c80db014c036c57914e100fe1db8a7c807b29ec01ec169007b058401ec187007b331c01ec17b007b05f401ec17f007b055401eca65007b1bd401ec60d007b009c01ec171007b053c01eccc9007b065401ec3db007b024401ec619007b15dc01ec27b007b09f401ec445007b110401ec03d007f09f401fc27b007f05c401fc14f007f0cfc01fc441007f29dc01fc98f007f299401fc307007f058401fc169007f00fc036ca7700db0594036ca6d00db0584036c16900db2994036c16700db1e24036ca7d00db0984036ca6900db19c4036c1b700db1964036c06d010329dc040c0fb010309e4040c139010324cc31c406d80861dca01fca61007f01e401fca7d007f110401fca77007f098401fc305007f0c0401fca69007f03ec01fc7cb00c500f601f803d804200f6025803d807a01b61a4806d810201b6042806d81e201b61cf806d812e01b6538806d87fe01b615c806d87e601b615d806d849e10b201fc083007f059401fca6d007f05ec01fc17d007f05fc01fc169007f008401fc195007f0f6c01fc091007f01b401fc03f01270acc049c10701272984049c5d101271e24049c65d01270c04049c2eb14d101b6078806d80da024e049809580da025653c80958042025614b80958572025615d8095857a0256110809585ee02561f98095812a029e053828d881a140a049ca7101270e7c049c291012718a4049c28d0127024c1fe450380e6208a031c6710a05009e05b8027800a009e36e802794f6009e0aa802794ca009e37a80278c1a009e05b8027800a009e0a7802780c6009e10a8027998e009e664802787b6009e01385c586f617160b485c594fa171636285c584c2171634585c594d2171603a85c5860a171618085c581f6171630985c58d9a171236eca7d0dbb29ec36ec1550dbb299436ec6f50dbb183436ec14f0dbb171436eca610dbb1a5c36eca770dbb29ec36ec1550dbb299436eca690dbb)) (q (ReplayFast.packedGroup 6 0x934124c24304931e1c124c64704932524124ce8d049312bc124c2490cef153c33b46d194d21b4649986d1926a1b4634a86d18da21f8653987e182be1f8653387e194f61f8641187e194f61f862068a6e8cd7299c335c63d0cd71b9c335ca7b0cd729f4335c1a70cd70684335c1a50cd719ac3f0ca690fc315543f0ca6f0fc30adc3f0c7e10fc7145c3f1c40d14e51f861da87e18c921f8653287e194f61f8653e87e192e21f8649a87e192da1f8649987e18b1e1f863a287e18d0e1f8627787e18c421f8611e87e18fc21f8e08187e3885a29ca3f0c0bd0fc3153c3f0c4f90fc30d1c3f0c29506c11f7e53a87df92261f7e42c84bc8dcf29ec373c45314cd126653484998b1a126650484988d6f264435bc6b70dcd1d96686881a81db03b43b2c75d0ecb32d43e844238856108e3d184238eca327a116c22d08451f1e22187c78ed21f1e29f87c78cde1f1a08ac11514f505763e1815c8ebf37d43af47679bea1d9a248cdf509211b7e6f98766865f1b7c19747dd8dbe377a356c6ad065d1f5e3568dde837306e467d47d5837233f2005c1b9001506260c48cfa8ed3062467e44438312002a057c0af08851136057844c885702bc67c420b841610aa0e6c20b039903b6076842a804f009c53146fb8df6052a2eac5d514ed0db60b5836c8eb300543ac42218e8a08820fac1f514f9096600a825887230e4453643b9877229ea08dc11b14d114763a2851c86a717441a942bb85762982196c32d14d1032612a80c88de71bcc53a46898ed229b2339c68914e118263048a6e893b211424e437f86fe298a17aca7d05eb132c17ac1a705eb0b8417a43ed87da2982302c2f514f9165e53a859784be165e27487fa8a0313a42cb44d39b761efa11eca65047b1e0c33940859a5e021665a8085837202166818085810a08f6280823d847a134e26986048d1f0e3c34744238a7e108a3e3c7ad0479108e211823c8c0b18143d647c381da07323dfc7c30f7f34bc3dfc2010f7f1f1c3df47cd985e1f3607684d28f8f32d40dc47c38f86299a337cd030cdf11fc33747c382ca29ea3dfc00b0f7f14fc3dfcced19f5181667e86059a2218123dcca630f7330bc3dcc62702b902166818085801602162a080858a7e021623f808599de33ea041c053010900e65318039871e00e601c808381061ee605f80688eb30f042b943ad94f20eb626383ac8bd7373c2f5cdd90bd729c42f5c2d10bd7148c6dc41719d1205c62ae81718a5e05c62f581708443098c11042db94ea0b6e12f82da88f329d423cc2dd08f30b8c1d9410b8d7e042e085847988f2118223bce9708ef3a6423bc4770eb325a426c44598ba211663ac8a748013116400447b18a421b823cdc16514cd1e5e131879784be12fa3c7ce23039100ce01a8033806612ba1d4ca77075328241d444ab89561e3e59384128b3b167453e43d39c1e0f4e53983d38a420f4a2c5ca690b17162c3b944179d4a105e75384179346105e20b878f8ab21e3e53287658c0e299a291c26f0a47148c3d540f594fa03d616c80f589d2144201cca630073020c01cc03901e91ac63588a7c80d71e14035c58d00d51c363868a6c8ccf199c53d44758f5611d63b284758eaa11d2064c37501911c360298a6680e701ec039c58500e71c34039478d84be29ba3c5c15514f51e1e74387879d161e1e32d87878ef2191a10cca7b043313a410c46c194da1b062e886c08af729842bdc5d10af5139e2548a7c87db139c1f6477d83aa0f8a327c0530c9f1b14327c26114e512d662284b5988612d635f84b58c9e0ec2223c449088f1104223c447096b29dc25aca65096b1e4c25a438594d20e163c983848ca329ec328c2570ca10a2e34f828a846729c4119c3930465108e26787ac8247048c21141e5860e0792388ca690e23281c31243cf89d20f3e27783ce8d5707b4355c1e90d550bd61fb82f5960e0bd20fac55503e9158e1a385639236034a1dfc0fb0935004600b801180220efe53e83bf877e0a8208aca77022b188408ac12d022b045422f45538ac629d2108c2111c69153e538854f817a1a22197c54f065f154c197c7551bb9089e67684ce80cf089c033c71100cf019c19742478416091a317c5a90c5f247c31742a38f0a0a8e2c682a394120a8a3b8c25d0ee3099418c47698ba219b2110c22114dd1d2653785318f6229d218cc1c506330c64298c5550a611c8665e86808a9b1eb42a6c7210a9b153469744ad895a29da355c6ab0631137612e84dc8e871e7c2f646ef94c61bbe08080f48a7307046e1445f8dde29da1d4ca77075324cc29c400f94f2003e22f800e864f29f4193c4c7064f0ea4193472b8bda142a11dc46904751bee3ea86fb8f8a141a379c8fb0de119be6888d26892f29f424bc4c7092f0b1424b423b8cde08ea19bca7d066f0b1419b45598dea1562325c8fb0c171634305435586aa29f230fca7d0c3f131c10442b1856229f2084c10907e908ce53882338466192a15fc78509290a963ce861e8317062c152c6bb14c907f615f81fc842b0a9410a44ad895a1bce59684ba8ddb280454446e5843a29ba108c2111c6d1b7653986dd85de0bf236bc7c314f91ad635f86b58c1a1ad63cb80b6896329bc258c37b096300cc25843f18b020fc2235c68b01f1070605781c199da070622681c1841607060e0846b8f7211ae534846b88d6) (ReplayFast.packedGroup 6 0x29ba08ac063022b29c408aca7b022b1c3408ac16514cd004653d801194fa00461da80118992004608a801194da0046275801183420046249801194fa004653d801189d60046008815985c2199a08aca7b022b29f408ac935022b24cc08ac695022b04540acc4ef02b305640d4c7150353299c0d4c0b114d1056653e8159822a0566277815994f6056627581599266056649a81598d2a05660ac81a98b3e06a63668a6882b329ec0acc33114c904564998115926a045634a811594fa0456031811594e20456373811594f604561da811594d20456366811582b2045653281158ce204563c18115835204562f78115822a06ae0d381ab834206ae38681ab882606ae53981ab857a06ae38581ab85a606aa08ac3b5022b29f408ac4c9022b056408aca65022b082408a41ab8c5610ba0d4ca7b0353095c537415994fa0566031815994e205663288a6e822b29cc08ac063022b29c408aca7b022b014c53340c784d22992031ca7b00c729f4031c063018f13a4063ca75018f031c08ac4eb022b29b408aca67022b298c08aca690db5018e063806394c6018e373806394f6018e53e806392e6018e4b78063926a018e499806396a2018e1da80638352018e53a80638bb6018e08a8063898e018e0ac806394f6018e53e806380c606ae17081ab8daa06ae3628a6680c7098c031ca7d00c725bc031c97100c7031c031ca6300c70454031c93300c724d4031c1a900c729d4031c5db00c7246c031c6e700c729ec031c97300c725b4031cb5100c70ed4031c35500c718f4031ca6900c70774031c58f00c7018c0d5c549035729b40d5c4f903570c1417f4159825a056621d815994ca0566224815982b206ae1aa81ab8a2206ae31e81ab94d206ae07d81ab87ae06ae0ee81ab8ce206ae2c781ab88be06ae0ad81ab80c606ae0f881ab8eb206ae2b881ab85fe29b20acc2df02b30b840acc82314cd04560ac8115818e04561da811594fa04565398115858a045626381158a22045607d811594d2045619b811594c60456373811594f604564b9811592de045617f811594ce045613e811584f6045608a81ab856e29ba0acc15914d9045653d8115822a208a0d4c235035306a40d5ca730357031c0d5ca6303571b9c0d5ca7b035729f40d5c973035725bc0d5c3b5035729a40d5ca0903570bfc0d5c2750357031c0d5ca63035725cc0d5c96f035729a40d5c2ff035729ec0d5c3b5035509d621d827594ce09d60b482758e4e09d63ad827583ea09d61eb8114846b29b411ac79b14f5045608a823583e215ca0d4c0c70353298c0d4c6e7035329ec0d4ca7d035325cc0d4c96f03530ed40d4c2cd035329a40d4c2ff03530b9c0d4c529035304b40d4ca65035329ec0d4c3b5035325bc0d4c9730353031c0d4ca63035329a40d4ca7d03530b340d4c2ff035319c40d4c349035318ac0d4c6e7035320840d4ca67035305a40d4c1f50353117c0d4c1f10d49031e53d80c794fa031e0d480c784ea031e53d80c794fa031e0d480c794ea031e27480c7876a031e37380c7846a031e09680c794ca031e063827794da09de1018277849e09de05682778c7a09de534827794c209de3c1832c84eb29cc13ac17f14dd092653a824989d2092641182498e4e092605f8312846b29ec11ac1a9046b29d411ac25f14dd06ae13b81ab84ea06ae53e81ab89d206ae2aa82b0818f29ec063c1a9018f29d4063c0c7035729f40d5c4e9091d06a612481a994da056653d815982ca299a031c15b00c729f4031ca7b00c713ac031c2a100c7056c031ca7d00c7131c031ca7b00c713ac031c1ab00c706a4031c1c500c729a4031c29500c708d4031c51100c703ec031ca6f00c70564031c2b700c71374031ca6500c710ec031c1f100c50a860b682a081f303e41384249849219ae533866b926619ae49a866b8d2a19ae53d866b851e19ae53e866b89d619ae277866b82aa19ae0b5866b94ca19ae0db866b8f0629a2147ca7b051f29f4147c011051f0d54147c2e1104509264998249926a092634a824994f609264b8824992e609264b7824992da092631e824994ce092633582498e52092639682498f3a09260e582498f3e092636882498b1e09263a2824984920a3e0aa828f82d60a3e532828f88de0a3e1478677881a29ba147c63d051f208c147c02b051f00b4147ca69051f02c4147ca2f051f092c147c1e7051f1364147c7cf051d079e02281e6849720142db42499c1a092653982498da209262c78249926a09263a2824992de092631e824992e6092633582498e5209263ce8249985e092639682499a06092665a82498016092653382499266092634a82499d66092653d82499dba092653e824992e209264b682498492092e53e824b926a092e31e824b94ce092e499824b8d2a092e53d824b89de092e0588a68849329a4124cced0493066c124c47f04931ce4124c1b904931504124c701049319bc124c16504930554124c16b049302c4124c083049334bc124ca650493327c124c7530493373c124c7ad049319c4124c499049311bc124c24104932984124cc1904930eec124c557049329bc124cdbb0493189c124c50104931134124c35b04931ccc124c1c10493391c124c08b04931e9c124cdc304931dd4124c55d049317ac124ce1904931484124ce2f04931b84124ce410493092c124c3590493))) (q (q (ReplayFast.packedGroup 6 0x4b61da812d898e04b6162812d8c3e04b6288812d8c7a04b607d812d82ca04b6536812d825a055e086815782b2055e3c58a64825b29a4096c63d025b29b4096c695025b06a4096c78b14c9045607a811594ea0456008811594f6045653e8115926a04564998115876a0456537811584ca045612e8115822a04b6263812d825a055e21c8a7a825b1674096ca6d025b1a54096c12d02af29940abc78b14cd04b6536812d94d204b6366812d94d204b6504812d94da04b620881a8822b29f408aca7b022b29bc08ac265022b0a5408ac6c514cd018e53d806380c6045612b8a6e80c70454031ca7300c7055c031ca7b00c71144031c3b500c704b4031ca6500c70714031c3b500c729ec031c45100c7055c031c16d00c705bc031c43b00c71124031c12d00c72994031ca7d00c7131c031c29500c5071653681c580a6299a08ac115038b055c0e2c3b50c3d04565348115822a071631e81c58022071653e81c5811e071611981c5844607162d381c58b1e07160ad81c582ae071607a81c594ea071649a81c59266071653781c58ca2071608181c594ca07160e281e194da078634a81a994da06a633881a98f0606a62ca81a9882606a6383842e822b29f408ac157022b093c08aca7b022b04540d4c25714dd04564a58115928e045607d81158c7a0456008811594fa045604781158466045611181158b4e04562c7811582b604560ab8115822a06a653d81a988a206a607a81a994ea06a649a81a9926606a61da81a9825a06a62f781a9887606a602881a984c206a628881a9898206a625c81a98352078653e81e18022078604781e18466078611181e18b4e07862c781e182b607860e281e1820629ba0d4ca69035319640d4ca61035329ec0d4ca6d03531a540d4c7830353299c0d4c413035329bc0d4c045035306a40f0c1cb03c311140f0c43f03c3034c0f0c0ab03c30e240f0424f94ca093e3288a6e82af055c127c58f049f24cc127c935049f03d4127ca75049f29f4127ca7b049f13ac127ca6d049f1a54127c011049f093c134c26904db1b34534426989de09a653d826989d609a62cf826994ce09a63248a64849f29d4127ca7b049f13ac127c4ef049f1c4c127ca67049f093c134c68714d1093e3248a64844b131c112c2370dd5077653d81dd8c920d9a0abc93302af24d40abc0f502af29d40abca7d02af29ec0abc4eb02af29b40abc69502af13bc0abc11502af08cc0abc01102af023c0abc11302af055c0eec22503bb072c0eec43903bb169c0eeca6703bb131c0eec39703bb08dc0eec04503bb122c0eec32b03bb198c30a41578022055e08981579266055e49a815781ea055e53a815794fa055e53d815789d6055e53681578d2a055e277815783ba055e3a8815683bb00440eec11303bb24cc0eec93503bb03d40eeca7503bb29f40eeca7b03bb13ac0eeca6d03bb1a540eec4ef03bb167c0eec6af14c9045608a81dd94da077607a81dd94ea0772111c4c704470e5c111c237044508d653e8235898e08d653d8235904608d6096823585be08d60ac8a64846703d4119ca750467298c119c115046729b40eeca7b03bb299c0eec6db14d106a61ce81a9820629ca08ac13d14cd03d653d80f581ea045612f8a6e81eb29ec07aca7d01eb13a407ac3b501eb03d408ac45314cd03d609680f594ca03d608a80f594f603d653e80f589d203d600880f5926a03d649980f5876a03d653380f5827a03d653680f58d2a03d626380f5849e03d607a81a994d206a631e81a981f606a633881a98f0606a62c481a9885e1c1a031ca7d00c70ed4031c51100c71674031ca6900c703ec031c3d700c7018c31141598a220566534815981f60566338868c822b29ec08aca7d022b13a408ac011022b023c08ac3b5022b077408ac11502b329b40acc01102b30ed40acc1590353298c0d4c1a914cd07762c781dd82be07762d381dd8b46077653181dd840607761c781dd849e077606281dd80a201a20d4ca7b035329f40d4c4e903530ed40d4c45303531c9c0d4c661035315dc0d4c5ef035311240d4c1a914d106ae33a81ab8f12113a0d4ca65035319c40d4c65903531d24530415994f6056653e815989d2056658d81598bb205665338159849e056653481598c7a162208ac13d14cd018e0f88280802329ec008ca7d00230044031c063022b04540acc1590353298c0d4c1a914cd04560d5811594f6045649a8115926604560ee811594f6045653e81158022045653a811580c60456538811584da04561c98115822a299a0eeca6303bb160c0eeca6703bb29a40eec6cd0b1106ae53681ab827a299a0d4ca75035329c40d4c393035309b408a41598f3a05665338159827a29b208ac233049100460088115822a05663de8a68822b29f408aca7b022b04540acca6502b30ed40acc6e702b305640d4c12d035313ac0d4ca6d0353018c0d4c79d0353298c0d4c48b14cd056653d815980c60566538815984ae29ba08aca69022b25cc08ac011022b25bc08ac063022b29c408ac1ab022b29f408aca7b022b13ac08ac11502b329cc0acc67102b3018c0acca7102b31b9c0acc3b502b305b40acc16f02b309840acc159035320840d4c76d0353125c0d4c327035307c40d441ab94da06ae17f81ab94ce06ae53181ab891606ae53d81ab84ae29ba0d4c0fb08bd056653d815984ae) (ReplayFast.packedGroup 6 0x29c4082ceb3020b1744082c8fb020b0cec082c58d020b072c082c785020b011c082c3af020b174c082ce47020b1bcc082c497020b1de4082ca33020b28bc082c763020b1a5c082cd2f020b0974082c265020b0584082c823020b0a54082c089020b04140b8c34702e323540b8c56302e303bc0b8c2eb02e300b41b341059c4604163c2810594de041612e810584ca041619681059b7604166e7810599da041626781058f5a0416399810599ee04161d781058ae204163ca81059b8604162e8810591f6041619d81058b1a041622a81058776041610081058d5a0416136810582e204163cc810588fe041668181059d12041676e810594e204160e58105808e04163cb810582ea0416423810582be0416531810591f604162c68105898e04161aa8105898604160168105893e041607581058bfe04120bace9702eb0a2c0bac9ad02eb201c0bac45d02eb379c0bac17508db1acc3d743c988ca29da1b3c46d093505c676e817194f205c60b88367866e0d9e706823c85171e14145ca6f05170974145c26505170cb4145ce89051733b4145ccf705173b74145cdbb0517373c145ca7105171744145c8fb05170cec145c58d05170d9c145c797051715c4145c8470517212c145cd03051711fc145c79905170a2c1e4c4d90793092c1e4c50f0793142c1e4ca03079317fc1e4c2930793192c1e4c3c90f5d125e53d84978ba202c21b3c6b106cf12fc1b3c2d914f90cee0658366851711fc145c7db0517200c145cde705171ebc145cea505173a9c145c33b0517267c145c1750517053c145c28b06cf030c1b3448f8c5a0ada0ecc1d9091f203410b448b94fa122e263848b876e1442242c15514f50b2e06182ca88d70adc3a641fd83fa14f2227c705089d11461bc845189fe11460ec8216860729cc181c21b060712a4181444f889e29e201eca71007b08dc01ec3970079113e384844f8b6e113e3ed84fa888b23dc26d415b8bd6056a202ca73080b086c202c4a905f50fde07d850e85d330bc174ca6305d336ec174ca6f05d31e9c174c23d05d312d429c41db94d2076e36681db8e7a144a0d5c44d0357022c0d5cdbb035729bc0d5c77503570ffc0ed409d8136027604e81aa825b38d4096ce37025b0d14096c8c1025904163228105820a192a145c2e905171acc145c6530675056e74c815b8dbe056e0ad828b9c5a0a2e1b1828a87af38b4145c55d051738fc145c52f051719a414543d584720a2a1c9ce89072729dc1c9c2ff072714841c9c359072739041c9ce8b0f690e2635f80b6823711ac08d436f9b861f5a1b3c7850c150afe15f8a6886931b345344331875e0dba195ca630657072c0f342e789de0b9a193c247064f1e84193c08b064f373c193ca71064f1dd4193c4b503b50c4e6e2846884e729d4139c25f04e70dd4139430586e209fa17fc7b107a50b9e27484bc85a7149c169c371097d09ce53a827389d209ca10ac21514dd0af63ce8484856303ec0a642a182d6299a142c627050b0574142c10d050b1eb4142c81b050b34bc142cd0d050b054c142cc9f08550a06711842084ef1c0413bca6f04ef12045384275880a29ba136c81504db08d4248426b8fa21e82134ce9904d3190c0ad424f8ab21e8211ec7a7047b1d7c11ac7551bb108ce706823390fe383a111c52104473904111c6e10f51082e338820b8f06082e53e820b885e082e08f820b8c56082e2aa820b878629ea0f0ca7703c319c40f0ca0703c326a422f41c58176071633881c594ee071625482c68353298c0d4c0ff0a0505b6105816d8eba05b665a824682b738340adca7302b73a641ea415794d2055e392847e825b11fc26a411f81f60fda08aca69022b1b3408ac391022b1c2c0d64113823e044e08c8113829e044e2be8284821f02dc3d0410d8d02043631a80ec81eb090c07ac7910cb503063d080c18c6a1132047ca71011f09ac245406994e201a611b8216802b29a4008ca670023023c008ca7b0023299c008c011002b0054034c10f00d3044c034c11500d329f4034c3b500d301a4060c4ef0161023e09e8a6c80d329ec034c45300d30434034c11300d3057c11a401594ce005600a80698b1e01a608a8069802201a64998069876a01a6034808f94f6023e49a808f81ea023e53a808f94fa023e499808f89d6023e277808f94da023e34a808f8d9a02c2034ca7b00d329f4034c82300d31984034c13d00d304b4034ca6500d329b4034c0c100d31b34034c4c700d30b84034c51100d303ec0d440158b1e005608a801581ea005653a801594f6005653e8015926a00564998015876a00565338015802a01a634a8069818201a6536806989d604b200ac017002b0054034c58f00d3056c034c93500d3018c034ca7100d303d4034ca7500d31d14034c11500d30044034c08f00d329ec034ca7d00d325c4034c96d00d324cc034c3b500d301a40abc96d02af25c40abc0f502af018c0abc11502af29d40abca7b02af163c0abca7d02af24cc0abc3b502af153c0abc12d02af13ac0abc4ef02af29b40abc6cd016101a60348157868e055e27c8157817a055e096815789d6055e277815794da055e36680b0825b29ec096c577025b1984096c13d025b1124096c23d14d9045653d8115887204565338115822a04b6539812d81ea04b653a812d802204b653d812d94fa04b649a812d9266)) (q (ReplayFast.packedGroup 6 0x1e14013c047004f34bc013c133004f1de4013c761004f2394013c697004f391c013ca77004f3a1c013c5e9004f36ec013c201004f009c0bac0ef02eb1e140bac48502eb04cc0bac76102eb29f40bac26302eb1de40bac69702eb29dc0bac5e902eb34bc0baccb502eb002c0bacc9f02eb30bc0bac0ed02eb1f540bac53f02eb36ec0bac20102eb29940bace8702eb23940bace4702eb236c0baca7b02eb298c0bac1d902eb3b740baceb302eb17440bac81102eb203c0bac80102eb373c0bacde702eb155c0bac1750337131c0cdc3b7033718b40cdc16903370a540cdc1590337122c0cdcced03370cb40cdc587033716040cdc0fb0337133c0cdca730337383c0cdc65703371d140cdc7ad033704140cdc35b033716440cdc4510337164c0cdc73303371b7c0cdce99033105d653c817583f605d61b38744804f29c4013cdd1004f01a4013c053004f116c013c481004f29e4013ce97004f29cc013ce0f004f06fc013c557004f0f1c013c2c5004f0d6c013c02702eb05d40cdc7a3033719bc0cdc79503371eb40cdcdc3033718440cdc7f1033708f40ccca730333383c1f9413394f604ce2e880b081df29f4077c0ef0f3904161628105876e041620681f480bb066402e40ef879203be76e80ef8ec603be69780ef8ec203be51780ef946603be3bc80ef996a03be00580ef890a03be64f80ef985e03be07680ef8faa03be29f80ef8fa203be53180ef9d6603be53d80ef820a03be53980ef858a03be70780ef94ca03be0e580ef8f0a03be02380ef94de03be6dd80ef840203be3cc80ef82d203be0b080ef959a03be22e80ef94ee03be2f480ef833603be74380ef94ee03be53d80ef82d203be0e280ef9dba03be53180ef9d6603be16280ef8ba203be0e580ef8f0a03be1db80ef80d203be1aa80ef881a03be24580ef844e03be2a680ef863203be41180ef8ae203be07d80ef892a03be35680ef9b8603be04480ef805a03be2c880ef885e03be32b80ef829e03be1ad80ef8fba03be11e80ef81de04ce36d813386561622077c0eb01df03bc099c70902671cec099c7050267092c099cdcf02670d1c099c38f02671144099ce470267385c099c3e702673a64099c47702670054099c7db02672624099c505026726b4099c13304b317b412cc3990889066e53c819b82ea066e2c9819b8cde066e3d6819b8d5a066e1ad819b84fe066e723819b869e066e023819b94f6066e3bc819b94de066e0b4819b82c2066e566819b88ba066e53b819b94ca066e53c819b8b26066e13f819b9c8e066e743819b94e6066e0e2819b9b76066e76e819b945e066e519819b993e066e617819b81da066e759819b86c6066e2e8819b8336096602382598ef20966537825994f609660b0825988ba096653b825994ca096653c82598b260966566825994e609660e282599466096616282598b5e096618a82599b9e096640c82599026096612b8259866609661da825992660966410825984b20d2e32c834b8e5e208a18ac779062b29bc18aca7b062b058418ac45d062b36ec18acc9f062b30bc18ac0ed062b299418ac733062b0c541a5ca73069729e41a5ca7706973b741a5ca2f069728cc1a5c77906973acc1a5ce0f0697234c1a5c8f7069716bc1a5ce4706970ff41a5ce1706971e141a5c451069719e41a5c4c506971ae41a5c6ed0c49066e0cd834b9b9e0d2e40b834b90160d2e40c834b90260d2e12b834b897e0d2e22b834b94f20d2e448834b84a60d2e1a5846d8cb211b6199846d876a188222bce2308af156c22bc52f08af1e0422bc66908af38fc22bce2d08af0c5422bc7d708af370c22bc79508af33b467b419b9b76066e64f819b985e066e076819b8e66066e18a819b94e6066e1b1819b8aba066e53b819b94f2066e743819b9dba066e759819b9c1e066e2e8819b9c8e066e1fe819b8a5e066e70b819b8f02066e334819b9c7e066e716819b9c46066e511819b9226066e25f819b9132066e0cd8450869f29c41a7cdd1069f0e5c1a7c257069f12041a7c733069f0d3c22bc7a708af009c22bc3fd08af1e8c22bce1708af1e54308427f94ca09fe539827f838a09fe531827f858a09fe3c2827f871e09fe12f827f86e209fe371827f84fe115e1f184578002115e2ba84579042115e32c84578296115e2c0845784f2115e0ac8457861e115a22eca7b08bb29cc22ec2c508bb12a422ec36508bb012422ec3b908bb00b422ec02908bb05c417e42eb993e0bae07682ea88a31e14228cced08a31254228ccf708a309dc228c7950f750c5664f8315985e0c56076831482eb29e40bac78502eb05d4228c4950af905d6385817582ea11461c28451876a18aa1e4ca7b07931744058423f9b7608fe537823f985e08fe531823f993e08fe532823f8f5608fe168823f9bca08fe6f3823f896a08fe11f82b5856a0f264168558862b36ec18ace0f06290d9e2d883678e3e0d9e38c84fa862b08f418acdc3062b1e54175cced19ed0a2e6dd828b94de0a2e617828b81da0a2e531828b847a0a2e3d3828b9b860a2e25a828b88561e520bac72302eb1c742284171861605c618a80ee820b1e74082ca7d020b1214082ca65020b1634082c785020b0f24082ca6f020b32d4082c00b020b1214082cc9f020b30bc082c0ed020b1f54082c53f020b298c082ca65020b29ec082c053020b) (ReplayFast.packedGroup 6 0x5be537816f86f605be707816f89a605be6dd816f9a0605be337816f88fe05be366816f82de067e36d8a7a82df298c0b7cc2f02df14040b7c19f02df0a140b7ce4702df0efc0b7c1fd02df1ab40b7c59b02df373c0b7c35b02df10140b7c73302df156c0b7ce8702df14bc0b7ca7302df0d8c0b7c2c502df383c0b7cedd02df0d540b7c78102df19a40b7c62502df04640b7ce3f02df09dc3e940c994f6032653980c994c20326064816f82de07a653d86da82df298c0b7c36702df132c104406f80de05be0b78566816705a4059c0b306a1032653d80c994c2032653980c983f2032653180c9833e032670780c994c2032653780c989a603266dd80c99a06032660c80c9839a032614680c9993e03260b680c98ed2032633780c984e6032653280c98f06032606481e983f207a653181e988fe07a661781e9850a07a635681e986b607a631381e9885607a653d81e98e7e07a636681e99dba07a675981e9878e07a653981e9808e07a610481e983fa07a66e781e98e6607a626381e98a0207a61df81e98dae07a619481e9864a07a674b81e99c8e07a674381e981a607a667681e98c4a07a617481e983d2080e35582038332080e69782039b86080a0feca7b03fb29940fec67103fb1e0c0feca6f03fb116c0fec25703fb10540fec82103fb07fc25741f98db629ea064c28d019307e4064ca7b019329cc064ca61019303240feca7b0db5032653180c9985e03260b480c98efa032614680c994ca032653880c994f6032653780c982d2032632780c99dba032670780c989a603266e880c9890203262ab80c986b6032622d80c984ae032630c80c98ce203263c180c9993e032613980c9878e032636680c9819207f600a81fd856207f619d85c08193383c064ca6f019329c4064c481019336ec064cdd101932984064cc1901930734064c16d01931da4064c627019310ac064c197019311fc064cd0301930a14064c73301931e9c064ca73019303240fece4703fb29ec0fec45b03fb095c0fec61903fb3a1c0feceb303fb3a5c0fec19903fb0704308419f82d2067a0fcca7b03f310540fcca7b03f329bc0fcca7103f3095c0fcca6503f31e0c0fcc57703f314640fcc0bd03f307f40fc40c9859a0322139ca7b04e729bc139ca7904e729cc139c16904e71b14139c26104e72984139c27307ff29ec1ffca6f07ff29e41ffc16907ff1b141ffca7307ff29841ffc6db07ff298c1ffc51b07fd09ce206827287ff10340a441ff817a07fe0ff81f8855b0ab43d543f394ea0fce2f187de838330640e0ca610383189c0e0cd0303810f9e06583e787ce0fce31e828e87cf29d41f3c5d107cf04dc16043df826e0e1e16086cc84d72994135cc9f04d71834135423b811608ea1a9c353070f116453743538d9a0d4e09b82c0869729cc1a5c2c50697032c1a5c4c7069704dc1a5ca75069717441a5ca7b06970edc1a5c7fd0583162453d42838d1e298a10ec7d1087905ce1c18156822f11d470b40cb94fa032e53d80cb826e032e36680cb8196045e2e4858881970e1c065ca6f0197174c065c21d019729cc065ca7b0197097c065c4e901970e74065ca71019705cc065ca79019704dc065c28301971164065ca7701970a8c065ca090197032c08bca63022f152408bcb13022f163c08bc48d022d0a0e1468a64819729dc065ca0901971e14065c6cd01971634065c67101971c0c065c45901970b64065c4ed01970e3c065c0550197104c065c0cb05071a742d542518856094631a87a2843b29bc10ec387043b0dc410ec137043b1b3410eca7b043b0b0410ec3530b11062e2db834a82e71b340b9c13702e71e140b9c36d14f5010e2c786fa806f29dc01bca6f006f15f401bc21d006f12ec01bc0fb006f07c401bc7c5006f010c01bc14f006f05cc01bc18b006f094401bc447006f00dc14143c9934e17b21ccc3af07331a5c1ccc3b9073309741ccc26507330b842b84387826e0e1e3c2838794ea0e1e53d83878d9a0db21b3c1690ef90cee53b833b82320cee2be86e4826f002c36640cb8b1a032e3c280cb8676032e0658137815a04da1a7c5a10df90d2e21a814e868f1ccc1a3c7f1068f1dc46dc4091895a024607d80908667370c11340558a620152149cced052733dc149c7950527370c149cdd905271e14149c45105271eac149c62505272804149417582ea0e1a12ac37104ab09543f5431594e60c561bd831580ea1012165c7250ead09fe6ec823e844f36ec11342599b8603ba02ac05509e508f63d1823d8d6a10aa0fbcd0303ef36ec0fbcced03ef11540fbccf703ef1e540fbcdc303ef03bc0fbc20303ed089e101822787be089e30687a0840736ec101ca6f04073764101c3df04071eac101c3ff0f4107ee37d814e83b31c2c0ecc62b070906fe3d18382833729940cdc595053105d635c82108197032c165413394f604ce34b81338fda0122005c00b0f3903be3ee823c8017002c537402794ea009e2748202801729ec005c00b004f0554532400b8016009e531802794ea009e53d80278f0a009e53e802782fe009e2e9802794e6009e53b80278b1a1192005c79d001729bc005ca7b00170594005ccb50017002c013c485004f327c013cc2f004f03b4013c7d5004f14fc013c7d1004f298c013cedd004f29f4013ceb3004f29ec013c0ef004f098c013ca65004f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x47e3e4811f865e047e1ad811f8266047e743811f9b76047e707811f84b2047e6e1811f9bb2047e0cc811f8f56047e291811f9bca047e6f3811f856a047a099ca7302670b14099c36502670c5c18140cd862a0ee2061c15514f502f653780bd9b9e02f603780bd985e02f660c80bd94c202f60e680bd8f7202f608680bd8ed202f633780bd8a9a02f653180bd8c4e02f653880bd83d202f60fc80bd993e02f621580bd83a202f669780bd8f2a02f63f880bd888602f629f80bd848202f619780bd996a02f63c180bd8c7a02f653d80bd86da02f606780bd88f602f668180bd9d6602f628080bd9b7602f66e180bd9bb202f613680bd847e02f63b380bd8aba02f672380bd996a02f669780bd993e02f641f80bd941202f648980bd8ce202f63c180bd88fe02f668180bd99da02f623280bd8a2602f631280bd8e1202f638380bd835602f670c80bd9dba02f671780bd817a030e11180c39c1a030e44080c390f2030e1d980c3901a226a054c0cd0153030c05440bd80da02f2067ca6f019f36ec067ce23019f033c099ca7302670d8c099ce0f02673064099c1cd026730bc099ca6102671ee4099c10d02671da4099c66f0267110c099c53f026701bc099c54d02670904099c6ad02670d6c099c55b026707a4099c26702670644099ca7b0267298c099c5010267391c099c2c50267340c099c6270267327c099c42b02673434099cdcf026729c4099c47f02673acc099cced02671134099c7c902670964099cdc3026738b4099cdd9026738fc099c66902670934099cedd02670474099c78102670b44099c1331a5d06463c1819194c6064653d819180de064631e819194c2064602381918d8a06460938191881a06461b68191815606460e5819181d606461598191826206461d5819183220a060548281818607fa067ca6f019f2984067ca63019f099c067c1e9019f29c4067ca7b019f01bc067c63d019f1404067c0cf050329ec140ca6305032984140c5010503391c140ca090503189c140cc2f05033064140c1cd05031ee4140c10d0503099c140cc9f050310ac140ce23050307a4140c7830503373c140ca7105031da4140c66f0503110c140c53f050301bc140c54d05030904140c47f0503340c140ceb3050318f4140c1d1050334bc140c79505030cbc140c7f1050333b4140c48305031894140c44d050309dc140c08b05032054140cdc5050317ac140cdd905031d9c140ce2d05031584140c6f7050319a4140c24d050332d4140cd2f05032824140ce2305031e0c140c47f0503340c140cced05031044140c625050306ac140c281053b0d6414ec243053b3b7414ec20d053b1e1c14ec647053b164c14ec06d053b0cdc14ece8d053b052c14ece0d053b151413940cf94f2033e03680bd8b2602f634a80bd941202f633880bd8f0602f624180bd8a1a02f620880bd8a2602f63a280bd829602f639d80bd817a033e2a280cf873e033e14d80cf8afa033e4d380cf9352033e3e580cf8fb6033e1d180cf819e0a76519829d8bda0a76125829d916a13f2139c51f07c9099e0aa8a7a84070f8c23541f982aa29ea0f4ca7b03d30554532411d9dba0476539811d8f1e04761ac811d8486047608e82c8823f33b41d0411d866e1e1a072c14901cb00a4072408f86b6023e12c808f8aba023e29786a0801f29c4007ca79001f0894007c00f011d01be530806f94de01be037811d94ea047653d811d84be04761ba811d8d9a047608e811f94ea047e1ba86d8823b298c08ec79d023b047408fc5df0b1101be037811f819a047e061811f8f1602a653280a98f0602a60b383f480df01bc054c39d015329c4054ca7b01531b6c054c1f901532994054c67101531e0c054c06f0153047c054c57901532984054ca7b015329bc054ca63015305a4054c6cd01532824054c20301531654054c1ff01531464054c0a903d315dc0f4c25d03d305840f4c82303d302ac0f442038d9a10420fcc15514f502a61f180a9878a02a605481e980ee180a0cfc6cd033f1e0c0cfc671033f12ac0b7c7070e05047e53c828e82231e8c088ccb50801032615e8a62816729ec059c0c301670334059c28d01672994059c78301670a841fa406f94f601be03780b3819a02ce06180b382aa02ce53280b38f0602ce15083f480df29ec037c6cd00df29cc037c06f016729d4059c2cd016729bc059c17f0167099c059ca630167177c059c79d0b1101be530806f94e601be53d806f82de01be265806f83d201be539806f819201be0b7806f851a01be53d806f9c4601be759806f993e01be530806f9b7601be60c806f996a01be123806f833e01be1db806f878601be1e2806f86ce01be059806f985a01be723806f983201be0e6806f993e01be0b6806f8ed201be530806f94e601be162806f85d601be0cb806f899601be08f806f853a01be743806f86c601be532806f8f0601be707806f89a601be76e806f80de044667681119a5e04463d681118d5a04461ad81118ab6044629781118f02044633481119c7e0446716811184b2044616581118706044605781118d9a0446312811083d3298c0f4c367041104460be8110833f132c104416f94e605be064816f86c605be162816f9c4605be146816f94ca05be3c1816f8ce205be759816f94f605be60c816f839a05be64f816f82da05be3b4816f94c2) (ReplayFast.packedGroup 6 0x7de53981f79b7607de10081f799da07de26781f78f5a07de35681f786b607de53781f794f607de12e81f784ca07de53081f78b1a07de47d81f7813a07de2e881f7820e07de75981f79dba07de6e781f794e207de3c281f79c4607de36681f7814207de08d81f7877607de07d81f78ab607de24d81f78a5e07de2aa81f783ee084e12382138f16327a105c6790d6d080e53082038ba2080e53d82038d9a0e3207cc6c101f3174c07cc69101f107f653d81fd82aa29920f4ce8903d30e4c0f4c69f03d304b40f441f999da05ca037ca7d00df07f4037ca7700df3acc037ca7b00df07e4037c05300df383c037ca7300df305c037c1cd00df110c037ccb500df32f4037c0ad00df1da4037c53f00df2984037c5d100df34bc037c6cd00df3b74037c20300df13bc037ca6f00df0a34037c6c500df327c037c24700df05a4037c58900df1b6c037c1cb00df298c037cc2f00df36ec037c04500df08f4037c20100df065c037c7ad00df1ab4037c35b00df01bc105ca6304170e5c105c25704171b8c105c213060901be723806f841601be3ca806f84b201be0378223881a088e112882284171b34105c2c50417132c105c70b0415084e10787ee84072984101c5d104071b34101c0b114f507fe12b81ff898e07fe19a838083fb07e40feca7b03fb014c0feca7303fb084c0fec2c503fb29840fec5d103fb1b340fec1fd03ff13bc0ffc04903ff208c0ffc58903ff1b6c0ffc02b03ff00b419541e783ce298a0fec6cd03fb29ec0feca6103fb174405841f994f607e60aa8a6481531834054c6f50151074671181d083d31d2c0c841d18a4a07460d28e2c834f388c0d3c55f034f156c0d3ce2d034f0d8c0d3ce0d04b1069636f81a5846a1d9a0d0c32f0343030c0d0c35b07ad036e31a80ae808329f4020ca7500830b64020ca6300830a0c020c1ed00830234020c38f00831b64020c04101b7142406dc36101b7036c0d0c1f503430f341e0412d9b7604b6537812d9b9e04b6538812c83230cf40c8c4ef0c8d05c674b81719c4605c670b81718a4a05c671481718cd205c634f8171859205c62de817186b205c675281719d4e05c671d8171933e05c6213868482b7388c0adce1702b714943b741339c4604ce71681338abe04ce29781339c1a04ce1f08a72816b298c05ac2ef016b00ec0b840a18f06028605080b5816a0ef2049ca770127112c049c22f0125047e6ec811f8f560722077cdc502b502966e280a59bb2148a011cced074100860118021804209d204fc09f014b028413b401b814a006e05a82768033006400dc01b04e9033e0238a7c818736ec12c406f9d0e01be711806f86c61f02028c82100a30974537404780a2011e023806f8f3a01be53d806f80de030e31e80c394c2030e0b080c382d2030e2c480c38bbe030e16d8a6e815b20ac0b640a98c9a02da028c04700a329ec36d404794c2011e054804794ea011e0288047808e0a0a054ca6101530144054c777015301bc054c05101532984054c047015302b4054c0a901872994061ca63018729ec061c7b7018729bc05eca73017b0b1405ec671017b069405ec1a7017b18f405ec169017b0adc05ec367017b0dec05ec555017b15d405ec62b017b083c05ec309017b166c18040a9815202f653c80bd80de02f602880bd8c7a02f60d080bd815a02f653280bd8ce202f63c180bd94e202f620880bd8a2602f62bc80bd8b2a02f6255870a815302b4054ca6f015301bc054ca65015329ec054c3b701530144054c1a70153059c054c7830153123c054c0a9017b15dc05ec1ff0a3102b603780ad80a202b60d280ad834e02b60568a6e81673064059ca61016732d418840ad94f602b60b4820280a32984028c06f00a3298c028c0b300a329bc028ca7500a302b4028ca7b00a301442cb40b394de02ce53d80b3817a02ce60c80b3839a02ce61780b394c202ce3dc80b3821a02ce3b480b38cde02ce22180b38a7e02ce03780b38a9a02ce12080b388fe02ce68180b394c602ce31380b39d6602ce24080b384ae02ce0b480b3873a02ce14680b38d8a02ce34b80b385ee02ce70780b3993e02ce74380b39c8e02ce67680b3885602ce05780b3889a02ce3e480b3865e02ce1ad80b38b4a02ce69780b3811602ce6e280b381de02ce06180b3851a02ce53d80b38166033e1db81fc818729e4061ce9701870f1c061cedd01870664061c7ab018736ec23440bd94de02f605e80c3819e030e0f480c39b9e030e53880c39832030e0e680c3985e030e53080c38f72030e08680c38ed2030e33780c38886030e29f80c380de030e2a680c38482030e23f80c39a06030e53180c38c4e030e75980c394f6030e061811f993e047e215811f9a1a047e08f813394c204ce05e813394e604ce53d813382d204ce067813383d204ce3c1813380de04ce31e8133808e04ce362813386da04ce1308133839604ce2298133876e04ce539813386f604ce5318133898e04ce099819180560646016819180520646069819186ba06460d481918646064618681918736064607e81918e2e064617e81918262064625381918202100a099c16902671034099c62d0291047e53c811f9d2e047e65a811f9dba047e1e3811f993e047e530811f94e6047e1bd811f9c1e047e531811f8c4e047e617811f9832047e280811f9c8e047e676811f889a)) (q (ReplayFast.packedGroup 6 0x1be0b8806f8f5601be04f806f884a01be2dc81a080131334004400f94c2003e3c2800f94f6003e007806f94c601be2e1806f8d9a01be0aa806f94ca01be0b3806f88261e7201ccedd007329cc01cce0f00730d8c01cc1f90341003e007803994c200e601c806f94de01be53a806f94f601be53e806f89d201be1db806f85b201be263806f8ffa01be1c7806f82fe01be0aa806f84be01be539806f94ca01be2c6806f82b201be53b806f84b6092201cc6cd0073298401cc00f007329d401cca7d00730b6401cca6f007329ec01cc4e90073116401cc25f00731e1401cc17f007329cc01cc58d00730e3c01cc21f0073031401cc0bf00730f8c01cc63f00730df401cc5d7007329e401cc03900df01bc04ec00f013b29d404eca7d013b174c537406f94ee01be338806f941201be381806f8aee01be18385aa80730864532400f8236003e366800f94fa003e037800f94f6003e007803983b200e67598039945e00e651980398ef200e653c8039898e00e676e8039820e00e674c803994c200e62e88039982e00e60e680398f0a00e669780399c4600e653780398d8a00e61478039858200e60b4803982aa00e614a8039993e00e66768039891600e60e7803982da00e60c4803981f600e66e7803999ee00e62678039845a00e63d68039813a00e653980399c1e00e61b18039866e00e62068039838a00e6082803994ee00e67438039863200e62178039823200e61978039818600e639a80399b7600e63ce803986b600e67168039852600e665a80398ab600e60ad8039833e00e600180398072391a08dca63023729ec36d409d94c202763c2809d91f602762c6809d813a046e24f811b838a046a0ecc6cd03b329840ecca7b03b317441c641cf94f2073e1db81cf88a6073e37f81cf808a073e1cb81fe820f29ec083c15514c902b63e5841a80df29f4037c06f015b29c4056ca61015b34bc056ccb5015b07f4056c203015b07dc056ca77015b088c056c2c5015b0d8c056cd2f015b01bc056ccb5015b07f4056c203015b07dc056ca77015b0f1c056ce87015b2984056c5d1015b13bc056ceb3015b3b74056cc17015b0734056c443015b32f4056c0ad020f1da4083cdcf020f29c4083c785020f29ec083ce23020f11fc083c6cd020f29bc083c107039f29840e7c5d1039f0f7c0e7c1f7039f29dc0e7c593039f29bc0e7c6cd039f0b140e7ca2f039f28cc0e7ca71039f1e140e7c8e1039f23640e7c8e5039f234c0e7c371039f0bb40e7c0df039f092c0e7c1cf03b301ec0ecc58d03b316040ecc38503b303ec0ecc2fb03b316b410341cf94ee073e33881cf94c2073e3c2850a820f391c083c107039f01ec0e7c58d039f161c0e7ce0f039f36ec0e7cced039f33dc0e7c4cf039f1eb40e7c19f039f082c0e7c1cf03b33a5c0ecc3b703b3076416041078d9a041e23f8107858a041e1b1810794ee041e1e381078ce2041e74381079dba041e60b8107839a041e22181078ed2041e6e7810794e2041e53081078f0a041e69781079c46041e13c81079b76041e24581079d2e041e083822f9c1e08be676822f892a08be22a822f99ee08be13b81ce844729cc111c58d04472984111c785044723ec111c57904270cb4109c09d0c71082e00c820b8762082e380820b803e082e312820b81f61b720cfce87033f0d8c0cfce23033f383c0cfc1cd033f110c0cfccbd033f02b40cfc769033f14fc0cfcdbb033f08040cfc6ad033f0d6c0cfc55b033f14bc0cfcdcf033f3acc0cfca71033f29ec0cfcd03033f1e540cfc0c3033f370c0cfce2d033f37640cfce3f033f19a40cfc155033f1b6c0cfc23f0239041e53b81078b26041e36681078ce2041e53081078ba2041e3c2810791f6041e2bd81079412041e2bc8107820e067e04e819f8e06067e0a5819f8b56067e28b819f8d3a067a103c14b040f165435141f789de07de60b81f7839a07de65e81f7815a07de53081f794f607de1d781f783ee081e53d8207875e081e530820789de081e7598207945e081e5198207982e081e0e682078ed2081e6e7820794e2081e711820786c6081e16282078dae081e36782078d9a081e3e382078cde081e3d68207840e082e338820b94de082e2e9820b8d2e082e723820b868e082e3b8820b8aa2082e24c820b9c1e082e061820b86b6082e716820b8ab6082e71f820b8cd2082e126820b823a082e6dd820b8526082e1058450840f305c103c1cd040f1da4103c4ef040f29ec103c2c5040f1b3c103c66f040f1eb4103c7c7040f340c103c337040f3a5c103c3af040f1b5c103c4a9040f0d8c103ceb3040f3b74103ca61040f388c103ce89040f081c109c5d314dd081e7238207840e084e03d82138b1a084e2c382139c1e084e53782138d2e084e17e82138ee2084e19f821385860682103ce89040f11fc103ca7b040f0ebc103c2c5040f1b34103c4a9040f3acc103cc17040f0734103c769040f373c103ca71040f2984103c5d1040f1e14103ca6f040f36ec103c1c5040f1a5c103c565040f0b1c103c265040f0974103c04f040f0524103cced040f1154103c50b040f00a4103ccf7040f197c103c739040f0a7c103c2070427041c35941f794e607de53781f78ba607de34b81f79c8e07de24c81f79d1207de70681f7982e07de0e681f7888607de65e81f7815a07de3b481f78a7e) (ReplayFast.packedGroup 6 0x276366809d80de027653d809d94de027653e809d801e0276531809d8a02027653a809d875e02763c1809d885a02760b7809d80da0276538809d94660276517809d964e0276051809d85520276196809d8a1a0276289809d829602762ca809d808e027639d809d88de0276255809d8496027604e844e817f29cc05fc2c5017f0dec05fc21b017f031405fc315017f0c0c05fc30f017f1374411409d85da02764d683a2803301bc00cca6f003329ec00cc441003329f400cc3af0033003c00cc09d003336ec00ccd2f003330bc00cc7c3003329ec00cca6f003329f400cc00f0033298c00cc5010033056c00cccb5003332f400cc10d003301bc00ccced003333dc00cc7950033370c00cce890033134c00cc769003319bc00cc7ad00331ab400cce4700333b7400cce23003310b400ccdcf00331ccc00ccdd9003309b400cc1a7003314bc00cc019017f028405fc6cd017f391c05fca79017f1e0c05fce23017f03ec05fc4a9017f120c05fce0d017f09dc05fc259017f1eac05fce2d017f3acc0b84019817e00666978019985e00663e1801994f60066537801994fa0066007801994c600662808019996a006665e8019821a0066037801999da006667b80198f2a00666dd80198ed2006633780198f5a006626980198d5a00661d78019885a00666e780198e6600666e1801984da00660d380199bb2006674480199c8e006676e80199c46006624d80198032034653e80d194f6034653780d180de034607b800e817f031400c409d94e60276162809d86f6027610d809d8dae0276254809d83d6027618a809d804a027602782b68033383400cc259003338b400cceb3003101be53d806f94de01be53e806f801e01be05f806f80de02760b4809d888202761d7809d94e60276162809d86f6027610d809d813a034618180d1880a034612e80d18aea034618480d181a2036634180d981b204e2037ca7d00df056c037ca7b00df29bc037c00f00df298c037c50100df29d4037c0bf00df1ddc037ca7100df3acc037cdbb00df373c037cd2f00df30bc037c7c300df05a4037cced00df0624037ccb500df32f4037c10d00df133c037c7ad00df1ccc037c4d300df1ab4037ccf700df13bc037c6cd00df1a1c037c47f00df391c037c62700df3a5c037ca7900df1e0c037cedd00df03e4037c16f00df0284037cc1900df3a24037c31100df01bc07ac44101eb0ebc07ac78301eb0dec07ac1c501eb12a407ac09d01eb076c07ac25d01eb01e42f3406f9c1a01be1ad806f817601be07d806f890601be13b806f8f4e01be099806f8f5601be6ec806f9b8601be0378724817729f405dca7b0177003c05dc501017729d405dc1690177056c05dc2f5017703d405dc6cd01771e0c05dc001017706d405dc0bb023f144c08fc70f023f1c2c08fc5170d9103d60b08148817f29f405fc4ef017f29ec05fca6f017f003c05fca63017f140405fce47017f30bc05fc7c3017f36ec05fc4d3017f3a5c05fca79017f056c05fc783017f3b7405fcd2f017f388c05fc6cd017f32d405fccbd017f043405fc769017f19bc05fc7ad017f1ab405fc0f5017f003c05fca6f017f134c05fcdbb017f34bc05fcc2f017f1f0c05fca7b017f29f405fca63017f140405fca75017f056c05fccb5017f32f405fc10d017f1da405fc66f017f1eb405fc6ad017f13bc05fc6cd017f1a1c05fc1cf017f340c05fce47017f189c05fce97017f29e405fcedd017f014c05fc0f9017f373c05fcc19017f1ccc05fc311017f094405fc795017f370c05fc26d017f02fc08fce0d023f030c08fc16f023f3a2408fcced023f089c08fceb3026503d653980f59c1e03d61b180f5858a03d61bd80f5838a03d61ad80f599da03d62ad80f5880a03d667b80f580f603d63ca80f58a1603d623e80f59b8603d612c80f58e7203d671680f584ee03d671f80f58cd203d612680f59d6603d60ec80f581ea047e6e7811f823e0d620b7c67102dd02fe0ad80bf94f602fe02980bf9b9e02fe53780bf839e02fe53e80bf801e02fe28080bf94ea02fe27780bf9c8e02fe1d780bf9d2e02fe53c80bf9dba02fe69780bf838a02fe25480bf82de02fe2b280bf9d1202fe36680bf8f0602fe67680bf814202fe0ed80bf8a2602fe11380bf8cbe02fe03c80bf8e7202fe16180bf9d6602fa0b7c6cd02df1a1c0b7c78302df28240b7c06d02df164c0b7c69502df025c0b7c59f02df16140b7c16f0a2d07de2bf8a7483e7298c0f9c62703e730bc0f9c311018103de25480f7843603de1bd80f7858a03de53180f7888203de1d780f78aca03de0f580f7809e03de1dc80f780ea03de1b480f787a203de07f80f7807603de18580f683b30ebc0ecc05303b3095c0ecca7303b314dc0ecc82303b30b1418a41cf94f6073e53e81cf82b6073e0b981cf94c6073e00781cf94e2073e10b81cf80a6073e11881cf94e6073e16281cf862a208a06dc161052901be03780db99da036a0b9c6cd02e5067e127808a82e71e7432e415b94f6056e0aa8a64823729f408dc2c5023705a408dc36702371d3408dc25d0ae1041e1cd81f2818b29f4062c2c506c902fe71180bf902a02fe36f80bf83a202fe71680bf8cd202fe2af83d4813b15543a0406f99da05ca00cca79003314bc00cc06f003305c400cc0190f5501be74b806f94f201be711806f8a5e))) (q (q (ReplayFast.packedGroup 6 0xe277800382de000e33880039d0e000e007800382e6000e53180039a5e000e61780038f86000e65a8003997a000e08680038ed2000e33780038f5a000e3668003810a000e723800388fe000e68180038f06000e76e80039c46000e6768003865a000e05080038b16000e0ed800399ee000e60c800384ee000e03c80038f2a000e0f980038aae000e00180198fe2006604580199d66006640a80ee8013003c004ca7b001329f4004ca6f0013001c004c019001329ec004c00f0013001c004ca7d0013056c004c1730013298c004ca6f001333b4004c069001334bc004cc2f00131f0c004c4ef001332d4004ccbd00130434004c769001319bc004c7ad0013189c004c6cd001313a4004ca7500131a1c004c0850013391c004c47f0013340c004c3b70013114c004cedd0013388c004c053001303e4004cc1900130c44004c25100131e54004c32f00130024018ce0d00630d6c018c0c3006338b4018c55f006300c401cc16f0073185c01cc0a1007307cc01cc6850073022c01cce3f0073371401cc5eb0073385c01cce29007338ec01cceb3024900c671180319a5e00c653d803194fa00c60ad803182e600c661780318f8600c62778031996a00c665e8031821a00c63b480318cde00c63d68031810a00c6007803194c600c63138031800e00c6537803180d200c6366803189d200c653a80318d0e00c607c8031983200c6188803184a200c63ca8031865e00c600480319c1a00c61ad803180a600c606180319c5a00c62af80319b9e00c63f880319c8e00c623f80319a0600c676e80319d1200c6297803199da00c60f98031811600c66e280318bd600c60e880319c2e00c633480319c5200c675981e8803329cc00cc315003310344114017856e00fa004ca7b0013001c004ca7d0013056c004c1730013298c004c06900131b34004c4ef001313a4004ca7500131a1c004c0f900131104004c00f001305a4004c3b70013131c004c78300131034004c37b0013049c004c21b00130714004c4a900130cc4004c1db001301e4004c01700132824004c16f00131dcc004c59b001316ec004c881001321cc004401787ba005e1798017809e005e01880e4801304a40f74007800e002600c800994de0026007800994f6002636680098f3a00260048017800e005e36d8a7a801318dc004c5df0b11001e00c800794f2001e00b800794ee001e1e3800782b6001e33880079d0e001e007800794de001e26980079d2e001e3c1800794fa001e697800794f6001e711800794c6001e61780078a02001e0b480078f86001e723800780de001e265800783da001e7598007817e001e5398007858a001e1bd800786ce001e08d80078c56001e67680078ae2001e24980078a22001e3668007993e001e0c4800784ba001e0338007841e001e05e8007894e001e25180078b36001e217800781da001e2bb80078602001e00480078942001e267800799ee001e21f80078326001e0748007816e001e3d680078cfe001e0e18007800e00e601c80c58272031606b873e817f29ec05fca6f017f29f405fc00f017f298c05fc501017f29d405fc15b017f29e405fc017017f29dc05fc06d017f01bc05fc671017f1e0c05fc6cd00e7144c039c38b00e71c2c039c595095501be53d806f94de01be53e806f801e01be531806f8a0201be723806f985e01be3e1806f94f201be00b806f94ee01be1e3806f9d0e01be269806f9d2e01be76e806f9a5e01be711806f996a01be65e806f821a01be3b4806f8cde01be3d6806f80de01ce53980739c1e01ce1b180739d6601ce0d080738f2a01ce6768cf680df34bc037cc2f00df1f0c037ca7b00df29bc037ca7d00df003c037ca6300df1404037c15b00df32d4037ccbd00df0434037c76900df110c037cd0300df11fc037c54100df391c037c01900df29e4037c01700df29dc037c3c700df3a1c037ce9700df3b74037c05300df2824037cdcf00df36ec037ceb300df1b34037c47f00df33b4037c61300df0284037ccf700dd00660ad801994fa006653d801982e600665318019803201ce046807383da01ce53e8073899601ce007807394de01ce53d807382d201ce274807394ea01ce277807382b601ce00b807394ee01ce338807394f201ce3c180738d9a01ce2c9807382de01ce343807394e601ce162807383aa01ce04e8073800201ce34a8073829601ce27180738e1601ce21780738a1601ce07d8072813b29f404ec555013b052404ec605013b04d404ec0fb013b06f404ec73d085d006661780198f86006653e801994f6006627480199c8e006653a801989de006653c8019802e006653b8019878e00660ad80199d0e006626980199d2e006676e80199a5e0066711801982de006653980199c1e006665a801986c6006665e8019821a00663b480198cde00663d6801999da006667b80198f2a006675981a0802f006400bc017013b29bc04eca7b013b29f404ec3af013b056c04ec783013b1b3404ec79d013b0db40fb406f84ee1eba00cc017003329ec00cca7d0033056c0b9401794f6005e53e80178032005e1d7801780de005e0b48017813a005e00c801780de005e53d801794de005e53e8017802e0e6204ec0db0ae10066037801994f60066537801994fa00660078019875e006605f801982b6006653c8019803202762c9809d8ce2) (ReplayFast.packedGroup 6 0xb14007ca7b001f000c007c007001f131c007c15b001f1e0c007c00f002f298c00bc1ed002f023400bc1d5002f29bc00bc40d002f071400bc169002f1b3404e4009800e0026001800994f6002653e800982b60026004801794de005e00c8017802e00c616f803185c2208a00bca7b002f005c018ca7700632824018c671006329f4018c3b70063114c018c783006309ec018c27d00631454018c2b700630554018c51300630464018c16700632084018c0dd0063048c018c01101e1005e53e801782d2005e00b80318d8a0a5200cc053003329c400cc783003313bc00cc4e90033012c00cca7500331fdc00cc7f90033177400cc6390033059c26f4009801e002653d800994de00260b48009800e0026001800980320026020800994fa00261db800982b600263c180098d9a0026004803194fa00c60188016801329dc004c6710013002401cc6c50529002600481f4802f29f400bc3b7002f09ec00bc27d002f005c0fa403182c20a5200cca63003329bc00cc0030033023400cca7d0033001c00cc4c70033056c00cc78300330064018c487006311c4018c13b006302ec018c67103b500660ad801994fa006653d801989d2006653a801989de006636680198d0e0066007801982d200660018019811a00660038019876e006626380198f06006600c80318d9a00c63c1803181f600c62398031827600c639e803183b600c60d680318cca00c603d80318b0a00c60b08031829600c61e685f88033016c00cc0bb0033155400cc67100130004039400394f6000e53e8003800e000e1db800382b6000e3c18003801e000e69780039c46000e681800388fe000e366800380060026537800989a60026004801994de00660018019801e006653d80198f3a006636d80198c6e00662ef83868013298c004cc2f00130064004c031001329ec004ca7d001305a4004c00900731b1414a4009800e00260018009866e00267068009801e0026537800989a600266978009985e00263e1800982b6002653d800994fa002653180098a02002653a8009996a002665e8009821a00263b480098cde00263d680099b760026356800986b6002602980099b9e0026399800994e200261db80098146002672380098c4e0026366800988fe002668180098f06002676e80099c460026245800981f60026676800981420026241800999ee002613b80098f2a00266e18009834e00266ec80098f5600260e880099c2e002633480099c52002612680099d66002636280098f1600260b580098772002664f800982be00263e88009801200e61ac8039848600e610680398c8e00e674580399d1a00e6744803982de00e60368039865a00e62c98039964e00e660c8039829600e60d5803988de09ca018ce87006329dc018cd2f006330bc018c7c30063056c018ca7b006329bc018ca7d0063003c018ca6300631404018ccb5006332f4018c10d00631da4018c66f00631eb4018ce470063189c018c0530063373c018ca710063134c018c6cd006311fc018cd0300631e0c018cedd0063388c018cced00630284018c32d0063162c018ccf700633064018c27700631e54018c1f30063155c018c7f10063022c018c81500633714018c0a500630744018c1a5006319a4018ce2d00631a7c018c55f006314bc018ceb300631e1c018c15500630d64018cc9f006306ac21040198a0200660b4801980d200663e1801994e6006670780199c8e00661b18019858a006620680198c3e006619b8019838a006609380198916006653b80199d0e00666768019996a006607d80198372006665e80198b36006621780198232006600c80318cde00c60868031841600c639e80319b9e00c63d68031863200c62ab803180f200c6061803186b600c605b80319c5a00c62ad80319c7e00c629780318cd200c67598031823a00c60aa8031814a00c664f821c8013388c004c421001338ec004c34500130d0c004c10f0259000e53d800394fa000e001800985be0026170882280070024001ce87000729f4001ca7b000713a4001ce470007000c018ca7300630d8c018ce23006334bc018c15b006305cc018cc2f00631f0c018c4ef006332d4018ccbd00630434018c769006319bc018c7ad0063003c018c783006329bc018c6cd006333b4018ccf700631e54018ce0f0063001c018ca63006305a4018c40d00630064018c0c3006338b4018ce3f006319a4018c69f0063373c018c08500630cbc018c35b0063156c018c52f006329dc018c069006329d4018c47f0063340c018cedd00633acc018c78700630d64018c1c900630294018c08b006307cc018cc1900631744018c4f1006319b4018c79f006336ec018c45100631c441494019844a00660b0814880070024001ca77000734bc001ca7b000729f4001c15b000705cc001cc2f00071f0c001c4ef000732d4001ccbd00070434001c769000719bc001c7ad00071b34001c4e9000729d4001c0850007391c001c47f0007340c001c00700071e0c001cedd0007003c001c053000705bc001cdcf00073a64001c0030033383400ccced00330cb400cc0a10033162c00cccf70033306400cc27700331e5400cc1f30033155c00cc0c30033022c00cc35b0033371400cc5eb00333acc20c400382b6000e53d800380a6000e6e780038012000e53b800394fa000e274800394ea)) (q (ReplayFast.packedGroup 6 0x26e011809b80da026e2c9809b94c6026e1f9809b8296026e000809b94e6026e0ea8822812f340c04bc795012f370c04bc259012f021404bce17012f190c04bce87012f139c04bc951012f166c17c40859b9e0216538808599da089a036c3f300db29d4036c5dd00db16fc034c855012d00c653a803194fa00c6005803189d600c6277816e804729d4011c003004729f4011c00b004713ac011c4ef00471a1c011c67100471e0c011ca7100471f94011c913004729bc011c0230063000c018ca75006329c405d402394e6008e1bd80239446008e2c9802384a6008e3a28023831a008e0d180238376008e2d380238b3e008e03d80239136008e3cf8023858a008e1a080238282008e202802385fa008e180802381f6008e0f88023885e008e22f802383c20f22005c0230017002c018c63d051d002e538800b94ea002e001800b94fa002e537800b8046002e0aa800b993e002e0ce800b82ca002e697800b82d2002e362800b9d66002e3c1800b8fca002e489800b9b9e002e76e800b9b76002e3df800b9c8e002e1b6800b810a002e313800b8062002e005806994ea01a65388069806201a60018069922601a641f8069876601a647d8069819e01b2005ca730017383c005c26100170334005ce870017002c034c4d700d313e4034c09d00d325dc034c97900d3340c034ccb500d30f2c034c47f00d301a404dccbd013730bc04dcc190137043404dc42b01371da404dc1970137016c04dc79501371ab404dcdc30137096404dc35b0137376404dc23f0137385c04dce2f013718c404dc561013719a404dc23901371a7c04dc78701370d6404dc3d3013733b404cc327013318340d5400b8016011a018ca7d00630554018c16700630edc018c4530063098c018c82100630264018c783006319c4018c01100632824018409994e602662c980998e8a02660af80998c3a208a042ca75010b298c36d402382aa008a039ca6300e71774079406d8b2601b6538806d8fca01b653a806d922601b605d806d8d9601b615c806d83be01b626b806d828a01b651980be80471b34011ca6f004701cc011c1690047189c011cc9f00470674011c06d00473064011c16d00471da4011c009004729c4011ca7500473acc011c00300471f94011c9130047373c011cedd004729f4011cdbb00471efc011ce4700470214011cc2f004710ac011c197004702f4011c09b00470264011c5e500471fe4011c6730047135c011c145004726bc011ccb500471b14011c023018b29d4062c003018b29c4062c913018b02f4062c7e5018b0024062c673018b26bc062c7f9018b135c062c5e5018b1a4c062c46f018b0264062c09b018b01cc062c671018b1e0c062ca6f018b0274062ca73018b077c062c6f1018b28bc062c143018b129428940239a06008e02d80238382008e23f80238d5a008e39980239b86008e6ec802384da008e05f802394e6008e707802384c2008e12c8023819a008e1fe80239c2e008e2a580238f56008e01080238036008e2ac8022817f19c405fc783017f29d405fc1df017f1bc405fca2f017f050c05fc5ed0a2502f603680bd810a02f603980bd983202f600480bd9d2e02f653880bd94ea02f600180bd8fca02f648980bd9dba02f653e80bd878e02f605f80bd94de02f60b480bd94e202f653a80bd8ce202f600180bd8fca02f648980bd94fa02f613180bd8fee02f634b80bd944602f62c980bd817602f634a80bd8e8a02f612980bd94e602f60af80bd837602f62d380bd86f602f61f180bd80f602f644d80bd8aee02f616280bd868202f205fc4d7017f32d405fc0c5017f29c405fca75017f1e0c05fc003017f29bc05fc09d017f29cc05fc579017f164c05f40c58b26031606280d194e603466dd80d194de03463df80d1993e03460b680d18c4e034661780d1885603460ce80d18ed203460cb80d180b6034635680d19c1e03461ad80d18d8a03460b480d19d66034672380d184c2034606680d19d0e034606880d782ca34ba068ce0f01a3373c068cdbb01a3327c068c19d01a305b4068c76901a3065c068c05b01a31ccc068cd0301a329c4068c79501a30a2c068cdc301a309fc0cc40c58af202fe365814a817b0c0405ec2fd017b07c405ec0fb0ba902ee2c9856e813b05a404eca7d013b1b1404ec261013b0d9c04ec1d5013b1b3c04ec62b013b0adc04ec167013b04bc2bb408594ea1b6a039c00300e729c4039c00900e729d4039ca6300e71774314406f8a6a0422036c00900d329d4034c5d100d329c4034c67100d31e0c034c00300d31f94034c91300d3172c034c6cd00d3164c034c74500d30064034c4d700d313e4034c14500d3094c034c9af00d30ecc034c14300d317f4034c8ff0e55019e2a380678c6618ba02dcd0300b711fc3b2404b896a071a020ce89008329dc020cedd008329f4020ce19008338bc020ce3f008319a4020c69f00830644020ce8b00830d64020c2ff00830cdc706400394f6000e0b28002807f174401fc58f007f1d1400c40398d9a0562018c0dd0225006634986a2802f1104537400f985e003e65a87d08013032c0674007898e29f2001ca7b000729f4001c0070007000c004c009001f29cc007c2c5001f003c00bc27d002f29bc00bc40d1045003e007801794fa005e53d801782b605ca007ca7d001f0024007ca73001f) (ReplayFast.packedGroup 6 0x1cc005c17300170f9c0234009851a0026005800980120046532801194ea0046018801182ce0046031801194ca004601a801180060046366801194fa0046537801180a600465398011820600461bd80118f060046022801182d200461db801184ae004622d801182c2004636d8011904600461b6801184c20046055801180ea004618a8011839600460088037860e00de0f2803785ae00de304803789ca00de2708037816200de0948037867200de0758037826200de0c28037831e00de33f8037846e20a2008ca2300232994008c67100231e0c008c0dd0023004401bc98f006f25ac01bc121006f16dc1a7403594fa00d6537803594ca00d6029803594e600d6081803583aa208a018c28d0063002c018ca650063014c018c003006329d4018ca630063245c018ca7d006301cc018c17300630d2c0234009851a0022008c091096d002664f8009833a00265378009801600260b2800994ea002636d80098f9a00263b4800994ca002665a8009985e00263e880098f060026366800986da00260e580098b260026008800982d20026029800994e6002653e800982c2002613080099a5e00260b38009808a0026313800986f6002670780099d2e0026240800984ae002676e8009878e00266dd80098f7e002672380099d660026004803189de00c62198031832a00c60db80318d8200c630480318d2a00c660c8031800200c6128803181d600c64118031832e00c607e803183aa00c618a80318f5a00c605b80319a0600c63ca80319d0e00c63568031901200c66e1803184b200c61ad806c80133acc004cc9f00130674004ca6f0013002c004c165001329d4004c6db00131f34004c76900132994004ccb5001330bc004c7d100131e0c004c6cd00130db4004c593001311fc004c011001305a4004c053001329cc004c003001329f4004c16100130984004cd2f0013059c004c6270013383c004c67100133a5c004cedd00130f1c004cdbb00131efc004ce4700130334004ce870013008c004cd03001319bc004c7ad00131ab4004c35b001300c4004cdbb001329bc004c7bf00130594004cd2f0013327c004c19d0013002c004ca7500131b6c004c7cd00131da4004c003001329f4004ca6500131e0c004c6710013014c004c01100130584004c6cd00130db4004c023001319bc004c7ad00131ab4004c169001329cc004c26100130334004ce870013002401aceb3006b1e6401ac79f006b32d401ac593006b059c01ace0f006b3a5c01ac257006b116c01acedd006b0f1c01ace47006b2c9c01aca2f006b00dc01ace0f006b36ec01aca6f006b1efc01ac165006b34bc01acc9f006b067401ac7cd006b1da401aca65006b19c401ac161006b008c01ac66f006b1eb401ac6ad006b0d6c01ac169006b29cc01ac261006b033401ace87006b3acc01accb5006b30bc01ac7d1006b059c01ac37b006b3a5c01ac481006b095c01ac3c7006b391c01ac3b5006b0f0c01ac431006b0f8c01ac609006b00fc01ac15f006b29bc01ac37b006b29d401ac221006b00d4038c1cb00e30114038c29700e302240694035850e00d61448035806a01c60f880718366147201fcdd1007f1ccc01fc7a7007f066401fc611007f1e5401fc319007f1e8c01fc071016d00de4108037887600de259803781ba00de0ba8037806e00fe537803f841e10da01bc2a7006f025c01bca6f006f002c01bc257006f299401bc45b006f208401bcdbb006f1efc01bcc9f006f067401bc769006f19bc01bc7ad006f1ab401bcd03006f3a1c01bcc2f006f1f4401bc593006f11fc01bc053006f29cc01bca75006f29f401bc261006f0dec01bce0f006f19c401bc783006f120401bcedd006f0f1c01bce47006f057c01bcced006f33dc01bc795006f370c01bc08f006f1eac01bc469006f022c01bc1f3006f1e8401bcc19006f331c01bc03f006f125401bc0370335025e676809799ee025e3ca80978c22023a018c1b700631b04018c6870063178c018c69500633064018c2530063163c018c25100631e54018cdc300630964018c199006309bc018c18d00631664018c031047501b623483da806333b40f9402382d2008e539802384c2008e1b380238e16008e315842e802329d4008ca630db5002e005801182aa2992005c6cd0017000c005ca75001729f4005c00b002313ac008c4ef002329c4008c7e5002329bc008c6870023008c008c011006300c4036ca7300db0dec036c59300db05cc036ca6300db05a4036c06d012f0fcc04bc507012f052c04bc1f1012f000404bc09b012f022404b409b82c2052204bca73012f01d404bc53b012f0b5404bc47305f501b60c680b0806329d4018ca7d0063002c018c4eb006313bc0b7402394ea008e001802394fa008e005802389d6008e27780238d0e008e697802394e2008e75980238ce2008e3f280239226008e76e8023878e008e6dd802394de008e3df80239c8e008e74b8023804600c61f980318b1e00c6018806d94e601b6707806d86f601b6036809794c6025e61780978c4e025e3e180978b26025e65a809784a6025e0a580978a0e025e65e80978d4e025e2d68097821a025e60c80978ed2025e188809784a2025e0cb80978f5a025e356809786b6025e04b809b8062026e001809b94ea026e53e809b8016026e275809b94e2026e277809b8d0e)))) (q (q (q (ReplayFast.packedGroup 6 0xce0b3803380c200ce05c8372805f29bc017c009005f140453e40238012008e001802389ea008e01780238066008e53e8023804600d601a80378aa629c201ac629006b177c01ac63714dd00ce537803394fa00ce2808008806329cc018ca090063298c018c79d0063000c018c5a90063247c018c62900630324018c37f0063033c018c5f1006317d4018c5f700630a8c018c06b00630b3c056402f801200be537802f94fa00be36d802f8a02298a011c353008d007e508837880231a1c04a400994f6002653e800982aa0022005cdcf001729c4005cdbb0017026453740098022002636680099a06002664f8009833a002653280098f060026004800b94f2002e1db800b94de002e005801f82d2007e313801f88a6007e74c801f9b76007e3df801f9c8e007e53a801f82ce007e0b2801f82c2007e36d801f86da007e697801f985e007e0e5801f996a007e076801f8ed2007e337801f8f5a007e356801f8046007e12b801f80a6007e539801f9c1e007e1bd801f8206007e130801f86b6007e411801f8156007e18a801f80ea007e743801f8066007e183801f85ae007e304801f9d66007e058801f8912007e76e801f8252007e60c801f8672007e215801f803e00be0be802f8f2a00be31d802f901200be6e1802f84b200be321802f88d200da011ca7500471b6c011ca6500471e0c011c6cd00470db4011c1cb0047059c011c009004729e4011c3b70047002c011c453004700bc011c4e500471384011c1950047008c018c00700631804018c3a50063060401a402382ca008e69780238022008e64f8023833a008e53a80238db6008e617802381da008e3b480238cde008e3d680239b76008e6e780238e66008e00580238c4e008e3668023805e008e27780238912008e60c80238856008e3ca80239b86008e6ec802394ca008e65a802394e2008e6818023847e008e3b380238f7e008e356802384da008e75980238f06008e0b380238006008e1b6802382c2008e23f80238012008e72380239046008e0118030806f0ab470b403394de00ce532803380a600ce539803386f600ce022803384ae00ce33880338f0600ce0198037818e00de10a80378fb200de19c8037856600de155805c806b04040754023907e008e50480239226008e3cf80238f32008e366802394ca008e33880238f06008e01180358c2600d62898035814200d64d48035934e00d639d80358e0e00d638480358e8600d6102803585ba00d621480358be600d626d80358b6e00d6073803581aa0fd2018cedd006313bc018cc2f006329bc018c169006336ec018ca730063383c018c37b00630984018c0750063385c018c405006338bc018c63100633a1c018c56100630494018c26900630f4c018c417006333b4193402f94ea00be538802f94ca00be3c1802f8d9a00be1b6802f82ce00be338802f801200be53c802f876e00be229802f800600be017803180a200c6011803194de00c653c8031881a29ca017c031005f0024017ca79005f208c017c02f006b00d401bc0fb091500d6411803594de00d60188035805e00d60018035801200d653c803588a600d61db803594ca00d60b380358f0600d653a80358d9a00d61b6803594e200d60058035806a00de539803786f600de36d8037805600de014803782c200de0558037839600de3388037885e00de39e8037835200de03c8037806e00fe53c803f876e00fe229803f898e00fe083803f891600fe354803f8d3200fe253803f86461bba01bc1310e2d00d63cf80358f3200d6366803594ca00d633880358f0600d653a8035907e00d601180358a2600d64d48035934e00d641080358e7600d6131847880632994018c009006329e4018c3b7006329bc018c453006300c401ac051006b00d401bca65006f1e0c01bc167006f19c401bc003006f29d401bca71006f1b3401bc02306d900d62068a7280630594018cd2f00630044018cc9f00630674018ca7500631b6c018cc2f006303b4018c769006319bc018c7ad006336ec018cdcf00631ccc018ca6f00631efc018c6ad006332d4018c7d100630584018c009006329e4018c3b70063002c018c16900633a64018ce470063208c018c031006b04c401ac17b006b331c01ac7a3006b1e5401acdc3006b09b401acdd9006b00d401bca65006f208c01bc161006f002c01bc0ab006f1e0c01bc6cd006f19c401bc169006f282401bc0770c0500d653980359c1e00d629d803584c200d61048035818600d603e8035862a00d61f5803584ea00d674380359d4a00d63d580359dba00d675981988063208c018c1610063002c018c0ab00630024018ca7900630edc018c1690063114c018c6a900632994018ca7900630edc018c031006b1b3401ac671006b1e0c01aca79006b0fa401ac209006b29cc01aca09006b01dc3014031898e0fe2011c0dd0047244c011c83f0047144c011c24500470a6c011c70700471c242f940118006004653a80118012004653c8011876e0046229801185e20046172801194ca004633880118f060046005801182ce00460b080118d9a004636d801186da0046008802389ca008e27080238872008e0ca8023804600c6043803186461bba011c8230047017c011c0590ae5004638580118a26008a005ca7d00170554005ca650017000c005ca750017298c005c9170017) (ReplayFast.packedGroup 6 0x2204203400f94f6003e04e800f8f06003e617800f8f86003e531800f8c4e003e03e800f8006003e012800f907e003e04d800f8012003e53b800f94f6003e003800f802e003e138800f9832003e011800f8ed2003e337800f875e003e366800f94de003e220800f8142003e0ee800f9b9e003e269800f9b76003e723800f863a003e3f2800f9226003e511800f8b8a003e23f800f9a06003e759800f88f6003e744800f801e0076275801d9a5e00763d6801d996a0076040801d8e660076200801d8846007604a801d9b860076042801d84da00762ae801d8a5e0076676801d80ba0076018801d83e6007613b801d811600763ba801d9c32007638d801d8cd2007603c801d80e600760c1801d80da0076231801d9d56007603b801d9d16007633e801d803a00d62908035993e00d670680358bf600d60f58035812600d60bb80e0803b373c00ecdbb003b29bc00eca63003b189c00ecc2f003b29dc00ecced003b017400ec00b003b09dc00ec521003b075c00ece0d003b007401ac0a9006b12a401ac5fb006b086c01ac2c5006b0cfc01a409d82aa2992020cdcf00833064020c47f0083340c020ca630083189c020cc2f0083327c020c23f00833864020cced0015003e617800f8f86003e531800f8c4e003e03e800f8006003e012800f907e003e04d800f8012003e53b800f94f6003e00b800f84e2003e60c800f8046003e3b4800f8cde003e0ee800f9b9e003e269800f9b76003e723800f88fe003e681800f9d66003e23d800f9d12003e0aa800f850a003e64f800f82ca003e040800f8e66003e0078041808e01066978041812a010665a80419b86010200bc017013b13a404ec453013b0ebc04ec78d0875026e23f809b8d9a026e681809b94f6026e004809b94ee026e1d7809b80fa026e001809b9d66026e617809b8f86026e531809b8c4e026e012809b88f6026e744809b964e026e3bc809b82aa026e051809b94ca026e64f809b80a6026e076809b9b9e026e3b4809b8cde026e04d809d802e0276229809d875e02763c682d68137391c04dc6f3013736ec04dcc1901371cfc04dc4d301370b0404dc04701370a1404dc09501371d8c04dc08101371ccc04dcdc3013734bc04dccb5008309b4020cdd900830214020c23f00831574020c52f0083010404dcced0015001e003809b8012026e53b809b94f6026e001809b94de026e53c809b874e026e229809b94c6026e366809b94fa026e172809b85e2026e205809b8812026e159809b813a026e050809a813b1de404ec6c50731001e53d80078156001e03e80078d9a001e53d80078f06001e003809d83960db2003ca63000f29ec003ca79000f0024003ca77000f000c003c6cd000f0274003c0a1000f29f4003c007015b0eb4056c0fd015b0d5c056c0eb015b0c8c056c181052102ae0aa8a64814301f4050ca7b0143178405840859b7602166e180859b9e02163998085810a069204ec003013b01f404ec025013b11fc04ecd03013b29ec04ec009013b29dc04eca79013b0e9c04ec09d01430774050cdcf0143298c050c4d3014336ec050ce4701433acc050cc2f01431f0c050c627014311ec050ce8901432c9c050c77901430554050c0a301430594050cc9f01431bcc050cd2f014332d4050c0ed01433064050c73f01431da4050c04701430254050c66f0143016c050c32f01431fc4050cdc3014309b4050cdd9014308fc050c1a501431574050c52f01430104050cced00150276004809d94ee027653e809d8ba629ba04dc3230271024e53b80938952024a047c2630961013e290804f8a5e023a01fc03f0115009653e802594e60096162802594fa0096004802594ee009653d8025875e0096539802589520096027802594de00961bd80258882009610d802588720092027ca7d009f0024027ca77009f29ec027ca73009f0124027c04f14dd026631a8720809f29dc027ca73009f12a4027c2c7009f013c04c408f8cd2023a04cca7701330c541dc409180e6024204bc06d0451025668180959a1a025623f809594c602563138095985e02563e4809599da0302011c0ed004718d4011409184520246231806c811f1d2c044ce89011329dc044c0770113186c044c463011301b4044c229011305e4044c56d011301e4044c31d1d2d021e7458076810336ec356407d94ea01f6004807d94ee01f653e807d8ba629ba03cc69f0ad501de34f8e9e80eb110c29f40739dba119a038cedd0a5901b676e834c80d704545364067820a29f2006c00d0c05018e22085d480c303b411e405f881e29b200cc5cd003101760508a6880b312ac5364051815e011e0b6842a807f33b4060403b8f3a00ee2e18066806f298c01bc0ff006f00ec075403581020f42019c675040d00c661780318f8600c63dc8031821a00c667b80318f2a00c66e180319bb200c6681803185a200c665a81f2805f1b34017c7ab005f0b44017c277005f34bc017c7630b6500260048a7a8047057434040098012008e011802f89d229f2011c02f004710b4011c155004729c4011ca7d004700cc011ca630047008c018c031006b177401ac5df006b29bc01ac009006b0dd401ac25f006b1c9c18f4033801200ce2808a6e805f29f4017c02f006729cc019c1550047298c011c02300670024019ca65006700cc01ac25f14dd00ce3c180338d9a)) (q (ReplayFast.packedGroup 6 0x360a8800d82920036006801780ca005e03d801781f6005e01a806a800f29ec003c025000f014c003cdcf000f000c003c009000f29dc003c5d3000f36ec003c01d000f13ac003cd2f000f30bc003c7c3000f03b4003c769000f298c003c627000f01f4003c83f000f1de4003c271000f3064003c047000f065c003c7ad000f1ccc003c4d3000f0204003c6cd000f003c003c169000f1b2c003c687000f244c003c007002f1f9400bc02f002f052c00bc001002f155400bc1a3002f288c00bc1ed002f004400bc037002f171400bce47002f1e0c00bc3af002f3acc00bc47b002f3a2400bcced002f017400bc01700630144018c27700630d6c018c7a700630b2c018c55d0063370c018c52f00633764018c7ab0063385c018c71b006319a4018c4cb00630234018c031007f155401fc6cd007f1cf401fc161007f052401fc00d007f019401fc07b07ed00c60de8031827600c609a80319d2e00c60a48031852a00c63a3803180fe00c62b68030806b1a6c20340318efe1dea017c4eb005f1b34017c783005f1a44017c665005f0e44017c70b0a25007653d801d8012007653b801d801e00763628398801f29ec007c00f003b0554532400f94de003e53d800f804a003e029800f9b9e003e007801d9d2e0076001801d80fa0076003801d907e00763f2801d92260076511801d8b8a0076365801d88fe0076366801d9a060076004801d94ee0076759801d985e00763e1801d94c60076313801d88f60076744801d89a600762e9801d9c8e00766dd801d803a00be138802f983200be011802f8ed200be337802f805e00c63038031806a00c6270803189d600c627280319a5e00c60088031822200c63d680318f2a00c665a8031810200c639980319b8600c62008031810a00c613680318aba00c62978031807e00c603e8031800600c64898031801200c653b80318ba600c60128031907e00c653d80319a0600c602980319b9e00c60178031806a00c627580319a5e00c66dd803194c600c63138031985e00c600e803184e200c660c8031804600c63038031822200c63ca80319b8600c63c18031996a00c62008031808200c61d9803199da00c600b80318062385a01fc71b007f19a401fc747007f15b401fc073007f060c01fc06d007f118c01fceab007f186c01fcea5007f107401fc2c3007f0d7c01fce8b007f107c01fc0e3007f027c01fc67d007f383401fc521007f00fc3ba404194ee010604780419c1a010670b804199da089a01aca7b006b00bc01acc2f006b1f0c01aca63006b189c01ac07d006b000c01ac025006b20fc01ac009006b29dc01ac5d3006b007401ac271006b306401ac023006b1da401ac66f006b36ec01ace47006b134c01ac053006b373c01ac783006b001c01ac7e5006b244c01aca23006b171401ac47f006b340c01ac3af006b3acc01ac47b006b3a2401ac0a3006b0a1401ac3b3006b020401ac733006b054c01acced006b017401ac017006b02cc01acd2f006b030401ac031006b09dc01ac35b006b385c01ac08b006b1b7c01ac71b006b1dd401ac55d009d00be004802f94ee00be2e9802f9c8e00be744802f800600be012802f88f600be617802f8f8600be531802f8c4e00be03e802f907e00be00e802f84e200be60c802f804600be3b4802f8cde00be64f802f808e00be02d802f89a600be53d802f8e7e00be04a802f865e00be029802f9b9e00be3f8802f9b7600be6e1802f84da00be681802f800e00be007802f9d2e00be017803589d600d66978035996a00d604280358aba00d629780359bb200d63f28035922600d651180358b8a00d623f80359d6600d602080358e3600d633480358e8e00d62b6803580e600d60c1803580da00d623180359d5600d630d803586be00d67458035813e00d637a80358cfa00d667681d680231784008c64100231fdc008402f80a600be6e7802f800600be53b802f8ba600be6dd802f9b8600be6ec802f907e00be138802f983200be723802f8f0600be3f2802f922600be511802f8b8a00be23f802f875e00be759802f88f600be744802f814600be1d9802f99da00be02e802f802e00be226802f84ee00be061802f8f5600be2ae802f9c2e00be297802f8e3600be334802f811200be745802f8cfa00be290802f8eea00be045802f82ca34ba00eca7b003b298c00ec009003b29dc00ec5d3003b134c00ec025003b014c00ecdcf003b1e0c00ec003003b01f400ec83f003b244c00ec47f003b340c00ec3af003b30bc00ec7c3003b189c00ecb27003b1de400ec0a3003b1bcc00ec3b3003b306400ec023003b1da400ec66f003b0a1400ec081003b33b400ec05d003b005c00ec01d005f055464f401d804a007603e801d8006007641f801d800e00763f2801d92260076511801d8b8a007613b801d8012007653b801d8ba600766dd801d8ef20076617801d94c6007623f801d9a060076593801d94f600761d7801d81460076379801d983200763e1801d8c4e0076011801d8ed20076337801d850a0076399801d9c8e0076759801d88f60076744801d8e7e0076023801d812a00766e1801d84da00766ec801d81820076017801d834a00762ae801d8a5e007670b801d8e360076334801d81120076745801d8cfa0076290801d8eea0076045801d82ca34ba00bce0d002f08cc00bc1c5002f) (ReplayFast.packedGroup 6 0xc6268803194da00c653080318f2600c6001803194f600c600580318d9a00c60d7803180b200c61d580318e3a00c6369803080a30b3412a403d807a01463d3805186260146028804d8056013603b8066804307ac010c04d04c1001e010800794da001e0038a6680cf14bc033c66900cf15a4033c74700cf00d4033c04700cf01b4031c22900c701940c1404f8f4e013e115804f8056013e03b804e80430084533402f8f2619ea010c16514f5006e64f801b833a006e532801b8186006e3d3801b8e4a006e010801b803600be01785b480c3000c030ca6100c3032c314405b94ce016e0b28a7a809719c4025ca09009729ec025c00b009729bc025c7cb00970abc025c0630aed000e534800394f6000e53380038006012e0b28a6c807f298401fc8fb009500de01b803f845600fe010803f803600fa029ca6900a72984029c79300a729cc029c07b00a723ec029c58d0425013e297804f8cd2013e3a3804f80f2013a012c1bf02ad003660b800d996a0036012800d94c2003600680538d6a06fa025c5cf0095001665a8005982e001664f8005848e00160028a668047373c011ca710047305c011c1cd004705b4011c769004729bc011c0810047155c011c7ad004712d401140518626045a01bcdcf006d013e023804f809e025a015c3630055002e533800b94f6002e0aa800b94ca002e530800b801601465318051827a014653680518f3a01462e180518f1201460b380518692104a012c1cd004b0094533404f9d5601c2023ceab104d00f66e287dc806b3acc039402b89221572011c047032d005e00b8a7c803b007453c4011944601f2006c023001b32d4006c401001b108c006c00d14cd003e1208080801b0e0c006c63500a1002e005800d94ce003653d800d94f20036537800d94fa00361db800d80a600360aa800d94ca003601e800d82fe0036534800d82ca0036536800d8db60036150800d94c200363c9800d8d9a003602c800d83960036081800d854e0036027800d8056003601681e6801729c4005ca790017014c005c03d001701ac005ca7b0017299c005ca79001729bc005ca7d00170edc005c05300170554005ca650017327c005ccb5001700f4005c17f001729a4005c165001729b4005c6db001730bc005c06100170a84005ca6100171e4c005c6cd00170164005c6c5001705a4005c261001734bc005c00b001b1e54006c62b001b1c2c1c2400b9b9e002e53d800b94ce002e537800b94fa002e029800b82ca002e697800b982e002e0e6800b996a002e012800b8ed2002e0aa800b94ca002e64f800b807a002e0bf800b94d2002e536800b8db6002e617800b80c2002e0cb800b8f5a002e6dd800b8e66002e362800b82d2002e366800b80ea002e120800b8102002e02d800b9c8e002e007800b9b76002e6e7800b982e002e123800b94fa002e01e800b84c2002e23f800b94f2002e53d800b9d66002e537800b94c2002e245800b80ce002e676800b8932002e07d800b9a06002e008800b801a002e707800b8b22002e70b800b801600d2035c33714ed016e53e805b807a016e537805b94f6016e130805b94f2016e12f805b86e2016e206852a80a729a4029ca6700a729ec029ca7d00a700f4029ca6f00a705fc029ca6100a713bc029c4eb00a71a24029ca6d00a72ce4244404f8c3e29e2005c00b009f01ac193404b809e298201ec04b007b29e401eca6f007b00f4533404b94ce012e530804b94f6012e029804b94f2012e537804b94fa012e0b2804b94da012e539804b8106012e0c3804b82aa012e532804b8f12012e0b4804b8d8a012e1db804b898e012e14a804b8a22012e534804b8932012e07d804b8b1a012e53b804b8d16012e2bf804b8096016e3a2805a810729ec041c165010729b4041c00314d1014e533805394e6014e53e805394f6014e530805389d6014e536805380a6020e0018a6880c3305c030c06114c101ee539807b941201ee423874e80d705f4085404b94ea012e16c804b84b61cc2019c745006500466dd801194de004660b80119b860046008804b9bb2012e025800c809f14cc1bb40238046299a007cdcf001d0076511806a800b013c002c005003901861238060806b01dc01ac669006b3a6401ac521006b01ec01ac7b3006b0d8c01ac337006b3a1c01a407f8f2601fe33886f880fb1b3403ec73700fb19e4152407b8a420f6203bc3630e3501ae53c806b93221daa025c04b0f55013e64f804f982e013e530804f84d6013a032c4f70ca9017653d805d84ae1a5a02dca7500b7174437940538ef20fba01bc0371c2d013e230844c808329d4020c25f03c5003e3f8800e807f11fc0cf4037814a29ba01ac55d006b19f401ac52f006b3a2c01ac56d006b3a6c01acead012100c60a780318d761e92017c5590e41009604c816c803b1e8400ec3890181005e254801784c20532008c6c70349003e363826c801b36ec19940098b960a62003ca7b000f01f4003c6db000f29ec003c025000f001c004c08314e1001e53e800794f6001e0048007800e29ba004c15514c9001e53d800794c6001e0b480078012001e53b80078f06001e0078007875e001e001800780fa001e4898007804a001e41f80078d9a001e3658007803a001e3bc800789d6001e34380078022001e01780078296001e00080078aaa001e003800d993e))) (q (q (ReplayFast.packedGroup 6 0x327c000ccb50003091c000ca67000334bc000c16d0003244c000c7e5000329ec000ca6f000316d4000c01b00031c94000c60f000300ac000c037000301dc000c23900030044000c01500031b14000c58900031224000c147000304dc000c799000328bc000c03300030514000c2110003000400ec855003b166400ec36b003b0c9c00ec521003b1fd400ec079003b00d400ec063003b01b400ec047003b021c00ec67d003b391c00ec25f0609004e53d801394c2004e09b858880230014008ca7100232984008c0030023172c008c00b00232994008c59300231d14008c7930023244c008ca7b0023032c008c03300230bb4008c855002324cc008c59900230074008c14f00230a840374009800a0026538800994c2002600180098b960026005800994da00262c980098e8a00263c980099062002600880098076002634980098012004e0a7801384a6004e2c78598801b29b4006ca77001b2984006ca65001b1e4c006c00d0027161c0d8400d94ce0036536800d94ee0036005800d94c20036532800d8f260036018800d800a00366e7800d94da003653b800d9b760036697800d982e003664f800d996a0036123800d94ca0036012800d985e0036676800d801a004e16580138c1e004e0e6801382da004e3b48013899e004e3d680138e66004e00f801380ea004e10080138046004e53380138006004e0058013878e004e743801394f6004e707801394c2004e3c9801394e2004e4898013876a004e1db80139d2e004e06580138b96004e36680138b26004e00e80138e8a004e019801384ee004e176801390aa004e2cc8013802600e60a780399c8e00e606f803991a61222018c6cd0063164c018c031007304dc01cc16700b100c6002803194e200c65308031800600c62e5803194f600c60198031800200c6411803182d200c616a8570804b29b4012ca77004b2984012ca65004b0094018c0390063161c018403994ee00e6536803994c200e653280398f2600e6002803994e200e60018039801600e62e58039906200e62c98039802200e601d80398d2600e63a280398086053a018c2c50063132c01c402594da009653b8025803e0096532802594c200963c98025804a00c62c381b0804b0ed4012ca6d004b29dc012c003004b002c012ca61004b2994012c793004b0014012ca71004b172c012c831004b164c012c011004b00ec012c221004b1a4c0fd401f94da007e533801e800b0014012c05b14d9001653d800594fa00165338005800a00965378025873a00962a18a7280271e9c009c22b0099001653d800594c20016002801394ce004e366848880131a4c004c00300132984004c63900130fc42ca4005800a00261468a66800b0014004ca730013299c004c39d0013016c5364005800a002653e800994de00262a18a7a800b016c002ca6d000b0024002c05b000b29b4002c065000b29f4002ca6f000b2984002ca67000b0174002ca77000b001415f400994e600261ce8a66800b0094002ca7b000b0014004c44900130194004ca6f001329f4004ca6700130174004c01300132994004c1c50013016c004ca6100131e4c004c00900630a8406e400994da002653d8009946600265178009964e0026032800985420026005800994ee00262be800994da0026366800994ca00262c9800994c2002600180098b96002653d80098892002653e800994de00260e280098f26002606380098cb20026004803180b200c62c7803184a600c600080318f3200c63728031895a00c60288031940200c63e28031825600c60a780318d7200c61718031951200c647b84be804b299c012c05b004b29b400fca63003f1b6c53d400594ce001602d800594da001653d800580ce0016032800594de001653e800594ce001602e800594ee0016530800594ca001653d800580b60016536800584ae00166dd80059a5e001667680058aee00161e180058b82001674b8005801600161e38005873a001670780059d0e001600980058f260016240800580a200167238005800a007e00f80258b0e06c200fca6f003f29f400fc065003f29ec00fc257003f299c00fc013003f15dc00fc3c3003f014400fce47003f011400fc05d003f29dc00fca61003f299400fc45b003f016c00fca6d003f059c00fcdbb003f305c00fc1cd003f327c00fc16d003f1da400fc075003f34bc00fc201003f33b400fc4cf003f1eb400fc6ad003f0ed400fc5c1003f3a5c00fc00b003f0f1c00fc39d003f383c00fce87003f32d400fc247003f28cc00fca2f003f2c9c00fc793003f120400fc003003f07b400fc031003f14d400fc6f5003f0fd400fc025003f039c00fc6bd003f1b0c00fc36f003f0fb400fc185003f013c00fc8f7003f16bc00fc13f003f183c00fc395003f007c6e8403194ce00c653d803194de00c612b803180ca00c60b4803194fa00c62bb8031878600c62aa803183da00c60228031802600c61308031876a00c6532803180b600c6536803182ce00c62e0803180ba00c653b8031838a00c653080318f2600c63668031806200f602c803d87f600f6385842e800b305c002c1cd000b327c002c16d000b1da4002c075000b0804002c4cf000b1eb4002c6ad000b299c002ca7b000b340c002c47f000b1b6c002c5b5000b30bc002c725000b001401e406794c61b6a01ec08b0079) (ReplayFast.packedGroup 5 0x1e14006ca6f001b097c006ca65001b19c4006c04b001b062c006c535001b0b6402a400994ce00260018009800a0026538800994f6002653780098002002653a800984be0026166800989d200261b880098dd20026020800983a600260bf80098d9a002600480f280032984000c001001b1744006c05b14d9000653e8001800a0006538800180060006489800194f60006000800d94e6003641f800d94c2003647d800d879e0036537800d8f2e0036533800d801e0036006801180b629b2007c69714ed0036533800d801a003e0008052801b0a3453240018002003653d800d82aa299a004c01314d90006000800994c200262e8800980b629b2000c05b000329f4000c00100130194004ca650013299c004c005001329c4004ca7b00130024006c7f7001b1fe4006c2a1014d002653d800989d20026032800994da0026002800994e20026001800992260026530800985ce00261f980098012003642a800d8b2a003609b805e801329ec004c4e900130194004ca6d00130014004ca710013000c004c91300132984004c2e700130fcc004c01900d10006532800194ce0006536800194c20006002800194e20006001800192260006005800194f60006537800194fa000600080098b1a002601f800991f6002641f80098f2e002634b800994ee002650480098af2002631c807e8003299c000ca6d00030004004c009001b2984006c00b001b2994006c793001b164c006c00d001f0014007ca71001f000c007c913001f29ec007c3af001f028c007c6cd001f2984007c5cb001f29bc007c697001f0974007c265001f1b14007c589001f208c007c017001f0984007c137001f00a4007c033001f1014007c85505a50036008800d8b0e06c2004ca6d001329bc004c4a9001329ec004c3af0013086c004c05700131b34004c69700130974004c26500131104004c6db00130084004c5890013208c004c36500130124004c1cb001300b4004c029001302d417e4001803e0006532800194de000653d8001838a0006707800194ce0006697800194da000660b8001839a000664f800182da00063b4800180ea0006002800194e2000600180019226000600580018fca0006530800194ee00067438001801a000668180018cde000651180018b96000636680018b2600063d680018e8a000600780018002002601780098b66002650380098f3e002609b80098f3200260198009828a002642a831a800333b4000ca6500030024000cc2f00030014000cdcf000329b4000cdbb00031ccc000ca7100032984000c0030003172c000c00b0003164c000c74500031b34000c47f00030f1c000cc170003)) (q (ReplayFast.packedGroup 3 0x16c53640038006001602d8a6c800729f4001ca67000729ec001c001000729d4001c4e9000729bc001c25f00070014001c15500072994001c16700070edc001c009000729cc001ca6100071e14001c0030017002c006c5d3001b15dc006ca77001b1124006ca09001b0054006c671001b0aec006c659001b12dc006c321001b0ea4006c96b001b18e4006c163001b12740a5400594f6001653780058002001653a800584be00162748005800a003634b8a76800b29ec002c005001b29c4006c061001b0554006ca61001b0024006ca73001b0a8c006c6cd001b2824006c58d001b29ec006c001001b29d4006c4e9001b) (ReplayFast.packedGroup 1 0x29a4000c007000329f4000ca610003000c000c5c700030004002ca7b000b29bc002ca75000b097c002c027000b2984002c003000b298c002c5c3000b))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4040000001000008040000000000000000000008000000010080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4040000001000008040000000000000000000008000000010080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4040000001000008040000000000000000000008000000010080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 52, 87, 174, 183, 204, 234, 242] 0x4040000001000008040000000000000000000008000000010080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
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
  · change Q7.OrbitH7.ext p d 121 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
