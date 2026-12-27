import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x2023e4788c1)) (.fork (leaf 0x1021fc3d85f) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18210418821) (leaf 0xe7dc8250)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xbbd702de)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x110619268)) (leaf 0x1f63ac718ab)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1021fc3c877)) (.fork (leaf 0x340580a012223044010) (leaf 0x151872))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfb5ef25c)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xd4da2246)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13b8c6)) (leaf 0x3e47b0f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xd212414809)) (.fork (leaf 0x14621c42883) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xf25dd3b8)) (leaf 0x1b235469895))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0x120810)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x1388c0)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1b22e44c895) (leaf 0x2b5))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x106e0640a)) (leaf 0x1c237450861))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0xdd5b3364)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x13165b4b4)) (leaf 0x1fe3ec778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 27 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 21 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 10 4 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 18 7 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 76 [74, 92, 108] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 24 6 (by decide))⟩,(up h 112 [110, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(prev h 36 7 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x7c078)) (.fork (leaf 0x1021fc3e841) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0xed5d33a4)) (leaf 0x1131cb))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x11e88c)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13683c)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x13a25442815) (leaf 0x1558fa))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x1015fb260)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xd95ab248)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x10c175) (leaf 0x12ce52278)) (leaf 0x1fa3ec768bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1422741081d)) (.fork (leaf 0x19226444885) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xf6de625a)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x122814)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x122e3e272)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x11b806)) (leaf 0x17a2744d88d)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x133836)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xe1dbc24e)) (leaf 0x1822fc5e841)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x13866927e)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 17 4 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 23 2 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(inc h 35 5 (by decide))⟩,(up h 126 [125, 118, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 20 2 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 32 6 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [77, 70, 94] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 14 2 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 38 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b103) (leaf 0x60040)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x1448d8))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xeadce252)) (leaf 0x1d2324638c5))) (.fork (.fork (.fork (leaf 0x14a0d414825) (leaf 0xbe57523a)) (leaf 0x1141a1)) (.fork (.fork (leaf 0x10aa13) (leaf 0x113e2026a)) (leaf 0x1fa3c4768cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c236450899)) (.fork (leaf 0x16a2644a893) (leaf 0x1538f6))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xfddf425e)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x124898)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x129e4c496)) (leaf 0x1fa3ec7587b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1a624c29813)) (.fork (leaf 0x3105209411021441004) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xf4de2258)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x121812)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xd219424829) (leaf 0x11f63746c)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xb3d60234)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x10960b264)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xdfdb824c)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1346614c0)) (leaf 0x1fe3bc6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 5 (by decide)),(filled h 31 (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 98, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 82] (by decide)),(inc h 4 1 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨⟨(conC h 4 (by decide)),(inc h 28 4 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [76, 80, 108, 112] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 22 2 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(prev h 34 6 (by decide))⟩,(up h 125 [126, 117, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 19 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(prev h 31 6 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 1 1 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 25 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(prev h 37 6 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x10a20c02803)) (.fork (leaf 0x3004004087c0f01c030040) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xefdd8256)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xc4581300)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1378be)) (leaf 0x1e23bc748b1)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1c2374688cd)) (.fork (leaf 0x1422644b895) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x104e02262)) (leaf 0x1c237c6e861))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xdb5af35c)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x12f65727a)) (leaf 0x1fa3b46e8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x19a32c2684b)) (.fork (leaf 0x19a27446885) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xf8dea3d2)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xd259d338)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x2d83b03e0700da1a83204c) (leaf 0x125643484)) (leaf 0x1f23dc74879)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xb9d6c2d6)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x10d613424)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xe55c3250)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x13be70280)) (leaf 0x2023fc7c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(low h 64 [62, 60, 56, 48, 32, 128] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 18 2 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(prev h 5 6 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 24 2 (by decide))⟩,(up h 112 [111, 110, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 12 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 36 3 (by decide))⟩,(up h 126 [118, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(prev h 20 6 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(low h 54 [53, 56, 50, 62, 38, 118] (by decide)),(prev h 33 4 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(prev h 2 6 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(prev h 26 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 15 2 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(inc h 39 7 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x54028)) (.fork (leaf 0x1fe2043f877) (leaf 0x145683286))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xe8dca252)) (leaf 0x3883906a0cc19031461044))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xbd5732e4)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x1358ba)) (leaf 0x1e23b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x19a31446885)) (.fork (leaf 0x1a626c4b893) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xfcdf225c)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xd5da4246)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x128e4a492)) (leaf 0x4007c8f61e83a06c0b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0x12223c0880f)) (.fork (leaf 0x12621441803) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xf3de0258)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xca58d240)) (leaf 0x17a2c4568a5)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11e635270)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xb2d5e2ba)) (.fork (leaf 0x1722844c819) (leaf 0x2bd))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x1328b4)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xdedb624c)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x13365f4bc)) (leaf 0x1fe3dc778df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(filled h 19 (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 16 2 (by decide))⟩,(low h 98 [97, 100, 102, 106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 3 6 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 21 7 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 10 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(prev h 34 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 19 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 7 4 (by decide))⟩,(up h 86 [88, 82, 94] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 0 6 (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(prev h 37 4 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1021f43c841) (leaf 0x15069928c))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xee5d53a8)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xc357f2fc)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x117e2826c)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xf21842c857) (leaf 0x1035ff260)) (leaf 0x1101df))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x12581a)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x12de54278)) (leaf 0x1fa3d4768bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1021fc2083f)) (.fork (leaf 0x19a23445885) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x19a1b426845) (leaf 0xf7de83ce)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xd159b244)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x124641274)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xb8569236)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10c611420)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xe3dc024e)) (leaf 0x1822f45c841)) (.fork (.fork (leaf 0x102a03) (leaf 0x13ae6e280)) (leaf 0x2023fc7e8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 17 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 29 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 23 6 (by decide))⟩,(bitC h 46 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 35 7 (by decide))⟩,(up h 126 [122, 118, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 54, 102] (by decide)),(prev h 20 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 33 2 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 26 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 14 6 (by decide))⟩,(up h 96 [94, 92, 32] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 39 5 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x6604c)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14585a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xec5d1254)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xc057923a)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x114e2226a)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0x1fa3745e89d)) (.fork (leaf 0x16a2644a885) (leaf 0x1548f8))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xffdf825e)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xd85a9248)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x102175) (leaf 0x13c8c8)) (leaf 0x1141fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x13225c0c817)) (.fork (leaf 0x12e23c44887) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1961ac2580b) (leaf 0xf5de4258)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xcdd94242)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x120e3a272)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xb55632c4)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x10a60d264)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xe0dba24c)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x13f8ce)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 17 2 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 4 5 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 28 6 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 22 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(bitC h 57 0 0 (by decide)),(pinD h 35 1 (by decide))⟩,(bitC h 60 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 37 [53, 5, 101] (by decide)),(inc h 19 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 32 2 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 1 4 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 13 7 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x9a11406805)) (.fork (leaf 0x108181) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xb212423845) (leaf 0xf0dda3b2)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0xc6d8630a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x11b62f26e)) (leaf 0x1e23a4688b1)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x2023fc788ef)) (.fork (leaf 0x1b22644b819) (leaf 0x158900))) (.fork (.fork (leaf 0xf21842c849) (leaf 0x105e04406)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xdc5b1360)) (leaf 0x1822f45689d)) (.fork (.fork (leaf 0x10a177) (leaf 0x1306594b0)) (leaf 0x1fe3ec7b8ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1ca38c32863)) (.fork (leaf 0x15a2744680d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x12e8ac)) (leaf 0x1101d9))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x123896)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x126645488)) (leaf 0x1f23d45c879)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xbad6e238)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x10315d) (leaf 0x10e615428)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xe65c5388)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x13f6774ec)) (leaf 0x2023f47c8c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(bitC h 63 0 3 (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 44] (by decide)),(prev h 18 4 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(prev h 6 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 30 5 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(prev h 24 4 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨⟨(bitC h 58 0 4 (by decide)),(prev h 36 5 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 21 1 (by decide))⟩,(bitC h 43 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(prev h 33 6 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 3 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(bitC h 45 0 1 (by decide)),(prev h 26 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(prev h 40 7 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x42004)) (.fork (leaf 0x1021fc3b86f) (leaf 0x143856))) (.fork (.fork (leaf 0x18220420821) (leaf 0x129822)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xbc5712e0)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x11161b268)) (leaf 0x1fa3c4768eb)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x13225444885)) (.fork (leaf 0x1a625449883) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1a615429813) (leaf 0xfc5f125c)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x16210418829) (leaf 0xd55a3246)) (leaf 0x1ee2e45b897)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x128649490)) (leaf 0x4007c8f61e83a05c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xba1340e80d)) (.fork (leaf 0x14622c42883) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x1a02c05009211822008) (leaf 0x12c8a8)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xc958b240)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11de34270)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1b22644a819) (leaf 0x2b9))) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x10760740c)) (leaf 0x1c236450861))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x12689c)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x13e8cc)) (leaf 0x1fe3ec6f8bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(filled h 1 (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 27 6 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 21 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 88] (by decide)),(inc h 10 5 (by decide))⟩,(up h 91 [92, 75, 123] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 34 3 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 4] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 7 2 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(prev h 24 7 (by decide))⟩,(up h 112 [108, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1021fc3c841) (leaf 0x1468dc))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xeddd43a6)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xc257d23c)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x116e2626c)) (leaf 0x3dc3f8778ea1cc3385706e)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x13225c49817) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x1025fd260)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xd9dac248)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x12d653278)) (leaf 0x1fa3ec5e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0x1c628c31823)) (.fork (leaf 0x19623c45883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xda17426845) (leaf 0xf75e73cc)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xd0599244)) (leaf 0x360300588ae1582a048030)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13a844)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xb7567236)) (leaf 0x1422744a81d)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x10be10266)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xe2dbe24e)) (leaf 0x1822f45c8b1)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x1408d0)) (leaf 0x4007f8fa1ec3b86f0be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 17 5 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 5 2 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 29 3 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 23 4 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 35 6 (by decide))⟩,(up h 126 [125, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(prev h 20 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 9 2 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 2 1 (by decide))⟩,(up h 78 [80, 74, 14] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(inc h 26 2 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [94, 92, 88] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xc3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14968b288))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x12a824)) (leaf 0x1d232462849))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xbf57723a)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x1c22043085d) (leaf 0x11462126a)) (leaf 0x1fa3c47686d)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c817) (leaf 0x1822f45089d)) (.fork (leaf 0x13a2644a885) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xea15429845) (leaf 0xfedf625e)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x101133) (leaf 0xd7da8248)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x2e83d03e0750e41902a034) (leaf 0x12a64d498)) (leaf 0x10f1fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1322540c815)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0xf55e3258)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xccd92242)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x11fe3846e)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xb45612c0)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x109e0c264)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xe05b924c)) (leaf 0x37c3f8600bf1742b84f03e)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x134e624c2)) (leaf 0x1fe3bc5f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(forced h 32 1 (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 4 3 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 48 [46, 64, 112] (by decide)),(inc h 28 5 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 44, 76] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 22 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 0 (by decide)),(inc h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(low h 58 [57, 62, 50, 42, 26, 122] (by decide)),(prev h 34 7 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 19 6 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 8 2 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(prev h 31 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 1 2 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 25 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 13 6 (by decide))⟩,(low h 95 [96, 93, 87, 79, 127, 31] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(prev h 37 7 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x11221404805)) (.fork (leaf 0x3004004087e0f81e038060) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xf05d93b0)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xc5d84306)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xea19431845) (leaf 0x11a62d26e)) (leaf 0x1e23b4748d1)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x2023fc708df)) (.fork (leaf 0x1422644b889) (leaf 0x18c711620))) (.fork (.fork (leaf 0xb215424819) (leaf 0x105603404)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xdbdb035e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x12fe584ae)) (leaf 0x1fa3745e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x1ae34c2b853)) (.fork (leaf 0x19a2b446885) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xf95eb3d4)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xd2d9e33a)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x125e44486)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x11c808)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x10de14426)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xe5dc4386)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x13e6754e8)) (leaf 0x2023f47c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(low h 64 [63, 62, 60, 56, 48, 128] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 18 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 6 2 (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 30 3 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 24 3 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 36 4 (by decide))⟩,(up h 126 [110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 20 7 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 9 7 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(prev h 33 5 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(prev h 26 6 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 15 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(prev h 40 5 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x5a034)) (.fork (leaf 0x1fe2043f86f) (leaf 0x146685286))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xe9dcc252)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x11d80a)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x11361f26a)) (leaf 0x1e23b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x17a2d44e895)) (.fork (leaf 0x1a62cc4d893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xba1642a853) (leaf 0x12f82e)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xd65a5246)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x12964b494)) (leaf 0x1fe3f47d8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x15e23c1780f)) (.fork (leaf 0x3105209411822042804) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xf45e1258)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xcb58f240)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11ee36270)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x11a804)) (.fork (leaf 0x17226444819) (leaf 0x63e))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x108e0a264)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xdf5b724c)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x133e604be)) (leaf 0x1fe3dc7787f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 28 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 10 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(prev h 34 5 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 19 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 7 6 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 5 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(pinD h 1 0 (by decide))⟩,⟨(up h 76 [68, 92, 12] (by decide)),(finish h)⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 25 3 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(prev h 37 5 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1021e430841) (leaf 0x14785e))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x12b826)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xc3d802fe)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x118e2a26c)) (leaf 0x1e23bc768d1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23a4688c9)) (.fork (leaf 0x16e25c49817) (leaf 0x15787e))) (.fork (.fork (leaf 0xb215c24819) (leaf 0x131832)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xdadae24a)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x13d84a)) (leaf 0x1fa3d46e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x19231c24847)) (.fork (leaf 0x15a24446885) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xf85e93d0)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xd1d9c336)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x124e42482)) (leaf 0x1f23dc7a879)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xb8d6a2d2)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x10ce12422)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x128820)) (leaf 0x1822f458841)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x13b66f280)) (leaf 0x2023fc7c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(prev h 5 5 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 29 7 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 24 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 12 2 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 70 [72, 66, 86] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 20 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 33 3 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(prev h 2 4 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 26 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(inc h 39 6 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x73)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xecdd23a2)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xc157b2f4)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1c220430821) (leaf 0x11562326a)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1e23b4588ad)) (.fork (leaf 0x1aa2d44c895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x130830)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xd8daa248)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x108175) (leaf 0x12c651278)) (leaf 0x1181fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3185309611021c41006) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xda1342580d) (leaf 0x12d82a)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xced96242)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x121e3c272)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xb65652c8)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x10ae0e264)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12781e)) (leaf 0x1822fc5e8b1)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13766727e)) (leaf 0x4007f8fa1dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 17 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(inc h 28 7 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(inc h 35 4 (by decide))⟩,(bitC h 60 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 6] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 8 6 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 32 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(prev h 1 6 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 25 7 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 38 5 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xb21240c809)) (.fork (leaf 0x10c181) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf15db3b4)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xc7d8830e)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11c63126e)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x119882)) (.fork (leaf 0x1b22844c895) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xf21842c819) (leaf 0x106605408)) (leaf 0x1c23746c8d1))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xdcdb2362)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x130e5a4b2)) (leaf 0x1fe3ec7b8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1d638c35863)) (.fork (leaf 0x15e27c4780f) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xfadee25c)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xd45a1246)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x108a0f) (leaf 0x126e4648a)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xbb56f2dc)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x10915d) (leaf 0x10f617268)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0xe75c7250)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1428d4)) (leaf 0x2023f4788c1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(bitC h 63 0 5 (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 18 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(prev h 6 6 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 30 7 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 24 5 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 36 6 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 21 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 10 3 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(prev h 33 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 3 2 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 27 2 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x2023c4708c1)) (.fork (leaf 0x1fe2043f87b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18220420831) (leaf 0xe7dc838e)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xbc571238)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x110e1a268)) (leaf 0x3e8770ec1d63285506a)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x2023fc4087f)) (.fork (leaf 0x1a625c4a893) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xfbdf025c)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x820c414811) (leaf 0xd4da2342)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x128649276)) (leaf 0x4007c8f61e83605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x11e22c0780b)) (.fork (leaf 0x12622c42883) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x12c828)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x120890)) (leaf 0x15a2ac4582b)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x11d633270)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0xb155b2b4)) (.fork (leaf 0x1722644a819) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x107607262)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x12681c)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x13e84c)) (leaf 0x1fe3ec7787f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 128 [120, 112, 96] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 15 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 3 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 27 5 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 21 5 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 8] (by decide)),(prev h 10 4 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 34 3 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 85 [86, 69, 21] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 31 2 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 76 [74, 92, 12] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 24 7 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 127 [125, 119, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x7f07e)) (.fork (leaf 0x1021fc3c861) (leaf 0x14685c))) (.fork (.fork (leaf 0x107145) (leaf 0xeddd4254)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xc1d7c23c)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x11662526c)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x16e2644b893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x101dfc260)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xd95ab354)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x12ce524a2)) (leaf 0x1fa3ec6e8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x10218420821)) (.fork (leaf 0x13222442809) (leaf 0x14d86a))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xf75e725a)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0x122894)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x12363f272)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x11b886)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x1338b6)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xe25bd24e)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x140850)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 17 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 5 1 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 29 2 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 23 3 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 11 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 35 5 (by decide))⟩,(up h 126 [125, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(cycle h [16, 32, 48, 64] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(inc h 20 3 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 32 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x43)) (.fork (leaf 0x1fe1fc3b83f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xca13424845) (leaf 0xeb5cf252)) (leaf 0x1d2364648c7))) (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xbed7623a)) (leaf 0x1151a1)) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x113e2043e)) (leaf 0x1fa3c4768ad)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x1f23645c899)) (.fork (leaf 0x13a25449885) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xba15429815) (leaf 0xfe5f525e)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0xd75a7248)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x12a64d276)) (leaf 0x3f43f87d8f21d43685d07a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x420740c815)) (.fork (leaf 0x3105208c11021441004) (leaf 0x14b866))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xf4de23c2)) (leaf 0x3d86f0d81ae3184b056))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x121892)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x11fe38270)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb4561234)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x10960b414)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xdfdb836e)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x134e6227c)) (leaf 0x1fe3bc6f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 63 [59, 31, 127] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 4 2 (by decide))⟩,(bitC h 15 1 4 (by decide))⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(prev h 28 4 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 22 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(inc h 11 2 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 34 7 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(cycle h [10, 12, 14, 16] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 19 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 31 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 25 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 37 7 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x9211404805)) (.fork (leaf 0x3004004087e0f81c030040) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xf05d9256)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xc4d82302)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0xda19431825) (leaf 0x119e2c26e)) (leaf 0x1e23bc688b1)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1c237c6e8db)) (.fork (leaf 0x1b22644b895) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x105603262)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x12fe5827a)) (leaf 0x1fa3b45e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1aa34c2a853)) (.fork (leaf 0x13a2344280d) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xf95eb25a)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0xd2d9e244)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0x10716d) (leaf 0x125e44274)) (leaf 0x1f23d4748b9)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xba56d2d8)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x10de14266)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xe5dc4250)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x13be704de)) (leaf 0x2023fc788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(low h 64 [63, 62, 56, 48, 32, 128] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 18 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(prev h 5 7 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 30 2 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 24 3 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 36 4 (by decide))⟩,(up h 126 [118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 20 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(inc h 9 7 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(bitC h 53 0 3 (by decide)),(inc h 33 5 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(prev h 2 7 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 26 6 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 15 3 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(prev h 39 7 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x5602c)) (.fork (leaf 0x1021fc3785f) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xe95cb252)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xbdd742e6)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x112e1e26a)) (leaf 0x1fa3c4768e5)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0x1722d44c895)) (.fork (leaf 0x1a626c49883) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xfcdf23e2)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xd5da4346)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x12964b276)) (leaf 0x1fe3f47d8eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x13e23c0f80f)) (.fork (leaf 0x14621441803) (leaf 0x14a864))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xf3de03be)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xcad8e240)) (leaf 0x17a2c45688d)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x11e635468)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb355f2bc)) (.fork (leaf 0x1b22e44c889) (leaf 0x2bf))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x108609264)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xdedb636a)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x133e6027c)) (leaf 0x1fe3dc778bf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(filled h 21 (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 16 3 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 3 7 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 28 2 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 21 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 10 6 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 34 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 19 3 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 7 5 (by decide))⟩,(up h 86 [88, 94, 70] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 31 4 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 0 7 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 25 2 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 13 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 37 5 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1021f430841) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xae12423807) (leaf 0xeedd63aa)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xc3d8023c)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x11862926c)) (leaf 0x1e23bc768e9)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x1c2364688c9)) (.fork (leaf 0x16e2644b817) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xf21642b849) (leaf 0x103e00260)) (leaf 0x1151df))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x12589a)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x12de544a6)) (leaf 0x1fa3d46e8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xa213424845)) (.fork (leaf 0x19a2b44688b) (leaf 0x14e86c))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0xf85e925a)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xd1d9c244)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x124e42274)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb85692d0)) (leaf 0x1ba2844e81d)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x10ce12266)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0xe45c124e)) (leaf 0x1822f4588a1)) (.fork (.fork (leaf 0x104a07) (leaf 0x13ae6e4da)) (leaf 0x2023fc7e8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(prev h 17 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 5 5 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 29 6 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 23 7 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(prev h 35 7 (by decide))⟩,(up h 126 [122, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(inc h 20 5 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 33 3 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 2 3 (by decide))⟩,(up h 78 [80, 110, 14] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 26 4 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 14 7 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(prev h 39 5 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x78070)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1458da))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xecdd2254)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xc0d7a2f2)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1c220430851) (leaf 0x114e22442)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1822f4588ad)) (.fork (leaf 0x1aa2644a885) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xee1642b853) (leaf 0x1005f925e)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xd85a9350)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x103175) (leaf 0x12be50278)) (leaf 0x1161fb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x14226410819)) (.fork (leaf 0x14e23c43883) (leaf 0x14c868))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xf5de43c6)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xce595242)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xda1ac3184b) (leaf 0x12163b272)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xb5d642c6)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10a60d418)) (leaf 0x1d2394718c5))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xe0dba372)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x136e6627e)) (leaf 0x4007f8f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(filled h 55 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(prev h 4 6 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 48 [40, 64, 112] (by decide)),(prev h 28 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 22 7 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 11 4 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(bitC h 57 0 1 (by decide)),(inc h 35 3 (by decide))⟩,(bitC h 60 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(prev h 19 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 53 [54, 49, 37] (by decide)),(inc h 32 3 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 1 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 25 6 (by decide))⟩,(up h 114 [113, 116, 98] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 13 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 38 4 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x11e21c07807)) (.fork (leaf 0x10a181) (leaf 0x148860))) (.fork (.fork (leaf 0xd216424847) (leaf 0xf15db256)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xc758730c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x11be3026e)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x119802)) (.fork (leaf 0x1722844c895) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xc216424819) (leaf 0x106605262)) (leaf 0x1c237c68861))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xdcdb224a)) (leaf 0x1fa3045e8ad)) (.fork (.fork (leaf 0x10c177) (leaf 0x130e5a27a)) (leaf 0x1fe3ec7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ce38c33863)) (.fork (leaf 0x12223c4580f) (leaf 0x150870))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xfa5ed25c)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xd3da0246)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x126e46274)) (leaf 0x1f23a46c879)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xbb56f238)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x10815d) (leaf 0x134838)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x1021041f821) (leaf 0xe6dc6250)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x142854)) (leaf 0x2023f4788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(bitC h 63 0 4 (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 52] (by decide)),(inc h 18 5 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 30 6 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 24 5 (by decide))⟩,(up h 112 [111, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 36 6 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 71 [72, 69, 7] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 21 2 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 10 2 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 33 7 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 3 2 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(pinD h 27 0 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x4e01c)) (.fork (leaf 0x1021fc3b85f) (leaf 0x1438d6))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x1298a2)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xbcd722e2)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x111e1c268)) (leaf 0x1e23b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x19231444885)) (.fork (leaf 0x1a62cc4a893) (leaf 0x152874))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xfc5f13e0)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xd55a3344)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x128e4a276)) (leaf 0x4007c8f61e83a06c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xda1341680d)) (.fork (leaf 0x14624c42883) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xf35df258)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xc9d8c240)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11de34466)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xb255d2b8)) (.fork (leaf 0x14226444819) (leaf 0x2bb))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x132834)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xde5b524c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x13365f27c)) (leaf 0x1fe3ec6f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(filled h 13 (by decide))⟩,⟨(up h 63 [64, 59, 47] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 27 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(prev h 21 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 10 5 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 34 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 19 2 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 7 3 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 31 3 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 0 5 (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 13 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(inc h 37 4 (by decide))⟩,(up h 127 [125, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1021fc30841) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xee5d5254)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xc2d7e23c)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x11762726c)) (leaf 0x1131ef)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x16e2644b887) (leaf 0x15687c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x102dfe260)) (leaf 0x3bc3f86f8da1ac3384f05e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xd9dac356)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x12d6534a4)) (leaf 0x2023f45e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x620b414825)) (.fork (leaf 0x15a23445885) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xf7de825a)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xd0d9a244)) (leaf 0x1131b1)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13a8c4)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xb7d68236)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10c611266)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xe35bf24e)) (leaf 0x1822f45c8a1)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x13a66d280)) (leaf 0x2023fc7e8f9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 17 6 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 5 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 29 4 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 23 5 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 11 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(prev h 35 6 (by decide))⟩,(up h 126 [128, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 70 [69, 66, 86] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 20 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 9 3 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 26 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 14 5 (by decide))⟩,(up h 96 [94, 92, 80] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(inc h 39 4 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x64048)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x12a8a4)) (leaf 0x1d236464849))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xbfd7823a)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x1c220430859) (leaf 0x114621440)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1c23745089d)) (.fork (leaf 0x16a2744c895) (leaf 0x154878))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xff5f725e)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xd7da834e)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x13c848)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x13a2540e815)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x19616c2580b) (leaf 0xf55e33c4)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xcd593242)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x139842)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb4d622c2)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x109e0c416)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xe05b9370)) (leaf 0x1141bf)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x13f84e)) (leaf 0x1fe37c5f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(filled h 35 (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 4 4 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 48 [44, 64, 112] (by decide)),(prev h 28 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 22 5 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(prev h 11 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(pinD h 35 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 5, 101] (by decide)),(prev h 19 6 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 8 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 1 3 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(prev h 25 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 13 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 127 [111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x5a09406805)) (.fork (leaf 0x104181) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf0dda256)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x10a127) (leaf 0xc6585308)) (leaf 0x16e29c51887)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x11ae2e26e)) (leaf 0x1e23b4748b1)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023e4788e9)) (.fork (leaf 0x1422644b819) (leaf 0x158880))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x105e04262)) (leaf 0x1c237c6c861))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xdc5b124a)) (leaf 0x1fa3045e8b5)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x13065927a)) (leaf 0x4007e8fa1e83b06e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1b634c2d853)) (.fork (leaf 0x15a2344280d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12e82c)) (leaf 0x3b03e06c8d61a83204c058))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x123816)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x126645274)) (leaf 0x1f23d46c8b9)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x11c888)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x10215d) (leaf 0x10e615266)) (leaf 0x1e23a464869))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xe65c5250)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x13ee764ea)) (leaf 0x2023f47c8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(bitC h 63 0 1 (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 18 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 4 (by decide)),(prev h 6 3 (by decide))⟩,(up h 83 [81, 91, 67] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 30 4 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 24 4 (by decide))⟩,(up h 112 [111, 108, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 36 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 33 6 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 26 7 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(prev h 40 6 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x5b036)) (.fork (leaf 0x1fe2043f83f) (leaf 0x144858))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xea5cd252)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x11d88a)) (leaf 0x3403005089e13826048020)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x11361f43c)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1722dc4c897)) (.fork (leaf 0x13225449885) (leaf 0x153876))) (.fork (.fork (leaf 0xea1642a853) (leaf 0x12f8ae)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xd65a5348)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x129e4c276)) (leaf 0x1fe3f47d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x19e23c2780f)) (.fork (leaf 0x3105209411821441004) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xf45e13c0)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xcbd90240)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11f637270)) (leaf 0x1f23d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x11a884)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x108e0a412)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x13466127c)) (leaf 0x1fe3dc6f87f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(filled h 26 (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 80 [79, 78, 76, 72, 96, 16] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(prev h 28 3 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 10 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 34 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 19 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 7 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 31 6 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 25 3 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(inc h 37 6 (by decide))⟩,(up h 127 [123, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x20220430841) (leaf 0x1478de))) (.fork (.fork (leaf 0xce12423807) (leaf 0x12b8a6)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xc458123c)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13783e)) (leaf 0x1e23bc748d1)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1578fe))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x1318b2)) (leaf 0x1c237c6e8d1))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xdb5af24a)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x13d8ca)) (leaf 0x1fa3d45e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xf21a42c849)) (.fork (leaf 0x15a27446885) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xf8dea25a)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xd259d244)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x125643274)) (leaf 0x1f23dc748d9)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xb956b2d4)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x10d613266)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1288a0)) (leaf 0x1822f450841)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x13b66f4dc)) (leaf 0x2023fc7c8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 5 6 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 126 [122, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 20 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 9 6 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 33 4 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(prev h 2 5 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 26 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(prev h 39 6 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xf3)) (.fork (leaf 0x1021fc3e879) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xed5d3254)) (leaf 0x3943a86d0ce1963084504a))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x11e80c)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x115623444)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x1aa2744a885) (leaf 0x15587a))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x1308b0)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xd8daa352)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0x10a175) (leaf 0x12c6514a0)) (leaf 0x1fa3ec7a8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xc21741081d)) (.fork (leaf 0x13222443885) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xda14426845) (leaf 0x12d8aa)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x1561ac1d82b) (leaf 0xcf597242)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x12263d272)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xb6d662ca)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10ae0e41a)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x12789e)) (leaf 0x1822fc5e8a1)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x137e6827e)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 17 4 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 28 7 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 11 5 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(prev h 35 4 (by decide))⟩,(up h 126 [125, 122, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 53, 85] (by decide)),(inc h 8 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 32 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 1 7 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 25 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 38 6 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1322240c809)) (.fork (leaf 0x12621c42883) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xf1ddc3b6)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xc8589310)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x138840)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xb0559232)) (.fork (leaf 0x1422644a819) (leaf 0x2b3))) (.fork (.fork (leaf 0xf216424819) (leaf 0x106e06262)) (leaf 0x1c237468861))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xdd5b324a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x13165b27a)) (leaf 0x1fe3ec778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1021f43c875)) (.fork (leaf 0x1422444788d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xfadee3da)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xd45a1340)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x13b846)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xbbd70238)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x10fe18268)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x10210418821) (leaf 0xe75c738c)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x141e7c284)) (leaf 0x2023e4788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 18 6 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(prev h 6 7 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 76 [74, 80, 12] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 24 6 (by decide))⟩,(up h 112 [110, 104, 48] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(inc h 36 7 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(up h 72 [71, 70, 80] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 21 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(prev h 10 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 3 3 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 27 3 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 64] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(inc h 41 5 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35ac4c04e119c22382c4ac4e119c22336c4a44e119c1a384449c4e0d9c4e38344934e27923e2484710ce21100e11cc23c8805009a202a710c04900a2201423b880a9c37387c70d8a129c3f28146f58a069c37386c70c8e15140227b47128e1f134226244c5897712d602344b04e1f9c2e386c7068e1119b638547058a011c4a280c4f48e2313aa26ec70f8927127238844a4895912d938964f789ed10b62642711c9ef13da270c43089c49c4338347088cdb1c1627bc4f689bb137a26a44d5899d130e387c4938939129225644b4896112c6031426d88069c3f26ac4d489ef13da247c49080c709ba201a70dce171c3627aa70bc9dd1bc6277a70dce1b1c2a38644ec89db1386271470b896b1316335c4dd8e1d935221744d54cd799ae268270bc9c51386258442b89629c33385470c89709c2b3854705895a9c2b385466d894a9c2b384470a893a9c37383470d4e119c1a38444944e0d9c1a377c48a4e0d9c1a384c70488ff120223d447b88e711a6233441a88ce9c37386c7088e151c32382c66d89c119ae26844df89ab135224a449d894b12b625c44c5896b12da25844b18959129224e4493891f1242032c26f880699af38647068ddf1c22385466d8e0b1ad6335c707896f11fe262448a89a31252261449d896b1296256a70cce191c16257270cce1919b6253270cce151c3224f270ace111c2a24b2708ce111bbe245a708ce0d1c222412706ce131c1a23a2709c8e11bba238a707ce0f1321386e70d8e0b19b6386470a8ddf1c2226944d389911ad6262466b896f12ba253449e892d122e240c707c8f5107e23da66bc99112c221544b14d6b932225dc42c89789c37386c70a8e191c16336c6ef8e0d131a263c4bb89791ad6245c496893d129a25744b7897112c2256c4a5893b1252245466b88e911fe023c47a4cd791c2335c4714d6b9c223834481890511ee23a46b588e29c37386c7058cdb1c3238546ef8e111c1a38244b9897512c225744a6893d125624b448f89171206241447a88eb002623344694e159bbe385448c4ddf921a377c4874e1b9c16386c4af4e0b92a237a44a94e1b99b6386c4a74cdb928237844a14e1b9c32386c49f4e199c3238544978931123e24644868cdb121d386e70d8e191265386e70d8e0b1239386e70d8e0f1215386e70d8e1311e5386e70d8e1711bd386e6658cc9119538667058e151235382e7078e0b1211383e7098e0f11e1384e70b8e1311b9385e6648cc7119138567058e11120d382e7078e0b11dd383e7098e0f11b5384e6638cc5118d38467058e0d11d9382e7078e0b11b1383e6628cc3118938367058e0911ad382e6618cc1118538266608cbf118138167028c849c0f320c702c81d190137e66fc8b629c0737e45b04e019bf22d7a6ffcdf916b937f66fc8b5a9bf72d646fcc81316ad37de004887d001537d6004887b001537ce0048879001537c60028877000d37be0028875000d37b60028873000d37ae0048865001537a60028851000d379e000884f00053796000884d0005378e000884b0005378600088490005377e000884300053776000883b0005376e40f8815105d376640e88131059375e40a881f10553756409881d1051374e380800a9ba31bfc0054dcf8dfa002a6e6c6fb0015372e37c800a9b931ba40054dc78dce002a6e2c6e50015370e370800a9b831b7c0054dbf8dba002a6dec6db001536ee36c800a9b73002c36b80089b6f19fc0034db58cfa001a6d9c67b000d36c632880069b5f193c0034dad8c9a001a6d5c64b000d36a632380069b4f19140034da58c86001a6d1c641000d368631f80069b3f001c31e80049b3b18b40014d9b8aaa000a6ccc5530005365e2a880029b2b14940054d938a46002a6c8c5210015363e28f800a9b1b14740054d8b8a36002a6c4c5190015361e28b800a9b0b14540054d8389ee000a6c0c48d000d35fe24580069afb12240034d7b890e001a6bcc485000d35de24180069aeb11fc0014d73800611f40004d71800611ec0004d6f88ca000a6b6c45b000535ae22c80029ad30d8c0044d6786c200226b2c35f0011358e1ae80089ac30d6c0044d5f86b200226aec3570011356e1a180089ab30d040044d57867e00226aac33d0011354e19d80089aa30ce40044d4f866a00226a6c3330011352e19880089a930cbc0044d47865a00226a2c32b0011350e0048329001535060048327001534fe0048325001534f60048323001534ee0048321001534e6004831f001534de16a80049a6b0b4c0024d3385a20012698c2cf000934be16680049a5b0b2c0024d2b85920012694c2c70009349e15380049a4b0a940024d2385460012690c2a10009347e14f80049a3b0a740024d1b8536001268cc2990009345e14a80049a2b0a4c0024d1385220012688c28f0009343e14680049a1b001414580069a17001414480069a13001414380069a0f001414280069a0b001414180069a07001414080069a0309ec0004cff84f2000267ec277000133ee0ba800099f305cc0004cf782e2000267ac0fd001133ce07d800899e303e40044cef81ee0022676c0dd000133ae06d800099d301740024ce780b60012672c0590009338e02b800499c301540024cdf80a6001266ec0370001336e01a800099b3008c0004cd78042000266ac01f0001334e00e800099a3006c0004ccf8032) (q (ReplayFast.packedGroup 6 0x33a7d7c8210fda1d543c34fad90421fd43c34fab902203bc1034fa9817a02fc6ea4dab8d9a36ac3644fa7820a392a7d2c125025220927d1c80701a2214c0694fa1900a115c443844e9f133e243b3880e9f3f1d0c44e873c9f3b201c02380d09f37206c7b0873d0e7e1bac3848dda9f3318d431d826d10313e5e6ad8dd89f2b1d04456873e9d771a3c75d4f93856e37527c8c78f07ca208a7c7c37f07a13e3613788189f171e144104f899daa0ebc4104f8781ae201a7c2c8210cea3dba7c1c77d10413e060d9880e9eff0f4c4104f7d903208741364f7b85de0b8c17586c91ef318d440c4f7790461fc43ab85cb0fc13a6e1c18e9b10413dd6405880701a6070c0b44f738cba19546eb4f71901605940b68cf11ac637627b7c8210de61df27b6c0cf100d3dae034805f1ba93da6389881a9ecf08f440b4f658852081a7b1c1e3041d3d8638e871b1bb53d7e36486cb0d161a746eb4f5d8362203a7adc1e304153d6636488b50da13d5e40284710bee11327aac4211ea7078c1044f51821620227a7c14710113d3633a8f4b8586205a790cf2110113d2641087ed1c8138fe41087ef1c7d3d067a08c089e7f3cfc62b4f479e82302a7a2cf4118193d0e79f8c589e8330146f78c069e7f314c6fa8c549e2b3c5460e4f3d9e2a307a79dcf1518413ce67828e449e6f20843fc877d1e6b1d2c3a68f3383422032798c80902fa3912797cdf3066d3cb60db880e9e2f16842d2880f1e2e2032795c80d07020682794c14910113c9e31886c89e4b090440b4f23856a0ab46ea4f218dea052268cc8231a32346c20c4f1f82ae0d9c0b34f1d901605b40e58e4a9e371a0c3448dd69e33203478bc1871c953c5660c8df118353c4e1c48f118ea22032787c5bb02ae202a786c81101e6081a6aec80b1aba35940b54d5f9016357c6b3816a9e170d544044f098f062082783c69f1bad3c160c088089e071f7c4114f019c56126424b80cf008a201277fc8230fb636d43f04efd9aae3762774c5c30b6e3ba277dc4710c453b8632b8ee09df3202477bc3531deb00c40a24ee39dba07940ee81e31dc53b8641187e70cbe3b82779cd771bad3bc66d78dd69dd3201c07782069dc73b8c7744eef8b82202a776c6991bad3bae40785691d6f14e42ca4ee99dd2039c2e188069dd32024774817d0b82202a774c5b7040d3b9e6eb856b0946164a771c8230fce1d2c407875703f607e477187830f0a22bc40b88230fce203c3ab866f0cda197c32b8ee70fbe1a646eb856b0b2612b4054803110113b8e77188230fce1d2c4078757079a206c77487890dd61bcc40488171d6e1e2c6ed85690b2a14e401881469d6f2024411880f0fc21c6c6ed85691d6e1652774c81b079e0f3441187e7101e1d5c33686670cbe195c40b8ee70fbe1f8434c871b0e3a375c6ed856b0b2a202475bc0311d6d3b9e407878d1bae15ac2c984ad015200c44044ee390123b8c4074ee5895a164a771c8230fce1d2c3ab8ee30f0a1bbc40d4ee390461f9c3a58757079a206c37787890cce197c32b88171d8200c471581450a6a06742bf856b1dc3375c34c8edf8f1a1f7a76ec5a30b3620440ee880e9db714f42a08dda9db311544024ed78d321a143674ed58ec21d6440783b510453b4e17782eb0d9218c440c4ed180ce0682767c81b0dee18dc39d4ecd805201b40534ecb901605ac764c1531d8f055c6ec4ec582620d240a54ec39016032c0e1816c9d8319bc3368667014e3afe01888169d7b38ac033857e9d77201c348868d01a63ae602788189d6f202429c81470292219c2e0880a9d6b1c143c887b69d67106c4114eb19bea3762757c2b105523752756c81b0e3a1bac3a04eab834a2032754c41910453a9e1aa83d29d4b18dc31d8817055608a474e4ea38c6e38e415588169d43203c09581b49d3f20843c188b70f013a7612188169d371d3c1c8880c9d3332f46664e97997633326f3cde717c13a566f38bde9d27379c5ee4e919bce2f6a717ce2f15353a3e7178a989d1b38bc54b4e8b9c5e2a52744ce2f15253a1e7178a909c37386c5154e1f9c3e2842742ce1f141d3a0e70f8a0c9d03387c5054e7f9c3e282270bce1713d139f670b89e69cf7385c4f24e799c2e278a73bce1713c1386670c89d69ceb38644ea4e159c2a26e2739ce15136d384670889829ce338444c04e2d9c5a259a737ce2d12c9382e70589569cdb382c4aa4cdb99b6251a735ccdb1289383670689369c4f389c4924e699c4e248a6efcddf1225399e6ef89109c27384c4734e659c262392704ce0911a9398e70488d29cc332fc45f4e5f903e1e4a72ec8150c3d396e40a86089cb320741db4e57903a0e5272ac8130441394e40e81929ca3204c0064e4f9b4a1a046eb4e4d8d921b2c6d288b31bad392e0d4880c9c9306d44074e4783ba06d2722c14d1011390e40e88210e9a0e5a720c8210b4238fe3ab877e9c7b08244084e3b8102019c15780ac9c73205c31a863b1032085411e4e37903618d438b873a9c6b1d2c3a681a49c671c4c38a880b020a05f40b24e31901a019c0d24de797ae379c5ec4e2f951a37945474cd7955a063c5574e199c2a26f470c8cd69c53020c042880f1baa12bc6f68dd69c2b384470a8e289c33385470c898a9c2338b470889689c2b384470a896c9c5b25844b18e2b80d6201c250806f100938a64c3899d133e) (ReplayFast.packedGroup 6 0x45062cb880ea27f1654407513d8b22203a72cced51cb144ee6fb8702a27337ac2934e2980f238a289bcdef0ca544d66ee845ca267105c4115131882a208a897c41d104544b63138818a25737cc3715129889e2012893c16b101544960b6880aa24705944055121841a204288fc20b102144761ea8820a2370f644105119840e204288bc2091021445627a8806a227115c402511188a62012887c0d3100d443606a8806a21709c440c51099bda0a5a883c273103144160688806a207005c4025101802a20126f0cde10901372630c88169b9f373c6e450ff831215bc40750fd8d1e389c36450fb822a05926a4c80b20de05940ab81531a92376287cc80705d63e8a87bc6ef1f1543d63118818a1e71084214882310421d4c3bf50f180ee02046ea50ef9bda1922816c71f0e42209a6e4cdc920c93b5676a902ca1db37d41a24e139c2623f2875ce1311f5415682a8aa0a1d3415455150e7a0aa2a92872cafb15fd438e57d8b00a1c32bec57e50df96422c9286ecb21164d436e5908b22a0a7414c59a50d9a0a62cda86bd053166541468288bfea09f413c613504da09a313a825d04b18bd41268248c66a08b41146455029a052324a823d0471945435682a8aa6a1a7415455450d195f62c0a867cafb1609433657d8b06a1972c8459450c996422caa863cb21165943168298b38a187414c59d50c1a0a2300285fd051180542f68278c28a177413c61550b9a09a314285bd04b18c142d68248c68a167415455550b1a0a62cf2857d0471949387e70f8a26a15b411464650aba0523252854ce1f1451386e70d8a40a14f151429f8ddaa14b04040878dd8a147349c68d80ac9dab0e9c76a8820a143208433685a10f05427e1ba83771bb1427641180b7037a3efc4128d211a4e0de420a509b9c42013c0228819100a17dc34686229d73202c38a87111d72059a84cc80b0e2a1c4475c8164a12f202c0228f70a12b17f438786e2a12711142208826a12300c40198618a11f202c027836d02c942367df81d6a117202405781ad02993a6e74d83810ef9422640382dd01720352843c80d03423cac74d877ca10b2024841c81b02fa41dc405508181e603d4455868f1ee6418e3f59062a0ff203403a8eaaa0fb0f5c410507b8a6614ac6ed4f0b9e16206a83cc3d1104141de3898e090e7541d60be8808a0e71d5c7c550718e76206a723ce47101d41be0b4880aa0db06fc7e0506b9b02375a834c1dd0415419e0ee81e51046203c3ab87dea0cb362c6ed50638d321b32830c5690afd417e1ed8822a0bb196478d4f899f1210443f1505b80ce029a7ccc6351032011c7cc505980c637527ccc6351f32085440c505789a6135c6eb4e758316040c7e04e1988a22012731c1e70ba6203a704c56110353f2e40c82db1f963896123824d1049385e40380b500c603426efcecf102d389e2828509040d388e785880902fa0512707ce0f1331386e70d8e1f9c3e388c7088e2d1c16336c7068e271bbe384c47d88f51c2e27f44f68e71012225da711ce231c2a385c4fe8e251331388e70b89ff1cfa27f471189d09c1f383c6b58e711335383e7078e1311f6377c7138e0d19b6382c7168d6b12f9384e7098e091cc222f445d8e63119a20c44674e179c2e386473989ab135239d44e1885d1389415640d905510162a7c2b08a9ca0ab2a747828a9ea0a7414c4088b3103ca2cba829cb311f662cba828cbfb1bda2ff2827d04f10321a34612504fa09e201c61282ed1845413e6128697184541366258df31899412e62e881b1e16316a824cc631bee3192823cca11f22327a822cc87208a20847898c88a08b321c3a68c88a053323c6489029205b3e244115029a05240b44105043830e0692820c48f1bad40fe40d86f30e8540f676a87571d5140ee0978127104940e65b285f916cd40de5bf8b810c1e1834413503580520512685c7571e1134366868d0b1a0e3fba819c593101d40c66f88dd6a05f15b40c8880ea05b323c1d38c90a05732bc6595029991e3b54648502790420af41e9502590420eac1ea500b80ce402a811c811085a081a810c121023a209280fc22f1049407609181311bb1406e1b48dd8a03310b42138821200b4014411501790160454022816ca02b285408c8a16a02705b4423816a9f93202c7e4816aa023206c7858ffaa01f0b6416f8dd4a01b0aec805c031014d40262268804a00f078c0ee81e51046203c802c7571ff1400e4118f891ff13a7611f88331d393c2e37a8f0b104140061128fff845620927fecddf1c4d3fee3a0881a9fc3201c0228fe09ff31f844114ff7901a061c7d34ff5901a04147e04ff396ca18145b34f959f2a206a7f8c1871c953fbe4038fbf1baa018c06a4fed85c60b9445087b69fb73f6c7ea4feb831a02d40ed4fe9900e3db406980751f7d3f9e25184a91bad3f96710804f1fa93f8e0238fe180e63db27efc7e310453f760c5810103453f6e40c88890c513f6641187dd114a1f8a7ebc73f10353f5631288189fa71f744114fd1912a17ca7d9c1ed1f653f3e4018fcd8c6e1b227e5c81904e220e413a4fc9901620dc0b44fc78b96061c4074fc585fe0c0c6ea4fc3901e1654447858c9f83069c4064fbf816a02e46ea4fbd904219b476a87829f771c5c31a873e9f7304ac08f8dd89f6f20340c381a69f6b07a40f988111f6717344074fb1809e))) (q (ReplayFast.packedGroup 6 0x3ce4420914ea3531b2c6d68e4ca34f17048374e0d858219bc4104e6d97362ed2822cb9b176137ee5b58b829cd739ac5c44dff96d62e2286bd0d71bfd3d067a08dfaa1c7435c6fd4f3b9e76438a85bcacd21c5438656690e0a0ab415455950bba1762ae279fd05515713d0e5248a629e7b29245344e7f943628ca741ca1b147139de73b8e829c1f383c73f50d99cee39fa859d0b31cd739ac86c8f419e823cf479dcf3b209f413c85dd0bb1e863cfa84ecceb21393d0e7a1904ba09642dc824ce0f2091425637890949c1f383c8225069a0d22042709ce131cd943ae8758e0c9ce343ac7384e11a1d6384285ad0eb216946968758e6ca16743ac8594e6ba1d639aa86cd0eb21b13d068758f409e7b43ac79e4f3ba1d63cea827d0eb209d42ee87590ba9e7f43ac79f4f43a1d63d0a825d0eb209542de87590b6a09343ac8245045a1d641127fed0eb1ff942b687590ac9c1f43ac70751a38bb61e728d0c6ad0d55467e3568512a33b1ca4393519b8e5218828ccc7290c15465e3948566a32b1e5c3ca519383ea10f28c8c1f50775463e0fa83a0a31b0c4417e518b862202228c4c37d0269461e1be800ea30b0df4111518386fa0dca8c0c3eb05f145fe1f5839aa2fb0fa40ca4e1587d2030a708ce111c2942d670890b49cdb38444d94e719ce239b27fecffd135d42b685689ae9c1b38344d74e6d9c1a26d2707ce0d1c1d42be8578caa9c0b31e470250b9a17231c2716ce2d18e142fe85f8e6c9d0f3a1c736517ba17e30da8bcce87186d379e5e08de6a1d32f048745177977e43a28bacb95175145ce5c98ba8a2e32e545d54df99bf22df2863cdf916f5436e86d8b7aa19b43348634f479e8e431a862d0cd218945be7a390c4a2db2b1456e516b95862b728b4cac515bd39865618ade9c5f29cc7174e6794ea38ba85eca752179386e70d8a5a9cfb386c52c4e159c2a39f2739ce731cf942d670a90b49cd339cc85a4ffd9ffa2652706ce0d132942b670690ac99b732b46594e65919a3992855c8cd215539be46790aaa09b413463750c1a18239ba736d0c11871382e8608c32a0a341446184e6fa0a230d2706ce0d12f938467068e109ffb38347fe50af993a42ba823cc9b208d381663f8e049c0f31f470350b9988a42e2716cc43217142fe5f990be9d0f2fc485f4de797aa379a874cbd31bcd3a565e88e94a1cf2f3c74a4e93979a3a4a86acbcb1d253a465e48e90a1a72f1c74850b3a1662e12735ce6b16d942ce7358b689bf32d546fc50db96a637e2701cb511c05414e5a78e029c032d347004dff969637fa6fecb491bfd436686c8dfc9bf72d146fe4e6b9cd637ea86cce6b168d431e58f90c6a18b2c7486350c996364322861cb192191432e58b90caa1632c5486550dd9626437286fcb1121b93d067a090dea1af2c3486f4e6b9cd6435a7a0ce6b161d433657c90cc9e8f2bdc86650cf95ea433a7a2caf3219d434657890d09e2b2bbc86850e395da438a872caeb21c53cf679e90e4a1c32b9c8724e6b9cd6438279ecae91cd739ac5654f3b959e39ae7358ab0a09f39ac55a4e2f951238ba85eca8b1c5d3a3e5438e8e9d132a147474e8d95063a32745ca811d1542ee85d8e88a0ab29f47444e6b9cd6415285dca7f1cd739ac5304f3f94ca39ae7358a469e87292c735ce6b1461412e51a8e6b9cd6286285bce6b14393a164fd8e849d0727e47414e8193ee3a0a824d0491d0139fe4f98e809cd739ac73f50499cd627d273ec9d31cf942d64e88e7c9cf7273c73d4e79939a39ea822d0451cf139de4e48e789cd739ac73b5045939639ae73589ac9c1f39ac4d84e119c22383a738ce711c1d39ae7358992a15b265c735ce6b12f53ff6735897e9c27384c7fe50eba1d63ff274bccb71d2d40a665c8e969ccb22ec73250ab917a3992702ce052155381e70390289c0b38148564e079c0e411285cd0b9216941368269048a17342e485b504da09a412a85cd0b91e8541368268f3ea173312485c504d988e413285fd0bf2175430686090bca0a3414482750bfa17e3cea860d0c11e7941468288f14a17f42fc60b50c1a1823052828d051182542fe85f8f44a18343047a35051a0a23d0285fcbf9217d43065fb90c0a0a32fd48284dfb968637ea863d0c72161432686490c2a197432c86250dda1ba436286fd0df20a5435e86b8b0b21b5438657290e09c5f38bc8594e8f9d1e434a746ce8d21a93a2e74590e69d133a248745055a0aa29ec7434e7f93e239fa73bc9c71ced38367068e2c9cd739ac7374e0d9c1a382a735ce6b1cd938367068cda9cd739ac49a8e6911f2399a732ce651cc223428b3c66b102d3a6665a8e99196232bc6568e971972220c65b509d83a2427284ac52f212941de83b881a9ebf3b5c7af4ed385c63b4a87dd0fb1015410e821880ca0cf078c83350998e2642627eecfdd1019406621790189f4f3e9c4064fbb9f76206a7b2cf6510213d6e7ad88109e3f3c7c4054ea79d4e2082762cec5101138e631b8e389f131e3c7c45165834a20327cfcf9f10353f467e888109eab3d5440851639be20b5a6f2cde50aad45862a7880aa2bf1d0c40d515d8be620428adcde309f145660b3880aa2af08fc40b515587a220828a9c7db104545463ec8822a29f052c404514d828a20228a5c58f101d45263bf8820a28f1e1c41051458afe20328a1c58d101d) (q (ReplayFast.packedGroup 6 0x61c0eb81d9242205540a88157100a484c67f92271bb2045c1c98d4f1a8e352c72591231c56026404b808d1c423c947c091151a463ea2913c817101e473480f807d0122024c412922722ae354c6a88e48a44f09fc13e86c91b56418c40c865f08e247fa8ebc65723c533fe405880d101e061c908880503b2055c0a8815503ae481c0738cff23ae392c715808d222a473471084711bb2448c1b58818a3af203c0c3811723ae376404991cc99ff208c406880f030e07640ab815102aa075c9038817017e02f479191d71c9601c40468fa907663e028ebc823101e061c40b80f101c6045c8eb8dd90762473480f8e47226233ac0488d5319fe455a909c80d101e061c76392131d55488e63a909f18e5483e1b38dd8a42702348e6520d90162084408880902fa483440692131dc64482909c80d01ce170c403520d90162044404817d241a44840ee92129f0b02b490b8f85102d40663468818a427202490692131022202c0be9121223221a441181051042203c3ab8f091f163c2c457881700624532909c811101605f489081dd1016041441088111e6a019c403817d22424464347881b10160414410874d0e963f048f888691046398c909880f10d2208c73187571016041479a8e2b0e9a1d2c7e0874702fa1e7c80c81bb031e3d84892913f1b0e388482bcd8f0a72444c0198e44a4272084411880f0eae041490d88170062388c71f8f4d1dc202a475bc5731dc948364048811241a07744088eb701ce03cc07880e31036201c347880b020a05f4410921b102e00c47118f8324263d3432f91fd2432061c40c87110c6a1edc36685c31b6a392c90890571c56483c4024eb790160414410874d0e963eda906c8111012202c082817d101e483475b92231035489677181bb1f4d488e073880701e61a3c08288212436205c0188e231f161d5c910c1e310453ade40881fb10423cd404b881b1eb720843a5874d1f821d1c407880b10221e7c8038f311eb607940c788230eae3adc7b0520d9012483440d921f901e2044073880701e61a3c07880e3101604140be88212436205c0188e231f063e2c7a687570eba47f490392191032453438886351e7a1edc90286cd20e2457c6fb8d5d1b6a365c90ece5f0e4a46743cc51fd8b66201a90cc80b240e205c082921923fa00f4423912702ae054479e814f243a20948108cd91a9e3c9290ec81704fa455c7b382271a9e3b2a906c811101605f4073880701e61a3c08288210e9a1d2c3a48f351f8238ac04b8f31229a33cc7859213241a205c90d881aa41b354c403880b06a23cf47b88e21222a16cc0ab920d03a947f64058105240e205c4059219007a211c893815702a23cf40a78f2f20423b2c13e91fca433202c89191251e3e0dac0aa81512432376290dc6671f99486640b8f3d203e455c12f8f24a42f02b441e80aea42b020415680aca427208432b91491b5a1b3a8fcc18723f23eda8ffc8071bae415c8ff521180da0454725520f88e2445282bd0571bae061c26a81d6a41b136426a8dd6a417009c41252098ae24502903c18b02a60762902c81b0c5e1b346ce915ea40720144038493222a35fc88952019cc644828ffc493222947f680f9156a3e31d2c406806d23e147ee70290aea3f305840ec51c3a38642ba763c80d1f82076408181171d8d47be40c8bc523de47de5b2821716cd47d652f815914b947ce40d842710461e2c38d9018a3e3045479a51ef96de439c5c68bed174245ec5db8e2d23db43548f5cc3f17d2382a782cf05101547a64038fbf22193c067808497100d3cbe1098f2e99d7391c7c08cd319d62092884c21122113a7674e8816a3cf180487751e59dda472a8f1ceed0d9d36be6d78e4ca3c3297c8538a5c99bf203440783df030e3edc725838d071e3ee47968e4919be349c6ea51df98ea31cc1bd91dd86f220928edc8f5006623da8eccaad205e2aba6aaca2f025a28b28d8c38b04323cba80fc227203d4716405815523893bb634e8eeca3a33fcc8e88dfb176641147498e9117de2fac8d851d78206475c6aa8dd8a3af040c77e8e48a3ab11ac76d9160a3a726ac05d89a8a3a32ebc30d8baca39f2e041188b7ea39b3e046ac8f2ca3971b3c45886ca9eef208c41088010eae3ddc3988f8aa39314a42978f609b0f361c6c2913e9de3362476c4d7d9afa3bc28e3c6f31e9136366c6914aa38b00e48ac51c39c2638128e0c8051c32222488951bf8eae40ca8dece4b229e33cc77e4dc9902e11842fb8dc8a07744340e89164a36b20344038063221a33a48b250418936410285dd0931ec144b6804912d2252117c6b78826a09f04148914dc79f06371c784516d904219cc7b74e699a4e3cb279ec35106963762824cc750e4631ca709d04b1c2639e47408a1f20923a0c5268f3d1d1639a47428a231476294c70f8e7d147e29547338a6f1d1245b48278a6b1d1a2b0455e90bb15b22b5456890c5219e434485b90db218642c486f917320a638046fe8b7716e62dbc5c78b8b170e2e945d08b9d21d22ef45dc91b49bcb363c2228d930882424c8168de4a35b205c33988170bee1bcc23091aca043408481d8dd8a36f2e445c69177236d46ee37587531f1546e637587530f1146de5d28ba117762edc8dad0e7236743545f68be9236345ec7058c3f1c59417e2e5905ea35f00ac40251ad8c6637228d5cf051012) (ReplayFast.packedGroup 6 0x25e48a190830a7228b47a78e1304762dfa928c80700ce204407388091046483434888211d8249440ee878b101e1d5c8a38f0b10363afc37986eb0dde202c40b8ddb0e2600c46a3900b055a343c7df8f871c42211440c86350da643d43df8fd7030a15242a390351e9e2014912860122723bb292bc817245b2064318922ca4a3201c40886910f6e227c405817d020a426440d4eb79d6e203a8d9cdff17462ef48738dfb173e2ee48d9520da41a17149285241a14e07528ebd197093e475a928d25110222024906880701ce448440380e71042495440b92410b822032920c80700ce402c15682b523d1495640d863724a94946906882124a2171492052558de641da7d4cfa909aa37bc6eb5253a2a61ccc3694d819afa36048a152418e962034408880701ce019c71a81bd22194946404920d24a2171492050959be64252928c5c11019493e375875d1f15490640d88112482201c033910d03ba203c4108ec1249e078c411524f900e20843ab8fad0de6343405c9243102d49367c188a3228d40d60869034a49717ec877524980623c8c0535247807601044125245985a1a9461752439e46402a89cc5712271490607385c5100d48ee6e791609ac3465472f52299cc6208a906c8211022202c90680f5101205f48908ee31022483407a880b101205f488c912110d2208c40d9049192e329c8148cdb215e398c4f68a7910422d044068ac9202a04140ee8ebf24521d343a391f11e6a3f04030806700e2201c4e18cd723ea06f40c7818b037607044d49127224a2c2438a8e21108e31ec40c8e050d2a3582918d231101e00c415d8e45015248948a184ad010a40c625790311ba9489629d92249ac3201440c8ff315c2387c8ed90b51d0a288c51f91a51cf23a0450f8a3d14ae29bc7448abf15b23d14861905316ee386c717916b22de436c5228a5114d63a3455d8ad51e2a42c47008b73172245c45e18c6d101e1d5c4c8850309f618d45f2915f21ea1c7c3908f610bee424c40b8b99215600c491b8ba51ffa39146b090e921b214e45d68e83145e44fc5dd8a4d1cfe1ddc8738a671e8630445f68e8b20aa2adc8708ad121c6439486f8dfd16de2e346ff8ba1173a2edc5d990d521a62fa45f390bf218242e461f8c41187648ec8285229902220844058809241a206c4068ebf01ea05f488c912110d2208c0ee880f0eae398c7c58f4d245148fe8749234a473469473c8e81143e48e2770c0250152334c7224f4d901a2084411880f0eae451c7a68ecd100a202c08286c5112e3b0436186670d6a3b8421a8071102e454c21b803122fe02a4722914d095a0d441a58e431ee23b2c7e08e21108e1c542b9881921ea450c30185391ec13afe08286f31d7e388a778cef1100948f66be91429de317dc7788f56a0af2ebc1278baca273111c89c51978926127c6eb4d9790d63e32913c4471f413b763c58ddaa41b4834404881b24523b7491385c31019489e2e188111042202c0be912101e61a3c90d8817006204149138e21224644946b18e4519e248da913c8111042202c0be9121246603cc347921b102e00c408280f101c6489c45191fd0eee3cd436480990c6a20642d99218a3fb2084408880b02fa4484079921b102e0414018914d06960d4471180f101c6039c8a38f4d23fa481c90c8ecb246e206438a8d611bee18d490287b70d9a3f54838915f1b6a365c72f8799232e466c2b28d711cb948ce079900c9dbb208476e922910222084406923301e640340f18822a01b202c0be81050d1e486c40b8031229a0d44722834b201a3dc2919c80b101a0414408817d1042077440788a32466448c8928d6310162034408810502fa20840dd81531f8248dc3a688170de6199c8a3522f945e40745165235971a2e845de90e717da45ec7168c3f1c162fa486a8bb717722ebc5d68b9d049e2e1c6ea8b81046e2dfa919d229113220344089229101605f488c8869104620840ee880f1146398c919923500da38ac7108105222a48bc3a687470e921e7c7e090071e06063c7b08d7d2286361482b4d7d9b6e35f2917c80d102248a4405817d223221a4411882103ba203c4519233246a3884715900d222a01b44028105245e211c893815702a648dc40b86f30cce451a91dcc2d185e0c041828dd4a46f00c479e914ca45f2064388922f1022202c0be911910d2208c4068821101e398c8f988a3020a205c01882bb1c4639140549237228d48e651b8e83145e43642c0897921d548de40c8711101e208c35b86351dc2454c87a8d81095a1c743019143244b14e46ed500d901604140be921b102e00c47118e45229a354c1a88ecb108e1c5440c86350d9a1b248af87770f7e1eda91ac899101604144108f351c4205f491a900d102e1bcc8a38f4d1d9a20149129127108e1c549178818a46b0414410921b1d82205c7d680311c4548ce405880d020a019c84c92331e3a0362919c0671c42013c0228819100a1a549158d472463205c917c633245b17dc87a522b8c6a3b043645229901620440be8821100e039c89081dd101e166c406810500ce44340de8e4a9a8f0aec80550918bee42428e6c6310cce1b22796c0f301c6026404b808d24363cb48e68dd91a9e351c7928f6719fa336666c8824a44f2264407881103ba206c4108811224203cc90d85b319ff03c407180f301ce203c406880b240e)))) (q (q (ReplayFast.packedGroup 6 0x17c034881101ce05f4890881b0e2a1c4c9068819009e41bc67d90990216285c70f8107100a0414563880d021203fc6358a79178a1c14385902324e644642128823209249148148cdb187631ec8ed89ed1682264465388a10b5a170c9348b09138a49840ee8f610e463b8c8ec91d323ea07840ab8155216a0abc4078ae119fe15a464c91a51bb23a145228ffd1d7a42bc73c83490752288c73e90d91cee48e4702926f147e38bc5108a4d1ab629548b58a3d14ce2dfc537916f14a23a2c7448a6b156e2afc7468ad115b22aec8728f4515aa437c8618f151bfa414c8588df91c022de45ba8b8f22e249c2939cbe50c762f8a938ca45181e476c4f689910e5a1c8c5f2926f027648946ad80a9145e2dfc0428b8b12f22e9c7a090e916e246cc91a91f7172d49be7a790ed005a49b60128235104949ae40880e710361c540be8713241a2064027906f213204144069267224149a602f80691c56285c70f8805158e203440880e7241a2064027881b0e2a31ac3898a79178a1c14385882320924914731902919b631ec4f68b411322329c45085ad0b861ec43d081dd161227149308fd31ff229144078ae11dc647648e991f502b2055c85a82af0d3239f43b18c99234a38bc6ec8e85181e376c8578e7922d6288c2b48cff1c0a3a048b78a3f1d7a287c52a85850b0648e451e8a6f12f228bc89c8a53149a3a247a08eed14d6299c55f8e8d1d162b6455d8ab71e8a2b5456890c31e2a439482990b121be37e47008dfd16f22dd45b88b91171a45c45d390e9246a2e647b9924aa4cf170c0e18f86a4cb1a8c3665263970208b45bf5261a3e23efc8874f5b9d763c6c806cdef1f7d48ce7108691246548c65c38b9c9c5312b471451818d5e3f6292ec387221133fe855844b1cc935c62e291fd9f7e3ea2919c4f11ed9487e3df86d2a33f392c0e98cef02be3ac48534e159a4e3dfa7d4cf87108a4432920c819178618d47f98be5236534be7b08ffa9b9b00e405b8f869fab1a44346868f1f62206290cc8111dc6448268ac2bf014d47c616d82e71ba948863c59220a427078c411520d8e22206a928c81124a2483440688091a1e448407385c3100d343e0be85c1101548ae6bb913ca41700bc905520da4a24834404922b1a1e204407980e7100e03c407180f510421d243a3874b0e9a1a443d485b30b8a484c405817d020a47c468a8f351f6e20140c78e2b012e026440d8ebf2436486440c863508e2457c36486cd1faa44543b587771afa373489e92251e61343e410922b10122044928920d224206140be925f1016343c2e288069a1f202c40d874700ce3cd471a8111021a04fc40280a7015e343c68e8ce51baa34bc16d88191c6e11d437585b124824582915c8112456039c403920d0d2249444048fa901e603d470a88210b8a202c0be8105240e206c90d88170062467c90f9233114648dc79891fd1a7634fc7108f70a33f202c903810502fa061c0ec8157246d48ae404881124a248343488821224205f492f881b10161edc7a685c5100e48ac6a382e1102e20643798633210548ae4038067102244840be880b1036497c0c2869124aa3b0440b900b242e343c68e8fbf1f0e075c7108845031a2064921863524563eec6f88d2b0da63f546ce8dcb0f7e360c72f87990f36466c8cf8e5d1ae2143a70ac80924a24834408880f1c2a3ea4407818701e6039c40380e30d2220842e285c3101633fc7fb8d152422199c71590ef0bf620127d4c81101ce16cc4034e1590122044928920d0d2244840be925f10163d342e085c5100e061c03381d71c62392c6978d13027e43c40575067975e09445d65213900e1d2c3a692130b8a202a796c757227d47e64bb84ad12f133fe07a880710161a444108cff101e061c0eb8d2f03b2055c0aa881b02f203c407980f5240e1a4441091f91e5a419a68ac8070d2207640eb81551a5e419c68a806105e60bdc70a80c109b23ea2833c6911d56392c689811705e6419c72152519022078c928525f82fa202c389881a9e9b22a43db5251904220449288ee310194946906880924a23d342e2925f00da20140308d1524ba208441188110d221ea40ee880f0eae1d243a3874b0e9a398c405817d020a3f040dd818f224e449471088471032206c8c080f31e1a47cc918518190222084405869110461ea40ee81050e961d347e0817d0376449c8928e21108e206c178922d2302205c21b8031086a389c8068f5aa4bf20843a5874d1e6604142e2880aa4bb20843a5874d00ce3ccc08285c51015496e405817d020a3f040dd91270e2a206a7a6d25110122044411882103ba203c3ab881b0b8a202c75f8f8b1e9a03d4079900c9e9b2024906925110220774411881b0b8a20844058ee302fa398c88c83151e994966405817d00624534798835106963dc44238eca9d6f2aec56a4f4d9042208c407875710163afc7c5817d1e9a4032833d18d073d49464048c97194e40a466d90af104648344109251103631ec8248e051036208c3cf880700ce20440738ec11822491479a810510161c4c636810d100a044450b8a770e962b2471a87490e8e27b44e291db1cc61a445a089910b622c240ee91d3200e419c0de81bb031e203c3e48f611dda3e1c52e84471c42211452290ab10322f0c7f9863517ca43d42fb8817173200c46a3900b242e30ec75b84ad0ee6) (q (ReplayFast.packedGroup 6 0x384415785c324c1384640880e718f6206c0be9119084a208c824902919b6329c67d8067101a44842d68ee3193242bc70281dd15c2203c0ef81e11612013c032880500be01a47159023168222842e185c10f6e4984910878d230a18dc7088f1f224a448c0a9815906d637646fa907b22563dd4762913924d217ec8174e119036013c034805f24c2461431b8067101a476456391f514f227b48ed91d3234a384474290a9138a39e47408a25147e386c717916b22de34246078065100a38ac6369273248a30ec4c8810b142e287c51e8a5714de3a2455f8ad91e8a430c8298df922563dd467f8569148a4514528923914d629347468a6715763a2c56a8ab71e2a2b4485890e51c02437c5bc8dfd16ea2e448b8910f015238a4692897916fe412c5c58f43174e415487090e316e22e1c5d18bbd1bce3dac5cb8b9d17723a545f6917b1c5a30fc7058be921aa3a4c5e28e6d1fe637ea7b5cb7f181e0d4c8fb8f6b178a46ca887c80519fe285c71592451876476c4c88033006200b4012808f02762e5c9338977145a3d045b891b7178a17dc8e08447205d3dd640d8ddb1ec21bb48af512b8de217f48954f6b9ed63dd4130826704893dae13182690489461640b8353006202a46928f25a2ae21ac7924cfda4a22044073880902fa408c9358cfb00ca201440d88190c6a448488c84251046019c406868d03c2077c67e8ee303ba3f6c0348b411142170c2e087b724421e348c282af057e0b147b58fbf102e1b24369910f245a360c6ba850f0d4234ac2348511233639728c2c065100a20647f9882300ce203434685ad16122b8456391d914f247d44f691db23a646947088e852152271473c8e81144a28fc40d8635101e291452a8a6f1d122afc56c8f452186414c5bb8e1b1c5e45ac8b790db0f6e1e3467e8c7b209240a466d8ca7193242bc7028bc300d238ac6369273248a30ec4c88c0f230a2854761912522463b8450f910f02a6055c51e923714a2205c5cb8a6b0bee45d4746902f157647e456a90eb1e2a43648588e831c0229345b98a671d162adc56890e521be37f45b791b7175a34ac17a82fb230646241b88df31a720d3c8a79225026546166078065100a20647f9882300ce203434685ad16122b8456391d923ea27b48ed91d3234a384474290a9138a39e47408a25147e206c31a880f148a29545378e89157e2b647a290c320a62ddc70d8e2f22d645bc86d87b70f1a33f463d90492052336c6538c99215e38147ed8bc300be01a47158c6d24e6491461d8991021603fc0848a17143e28f45288a6b1d1a2aec56a8f15216238045b98b9122e246142fb9241015240bc2b591f9095a451491c8a4d14ce3a2c55b8ad121ca437c6fe8b6f171a2e9c874918f172e46dc5d08bad177a439c5f6917b1c5a30fc7058be921aa2ee45ce8b8716fe34947b58fbf1a56443a8c7cbc3100a20647f98ae1158e20348ec91db23a646947088e852152271473c8e81144a28fc5228a5514de3a2455f8ad91e8a430c8298b771c3638bc8b5916f21b6287c51e8a5114d63a3455d8ad51e2a42c47008b73172245c45c68ba721d2303c3468823248a30ec4c883531e9e334c8c78d091a4e498c88e91b31cae438c1ce839f21c2461c8c6905505ea3d0c7d1904b016e46467288e64a31f334c043808b231e464472b917d223940be7b990ef24d14906032880510323fcc0338ac723b646947088e85215239e47408a25147e29545378e89157e2b647a290c320a62ddc70d8e2f22d645bc86d8a1f147a29445358e8d15762b5478a90b11c022dcc5c89171178649cc4c88031005a0094047813b172e25dc5168ba521d628dc87490d9149a39fc5338f431d16415455b90e115a2438c87290df1bfa2dbc5c69241236e46cc4128bad17022dfc12b82591ed608dc6ec5185902e0d4c01880a9102e00c4033880d0b5a019402f806901fe04248c28e57223a349c7df902f03a6055c6ec8d591e9d40be817819723223d3c8becd591cb1461608480ff073a0e648c2917d1caa3c946928fbf205e074c0ab8dd91ab63d3a817c80d205e394a72ac819100a181472a4cfd90321a34710803f0072426c87a88170c0a0d4c01882bf1ece3c940548cd519fa2092934ceed1ee61b4a933cbaf175a094c12488249cef0d246ec5219901a04147994cfb9022039c0be90231a2a205c40d863721362e5c7ea8c6d223210944119049248a40a466d8c3b18f644845a08ca719f6486445085ad0b86170464c87b703ba2c244e28dcd14f242bc3c6880f15c247648e991f503c2077c7028e77158e3e1c9338f6d20de49a405a80b924de0abc7c9526f93da476c85a8e852152469473c8e81144a28fc0858a17143e28f452b8a6f1d122afc56c8f452186386c717916b22de414c6fc8107100a03fc6a692731322303c05680a7005a009409d8825148a28b45288a3714d629347468a6715763a2c56a8ab71e2a2b4485890e51c02437c5bc8dfd22ea2dd45c88ba51c5225e487590d91cfe3d0c82a90e121c62dc45c68ba1177a379c920836704d60b9c6ec8bc5246949065c88ba5171a2e845de8de724e62f0c92091b716fe34045d64d158062345273bcfd5020a49a4710804f008a20149168817057e402a934c5c124ce449267dc80d020a3ccc72583c52016205c0dd81bd0c6e426c89285c51f0d49ae928880924d6) (ReplayFast.packedGroup 6 0x45345cb802524ce470a92dc80703f6202c08280f30d1e03d492f85c324b60e1440d86370e2a486c87e912721f63b2c16281bb1efe3e9c6ac8097029d48369358807241a170c406520d901249448c1926b100e270c90650fb869e0d24765520d9022497c405920d10320dbc87d88051e82206c0829127202a44642128823209244847319023248a31ac382870b24e640a466d8c7b18762f144f68a7923b62d044c88ca70f42170c2d981dd15922c2440791f524b6070c0dd815702a63fe41c283c3078a0f1c4d48fa71bb233fc6078c99215e3814522914d1dee453c762808f172e356c517897716fe384a69cd01f1e49460e92888171012202c408925f24d6201c2e1880d020a3bda72ec80b02a6040c892519b8d9a22ac3674ec7830e3aac763808d075644746a981b89b03202c08a9211224935ee4038d7b1b0244526bdce2b092635dc6bd8805228604543dd8f331e261eda6bac805100e17dc2388ed91afe4452908c5c30376484287dc80b009643ea6c1d09f1d6546ce7eb87bf0d99443e1d48f7ea2730d1c1d18f7ea3db2e445d290e9248a30ec5c691c317422ebc5d68bbd04a2439c6ec8bed239e47b27b5c6cd0f7e457a8e1cc3b238548fe6f285cf21253cbe1b58f2e9ca32e044368b7ea30f2d9410f8b669caf01847258ce5015935360ee9116a1ff2ab487f8aaea3db2e1c8bd8b9d1c5a2ee48f64e29a34a26ac4d484d91c51484e10b90eea34f456478f81531bb136566168c2f1b1f0c341848dd49c771aec8a94d0fa48a49cc61d8b91174a43a46879235175e38ec5d64f2f869a0e1408b8f2e9a1f30ec93991c3a48a46da71dc2511bb142164bb808312f138a64c88e711c5225da92acbaf10e22eb26bcc6a309f61b327f7c49309c633ee77686cc9c53264473891a512f226a405f8e289ff3208c6ed8f610ec63fe2935d251101249ac4058cfb00ce17044064cfb9022039c4058cfb1fde0abc15b8d709fdf20447f7881b01ce202c7b48d15102e06140bd81831af22e5c67d91db181e02b40538025005204fc09e8143148a28b492a842d0c6e4214379902722aa428c2e08e3aa4ab20147a08a1518f6206c7ca881101ce1a446368a77101627b48148b411322329c61d868d0d1e1a0c92a92730c6e2f144e28fa91932421437686f123c217042d8880d15923ccc7258b09070e474c78c80b9037a42748f4880f1c52445c92290491ec234944bc842519fe2dfc8e18cda9fdf2044073880b19f63fbc15782b71ae13fbe40880e719f635e434890230d1e3db402391211f52446461d880b14ee170440880e7014e02b46078d15102e20147a0868f138a1a345e2881b084a208c824924524e61a0c63d902919b61a445cb8f6918da476c4f68b411322329c4068ac923a607240ee80b9037a070c584880f1c523aac7258a5d12f20f1c1c38111027632647f78a17148a28b48578def1a4a381478d8b7f1c263d3685584491cc935e640880e71a2a205c4058cfb1af2206c7a6842d057a029c31b8143210a1bcc75391552146343c71dcd71070e20327a6c81101ce202c67d8f4d055e0adc6b84f4d902235e440d80e71a2a205c4058f690c6e421437886ed030a291492a8c99187631ec7ca817b03062e5c67d91db1682303c05680a7004a00a409f813d100a28b47a085c1142a201440591e124e631b453b89ed20522644653880d15923ccc7258f13070e1edc7a685c51ae2372c58489c51f5238ec6908d25010a376c8e9818f213a30b45bf897919fe14a43e190490f721f0466d9143215e362c70291611c2611d45e24d799022039c4058cfb1af20abc15b8d709af3202c2e0880b19f629dc564880d1022039c68a8817014e00a44028f41006602b460791211ed2446421288230b6207748e98b092046206c31b9273209249147318c7b2052336c61d8b9718da476c4f68b411322329c2e289c51f52070c0de8a5d1d56392c1e38f13070e044409d8c990f6e42546b88a17145a291485792210f1a3dd469280851c0a33fc5bf89791c262f1423a85f7201244446bc8d8f1b2a3dcc8a187bb0da533ee4058cfb00ce17044064cfb9022039c40c920d1016345467d8817057a0b1434686310da633f440291a7030a3e5490985c11c21484e4088f13078a1edc88b87bf2425469e88c83c50b823846406810d1e6533f640c8475245933ee68a8817103248340538029100a11d4346922ca4d7202440880e724a240a45a08ca702fa448488c9023103631ec2128c3b1046336c922904924e649ac6368cfb00ce01a44068cfd1c221a3c3468ebb178a07747ad8ee3101e2b8464c90af234e3812801c71b2005469e0e48b0900ce20348ec8ac713da476c4e290b51d0a42a48e991a51cf23a045128a3f132247e487590d9144228f452b8e1b23ea29bc85e916b22de0194402804f00d2017c93082af230a3d0486d8c0f016e070c45085c1234e29e47618d4d06ce2914744810b01fe37645288abf142e0d241d48a6b15b23a0c88e8e8d1e8a293472b8abb2186299c1ce8ad520a63a2c8c38f1516ee2adc8588ad11c0243945b990df172237f48b88b6f1ca22e345cb8ba7247d3d065b285ff16cd39466ec8349148a29e415789c523b627b44c8803123ee498c11480a91e9e2dbc5c5807f203a2e9c7288a2f21d239947a08f6a9c23013c67d8067101a017c034881101ce))) (q (q (ReplayFast.packedGroup 6 0x3604716504d9b0241328bccee122f1382e7708e0aa0a33b8482852419bf2287a731cdf91445387e70f8a3ea1f743ec4064e0f9ac633d46ec4fef8582459a719c80723d23efc3488fa910321c6467e4f278d1a3c9a92dc5a7031e061c7e3880f0eae3f9c81950a98e9a0e2441051499daa0efc8a451eb80662022697c81b0e2634ba772cee5101d45ee033910ca05f208432d85a10ebe3a7a7d6c8210dd61d6c7d64f3f9c4211d479f8f6c9dfb208c3ab91529acb359477e51d1901a0e047e051c399fa2012739c0ff02123762822c5f521dd3a468698e9124aa4112677ccef1bb13876715857d243139f670f8a451cf942d68ed90b5138a270c70e8e72a4ab2f0c92a8bc49dc3303c77088171c1a3042770cc0f0cd630426c0c81b18da1c546354e1f9c3e37e66fc88051012285c0898a149bf337e44058a170a6228526fcca151ea2285a8edd1db101139ce8d28e729e8328bc29c8a2ca3ef47dc7a08816a2d3453c4208e449c5f1d5c850521190361c4c908880b02fa202270dc86f223542e686090b9188249148284e2996ca086c5b34cd79f7e0752753c0a7015e347487ecce51ba943ee0398f32a21720646ea91f10496442a763cd2522ad384e4028215220135ee7c6886b221535d628686c89bc3451c3e48f9e9bcb20148898de50a1618e46f04eeb9dd6453a900c5e1240143ce40d842910421bac87952738e2649ca77bc82121460abc7bf5015810e462c1dc52739016041484c5197a44a44fa789cf8b115e3c22840c0b9249147fe4058105211d3cfe1758818a047040c72552299f6a48a2908c89f2421460e1758fb0a423202c40d9099020a2022928c3ab1c9149ae93588070b8a49ac40392510b86203273bc34f1ced4836405836702ae41ba928d26b100e20449288809241a4844405817d0b86460c811911f1e7e20140369219078640d279fc81124a249ac404920d242203cc8c180f5100e1a3c4059023103618dc364865d058a466c0be911f084a208c34e8699243616cc90385c3020a3cfc90791ff21021f143db914d1e26025c90c50819022202c0be92112046447c2128823100e03cc07a868f103618dc3649081101e47e48cd869d0d32465c7a082c5181e412463d902919b6329c90d8c99215e381432e924524e616cc8fa8b090b862b2461d89ef202a041453c8c6d23b6270c5a08991148a3bdc81a914d229e2e5c01980971aea48645e28f130f6e1e2c3dd8f6b0de2184c7ba9225170233fc5178d7b1c2613844d551ff901604147fb91ff1d8e025c7108385029e04ac7b8520f90160d3c1a4920f21f5408e40880f501e6201c347919b0b86202c082817d03f607740f181e52046203c4118f13070a1edc91087bb1036486c31b90fd1ed60b1432e90811e161bc4753914f1ab248947b88e211af535e60dd8e4aa30720449288809101604140be8ef7102d408e4058105102205f490c8fc100da06ec4029127224a211c79f52119022202c0be9119100e170c90888051d9a01b41e29218a42348444038811101605f488c84251046408c347881b224207742d981e10b86460c31b8d7916122b8466b8a7923ea405470f89c323b642d44f68e85144628fc4078e291cf23a0450f8a3d14ae29bc7448abf15922b647a290c31c3638bc8b4916f1682414c6fc81df20924914939902919b631ec61d810518da26446538f4116ee3cfc423836b06ce36048928e5d1bb2070c0dd834913523e9c7e08e2b1e260f141e38a451dee45348a78ee11d8a1edc6078c9914a22e5c019802d011e356c517878d244242bc535917524ce25dc5bf8a371c0a3a348758b8f149a2aec86c8ba514ce2b5473f8bbb1d163c547a18de7156e42c482a8ad11c0243848728b7321c6437c5c58dfd17422dbc5db91c3170e3a545e28b9d08e23bc42fb8f5723a23dd48178ed91b7e35d421f915f0a0640b279fc81908e248b2908c811100e202c0be91212046446421288230d1e07742d981e10b86460c5848ae119ae29e48fa90151c3e270c8ed90b513da3a145118a3f101e38a473c8e81143e28f452b8a6f1d122afc5648ad91e8a430c70d8e2f22d245bc5a090531bf2077c40d9049248a49cc8148cdb18f630ec0828c6d1322329c891912721f6388490881c302ae06ec40289a91f4e3f047a0922d078a0f1c1c28b770086291477b914d229e3b846078c991d96499c5288b97011e40748578d5b14d645d44bb8a2f1c0a2dfc74690eb146e2e3c55d90d9149a2e9456a8e7f14ce2eec78a8f431d16379c85890551e7e38045698b7321ca2e2c86f8ba11bfa2edc5b78e95170e2fb45ce917b176638b474991eaa307202c0828ef7102d48367b4926b100e48342e1880ca41b204490680f501e6460c93588070d1e466c4e1880923b642d44f78e85215203c40718a791016497c9289029168226446538105202a288c51f8e1b24b6447c212881b18f6208c66d92730c6e1c4438a921b1c66170c34c869d20921b2440c8bc518d6449c64c8e2100962b24162865d1ee642bc4028c0f1fde38142d98f4123fe4454584880f15c235fc26a8cd723ea054487d8e2923f242ac4d48e2f1cf2412c707916b1d022884741916f147a294c52790db14ae29c45358a671d123a347458abf15762adc56c8ad515a23d1478a90e5218642c486f90531c0237f45bb8b7316de2e448b891c39dee) (ReplayFast.packedGroup 6 0x3fce7f98e2910094c768818ce71ba94a9e4108667254d4c6e2e1880c9b5b36b46eb4f07985a3c1c617531981de0b847b653178746208a98acb91174a2e9c5cb8e5117153ade7059051187e3ada989ce991c0e411c65453118cd23c9a987c36b1d91416603a9058a61b201c2dd880b009e4afa947c81b0c661c448384d839b06208a749cbb717663a54749928ea61720347e092d320fe3efc85283e703ad4c265f28d6517c54c1e76a87571efd4bf61a992fca60b38948b14ddf9c120d4c6ef53039ea215e479950238316408a97ed2fd10353ec67d88806a603202c40492f702fa04146a99168a5ff1fdc36952fd8c6e205a956ced51e161dc488d52db9042167c96d5109856a0b9c8844f519ea24ab44054cf5831633d440685b5224d337e0748d46a0bf417c7da8cde9a8b039c7604d539aa6448c6a28f70a5f71bcc40b803110114be6704855d22314bde404817d1de94bd6406806d1c214bce5c390d517462eda978c80700ca3db26a6cd4d10213d2e3358f4aa5df208415f92d4a5cb20444109069223e203c0f192e51045384e6f086d2a35f46bc70952ed9bc21b2a975d2ab0ffe4ba631a86c8a5cf382483852e58fde38ba8adc7cb0f92456c81652e3a2d2205a839c7ed20e54a9641092a50cda3e0a798ce451e62382471b880aa5c3208c18391309e273c4c410527f9a62348493f52df9c1205f48ae52dda03e43b296dc8210eae1fc47844fb583da3ed440785d310454aee404802b25754b36966901ca5b3402c40b52d79016219c8ac4f7da44a3df494e4fa59e5206b405751c3805200c48e1881699db061c0eb8ced1f494b5641083531efd47ee01880aa99b7208c66d904923f54b4e406818720864b4683f90589af7123c2489101101935a640c8d631ad235ea93cd279102145464118f0311724542967c7fb0d1e3f32966cdf7244944fe7dc901d227d465e8cb880ea5973b248924d6783b6359c0eb4d3783b234dc0ed52c9973239445cb52c7a242071489352c59b8a3f5a961c3ad05564472827ce090aba202c404804f209d4b0603391fca57f201c7f491f105ce018c8fe5117a556178c9149116a57b20242308463102e4aee1a9914ca573204407a9278a56f428c157907ca4af495c4024f2d826204ac79652b580ce485c67292429e0b20646fb8707246e495a704ce091e093cfe2378f3ea12320247229169229e205c7858667212142ee38f90baa567208c81688270d42454a958c6f320e14abe0578ef324fd398e38a881a9c3f387c52a50b5a16a398a956c531100a046c296880ca55703ac403850701ea20428ebc49323ad496692c8808a4c3498440351a7a34e202a66fc3dd19bd3cfe79f88069caf395c4065237a46e20228ead1d510153d5e0148f569da33b444064f539ea62042942d285104140d681a8808a4bb0acc92e4e759cea203289cd139104146e63f691b89d731c4c75c52398e9a48e28b4d16910114aa644f87b69f533ea44034cff99fe2012953cf83254b1ffc40d52698c6249a2951c1dd101d39565ce8b9f1caa2e627abd1eb00623d5c40b4efb8e2218cc77d4f078d363c1a81cd1872072206277ac809020a3bd2788cf711a96448a7adc68f1eb6201a854d0a91e214a86347910ca53f3b547c887bd253b208c7da8ea899fb20643468cfca537429c8b04e2f9c5e208294cd03510114a5e556818f155d47f68fe88069de7029c68e80aea1ff203c0c390fea4f749ec7799140a52b3b541e08f08a5271d343a58fc09cab2e5c7288dfa9b633b547f38db1101e375c0c381eb1ca94a464078fe722794a3e5f490be9b1b203c3ab8d8d237d3cb6796880ea51b3a5485f8be925174354749925517654a2625884b522254a1e0ae918ca50b1d5432d8f08a37f46fc40752839f2207627f1cfe3100d464e8c98010a203201408680470056085403991009fdf20847f79154a503208415e91549df720642fb8efa9c3b42a470e527f99c2375293ecdc31b0a376a93dd13f1b62450293cc17d223149de6ac8d571d653e4e4038f6d1f0e0ba47df4eb1a2aa346c88d4f7d9daa06bc89e4fcb80fa020403b807b103247c47e580471efa43c28bdc80701ce45ea8c6d1e1231a3ac275bcc3d209b413463b524192ee01e44bc4e819d02490287fd0f11f01432686190c916123c5487f8eb6a17f2fb485f8e0b1f2549d6389881aa3ef195c32f8dd69cb7205c40c82171cb543ee406810d21f5461e8c391f7100949c685f90c11f2730fc716526f945e48945164e538cd6199c7bf4e55894a3e027d2c0b71f4945f634785050d91463652f815f14b949369268820a0cb203c8a088a5227940368068dd69ba7374c832518f90420aa41d28f7e9ec73d8c4114e8585c23db2733c6371035359631d881aa0370d9480d4daf9aee18dc6d786ca99e333c46b252399e160f247c151db8b723d5285cc06d0161383e8928e0f22453606406811521f53b867708d81217147b67708d8123d946de6c08ee1236d343e6c08ee11a1d47be6c08ee123dd48d67708d81246937e66fc91db2471430677090c0a16737e48ed90b2a09737e48ed904a9cfb39f473350bd9cfa42f2875d1db21d539c68ed8e709ffb476c7fe50ada3b642b2741cdf91d0542d685a8e84a34b476c8d24e879dc23a1a735cdf923b639aa79dcdf923b63cea85fcee1217d39fe6fc8e7e9c5b)) (q (ReplayFast.packedGroup 6 0x25e404290309c9f195c72791f6a1fb43f48464fdb81fe042476481511e7a34e2727c8191c9e3f6c6d986cc99cf011499ec8091016041c014933d1aa6391299ec80900524cf29a0c80b008a4d02751c8091e9e219c7945195a32a19e2965c80b06920d3c73992ca99c3013c7c28ef31eda3ea467091f09edf3dbc4105051a6da41427cece09224138e631b8fa91f0e2064388909a9fa7208c7768fd2a207485c03b9248a6f3039c40851539a4a3efa7e9c8231fa6454c3c687651bad3e3e41093771f1e3efa7e5c0291f9602ba9bed21719c249229bbc2af056e3efa726ce4d0d9540c64bb897923f2490481851af9b2a37a478351eda1b2438c73f91ed21c1435686a934ea6f7436473f53479c5612644458805268e2064023937b104215ec40d87ff22da205c40491af020e1704405537b8922125c9a3849926f612749bb937d03c6208c40d88091c562064402804726f2440c9558e390d2241747ce4e399dda4cec8f1919b25fa19c440b802b1c71440e40280471c563db47d48691267618dc97e8817042a00ac8818ea319ce47c29bfd2ab0a1a44629bec7fb10354dee2db8810a65336b4367537981de3a129bbc499100a4d1c40c8047093a1244715937726f210b4212881b104616dc2e087fb1dda202c9948808a63b1a0c98e5329900a05f40839121235e4aac40b866926514de69bb85b70b82202c69a8808a63b1e343db4d3582fa447a7ceceed100a206402392ab0d963e746b2863725fa205c10a802b220e34d498e5373a5fa3c029a4d3491035350e5e288191a86419c9119372a6ef16dc4085347a68e206a9b8cf431bfa41549ae90e1171a438c9b84e9d902e0aac74e8f7ea67319c43368f7ea3cb1fac8f28eed26714dd668b8f66a6872e349b74cd787460e947648cd6a3cb3bb48f293430d994dce85f8e04a6e32e9c9b7cdff174640e45de8de72519395672a880ea6db434c9ad536b9c024d4a964d22f263d39f6522880914ce3a2c9af8ad121a239f485890df1c0237f49a9935d25914da6745935ea6cf43ac86c528794be4a1c52e5365a1d64d8e86c9296a6c337f49ae516b9f0e217c88250b381663e1a8f6cf4320a93fb6700935317214036407878d1ca93c0678590709d03208415c92d49cab375c7f38e54a0eb203c41091bf0eae12cc74f5347a68e38ac24c8491093a125c83a8e8101de201438885c11016011478081e31f0e0b7c41187e9201a3fb2740c5b710214d064058e09224a041c40453478ff618d483a888b093a12442ba9347101616d4408922903ba078c407882326764d0472784b11cab1d948195347a0ea12644028497093a12440229347104616dc0f18810a07340e472a4e299c523a02984d30923d947be98491eea46b4c2491a4df99c5237e28ecd1d91c5240e4859504b9c52412a86cce2921b1431e81c90c69bf740e46fd4e87a6123a1a735d1d91c5239aa6ffd0391bfd3cee8ec8e291e7545e69849178a1b740e486d5055a3b2415285ed0bd23b245aa730d1d9217a39829afd1d9156d4d7681c8b6ea6b74c245f34e1f9c3e29ba85ad0b514794d6670f8a70a6af476455d5355a3b22afa9a9d03916e54d4681c8b76a69f4c245f4534da6122fb29a5d0b514754d2663d8cdaa68f18d4715933b26821a449558f6c9c37386c83e500d8f1a40329a2c6350d1a1b226d6cdb51b594d0631a934119f54d0e32c8e4ea683393c32c91e4a67f202c70491ab1aa64532962ce09258a41da99ec10722993bbe3668dab1b6a375a83ac5b720e93a766918e9ca0eb204483a80e7224141d683a8eeea6773bb467d9339897a1b4a979c4210852208c41087f31dda19b436952c9972245c485f4cfb8fe633ea98ec8051dda479436588191c723a8c10a82b3263946de29785291bb542fe9848b91171a2e9c5dd90e71bce42fc8db8be925924bca99bcfb91cd14cd60c39333901a019c7255331821e3b42905c8171e46482c79252d1a5a23aaa997cfb322b94cb60c38e30a6573f448ae92ab23054ca631b86ca9cd339a47244f6f8cce3dba993cfbf23e24412992cc3b248a4a32991cb87173a4a36984928ca643202c027906e9d2320440be91209cdb39b4748531fa16a38a48ec9039261228ec5288a6b1d1a2aec56a8f151ce239e47408a37149a299c7458ab715a243948658e0116e62c248e990df21d637f486c8b6f1cfe2e347a18ba120aa2ef48708de721c637fc5ce928d97724a327f9c80700e647a28c3c18d016a075a749ce2108ea4afc40c5059a39e498c85290591e654a5e85a90bd1c3e476481c930914de3a2455f8ad91cc2431486d8a45147a29445358e8d15762b5486790c320a62ddc8ba8e83149a299c7458ab715a243448588e0116e62e445d288091cfa437c6fe8b6f171a2e845de8de7252e2e1c92a8b9d1d2539f68ec8e7ca52f42d470f90bd261240e48ec916b14de3a2455f8ad9218a436c8b98a45147a29445358e8d15762b5486790c320a62ddc5c78ba521d220247418a4d14ce3a2c55b8ad121a242c47008b7317162e845de90e7217e2fa486a8bb9173a2e1c5b78dfd21be39f687290b715c241546aa8e7f1e853c967928816a17b387c85e8e7d23ea29da70fd0b5148a387a8ecd1d9252e203281cd039102e461c7f98818a17b29bc85e50f790421fd43a390f69c9b1a7472650b5a16a38a64f792ab13d9) (ReplayFast.packedGroup 6 0x4c4832927b1b4636ba6bbc81b0c6e202c84d880d1012387498e8e2b020a3e9c67880df01ca4aac0c5818f101e3e5483887c30f9a1f4c38d86f10f6e1b2c348868d1ee6441440c8d77016e3efc78e8f1f228605dc9368dd8a0c718dc40785cb031a063c40485bb101604142768e2b1cc61ec4388870b24e61c1475c91c523363f3c831881902ee058c76481cb0f9e3dcc8828d7723e2450c936d2251d4649b48764cf1903618dc4058e391faa072c75c909b0f6e3d743e18e091f2940c68d58fe50b562c249158ae1268e2b242dd8a79101647d470f8e8926aa2b647a290c3148a13b44e291d3234a39e471490b514a229ac746935715aa3c548588e0326a242f48b790c7101a20247159219078e32647d3818d03160e141c383c5077a0f0c70e81052052329c4078991104640ac211842524463654857881b18f630ec59f8e051c024d4c5c891712062345401891fb1dea4aac07280df1e5238240bb92c917322e949b28fbf1baa37c41f18cf103764e1c75c8df9149a299c745935f15a2439486f8dfd26ba48d434686350f6e36ac3648fd71b96397c6d191950ced33c641185ab07c616ec40581d51e1e055467892e120414b26669881b25923ae40dd8d3ea593206c31b909b1fae41c484e8617220a1a443644d3f90461ec475c919b039a33c49c15031a17a16ac584916f0b7629e440591f51c3e3a249aa8ad91e8a430c8638a4509da27148e991a51cf238a485a8a5114d63a349ab8ad51e2a42c470193511c024d4c5c89171244631ec7028c3b103636544c888091c56205c5cb8637262a4a3c793903125564b7c6d3914d229e426c0488f1112ee34fc96450318b562c242dd8a79101647d427689c523a6469473c8e29216a29445358e8d26ae2b5478a90b11c024d4c70f8e8926aa2b647a290c31c064d4440b9315103618dc5cb90bd22de431c5c891711876177c2ee8da720e21bc49c4931f12ee25e48fc90311b5e367c7b95389945e4b345164da78b562c242dd8a79101647d427689c523a6469473c8e29216a29445358e8d26ae2b5478a90b11c024d4c70f8e8926aa2b647a290c31c064d4440b9315172e42f48b790c7172245c461d87b10e161c147e7926f1b4636cc98f4f27972e205c8fa91d3138a02b471c93651f7d4a3e2d58b090b7629e440591f5234a39e471490b514a229ac746935715aa3c548588e0126a6387c744935515b23d148618e0326a2205c98a8b97217a45bc8638b9122e2488c63d8e05187636542f285e71bf229345338e8b26be2b4487290df1bfa4d745c6923517424a3c7938bbd0c26379c5c093229fcb1fec40d4e43975e2eb4833825304924082915d347101238ac6705235978a43a49118e051032365491a51aba68e20247158ce123554e0673c8e289daf139476b50a5821e42947dc83b11c9133862dd8ff710154d062ae880b008a4d040e5916aa707363c89851aba35616ec40551aba3564d1c4048e1d101946ae8d585bb101546ae40d88210ff2203c2cf91ab21421d7c336924d1ede205c2768e2b270633847ea88210cda14343fc9347101a4e0440c87110c6a1edc6ba86d5062a36d47f0904110094e066709383268e20344048e2b009e4e0418a8f6c99c320843369383268e2034404831d27022064975c68d25d54e06410866d0a1a1fe48808d7b09364e0478d87350d9e36b43db4f5d9e3a3e1a8d5d383268e203471588090b76202c7d3818d0316063c41087f9101e167c8d59219020a13b47ae881b1ede205c66f803119c24aac10280df22ba10c421c8437087646248bf918b245620640278f1f1e7a48dc751817723ae3c242c58d131f4602e479191fb1e4a334c69280869a27205c3488d1305b61b247218f231aca084c7b351d78062203c7a58e4f23f6356c6928cd50266161c043522ba556206c407868d0e2218d49758dab1fae1edc83886cd1b46372c3b786ef1e4236d46eb922524553386410880f0b3e1fe47b788170062337c2dd880b020a13b47158ec11faa3384921924d103237c405c86ef23ae3c8431a8f871fca1edc3648e211ba2177c87a92251b4e49ea8ebc8210e224bec67088189ebb4d1c40688091c3a16ec4054e4f9e96199c7924cfd90321c6467e4fff975a42fa9b2d1a51cf238a44c880851a4a25e45bf9364a3574d1c406881b0aba202c4048e2b020a392c9c1818d031617b42f58e0919ce201493992191c3a2084407859f0ff23dbc40b8cdf006246ac91b84311ffe4cfc69d843708763d2c760804f22fe462c8fd80df1c9e390c6698d771a06021a68dcfb30b9242347348d09010204ec87f8d1b0155428e77990a302763d7276bc4ef1dae475a9c3cfb303fa457291acd43246a37629c1d3830b76202a9c2d08924914e0e40493471c560fdc90c4fdb9a4a3c929c0d38110413ffe70485e52472453267ac809020a382467a912702ae48da8d8d09f22614e0624785a70a1a4e029a3c8091c564d1c40d87fb111a46c42db881101ce10a468a926b102e1704405817d1c72071c89051b1901220842db85c11022202c073817d1dc644829b3d3671cfd423e405881700620bac027836d1f4602e405b80b51e46423c0bb886725ae3c7c0a98f3d1e4a407c8d3821323623d9c7df827d1ffd423e405836d009e205c990908f241a3f6a727c8190c6a20847279381a3523c226d9c9772063))))) (q (q (q (ReplayFast.packedGroup 6 0x208440887f709da48ac93a8d2d101a3f94717880f03ba061c8908e4b02723eb27f2ce2b10124d1c8d5881110421fdc91585b109da49d46968fe50cda208c43491211c123c5c40785a1214249348b6881726ea35ec80c53758dde3c2c40785a10cda20344048e2b25523e449ba8805220200ac40c86351f761b243698dcb096213f46da8e5f234617646cd810d1e524894725818f2281366e6cd85d4a6eb19b4247849b1b5a12fc3674f17904219b44068e2b030e392c0868139100a123c24d8fad205e428478d92a91b5a12fc3674fe59c5620249a391ab104220443fb84ed245649d4696880d084e0c5c077831b062a3f944118f171c5e4aa440786bf03ba410c0c391211c96050409f813920ee39a4379937523d13eb67238ed5098a130c74f4f178b62204493a8821101220347c8878d1e2e3d440868805208237bc32d8fad1f5e40bc74986ef101e07740c3912103b2382494d4f178f161e344108809101a38ac7258f17031e061c8b69075250a203c40b92010f7a1f048208e091e1243dc80888051d5a12cc0158ddb20ca14e47944fe590424d1c40688091c5604147fb8f171fc934b6406881124d6039c7c8903b0d2234b495490a91c6a43ec0e892b5100a3ea47c388171c4248b281dc81101ce40ec88681d10172071c7259121027e029c68892aea457206c9a3880d235620444048e2b10160414725817d1c3a13b441087f724e648ac8d687b7030e3c5c407916d102e3f9433692a51c5e42847118823005621a44028e91091e126c95593289fcb4d1c40691ab1022202471581051c96063c0be8e1d084e03bc411920120e946b6408880b01ce36943488809102205f470e8105104238ac7488fe11f62201440c848f0d0e46b46eb9169205e06ac407522ba68e20348d588111012202c71581051c9620843fb926b01ce06fc7484d7b904240bc2d08f1b22da35ec40b51aba68e20344048e2b235648ac7f28429083e21fc40d8823243245943fd850d10163f1c2ae915d0b3a410c4074fe58b76206c9a3880d101246ac40581051c5648641e18fe522fa208c7258fc724563384407859d2352143496f8ec522993346406880b101248641e18105229e45346688e4b0b56062c8fa818d23a62c246708ae1138a0f1c64c838510463f948148ca7159231ec66d91930bda08147ea8f5d0f6e013c7bc91b2a327208c9228c3b167e10cc8c9904a9d8b38ac26280310142205c7ea8fcca09742f48b78a791c3e3a249aa8ad91e8a430c8638a45234a39e471490b514a229ac746935715aa3c548588e0326a238049a98b9122e2202c87590d91d0629345338e8b26be2b4487290df1bfa4d745c68ba726de438c87090551e8639fc8258a2f1d8a383c84b8039232146a67158809268e338427691ab245645f44118fe5085a206c25f8e2b101a202c0828e4b1f8e203c2ce91a9031e387496f915d26822014247849b1caa40343db86871032013c78e916aa3530414939906325564b7a8bec5bb245646ac211881b11023f949a3880d101238ac40581052432392c1e183c5070a063c8be8ce10316203c2ce88091016041428684c500623ca48d4881925231a3431a8d74a353202c0828d7b009e44047cb8f1f093618dc7e6901d23521a0c94851b1a17a16ac584916f21b647d470f8e8926aa2b647a290c320a64d4485a8a5114d63a349ab8ad51e2a42c47009353172245c42ce81050a1a30ec81487b10e221c2c9398eb927124b7c7648a370b96473c526902b1716299c8578ba71d164d7c56890e521be37f49ae9235173233a63348fcca2fb203440588091c5648641c28387020a392c286881b102e19a431b931122fa1b2436588190d22013c8828ce91b1e33843d8880f0b3a062c78e81bd03a2382496f8f950b9646c2915d347101246ac715922b10fe48642dd880aa45748ac570880f13224d1c406880923562b2485e8a451c56329c7f2902909da16ac2dd89c51612202c53c91d322de041490c8e1d23ea3e9c8d283c3078e0f141c28e1f031639e464c8e891c524d5485a8ad914a23d1453590c31d1a431c9ab8ad51e2a42c470193512062172c7938d1519be00c48fd92f71dea4aac07280df18763ca46698b3f1c1205dc96f881b18f649147008df926a629345c88a6722e23a2c9af8ad121ca437c6fe935d1ee633c431b8cdb25ce1a343888da6a5cf20645e29267217d3dce40d8d391f2e206434686351b4f46cc3db4f979016013c7928f1f1f2d34e64058e630e223ae48e288191a723b22793d0311c564d1c4068ac92356329c7f2902909da16ac58485bb101629e44048fa724320f141c383c71932205c5cb8cf11aee491461d90bd24562b848b791f51c3e3a249aa8ad91e8a430c8638a45138a474c8d28e791c5242d45288a6b1d1a4d5c56a8f152162380c9a89175070a3874082880f1322206c63d8cdb0c6e3c9c9558205167e38046d39353263a426c98a8f73263e28bc516938902621bc49738e0e9ee725e48fc8f731b5d3c9e40b863714f2202c71c90631e4e072c84d8b3f040644926bbc809020a03a440d9063062a18dc84d8f6ca0c71c4475c881903963ea2678d22b101e40c42e59347101a38ac8d58fe5101216ec4058fa7031e48641c28387077a0f0c70e810509da108c206881b0c6e33c495580e501be418c98e909b1aee38242f2914f1c1e) (q (ReplayFast.packedGroup 6 0x490670f8e8926aa2b6485e8f45219a436c9a591d3234a271473c8e29146e294c5358e8d26ae2b5478a90b11c024d4c5c89171149a299c745935f15a2439486f8dfd26ba2e345d3936f21c6438482a8f431cfe4364875897712f249040428fbf1baa441416d8d2aa3db43ac8f6522b8f161c143db5347a65a2032916d21523d134c63fd881a9fc3203408b838d1e6536064068d8107ea3f82828d051187949c66b2863522ae2064692804f264d3ffe40b810524e605dc69c5023a0462032859c0df21653cee70f8e8926aa4d2c8d28e791c5228dc5298a6b1d1a4d5c56d89911ffa436473f8a4f14ce3a2c9af8ad7219e430c82993511e86415456990d1216238049a990bf26ba37f486f90e51e7642145704d2b978634ac7ff4e6ba1ce3a5492a8bb6a3b34d348ec8e6b173e2ee49458e6d269e4d6c9384d299a5234c48864f19a13e3e4489852e98d1a4ba28d5d1ab1022039c78c922d0f5a4d1c40691ab1022202491690a921f620149158f191c563cfc21488211036108441187ed1a8a384c821880f1c821bbc2d090f3085636a42478eed22ca063c7998f511c3a478c979921109621ce4397906522c2374c7ec522d9c2646ac4088f19103610a4410842110461fb49a38e2b1c5e203c1fb90429daf04e473452ed903620843f686370de64bb2686c809102205f474881ab22d1384e78c8e130f5a384c2778691235620440738f19103610a4410842110461fb49a3880d1c5620246a290891a1a492440b86f3249a451c4078ed5208607741c790fe9c2746ac40880e724563c6440d84291042108441187ed268e203471588091a8a10ac9088e13215243ec8b288051e7e3b5c0c69385102e18dc91686f31f5241c40de8f9c9c274d1c40691ab10223c6440d84291042108441187ed01ce48449158e2b101235142158e131de64794402810d1c22392c1fa83f3071e3e94407924d0de6205c7cc86c909ca3fca7d2c0e7015e206c4048fa5211606b4704818302f63cc48388d651f9547968d5881110124d1c7158f19085210ac21088211a8a479499d83f722c9384e40d88210fda00c497d88170c6e384a99dc80d10122084411881b0fda3b5c40880e71c56066499d880f249a1bcc40b908925694cee7159042a3cb3c649a38e2b07ee3cca7d2cf0b25f63e92915d1ab10223c649a3880d1c5620244058105243205f472583f32456449a848c809102205f4082882101ce424475f912103564934407522b90122044405817d01ce06ec8904f199e321eac7158809268e46ac91591e5102240ec4068f19215243ec4028495091e3ccc70e8a7722ca36a440d87fb085a10944118ca7159229142d8933b1612359497e86350c6e410c40c8bc515c2039c6d2cb41217a45bc86d8b99138a474c8d28e791c5242d452893591d124d5456c8f452186414c9a89175102e043c080881110361fec8148425104631ec2168fa9016602dc0e581bd14ba4484535818302f604fc09c8e8d145a4d5c51b8ad5149a3c5453390b11d1638049af935315a2439486f8dfd26ba4c2466d8c99079e3c947b38211200247f278cce2b10124d1c8d5922b23ca204493a903b10361fec21684251046171498e8f190f46039c34688191b4a1a44411881b101a38ac919910d1fc62014442848f208241747768def23d20e1c92e8f3322ca410c40b8f51037a203c31b912b22423f9c3b28fd920ee39347b08e09226e1c7c30884fd0a1648fc8884f19a35620448f292752456206c3fd8425104610b498e8e2b10124d1c81d880d25523c6495581ff26062014674810d2576205a981c48f0936410432c91e29e33206c40688091c563c640868805091e126c981933b0c6a18dc40c881705ce497278cd275103620344048e2b1e66392c78c8387031e4c0c402918d1c12480495d88170cd218dc7e686d3096212ec3dd9032a31b206c8c688192202205c334921ea31b206c31a8fbb23661f043dc84b1097640ca90fc637243e3e52981ce2b091e126c820933b1bde18d46b88818a077204440d87fb24d6039c68a85c5102e40ec85490fb22ca201467e81d11f5140ee9358f9125521a4481d51e5a3562044915881b0ff610b42128823268e20344048e2b101638740be92731fca039c8f24fdd901638ac34884ef0d1a20640278f1d220947964068811101605f471581051c9644847ea84ed037606f480b8fa9100a2064247849b0c6a47927f2c81124d6039c7c88fd50f6d48ae40d8e2b10124d1c8d5882110221fdc276922b24ea16c469691d3161227148148c97194e20347f290a91b521eac3cf8e1d1c6a3cd43a390fb20863f749818a77031e0634087918d100a203c5709389091e19b47d692ab01de478c411902b268a42ba7d6c8210cda38ac9a388092086203c2d090fb100a123c9c48a77192e3eb44118eed1c7e3f64397873126761b5418a84b11eda4194710923a9f5b4d1c8d58811101243ec402848f0cda38ac8218ae1138a474c7ee9029084e4d14857902b097e478a9a2d1ab1022109c61d8c7b16824d1c5648a45234a39e471490b514a24d64744935515b23d14861905326a229ac746935715aa3c548588e0126a62e4451b8a4d14ce3a2c9af8ad121ca437c6fe935d171a2e9c85e916f21b645c471584bf24364d1440b8b991032442491a4fe59fca46ac07388109fcb38ac40493472356) (ReplayFast.packedGroup 6 0x452478587690de6202440b90fb01ce019c97d8e35031e466431a8819221235c47edc817055a3f6c05851999f4a1d2c8548ed11ea2201492a880f0b42208c213866d1016206c38988690e8e1d2469891ab1fae16ec3d586c925fe13f428584b7098e367489e90331b32373c2ea91610bae11d42339199104e396c6b68e18a29320247d28823103634c4405871320e218dc40b8e37103249542d0866d22923fec3a5880d10d242a42e28fdf00ce3b4401891091c6a379c7d4810f23fa074484f82ad226249fc0584edb9db634b27efc0e71f494cde3a5880d21524cb2720c5b110154cc692a866d1a624954998880f1c824cdc7ef881aa4b7203c3a48fe70b421d2c40690a91c6a496c6e94fdf901e1d5c92a85a11c121d247d2880b1a62157439887390dd63b747f386990d061e3497f84271fbd3b763a38d3101ce448491490071b1a3b72998c74b101a42a49965337a4aa19b499b881a9ad7203c4058fd71f3635ac29b916108da4cc26b5cfd71f36373c6c89064a663202c6e7902d1a5b119c8b053379dae1d2c56490bd266e2c246968ae122de29dc40587471a6249544078e410dd6478470f8e8926aa2b647a290c3218e3e9440690a9101243ec4028a45238e2e6440b871323a646946538c97205246ac92293312556143427e850b0a022d044e290531cf24d447149175216a29445358e8d26ae2b5478a90b11c024d4c5c88ba521d235ac21383150d8e4d247eb8f9b0e3e472467f8f41247e3ff451b90d9149a39fc5338f431d1641549af8ad321c2439486e90e321ae4d745c68dff17422e745de8e6b17724a2c9a6934f22f23b849ad8e6d1bf6498c7f484c7222535ae92a93310a02142c27e850d255634c4696880f1c823e9476b874b101a42a440490fb100a471c40b86eb10161c4c7858757266e474c5848747194e325c61d8d6b081e1024201840d224205ec0c187ab0f3e4a4c0c68cdd1be21a643698d650c5e18d439788190fca173c89d88271bba019c7998fa9027e02cc05b8f23221220948ab82251ae144ee4058edb08ce45848db861d227533763a5880d031a063c40b880b0e263c2c92a880f0b421d248548d311fce46fc3ea806725f63f5c7dd8d6510323ea488480b91f7e3c8c8ab8d2501614a4e854874b21f620144068747101638d494981d903ae3d44080810f0272337485380b3019a032c8b084751ad24b746ec4d6b8a0227142868b41148a1bac407875715c21d2c56487470e92202c81493491ad63d049378f9b1ec21e2c35c8fd8a66334c492a8d2d101e39049988fa510161c4c92a880f0b421d1c3a48d31084e1eac3cf91e30d321aec7f38fd71f361f446c651e38daa1cbc7ec5331a4aa34b43a590a90e924cc43d5880f0b42203469891e30d9e128c3eb91bf00ce063c8b25331987634c492a8d2d101e390476b874b101a42a440490fb148a1bac8e3880b0eae2b8499b91d316122b243a38749194e325c81493490b8a16ec4e28b411ad64cc49c44d2d8e962034854932ca66f16c4405512da25a2012856c80d1f3b039c0338f9d1d5542ee40d903b21763e7a76bc80b0b8249547d2842110461ebc4048d311c5e20347d2880f10160fdc1f785b10b7607740c38fb7208641fc0eb80c5211a3b5c8904dd19b2645826b5d0bd14ee202c8f08e1f1d124d5456c90c521b6469473c8e29216a28dc5298a6b1d1a4d5c56a90cf2186414c9a88b9922ea29345338e8b26be2b4486890b11c024d4c5c88ba521d2208c92290e521be37f49ae8b8d26de2e848718bbd21c235ac5cc88171046491440d880519fe42ac7328f611bb611247dd8eed23de3f7c6e88bae99d702dc6754d6ba0aa3d0c73f90d91ffb3ff46b590ac9fc73f8c40c503b8d4613f436552559f4a202c4049255104210a42e085bb207549564048fa5101634c492a84291ed217142e085bb266d4956405925500ce170440652559012202c69892550b8a227c2e085bb1a5949567d2880924aa039c4058d310842206c4118ec11bc2342c916880f249a1bcc97d88171a0a1714779908923d23a9c1fa92d0a45b34c44058fa501ce4954404881b0842208c7608de11a164cb41c783f5245a205c37992ed249a428a685c5770b7e342c7b790892206203a6f0c80b0b822032879d0f326a1342e2cd8d0aa5db3e942108823085610a44058d311cce4bb46f0921589d61b4a916c0671f4a039c405932d030e0774916921507da16bc846503b901a019c81d5337901a019c6964d07837e49aa92ac80b1a621ebc45087a90b7617144068067101240ec69688209fd73fac6ea4de78202062c725524b8cba492a874d0e91bce49545dd50a3a1463fc2881d103102d34166828d0700d24922913d227100947e68fc8dd712ee12bc4bc51c7904219cc8e34d63901e07648468d63266d346e40d86370de241c275bc81b1ec23e52869cdff20722e8c5dc8bb32516434c9a7935b1d6d38c618a8c3aa147203c0c3908923d243c48514d1d901e4c2c1d68f811a3a44727f4ce2109ce3fa27e3c5cb101e019c7e38e3126660e3c1f68d1a9f4b20442dd880aa3cb2e445c68ba7103248d48808b96a4971a249254f9d9f5206f48904dd3901a4484755922925e7063c8df5371a1be4dc26d4c0e7224143ce8619052a64f205c405804f1e3e3c946ec8229264d384e0828ed09a570afc9bb8e39102d))) (q (ReplayFast.packedGroup 6 0x34c42168425104649148148c99194e4d2440d8c3b23563f5c838871b1ec249bc67f8a371ffa294c86c8a6b1cfe3a34527935714ce2b5474590cf26be430c568905321a24d448588e0126a62e448b8923f17322e9470c8ae121ca437c89acdfd26ba2e349b790e321c241545228f429c334cb4406523f8e3e2014334846119d240ec285902d247e129c29b8e190c2244d2723c80b0b82391a928c80f1f7249446ec4e479f4a4cdc410880b0b62203c7b48d3103ba4dcc4068d1d030e0ef41c383851c8e3ee46b380b921fd497603a925c9a3b20344078821030e34741d58ea0a66f202492a8fa5266e10b4336881b084a208c1e3880b1a6239047c085a10eae46e43c486ef26e2039c8cc8e090aba15642af87310e72448481d92291dc6401c77e90fb0f161a7435088051bb646dc8498d8d0946129c78d88270d92119c9445199901646642dd8d6aa33317044064d6b901617047d29337079a0f3c214881b24aa19b47208425104634c44058f691f0216843ab87890de6039c9b88ae1148a1bbc2d88b090b8a329c1e38a77159243ec402806725f63b4475580b11ea2063c2559065237e17446b58d650c6a20645e28da4a6e34cdc1e3937123324cb27c0cfa510164cdc40781dd0b620f1c1df9371030e3e0475085c120fe4c2c68490f09c8349547d2933710361094411880b1ed234c43a5876d101a3904756871d1c12157492791212452077477f806724b539067d293370eda1de43a49255085a19b440d84251046202c6988e41249e3b1c8668e090aba44849148edd0952128c78d8eed24a53b763a38d8d1ec23b72866d24f266e1d2c1e3880d0eea206c1e6880b1ed234c48388e370c6e206440b85c500ce00c48848ed79fb647f276dcedb1015493e0738fa49d8f4cdc3a5880d078e4cb2720d3370eea3e943a583c7079e0efc1e6880b1ed234c44078e4103ba3e9440d880b0aba38246d44e41901e203440d90711c82359431b81dd030e3edc7c08ea11c924c2c09d8ec6a66f202c40d8809266e170440653318b4234c43368f82a66f495499b880f0b424cc4698924f1dad362e7f38d8d1bb536166c28d8b22c13b5e9989337101e49547d2880b1a6238bc41188691dae38242ae80e722413b5e40585bb1a623b5c998880b24aa4cdc40785a10cda3e0c37790cd1f4a38bc411842710d2428481791491f7618d434686c925fe4aa427e8db51b3a3e446e591871bb6397c3cc879b234646748d085d90d4e366c2058d8f0e4a37b46cc8dad1b6248228a4cfa524aa34c49989337101e38bc4118869229244840bd880b0b4245b440b866d1f063c2c2e2881900ce4bec7ed8fa91ae202cc88482b51e4a02c466a9246a293039c7d250cd8b62202a99bc81b1f4a202c99b81dd1c1215746d4532380e604347f84d4397222e9487492231c0a2e346a18ba11bb22ef48e79322a66f202c99b85c110194cde40585c11f4a4cdc43490cd1012061c8a48fa5266e206c9988d3124aa19b46c98f8310123b5c434880b0e26371c7b788171e161bbc86685c51f7a3ad4073912102f6061c0dc8067265a4ccc018808100f6025403e8f51021a491c40288191d261a348b092a9214e4a0a923c81723fa4afc68b92471f1309f47b350cd8b76202a6c9ced7194e325c69890291b2640ac857880b1f4a4cdc2139331103617144e292550cda31ec4348a770b4a169c2d0880d15922d044048a4515c642f46aa934b14a24d64744935515b23d1486690db1f121bac37786f323c2205c5cc8a6b1d1a4d5c8648ad520a63c549a891751d6a2c248e98187216246947008e7926a638a451b8a4d14ce3a2c9af8ad121ca437c6fe935d25d644840bd818319da47bc7028c7518e60ffc202837919d6075a676c18710d230b467684071c8d47be9a58a5114d63a349ab8ad51e2a2c248588e0126a627148e991a51cf238a451b8a4d14ce3a2c9af8ad121ca437c6fe93591d124d5456c8f452192414c9a890bd219a436c8ba8c3b23de18d434684c90d9147be9ae8b8d17422e445d28bbd21d24a345ce8b8716fe2e041199263103247bc97392bf175a02cc12d806722194bae0c38809084e30ec63d881b10d207fc97591df22d2391c852810f080e30b46a14eb58b62202a7c4c809101a3e946988869228e3b540c38e491f4a21a440681872291477e0948125030e109c61d8c7b10d203840768ced25ce381463991df07fe02dc0eb4ced985a30bc200830f19d9364e92a8fa5266e202c43493311a621024717880923324dc42dd8187229239229b8c80b0b822032697d0bd22de436c53b934b14a24d64744935515b23d14861905326a2469473c8e29146e29345368e8d26ae2b5478a90b11c024d4c5c89171101647846978a6719fe3a2c7fe935f21b22b4473f90e526e14cde92a933110464cdc6988fbd1f4a202c0ee8e2f1012466440681871c9216ec8a451998b82202a99bc80b1a624cc44118ed724aa19b499b85b10b4a20340c388090b4e3e940ee85c51c5e46ac40d8ead23321bbc07384cd1b524ccc7a8810d027220147348e471d26458488990a71b2607647cd8f611bb63e243578eb49cb71b543df92a8a33320340c381dd1c5e451c76a8e49229336a409c9332a66f49d440553319f4a202c998882310d2206c99b8e090aba36a299bd3372662203c4058fa510361d2c40690a91c82) (q (ReplayFast.packedGroup 6 0x4cdc41092971c12206c2ae90a921f620142168cfd1f3a48c63348501259d3e767ce880ca1772014230881b0c6e19a42af85591f42402430a90baa52f202c2e08d311f4a202c99b8f69252e346c40d92310c6a2064406882126e644241c38d70a21320344109373221148c69188fa5266e20842128823085a10a44058f6924aa34c476d868d10323e9499b8821085a10a4698880b24aa3da4212882324623b6c34892971a36205c406937324ba35c276dcedb1fad442640b8067221235c28f0d32d10194a5e4068d31101649547d29337104210a4216842510463da491885c526e6206c94b838723c2391c40b90b90c6a2064073806700623b5a85cc81b1fae472488090b89c8f4784698880b1f4a4cdc4108429085a10944118e470b762d042d88b09159229dc7b485c5138a474c8d28e791c5242d44069297070a4e2451b8a5326b23a249aa8ad9250e29ac746935715aa433c861905326a242f486290db248a40a464c8ca7269230ec75b8a450a52362452688051cde299c9918ffd1d162b8486c935f1e2a39fc56890b11e864394700905521be4d4c8708dfd17224c54871935d22e24d0a8f0c80b1f4a4cdc41084251046203494b83871a623da49b9881b23c236e438e8eb71f7635c440c51e1a66e20844069297070e34c44058fa51ed24dcc40d91e11ba218d46b888189ba348c47d2933710421094411842d0852202c7b492551a623f5c6e890b990321a3476dd2a923661efc44886d29ba347847d293371042202c7b48d31101a4a5c1c393731ae3205c073806700623f6c6b851c1900a202c8e084751ba147867d2933710421094411880b0b622c2456490bd14ee10a47b48d31085a17144e291d3234a39e471490b51c8e203494b8385271228dc52993591d124d5456c90c523c229ac746935715aa433c86190c7078a49549b99245205232646539349103630ec33486371d6e29145268a670b763a2c5a0935f20a62b449a890d1216238049a98b91262a45c476d8ae121ca437c6fe935d171a4dbc87190e120aa3d0c73f90d91ffa33fc07380670052043485c8e4b1e5212ac0c792cd20ca132436493110d223f8a76dcfa5266e20842128823101616c45848ac9217a29dc2148f691a6210b42e289c523a6469473c8e29216a391c4069297070a4e2451b8a5326b23a249aa8ad9218a47845358e8d26ae2b5486790c3218e495440d8f950c6e41c42dd8b4120a64d445228a4d1d6e0e1c1de9245205232646539349187646ac0ee81872646201467f8edb19fa3ff491f90d90d1a2f1473e906720ae3ee487881b8a52f4a5c4058fa5266e20842dd881b1c0618d45e288191aca391c7b48d310b8a27142d88b0921f63d0440b93731bea29149858ae11b494c2e406882103ba4c2a94bc80b1f4a4cdc41084290b762d0440d842d1c0618d45e288191c8e34c491885c5138a109441185b1161243ec7a08b99102e474c92290291932329c9a48c3b14ee478494b8e1915c241646ed922b0f164602701ce471f4a4cdc410842910163da4698842d0b8a271421288230b622c2487d8f4117322b2485e91d3234a39e471490b5248a40a464c8ca72692206c61d8a771fae1c7438d8f6123c249bc67f8e1f146e3ff47448a5321b24d545358e7f15b23a3452790c526ae299c56a8e8b219e4d7c8618ad1218e43448588e0326a245d42dd8b411c323804570935321ca2e4486f8ba522693d0656490bd101a474c8d28e791c5242d47d29337104210b42128823248a34c48148c990852329c9a48c3b10163da453b8eb7148a36e47a08cff0b7629448f08a371ffa2d049ac8a6b149a43647448e8d14ce39fc9aa93571d163d0c56c8ad526be415486290cf15a242dc86d90c321a2432c86f90531c0237f49a8935326ba2e4498a8b8d22e24dbc87190e1265a2b82918c80b1f4a4cdc41085bb0b622c2445091ab24aa3da42128823103634c49b990a92462370c6e08dbb1ff638dc68d881720e2359431c92c315c22f1440c85c5148a3696564880d1f4a4cdc4108429194e29dc07380671da2369475552c390321c8c87d8805101a208440581dd2086061c96190ad00c601d4968908d23e20eac812812b1a6e34cc8768239220e3884020803b22c240242a1815b08be407c6f1902ca4632284854923121fe3d4476852319f4a4cdc410880b1ed234c440d8425104636e438e8eb71f7648c440c50ad901a2084985c18725864c2a87fc81b21fe18dc31a88192463202c7d29337104216ec45085c5102e20348548f691a624dcc91890ad00ea4422856c80d1f4a42b40ff92c0a463205c40680e700ce00c47ed5059959242f470f8e8926aa2b6486290db1e8a430c829935122ea469473c8e29216a203487d8f4119fe28dc7fe8a5321b229ac73f8e8d149e4d5c5338ad51d163c549af90b115a23804872935321be2e446fe8ba526ba43a45c690bf1742419c82b8bbd251a41649185297959242f453b880b23c2387c744935515b2431486d91d3234a39e471490b521f6206c397871b1ec249bc67f8a371ffa294c86c8a6b1cfe3a34527935715aa433c861905326a2291494b8e7d1a5e498c82b92d315c143fe4058fa5266e208421485bb168216c458488a1159242f453b91e11c3e3a249aa8ad9218a436c7b490a921f6201476d85c5138a474c8d28e791c5242d43d592551c8e) (ReplayFast.packedGroup 6 0x3bd2952cd3125464ccc40788090b3a206c996916d254a3c247c18f0b252e203408292a32666203c2ce8d451a6246ac286831b063a0c5418b85bd22ba4e1c2d5858b09a2019c8f58e131c9644348ab8f67016202e40e88d171a4a43f2952d2a32666203c2ce8d3110364cb48b68817101a4a5c9528f0b2212382477a5109a52e34c440d92a31042442440c804f1a8a10c421b917f2666203c2ce932d254a3c2c33690a10a1a45b44068809020a46ac2de915d0b76162c268806723d6384c8118e4b1d4606346898fa31eda072c051915926030dac7cb4fe58f1a1a1c3db5333a52e20344048105030e4cca6a2d2a3040a4cb494b880d1a6235149088fe500ce3f542f685bd0bde1edc9808425085a206c4118d2b211646cc40c8637261a46144045301a546203494b80670bd220244108205020a3b0479b8ebf10353f969518205101a34c46a29211265a4a5c2868fe5084a10b440d88232116206402780671faa16ec6749301102d422e40d868d0c6a17b46d34fe5a5464cb440692971a623f9440d4d45a5460814996880d08521084410882300ce20246a28ec125b6203a6a2c80d1a624a5c99692a30852206c7f280671a8a20841018205101204147608ebf26663e0c84585f1006236da7f2c8210cda169c4048ebf1f053516908880ca547204440692972546039c4048e9110d2208c40d921100ce04147258d45265a34c47f28429085620847608ebf249a203c68688171cce40fc8cb9214a5472044073880d1a8a4cb494b8809020a05f4951842d1df2206c9188816a54720444048e9110d2208c6988e2f2545351640892971a8a208c43480e71d2220226a2c811252e2034404810502fa019c0738da91c96351477c881b102e06f471c4d45901a20444049297020a019c725818f02fa36a491480e71a8a4cb469888211b02203c8df87571e123c4c7a584b925b136064088809252e05f40ee8da89a8b20449969297101a34c4404810502fa35142168429103649cc77c806701ce205c7f28fd5099233a26a2c81b1a8a20444068d31252e20240be8da9020a019c72588211b02224c0df926a9b03202440892971042203475f8d3102fa36a4996924d03ba203a6a2d297101a202408280671c9620440738821265a34c46a28d812306206c40288190c6a42428cbd197228d40fe40d88210c6e1bcc81f86cb0f92451a6dbd2b1102d35f66be8db720d644f2943d2ab01ce4572742c04f1d09347665490d31c0e411a709ce13101944c67d981cd22613b7e41184a31fce3bb476f532da1524a5c4068809020a3b42884c66d2521439e873934ca4ab414c9a84d8b8f1a1e2c6c54f69914e4b7a99bc04f22460dac70751978f92457a7a6cf4d100947ce8f99196a563206c31b92b0a52f4a5c4044edb903618d43468eda9f4b3ea440c52979016170440592970a9220347d293371042206c40592970aba38242168425104649146989029193210a4653934918763da492a8a770b8a16c44e29109078a0f0c1c38385265a205c68e9287206a2014073806700623b5c40c86350d1a11d430190f4a06b043495d52879732205c5a08b09159242f452291d3234a39e471490b514a24d64744935515b2431486d880d27124a1c51b8a6b149a3a3453393571d162b549af90cf15a2430c868905321624d44700917526a62e445d290e901ce019c81a8da90062379c0ee81e103be3d3c0588ae1259a12ac66990e521be37f49ae8b8d26de2e848718bbd251a43845ce9055170e3d0c8e792631cfe04cc86c81371ffa462c7328ce3010d347640781dd1b514cb699b882122120f0c405932d101a206c94b8e091a3a425494c88049a3b34747d29337104210b440d863724aa19a488483c3085210944118d3110163da4996931d101a4a5c2ae8e09235640ec073868d208a152c9009121255248ac369926903ba3dd43dd8571244e3f0c0869225229d40ee4058fa5266e20842128823265a16c44069109070a4a1c68e8d3124aa10b440d86370cd240ec1c383c308523da42e289c523a6469473c8e2916124c7456492970aba2d042af85591c1249148148c99194e4d2461d8a77235620640738067206a36a48fe8805245237bc92584610a96375c85591132176110c7fe8b97206e4d8a68ecfa51016206c94b855d1c12203c0ee8da8a2133e9499b882110163da42e28425104616c440d92970aba382492a90fb100a442440b83531a3a478480a86350d1a11d43018f9d21e940564058fa510364a5c2ae85c51c123e7440c51e19042205c1a9880d1c1247840738067057e00c476892011d5644747a7810f2029347640781dd1a3944267d290fb100a206c40592970aba17147048f9d19f94cb67d293371042206c40592970abe1094411842d1ed2495469891ab215243ec402932d0c6a1a3423a91091b8236ec80491290c563e7c22f8d6f205a13f49325109a4aa3e9499b88211016206c94b880d215238242ae9109102e391c1a991e100ce0afc0188ed11b523aac88e8f4f021e48a480ac18f1daa39669668fc2a65b202c99b88211f4a109440d92970aba2034884881724aa38247238353215220640738067057e00c46d4932d1d5644740588f4f1fb607840c68d591cb212ac6699014a15720144118cff215639947b084491fa5391e41083532152203c0ee85b11a3944264058fa524aa)))) (q (q (ReplayFast.packedGroup 6 0x13c40b80311df247ec7928f2902ee33946698d251ab633cc6ea91f11bb238941b38d972215351e6a980df01d24aac406880900ce4a5c0828e4b1c263c2440c804f1ae6203c951881b1a8a4cb469883c70b3e35dc7b79287102e16ec0188de7031a3c7c6a392371e7a10e421b843b02ee3ca48c4917f2316475c6899105039602e496b8f231a963e5a964d2c9100d3dce7b9881699eb33d44054d398e2634e2743ce871c594d669ac8e8e9c3f387c744534da6b23a2285ad0b514a54d2e9a58a52a6bb42d45284e83a696294286cd0d91d05435e86b935c9d2b3a549a64e8f9d1e4d52744ce8926a93a3674693569cf739ec7144fff9ffe202a993d327100d49c631b92709b6b42a46da4d8b8b42362a8f9d1f3101d38e671c8806a0c7418c4034fc79f8e4a8a99fc55d267d44c62e59130a66f4cdc4054ce799ce202a74ece9d10414b46968880c9c6316ac4084e859d0a201a6bbc5bd10214cc699888209bcf379c4064ff19fe22032948c7fd252142ce85988069e973fc44064d359a6a2042986c5bd26194c6698c88069a8f34c4218525d85ce49726d4cda9102133862db8ce0a2d745ac4034e1b9c3620826dac82110123dbc760881724723bd2784c81b0e2220346a992a31e12202494b81050aba38246da80671a6218d42de85eb1eba426c40b8d4720163d2c9744fd1a54635cc40784231046172c40680671a8a4a5c6988fd11aed3c264048d531b6a2034784882100ce4a5c70983c5014e00b4012881b020a3cac3888d15102e18cc0568ca7172e392c9528c991a8a2cfc951932d159234c4814909b0d1a16f42d585bb1eda3e1c3db89c5161229e47188f1d24fe3efc8e991f518f63e540bb8c2d26ca42743e18cda9e134a5c4048e1307ee34c49518d73101e167c2d5881b0e2220346a9806710124a5c0828e4b1b6a4cb470983c71f0a339476086351ede1a3496d8f09102e1edc411875f1a8e490c7c892e925fe37c41848fd709fe36743538dcb1ac21aa26dacdb5252e20241fb8e129b6b206c6a980e90c6a4aac6b9880f101a019c4c892a3265a4a5c69887110d1a4ba42dd85bd0f6e1b347c88db51b56382440481051c263e9c0c6902310424a9477c8385077a0f0c40b914f0cba426c8fc8f71224a33446ab81bb0f8e4e0a811c80d1aa6019c951881b1b56202494b80e9265a16ac7d3818f204604142ee85e50ab6382495586351a621a3436687110f6e36d47c892e91e9616ec6b9880f239a47dc40b91fb1dea48dc7728f0b1bee35743ab875d22be481490e4daba65a34c4074868d10361c443db92a30b5618d49558dab0d9a203403392972342208481188091c263e9c9528385031a46cc6da8f911a62208c6c790711fae37146e58d9d213e397c3cc919d0f3546869558d5301d2206c31a8d310d1a1b3499687110f6e36d495192e91e9635cc407880d00ce4a5c2cf91cd23ee205c40481051f4e00c48fd818f095a41c47eb91a11e421dbc6e59225227935ce4068067252e3fdc40451a18dde1c34838519da33a46843928d730d4d39e65848e1f1d124d5456c91d3234a39e471490b5146e294c5358e8d26ae2b5486790c320a64d445268a671d164d7c56890d1216238049a98b91174a439486f8dfd26ba2e345d08bbd1cd642f486290db22ea43a498f91d91e9a3c1a99ad3351019354e94b8d5307ee384c4044d53a54614346a99297101a4a8c40d9387101204148d88f391e32382493985630aba4ccc4078f830b9616749968d31235616f403380e90972384c6738ef91f4e3d7474283c3070a201440b818f1c4220648a786630c6617dc81990651fca395476c8d6d259a110c6bf86f122b6457a6a9d387254617ac94b880d2546206c9c38809020a46c479c8f191c1249cc2ae8f832666203c2ce932d1a6246ac26885bd00ce03a46738ef91eba3a1440288171c4220643198fe50bee3f9c34990f49e7320242ae8e0900664af48a68f39100a01146a94f19903620349c391b11c124a5c9518809020a157469891e525223c6440c804f1cb947963348ef9102d3c6669892a30b7a206c406938723624a5c40481050aba38249488819009e483c8a6809d01423c747d451b1a666203c7c1932d1a6238ba9c3d2a32666203c7c185cb0b3a3514698850d22b94a96406810500ea0e1c7994f839f064a5c1fb8e1310113e0e94b880d101204147c192a50cd2205c9c38e091df14e1e4118f8308464a9440688810cda19c44048669102e0d4c88e8387070a34c46538c992546143494b8105148a474c8d28c7b10364ccc407859d15c2351459f932d15924e1c2dd85bd14f2271473c8e2900ce00c47d390231d4606347cb91b110321a3431a86cd0f6e3f5c6c78f18a54b4a5c9518d311036208c7c1842325222064027850d187620244068105148a329c8fa8e1f23a64694814902b18f64ccc407859d15c2351459f932d159242f48d585ab161216ec2de916f14f23c7c4e290db1d1239e49aa8e2915b242d47a28a51218629ac8298e8d26a24d5c56a8f15216238049a98b9122e24a9464c90af00ce384c7d39023070e0e140c6922f146e29345338e8b26be2b4487290df1bfa4d745c691e5174e48d45cc8ce908c2492c34191eb9fce1342952c809252e0f1c7094f83904219b49519333101e1674698881b265a45b440b880d252e3e0c78592a51c12) (q (ReplayFast.packedGroup 6 0x35147fe81bd25a2043409f8cff1e9a45946f78d031e363b5c854922b0c6e346c7ba4f9b9e161bbc37587710de6205c7cd88191f52351405b92d1027e0aac8008f249f37208c40586351f763e6c3908d8d1b0e129c8ea92b2a69b2d04584880d1012204494b92ab1a9a2b8456492b914ee29148e991a5254214044e2938126ba4d3456c8f452186495485e916f21b643645268a6d1d1a2b5478a90b126d62e448b88f5310464dfc71e84fd222e206c92f8f0b194e3a5c64c93491fce3ea46a280b5017206f40e192d11ea2043409f813922ca29746f78805145a42a4533937b263a4da47a1904115a2415487290e121be435c8718b8d1bfe40e45d38ba321d22ef499286c10d8e4c64757922b1fae38847bf871f1a463c9468d84611bca3dd27f3c809101a4a5c40591171036497c78588191f763f9c708d0a91c224ab48a588049fcf202c404880d252e20647dd868d1046140444891172556206c92f931d1db61edc3dc914b100a0434725818d031e06f4819910d09623f9c18990451d3a403a8a5c8190d1a18d4411880b239211d48b090f50c02180c76f8dcf2295497e92f92729a8b392c6b9c1bd1f51354e95585051a56029a718c1cb22d5400e073820ea65f077499752a1901a4a5c408926b01ce3e449088e3d037e071c75590a90f6e1a449504d79874a37647648fbf1af148860f18fb52442400c4115167831a47c2968c80d017206f47df838725a1359e09c880f1ace3922784d29701ce3c22677c80d021e0e1476852f38b7620426bcc3e103a938d60f18fb51c69405e405880d202e04546bc4d67875a359a71ac823101e1d5c3a48e351dbe4bca6b3c3ab1f7e359c67781daa267363c8994e0d9c1a459a951c80d022e0e147994f0983c6083a94bc80d252e206c7848819254638c41b6904f05d6013c6a980671ae6203c6a2932d1a6220240828e131e560fb44108d470b3e205c99585c71f66461c7e3908101b13f1e7188809101a354c698929710363c2440c92a306da413c6a280671ae6203c0828f2b1042167c9958fc710463ecc70983ed0b8e461c903932d1a8e205c66f8031071e3f84725804f2556037c07290f9019213cc2dc81d522463c7c8d391c519ee3cf480f8f251c9e3c8c94a90870d9e3c841848d57226143e607280df102e00c41b6804f21f2423c0e580b91f7e15340b78f2302ee47ec692807f1e4a42748084e31901a202494b8f091032206c9518e311c1204142ae8067009e4cdc2de8f5ca66f354c4068809252e3c2440c881b254638c482783671c1204142ae80671c964cdc6a09237172e351459f8d7315c22b2453c8a451c26352c9178d31265a203c40b8d470786453c8de8c731322013c99e88052356492c9528db3078e326463d9125194e40a407480df01ca30ec5e288191c8642f4741934d15b23d147a390db1ab62dfc8b991771ce2474c8fa81cf21d629ac5848e7b1d1a430c51b8ad524aa293478a8b8f14ce42c45d2936926d62eec5688b8b21ce43945d090df176e4d8486a8b87173a2ecc9b690c1187e3a1c66d8e05235e42bc70593129a8f20842cf8f6e9c6338c440d8809101a354c0338d471a12345440b8637252e384c1e38c99020a0f1472b92a5070a4cb49518d73101e3c2440c8fd5148a392c57089911a8a2cfc6988ac90b7a179c74291d31bce418c6d3928e9fa314148314e319a1234c46a28d73101e38c4404880d1aa6019c6a38d15102e4cb440d92a3252e04147098f091032013c2dd8ca7254a392c5cb83c719323f4461d83851bce3c7c6ec922f23ea46ac1e28ecd100a492c6d980ad014e0f0c1de8a4518f629e45708991167e40a456485bd261a27147ae90631a4a39e409e8f9519b6427c8764d09a65a354c40d92a3101a4a5c6b9880f00ce20246a38f091032013c6a28d311042167c6bb930d1ede3e1c684937d102d351e6a9880d1012019c94b81051c96384c6538f091032013c5e28d7315c2203c4c88d45167e4a8c40d8d31159242f407480df01ca30ec5228d47104232641c292a5078a0f0c63d8ce521e616ec2de85ab14f2271458491d323ea379c0c68f1f22de37e470f8dd9245e436c9a58a4d15b229ac5338f451d1a4da48618ad515a2495478a90e52162437c9b5936117224c545c691711ca22e5c5d08bbd21ce4a3c92290491a1e38148578e991952411c7038e0b229e3ca40bb80250122499c4bb91ed21a5382e5e288191c86356c5db8b7f21aa2e1c7058b9d187e2ecc828904ca51f16f44e28ca72052208c815928f215d39466a28b3f254634c49558d73101e29146a38c99101a354c94b88091c2620841c292a51e1220640278067020a392c63d90f30b562c245708ac90b7629e48fa8f1f245e26442de89c523a637e49a58a6b1d1a2b5478a90b126d62934533936915a2439486f9361171a387c56c8f452186495406f80e5078a0f0c67293151bce37640c683bd01d230ec6538bc523564cb4728910100623be48fd8b8724963ca40bb8ba31b66390c6ab92c9176e2ef48758c73248a3a549bd92411e86381482a90af21c23a648718d1ca1e7354c0748c3b101a20240339297020a392c6538f091032013c6b98ae1101e26446a28b3f1a6240a49518ac91c624a1c58485bb0b7a172c8fa8de7031a29e478f88232056387c9178d95244642bc56c8e051e8a43cc9204ce59032) (ReplayFast.packedGroup 6 0x4d1c2dd880aa68f3f6c40d929710224d1c7a4882301ce3d4a9a3c80923e242a49a38e131c7d4d1e40890a9101a4a5c03380e7268e38d471e4e3f90124dcc40d8fdb1c7e3eac40c8811101a019c0738e10a3e338fc7ed88091036203494b924d23e24974704855d24e6202c08292a51e723f742ee8ce71032413c027836b06ce449472e92cb1bb245348a78d59013a3e9c0c6818f037602947f39307227d339e4068e090aba202c08286351df2339c6e488049fbb1a0c3448fdd23d54976404880d1fb6493471f881b24ba1e243ae8f970e2249cc38987050e16497c40c880b1bb635dc082804f02fe37ac3d88f1f1cee019c6778e1321663e9c1e5906301d202846748ffe9f2f47c42dd8f96a4bb47c4404880d1fb6493471f881b252e49744058105254a4a448ae85cb10463e5c38892730f623ae440c8f0f02c6054c73b918f19d2205c15f8f2f22723b228c7c5bd101a4a5c033918ea2cf20347d3916722093e5e8f88e3f252245742e58fb50b7a20247ed924d10164a94406810510364dcc7cb8819009e41c431b88171e5e4d343488031057e385c0338de7264d4d3640692970f6e4d347c891869f2f18d48385291901a2024405810523e23f6c9268e3f10364a5c92f817d26e64a4440c804f22463974838836b0c6e205c01882bf1f2e053a948c6350d1a4a443a286d50f6e03bc3df8f62a4bb16ec8f8d297102247c470480e7223147c67ed8811252e47c43c487571046039c7a951f190123f6c926880d1036204492f93731c7e3eac40c929700ce039c93c8e10a547013c4068809020a4dcc40d8de725463e9c0c681bd037644940b785c506ce44146ec907123e209947524fab90224a5c31a92e921063eaa71fc80d10362024286881124be4a5c955927910164be47ed937f1ea6208c8418637102e38dc40c8e3f24ba4dcc6b84fdb9012206c40692971e163f6c70487370e723b7c03392a10aba202c0828e131dea453c8a690a9102e4bec7b7909b1aa63c446ac8e531efe409c04f8fd50d913b7e4048fdb10363b7c7858e09101a15744058105229a453c94b80671dea4cd497d80a51c96205c4108f7f031e1bc46778ed50bba396276fcfdb1c124a5c40880e722313f6e7ed90a91dbe202470985bb1015340e3368fee9fb73b7c78588091036203494b8fdb00ce379c68181051c263e9c6e68e0d24923e14801915d0b9616f42dd88231af220847b786ef25f63b0432f876f102e3a8c8a680ab01ca03a406f8cf919a6393c9388e630e2234e48e288191a9e3e244124e4f9c1a1a443468819009e3e5c7278fa30726454a938c80d031e06344048ff710364a5c3db8f9124e20e4c68b92cd1ece44f46b284ad1ddd49c641192710d9a3bbc7eb8d8f095a372c7be4d799c2620340338de71e164a5c67783870ef635e47bf5249901a019c9558d531d8220826e6c80d10123f6c033881b1dbe340c7d3818d1c2604146f38f0b252e37347c2900322ba172c2de85bb24924b6c4108f6f1d3e4bec40b8ed51d46453466f92e91a222064348804f1f4602e40e58f2326024b5a924c7350f62418c07486c8a5b72024709880d070e33bc41180671f4e06340829297269a1a443468fd51032039406f804f1f4607449bb8cd719ca4ac47bf500382fa400a7c2c0671f6606f48ae928725ee16f471c88169b9b20344048fdb00ce206c76f8d031f4e063470981051e164a5c95585051faa373483187b71f22354c4108f6f1b6a3e1474f92db25f6205c0bb817f1daa208c7518ef32492334c9868d2910323aa4897863503e247747eb4d538a0a4aac709880d00ce3c2c94b8d15070e354c40b92fb1c723bdc7df4d038b76202a7edc80d00ce20344048f0b1dbe3f6c6818105103645b440b88210cda3ef4717850d252e379c90c8fa7031a3afc97d8ef522ba35dc751817702fe3ed42dd8d751a221a443468fd51e9a206406f80a31a96353c0278f25238a3e346808cd89a233f9c3db83931a22345c7c88f671b0635947eb4d038b76202a7edcedf0a1a3c2c404881b101a4a5c7ed915d1f6a172c2de85bb1046202c08292a500ce33bc6f38fa71e9a340c99c8d79874635e2681c80d031a16ec40592a5252e35d49a64f4d90161a443468fd5103202840278f1f1d463e8c6ec81d124ed4d3641187b71fce3e4466b4fe790461edc7c88ea91c633f146c786ce9aeb16ec40581050b7a49cc39a87b11d7235d40b18e30a31f463c7df916a9fb720340338edf1e16203440d8809252e16ec2de880b020a3e9c0be914d0062039c8018817037a38e276fc80d1dbe019c406881120663f6c8548821252e410c71a80e71c7940ce406806725413f6e40892971c5e208c0738f529dbf2034033880910224a5c76f80e724f13b7e40880e710163b7c404881b1e164a5c88c8e3d1c221bcc2e28fa91a8a4b4409f8fda9c23202494b91191c7a202c2e28fa91a8a4b4409f8e149f37383499c8d231e4938561578e1501613b7e4088edf01ce3e6a76fc80910224a5c07392789f372064346881b0c6a3e6c406880910224a8492f92971a9a3d4c71e8fb51fae3b7c70887b69dbf208c40c868d0c6a20343df87b90daa452c33088051dbe0434819818f1c953e6e406880910224a8440d925f1e16474c94b92ab2572445c280850b09fa4dfc6a68f531c7a05ec0c1882303c23e6c7f3934d1f52))) (q (q (ReplayFast.packedGroup 6 0x29b44058a7915c24d6474691f5020a48640bb92a51f4e45bc56c8ad514ce42a40c690db1e8a3c549b490c321622b4492a936b21ca2e4486f917126c24bbc7e78e0d22ce3dfc1a493731d923ae28b3d297101a206c4048fdb206638242cf859d19de019c6f385e90b7a385495580e90b76202c08292a501ca037c0bb921921523e9c0c68b3f161233845708ac9148a474c8d289c527024d744c88df9149a29b49ac8ad91e8a430c92a8a791d1a2b5478a90b126d642f48b790db172245c48fa8a6726d22b4487290df26c24bbc7e78e970e223ae440c81cb02c63b241d491669d2f383440d863716122024819880d1fb616740338ce115c22b2452291d3234a27149c0935d132237e45268a6d26b22b647a290c324aa16ec4058fa7031a4a948fa8a791876379c677859f1932329c94b8e971a3641c484d93890c2e4a3c92292412692104c6bc4fcf8b76202c9748fcf10321a443d8804f26e63c7c7d18dd926ee443c7df52ef901630ec63d8c99194e3a5c40b803106a60afc9778ea3264e47ec7b98d591786349c411902b1bb237546ca9223215e381485f8baf04aa2eb270ad0331c123f6c40485e90b7a20340338e151e660e1c831c80d1fb640cc2ce80671c96202468a88170b3e206c94b906326e64bcc77b880b1f7e38e270ac80d020a4bcc40550339fb64a5c40890331c2a20842d0880f01ce3532984c82326124d2270ac80d1012385403390429c2b4a5c70a8e092232039c4084e1590224a5c70a80e72231385640892971c2a039c71e4e159c2a3b4440881e3104607dc0ee880902fa3854819880d1036497c8548067101617147da880d1c9635140c781bd10323e1c31a868d1c6e3eec71092a921ea36f43dc8f611b0a3f0a70ac80d00ce204494b8e1501ce446270ac811252e38540738e3c9c2b202409c8a2d1022060c0bd880d1036497c082880b0b8a29dc086880526e63f6c81985a1193229145a08ca7252e3a5c56481dd03c607dc57088232692491470a8d0322ca3ac40c681bb037a29747d4910d19fa403c40b8b9923dd385640881f7101204fc406881b24be041440585c5021a20149b98fdb2066168494b83871c2a3d2c40b4e159c2a38ca7a5cf4b102207dc40688091036497c082880b0b8a42a41c3813f26e63f6c81985a1252e3b6c74082b92442420c71b8d651032455c69191fc9db7078c411880d020a202c76d8d71103148860fb8105101617147a881e310463ed409f810d100a16847408ed524423f4c71d8fd7258a3c0c72d84cb23823e6c8fe4f038f461ac47814e3b8e5e38ea7e9c8230982123c24d8eed1fa6454439787a30da93d2e7ed84c9206547064058805103211d48e090f51b7a376a7edcfdb101e20244068f4b00ce33827a5cfdb101e4a5c40880e71a99410e407881103ba4a5c4069069030e410c7a58385070e359a7edc8091036203494b8fdb23e2019c6f392a125aa398c38892730e26497c40c8e091016013c0828e131f4e05dc75c91c51e3e42a40c681bb039a072c7e8915d0b9616f43d890b322d63e8c8b382db1a32347c4108f8b254e40f440b8d2123f5347e4118e77074a4a747bf8d1f0616486c9054fd1a5563f4296ac80d101247c403392a11bce3f6c40d929725aa38242ae880b020a384c85485eb1c1e208479b8db51f164a9c70680e501d2037c76a8757102e208c01891fb246e45a499f83e11aba334c02780391d6644bc40c81ef0c6a1a34412830f0d99383e406806710163e9c0c78105252e33bc77c88170c6e426c8928e0f037607341a4914f229a356493b85cb1e5a3dfc2de809f1a554b56406880923e2019c95089911fb6474c8d28b09194e4a5c74b8ac9217a4b544108c970b76202c53c91f5020a384c7fb8e1f1e6e3cd45708ad91c1a3b043338f8b22de3d14073928701d2205c5cc87570b1616248618b3f1aee30ec8fd8823205625e451790c724aa271485790eb22ea4e0486c937b216a293c5358a671d1a4da456a8ad11e2a439485890df26d64d8440688091bce206c94b8c7b20e218d435e86b310321edc617804f253e350c69083931f7e459a96ac80d101247c403392a11fb6206c677937325aa16f42dd880b1c264a947d390a9200645747da85cb25b6339477a88170c6e41c2672ce0d020a4dcc033817f20e222ac31a881719ca037c80550039012202c406810500ce4a5c0be80e720063f547ae8d15202e4a8c7109256a5ab202440691f100ce3f6c40d92ab1a2a205c31b9070a3e3202440d880d252e47c4706866d0cd22244410881706a64b548aa83851f4a4d1c731871124e61c4c92f88191c12202c8ae804f020a172c98b91a6a68f3e9440691f10cda20844048669102e0d4c40d93471c12157477a880aa68f3e948f8866d1042203494b88091c1a19a440b835322aa0e1c1c292d5112216ec405934722ba3ed42e5882322720e9466b8ec907c63faa9a3c80d10124a5c8f88e0d0cda2084334881725aa0d4c8aa83851f4a16ec405810502fa4d1c40c804f224a3b246ac9168a68f206c7ed863520e13e9694b88111f4a382407391189f4b2034404881123e219b441092971c1a19a440b835322aa0e1c7ed806701ce00c493c8e1510163efc2e28e371f4947c6404881b23e24d1c7a490a90aba384c4054f49a68e382494b881101ce44629a3d1f10f5247c485488091c26) (ReplayFast.packedGroup 6 0x38bc410838110124a5c709871326e64554051880d1fb638bc4108381252e2024709871326e643ec7f78f7b1d624be471e806725a2171488652f98b76384e4068fdb1c5e20841c088091c26202a68ac80d1fb638bc410838110124a5c709880b1a2a206c97c855d26f1345668a80e7102220347ed8e2f10420e0470985bb1015345640d8e2f104220340338d15102e3f6c1c08e1310164a5c95b90fb1da2446438993730b723fbc8aa8ed3056e47a2768ce2f104220340338d15102e3f6c1c09297256e3b4487d813f0282416c7f79281056e3b4c7e684f323d14ade95b8820a1f74aac4068fdb1c5e20841c09297101243ec402916510163bcc83891190a0a019c68a881719fa202c7d4881b25f2202c31b87131e023ac47c74ef390124594405880d1fb638bc410838121f6201495592971c123bcc28685010a1613f44089117103646d440c847524223eec38b86351e1637149568eb122aa4bdc411872123921c7c8db8d4d1ec2346c3018817225a43d41598e2b0d2247a27b0cf611b9e36447e152f7a52e4bda8dac809255620347ed8ef30a1a206c94b8e2f1042204488b8e3d0a0238248b2880b07020bac38991b51c36377c76a8eb123fa104c6b992bf25a201d46ea83df0f4a0ff48a8825d0d4a458a8fec809252e3bcc97b88229de74594405880d1fb638bc410838121f6201495580671da2345409f88171de6416c15b8cfd255613a48fe5165901a3f6c71788210702384a717ce2f101141c6955850d2231484640d8635242241c2717c81b252e38bc8b28ff101ce44627f8cff122ca3a6c3ab911b252e428438991611c5e43ec40285a11c1205f491c80e71a9a38f48b68fb51032452c7dd516da52e428440691611c7a019c2e28d72a4734a5c71780e71ea53a6e94b8e2f1046039c7a951658b7642826b9cd7322c942868b08e13101538be71785bb102138be8b08e13101545864069297223645848548ff11fb60e04717882325ee0f6c85085a10cda3a6c91c838f103645b47de92e503c6461c81e8d8f1f8a472c7848819252e208c97d80e71ea54bee4068823071e080403392fb23b63b5a972c5bb10213ef6405880d1fb60e04854911b252e3ef4408817d25c93ef6406880b1036446c3368fdb252e45848548ff1070238bc41192f70b4245b440b83db1f7a48e41c7838d23fe206431a87111dea382496f8fd71f66481c6c151ff9016208c1ed880d252e47fc96f8fb3253a1ed48c38e30a5ef4aac2868f52a2c316c48b08e13101545868b092f70b52039c40852f79036446c3368fdb22c23fc42d090a9101a0e048b688172472202c97b92ab0b4220447b48ef4a2c3446c8548ff1101a3f6c1c08e2f104645842d48f54a2c3206c88d8fdb22c23fc44068381252e202c93c85a11ed242a48b688170cda48e477a5161a23642a47f8880d1fb60e0471788230a1a3d527f8d297101e3fc440880e71a9946de7dd871b08ea46dc8b04ff1901e446c7ed880d0a1a169c7f883df07ba4cd40828101021e202c7dc889b265d3ee64078fb9101a061c9288e491cd23ef485492d2a66b4cd44074ff19036446c2d3850d101a203c3368fdb252e3dec7f88105021e202c2ae908f030e4cbc67083fd20fe358a670c80f101a066c670508f820a16a44054ff1a66a203a88dc80d2236039c4088ff1020a16ec4054ff19036446c0738811101a019c7f8880f0b3e3f6c76890a91e564aac8478f9120be0f6c7bb915ca11f446c07388110b76423c4068fdb1da242a488d80e71022019c7f8880f0b3e3cac7b788171c96379c4059287246e0d9467a508fa236039c4088e090b764a1e4068fdb00ce392c0c68ed1071e3fc4407911b01ce20442cf92870b960e346f38fb321523cac7b780e901ca037c955929710461ed43d985bd211e206431a8fd7213e1b3288dd11b101a019c7ed92971d82351c408911924f238f46a68f531c12202c40d880f10464ac409f8ef31e7e3aac0de91c30b8a45ea8e1c06705d648448e14f3f901a202c033810d100a3cfc0878f5121520e041c78199249a48447df86ef0de6458440b919f19be3e441f883df200e45ec6ea872f09d237a47af52b1901a4a5c6a38f5310463f6c6a6880f1036204471e81e12232060c0bd8e0900ce3b047958ed11c964844854818d037a06fc958924d102e4bec7908cdf242e4ad49c28cd305ba13cc27486c90d9e18d435293051031351e4068d47020a16ec4054d47901a019c7ed8f2b1da2392c7f8880f1fb6203403390a9031a206c6a388170b7a4e128e1c69105ba0ba48e18ea6a2374a5c88d80e70b5649e42d8880aa23716ac4084fdb9fb616ac40880e710124a5c7ed92790b62202a70dce1b22363b3c40b509fa13e44ca7edc80d10123f6c8198e151042167c407806719c1385640490331c2a203c99a880d020a16ec4054e15a0663f6c2f2881b1fb640cc70a8809101a49cc2cf8df91df2205c768838700ce379c677929726e645349ac8b3f0b7a418c95580e9013e3f3c74b8f7ea6b340cc2f48fda9bf3203408285bb101538568198fdb1012203470a88210b3e203c0338ce09c2b40cc4048e15101e4cd440681050b76202a70ace0920663f6c404881b23a646944068b09159242f494b859f0b3a29144c8806719de379c2f48b3f0b7a271470a93811bf24aac07280e901be4d7452685bb19c2)) (q (ReplayFast.packedGroup 6 0x204497a8fdb23e6202c2168ee902fa2022978d2251022208497a8fdb23e6202c3d387b508524bc49bf8ee902fa2022978c821244a204421491f310164bd40228fdb0b86039c03292f11f260fec95b537fa3e6202c912881119d24dfc0be8808a5eb47cc40588070b86203497a906910423c5408a806d1e553c5640d92251022201c2e1880d20d2208478a92f5085247cc40583811cea48a47138d3b10461fac44c88052436205c7e68efb259e466c776836d1c1a41e4249907d1aa2352471091151afe3e847a8920f1011486e40385c323e6486c40d92251022201c2e1880d20d220848f9880b25ea0e0473a8f150852447c7b28d3b10461fac8e881bb224e404c80d8819068e34548aa521b901a202c0828808a0d334ec41188070b8620349128f1525ea204483484292452389c3f5889923e6202c40d921b102e3bd44038899244a20449148f1525ea41a42148e271a76208c3f5881b2436205c1a98808a0d34bd43d78f151a76208c3f588070b8620348f9880b244a204440d90691012041475f924d0cce205c77a834b06a23b2c80d83f91ce941a691292f5100e170c4068f1523e6202c407818720d20fdc7fa8808a613205c5cc9308a5eb4bd440c8f151a76208c3f588070b8620348f9880b244a20240829013215248647e081bb039a448404d926aa15320248f9880b244a204485492ab2572415474850a9a3e6202c97a88191e2a201c2e1880d10120414809815702a64894408881b245234ec41187eb113242a47319259102e48c490d926b104207349638e771f4e025c8a650a9a15247cc40592f51032201c2e1880d101204149128811103648a469d88230fd642147c8926b2462496440b52f590363c549148d3b10461fac40385c3101a22648f9880b244a1c4431a92f5215242147c8926b0a0248c47b588171e163bd297ad1f31016201c2e1880d244a202473a81051f8248a440d8f151a76208c3f5889925ea20142388e2b1bee48dc7828817202648c48024e2ba3e6202c40385c3101a489440492191c56226497a880508e248a469d88230fd604147e08d07222a206c31a86cd25d2063c7db880f0e223c547ab906d099e00cc8af8f6b24d639143e487d1210a357c6d08df324793d5e40387eb103618d4402847125d21c447ab8f6b24fa42149018da119f5341e95585011a0e3a4293ec81b0fd61c4431a915f0e3a201c97486cd222a3dac3e487d1210a368493e923c9eaf2014238810510363c2c8a68ef51eae205c6df8ef120513c5691291f3101620440be88089a7734ec91288111e2a10840f191f31016206c9148f5310421fdc40385c3101a2264404810502fa3a44955921b102e49648b4881925d21c44336865724d63e441f09085203a1ddc70e4d3ba44a20440f191f31016206c9148f5310421fdc40385c3101a226469d8d3d022e20240be8e91246e4aac90d88169c3b47cc4059225102205f491487f7100e170c406889921521d2470e8fc11f6e07348099125103238849748635222a1dac6be86cc9e2b489440881e323e6202c78a88089ea7489440881e323e6202c2128f15101148a691292291ea6208a914d1f310164894408922902fa2022802c1cd24d548a69129229244a40144078811238e1d5c410842d1e19471e9128811238e20842168f0ca38f48948f9880b102220248e380f31e1a3a442158d30a38f48944089005101e168407988070b8620349128811101247cc4058105200a203c8e38e9121ee49e26aac5b30b5a35528f9c5c50b8235528e3c811085a446287bd05510363f0487b91c7031e47cc9715229902248a49008863223d401640881dd20d2218c890506d80663c2c8a64d3183fa34c4935880720aa170c404880d0b8a202c082906ca0ab206c82a90a910d2208c0fe8b4103f207ec9148d311386201c80283c7085a21fc1e28c991876329c9a4924503ba1a3c570922b0b662c240f081df263626449358f91038a071c84285c50b8629744d48e630e221c2c4058a79101a2b247e4906f224e20645e2926f1ff2387c85e8ad919fe010c0cd810522de3d1405380ad1486436c8618ccf26ba495493390b11fda3cea98dc42d100e48c41e18817100e17144058ef52635401682a90a910d2208c91481fd1a62201c410875707ee40147c881dd24d616848dd8e9f21ee19946c5500590d2208c4108d31245240140fc81fb03fa421439590732662166c935880d1cc6202493a880b020a4b1a842c8990f6d41560ee880e9ea7204407984271ea53f3632e8fcc9e2b20440be911ea6bb46949c0935d14d63a3451b8a4d14ce4da456b8f1521a22b845699055210a4d9a912d2250b7a201a7f6cfed22e135567ed88069df7206434a8efaa027404c4054f7590363dd4378915ea4df49bc4078d5510114d9e9b38f42a44b16dc7ed4f6d809e3db26f9d01d1be648927adcfd500d23d6a7b6cf6d24c134569558e0d1a293db603482e71ed939ce405804f241a39cc9875261a4c23efc02f8f86a577202408392baa61f4c3c40551bba3762082987c04f224a4c3c89150298c663dd2773cee7101d4c269849028a6934d24814cd31205142d651b90b49fb73f6c3fd881aa6434c8440c4fdb901a019c7ed4d1586324ba27edcfdb10223454704929701ce44627edc809101a3f6c717882107024864405889b1a2b206c68a880d1fb6) (ReplayFast.packedGroup 5 0x12f5244a204407392f51fb648944088ee91dc647cc405912102fa2022774d2f523e6202c912881110423ba40738f6502fa2022774c821244a2044774842d22313ba6912881125ea3f6c7748805103647cc4058d3510461fec65385c3223246ac404817d24d635548e985991b524aac4489121240207748f38819263a37bc7b6531da44a204497a8fdb11422084774880523e6202c0be926b1a6a208c3fd931d0b32480489081dd23ce2064925804f241a4b2c73985c31bae3b9c2b58f6d1bea3aec7ea8ec31ea23af26facdf51016013c0be8fdb24561edc83d87bb228a3af436981051f623a941329122a4974bd48f9880b244a20440be8e731bea2084027920d25963f6c4508ee9100a44849358d3510461fec2e18689249643bc91588170c0e41ec6ed9061020a4afc80983a90556070c88e819f1f51479e97a8fdb11421fec98e86350d1a1b4c3db869d0f76479c7734da99036489440892f51fb6228441091f3101620240be926b23a6166469a88230ff6329c88c91ab1aaa4c746d492e91eb247942b58f51020a45126d4d2f51fb647cc4059225102205f445088211dd2201469a88230b8620640278e73241a4b2c6d487fb25ea3f6c45085c323e6202c912881101ce3db47ad8def19d233ec6eb88171d4a19849094da9901620440be8fdb0b3215ac2518da9228a3d4495e91e509a136a6405881102fa3f6c2bc81052026039c75e8da903863ea28e9d2f5244a47cc4058811101205f440781dd01ce44826aad1f310164894408817d10363ba464c92f51fb6170c4e28d5523a646949c088a114f247d470f8e6116122d0438587b10e0a1c4492f909924de20645e28ac71ea2042407f90b5146e39cc56c8a6b1bea43147468ddb21b62b5467f90cf1ffa430c9bd9255149e299c9b48ad121a242c49b58b9122e241844078ae303ba439489090df25564d846749308a0c31664830526b8ff64bd47ed88a123e6202c912881124d6039c7c89121038a071c75d87b71cc61c449905119a5ea47cc40592251022039c88c817d10113d6631a868d19f534d6410881103c6109469a880899f733ec7ac4ee9a3e6202c77488212576489440891f3101605f44044cfb8cc233ea774c81b23e6202c774810710113ba641088171dd247cc40592f5008a4bc47c98817244a204441091f310164dfc2128823224a05f440451258c6e1fec97a8fdb114247cc40592251022449484c9121240207140e181dd24d63aec407866924561edc2cc86d30f761efc8af8f751e163baa7c9d2251022039c97a537fa3e6202c9128811223205f44044ee9a44a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000200000000200001000000000000010000000000001900000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000200000000200001000000000000010000000000001900000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1_H2_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000200000000200001000000000000010000000000001900000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 59, 60, 112, 168, 189, 225, 253] 0x2000000200000000200001000000000000010000000000001900000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
