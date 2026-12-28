import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xc157b2f4)) (leaf 0x12e23c44887)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x118e2a26c)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xed5d3254)) (leaf 0x1822fc5c8a1)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x1546a128e)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xd8daa248)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12fe5827a)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1025fd260)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x18bf102ae)) (leaf 0x1fa3ec3e87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0xced96242)) (leaf 0x115197)) (.fork (.fork (leaf 0xa21342280d) (leaf 0x124e42482)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xf7de825a)) (leaf 0x1b2324638c5)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x16fed829e)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x12781e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0x13ee764ea)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x10d613266)) (leaf 0x1fe37c6b89f)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0xb5d642c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 4 7 (by decide))⟩,(up h 67 [68, 71, 75] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 29 7 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 11 5 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 36 4 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [61, 62, 125, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(inc h 8 6 (by decide))⟩,(bitC h 10 1 4 (by decide))⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 33 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(prev h 40 6 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xc7d8830e)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x11ee3646a)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x12c8a8)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x161ebc296)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xdcdb2362)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x134e6227c)) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x108e0a412)) (leaf 0x1f236464899)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x119802))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xd45a1246)) (leaf 0x1ba2844e89b)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x12a64d276)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xfc5f125c)) (leaf 0x1de33c6388f)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x154878)) (leaf 0x1021fc2083f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xe75c738c)) (leaf 0x1f62ec4d83b)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x149e8c288)) (leaf 0x2023fc7e8f1))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x11361f26a)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x14621c42883) (leaf 0xbb56f238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(prev h 6 6 (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 31 5 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 12 6 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 37 7 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(inc h 10 3 (by decide))⟩,(up h 78 [77, 80, 110] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 34 7 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 21 6 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 28 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xc3d802fe)) (leaf 0x15a27446885)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x11c63126e)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf05d93b0)) (leaf 0x2023045c841)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x15aeae55a)) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xdadae24a)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13e84c)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x105603404)) (leaf 0x1ae34c63897)) (.fork (.fork (leaf 0x1fa1f43d85d) (leaf 0x2b5)) (leaf 0x1f23645c899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xd1d9c336)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x128649276)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12e8ac)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x1776e72a2)) (leaf 0x620b414825)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x128820)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1438d6)) (leaf 0x1fe3dc5f87f))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x10fe18268)) (leaf 0x1ce38c51863)) (.fork (leaf 0x1021fc3c861) (leaf 0xb85692d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 5 5 (by decide))⟩,(up h 70 [66, 78, 86] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 30 7 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 18 3 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 12 2 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 24 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨⟨(up h 62 [61, 46, 126] (by decide)),(start h 2 (by decide))⟩,(cycle h [76, 92, 108, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 9 5 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 34 3 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 127 [123, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 27 3 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 64 [63, 60, 48] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xcb58f240)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x121e3c272)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0xf55e3258)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x168eca29a)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xdf5b724c)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x140850)) (leaf 0x1fa3d46e87d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10ae0e41a)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1fe2043f83f) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xd65a5246)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0xba15429815) (leaf 0x12ce524a2)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xfedf625e)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1857032aa)) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xea5cd252)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x14fe9828c)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x11562326a)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14a22442883) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 32 4 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(inc h 19 6 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 13 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 10 7 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 35 5 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 66 [65, 68, 82] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xc257d23c)) (leaf 0x13222442809)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x11a62d26e)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12b826)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x1576a7290)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xd9dac248)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x130e5a27a)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x131832)) (leaf 0x1be35c698c7)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x158900)) (leaf 0x19a31446885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0xd0599244)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x126e46274)) (leaf 0x3e83e07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xf8dea25a)) (leaf 0x1a232444849)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1736df2a0)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0xe2dbe24e)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x141e7c284)) (leaf 0x1fe3ec778bf))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10e615266)) (leaf 0x116a2b)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x11b886))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 5 2 (by decide))⟩,(up h 68 [66, 76, 4] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 30 3 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 11 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 36 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(inc h 9 2 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 33 7 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 68, 36] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(inc h 14 4 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 26 7 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xc958b240)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x11fe3846e)) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xf45e1258)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1656c3298)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x12689c)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x136e6627e)) (leaf 0x1fa3ec7687d))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x109e0c416)) (leaf 0x1be36c6989b)) (.fork (leaf 0x1021fc3b86f) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xd55a3246)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x12be50278)) (leaf 0x1f23dc5c879))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x12f82e)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x1f21e43b869) (leaf 0x181efc5f6)) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1298a2)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x14ce9228a)) (leaf 0x2023fc788c1))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x11462126a)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x11621441803) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 7 2 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 31 7 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 38 4 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 25 5 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 10 5 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 35 3 (by decide))⟩,(up h 124 [123, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 60 [59, 52, 124] (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 28 5 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xc5d84306)) (leaf 0x15e23c4380f)) (.fork (.fork (leaf 0x1921a428849) (leaf 0x11de34466)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xf15db3b4)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x15e6b5294)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xdbdb035e)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x133e6027c)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x107607262)) (leaf 0x1f23646b899)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x2bd)) (leaf 0x1fa3b46e8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xd2d9e33a)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12964b276)) (leaf 0x3ec3e07b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x153876)) (leaf 0xfa1b41e82d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xe5dc4386)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x144858)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x111e1c268)) (leaf 0x1ea394718a5)) (.fork (leaf 0x1021f43c841) (leaf 0xba56d2d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(prev h 6 2 (by decide))⟩,(up h 71 [67, 87, 7] (by decide))⟩,⟨⟨(up h 36 [40, 52, 100] (by decide)),(prev h 31 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 18 5 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 49 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 12 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 37 5 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(start h 6 (by decide))⟩,(cycle h [102, 110, 118, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(prev h 9 7 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 34 5 (by decide))⟩,(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [22, 30, 54, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 15 3 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(inc h 27 7 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xccd92242)) (leaf 0x13225c49887)) (.fork (.fork (leaf 0x19616c2580b) (leaf 0x13a844)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x12d8aa)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x16c6d129c)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xe05b924c)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x13b66f280)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x10c611266)) (leaf 0x1fa3746685d)) (.fork (leaf 0xfe1bc2f83f) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xd7da8248)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12de544a6)) (leaf 0x2023e4748b9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x130830)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x188f0a2ac)) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12a8a4)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x1478de)) (leaf 0x54028))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x116e2626c)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3105209411021441004) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(inc h 8 2 (by decide))⟩,(up h 75 [76, 73, 67] (by decide))⟩,⟨⟨(up h 37 [45, 5, 101] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 13 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 39 6 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 26 3 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 11 3 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 35 7 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 46 1 (by decide))⟩,(filled h 19 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 29 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x11e88c)) (leaf 0x19224444885)) (.fork (.fork (leaf 0xaa13422805) (leaf 0x1378be)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0xee5d5254)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x1488e0)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xd95ab248)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13065927a)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1035ff260)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x18c711620)) (leaf 0x19231444885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x122814)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x125e44274)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xf85e925a)) (leaf 0x1b232463889)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x1706d95b0)) (leaf 0xc216410819)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xe1dbc24e)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x142854)) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x10de14266)) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0xb6d662ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 5 1 (by decide))⟩,(up h 68 [66, 72, 100] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(pinD h 47 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 11 6 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 36 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 23 6 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 33 5 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 14 2 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 26 6 (by decide))⟩,(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x120810)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x11f63746c)) (leaf 0x1e23bc6786f))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xf3de0258)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x14c868)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xdd5b3364)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x13f84e)) (leaf 0x1fa3ec7a87d))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x10960b414)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1021fc3d877) (leaf 0xb0559232))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xd4da2246)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x13c848)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xfcdf225c)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x106a0b) (leaf 0x1816fb2a8)) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xe7dc838e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x1458da)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x113e2026a)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x12622c42883) (leaf 0xbbd702de))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 31 6 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 12 7 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 25 4 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 63 [64, 61, 59] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 10 4 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 15 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 28 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xc4581300)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0xd212422809) (leaf 0x11d633270)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf0dda3b2)) (leaf 0x20230450841)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x14a864)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xdb5af35c)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xc216424819) (leaf 0x13365f27c)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x106605262)) (leaf 0x1f23646b8c9)) (.fork (.fork (leaf 0x1fa2043e85d) (leaf 0x2b9)) (leaf 0x1e23a4688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xd259d338)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xc214426849) (leaf 0x128e4a276)) (leaf 0x1fe3dc738d7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xfadee25c)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x17a6ed2a4)) (leaf 0x7a0ec1682b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xe55c3250)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x145e84286)) (leaf 0x3fc7d0f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x110e1a268)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1021fc30841) (leaf 0xb956b2d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 5 6 (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 31 2 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(prev h 18 4 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(pinD h 49 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(prev h 12 3 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 37 4 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨⟨(up h 62 [64, 46, 126] (by decide)),(start h 4 (by decide))⟩,(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(prev h 9 6 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 34 4 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 15 2 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 42 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 27 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x121812)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x122e3e272)) (leaf 0x1e23b4688b1))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0xf5de4258)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x14e86c)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xdfdb824c)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x13a66d280)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1338b6)) (leaf 0x1fa3746a89d)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x11a884))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x124898)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12d6534a4)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xffdf825e)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1568fc)) (leaf 0x1021f43085d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xeb5cf252)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x10218428821) (leaf 0x150e9a28c)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x1368bc)) (leaf 0x1f23c474869)) (.fork (leaf 0x3105209411822042804) (leaf 0xbe57523a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 32 6 (by decide))⟩,(up h 120 [118, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(inc h 19 7 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 13 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 39 4 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 35 6 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [46, 48, 62, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xc357f2fc)) (leaf 0x13a23445885)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x11b62f26e)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xefdd8256)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0xd219431845) (leaf 0x157ea8290)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x12581a)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x13165b27a)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x104e02262)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x18ff1862e)) (leaf 0x1422744c895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xd159b244)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13b846)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf95eb25a)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x151872)) (leaf 0x10218420821)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xe3dc024e)) (leaf 0x1101b9)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x142e7e284)) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x134838)) (leaf 0x1d639471863)) (.fork (leaf 0x1021fc3e861) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 5 4 (by decide))⟩,(up h 70 [69, 66, 78] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 30 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 18 2 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(inc h 47 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 36 7 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(inc h 24 2 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 9 4 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 20 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [16, 32, 48, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 41 7 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xca58d240)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x120e3a272)) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xf4de2258)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x14d86a)) (leaf 0xd212414809)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xdedb624c)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x137e6827e)) (leaf 0x1fa3d4768dd))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10a60d418)) (leaf 0x1f636c6989b)) (.fork (leaf 0x1021fc3783f) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xd5da4246)) (leaf 0x1ba2844e88d)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x12c6514a0)) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xfddf425e)) (leaf 0x1e234464851)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1558fa)) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xe95cb252)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xc217c28821) (leaf 0x14685c)) (leaf 0x2023f47c8c1))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x114e2226a)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x12621441803) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 7 4 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 32 2 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 13 3 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 38 6 (by decide))⟩,(up h 126 [122, 118, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 25 6 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 10 6 (by decide))⟩,(up h 78 [80, 70, 110] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 35 4 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(inc h 28 6 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xc6d8630a)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0x1921a42c849) (leaf 0x11e635468)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf25dd3b8)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x14b866)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xdc5b1360)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x13466127c)) (leaf 0x10f1fb))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x108609264)) (leaf 0x1b235464899)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x63e)) (leaf 0x2023fc788ef))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x123896)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x129e4c276)) (leaf 0x1161f7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x17def42a6)) (leaf 0xfe1dc1f837)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xe6dc6250)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x148e8a288)) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1358ba)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1021e430841) (leaf 0x11c888))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 6 4 (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(up h 36 [44, 52, 100] (by decide)),(prev h 31 4 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 18 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 50 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 12 5 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 37 6 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(finish h)⟩,(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 34 6 (by decide))⟩,(bitC h 58 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [27, 31, 59, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 43 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xcdd94242)) (leaf 0x1ae2644b887)) (.fork (.fork (leaf 0x19a1442684b) (leaf 0x124641274)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xf75e725a)) (leaf 0x1ce35c63847)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x14f86e)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xe0dba24c)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13be704de)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x10ce12266)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xb4d622c2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xd85a9248)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13d8ca)) (leaf 0x1f23645c879))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1015fb260)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x15787e)) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xecdd2254)) (leaf 0x1101bf)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x153ea028e)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x117e2826c)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xc057923a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 8 4 (by decide))⟩,(up h 75 [76, 67, 107] (by decide))⟩,⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 33 2 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 13 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 39 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 11 4 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 124 [108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 23 2 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 17 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 29 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x11e80c)) (leaf 0x19222443885)) (.fork (.fork (leaf 0xca15426845) (leaf 0x13783e)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xeddd4254)) (leaf 0x1822fc5c841)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1546a1540)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xd8daa352)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x12fe584ae)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x102dfe260)) (leaf 0x1b235c698c7)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x18c7112ae)) (leaf 0x2023fc4087f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0xcf597242)) (leaf 0x13225444819)) (.fork (.fork (leaf 0xba1342280d) (leaf 0x125643274)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xf7de83ce)) (leaf 0x1b2344648c7)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1706d929e)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x12789e)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13f6774ec)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x10d613424)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0xb65652c8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(pinD h 5 0 (by decide))⟩,(up h 68 [67, 66, 100] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [95, 92, 32] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(prev h 46 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 11 5 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 36 4 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(inc h 23 5 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(inc h 8 7 (by decide))⟩,(up h 76 [74, 68, 12] (by decide))⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 33 4 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 20 4 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 40 7 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xc8589310)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x11f637270)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xf35df258)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xd219424829) (leaf 0x1626bd296)) (leaf 0x3205404805)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xdd5b324a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x134e624c2)) (leaf 0x1fa3ec7a8dd))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x10960b264)) (leaf 0x1f236464859)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x119882))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xd45a1340)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12a64d498)) (leaf 0x1f23dc7a8b9))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xfc5f13e0)) (leaf 0x1de37c6788f)) (.fork (.fork (leaf 0x105177) (leaf 0x1548f8)) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xe7dc8250)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x14585a)) (leaf 0x2023fc7e8c1))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x11361f43c)) (leaf 0x1de39c718c7)) (.fork (leaf 0x10e21441803) (leaf 0xbbd70238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(prev h 6 7 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 31 6 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 12 7 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(prev h 37 7 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 10 3 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 34 7 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 15 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 28 3 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 65 [66, 67, 1] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xc458123c)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0xd212423845) (leaf 0x138840)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xf0dda256)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x15b6af55c)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xdb5af24a)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x13e8cc)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x105e04262)) (leaf 0x1ee35c69897)) (.fork (.fork (leaf 0x1fa1f43d83d) (leaf 0x2b7)) (leaf 0x2023e4608b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xd259d244)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xc214427849) (leaf 0x128649490)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xfa5ed25c)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x152874)) (leaf 0x7a0d416825)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1288a0)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x145683286)) (leaf 0x1fe3bc5f87f))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x110619268)) (leaf 0x1d638c51863)) (.fork (leaf 0x1021fc3c841) (leaf 0xb8d6a2d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(inc h 5 6 (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨⟨(up h 62 [61, 30, 126] (by decide)),(start h 3 (by decide))⟩,(cycle h [92, 96, 124, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 9 6 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 34 3 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 21 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 42 5 (by decide))⟩,(up h 127 [119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 27 4 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xcbd90240)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x12263d272)) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xf55e33c4)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1696cb29a)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xdf5b736c)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1408d0)) (leaf 0x1fa3b46e87d))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x133836)) (leaf 0x1ba3546689d)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xd65a5348)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12d653278)) (leaf 0x1f23d46c8b9))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0xff5f725e)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x15687c)) (leaf 0x1021e430859)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xeadce252)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1021842e821) (leaf 0x15069928c)) (leaf 0x2023e478881))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x115623444)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x18a23442883) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 7 7 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 32 5 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(prev h 19 6 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 13 4 (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 126 [118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 10 7 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 35 6 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [44, 48, 60, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 28 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 66 [65, 70, 98] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xc2d7e23c)) (leaf 0x15623c45883)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x11ae2e26e)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x12b8a6)) (leaf 0x1822e4588a1)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x1576a754c)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0xd9dac356)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x130e5a4b2)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x1318b2)) (leaf 0x1ee37c6b8d3)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x18ff182b0)) (leaf 0x1ba3344e88d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xd0d9a244)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x126e4648a)) (leaf 0x10f1f5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf8dea3d2)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x173ee02a0)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xe35bf24e)) (leaf 0x3703e05c8b61682a04c038)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x14267d284)) (leaf 0x1fe3ec7787f))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x10e615428)) (leaf 0x1ce39471863)) (.fork (leaf 0x1021fc3e879) (leaf 0xb7567236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 5 3 (by decide))⟩,(up h 69 [71, 65, 85] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 30 4 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 47 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(prev h 11 7 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 36 6 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 9 3 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 33 7 (by decide))⟩,(bitC h 57 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 20 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 14 5 (by decide))⟩,(low h 92 [91, 90, 84, 76, 124, 28] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [125, 119, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 26 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0xc9d8c240)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x139842)) (leaf 0x1e23bc768d1))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xf45e13c0)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x165ec4298)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xde5b524c)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13766727e)) (leaf 0x1fa3ec6e87d))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10a60d264)) (leaf 0x1b634c6589b)) (.fork (leaf 0x1fe2043f877) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xd55a3344)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x12c651278)) (leaf 0x2023e47a8e9))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x12f8ae)) (leaf 0x1e234464891)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x15587a)) (leaf 0xc21742884d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xe8dca252)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1021842f851) (leaf 0x14d69328a)) (leaf 0x2023f47c8f1))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x114621440)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14624c42883) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(inc h 7 3 (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 120 [119, 118, 104] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(prev h 19 4 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(inc h 13 2 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 38 5 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 25 6 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(prev h 10 5 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 35 4 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 16 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 44 7 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 28 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xc6585308)) (leaf 0x340580a012223044010)) (.fork (.fork (leaf 0x19214424809) (leaf 0x11e635270)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xf1ddc3b6)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x15eeb6294)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xdc5b124a)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x133e604be)) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x1328b4)) (leaf 0x1f23646a8c9)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x2bf)) (leaf 0x2023f4788ed))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x123816)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xc214426811) (leaf 0x12964b494)) (leaf 0x1101f7))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xfb5ef3dc)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1538f6)) (leaf 0x7a0ec1a833)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0xe65c5250)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x1448d8)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x13583a)) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1021f430841) (leaf 0x11c808))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 6 3 (by decide))⟩,(low h 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(inc h 31 4 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 18 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 49 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 12 5 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(prev h 37 5 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(start h 7 (by decide))⟩,(cycle h [118, 120, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(prev h 34 5 (by decide))⟩,(bitC h 58 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xcd593242)) (leaf 0x13225c49817)) (.fork (.fork (leaf 0xda1442684b) (leaf 0x13a8c4)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xf6de625a)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x16ced229c)) (leaf 0x3205c0a813)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xe05b9370)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13be70280)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x10c611420)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1fe1fc2f83f) (leaf 0xb45612c0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xd7da834e)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x13d84a)) (leaf 0x1f23a45c879))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1308b0)) (leaf 0x1ea3746a8d3)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x188f0a612)) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xec5d1254)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x15369f28e)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x11762726c)) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xbfd7823a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 8 3 (by decide))⟩,(up h 75 [76, 73, 11] (by decide))⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 20 2 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 13 6 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 39 7 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 63 [47, 31, 127] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 11 3 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 124 [116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(prev h 61 7 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 17 2 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 29 4 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xc1d7c23c)) (leaf 0x19226444885)) (.fork (.fork (leaf 0xca13422805) (leaf 0x119e2c26e)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xeedd63aa)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x156ea6290)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0xd95ab354)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x1306594b0)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x103e00260)) (leaf 0x1b235c69897)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x158880)) (leaf 0x13a25446885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x122894)) (leaf 0x17226444819)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x126645274)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0xf85e93d0)) (leaf 0x1a232462849)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x150870)) (leaf 0x14226410819)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xe25bd24e)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1428d4)) (leaf 0x1fe3ec7b87f))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x10de14426)) (leaf 0x1151df)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 5 1 (by decide))⟩,(up h 68 [66, 76, 100] (by decide))⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 30 2 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 17 7 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(prev h 11 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 36 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(inc h 23 7 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 76 [68, 92, 12] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 33 6 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(prev h 20 5 (by decide))⟩,(up h 100 [98, 104, 36] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 14 3 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [125, 123, 63] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 26 6 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x120890)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11fe38270)) (leaf 0x1e23bc5786f))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xf3de03be)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x14c8e8)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x12681c)) (leaf 0x15a2ac5282d)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13f8ce)) (leaf 0x1fa3ec768dd))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x109e0c264)) (leaf 0x1be36c698cb)) (.fork (leaf 0x1fe2043f87b) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xd4da2342)) (leaf 0x1ba2744d88d)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x13c8c8)) (leaf 0x1f23dc748b9))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xfcdf23e2)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x181efc2a8)) (leaf 0xc216428849)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x129822)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x14c69128a)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x113e2043e)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x14622c42883) (leaf 0xbc571238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 31 7 (by decide))⟩,(up h 119 [120, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 19 3 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 86 [85, 82, 22] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 126 [125, 118, 110] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 25 5 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 10 4 (by decide))⟩,(up h 78 [77, 70, 110] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 124 [123, 116, 92] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 28 4 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xc4d82302)) (leaf 0x19a2b44e88d)) (.fork (.fork (leaf 0x1921a424845) (leaf 0x11de34270)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf15db256)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x14a8e4)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0xdbdb024a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x13365f4bc)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x106e06262)) (leaf 0x1b235c64899)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x2bb)) (leaf 0x1f23a46c8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xd2d9e244)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xa213424811) (leaf 0x128e4a492)) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xfadee3da)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x17aeee2a4)) (leaf 0x15a2ac1682b)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xe5dc4250)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x146685286)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x11161b268)) (leaf 0x1ea394718c5)) (.fork (leaf 0x1021f43c861) (leaf 0xb9d6c2d6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(prev h 5 7 (by decide))⟩,(up h 70 [78, 86, 102] (by decide))⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(inc h 31 3 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 18 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 49 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(prev h 37 4 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(start h 5 (by decide))⟩,(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(inc h 9 7 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(prev h 34 4 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 21 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 15 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 42 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 27 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x121892)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0x12363f272)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x12d82a)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x14e8ec)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xdfdb836e)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x13ae6e280)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x10be10266)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1fe1fc3b85f) (leaf 0xb3d60234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xd75a7248)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x12de54278)) (leaf 0x1f23d45c879))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1005f925e)) (leaf 0x1ae34c49853)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1887092ac)) (leaf 0x1021fc3085f)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x12a824)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x14785e)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x11662526c)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3105209411821441004) (leaf 0xbed7623a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(inc h 32 7 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(prev h 13 5 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 39 5 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 26 2 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 63 [59, 47, 127] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 11 2 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 35 7 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 22 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [47, 48, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 29 2 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xc3d8023c)) (leaf 0x13a24446885)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x11be3026e)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xf05d9256)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x157ea854e)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x12589a)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xb215424819) (leaf 0x13165b4b4)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x105603262)) (leaf 0x1ee35c698c7)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x2b3)) (leaf 0x1822e450899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xd1d9c244)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x13b8c6)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xf95eb3d4)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x1de1fc3782f) (leaf 0x176ee62a2)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xe45c124e)) (leaf 0x1161b9)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x143856)) (leaf 0x1fe3dc6f8bf))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x10f617268)) (leaf 0x1d639c71863)) (.fork (leaf 0x1021fc3e841) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 5 5 (by decide))⟩,(up h 70 [72, 66, 78] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 30 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(inc h 18 3 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 36 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 24 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(start h 1 (by decide))⟩,(cycle h [76, 80, 92, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 9 5 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(prev h 20 7 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 55 [63, 23, 119] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 14 7 (by decide))⟩,(bitC h 27 1 4 (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 27 2 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0xcad8e240)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12163b272)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xf4de23c2)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x14d8ea)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xdedb636a)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x13866927e)) (leaf 0x1fa3d47687d))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10ae0e264)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1fe2043f86f) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xd5da4346)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0xb215429815) (leaf 0x12ce52278)) (leaf 0x1f23d4748b9))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xfe5f525e)) (leaf 0x1ae35469853)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x184f022aa)) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xe9dcc252)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x1468dc)) (leaf 0x2023f4788c1))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x114e22442)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x14621441803) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(inc h 7 5 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 32 3 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 19 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 13 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 38 7 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 63 [64, 55, 127] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(prev h 10 6 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 35 5 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 28 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xc758730c)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0x1921a424809) (leaf 0x11ee36270)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x12c828)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x14b8e6)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xdcdb224a)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1346614c0)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x108e0a264)) (leaf 0x1f23646a899)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x2023f47c8f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xd3da0246)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xc214424811) (leaf 0x129e4c496)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xfbdf03de)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x17e6f52a6)) (leaf 0xfa1ec1e83b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xe75c7250)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x14968b288)) (leaf 0x2023fc7e8f9))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x112e1e26a)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x12621c42883) (leaf 0xbad6e238))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 6 5 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(inc h 31 5 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 50 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 12 6 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 37 6 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 10 2 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(prev h 34 6 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [29, 30, 61, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 28 2 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0xce595242)) (leaf 0x32c3585b09e13025c43016)) (.fork (.fork (leaf 0xda14426845) (leaf 0x124e42274)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xf75e73cc)) (leaf 0x1a2324638c5)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x14f8ee)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xe0dba372)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13e6754e8)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x10ce12422)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0xb55632c4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xd85a9350)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12f65727a)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x101dfc260)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x1578fe)) (leaf 0x1021fc3e87b)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0xecdd23a2)) (leaf 0x1822fc5c8b1)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x153ea053e)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x11862926c)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x11e22443883) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(inc h 8 5 (by decide))⟩,(low h 75 [76, 79, 67, 91, 107, 11] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 33 3 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(prev h 20 3 (by decide))⟩,(up h 100 [99, 98, 104] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 13 7 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 40 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(prev h 26 4 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(prev h 11 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 36 3 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 23 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(prev h 17 3 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 29 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 67 [68, 65, 71] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x202a67ec803100a33de01e86f7082a00e437a4cf399de33cc47a4cef91ce330c4744cf399e633c467688e311a233ec677888510da21bc42d884f01062112677ccbb19e633946748ba719da338c4718cfb11ca233467c88b9113e33bc405881d19ee20b441e885099f7234c468874710e933e646988d1114e1d2c4544cf799ca33a45d38ce311a6234444f88a1111a223c440886b19de202c40e882d107a213442288470162117437b4cef911e223446988d110062014059845f0ded33ce65d8cf3119d32ee4608cbb118533ce6798ced19e222f445f88a7115233bc427886f1742227c67ac88d0e92223a5d0cba1110933be45488a7108a1d044234cf199da33c442a4ced99da338c41f4ced99da2e9c4174ced99d233b440f4cf399ca33ca674cce519d22032672cce5196e1fe2672cce519d633843f187e50fb61f743e687b90f661c943da4cf399e633a46768cf119c62e9c4528ba1110a228c447888d101a207c417883f10aa21bc4278851108a211c41e882d103a202c4018805016a118c37b4ba199e2339465b8ce919da2e9c6718c2d1742339c42987e310da1fe4443880d10d2207c427882f107d33c66788ce3108133c66788ba7106133c66768cf1104133b66748ced102133a66748cb70ff533a66728ce90fd133966758ce50f9d33ae3e38cb50f91339e673887499e733cc6718ba719e233b465b8ce91112222c43a8c2d10da2e8442988411062208440887fb0fce339e3ed872b0fb92e8643a88450e7e211a616c87510b61d0c42e4cf399e633b46788ce3174e32dc672887110e6216c42e8c2d0ff6204441088311082214c42a8845107e20bc40f880d0ff22e843e787e3010a1f6a5d0c7c717421f22616cce919ca1f9c3f487dd0f9e30b43e44cf399e6338c5d38cf119da32dc6748ce519c2215c42c8845108220c4410880f1022200c3fd87e70fd21f6c3e8800f0f661ee2676ccb719da1ff265bc7f1196e1fca679cce319e6210a671c835198220da679cba719e620ca5d3c8251972209a679ccf119e6208a678ccf119da204c40a88030ffa1fc45d387f299e733cc678881699e733cc671880099e733cc67387ee99e733cc67587d899e733cc67787c499e72e6c5cc87b099e3338c67687fe99c7339c67187ec99cf33ac67387d699d733bc67587c299df2e645cb87ae99db338c67487ea99c7339c67187d499cf33ac67387c099d72e5c5ca87ac99d3338c67287d299c7339c67187be99cf2e545c987aa99cb338c67087bc99c72e4c5c887a899c32e445c787a699bb33745a84cdf969e33763858b4c99a3334451b4cdb99a228d266cccd11465335e6688a3099ab33445174cd3945a33463818a2a999f00243be800a999b00243bd800a999700243bc800a999300143b88006998f00143b78006998b00143b68006998700243a7800a9983001439e8006997f000439c8002997b000439b80029977000439a8002997300043998002996f00043978002996b0004393800299671c34382871e99631c2c381871c995f1c14386871a995b1c0c3858718995717fc0054ca98bfa002a653c5fb001532962fc800a994717dc0054ca18bca002a64fc5e3001532762f0800a9937177c0054c998bb6002a64bc5d9001532562eb800a992717540054c918016174c0044c8f801617440044c8d8016173c0044c8b801617340044c898016172c0044c878b5a001a642c5ab000d320e2d480069903169c0034c7f8b4a001a63ec593000d31ee2c8800698f3163c0034c778b1a001a63ac58b000d31ce2c4800698e3161c0034c6f8b0a001a636c583000d31ae2c0800698d315f40034c678af6001a632c0070af20012631c0070aee0012630c0070aea001262fc0070ae6001262ec0070ae2001262dc0070ade001262cc5630005315e2b0800298ab157c0014c53896e000a628c4b50005313e2598002989b12340054c4b8916002a624c4890015311e243800a988b12140054c438906002a620c479000530fe2148006987b109c0034c3b884a001a61cc423000d30de2108006986b107c0034c33883a001a618c00308320002617c40b000530b6200800298570ffc0014c29866a0022613c33300113096198800898470cbc0044c21865a002260fc32b00113076194800898370c6c0044c198632002260bc3170011305618a800898270c4c0044c1186220022607c30d00113036185800898170024184800a98130024183800a980f0024182800a980b0024181800a98070ac40024c01855e00125ffc2ad00092ff6155800497f70aa40024bf9854e00125fbc2a500092fd6151800497e70a840024bf184fa00125f7c27b00092fb613c800497d709dc0024be984e600125f3c27100092f96137800497c70014136800697c30014135800697bf0014134800697bb0014133800697b70014132800697b30014131800697af093c0004bd5849a00025e9c15b00012f460ac8000979f055c0004bcd81aa00225e5c0d300112f260688008978f033c0044bc5817e00025e1c0bd00012f0605d8000977f01540024bbd80a600125ddc05100092ee60278004976f00040258002976b00040248002976700040238002976300040228002975f00040218002975b000402080029757000401f8002975300bc0004ba7805a00025d2c02b00012e8e0148000974300540004b9f8026) (ReplayFast.packedGroup 6 0x36b431f4eb1852a009404c4eaf87ea1bd2756c1c90df93aae6c08ea29d53197c7514dad8bea36b43874ea7996e33f2752c70f05320dca74bc6f7006a3a5a751c6db0e25399e37d81671ccd3a8637d80df1c793a7e51c852d14753a765268a4f0416083c38a4e9b8a461bd274cc2d905020bfa747c1671a293a5674a8e8e9d2f019c7134e958e121e242ae4e938946049c37f4e918d721c42747c5590e113a3636b87129cf739ec37e4e8b8e220adc1cb4e898d761c42743c4f30dfe059c37e4e85859a0b546564e83893e124c0b081509c7b05ec37d4def879a37ba73bce771b7a38f403c809a9d031bec02c8d629cff03e40788cb09ca70e6c3884e3d9c7a026439d8e529cfb1bec0b3817a9cf7075427a86fe9cf3076c37e4e7780da015c0504e758e1e1b9432786869ce71c3c37586869ce314bc2998e169cdf165c2ce8cae9cdb1bbc30486b49cd70ad416683009cd302ac6e58cac9ccf06ec06f8d14974b1c241228ba50495399607a80f70e29398e279851a9cc31bf471c819700e603d438a4e5f8dea0ff43c283f69cbb006c02b809c9b03360437e4e5b848a1c2272cc63f0f2a18ea72bc0fd1961395623b86f69ca701846564e519ca20e2c3894e518d221a6438883850dfd393672687109c9f1c443458e4d8c021af2725c2470e1139266c083531c8f1a143874d819b020d643874e458ada09643834bbb977632b2721c70f0b4638a2720c67f0e1d38fe2b487089c7b026c391809e9c77097417c4e39832a1bf271bc1af0dfd33fe0708cfe9c6b12f426286f901c2052a719c709040a0912718c4bd0a3d38be38981cf06a63582716c6f708ea1e1c2394e2b8296054c5e48c21196138a638785f30cfd389e05c86f69c4b073c0e481d10e261bfc34786da9c471c4c34784f30dc61b6a710c2210e0d387e37b84750f1611da70ec3430735386e30c8613196538660c986fc9c2f112c22987169c2b1c440e0839c9c2712f428b4e118e22071c1cf4e0f8dea104c29183f49c1b187430b8cb29bc31c4415b837b079a3784705c759073938262fa8e049c0f1bf40ed8e009c0b043437c4e038b460a7c3834e0183221bf26ffc3a10e2136962db8da49beb37d45694df39be62c826fecdf515a937ee6fa8ad69bf337cc5914df788aa11ca6facacf198e2b426f9cb1d199a2c7a6ccc4971b3137c638882b7073a2ff417e4def859a0adc17e4db59b6a2b9a6f6cdb515d137ae6da8aea9bd32bdc1708af89bcf13cc27a86fd0e260d4c0c84de59b3e343a6f1c1750df531a637b846f08e631a46198cae9bc31c4415b83cd06f60e826efc6f902c2343a6eec6fb038e373a6edccc719593766665830e9baf13cc28e4dd589ce1bfa6e9c1990df937462de85bb0e220b1c3844dcf82ea1bea6e3ccc71b8d373608786f89b97115c05786fe9b931c0423e85169b8f0b5413f4dc5872e1c426e1c2250e0d37061478287195936fe14a87069b7b0a341428cac9b770e743884db987321c426dbcccb06820c3a6dacae319922b926b4c49f1ad136ce0e781f29b631c0406581ea983b30746128150983f307c613815098470efc61183c29b5f059c0dd817e9b5b0c9c37c4dab8d061c3a6d4c6390c6e32746518cb29b4f1bd402f80eb0021369630886b49b4716bc2d98cae9b431be406d80f11a1d367e0b286f89b3b1c4c36d86d918a2316438b4d9b8db21c4a6ccc4931965365e3888be7072d36565dc8bf317ce0bda60ccc191961364e20985569b23166c2ca8cae9b1f0b0415e86b497e70be417b8bef17e632b26c6c6f9064a362e012810a9b13103423b4d8785fa1dac17c4d85839207546894d8387f61bd26c0c6510dfa0d7c3894d7f80b605d26bec2c3057a1bdc20b87089af7006c02f80989af31af43884d7786fa1a643894d7582a235ce08e8125196135c638987110d161b8c36d8ca30d7935be01287069adb00ec3844d6b878a1c4a6b4c4a3024232cc6668cb09acf0a2c1418cac9acb18642f4863e9ac705e437d4d6187861c4a6afc32706dd357637e80f9032d356e28b87009ab32e345ce4d5797162e7265fccbf155d355665f8aac9aa732fc5554d51997e2aa25d0cba112ed353e5d089749a9b2e844b94d4b974225c26a4cba112dd351e5d0896c99e733cc4834cef99de23ca6a2ccef11e1350e67788ee9a8333bc4764d3f99de23aa65dccbb119934f665d88ca9a7732ec4644d399976231a69bccbb118933c667888ba9a6b33c445c4ced99da2272699cced113533a667488669a6333a44324d039a06212a697cd031091338e671883a9a5b338c41c4ba7974e20aa695cba710513396672881a99fb33f44044d2999fa201a65bccb70fed349e65b87f499d733ac3e64d2599d61f2a670cce10f75348e67087b89a432e3c3d24d1f8e1a1a6a68ec70d0cb1346e38686569a331c343244d178e160d8268ac17d0df5344e28e87009a23065c37e4d0f82261be2686c5650c3e1902685c6ff08aa1a542714d098e0e07e412a82209a0f1a3c35c4d058c12182c06f8cff82c2052a65fcaa5197e2a9a5d0c969197a25aa678cced114233c45d04ced99d233b467f4cf199da33c44374ce99a0633a44264ced99d233b44284d03908a211c680c05d0dee10dc03186f499ff21ac4408883185a2192674cce919c620f2674cce9174e20b2674cce519d22072672ccfd19ca)) (q (ReplayFast.packedGroup 6 0x3d0e7a18dea9e8b3d146f64ef19de236d27a1cf4315c13d167a28ade9de33bc456e4f439e8637ea7a2cf451bf93bc67788df49e872b0c7a14f4595823d12778cabf1de1334e50a8cd29e973d2c79a4f4d9e9a3d1a7a7cf4f1e913d8e7b18f5e9ecb3d947794f5d9eba277c7b04f67936e3d9a5d0cba11e6d353e6a78f569a9b35347ac4d4b9a963db26a4cd491edd3bd677a89531a8d34fe46a8d3e9a6f22ac69b4ce599ca340a695cd2b1a5d33966728ce29a5734ac6964ce599ca2e9a695cd2b103234a43ef8d269a4b349469087b69ca339447734d59970a35645c08b7f16fa355c5c48783170d33e667c86fa9ef33de43884f2589223c92794cf290df13ad66628eb49e1306d47844d6d8c1235b26afcd5f0e1d3fd668387109fe714743804c2398461c4a7f8ccc90565333e66783369fdf06cc37f4fed835a1bfa7f5c1a90dfd3fa627586fe9fcf146c3804cbd997a12e27f2c5190e013f8e27186fe9fc3139437f4fdf84461c1a7eec36d0e1d3f6e36a87129fb311d437b4fd782221be27eac10b0df13f4e340870e9fa31a1c3874fcf89d21bfa7e6c4710ded3f2e35a87109a2f360468b4fc98ab61c227e3ccc10855333666685e69f8b153c3834fc387821c4a7e0c1ab0dfd3efe1de87129f7b0f1c3894fbb8aa61c1a7dccccb0bb93ede1fb86f49f6b1adc3884fb382ee1bea68dcd811a3532e665c804c9f6307b43804faf83e21c027d6c1ef0e013eae1b8870e9f530dd43874fa783d61c027d2c39f0e213e8e23986f69f4311bc37b4f9f87fa1bd27cec2490e113e6e66282749f33092c3844d1d9b0234727cbc0110de93e5665c841a9f2715343834f918aa21c1a7c7c54b0e0d3e3612e82550c6e17bc3834d69825a35a27c5c16d0df93e260df80eb02953e1e2f68e469f0b186c38b4f838aae1c227c0c05f003a02626bbce511aee1bfa7bfc06d00f232b27beccc50afd3dee0e481cf0dfe1a3c3894f798392073c37f8d070e253dde30f86210e2d3dd638783d31ee70d4c78a4f71997a0572675cceb0fc13bd677a897c9edf3bd44bf4f6d9dea26027b5c9cd13a13da64e689d29ecf27344e74f6593ea27e27b1c9f513f53d864fa89f69de73bcc5044f5f9de6282a7aecef3140d3bc67788ac89ddf3bbc5784eed9dda2c62775ceeb16513ba67748b309eb72d4c5aa4ee39dc62d72772cee516dd3d6677a89829eaf3bd44c24f55939a27527a9c9cd13ad3d464e689d89e9f27d44fe4f4d93ea27fa7a5c9f514013d267798a0c9e8f3bcc5074f459de22b2a7a1cef115993d067778af29e7f3bbc57a4f3d9dda2c6a79dceeb16553ce67748b329e6f3bd44c34f359de62842799cee516e133be67789049e632d4c5ab4f2f9dc62d7a679ccf312393cb624d849519653cae75182e10db93ca618e80f902213c9e1a4834b196135b630586071ada052a792c5290c0a1772791c3e707c21c5a790c025004e152a78fc34302953c6e37c80891e353c7637c80a11e3706140894f1385361e5c6d68f129e33182425e86369e2f1c4c6358c6f0db13c561b9870e9e270db43874f118c12130431b4f019e02058437c4c8184c2095478286369e031bec78086f7071a0e4c06381f30df2037c71e86fd030204443968dde9a47058437c4f0f81ca1bd2780cf011e1e1bec33686610d621abc14b86eb071a0e3c3c0839107263c0c065826104aa0bf431b8d231b3e07ac0f985070a260ed437c871301be1b640a58c6b19ee320277dc6fb1a0210c477d81749e1f0a5c78086eb071a1e041c88f070e1209547814f0d99ee00d4239878d08e13c1e2db8f069e1733dc01d846e98d301946564c818e12156435f8c811bc6016c6344f09839207ba783c6070d7d3c1630387089e07032c17b4f01871a1c3c14e8cf10df13bfe22a8dd4986b30d46ea4efd889e11546574ef982de3be277dc0eb0de93be606e8e3c9def0fe437a4d3583a21bf2678c70f064a0db2691c66d0c6e12f42608db099c3089c117871499f70dec1e14cb788121be406f8cb6997736b437c8cb782c2042a67ec0a5195933e60ba817b00b23a1c742871299cf339c43e4cf399e633be6778cf919d2340c6718ba719ca33f465b8ceb0fc21f6c65d88df11a234c4044885a99f333e46768cbb11be33ec43e4cf99976238469e88df19f222d2673cce7185a34c443f4ce799ce33ac3f08cb719fa33945d38ce31a0630b44304ceb99d6338469087a30f42348c3d987210f6932ee65d8cf11a66223c4468d35114e1d244544ef592f2367c4bd4ef39de61bfc77a8701140a07345014ef39de61c4c50284f914053bd65028e7b14053bce5028e7914053bc65628cc5158d3bbe77786f715de0b145764eef95de37445764eed962a332c58b4eeb964e36b45924ee9965a333c5974ee59dca1bfc774871116da35dc5b54ee996d62db47728ee78d2e1bfa772cb6d1ca22daa771cb591b022d6a770c16702f13b7e3408c790a9d3b760ba86fa9db717cc3204ed997fe32b276bca390a4a28ea76aca4d149e14e429887169da7006c0854ed180e201cc38a4ecf81d60532766c70f0e0e32bc6c8868118f21532765c6b1072d3b265bf8b829d8f037c37d4ec58e2216dc7484ec383621bfa760c70107ba07aa75fce7f022138fe12e8e3e9d7b0cfc6584ebb82ea1bea75cc3dd0e1d3ade0a9873102a13ad603482749d67) (ReplayFast.packedGroup 6 0x349a84bca3903f628ea84ac939024e24da849c0eb1bc542462798e870dfe0754688508f81c6035c73f90411c0942360fb8dd8a117128c24f8cb2a11303bc37d508783ea3e6a842c4311f41420e0a881a51c79342600f8d089e5b24e47968936a10339f437e507f97722fc4656507d83ce356a83dc6f71dfa395283cc6f71dfa387a83bc08f1bc541d659f8b3d069e0d3438a50738fb6009c3ee5071967e383459e506f921603ec484506d85b6094c180506b810201fc65650699c7e18da833c88f01462232832ca7d0aaa29ea831cc4518863f3a830c48f0922386a623cc471b05417e71f82550c6e41762f98706a0b739fc70050599f163f3a82bc5231f1d414e2f59052a0ab05a468a50538be232ca828c1691c79413e383870f0bd63f4c6508f92a09b386c3204ea98c5e3aa2825caf7206e2be2824c0df029541166598e1b2089411e38785a11c5141163268ea2a06f170c81b504397e2374a820c323063e32c265ecb3f0c462cf2624cc4907ce31341f08f231eee32f281fce290e0d40f617e876705f540e61e683db20721c4a81dc5670e1140e627986e71a2540de2df8caea06b05840f950338dfe35a47e7503197fa32b2817c439195d40b616e82e30e2940a652f8a5b1ffe40a2815c5e90c9a391a814ca7314de2a245428d47204f3dbc55c8ab7200234a45848ce2a03b407437c50258bd218fc64e8fd2a0470454658502186f20e0480fc71309e61bfa80ece7f1fad406e6cf86f91bca1cb47eb4d6797c22f7c3878d6720330d5c78a4f8385123eaa653cfc9194e3e0a80bca69150540565348a7ea02728fc5284cd7947e295a79acf3519ad3d767ae8cd699a73cd46694f699eba334a6f6cded1ed133964cf8f689ecf37b47b34ee9933e3d9a6f9cdf3131d3bd677a898e9dd73bac49e4d41924a24f26f5ceeb12853bce49289429a5723f44874d3f91fa24527adcf5b1a7d34de69b8d3e9eb33d646958ef31e6b3cd46dacdb51bdb37b46f58df39be637e66fc8eeb9dd63cee79d8d411eb63ba2792c5ef1e493d6e6738f5a9e133c243804e6d9cda1c42675cceb19c94016675900499d333ac674500799d6401a7accceb1eb134ae6758d2a9de733ac7794f3599d63cd26dacceb1b6937b66758dec9bd733ac6f54df399d637ca6fccceb1bf13bae6758eea9e7733ac79d4d4199d63502774cceb1dd13d6e6758f5a9d4f33ac7534f3199d63cc2673cceb19cd402667590089a6333ac69850118b92171a807c5c90881403634f869ca0171a7c3254ced86ca0d8a674cce919d9401e6748896a01333a48044d319a62401a802cd3120093a9e75388929e633cc44494ce599ca224a804cea71131401e7988898a00b339444c4ce799ca339a696cd2d16f53cce7998b78a00734b45bc4cdd968a3372693cb4319b93cf679e8b3a99c7338c59d4f439e86349a697cd2f1a4d40067a18b00997f2a3c65f4d03951e340a7ffca8d1a053ff65318a769ff7298453b4ff994c629e2668ccd114953d2e6688a489eaf3d5c5244f519ea23d2a7afcf511ebd37d66fa8f5e9fef26644d74f39933226c25d0c94d174134f64a78ba09ddf253c7774cf399e624d2699cd331a7933b66768f389d4f3a9c43c4ce599ca21e2798cce51e613b9e5be8b829a4b1ecc6924d218f6a3492797c7b31e5d2e9e3da8f2e9ddb3bb459c4f459e8a2e9a693cf45160534a67a28afc9de33bc457d4ba79de22bfa672cce510c133a66728ce89d4f33947534f3396d23cca696cb671e653b965b28ee499bb2d2c66e4cdf9692337a79ecb0f1e79338e5868f3c9e872af47a14d2f95763d0a65fcaa3197d340e5508cbe9aab2a7c6aa4d47953a35526a9ca9b1aa53dbe54c8d529aa32a5c6a84f6d952a35427accf5914a534ae6958a409eb334ac51e4cd1945233427abca2719a1336e5128cda9e6f288c66d4cd9944233627b0ca1f19b1335e50e8cd699ab286c66b4ef39de63352669ca1719a934ae6958cd29de734ac50c4f4b93e63d2a7afc9f11e953d364f78f4c9e9327b47a64f4f93d63d3a7a3c9e91e9d3d8e4f38f629ecb27947b14f359e6a3d927aec9e11ec934ae6958f5c9e6b34ac4f14f5193963d426fac9c91ea13d4e4e38f529bfb27147a94f5593863d526fdc9c11ea93da64df8f689ed726f47b44db59b6a3daa7b3c9b91ed534ae6958f669b6b26ec695cd2b133937b64d08d2b9a5626326f5cd2b13212e864b28ba09ddf259c5d04d4f92c6353a7a0c9611a9d35364af8d4c9e7f25746a64d4b92b6352a6a4c9591a9537ce6f98d489deb25546a44d2b9a563bd26f9c9571a5734ac49d4df9927e34ae69589229dd7249c695cd2b12193cee4888d2b9a5623ea6a0cd2b11fd351646e8d449a87236c6a14ee99dd2350269fc8d71a8134ae6958d3e9dd334ac46c4d3d916e34f279cc8b51a7934ee4598d3a9a7322c469d4f5b9eb634e269bc8ad1a7134ae6958d369eb722bc695cd2b1121339e695889499d333a46734d319a62339a695cd2b10ed3cc643d8d2b9a56217a753cd2b10c533ae6758ea69aaf2e1c6ab4ee39712355a692c7a11a493cbe3d18d2499bb33747974cdf99be3b8a66eccdd1e61337e66f8f5a9e7b3cf479c4eed9dda3ba279ecf3d1e753bb67768eea9e7b3cf46fc4eed9dda37ca79ecb131e793bb65888eec9e873d0c79f4f459e8a3d02778cef11ddd))) (q (q (ReplayFast.packedGroup 6 0x392c3b18f9ca2df0d143058710a2db18a43338ea2a08b4114389516b8c323a8a8b4cd99187b3f8461e8fce987f30ec61f8dd4a2cf1bfc6cc8fce9adb037c6b651659c8e1e5c6d5516381b241528b0c16d1ac5457e0fd8706a2bb0fac659515982d23eca88fc321223d42d637c8701216a032c8ac515b868238aa861c321063a430c8aa51598e02058476051579876360a8aac321063a35d289cc6f51a0244e28a9cfa118663e8a7c4c0371f1145467938d6aa0a30374828514b8dee104c8a5514f9dfa37528a6c06b195944ce1ee9132a29743847d04d959b2a026a5f3c2b917cd44ce2db91330e1145265358a80a28f04cc4a85145949e1d9452651439472082451d4bf397e645063b582fca27f016468a8bbd013d44f677e8fcca277017c89cc0eb1bc544de4478457111944d649c8d69126d44ce12a912ea2632bdc57c82e705ca32b2897d0f905ed44b642d807b10b944ae00c80750135443e011910ea25329f43b48a7aa24f341c38951259e5e0fb469251238df603946f14dc3947214ac51d4fb98bde14a47dc4fdf9fbe1d8c6e1512194fa29ec11a822b0e29447e18e8cb0a23b1bec06f8de2a2370d5c71c5119949e08345264d079a0e1c4288bcf65156e33547b78a43150e445652a8a6aa2273cbc1f78d24a22330446128cb0a0b31bfc6b49058a217268c88550e99ef60744866510f84ae32e2886cb3d1a4d42d638080cb0df21c0485a81611f5d3c1653e823314f53ab67bf809ea213268c884510b9ed63d92788c6fd1efe38e4722c35d195942d637d87010e2242d487c870f0df23914788910b1ef21bf25f3c2b51959442e38886450e0234d4350910b17ce016475686ff1e0a37547c580df1c793c1677e8cc7195a0ad4782510b81be378a788c7010e2242d487c90b30df9391637c86f700b6037c6f150f99ba216e437b82bf0e113a060b58e80a2133dac7b28cd4a04f335c5388a8b1a8e404c5368a87204d42d638080cb0df242d438081611f5d42d637c8701216a1c4c3b0870102c236c285ac7110e1e42d437c91090c121c0487c876103960eec37f8ff50b6e1c240658db1207a0bec3838e450be63c4287cc7011a6a42d4388870f0df243e488486090df6191432180cb22163404032805900be1bd4208910d0d4616dc2d88709221e193432786fd039243a437f510f8dea3a8c6cd8e1b20c23a643838e5f07d60f9c62683e1195e12c42e084bf1eed3a6612a8e98a21b1c0438886091ef21bf2885c6fb01be378a884c6fb0dee016c06f8de2a20f100c38b50f98e0242d4388860921f21bf2792cccb1e493b4e0728ed2a20b32bc881c5271ef944060128dc1013143fe01880330e2943f638890fb8d1e35e287cc7111ef635e287bc07d195943d637b8d0100be3e8420886f4a1e73664878d0df196543be77e8fe0a1db39a471b50eb83ee396a874cefd1b323f8274bc64d1fa142d638090b5019a1be40b08fa71f5e1d843878e970df9383e00b809b173e343a65dc0df0be635bc65d4e978df6037c3898d350e223dec0e48e970dfe383c32186451d4205b48668fcf08c23bf47bc864f0c1638947418e1a9c1f1c447448d791c9a11843018e02988f1bd42918c471c1d434e8698710a1cf0f5438950e594fa08c453d5087851e421a871ccf700763f32870c42f086a32ba86fc6ff1dfa437c6574f8587d60f941ef8f851965437e2638fe8a1bb0fac72f50db97da38e2701c7131baa3f8462590449c4f397c38350c9a19232ca85ac701216a1be40b08e2701963eba713c7010196389c38081611f4e1d8470186fca003296c5378a8b1a8e2ae48008ce3161234a455b8f6f150a2a1c53e8a7b14d608c452a8cad149e084452650d995ee2be4863c2d105b232b2860c02520823f52701c7131a6a1bec06f81610e1e1c447bd81c91c0643046828d791d8a198c32187091c4a186486350c18e2207247bd87131a6a1c3c67b90c10cc6190c6f18e251a0218647d090c70b6e1c22860c71103921bfc7bd87131a6a1c3c8598f071af21c24860864f21aa18a47124e0380b6378a713c70102c21c3c37b80c31f5e1bf474bc6f701861bdc37d80df00b63a5c7138d150dea00ec0c18709215e027c05087071c0617cc2b385231e41435e38785951ce943563898f171ce9434e3478e88a16742cc38850d182960d0438450cf82da059c7f150cd82da059c6ea4f95881e3e52865c07300e233847bf50c99fc2312c6ea50c78dfe1bec71e816d1f9e422c75b50c5967e3c9c59e50c3867632c285ad0b50df5430667b803b006e430437b50b78b6216d485e50b58e021be40b08711216a3e9c7d787611a6a42dc37e8f7b217e072437f87111ef6037c0b08e891af21e646b68d050e121bdc67b8037218316c42da90bd0de942fe389870f0c9e3c5c6d550bd8dee32bc77e842f1ca942ee04f90af2173390c38350b78e0205847d78fa70ec21c4c69a80df0e1e1c443228de31c7a016c37b86fd1ef607240b681810dfe375477e864f1e2e3f4c6d68fd6a16b032c38050b39ef63a22858c2d105fd3a6614a8e9905fe0b4465650af813e1ca405050ad9dfa38b2855c05f01d63452854cefd0dfe32bc0b384511c6d429e22c8451195d429637a801d03f2428e01b8da6a1431bfc0b7811d1d85427e12a82fea1271bec02f9092a13b3ebc3b08fa6a137349c8015099a0e2) (ReplayFast.packedGroup 6 0x3bfe37f86951dfd49662308ff4a4af1a3c2798dd4a0331c3c1419018a4ab315c38b5253859e0b2c38a52518df2101c204870717730c947ea524fa33647749278bb90131493e8cd91dd01322fc463451e18e0203348f04e9b804a3a6c38351919b3e464420980eb0de94936925806500b23dfc6de809aa03f0dec1c1901ea4970264050806d1b793a6e8cd801b1d363aba924cf7f0df9491e07c86fca48b006c74d8f20a48740ec38352418be618da91fd03b0c6d48f61a1870899bb1bdc6e89194a35b46b437d4eed9dda3372677ccef12654696677893099d333a48d250f9a1f20b24388523b818a1bdc24080cd0e013b7e2ca8edea11f423c37c516d8cf245b289fd13f0df5430686086f89d5319ac7545025a04a1c3a6bfcd7f0df543f687e8710a3ef47dc387523987a636ca709ce130e0147fe8ff86faa30f461c3885163a2c61bea82ad0550df5414682886faa1eb016c87a4ef99df21bea855d0ab0df541a68b79068a41f01949075237867a40228bfd17f0df134ce69986faa227444c37a523586fe0e8a919c357195948c631e879d0c6d48be3038fcaa41729ac536920b14cd445e2798e789ee71c3c14c8f72a3c7181c8d3c5671b25452652a91489a87401c69c8d43234e1bf44da912d1bf633ac7a38d371ec234fc8f18a45128229646a48a6f13262a2c4d18d471ed6445c8df522d8e22181c3708e90a45731bc72352299f2231b47c74fc39f861d747de5227864a0a4c7ee522588263e8276bd1431dae1c22911c6f9004a03e418f8dcca4433fec814521f8df2037c6c5521781ca485a90ecf1d1a29486e87f814e9ac336046b05219a19a345290bcd1500363c726b0ce510d8a39e63898e791ac1485601b814e9da73b4c37c521393123e2c4c5521181ce080c6ec51d38dfa059c8e9520f85223e6a82dd05b0df9483637685f31c7e3c6261acc350df5482e53291452025482638982df03b23582903c2db0e2930d623e86f90dee071406f8d7e986730cc61a52059aaa46fc55b92039ede354c8c28a80a4030d4c1bb51ff82d63eca8fec2611e3147ee24784b0a3f30bfc3bb82f6a3ef193c2cc8daaa3eb1d5c25851f385b20b4481b91f1998232b28f7c6ff0d1e3f3a8f6c6c11c8d47ae68486f8a1b72fbc86d4e138de2384a684cd090e0d47a614d8fdca3cf1c3c14c8fdc9b271c242918d929c1f383c37c51e5993e328475151e3925224ac48f906f1a55411638986e52089380e70186e50e2547860b08fa6a3bf3dfc6e0809aa1fb1b8c87e51dda336026a7a1cfff1512351c55c8a851ede2adc7a18a811eda2ad47a28f3d161637a4778506ba00e40146e5906a9d6b0a2c15c82051d6939a6447888d226e39a437f4dcb911e372c44651db960e47667768b40a3af216c037885ca3ab350c8d351d39efe38e28e8c2090de9473e49c8499126d46fe55c8f431a5246fa8e4d1c9149d47362198caea36705c468a4c83990632bc63a8c73199947168e291c31b7a46ca8e5cd950131472629b8a4ca38f06d48da51c5856a0b3417d51c3995a36f415c82f6a38339fc84bc1691a2144f637b90e12279450e8a190970de946fe5848ce2a35b3f346ea8d01235946f62958dd89d2f17ac74b51bb868637128dccb0919ba2c1c77651b7949e14d4526503b868640ea8dac1c903e546ce16a82f8a3633a1417c51af857a0d0c6e251ad9f163eca8d5d1230de946a627986fd06a61c4a75ec3391d79351621886f697433e8461b8e549eb3368c7d14c1997923062839ce79039e3f9a6ffc56d05ed382e3888e0b1bfd409e389864f0b861a3c6cd4c7f82a631fc0a55183859a0bf28c0d1812306409a814d181230640a2800d183230240027a2d1831e89370e6e190731eb136d66e190731b6937e68398dc31bf13cee6e190731e7533ce6798ba09a7b33cc69e4eef99e63bba675d07319d5401683990049d4f41cc7534f31a0e63cc2673d07319cd34c68398d309bd741cc6e18dea9a7f370c69f4f5ba0e63d6a674cce91a89401e83990069a5f460c6974f359b8641cc79a4ded9b8641cc6f64f43a3063d0a79ed1811e7934ae6e18d2a99c746046714eeda3023bb2694d1831a513bc68c18ef09dd741cc6e18eea9ecf370c8398f6699a741cc6e18cd29be741cc6e18df2a34f370c48051a59b86240a677ccef123531fe6108bcd196130de61b8c7f195d468e6c086651d4946860b386fca33f18248b7814aa33b34046f1519b804e1be26c2ce790e2613cc37e8d850dfd46660c4809e9be31c441ed8df0a32f052c0a88ba317a21c527d8c4f909e63ec28cac6f71dfa3f6267fc03719fd464e38785e90ca639ca85bd0b70ded30666128c18a32333dc20b814aa31f08042928706a0470464811518d81ae038c658518b8a423df28c4cf6d1aa240568c29014a30f16c434a8e909a6706d473e4cf59a024472679ccef124233ca674d07319d222a44538cf51a65461654891291525460e56c829b15b5460659b916f166933be6778dc391ee422447c5073a0e61be2699d0071a65425e84b8dc30e0d43ce87986fea2ff3f5c3968d0ea26b425489a86fea2fb193c7e9517b82d232c28bac16b22e941ae42d906b10b945e63888d771f4945de51c8201147545d60368e38a2e73cbc1f48d24a013039c846c323211934c66988c2d201145c637a81f91f2d415606e90549c97)) (q (ReplayFast.packedGroup 6 0x24e484589369d3f1c1c5328ed51d3d442e9808d4919aa4c0c8854e9f94de3a7a903c2df240d450e5389142a6333524981530d9ec2335497b930ca62f33ac69b53159fd23f8c7288e78a6272ffc6018e78a6233d94987ccd526014c3698091bea0cf419c446530b9de6352498189a31ed63d3c7b092f7237e4c0466a8f639eca3d8c4ed8ee9212a4c266a08ef4a60f36b431b516b8e26459c32a916aa60b4b543834ff78ace1c1a668ccd714e2482c542920315024bcc7b68d2925fe2c247788b071daf2d1c7765177967e349a909d2fb25b54b16962921322ee3b5c668520b9dae482a8ead17723a94886962922099e74b148bb921319e53d0e9628f42a0034b148004dc3a42645dc76b8dc29bf345dc6fc4f3ba2ee3cea6f5d1771bd53d6e8bb8f5a9a6f45dc69b4f4b9dae3d2a809ced7202534be9628d2e9e6b484c8bb8f3499af3b5c66b4deda42645dc6f64eeba2ee3baa7b3d17724263d9a669d21322ee334a7abced71ead37ce8bb92131be53bd69098ef49ddf3bbc9098ff69e73484c7778f38a607484c4c953019dae290a97fd2c5156933be677894899d333a448c52fd99de252a97dd21313294be69098996a5ef3b5c52252f59dae291a979d2c5156d4bc69628ab8a5df33a448b52ed843e085c7cb52eb968e43e2709ca4f0a7a293296eca6f14aa450e5459142a22b46dc88a5067911e419c96e4c35986a384a974c0e11fa94b9e6b986fea5571bd40ff80e91f2d31a602c8c68a05312442478cb29b4b369438851bfa58a297c52d8a751512351c65f91bf20522adc93292aa9b6b037c6ba4e09a5623822821d0431a2145ce7778ce919de3b5c8bb921312923d044cb89ab200e34e48ea8919125a251479f8995134e3d4c7a48f37148e244c49489411a92264c4d18f551e8e3d8452291451fee3d7c7a58ffd0dea33ac69b8d2b1a823bd46728f6519aa290c52d8a6f151632fc9028a6b14aa335c76a8f6922e636d274fca55228729ac902d2c5240949a630492689a7b38fc6e882f6a34b1c040b08faea313405c8c45205950e481267ec6f7082e3f325dfcce719d63494447888d1cd22efc67e86f69fbf3f7c3834eef99de3bbc8d286ff1a7a473c4a851a599de42547774cef99d233bc48b86fd234a41bc48f5213a4261bea76bced70e0e450c74f87089ddf252477752e5879a3a1481e4f878e1e1bac3218f869cc7398c38052e3804e3f52970c25104b61c52674cce922ef234c91d88d09d3f3a7c8bb86f4a5bf331c77e51798d4a45e25d3c7110d263a42690cd21001a2e9a96ec45b0dfd451652f8a7314ea29948a28a58a5b7269c6fd51db9a523bc458491daa37746ec3884f198dde3c6296ccd011bc54b5e75a8708a5a71c442b386071d8a4b4c32052cda59a1c4296ac5670c0e18da969ce5122a3454438952d19f3a30a40a751d18a564742961c6fb02ce4b0a967c6fb038e3a82966cc1f06723e92965c6fb037e3a82964c1bf1f163a82963c7110b6a191c7e552c5956638fc55852c383763a828e0c3210dfa470488f52c19a6a3dec6cd52bf8d7e3f2c34781b90dfd4af66708ff0a57743fc7ce52b9a112378a95bd16f0d5245e295ac1bf0df24ab40b080df181a45fa91ec41324794a5e37b8fa1252e387a652cfcb194a3a22715c7011fce13d46884c0d982e052c6068e2aa567159c6ff82bd0e114ac62f98707004a1be2957cd9f097a3e9a956c6f902c2487a891c6fb00be448a955ca551ede29c454252a99b5a19c47ee52a79ba238fc8fc52a589e638c283fc09920fe026a951c29b0b421c1c1ed82bd25154a86360863e9e3f058478f529fa51a1c1a94ec1c91f5d462e37b8fcd23163bf294dc6fd1ba61d7470c5289850a4a2294cc2951f014a5e2d98efca52b48ec0658d5aa5272f148cb529199ee39528b2d1650e1d4a3e8b786071ca53e267c48708a0fb48ec6cf907ca51b1be473f917ea517095417b5249a492027a944c3cd05aa0bf25dcc6f9003e2ee2943c01b01314a168cb8d8583c2367c6c28d12a50748ec0f18fe69a870f443894d4599ee00ec6a28fa099a326d4674891719de24b44a58f41132e26ac6fe8f491a7a3fdc6fa8f3719a2291c8038d3923aa244c49489471e7e26544d38dfb1e8e3d845228a5f1ff233ac69b8d2b1de635244c989a31ed63d9466a8a4314b629d46818d42a5030d0419d8e7f1962416c6098fd6a4030a64900527f851a3e6a93ec2fb05ee0a34742527b83023f5a93cc75b1f6549de23e851ea4eb009404e52738be648fa938c7110c1235e287cc7131dce32f484d4e4b8e1230846148e4a99db33b40ef523fa2de48fa8d7d1af0e213f6e3898d9b0f3a3f6a6e8cdd121f21bda818cbed206149be2d89194a4d733dc935526d9b3e05846ad526b9ba202dc7d04d7d9ba235f41618fa0a4d345bc306925b0e11499e7618c031fdd460660d8fd699e7450c6798ce9200a34e48ea891919de25247a089971e7237d47ab892d128a3cfc4ca89ad1bfa3d2479b8a47122624a44a08d49132626a46fd8f471ec2291452f8ff919ce34dc6958d411dea26947b58f6519aa290c52d8a751a0639a46568f6721ca3da4814918124cb299c8a28a6498eb388c63a8e8ca4c739447485257a4ae1bfa64dc637193618ea930c6ff191a1a4c8b3525f8aca3e4a92ed25d0e21496e92d8710a4bb0d0c92dc2bd1b89) (ReplayFast.packedGroup 6 0x344a9e2c2fd05ee2f545e28714a16338fc8585263871a498a88dd11b0df94f0e98391e6a783303468753bf9b3e18da7ddcfbb0e0d445e8d49116a77b009404c50319e2a40c417e53858dc24e127eecfdd05ee36b49ce4c0d820a30329ddd3271a4d4ee63779270a0cb3f746098f14a28b1c1c8a28d0314ca296c8df8a6f20ca2a2c74f5227a44e1c3a982cdad064a4c129dbd39b0e254ed63788e28a6ef3cdc9bb53b39a4e4ec68018ec8a75f491438453ad9bae1c4a9d5c1a502a14ea66cf9362a74f086410d8fd4a74b1c4c37686450cc647cc9cd51698dfe46dc8e49169195d4e8e6c091a91fa5355e37d86fd2692493407f91fea5d74bac6ab50f9a1f2355a9d0d0f91aad3b267648d569dcf3b9c6ab539f9a8e3d8297cd0171aa634a458492f91dad4e7671f8f18a7371a3c2798d9aa7331c242db8d929dc7037c37c5323a646422a6abcd5726b63b8a9cbc94525f94bee4898ce8a1ef1c4434a8fb499af0dec6dd523382d648ca91ac33924693b8677086fa9eb73d6c9a38cd6a3af216c42e91d721ed4be658390151de14bde9588fd4a0af006c82b52f5983e30746b553498dfa01b49a452f39e864bc666b920aa6031bec06c91589e8305a494d4d4f99623c147a15151984e4542793cf271cb1425e07890969aa329f411b8a7aa02b4c7c80a8d50a5ff3db466f4f3d974e32ca898ccad22624daa909c947242534be6978f3c99c734bc6714d519aa24bfa97ed2fd1a9d33be6778f409a574bf47a04ce999d224ba69fcce912594bbe977892c9a6f34dc69f4f5b9eb634aa79acf3526013d767ae93009aab35549784d539aa64bca66dccdb25e9336666c92f69a9f353c97c4f419e824be26a6cd4d25f53cfe79f92faa5034a0437c5217a42e1be2995cc0726553b7e76f870ea54b1ba495250818ebe42029c5d38b0e014c0e6cf930297732ee437c4cbf981232fa747ce8f0df54b060e792c0a4c3322c9305371a6e21c026f6d35b1bd94b8e6cf92e29f873f0c38952839cf64a0a740ce810df53b2e6e88ecaa72b36f4756524b8df23c7492580a102be058c11c8ed0a72734dc6fd8d2b261548be38885b7245d4e4649c812d126d4b76388833f1b7144663838a6722324b729c7c4f326e14e3657b91f315f14e2e23e8fe6a1f71c4473390fb0dfd35fe6bf86f89d273a4c6659044a71329cc8a28a66a607129409681509a97352c9814cd5825e3fba6a4cf6d19be3b926bfc6fb038a35fa6a3cd4725e13cde79b92f49ec33d1c7b092f71de6352498189a31ed63d9466a930114b63bbc6fa8f5714be3fe49858cd11a4e3da459f8b3d1dd2187477a931b1a81461698d8cd29e63052c19f8c7ea64b29ac9925125a24a1bd2804c3412011476e78291be977303945dc51899cca45fa901d2032312476a616d2a11fa144564a09115265132fe37c8c0b197d3a9e7538c2d1e6132fe06c928c9abb059c6ae511b80f2446a681cd03197e4614544536b8e122a4c9b55205a09648129c3ccf71cb5437686e86f4a70b386c72c4f6d99ae482c5388a871502480c7b691dba5e64bfc8ed5383a6de349a74bce970e1d40be21e902ea7030d74703537f989a397a9becd2726f743146619070a6f334d47d753779ffa4c2a8bec70f0b3245f2994c6ff13b64c6c7b29328a6eb402c32d5115a22a3daa6bfc0df1afd4d1667593449bdb39441c68d78a3ab1bec0768de29a7333bc7a092f925de401c69c91d5122624bc4a28f3f25f626b443a8ea71a6e34ac49589411a924c0c4d48f531e923cdc97a8d411dea26947aa8f471ec24bdc8df930119aa3d947b58ded225a26ca9afca9117ea4d7a8bad1750df94dce34786bea6e3344c3c78fe4a6df1c245499121237d40065498d03218a349c384913120014db669c91d49f773eec3c28f92a6d743948df4ca18e0e1c3c2f58ca0a6d30f5461a4ca19fa232847e253679f163a1c8f75365a4763f929b1c5f325a94d867438712a6bf29ec8df535d8dfe1a3c3219166a4273cfc9095001a65640046584d438efe36e282bc6f5004a466c95890570e0d4c5e98b8d2aa6b71bcc387935b0e221b846a1535b8de60f5c38753599282445698c89a2a40b481488a8caea6af1be4070801b25d2303468752e98df2006c9744e058df238143a88dcca6ab0d0419d8e7ea3a31c1c7c991d11f754d4e8028d3923aa244c49489411de624e469584dd1a6e223c6754d6d838a35b29a8c0891a1d4c869908b069ee3057c07a811b1ee147463c291d11f2d4d3e6b4814ea01b31e436e4d1f89f6347c80684fca69b2994383887512421be4896906f22e54406857806d22013e0e1ab8f82a69709047cd53459a6e4d129a4c16b25354d1e9a18f68a68b3da46959343a6123ba269dd1d51a7234ec4549341a26e33aa7b7cf6f25e54cfe69b8d2a9c9b1a4c7264c35986a1c0299ed0e526154cee3468e88a6572a4c3848c0b1e0a431499553399d0a0c026ebcdd70e01407619d834120394cde49c8121126d4cd63848341040e396a968c70906764b426ebc6e31bad4cce1038f96a653350466a8ef526023ba452d8f6926514cc67b48d211ecd44268849300a65f3dac988532d96ee35628dccd291de246e2995d1bf1a4d4ca653a932799ae29c4905932595164c92690cd210de94c9665f9204a647332c65853219de22a0498fcf6d25fd4c767b092f6a637)))) (q (q (q (ReplayFast.packedGroup 6 0x482652d8713218a37a47648a9327122a246a387110dde2dcc582932b1e66337c7b68f691dd23bd44a884bd273a3c9c9f193649f7b296c9fe8a9327122a246a387110dde2d1c5b9927112a22c1477a932b1dd24bfe7998f6925fd501638993fd0e121bf438886ef064a1c1c1908d7f0dee0a647d98d0100ca0164a0280f701e203d4082810726aa39fc7428c2303163ef40ec809b1ca2309c91d9271029e486c935825106013ef63898fbd24123c9c1a391112435506e91381bb0dfe359c388868f2835501637e86ef053238640418f7f056a0bf48a082d1276d416637e8f0521ca32c473f8169260238649fbc0651efd506e6b387111afe1bdc33b9227037e06ec6b886ef1d1237446bc860322de49c437e93fd0e121bfc726866906420a642798fc32836367c3168f2b05fa0c049fb8fb320b250129fbc0c1019202349fb541b9ba23f94717923b1f660bf403280591d093f0e30186ef0dfe35fc37b8fc31c4535c637f87111afe1bdc14c91e706ee19dc3c9866923521bf41a987131ae2388c34790d31af2180c7e1c62d1f86380a913cd670e220a6491386771dba1e4c33484c900ca1be437e8e3d28364b0c37f93fd0e12445c1bb923306a6061c15a871327363734168808d05f9445e37c82991c7a4b0c37f905100b201943888d7f0dee0da4190911f222e35e47448d751b3e04140b08e2f1cf6424467c8c229c5f43347e1c4611fc9445e1928707223e0c84728868f0e263a1488b8fc3184638bc7938c1d0306367c0848fe52476026a913c6f923ce36b47528d670e220a6491387070dde50745ff8d1717e212f478c939d26ca378c87a923b1fba38ec15a8bed18d1345e3888d7f0dee478c89186f497e31bbc8f38dad05323adc6cf810902c2057c0b18fe517e248ec018814d20d24dc48e551e38e1216dc8f14bff9d4a39ec8d486fd0dfe40646d7816717e7499c6344bf1a3ce3a946098d8105324dc47f2923b0132026c8e5806500b22fc43b5825120fe40c45f991411da20b445ff8bc30e26345c9cd8fed19da0772a0ed1e7283a447c7f480651bc550765e68e3c9fd33a948f38321182635cc91387071ace1c446138c29025a378c02c86ff235235fc37b8de31c7a448c7c593670dea3fa438984571d0a0d446348ff11ba20ad48f187089acf1bf41eb941b038e0a646bf8ddd1c7a41447d4806500be1bfc37a86f91ace479c1bb867d0cf6061c9198dcd056e5074012808d19621c1c6ff833f237a3c826b3c6f700be1bd468081c707ae447c19283390e0e50746348cc71ace19dc33e90211ba20af43848413231540866e283a31ca240848668efd0b6a440aa0ec2b72469506e14c835506ee0c7437c4fa9837a39f2a0cd4191f51455e8ab8e54a8331dcc7d55417a59606fc0b09367025a3ada916c5b724593c9e37784bd0c123c9aa0ac6f70b6a10cc7d053e78dee11f422285970b3a41ea6fbc6f70b6237da81ac6f9206a4f9c0b08bc52067383c8cb4ecfa1563b3c7c58167206543b687686fea78b0f7406581f297a337441ee8299019607cc7078bd127893b6673d8e850e263a1c27990db1db238daa09c0871c714d2e16f934a9ad739fc60c8c271ad54dfe37a87111afe1bdc7368609097a104424784b108d64dfaa08ce190206026aa07c9b51bf5365675880251b2950366348eac9d9f00dc76750858dee104c842540b8b36165489e54098dfa41bc37c540781e61be29a5c2db21fd403691d8299225d4d966e88299225e3c0c9b254059afe1bdc8b785b10b6a1a3c27986e31b3e18cc3168635029e485467b86f5280a403485b8caf247633049a5500da7fe3eec639900ca80b1be4192921ea8071c1c7388fbaa2134c64884932aa7c739ec9f154018dfe3bf465786951fc14ffe6358c6f0db94ff63888d7f0dee1bbc9175145a63244248a253fb8ed64b849fcc2df05f93b0617c82df1d814e2652f9388a79b1bfc27986ff0e2235fc37b86e321a61a3c7f284611fc13e268b786090c0e3e22760d2e10e2a0b6c17c534b87a20a648a091c505724d2a6b6c0370dea11f46a24d758df2182406f916f1aea05443018d690c0e1c2403280591ada3b048a0871326ce38f28a0c2991d0a0f448a091c49adb340430387090c121be406f919f006e1bd4019803119ee45bc0a88d6d0dee48ec04680c124d63c2c72a8d0f216e115c5e48cc7196231a460f822d1fe20b2c73286fc9b6b06ec6da53f784a21be47ea8d0f27ee00c49e68bc9029d4fde73286fca7eb1c0423d84f71fc94fce9de92751e363eca7f5ce370eaa3faa9f8cd9f243e1bea8d3d1a70e114dde7ab9376a06f40dc17e518d8df239fc8c68de4a7df1cb4847928ca7db364492253e5863a0c849f25149a2924c7a9f2d18d1ae94c5e98b8d4099c72a146a08f6f1dea338c7748b091ed24f947a253eb82c236ca9f4cb071de2404c80b931ea483159c92053338dea03a499953e781be1bea9f2d31f25e22a0275fcebf0df14f8e8d48d6aa7c3047c88f51518642454488f53df984e3efa9eec2031f35407680e814aa7b7127c7e753d98d9a1c4a9ebd3c11fa94f560fb8db6a7a731e47dd53d1897613bc68953cf81be1bea9e6c105223e04a40a753cb9b5a38fc31b53ad87ba0f449d64e2197d23882816caf7205a2be2606c10118194f268cd924ca05740ac3874edb8ace3b6a9e3ce7b03ca) (ReplayFast.packedGroup 6 0x266c77789db136a37d47ab8d6726b60f447e190111f0601e41ab87111afe1bdc38986ff0d1e48b45498709114e44dc803936d17c22f6486c8bdf23ae2dcc5b192eb05321824301895128124bec69589ab1bfa3d2479b93711b3e363479486f91242299419090b11ffa41645828c2ea6e3284c4ed8d7f114e1bdc37f9137200e4db497d8d2b135637f47a48f3712263bbc6fa8f570e2613cc34793711fca21d4582923b19d6026c99f892b128e3cfc4d38dfb1e8e4c7452f93891ff2248468189db1de64c644d18f6b1eca4ca498791e514b64464527821f14aa29948a14deb936a2a4c384899b0df22484190905926153f0e38987110cee19a437e941b0dfe1a3c2798e4d21a63f0c6bc5011a44e0f4438983dd26b6359c3888d7f0dee40446348de31f6606ec7c58e870dfe495c347922d0e1237ac6cf8d8d221632b49c78eb50de9442e0b586fca71f130c25d8d9f0e261bfc3478d7f0dee32b49c78cc51b5a3bf463a8f170c62500a6f5c7111afe1bdc389868f245a1c247438c6905324dc47f2923b08fe118404f8ff5177a32b46628eb505723bf437a908718ea3c5c31086290c56500a808cd6716e6489c1e88b6325d6266c77783dd14261c4c9ad87111afe1bdc4538bdb17c6372c86c900726da40446f18fb303763e2c74386ff13b6495c347922d0e122a4c8728deb26e23f94582923b08c23fd430489512812244c97d8d2b13563d7c7ab86f912423ac44948a65128e3cfc4d38f531e923cdc7fe8c2f126e42c4098938e9bd7359c3888d7f0dee489c1e887130dfe1a3c9168a931f16495c225845313b6229c803936d16e62d8c9758eef07ba284c6cf84bd0976130c6c686f9124225443838a651a7e34ac76a89ab1ebe3d5c7fd938f216237ac5828c2ea81f2f2c88f538fa8323f5c0c386fca023359c3888d7f114e1bdc6e5900726da2f6c5f190d916e6489c1e88b6325d6266c77783dd14260a64680805f0dea40447d5938f1b3e12f42858d8d0df224844a8870714ca0c741908d3f1a56478c4d590e52162251479f89a71ea63d447ab8deb122624a44a0931913463d547a68f371ffa48945498cf313b62c146174cf3837635cc75b52258dee16dc9124deba0de1bf2617d00726da34fc69589ab128a3cfc4d38f531e923cdc489892912824c644d18f551e8e4c748df930f1eca26d47b550b1a7224cdc88f538f853240447d58dad00be34046b387111afe229c37b8dcb200e4db45ed8be321b22dcc91383d116c64bac4cd8eef07ba284c389935b27ea1bf44da912d28361bfc4ed868f09e64e3c6fa922d1fca21d47ab870915262c1491d8ceb056a34dc67490b10c3230bc304860312a2502470d931b1a564cfc8898945135624ac6f58cf31e7e37f448f89a71e92503c1928f371e8e29947fe931d2215457e38482ff17f63e747cc8cf71cbe457c7db4c2f8e2235fc37b847f0dfe13cc3478ff51af2118423692571fc2312c70d8c95192e3abc7db8c2f18563dda858c63921623a327c6c6031f194d7e5ed8be321b20ad49af510b8c0e18249b589512215404691383671b02017c37a8d670e2235fc45386f71b96401c9b68bdb17c643645b983d116c64bac4cd8eef07ba284c389935b05321bf44da912d28361bfc4ed8e230d1e13cc9cd8df5245a0b447ab87091526439415a86f9124241bc69f89131252251c97e89ab1bfa3d2479b90111fca367c25e8fd51b1a25440498a651e7e2c1443a8ffd134e33ac9c950119afe1bdc389922d0e12187c5f18bdb199248ec23d847d05fe3a642658e3f0e0e133c26690112016171462d8f1718e63eec2f786291a3235e2a0dc1bb1cf9489e91386f8a33346647d95227a44e06ec37f8d670e2235fc37b86ef28363a946c08f3318b216d46b88bed076e4e6c16885c318d23bf492b8f8b1f6535c66b387111afe1bdc62c8dd1244e06fc0dd8d711e661bfc347922d0e12506c75291a916c60c945328321063a36b44539137200e4db44ed8a1316e60a6457b8301273a25444908d3f1a563ce462492eb133626ac7af8f57249e32c499b89451e7e269c7a98f491e6e3ff437e940520324c048728c68a49f276c6bf88a70dee1bfc89b900726da34fc6958f3913563d7c7ab832514ca4e4478289451e7e269c7a98f491e6e3ff4a02c6ef0dfa26d48378dfb12263d1c494931d12825012624d41b1ee61bf262ccd670e2235fc37b9227037e06ec79986ff0d1e48b4384941b1d4a46a4377829921a63fd46498c591ee61bf262cc6ff0d1e36043778d7f0dee4e6c7118c590c5a386c9c78fe527ea418c91d847f1af61bd46248d8705a22fb42e185bf18d2493c8708fb31f3e3e2c22f9256a45b48b43884f33a8361c4c7b986fc9f7b2ef47d954059b5a35fc37b85b7160a2a4c8df930f1eca3dac4d1931912a212f49ce9364a837359c91381bf037635c41928a650e0e2d1c190831d1b5a1c446bf88a70dee1bfc89b900726da276c50986770cd213241b493fd12421bf44da899b10ea1c2469f912d20de3bbc67589131bea4cfc4948f571de6251c6a692fd135a269c6fe8dfb1e923d1c79b931d1ffa4e2482c941b0e263b24a028de902d2447c86293911a82352c4d18f6b1eca4c3c52d8fbd1e6639449044f33864a299453793fd15262a246a38b4716e639b44a88ef51dd23da49788f431a4e3ccc66f8b051ed9)) (q (ReplayFast.packedGroup 6 0x3d3c913930c9973008406481630066096c65c51e58df2005c07b8e049d331c2415c825503ea396a65dc755029d3de65388a6f24ca29529d9cb4725d64dec36993b2a53f388c5ba5053a4760bf271ac0371c693cc60128a64a71b37a49c687129cbb01b472e4f1f846a41d2940c4f30dd23f9268fcd670e1d31066208c8709aa347a8acc0dd22b143466c68706a09333dc6cf916f09564122876ce7b00ca31a480f90ec990b321437c521380b23aea642c6fb037e1444286850f0df635fc37b8c850e1e132406f921319ee43446e8878b0e124a043888f1f1afe1bdc20891230de94a0667b870f0df6341482f8cf701961bf46bf86f70df6058494084110dea017c90b528182c21bf437d814b27ae4d546f180cb0dfa024404282f703ca4a040b48dd2a1a333dc06586fd1afe1bdc37d90d11e62341482992b502c24a7c383814b26ae4f5c7bc86f51bc6469c828808525013cc667b90d101961c4494fccf71afe1bdc37d8161253e052c87a8411242e1bd2868c6fb180a43443888de31c7a43d40b08f30a1a335fc6f1912320a6340437a922502c24342909c50f0df635fc06f92131f4234046f152138a22484c28685030a1e321438786fd0df6037c65d8e990e22302460381e921821c1c2f992d50e120f543898ccb23ca4e141a08d331c7a1bfc74193669a3b1c3c2f987111afe1bdc37d8ded21ae43ec8548d1ca3cb35fc37b85110a1a140c2878c850e1e1bf437d80df19763a6438885b501961a9c35691e5243241ec69986fea427143c37d8d7f01be484c6e890e6a4273e846808de2a1cf144428685030a1e321438786fd0df6037c65d8e990e2235fc37b85b70e1216d42d880cb0e1e34cc8918e810dfe1bd485e90e724261ab482f4e99819635fc1ed8d332246378c74086ff0dea34047d08dd11d32489435990b70e12417c9094e9987b60cfc6e24cbb8a221434281850f0df635fc642870f0992037c06586fd19763a641ed93eb17be35dc1ed80cb02c2387494f87091ca6374415b8fa322a64a5c9264bdf8df6037c37e83db01961bec0b091b51f9e3e2c71e53eb8df605849f591b50e264d9c71e4e999976144428685030a1e1bec64280df01961bf438891230dea3a6468a8e8f26ce1c4c1ea93ea9d331c4437e8d7f0df6340402c8fa1244a1c2474c90b71a66439c3518bdea1cf374438880cb0e1e479482f8d7924261a3c87351e58d4e45b41ea93ea9d331bf469986fe99771bec06f86fd197634cc37f4cbb8a221434642870f09921bf4281850f0df635fc06f8cbb22461bd438880cb1bc6340402c80651f4239549128dd1216e137426d84df0e123a6461f87070be6484c834905f1f1a05847418ca91b664112909d27d204e0bea74ccdd101961c3c0f483d50e2631d432786191b363a6438385f321ae190c9ae8d691d6d32ee65d91230de932ee1ed85110a1a140c28786fb1afe321438780df01961bf40b093eb197646d437f929f2426374476591e51aee435485b8dc4a43335fc37b86fb1a02119490c521399ea3e828f2cdd123ca1aac729529f867249cc94f51e59ba2394c76590d5216d45b6387916d21a932569a48caca7db31a475d4cd78e220f3c66b4c859ace1bea829c6fb21ea037c6f14fc9864a1c1c3068567260d329e012870700361bd42918ca71f92414c64293eca52f0094383801b0dea148c2b3929720ad30fe14a82551b29355e37d8be300b2355a619c2bb056e4e528ebc4c91b9133ee1668cfa97bf3f3c5f0cf8b1c794c5e803936d1a7e251479f89131252250498c89a91bf63d544d989a51dea44b498b52979b2232147e44c8d991a1bda9a2c3010e8a0bea910cb052441451649c8937239e12744a89144a68f1bfc4ee9095268d350e3888d431b89323664686f7268a4a5a68cc4f327154dd63888343057a36e296ec711067e4b743ba8fa4a39b10b48e64d1d9a02395270ec2bd1c3932362199296a68b10b47accf590ded4466802936d1a7e251479f89a71bf63d1c98e89131252250498c89a31ed63d949878a5b19de26ac6fe8f491e6e3bbc7af8f5714be3fe49c48d0322324c9c7349344a7574eac7d2526f98ba49ba96bd1ff25ae308a5d0d35b07a2398c389526d8dde49b2a0ad41517413d6677e8f58a5af3a1496992d6a4f349e46f14c8b837e4b6262acdad1d66315431b4d679ace037c37c52418c1a490292cc7111bc63ecc7c5875b1d0e495c37f92591fc93e0e37b8fcd2023440c77e4d679ace506c37e4fc38482090c17f52279eca3d8c4ee9341267d359e6b3922726b60f441ee8fc32022331c38987111afe1bdc37f8f83191632343008e4d0c262e9c71185b51a3a4dd468c4f838dfa359c913935b07a20f747e1901100f23e0c1ab87111afe1bdc38986ff0d1e48b4279913717c22f6486c8bdf198e2dcc5b192eb23ae461c7fa8d79160a16d477e8caf24ae43346198c3f098e3ecc70c805f182e44947538c951966386c8f28a4f24263acc25e8950a42735fc45386f70dfe44dc803936d1a6e33a4509899b1dde276c4da8df51eae34ac4d58dfd1e923cdc9098a5d1ff1325637a8dd126b6332c64a8c971dee3edc223919b19ee104423693c91fca0bd46cf92d12319484e50989db136a266c6bf88a70dee1bfc89b900726da34dc6748d2b135637f47a48f3728124cfc49592131bd5475e91383dd1426) (ReplayFast.packedGroup 6 0x47c6549938914b63de45458d471bd21c2414a8a65050a0a345828caf23e233046de90e5168e33448008f69266e4d0a87dc5b70c1e3f2a616cb0522d23cb414d8d1f0f261bec6b384c9052a1c1c2f88fd116e629946428a131336248437c86fd20de4bbc6bf88a710ea44b4802936d122624a44a392fd13563bbc4da8dfd1ea23d5c37b8285051a39a4675933f1de635344d38dfb1e9a3cdc7fe8b61185a4ff430189510e122a4c6bc90fb258e1b1c634938d267a4baa796d16916e6347c26482950e0e0a6c58286fb1ace2d846bf88a70dee26d437e89210df2266c3c98c85142617cc73993fd168e3cb473a8e971c9e32cc92c8ee725d6400c61689511ab130b625e8609185a49c26acd33b15261c2414a8a6520de4bbc43a912d200a4db44898929128e4bf44d58eef1bfa3d447ab8285051a39a4675933f1de635344d38dfb1e9a3cdc7fe874526324d644d1931d1ed63d8c98791f10b6a3a2486986c30dfe277457c90951dd947c665790e723e1496668f87931c9e132414a870705361bec6b38e97196635fc37b933b197a17cc73a93fd15261c247398d8116e6321450989b51336248437c86fd20de4bbc4538875225a40149b689131252251c97e89ab1bfa0a141468e6919d64cfc7798d4d134e37ec7a68f3716c237a436886c71d1249c42da895124b232bc98c9359200633044d1931d1ab236f47b5938916ee43947b18ee515124c3c66f8d4714b63db49a3931b1dfa131c66990cd1baa444c5efc1bb21553cb65a3916927fa347c26482950e0e17cc14d86fb1ace39cc6c08b73190a284c49086f90dfa41bc6bf88a710ea44b4802936d122624a437b8285051a39a4675933f160a2d843c987131d9237a48019259241a12f4304863f193a3cb45ef52599bd21c24142828d0dfa266c37d895119724964a09c16703a6504c7335259952626d437e906f25de251c97e89ab1bfa3bcc6a689a71bf63d3479b9359263a4e2498c89a31ed63d8c9878a5b1ef22a2c6a387090dfe276c7b0925914fa29ec656822b046a4d248ba81d91cc94cee2d8933a9ddb41bc9778875225a40149b689131252251c97e89ab1bfa33ac99f8ef31a9a269c6fd8f4d1e6e35046a589a31ed63d3c98e93891eca4c3c52d8f791516351c7778f511eae3ff477a8ee91ed24c9c9788a871ede34a45848eed160e3bc498f8a81202e43946e1924d0036444a8b4cd1f051a2c14331866f0c8619149c6916912a232145098d1f136a266c49086f90dfa41bc9778d7f114e132443a912d200a4db44898929128e4bf44d58dfd0dee0a141468e6919d64cfc7798d4d134e37ec7a68f3726b24c7452f931913463dac96186ff16e60a545328eef1ea23d5c7fe86fb1ace2d848a4871325d6388c30c9328a2932dcc68f86fb1ace2d846428a1309921be449086fd25861bfc4ed8d7f0dee229c4cd89b510ea44b4837900526da244c4948285051a39a4675933f1de64c644d18f6b244e4c3c97789471a9a269c6fd9359263a296c97e89ab1bfa3d3479b93891ef22a2c8a49003168e037c14a8a651dde3d447ab8ffd0e0e1d1414d87931aae36f4664925926c616dc30385672752142c7628edb248a3f5470e8d411dea3ba47b4932725e2349c59e937b20e20d346079129150e2a448d38d5519a21bd453e8a7b00be492c7d951298dee229c802936d122624a4675933f1de64c644d18f6b244e4c3c6a08ef51dd23da497892ef128e4bf44d58dfd1a9a269c6fd8f4d1e6e4d6498e938914b63bbc7a88f571ffa4c9c7bc8a8b22522a146aa8a811aa634a45848ed7160e3bc480a90131b8646dc889914b2145387649c913509ba303c7168fa319ee369a92cc709152643949cf5149968e3de45b986fd20de35fc4538875225a1bdc142828d1cd233ac99f829514ca1c1c3a289b5133635647738ec916ee355c65e868f1dca36f49168cdf0e122a4c8728d47150a3db47b78f691a523ba45848ef523b23504583931b1de247248a451699a3e19bc5b984c9052a1c1c3a286fb1ace2d846bf86f70dfa1be43c98c851e3212f43048e3f0ace037c72c870922d2400c7738ec91aae471492c86cb0da60eac1d880871d2238bc71c51699a3e132414a87070cde3c642b38e3f0c122d1c1468645271a190c5b98a65190a284c4cd89210df21bf483792ef1afe229c43a912d200a4db44898929128e4bf44d58eef136a37f47a88f570dee0a147348ceb267e3bcc6a689a71bf63d3479b8ffd160a1bec6b38b610f264b0c37f89db239e461c7a38d41263a352c4d18f6b1eca4c3c52d8f7917be1c4c975868f09e645a49924bdf952626d44cd86fd20de4bbc6bf88a710ea44b4802936d122624a44a392fd135637f437b8285051a39a4675933f1de635344d38dfb1e9a3cdc96189db1e8e4c749c48d411a96268c7b58f65261e296c7bc8a8b1a8e1c2414a8a651dde3d447ab8ffd0e8a2c146ab91c51b7a44c417890e51a4e33449bd90711ed23ba46f99113266b00dc99a532fa65e4c9268fcd1f0df54f6657c8de927b14fae06080710135439e5ed938d26d5486610280611f2d441e2029106a68340149b68913125225047799095267e4d0437f53599e8e3d3c4ed8f6b212a4d62992ca5d14aa29cc9924d898dee11346c4530da5de40149b689131252251c97e89ab1bfa35344d38dfb1e9a3cdc98c89a31ed6))) (q (q (ReplayFast.packedGroup 6 0x1c4c9678fa91f163a1c9b386ff24ae3f9426e93031b3e37940a88e7f093e3a4a9f6cd1f0182032491d86fb038e1be406f86fd0f26321417693ed1b3e33e47f253ed8e120d0c37d81c70df2037c0a581511a1e2e8c07a80f71cca0b4c9f651698df6071c37c80df1db940468709010a58f1be437d82851e5a4b1c63481c701be3aea963cf2d0df6071c68f84c9051a2f8c86c92c722d23b9c3898f2d052a29946428a131336248437c86fd20de4bbc6bf88a710ea44b4802936d122624a44a392fd13563bbc4da8dfd1ea23d5c37b82851cd233ac99f8ef31a9a269c6fd8f4d1e6e3ff4383829b160a1bec6b380df20c2254474b90fb01223b7287dcc851426347c4da899b12421be437e906f25de35fc45384c910ea44b4802936d122624a44a392fd135637f47798d4d134e37ec7a68f3726b24c749c4931913463dac7b1930f14b63de454586fb01be3bbc7a88f571ffa2d8437b879321f617cc687870915264dac5a38d9f277e43946a38cbd27ea18fc2b58a851a4e18847b78d2d1a523b945848cdf1eda47649a38b070d1e13cc778931f150229ac52a8ed508a643349674e97990a284c68f89b51336248437c86fd20de4bbc6bf88a7099221d4896900526da244c494894725fa26ac6fe8ceb267e3bcc6a689a71bf63d3479b895126b24c749c4931913463dac7b1930f14b63de454586fb19922d843c9916f0d5e1aa474b910521f617cc3848a9326d62d1c7e890e51a8e32f430186011b02349c65990911a5a3b9466f8f6d268e4c6c669911300be475476751058d661aa43578d1f0df61be406f8d7f0dee1bf400d80910dea399c68a86ff1d0e433422785f31cea438488250619e5a45a438982950e0e182437c912320c14b1e8b48ee70e263cb458292c723222a4c90e91f0a7db0af437d81c701be4fb45fdc2cb17f60b3c95d51f19a3e132414a8a65190a284c4cd89210df21bf483792ef1afe229c43a912d200a4db44898929128e4bf44d58eef136a37f47a88f570dee0a141468e6919d64cfc7798d4d134e37ec7a68f371ffa1c1c3a286fb1ace2d843c98b470be632f468691f1249a30b46648be321ca1bd486c906112a2071c06f931926b24c2c4d1931d1a4e3dac9c48d2d1ec62a24772930f1a8e337c52d8f791eda2a149a38f6f0d1e34a458491d9160e3bc498f8a8114d629545278a4d239246dc29c90e11e4646149c28d9f0a1612ec26193d71c2e4a42791d06f1996190c73f86bf272216d46699125195d418637a8d1f0f2617cc6868d7f0dee1bf437c86fb190a104478c84bd0ad64fd431f80df1aca188430990610962071c7dc8cb31b323c8c37f8e5f1a023a3a7dcc6431f7147c637c86fb012203fc0e38de2a43b464454992c722d23b9c3898f2d1a3e132414a8a65190a284c4cd89210df21bf483792ef1afe229c43a912d200a4db44898929128e4bf44d58eef136a37f47a88f570dee0a141468e6919d64cfc7798d4d134e37ec7a68f371ffa1c1c3a2829b160a1bec6b38b610f2645bc3578e97168e32f430186010c1232cc4a881c701be461404881031cce34540a886ff21164d9a8c2c99b20de4bbc6bf88a710ea44b4802936d122624a44a392fd135637f4675933f1de635344d38dfb1e9a3cdc9ac931d27124c644d18f6b1ec64c3c52d8f791516351c37d924d185a2f8c872911321b24c2c6938d2d1dca337c7b69185268d46469638f2d052a1c1c3a2829b1a3e35fc37b85b709921bf437c86fb0f264d8c2f985671b3e142c0e38343232249147d08d0101be4872963c6f9052a1c1c6bf86f7258e006c8f186f4a58f347c6bf86f70df21bf426482950e0e1d1461691e30de930b637d805f01ca02840c28fb2a2d33cb468f84c9052a1c1c1468745053635fc37e86f90df61e4c1e68d571b7a3a141bd9169056e4d143848e3f185a4b1c8f880a1031e062c67d83c90c0e188c76d51f18dee017c37a939922de071c1d152c7a0ae1c22616cf2d1a3e132437c87451aae36f415b83cd051a3a149a28e3f22d21c2414a87070536415c3848d1f0df61e4c87dc6f901be4ea468751699e5a347c26486f90e8a355c6de837b079a1bec15e81c706860e8a796cf2d0c06347c37d86f909920a341428f2d19961e4c6bf86f722d243ec3848c2d0e2632545b98d6716c23b248018de915260a6c14a87070be23f446c08a65190a284c4cd89210dfa41bc97788a710ea44b4802936d122624a44a392fd13563bbc4da8dfd1ea23d5c7348ceb267e3bcc6a689a71bf63d3479b8ffd160a3f2c6bc92c70b6239448f88f270dfe276c8e78f471a824c746a5938913462a247b58d471eca4c3c52d8f79237e2a147928f6f1a522c2476b9321200a4db4489892919d64cfc7798d411a96268c7b58f65261e4bbc4a392fd135637f46a689a71bf63d3479b8f47263a4e247778f511eae3ff45828a6b25e229547b491b71dd232bc6f98cc11a422d1c8004f278e260a54383828d0dfa1be437d816703a6474c68882cd01e23c9c7df51f18df60a341428709192a37a4549829514ca266c37e906f25de251c97e89ab1dde26d46fe8f511eae3bcc6a689a71bf63d3479b8ffd0e0e2c144a8931926b2268c98e8f6b27123d8c9878a5b1ef22a2c6a3930b150a3dbc6948b091dae2c1c778931f150229ac52a91b723e2504c4ed4c958dfa3c148728e7f1929) (ReplayFast.packedGroup 6 0x4c746a58ffb14b2268c537932e99430a6c6f78d230e2613cc78b8d7718de31ac9cd82b71b7543c60658def0e264e6c6f84d238e020f6c6918db098a316642cf913ca7d32ff45fb82fc9f1f48f470c4ba99a02458270cccf70822052a84fc295213d2f268bf893717924e44860516da2da42fa8edc7091526476a652c875225a37e288ac9db0dfe4c6c67789ab1bfa3d2479b8eef1bea3d5c52f8ff90df224848378929267e44528f9c88f214e2232608cc1918223f5a8d9c6fb00b246ca6e3c0f526aa39fc72d8f99045243fa7bec6450b6a3f2aa06c6450b6a3a229d2cd1f1afe1bdc37e86f90df6037c9638793274a331403282b923f20bfc38984f30d1e409c77e90cd1f654e9668f84c90df64b1c37c8d7b0dea45a46bf86f70f264e942db841327fa1914a0691f91aae181c15a8cad230e331c89e540d9a3e1be437e9169274a4b0c26486fb258e35ec37a8d7f0dee104c2db80df0e265034279868f23594e968b492c71a3e132437e86fb0f262a4c9d28f7d1b0e0bdc15a8ead00b247146e353a59a3e132437c8cb922d22dcc6428a13136a266c49086fd20de4bbc6bf88a710ea44b4802936d122624a44a392fd135637f44a88f3f134e37ec7a68f371dde3d447ab9359263a297c7fc86f726824c644d18f6b244e4c3c37d80df258e2c146b38b610f2637442da85b123f20bfc9c68713274a47cc279868f2736409c6bc8d811dfa32bc8b790cd198232947bf924d195a504470c801705a60b5c07a8e6521fe486c5d48f9c994b4dac9754f7da2d24b1c68f86fd09921e4c7be8d011d5a0ad48fc82ff1b8f1c4c9d290d29efb347c26486fb258e1be46bd86f522d21bf46bf87931efa38b42808dc70e26434c7fa868f0cc6190c75192c31946380a6e3cd1f1afe1bdc26486fb258e1be46bd86f522d23df47e6840d1c5a142c280847f08f6321450989b51336248437e906f25de229c43a912d200a4db44898929128e4bf44d58dfd12a23cfc4d38dfb1e9a3cdc9ac931d27124d0498c89a31ed6489c9878a5b1ef22a2c6a391371dde3d447ab8a5f1ff22c146b38b610f2637a48fc82b51efe3ab492693c918d200949588cc706ba371c3838a65194a19cc33186432586276c7c783f31e5e37e477a8ee91ed24c9c9788a871ede34a458493e90d424324866853725363e4c07d862b19994fa65b98ff50c6e3b2429f9003149e4fa476b4f8f9a3e191432186730e0e35fc37b87931f1e3f142b285390a6e1c5c8648e59230e2e9c62890f0a1931a8430090c8994b1bf4926802514ca1c1c95893c91efe2d1c3bb8de90dea103489b8b731ef226d483792ef10ea44b4802936d122624a44a392fd135637f479f89a71bf63d3479b8b611f963a2465290d30c06394434a8ec92006440c6579125194242048e9862b0a864fb28e9ca650e0e2d1c6f486391f22327c62b853919664c6c38b8eed0c4e276c0e98fbea1031bf4926802514ca1c1c5a38de9136a41bc9778875225a40149b689131252251c97e89ab1bfa3cfc4d38dfb1e9a3cdc84085410c72293c9928d27167a41c41d6861d23a64c6c4ed8eec9943180c5328707168e3de44da92ef10ea1bf4896900526da244c494894725fa26ac6fe8f3f134e37ec7a68f371ce632841f990810c723eec6d48c9d0a72131c68d8fc70cba403c21f50818c5614fc9f6cb3f149e4eee9928d2699433e3c650862b26362cfc66993baa207166c8814f7d9a3e132437d92c70df235ec37a8d7f0dee1bf42278455281a47e415a8ead249a31a40128cc70e0e3bf46c885270c8a3df2a06d2c71a3e35fc37b84c90dfa1bec3c9871321a619149d28efd05fe331c15a940ca2d3347c37d86f901be4b1c6bf86f709921bf43c981c722d23404032805f27da42049e982bd068647e417f8713259e33e47d48f8b26ce1bfc92b84dd274a409c7838efd0b6a1afc3018601208a127c8318c4d029a457c67b93c91f3d4f4e84093ed1a3e1bec264916900be1bd40328d01258e35fc37b86fd0df21e4c38492250a164f4c9b187071b2a0f341ca871305fe1a3c9d28f06a1034fb468f86fb099245a402f86f500b2019468086f9258e35fc37b86fd0f26420438492250a164f4c80891e30e0d404671f802523be181c6f786370e2619bc3478f06a7a71bec37c80df1f521bfa840ce3f1a3e1bec8b4805f0dea1be437e80df1ace1e4c12a90810a02142c82f86af0d521acc9e98fa90dfd436e86d8c68a7a71bec6bf86f70dfa4f4c86692cea7a71c1c2f9844f08aa364473993d32021420668f82550e0e17cc1a186f91c7e1bec8b4805f0dea34040e380df1afe1bdc37e8793190a42047f28d9f098612ec0a58cf71e1639542d890ed089e42dc821cd91280543b637d8fa90dfd420668f82550e0e17cc12883430df232e471f86fb00be1bd468081c701be35fc37b86fd0f2639ec27f905f0c721abc3598c531c5a3c2c7d0814d081e39a437f816721023fac09190ed0152399482153ed9a3e1bec8b4805f0dea019468081c70df2037c9638d7f0dee1bf43c98c8524760324060808d244a1c2415e834327da3a4c1808e3f04a2095438385f317463f9482f863918a61abc3598e2d1f42103c7348fa90dfd39a6383844f08aa3644a01901097471bec37c80df0dfa367c6f2814b02a22e8c7324e939a3e1bec0e386f901be1bf43c98c85079a)) (q (ReplayFast.packedGroup 6 0x5847638cb7234210448148f9f0962313465985ed25423e1a8d0c6fb0dee3adc80791a124ee34540328ed89d671bac82387071d661be46cf86fb1d8e3adc092811d2082487a807d1a5033638f2759cd9f097a4a7437e51eb8c121bac82391eb1d66367c94e86fc9d6747b468486f8a3db36b48f68eb2a3d712f493b86c91d6647aa9f7c3d50e261bac6bf86f7245e1c2437d93ef0e0e45946c086fd201e45bc8508d790d1e3dec37c8d5d0dfd403e1ea871327de1c1c2f989b50dfa1bac8b290d714ca35fc37b900f0b6a1bec5b08b7325d61d34815829b267647cc6bc90b51ef61b0437c81e90c7e3b1c6bd85130dea386468e51f39afe229c37b91f3200e4db443a912d19d634dc67486eb07aa1c4c99d8d910df61d34582829b245e1c244cd8eef0c124cbc4a894091a564cfc4d5892b1bfa251c7a88f3f134e37ec7a693591e96336c7fe86f91242058467f8cb91d8e341477986f5224a383c70c8eb700624c6487083eb21ba268c6218f6b12723d8c66c8f3514b6439c7bc93c91b061504527932515f240b4367811721bd4fbe6bf86f7201e374437d874d0dd60a6c9178709213e4fbc37e4ba5803201cc04d50a1a2de0d0419d8ded1af232c43478f7b21412fee384825517f6493401182151f32396c5d28bd721fe3b4416b8c69215d4fbe38482550df24ab40b08ec7004a0c8c9f78e0f1a1e493419d80f517f5403e37d887516c20f545b992eb0e9a2c143758713205635fc37b933b245e1c244cd8eef114e3f2c74490d30c124cbc72886ff13ba2544a0490b5212a07a40f28cef1f1226ac37a91131ebe34c49b6891325f6251479f89a71ea63d247a5900f111e3a9c99f892b12824c644d18f551e8e336c9e9870714ce3ff437e89b5225a059c7b58eeb1d863d9477a811719b23ba47ae8c6f1c8e2e7e6d692ac98df1bf43848d8118de1b0c6888e3921c22be45cf807121c6443c9b753d38df607a47c486f51afe1bdc2f990d721c2438c68286f8a01f403c38385f30b36435c85486fca01f1bfc37e81671c6e02bc92680250df14bde6d692f69a370c8c3834ce3a7223c1467153eda6aa1c228e9c59f25464cec6575067a0ce47cc37b53779e9a4dda666c61b1999420601a80370dee48bc384532f8c02180c659529da53a1c025f9c12f17e54d4e32186031af1458e37e81671e214cd699a87089e131c040e48f090e9a3eba74acfad0e9a46928ebd1d70e0146e638081cf1f59405637d81c11c79354e9f88dc8a02f405c6a9901523714c8e0909322a7f303049fc4bdf8df6059c5ef4cd78df6335c63480df1bc536fe7218dbea70f395470f9386a51f009c6d68fd4a0db3a149a251b1811a46c29becf6919a644dc4ee51578b5e1bd46d190e122ad4a1e37d86f900364a1c072809d1f663c6c37e53f18992347a8c4c6ed0e213fee0b486fca58b0b3415b82faa363019402c80912361314632685eb0d11498e32785951fa5453e93c8fb30dfe3e2c347914ea1df1bf432186450c9e193487792c30df143be6bf86f70dfe13cc6cc868f21dd328633b8d1ea1e31c040e18db09a47332416686f728161c1c69190f119420f549318c51245e1c2415a909e98a3348c37b8cc928161c1c62890f1059a32841ea926307a22d845b98711114e372c803936d10ea31c442e8ceb1a6e33a414d8bdb17c643645828a670c8619cc4cd92c523f22fd415a8a7b0e122a443038e911fea5024764933f200624ac4a392fd1356266c7778b47142631b45278c7110ba21d445386f7136a37f47a88f571ff646247f984bd0df224844a893f126824c34191937ca31313547e68d01277a1be29cdce2d09aa3f9a931c7111992314414d940b0e0e1bdc91d80c901820bcc7d08e2d1a02115c37e86fb24c61c249cd8e891ca213547f88fe50ea608bc1138d9f23121be29cdc6fb0ce641f437c80df27e5498e91d871127fa181c3398ba71d223fd493193d125064e6a650ccc92816314469190f1160a328496282cd0e220a6c17c83011cd648ec5fb87091c5a4ff430386fd0ce62e9c7488ff520e64f449cdcc411fcd4b164cd86fb14262d1c5b9871118da293c638885d10ea2f6c5f190d914ce1c1c37b8dcb114e38fc12a870915221be449093fd0c0e190c33a866d1fea2d8431b8f1928123b248018d9f12a2037c0dd921f1792276c191937b258a349a650c1bf0df543c638081bf0df5348e69181c70df5348e66482b7114e1bdc6e5900726da314443a8c7110ba33ac69b8ce918d631bc14d8bdb17c64364582940b14ce1c1c69190f1194248ec06480c11f4238b468084570dfa266c9cd83cd059a0dec83693451fe238fc12a8709251e3a5437c8237047200948b190411cca38129cdceef136a1bf45098c6d149e31ac6378713273613cc5ba8f171fce138426e867d0df224844ed893916c241bc4948df5128a4e5c4a0933f1eae26ac6a68d411ff637f44d38d4b1e9237ec4d18f371e8e3dac98e8f6514b24c3c537932525d53286664940b0e0e0a6c6288c6f18d631c469190f11426229c37b8dcb200e4db443a885d19d634dc6748c6d149e2f6c5f190d9160a299c6f78ca10e260f5c9cd84f3168e2d845ba8f17274221d4453899b0dfa26d437c89211dde4ef483789291a024cfc9a989471f9a353497e84e109ba26b44d389db127237f46fd8f5f1e923d1c6a08f571e6e) (ReplayFast.packedGroup 6 0xc946d687090d120da43278c790e2641cc8e08c2322ea4b4475a8e3f1f761bd28f9c6f9064a1c1c190847d27e21bfc5d085b70e1212f46cf86ef085a47cc1b48c39282a112261cc6ff089e16dc38493f108fa30e421d92570e2641cc82d8e011ad60cec0a754158df212f46cf840723361bd46f293d700be4d540df8fb3029e34640c08d6a9cdf39bc2d086fb23e71bfc227847d27e22e847b98ea50e2646a4731868f219a4b2a794c6fd184a16dc38486f91d8e12f46cf8f2923e60c8467986faa3e7494461285b70e121be476384bd1b3e47cc80e5251984a16dc38485b527e21be476384c3097612f46cf847d0dde35fc67b8731006e1bd42188e5524a250548688c7118fa31dc21e8c7b0dfa36ac37d8d8d27e211f43778daf0dfe385c9db8ba124be3dca6d7c6f9037636bc8aa80931fa950566128d7f08fa33dc2db8709006e1bd42188e5527e21bbc6cf84bd0b6a494439885b10df23b1c83d8caf282a1bec37f8c3b089206ec6c1829b1d6e047409290c10e0e411c2d0852b27ca37647eb8fab183636d2928c0370dea10c43988cf727e21be4763847d1afe101c0139251251e1c1c6ae8fd524560c8c83d86fb1b6a1bfa8f9c1bb0df5434622485990b2e43443874c258df23b1c25e8d9f0dde309437f91f327fa3f2c384916f1ada32ee65d814aa3e71be476384bd1b3e11f46bf91f31df63e8467b8f8f27ae006c37a4c258df23b1c61291f31df61be425e8d9f08fa35fc7d08cf71f1e4f5c00d86f4a3e7071c37d4c258df23b1c25e8d9f0dde35fc9fe93651f96434c952870922de18cc38986951ada052c0a7847d27e21bec0df8fe709aa1bf47ec8d01239a48ac1e8920127c6456461252dda7de32da85cd1f9213e4b1c85c50838376037c6da908325b935767ea8c171a1d42869d58e3ca54344947534f9fa2324eca5f9c1bb0dfa1be40b38ea0a23706ec37e81671cfa358c88d8bf2a2f7006c9994c138dfa39fc82d8dd3182645ea8d5cd7f0dee340421891aaa7831bac82f52f99bd22c1497c4d09a38a1bac82f51ed8e26073c6cb81bf27892f765ee8be300b23ab28f5c7110c124df2973c70f0dca40aa9bec7110dd63ebc7e54ce799ce4cfc6a08ef51dd24df2998d3890e1244845448d4719d64cfc6a08ef5134a3dac7b2930f14b64dbc6938cd126624312952c7111f6a1e6c7444c0d982e30340aa92a525cd32de6cb81f2a45748ac7204d8f8e1e36447144c25984a447a71ac4bd1b3e38d43aa9214a11b134472a8e1f19ee1c240a7908d1ad14de69e28d9782c21be27d2c0991b8a3e946cb8bf720fd436e72182f6a5170a5494551a19a023ac2807c6ed1afe1bdc2db912f20be1c226e7c6fb18d2373a899cd7f0dee0a4c8994e8382460532759ca87202d503ea078fd4973f17cc5cf8706a80f2424a03890aa677296c7bc503f86d63f52a06d40d0e21346668c87009aa712f46a94e4d9c9a1c42833cc5d20cd4d963888e511d1130466e882bd1f954c369a0930ca29f453c37d4ca7994e1c228d6cd7f23593b069fd8ec0a7e74fcc37c5217a42e1bea864cc9321914f5e9eb86f89dbf3b7c3835353a6a61c42931d2630e1d33ee67d87129efb3df438853e389e64f8a8acd1590df530166028c10a433486437a4ba187ba2e8268cd3f11a313ea67d486faa837506c37d53cda79a1c029dad3b50e1d4f469e88700a4ef4fc493b5419a8321c3a796cf2d0e213fae7f586fea4f349e437d53b9a7721c429e3d35b278d34ee8028d3aa0cf318483354178f26347a6c5cdad1b15497e38385f324be1c1a94ec6ff247611847d88dd49f5f032c8594eb59d6a3a12859d0b30df63ebc2db87091ba21bac94e81bf1f4e07cc64292af23ee0a6438382fd0be61a2437c8d811d8e44741bb8eb71c7a019402c831d06422f340cd8e851962505c38952af990a38a47208b9f0e0d4a768598faf0b6e1c24375929d1f4e07cc9578c851a6a417c9b291f7207d4a760df86faa16742cc7d786eb0b6e1c2414d929d0e0e032c897905f04b609446e882fd0b421bec0df81f3255e2f147079197068635e47bd86fca1671bec06f86f8a53b3ebc2db91f70e114c8e09693229f5f35fc37b51e188fa47828fbc0cb04aa0a548974fd19afe1bdc891911d0dea34047c78fa0a7df0f6c9f74e4f9dc21bfa9f7c6fb037e0f743a693ef0dd6393c38385f31fa247dc0b086f89c9f0f749f786fb0dd6393c5cf8fd09c9f1d348fb81610df147de8fb86fd07aa1c4c3278c850dd6393c6bf86f71f5e4a7469a90b31ef61bfc2da935323a73bf470151f7a7de1bac1ee8e290e0e39045cf86faa7df0f7437593ef190a1e4485a53ef85361bac1ea87131afe1bdc91787090e9a4fbc8fb91d30dd635fc37b922f0e120f543898e4f0e9a4cec759902b265e18248b790470e0e095437d86f902c23b1c68281511d061a9c3478d6d201e1bfa741c1610dee3b1c0a886fb19823a246e882ff1d0646845fe81a1034a436c68a4e838dfe113c2638e831fc53ace375871320564cbc3018d7f0dee367c75986ff0d1e113c2638e0324ae4de299dc6eb1afe1bdc9178709208e1c1c12a874d07aa1c4c99d8e4f0df635e46c7868f05fe1bfc65b803701d647ac8f68d9f0df2342400f93c0a3db47b468486f8996f1a3c37f8ded198235fc37b86eb23ee47343a6902b0df61bd475991ed0df2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x37ec7a48f6b1e8e3cdc7b2931d261e006c2218da71da637946078dad030e39fc9bd918f07a20c949698706a31f36b437a918f198e2d8476f900325da45c410981fd14ce2a445a38a4d195a349c6a8922098d7181c37b85b727323f6270fc6f70b6e421489186f4a15b1bec02f927899f7181c6bf86f70b6e1bec322879f19f60a6c33090ad1c3e3bf463593b7258a135476292451bde493270fc6451afe1bdc2db8cfb1c3e42b637b802500361c1c37a8595215933ee67d80251fee415a67dcd7f0dee181c2db86fb0f3e387c9628e7b09e613543898ec5079a491492692a519f6356c5cf93a2a48b1bec83e81c71fa14b163cf851f1fce032c9524e1f9afe1bdc2db8e1f1c5a340437a8fb324da3aa694387451e394a966bf86f70c8a1e7c77e8cc7254a3aa49629244a733071c9cc52c59afe1bdc2db847d210a1bd49f884570c0e1bec962912327333b140df84d5271549163218ea90f3e19146cf92a5098612ec37d84bd01be491490f832326f636b46c68b61168e21d449089511afe1bdc77e8cc708ae229c89b900726da181c2db899b1bd24b145b98ec51fea138426e8ec92812276c49c8913262e3d1c9cc81bf14264c7494c8eb10dea34046348413244a400c691850b1a4e2c147e986fd136a194c8968ceb222949166bf86f71dfa1bec38385670be6165492290430dea017c7d98f1d0df94e666bf86f70c8a4a9437d80df097638f489186f527321c1c2b385f325b94e6680d8025052a026c0c286fca58b1bec3038d7f0dee0f340e3911d224601640328c690dea3a1415b837b258a40f47f88e3f0e0e08f49cc4ea98df64a9425e80df1afe1bdc3228efd198e113c30385b70f3e1c4c279868f1fea193c7548fdb1e2e071c8b48fd305320f5c6e782b7206d4a963038d7f0dee16dc6cf879f0e024a947d3909d0e260f6c7fa52a5837e1bea96ecefd0e0e148c821840524513e562b584051f29446e88d86fea38f3cfc6a68951239e250279ed32f1e794eee5a38c8f239241c49dd5043889e11548218efc9f0f3e1c0df86fa9f0f3e1c1ea8d97247636cc37e4f879f0e06fc37d4f879afe1bdc38786ed1f0e471c64285090e261bfc34790bf1b2e48ec96e81e50dfa49dc9528faf1e0e180c300870923a60af462f8c5d2516363c38351c79f0e48ec38781b70dfa072496e4f879f0e142438786fd238e0f6c93d92c30df149ee32186450e261bb46bf86f70dfe1a3c91687090df21c4c37f868f0df606fc6cb8d7f0dee4b2c06f90cd26ce3adc77e908b0c3231d28e3c6fd0e1e1bec0df86450e2614246cb8c851afe1bdc91d86ed196e471c7bd86ff0df24b2c8748efd0c9e3c5c7e986fb1b5a1be496580df24f53e1e38985091b2e48ec38786ed0c123e1c309868b1d4643bc7d786fc9f0f1bf428987130e1e1bb43048d65190a365c7c38cb30a1248ec7d792bf21123114699935ca57f1c3c3768d7f0dee365c38986090df632142898f871aca142495f81b51dc2017c7c886f4a57f182438986ff0d1e3664701845f09613ebe9f78faf0d7e4afc7bd92dc9f0f1c3c32185ed1f0e4fbc7d7863f0d821afa7c8c5130e1e1bb43048d651b2e35fc37b8411205212c437e8f910dfe366432193ef1f5e4dca7c8c6fb02ce4b2c37c51d3a3a61bfa7dccc6922393e1604e87450141315e38385f307d60f941ef932f0e2e190462b86151f0a3ee429483f11f21391e8b28e4722671c1c6d6921e97f71be406f870922fe487c84f935501ea2fea63cce85070e3fc2636cc6d18f239ca806c6fb0df2037c6bd90ab0036017c78d809ca3ef00dc9ab5277a4ee340488e86f8a4ef309464286ef24ee144c23691f707ba403489990351d8e1be2899c0cb22661c1c14c83dd1ba248347ee50358b6e1c2475b86ef184a321493b851308da47dc1ee900d04b609446e880cb05320bf469e86f9206a2f448b7833b068241a408f90b3260e32c48c08d5ea3ef032c2db87090b62374438793ef1f5e4b748fb916f0c12180c38391651b1e436c72185f31c7e094412d82fd1b522f1437d8f8921ba42248195277984a032c64285b70e12374437792770e1e4fbc7d792dd23ee45bc304870721b6390c128825b05fa1be45e28ec7206549de61280cb190a16dc3848dd10dde0f7414c93791e060bf469a825104b638c481a916f068635e47bd86fc984b1bbc9f88c2524ee372473d8d971e52411c9e2515ba2b6052a823c1bf0df53ca679485b70e121bbc9f88c251b921c3c82393ef23ee1c1a794c6fb08fa35fc37786fd184a49dc9f88dc91e52494438792d10dfe39bc7d08cf71fb2411c3838d971cf6059c77192af233e167c2cc8fcb214e3c047f54e6f9a02399c37c52d188fa3094377927727e2372479492510e1e365c96884310df61bd49578f890b321afc34a91cca5a31bbc6bf8fa11fb233dc26a86bf0df63b8c8cf4f29837e1bea928c6ef27e230946e48d9724ee39ec9e24c25a7e21bbc6cf84bd0df23b1c6128dd10b6e1c249288f29208e1c1c80d825525a21bf4875c7090df24d54875928c9e531bf423e8c2527e23ca437f8ba124a216dc38486f91d8e12f46cf86ef1cde407490087131cc606fc37d4e6f8df61bbc37c8c250b6216d479483250e0e39bc23e93f10dfe2e8492885b71ba23b1c25e8d9f053247cc6578eb51ee63a943898d811cc64edc06590369d6b) (ReplayFast.packedGroup 6 0x35fc9f88e210df638c437c92c30dfe037c23e8fd51a1e0c8407b8e7f01ea4f8c7f38d191cf646a438992f5184635ac63582df05b61c249aa921aa7c71bec0df92cb03024f12718cc350df64fc423e8d531c6234d40df93c49833053c65d8c2718324f8c37f4ce3839206dc7fd4fffa3ae2a4c3848f0527122a246a38fff2722401c9b689131252250498c89a31ed63d94987933b23b6338c82592a1267d392e61a8d7f22fe11f42cf859919ba41ec83c8cf70e12053c12a8e4b21d5388661a8d9f1b2e37226e0cdc123be388404c4ec783861bec76392a91a6a3b7a763cdad1d8e4ab438387970e1e0f6478952a9986a1be437d80df1d8e0a6c0e192a90e1e0f646ee8cf11a023c543839015097a032c93492b3278648c478c85150e2635f41a88cd6a02b30d40e186f91d8e4aa438783d90df6037c6ee9015053633c43838f151b2e017c37a8f8f27ce47a4190906518fe414491d851526f21bf2828cc350df6037c6ee80651a0249ac37e9051246648d465853e79afe365c9f3808f236a1bf2954cc350df21bec06f8ec70536070c6cb86f107b64aa491d847d0a2632dc70792b50e0e00949568c3f1b2a026c9e5870920d2094c12f8bc10c1a465a95acc350386365c37c86fb01be3b1c14d92a9247611f46bd86f51f1e0f6c2ca859b256a4a8c94686fca54735fc61a86fb01be070c37f8efd233a3f3295acc350a261bc49398d9703860f6c6e88ecb24ee3712954cc350de21be437d80df038632146cb8e31255233dc7c793d700361bd2954cc351afe32143788e310df21bec06f8ec70386365c95493d70296009c8b783430e124ad49ab87070dea16548d3852322ad4aa60e186f91d8e1bec06f86f1190a38c476f92a90e0e16542cd919d1afe41ec37f81c90df94aa66bf8c3503861bec76f80cb07b61be406f8ec70536365c8bf90c125521114951926b1f421c242db8dbaa553009404d818b0df943068bf8c1f21822f2c71e4ec787b61be476380df0df53b1e0e18d971d8e4aa47cf8e3ca5530d0c38492a90e1e1be4012924320ad3b1e61a8d7f25521c3c76386f90386365c7658ddf004a006c38386f51f1e46747d08f8724ba47343844ddf83863b7c6ef8e3d03021bf2954c6f92552037c37d52a987b23b1c37c81c31b2e363438380cb05324aa495986fb202a369c7c586f51f7648fc7e88ecb06864ebc7cf523f83863b1c76f8d351b2e144c28a8639247e18dc64f9179192649a465186af2142054465993db0dfd3b1e37c8ec725da36cc6808ddca5db1be46428d9725da4ed46c54db38df23b1c6ee8c351b2e1be46428ec71b1a1c1c6d9847d247614546df8e0f03863b7c1ed85090a261bec80a8da7227e01947c586f51be2478c1a182bd197245046c38f0307461c4c5e28bd51f1a35dc0ce9031232e31448b34df1986a35fc0e18f8f00ca0f6c8d78df10e1231a46638e151ba2469c7c1916f0c1a4eac37f4e1587b6070c70a8dc524e640c26d9cd7f186a1be46428ec70386365c6d9802500361c1c37a93b51f1e0f6491c8fa11ba249dc37d8ddd00b2019470a8dc5012202348dd903b0e12415c81852399a0237726d9c6f91d8e36cc6808ddc9b6736cc37c8c851d8e365c7ea8dad25da377c0e180cb1dbe0a6404d818b0df936ce61a8d970df232147638fd51b5a4bb46ae8ddf184a1bf46cb86f906420f640e180f11d7a36cc3748713019648e26d9cc350df239fc0e18c851b2e032c76f8db31a6a1c4c7188c0d183e49ac72952ed8e1e1bc47204fd18df6037c7e851b5a36a1bfa76fc3db019632da8c7d0510df9369e37d805f1bb93fee0658cb6a5bf35fc61a8d0118d24b7c7e653799b020a649bc83db06ae063404f8c69056e37c417e82d1258136fe14c8dbea39b159c82b4ef98df606ec77c538b87ae46ba903c123022e4b849039344a3af35fc4534c359afe1bda786cef513494e66012908fa11e30227cfcd5d1a1e2f2c75e4bbb8e0212f46894be597ca2eea946c1c9196d30268608c0925194aae5269324999b14ec66652a59b020d4c7e94d539aa61c026c5cd8b0e0d3aa63048d0899f71bec06f8e3ca4db3f94642851e9e1f3c3c9368700a15b07041ed8db09e1f35fc37d8f0f0382387a787d0850df61e7c93681bf216942166bf86f70b6e421478786f49d2b1c040df81611d293c3e93687010df606fc891526d9afe1bdc2db86fb0c861e7c93690851e1e42b2936c6fb24da037c67d526d8cee2d846bf86f7136a1bf43378c850c0e16dc37d86430c8a1e7c06f8e1f17e6071c37f89db1d8a49b46808ea90dea38b426a8fe51b3e130c25d92a50e8a4fcc383856720853aa637d81c70dee16dc7fa87131bd23b145b980df225a41bc4908a1310ea229c4cd801b1d52367c9d4813d026205047f2863f126e254426a8b051c5a1c1c7cb92ab03fa3e7a754cea91f6549b66bf86f70b6e1bec3cf8fd9244a135437a8fe500be367c9528745250d33ee3cf8643215a1bec6bf8e1f03761bfc67d86fc9c3f448c67a92250de942b637d8d7f27e21bdc2db90850dea42b437f8e1f18d634047d98f8b114e44dc803936d13b6181c4cd8eef24da4e640e381bf24ae3c345b98c35230e3b1450991d727161c4c7648951239a3fec26993d928121bf44da8e7b124224e497d891323fe37d44948cef128a25047ab91c713564c644d38dfd1346)) (q (ReplayFast.packedGroup 6 0x30d2821d043186949de93b8c349aff35fc70f4d539aa630d28e9d1d318693e567ca8c34a663475c9984f8f9f1e30d291ed23d1869386670c8c34a2af35fc8ab8c34a53b4a7461a51e1a3c230d2a05cd7f28154e1e6bf9386a22b475c88a539b9afe4e6a8a7d14f186932968eb8ca49cd339a461a4eeda3ae3bb26c4cd7f1b11478e8f18c34a807500c61a4e2f9c5e30d2912cd7f244930be8eb8c2ea81b503461a522da45a30d27becf7d1869469e8d38c349eb335fc7ac4df79afe37da986cc3523ae4c32913cc3523ae489a98bd1d7262d4d0661a91d726815006a008c34a23330d48eb91189a33346461a522fa45e30d299fd1d7267d34de8eb8d36a6db475c9b64d39a3ae34e29a6d1d72699461e8c38c349b4b369461a52d3a5a630d28b9d1d722e533f66bf8cfca4d749ac61a4d939b2630d266ecd7f19b93bfe77f8c349b97372c61a506ba0d630d289ecd7f227942de6bf90b6a32b35fc8ca5137a26e30d285ecd7f217942a68548c34a0f735fc83d50dfa1be30d2623cc47186943868708c349b87475c6e14df9a3ae37e279dd1d71e753d9e8eb8f6699a7475c6694df3a3ae37ca762cec518693c1e7838c349dfb3bf461a4f0b9e1630d2738ce71186938b66bf8e2c9c2f385c61a5079881a30d27e0c5b318693f666bf8fd89a17342c61a4da39b4630d27e6cd7f1f992ee620b8c34991b16d461a50838b6230d26dac5b7186931f62098c349a37104461a4c3788da30d28bec4691869319e2358c34a0ef11fc61a4d4588f630d29ebc47d1869429e22b8c34a183114c61a50c7889630d2960c45f186937262338c34a78b118461a50f988aa30d29b4c44f186939566bf8e549f4735fc7d14fa19afe3e825f0cbe10df549be61a8d7f0e2231849374e218dfa38848f686fa9c4338849b490f9278a1bfc38886ef02c2434c6e481bf0df543e61ee81611b6206fc37d4fff986a475c4ed86ff226e401c9b692fb122624a44a391c7134e37ec7a3931d1a5626ac6fe8f491e6e1c4c7ff90f8a78b0f7437e81b701964a32710ce210df943ce61a89db1eca4c3c99d8a5f1dde37d47ab8ffd0dfe1c449dd932526523cf48db8951192243ca710cc351c420a6406583dd26d21c449e281cf1ef61c4c91686e10e121bec0df80df23462f746f192c11b0e019486353c582c24f140df86fa9c430f749b4871102c2388437d81bf1b6138863778e30a6d33b1c1ec81c302c236c25e3cd7f1f412f2e5e58bc71a1d352e98c8d4b12a2473c6a04cfb8e0236c49f7c3dd27de1c3a6e4cc351d8e49dc38853f1986a35fc3838d0100be1bd420990431f9938c661a8e310e1e1bec37c93f108fa372425e8d530a3e4a540df8e7b196e33ec9b493609b931be46e48e2101264472710cc351afe4fc47108dc90df61be4860870923ee1bd421880df1c621c3c853847d1faa35749eb8dad19ee35149358e41223a41dc72a8c6722fa30dc83d84490dfe101c68d8cf2a2fb30d49f88fd308621bec23e8cc722fa31f4634871308920b34203909f0e0d43066bf8c351c624fc47108dc90df21bec06f847d21823f549eb8db5210636b467b86ff2356323470f926b22fa2ee2841cd7f0df21bec06f8d5d1b6a387c84150c1812644726dacd7f0df21bec06f8e3d1c3e3e7c38850a79afe30d437c86fb01be11f422285a10b32167c3838025243e0c8c18f93d719ee3e8472a907b214e1bfc6798db51ae61c242db871121823e7c7e04dc9986a35fc9f88e210df21bec06f8e310e1e11f40dd86ff0dfa372422285a10b32167c383907922fe4fb47254dc9986a1bec0df81bb0dfe34649f8847d1fce39ec718870f0dfa071c3888e210df237246d68e41274642148ba87091b422c1460b4da18e261be406f86f500be006c6d080371a1e357490c933326aa3a14658921522224f7a60bd1d7186a1be4718870f08fa1bec0e3871127e237246d68e41210a06fc50981bb13b626d44cd895112421bf483792ef1a5626ac6fe8f491e6e3bbc6fa8f570dfe44dc803936d122624a44a391c7134e37ec7a3931d14be3fe45b98b611a323b2480187131bd2388406f8431182e466c20387071792423c5a389412211305e61a8d7f0df238c4387847d0df6071c38893f11b9236b472090850e12191432181bf1fce06ec37f93a31fa639ec37e8e2101be11243a18c7d1c0238e483d919519ba30dc60b935519ee1a8c867814f211a35a49918c0f209e38fc9c34dc9986a35fc37d81bf03761bfc68c871327e211f47f384f11b92313c718870f038e1c4471086f901be3f54971921f1da6025404b87070dea10c42248c7b1ba216c42da91f9205e38fc61284c30be61ab476686411f26362492a4c7b986a35fc21884491fce3724627939b1c5a3e84a06845308aa103c8ca902f18f6497c38b4bb99a861c4a718cc350df61be49f8847d1c621c445dc80df1d8e071c6ee8e211c7a3f9c7438713231e0f2c966911f01263f525dccc351c621c4437d93f108fa12f46a983d70a3e070473d9295196d38c661a93f11c421bec37c847d1c62340421886f5003603945dc8ed31a1e49e47d987071b5a0c845e586ff223e322c6ee8ba11a323f9c37e87131cf646a496b4e31986a4fc437c847d0dfa4b0c37f8ba1186a1bec37c847d27e21bf496186ff053238c4049808b223a06fc7f391a91bce041c1bb4e31986a) (ReplayFast.packedGroup 6 0x36840dd86ff038e1c4490087130d1e13cc7108d670dde398c6ad8d8d00361bd40128707233618b47488d7918ce30dc9e292571fc2312c70d8529192e3aba900d0b107a2480437e50b19ab612f44a88d8d003600946d081c70e221bbc0dd80df1c4242c40838b4712122484261931719de42141b48b631d4a0d4c37e4ea59ace1bfc5828fe71a8a48ec5328a1313b644dc718887527a21c1c5b982991d4a4e844cd934923321bf2677ce211ace36840dd86ff038e1c443779317160a3f9c6a28d8d004a299450989db1ab612f44a890b119de3ce489b900726da041c48492fb128a3cfc4d68f5f1eae2484489892912824c644d48f531e923cdc7fe8e3110ea130c9e88b4700361c1c5b983d106d61c4c5b1868f274248b4752899b26921bf48ac934d223e43644da8cc51ffd4d26032808521b2216c8b94ea5a47638c414c8bdd0df942167108da1038e1c443778d67262e3f9c91d81bb1b1a006c37a9085020e36b414c8d871d4a409c9a493eca04f1bfc3888713204e1a3c9a9940d23a632443008ba71a7a41329f6cda1038e1c446c6801b0dea42147108d670dde4c5c7f3923b0532361c190831d1ab612f46cf801701be4fb416f91c50572483c120823f029e408c970812927c14c5e7108a131b4206ec4ed90b1038e1c443778e3110ea356c25e89511b1a041c48486ff226e248498b8f47263a33bc803936d25f6251479f89ad122624a44a0931913523d4c7a48f37271200945328f391ebe3d5c7fe8b4700361bd484283211b5a1c1c5b98d670a0a39ec27991a9174238ac3898ec923821bf44da81691bd23c14896899b218a4b4c5448ceb13462a4c6a3933f1ed635047b28ef5261e2c147748a5b26564bfa6adcd8d00361bd46d081c70e221bbc0dd86ff01be388414c8d67252a4eb46ad8ff31bae39ec8d491750e260ddc75291c11b5a04248428d0918160cec61191c527da18241748e3f241e18e41209151029d36366d081c70e221bbc0dd86ff1c420a646b38d8d22821c245f793051fe646a41bb4befa28236840e387110dde38c406f829917de421437a8de500be02747d981850df92fbe6cf80df1fa945066d081c70e221bbc0dd86ff1c4245046cf8e211b42071c38881bb0dfe1bbc8a080df1bca2fbc7ea51419c620a646b392951fe6375c04c8e7b235245d4389806522812fbe1908d8d1b42071c38886ef03761bfc06f8e211ace12f45f7923b25063f9c73191a90e261bf48e080f526aa03dc60c934b18452fbe6c68cb91b42071c38886ef1c6206ec37f8e210532359c04d809902e601640328bef1fce398c73d91a90e261bf478891c101ea432c15a931318f12fbe03280590e220a649f685051b0e1c4c5f7868f18d20b446cd8e8d234618b46bc4d8d9b4206ec37f9137038e1c443778e3113b62dcc7108a1301be0a646b383d117424eb45a3923b1a8a41dc6cf84bd097635ec04c8b0512a23f546c6903f00b201944cd90b116c643649d0934d0df9368606f8e211b42305c5de940f259a4d846cf8fd5210a448c37a52cd977a1c24a0792cd247635fa966d40f0dde38c45de8c171b420a646bd809b0dea42141bb81890df9503e60b8e2105321c441eb940f259a367c9f480991d1601948e5907f186a45bc9e583769d17388438883d727d2503c60b8e8b249a1bf29f4d3e91c614b36a07871107ae2ef43848c171c420a649668f9f1f923e9461a8e309f9312f414c83771d4a1bc47e44f9f8e22305c6d080df1f3d4b36a07871107ae305c6d080df05324b345e58f9f01be3e940a58dc523c246ac9354bcb87ae305c6d0829906ee2f2c88f540f8e220f5c60b8da101be38846b3923b27d2387c6ad907d259a503c6f24bbd977a4e2c3884bbd982e368406f8e211ace1bbc5de923b20fa4a0c7f38e1f1d0e3adc3898bcd1faa0f44861911f0dfe46a497a4bbd8dde38c460b8da101be388414c8d67013602645de806522821c4c7438d131776367c6108fd4982f037c14c8c17179e491c389911b235e1bbc718911d227e01948a0511ba48e1c4c5e78c172236037c00d86f5233a0094383919b1b420a643848c7d1d36148c6238d83223a016403291b11d0a38fc17e8dd11b263f348b784ad1876329c0a891e7179a4214966911ea48f446c06f801b0dea491c6b992b30e2242147eb52b39ae6491c3748e211ace36847438bbb1fce2f3c60b911b01be006c37a80250e0e3e2c14c92b31fae0c741909085259a38446588d77179a3be494e815122de469a6b9d2470dd238846b38da11d0e2eec6898bcf2236037c8d78c211fad491e6d08bcf0532041c1bb81870df92f3e60b911b01be006c37a80250e0e008400b8da11c420a649ad83d707a24d8471887110e2612f48f18c211d6e3f5c5e7924722b61cc40188d731b6e48447e192531c1649226b9cbcd1ae64c0c6584c1781be02346f1511b853204247108da11b3e4d841bb8d6723ce1bc47f991a91b0a446a9b0cd6726b60f449b08ff29b43037c71e4e0ba4a631a416982d70e2938467088e0b22de37446c94c358de230d29f4c6f1186941fe388907f27d20adc7055085864a478c3834e4b9c3239529f6d23b2281308606f8d9f1d6e2f3488f90c318424c0e98193669ca3367c6cb8d5a9aef35dc72887109c3f1c0425e8d5a986b1c049ad86e90e263dcc37e4ce79a361bd28ebd1d719ce))) (q (q (ReplayFast.packedGroup 6 0x379470487072336006c2b385232452455a765cda1038e037c8ce870f1d960d0c19f8339247a1c2472a8bc71f821bf473f92731b3e130c25d901b209238243838567208549ce6d0870f0de2071c939918f0e0e488c75e4ecb838e037c8ce8ecb1b8a37445e38c7d24b61c22765c1c701be46749128709057a36840e380df233a4894384870f0de20e8c37e8ecb1c5a2f1c7858d1b1c3205346cf8c2724da2fcc76e8ea71cf6407c37f80650e263ee47bf8cc706ba416c77e92370c8a440c3834ecb9b421c3c37881c70746037c8ce92250e123b2c3598c8d21aa367c82f8ea71d761c4a86acd771b42071c06f919d0e1e1bc47c7904920f6331c7dc837b203e4bdc86a504997e61bfa750c1c71d421be2753cda10e1e1b9c37c926d1d0e3a82698c6f51a623a9c6d0926d0d1e18cc31686f920922f1c85b93ff1ce934c637a926d1d4e34c48898f2f1a4a0f8c6d0870f0976130c319932f0df2037c8248bc71caa42dc70b86532326333437e859501f6406c3834ea797e61bfa698d26d097a2544698936d226e3a9c69b8ce91a563ce47648713244a36845b08d9f1c6221d425d84c30c6618b437c892128122cfc5a380df209224a499f8bc71caa251c8e394191bd22c143599277216e431c86089ad13522dcc5098c6d1ea6400c37e89b5149e3d44693912d194a37ec4cd8f571dea4d647a689a319ca4c7479b92272712297c52c930f1ff24cec8ed8d0318972a2c6048e9e9bab1bfc34784f31b421c3c376940d1af23c1c77e8c3d1baa32a46258def21574d4c82252c19bde01640b5817f01be1be2783d40d216232ba6f7c6fd0dfe1a3c2798da10e1e1bb437c80df1bde0f34a068efd17c237526f7c6f901be37bc37f84f31b421c3c3768e311e0e49b49608d9f22d21bd402f90ab0036485c78d8f84a2d313cc6d0870f0dda49b425e86f922d21a3c8698d79209242da783c6f901be37bc37f868f09e6368438786ed24763c1c6c687091b0e0b541668e8518d2331477e90cd1a2937be37f868f09e6368438786451dfa433475086f8a5833f9c8398ffa9c27384c99252cf837e0f5465b4e838e22181c762506d9fe6147c7638f870e21359e6b3906ca50b409414d91f8a42b038490a4d5b9ab61bf2906ccb90de2094490692851cc200c47414d5b8df2356c9675241897a4902835d23b0e124a2c532805900ca4364582933b26d64c946de8c69149a2fac8294d5b9ab6016403286f90de2037c0e393d720ee48ec0b481670dfe41ac96085050a023a1c2778cf920721c4c6f7904124ba378494487070e1249346e885f30ace415c2cd93f09bdf37bc38491e318fa3c1c383864518664b926f7cd091b0e1abc6df506b82ce1bfc6ad805900ca1be437893d7247641ac352868f1b1a1c4c1e68e851bde361c9268d6fa3c635ba835cd771d8e284c0b389db12421be483792ef1ab601949eb887520d64db44898929128e4bf489693411a9a26b44cd89a71ea63d2479b8f391ebe3d5c37f913719d64cfc6a589a31eaa3d1c98e8a5f1ff205a402c92010de2037c0e38b61247641049ba8707228a37443ba92b7234d45160e3937515221c24532870716ea44dc9eb88752682016403290d900be3b1c5098b0520ee351491d92891b7226d49759273228a12f425d895122e54b060b386ff02d2356c02c80651a021be490086f101be071c9eb923b219a4b049e28e0f20821c1c7e785f322063bf4619928921a9410637c8295004a488c8ef809b1d7a0adc0c28db91c0a0dfc8204fcf9c1e059c37f90cd21f243049e292c11f163f3c7638a1313b6248437c906f25de356c03293d710ea41ac9b689131252251c97e912d268235344d6899b134e3d4c7a48f37226e33ac99f8d4b13463d547a3931d27123ce47af8f5714be3fe468192010de22d8491d8707281630c415e82b70e1247349264c3196ea016403290d91d8e284c58290771a8a48ec4da8f6b1eca4c3c52d933b15164a249758e9f18624f443318d9ca5134a246f08c689c1f059c37f90cd21f24da49e292c11f163f3c6ad805900ca48043788ec727ae41dc91d8e0f0c86191477e8c3325be3c5c1e692e524fa37bc3838e3f258e17cc9e890429e2f1bfc37c86f10e2645ac78b864f22d23b9c7e94e0f8df2037c76393d72476363478386bf0e1212a415e91691fe6363c6cf87071c1e2fea6c6d2c71b7d356e37c81c72239376e15c8ddb19b950667798d4a9cef006c73b4c759ec2400a7dccfb90df53a8e9788f449d572ff47ea51c380b201b493a4c9599d64cfa9d9d3b3192a3d0a6a7cd4f27652f669ca8bd92385359e9a283b322e930ce6e882b725be30ca814cd1b205212c272ec6f50036397484092191d0940a68418c8d0e1e352481485952325484e90986fa9d771bec9a282cd05aa31a475d4c3fa47630fa6a4cd1b21793f565ee8ed89dcf368438786f11d8e3b9c38984f31fe6367c7ea4ee79b421c3c3788e311faa41f437e85f325621c1c92682951bdd3f566d6870f01be4ac47ea50b18e22420c858520399be29949014f4595024c7c7a28b091a5e349c8018ee7265a37a46a452019b421bea858c6951d1136866d086f8a3fb182471884bd1a12478c38391fd1b293ef602c8fbd013d36866d081c703761c4437f86ef2162480438984f30d1e359c7558ea318ea5064a0686651dfa39349a98e029acf) (ReplayFast.packedGroup 6 0x2a4c78c86391fa6254464e8d2b28124c6c4d5933f128a37f44958f3f1e92269c79b8dfb1e8e4c749c48a891a8e24847b04be39b2a300453d8bfd17ee35dc5828e5716e61c446e5900726da4e1c3808a131b3e0c045f1870f16c23a4437688750df2248437e89b50df6266c8378d3f225a3bbc489934119d63a0c494933f0e122a4c4a3905f04aa4bf46a6860914ca26ac4d389511de637f46fd935925d63d447a68cdb07123d5c7fe86ff13b639aa5f1c7011b421bea6cac6fb0dfa1be438091891b2a361483e8d9f1a2636843878e570e222f8c5ed8d5b02c6057c8c186ff0376059c76c8e37014e02b45fc8715207a0bec383825127521c228c1c7012312344c6d0870f0e222f8c5ed8dd70e263a1473c918320bb0a6c14a905d2549460e5f18bdb1d0a037c8c48e311af6460c6c386f51ba21c2463e91991d063404829c4d51f9936566e5900726da1c048c48e3110ea44b46758d3719d236843878e5716e61c445098d9f1e5a266c4da86f912423bbc06f906f268224a499f894725fa35344d589a71bfa37ec7a88f4d1eae3cdca0d86ff13b63d1c98e8a5f1ff239ac917860727524ff433793bf0e0e48ec71f8d949cd7284c7a3931d271250644d18f6b1eca4c3c99d8a8b168e1c046d08b610e1e4624582938717c62f6c3848a9326d6439415a8d4725d63a1473590531f1a4f0494086091d92254463a4e578e023b2c37d540792162424a038e569dc31bec37f816703923b847f7926717c93a463768e309f6b3ed43cf8e90a1ef43dc3cf9186a6ef420c87c8fcca1ef420c87b52db8dfe1c4493192570d1e503477e5359a00a4db448993411252251c9ac8d4d25b53bce7778ef31a9a269c7a98f512632268c7aa9376974b33dc85e4d5b9ab601cc37e4d5b8df2356c38786f11c6221d45d2900526da30bc38385f316c2299465a80171ca2321450986fb13361bf44da89211d96037c777906f01ee479469f871112264d046f2892925aa251c3848a9325fa35344d589a71bfa37ec7a88f4d1eae3cdc7fe91031c2e4f3c9368d011cf6374c0b386ff13b644dc64a907a9c2f1bec765923b1e5a026a83dca131e8e4c744da941913463dac7b2930f26764e2402f86f5168e3b2c5b986fd24da3e549408e7b09e213bc3898ec91c020d748018c6921ca41ec8db8a5514d63d0c6938b3f167a189470b871720f2395283dd26d09de13c4765926f0e2241ec5828f47263a4e245a3805f00b2019437a8f9521b2352483c895118d21c5c8728c551512180c9cf51479c6248ec6c6809aa2073b2c38886f11c6219146468f851a02017c88186f4a79f1c3c3788e311f093946728923b1ab61c3c3788e31002e30bc38385f30dfa03dc04d829b1fa636047008e7b20da4f3c6f24e518df61bf407b8d5b0e1e1bc4728801701be343a6adcda10df54e1e57c82d115ed412e6f4904b0e252e9642d807710b930be61787090df6368476591890e1e38c437c93fd24760a545d286fc985f30bc37d91899b423b2c8c4870e9fb33f646e89386985f30bc6cb8d5a985f30bc718914724764a2c15c8295056a44aa8a3d14716e62d1c6178a13229a2d843878e31003221d45d68bab17622ecc74e8bb50df2248437e89b51ab644b47688e6520de367c8028e0526824bbc936936d06461bec4cd8e7b1226304c7778dd31c0224a460593911e0a059c7438947272e1bfc4ed87131d9235344d591371bea0d748629003134e37f46758f571a4e37ec7a4933f1e8e3cdca0c931d14ba268c9c48ff91ed63d94987933b14aa4ff45498f4314d6299c10c821d24ea39ac63453fd8e223c3c9fe4cf38df2037c90f8d5d064633ca8a3cecb0df530be7188019176a2eb45d58bb3185e340437e8ed11f0930be37c8d5b1242284c8a68b611c62006443a8bad17562ec45d98e9d176a1bec4cd8eef0dfa26d48968ed123ca3994837900526824bbc9b689131252251c97e8d4d1356269c6fe8dfb1ea23d347ab8f3714ba3fe419186fd20de3b2c5b987111c6242945a38d9f052a3e1404d91c300ca48ec86c926d244a2c1473d8a931c02374c60981671d0e05a49c88f0506761bfc4ed87131d92431489b83a507520d748018d2718d230bc1169147199d356e37c8bb517622eb45d586fd1cca45fc06f86faa29b368437d512b803244ac8a6809aa12f425c37e4ecb838e36843878ecb1ab644ec37a4ecb838e1be4765913b0de93b2e0e38ecb233a367c75383cd0e25467676581c7233a3a9c1e68712a33b368438786f1038e037c8ce8f8f178e374437e923d1d9638c425e815120921c1c80d921f181232fc07b832322223a8460f8125025a06040c38db9244a4d9c5fd82ef1f7d41266d0870f01be071c8ce8f8f178e374491e84bd02a2412497b86fd1daa4e9c90f8c09042e307c6148db9244a3e6276acec71426368438786f1038e037c8ce8bc7136a1bf48378e3110ea44b4802936d25f612f44a88d2b1226248449489471e7e26b46fe9341263226a46fd8f4d1e6e3ce47a88f5714ca3ff425d84c31caa48f47658b61218e430476a899b223a3ea490989a326b201944ed8f6b263a3d9452c930f14de350c83d9043198e18c42b38fb9160a439c1e6871325d6193c94f4d439ba232345ba8d43160a436499292eaa47b36840e380df233a1c3c1a1833f067248f43848bc70dfa39fc9398d9f2036)) (q (ReplayFast.packedGroup 6 0x1944ed8dd51eca3b2497a930f20064cec9ee8c159d7e43146588d27182a4aaa9e7c9b50dfa37443888db50e1247ac3808e31251629943838ded12a244dc803936d2162396c43a8ceb1a6e33a46958f390df636845b08d5b14262a4c5828b73279e45bc1a0833b0e6235e45a394070d1e4cfc3898ec9125637a40eb81d303b2400c4a391c713b626b46fa8dfd1eae3d2479b8ffd221a390c6c790db1b0e096c9fd86f912424d5c1dc912101be449459e8eb71a4e04ac49c8d38a21b37a46ad8b0512a21c449d28f2d1336248412d8d8722420ee4986910ca79f47ac3808d5b0e2236d438486fb1bda4f3c9d28f2d25254f3e3808dd10e2236d4384928b0e0e36846ad8ded1c86436c949c6f91b0e094412d80df252547ae8f586fa9a6306fc3888da11f0e34c28f5c1bf0e224fbc93b8fa69bdb1be46d28e210e1e37b438893ef23d536966f68da50e121c443808d531ab612f49e790fd0df61bf437c8e6d1ba23cb430493c1277248ec5fd91f91af61c1c38986f526fe3c949c253b98e024ee46bb84bd1b4a1c2438886091cda4f3c9e090fd0df61be406f8ded1aa64bdc7968b051ba2284c4da899b0dfa41bc49092ef10ea44b4802936d122624a44a392fd135637f49a08d4d134e37ec7a68f371dde3d447ab8da116c22dcc7f28e7b27b22d1c31f8cab0d92314c3898ec9188247e4801888f19d64cfc72b931d14be3fe46738e670dfe276c2698d4b13463dac7b2930f265630243838c111e36027400d90290de9304637d86f901be3eca673cd0100be339c72a4e6d9cda1c0287ec7011cda1c049dc8e1f21fa1bec61b93cf0e0212f46d287090e221a9c82f8c10a1fb374437d8dbf0e0236842568d791aee12f49e78da50e12417c2538ff31cf6387c91d8d5323f20bfc38990fd279a1b1474386fd037645947618fd50e0e04dc09c8e98982335dc6088701097a3fcc73d8e1f247647d425884d30dfe06ec7618e870e2636fc8fc53cf8e021c3c6d086fa9bdb1bec6f6870f1b421c0471086f89cb744b437e4ded8df2367c38881610e022f8c0a1813b028205140b1815f0c1237b47228e5b1b421bea72dc7011cda37446d287090e2218249e08f9d1cb6420c7be8d530df61bf49e78edd17d201648659147011a009495891f90e0e1c4c96190d71ba9451e68087011ab61c449f5914719c23f9472a8c691cf6331c8544e339f3a1c2400d8e3300be432c04e53cf8dfa1bec6e88f9d0e12346c37a801b1c66017c86593ce9c8b3cb46df4e01a31238c27bfc6fd0e021c3c3788f7f1b3e3f9473d86fb279e399c08186ff1c02374c940816b1c8a1c4a72bcf471e9e27747b5941913452f8e5f18e5718061c4437d8d6f0dfa1c3c3a287011d221be4908d21101be4bca908c09124994bce8ff8dbc9adf1c045f186fb0e1e300c3888e911cae1bf437c80df1ade48ec9fe92f30e0e484476e9275027e04f474c8f7ea4234bcc38387011cae2f8c3878c030e222d1c37d8a1317e6276c49086fd0df241bc9778e9110ea1bfc8968d3b122624a44a391c7226e33ac99f94191352266c4d18f551e8e4c744da8f6b1eca4c3c97e89ad1ea63d2479b8eef1bea3d5c52f8ff91ade48ec9fe8d9f25021c4c3768fe51cf62d845b98ec92006484438480df010631a41ae8e01020a4f547ef8e7f17d6308a979c7011cae2f8c3878c030e222d1c37d8a1317e6276c49086fd0df241bc9778e9110ea1bfc8968d3b122624a44a391c7226e33ac99f94191352266c4d18f551e8e4c744da8f6b1eca4c3c97e89ad1ea63d2479b8eef1bea3d5c52f8ff91ade48ec9fe8d9f25021c4c3768fe51cf62d845b98ec9200648449c4933b15162a4c6a3870902be058c06f8d5b1bd2030489092f31a02020c634805900ca440c663835d05aa3c446ed8efd1cf23e2c98a8d771ace2c149a993c11ec212a44a852f3924226d437e899b1dba3ecc8ac8f85028204c40c28f7f12a224dc6e682b91a823e6c77a8c0f1dd243147b492f31a4d484638486f901be1bf404680890206042476e915923fe380409f835d06b632b46f49211218a32c46938b0523b535be38086f90dfa2f8c37d870f18061c447488e571af61bd49fb8d6f0e021be472b8be30e1e300c3888e910df61bf49fb810917ba284c5f989db124241bc97788750dfe44b469d89131252251c97e91c7135a44dc675933f283226a47a98f491e6e266c4d18f551e8e4c749c489b51ed63d94987933b15163bbc6fa8f5714be3fe452d815f02c6037c5a386ed16e62d846ad8d9f187e477c38393a91526351c8808edd013e3ecc8ac8ead027e050409880711f1633149088951126e44848628d411dea3ba47b492f11e86349c8018ec9265a495c772936919be2c148258f6ca20301947428d86a7ef02649fb809aa3bf3a445ee802523be01948804c3f8dfe1c0438886ed1d221c4c94084f3187e361c38385f3204d300e3808ecb0df5365638786e709e641b25f1c7011b421bea72bc7011cae368437d4e579cae1c045f18f2d1b2a300c3888d9f0e1e1bb48368d850df6372c3898e871bae1bf437f81bb19aa506a6e5cdcb200e4db472b87110e021c3c74888751b3e1bb45f18f2d1b2a0e2437f86fd225a33ac69b8ce916c22dcc6eb8ec9200626d44ed82950e0e266c5fb8bfd268a38fc6df86430536300453d8b05270e284c5a393630be6) (ReplayFast.packedGroup 6 0x1bf4896906f26b24c74675933f26824c644d18f6b1ec64c3c99d89db2636350477a8ee91ed24bc4543922f152634ac4898929128e471c4d689a91ea637ec7a68f3727122a2c6a38b6116e64b9c76490031ab6057c3848cb924ee37a45a38b051c8a3d8488a912125f23cc49f551b3a45e2a4c6f686f902c2284c4a89137200e4db44908d3f1a56367c37d87011b421c3c37e906f122624a44a391c7135a44b443a9341263226a47a989b51bf63d3479b899b26b24c749c48ceb267e268c7b58f63261e4cec5458d4714b63ce47a88f5714be3fe4384927716c22dcc9738ec920064a0473d8de901be2d1c84a81bb17be136473391b3281a01948b18b0521ca439c6938cd120e2444c8eb52819426254489b900726da34fc69587110e02368438786fd20de244c4948947238e26b4896887526824c644d48f53136a37ec7a68f371e723d447ab8ceb267e37a45a3906d24da3cb491d8b0513362f746bd93a526b2268c12a905f1f1a4c747b5870714ca4e247b18ffd261e4cec52d8a8b1912351c997931b22263bb466989db264e074c7338cd100ca43948b152e79b3e1be40b087110df61c046d0870f0dfa49dc5f18777245e1c2465c90b10d1e434c97384f325020eac1d883a7281a4d4c6e88f2d1c5e48ec61b8c672822344485c909f254e35ec038810304a21c1c37a8e61249a17cc68a822f0c7232bc7f88e1b21ba02b483152778df248bc3848e4d0df642c46f687110e261a3c8698d79191a180c93b8d191b3e05843808da11a3e13cc940916d208a474c37e923b186e319c9e28caf098e2f7c9d284ed04aa31346218e269a33346493b87110e261a3c6bc860321a6323437d8ded0df2037c91787091c9a42c485a8da11a3e13cc8b6904523a632bc77e84c7037613b40938eb69a331c4438990d3191a1a3c6bc86f90df642c47188d191d2a4fbc0df81611f1238846828d3523c21bd48b68ba4a4ef1c4438990d3191a1a3c6bc86f90df642c497392771c62346474a93ef037e3e247108d051a6a478437a90bf17494b9e6cf81611bad49de38887130d1e35e430190d3191a1bec72690b1216a3684279870f217e474c6578efd037649dc97350b58e0206fc85a51eb8df647ac3808da121623304631922b1b1e44ca660d1eb1b7e1c446da8709191a37448588ded195e3bf497391f9198247dc37a52e79c9a1bec3808da10e1e37b438887130d1e4b9c2798d7926a61be4855916f01be131c0a8908b09d933063888db50e1237b48fb87111b6a1c2412d8251216232346578cc11bda47ac38086fb1b42391c6c086f901be3adc37e8f3b0e26375409181171da24f3a79dd1eb142644dc803936d21621c446468e5b0e0238c443a8ceb1a6e33a465791251e7624ac4a391c7124250644d4928b05d61be46f68db50e121bec06f8eb7136a37ec4a886fd20de329477a89a51ed63d3c98e825514ca34ac4d68f391ea63d447ab8f4d1e6e3ff46d087071c522bdc12d82511dfa391c6c08dbf1c9a2d846ad8b0516e64774038807b241a3b2480192c113b64c4437e86f901be2d1c384933b19124cac9c1909722b630547c58ccb22ba3f1a9c1c3ad03ae2cf49c1515b8dfa344473080f90062456a960c1a70346048c730520d8dfa1bec06f82550e0e1c046d0870f1ab61c4434784f3241a4b028eed137200e4db443a8ceb1a6e33a48928f3b1256251c8e38921283226a44da8dfb12a21be437e906f194a3bd44d28f6b1e9e4c7438480df1d6e33046d08b6116e61c448ee93cf13b63d949878f411baa4ec27a0d33b12a244dc803936d19d634dc6748d2b224a3cec4958947238e26b479c8921283226a47a98f511eae26d46fd8f4d1e6e3ff437c86fd20de037c5a38a930e122c149958c891e82332c1a08cb31c320fac8974f418dfa1be473f8f411829322664493baa25f44dc803936d19d634dc6748d2b1e7624ac4a391c7135a50644d48f531bf63d3479b93891e723d447ab8ffd160a360c2948541149e29645378a8b1a8e295499293bb14d64c6c54392f91336370a9e7c1a7034638e2945cdd10e2236d438491eb0e0238c49458a651bda254489b900726da396c43a8ceb1a6e33a46958f390df6368450986fd136a4f3c89793a51e5a266c80686f9124238fc5ee89ab0dea41bc49493411bfa4cfc9ac8947238e4c647a8931d134e268c7ab8dfb1ed63d347b18f37261e3ff468a906b27f2415268ac7070e1e17cc63685951f7541563888db50e124e945a386f901be3cb480686f51b0e2f7412d8dd1251629948358e8500ca027c82a8d150312481a835c6f91b422d843888db51ba22dcc38992eb22d237548358e66a25f36fc9e78dd10e2236d438491eb0e024a2c53287070df6368438790b1225e361c5a3825b0be6363c9158bb726d226d437e87011c6221d43888e5b1b6a1c2489b8ded12a21be449091f722ca41bc9a091251ed64c646fc8f0c976f38c46d08d5b176e2ebc5e18e0b2175459650989b5226e401c9b687111cb61c04718887519d634dc67489211252251c8e38ded12a21bf437c906f26824c644d48dfb1e9e4c7469589ad1e7237f47a88f571e9a3cdc7fe86fb1b4245946c0909701be36d4384825b22ea1c3c6ad92070e261a3c2798dd5241b35e4866916f2419481e3888db50e121be406f8eb71b422d846ad8b051ba22dcc6f48e85240e)))) (q (q (q (ReplayFast.packedGroup 6 0x48bc5498e4d168e44dc5b9871123d630dc0dd89db1eca4c3c99d8a8b1a8e40ac76490032656322462b8e5f193232cc62190de9933397c49086f912a2332c64c8d83233615146878d5d149e39fc6588a55264a26cc99b8a6b1b863aca815d0b10df64b9c85a8da11b1e1be406f870f25ee1c44347902b25b635e4263932e9b9337b44a89137200e4db44908d3f1a56244c4948947238e26b4a0c89a91ea626947aa8f4d14263cdc7a7931d27123ce47a88f4b1ff2391c97386fb0df2037c85a8da10e1e4bdc5b09277245e2a4c38490b116e61c4479693a5136a35ec71f82551ec63ba468a8707261e438499d8a5b1b92142c9408f8d0c72400c764868f21a6386c7838c37278a131c86e8c4309d937269178a931516351c384825514ca1c1c38886fb25ce42d46d08e3f1a2a1bf489682510df235ec4da8ded01be1c3c97b8b6110ea49dc6f48921168e42c44a88b7324da130c25d8e69191a32bc8928dc922de0d0419d823b1af229ec347930d1d92400c6688c15266e475a6e4c6fb0df235ec8588711191a32bc89290e1216e372467b92e7216a49b49178a931516351c37e912d136a340c6d08b611ab61c246f68cb910ea49dc6f480df12422d1c89b895116e638644ed8f6925e24c9c5438f6f029e3d146bc868f1d92400c6448d27202e2cf46e18c05264624e27a2d2f10dfa18b43538b3f187a43346938f45023604ac80191211d823b4476481d9075638e2734ce691c5942de38890b71f4138660dd8cbb1c3242dc7854e479bda254489b900726da248469f8d2b122624a44a391c7135a3ce4a0c89a91ea63d447aa8f4d1e964b9c37d86f901be42d46d0870f25ee2d8493b8de9245e2a4c3848b4721622dcc38884f31d921bf44da90031ed64c2466d8ff91c8e140464284ff1336284c7b1931d261e4cec72a8b05274a4cac71f825520be3e3483490811a2a1c1c53290e119124cbc98d8eed13b6135c0dd8e4a9cab2c140608ded1242506437d92e7216a26d4984931d12a2266c7b1930f267644dc803936d1a7e34ac4a391c7135a3ce44d48f531ea23d347a58cdb1ff236845b08b7309e63b2480186fd1cf6356c37c922f0e1232e493b8de901be2a4c5a3932b18121c1c5328c8921023afc66583411e3e135c0dd8e671c32340472a4f1f92a244dc803936d1a7e34ac4a391c7135a50644d48f531e9a4c2466d931d27123d8c987933b1516351c52f8f391ea23d2c7fc89db26523d846938a7d1e3e29ea75fc6fd0df23afc73f93511825420697386fb0df2037c91787090dea006c840805f1a1e4ccc73f4e478df64b9c85a86fd225a36845b08b7309e63b2480189b509e213bc6f686f901be1c3c97b8d5b245e1c2465c887524ee37a44908a93168e42c489b89510e2236fc723922b1c922fec91d80c101964a5450984c3263a2c1474491751af24d4c8b7862d167e349c6c486f5003638d4840805f1a1e276c99980f5226a4cc26c4cc8d195e4e2468190e1216e362467b8cbb13b63d94987933b14b64cac62551758e22323477e8b052712340c0658a13018248ec37d92e7216a39ec37c9175212e1bf48968da116c22dcc2798ec9200626d427884ef1ab648bc3848ded197221d493b8de901be24845a390b109b2276c7b2930f2676296c9958a8b1812299460a83411ac2397474282ed21c2080c7ec4d618e120d045498d4709a624e426c89db1aee32346578dd1247637a489b89511ac23efc17a93350dea449487090b71ece362467b8f691d3e053c6688bd322413a2637d92e7216a1be473d86fd1bda037c6d0870f25ee49dc72490971b7e13cc91787091d124d947e5939b22de1bd472e921525d2006c840805f1f7e4ccc8884bfb8df642d473d9277259e284c98e92e70df637b437c80df216a368438792f724ee39ec9678a130dfa392484b8b6116e613cc7649003136a37a4490922f15261c247268b47226e25445828bfb09b2134c4ed89391eca4c3c99d932b18121c1c5328c89182a332c9328cb297f72c1485892e70df637b437c80df216a368438792f7245636fc6bd86f521c2356c93b8de9124248bc54987091c9a2d1c89b89511d124d4c6e891eb17f606ec3838a6513b63d94987933b277632cc98d926593363bb27fecdd1213d4c264a88f471e9e276c7b59095261226927fccff91ffa499452e52e79bda1be40b087010df648bc3848a93124249dc6cf8da116c22dcc9738ec920064a0473d8a1312a244dc803936d1a7e34ac37e906f122624a44a391c7135a44b443a9341263226a47a989b51bf63d3479b8f391ea23d5c675933f1ab62f8c0af8cb91bd22d1c4cd935913464c747b58a5f1ec63fe49878b051c8a4cac9b78d27167e2cf41d4834b212e32c466591b320e14dbe37e8de926de4dac060807127d6027c081938118d146ce6f686f902c21c048d989db245e2a4c5098951226e401c9b689211a7e34ac37d8da10dfa41bc4898929128e471c4d6912d10ea4d0498c89a91ea626d46fd8f4d1e6e266c9ac931d271233ac99f89a31ed63d8c987933b1516351c5b08b7325ce3b248018d5b02be1c2465c92771bd22d1c97c801b00be3e140389121160a3d8297ccc8f263637b437c81612366276c4cd89210dfa41bc89689b5142621d489b89512226370c6f686f902c2284c89b900726da248469f86fb0e0236844da895110ea) (ReplayFast.packedGroup 6 0x1bfc34a94169d8b48943808ecb0df5489691281610df1489637d92251d8e42b2912d2251d8948b638881cf1ef648b43894ec59d8a1bfc37d81bf1e123b1437f81c90df606fc6308c651b4635dc9168f750e2535de37d86ff02ce35dc761812f28353dd638886070dfe1bec0df8e83201a4d6c7ba8e7d203204bc7704ec58df61c446308c651b461a543038ec5201a1b848f6870ea44b1c4462e8c6118ca1bec6d081bf1f0e424c37a8c7d244a3d646808e4ea82f1c443778e82a01b3ed43884dd7925224ac48f906f267d4f5e7d684bd27ae375c388900d1a3e505c37e86f91bda49b437d80df1afe13cc6f187091d021c4c03290f51ba21ab4796905f267140366eb87111f5a1bbc9eb8e1f019632da6ebcfad1d961bea9ebcfad27ae3b2c37d53d79f5a48ec65b93d7097a1c446eb8d1f1e5a505c37e86f9201a369437d86f50cde2f7430491fd201e449a6ebc711247632dc7d684bd1bae1c4c5dc87090dfa3dcc7408ea897732ee48c486fa97731c446da8611177212f46898ec509aa134c67e84b11a024ae28b9d1731a4d48be6fd8f551366268c89693412631338e9f78ce2a5cf4b9c37e50b5a0be4a548fc52e78df64b9c06f86f8a5cf4b9ca0d86fea5cf1c4437d86f925ce38c438081bf02c233ea973d409226e21d472d8ceb25ce1bec6f686f901be42d46d0870f16c2356c9178709197249dc6f48951200e4db44908d3f1a563ce45498b4721622dcc38889131252251c8e389ad26824cfc98c937d13523bd47a98d411bf23d4449c8937272242545e4811b0256276c5328f491e961bf44da90811bf64c2466d8ff91b1a372406080cb0e8a448483a92e114264c74915899b1346391c7b5926d1eca4c3c5828c6d1de6438469390b7200633dc764868f21a645a47838dd1026a38cc892522b9bda248489b88751cb633ac99f895126fa3bd46a089371272046c09586fb25ce42d46ad922f0e12372406092e11b1a4e4437e90810df2037c5e487071bf2368438792f724ee42c49158e411b1e41cc870859b224a3afc66e93349b931bec37c8ded01be4b9c490913710ea396c675933f12a24df477a8d4117921c1c6fc90b51b4242c46e48dbf1e9e363a6e4c921226e21d472d8ceb267e37b44a8937d1dea1bec37c8df9216a37247a786fb25ce42d46428a131bda248489b88751cb633ac99f895126fa3bd46a0909513b626d49a093191336268c7b58f65261e3634723926d0986401c9b68d3f122624a44a391c7135237ec984931d1a5626b479c8f531ea23d247a58cdb1ff24e4437e9081126e24e424e86f901be2f246d0870f25ee48bc38490b10e222c149d28c6d1c7e32bc6468e689b1b248489b88751cb633ac99f8ded12a24df477a8d4127221bf484086fb0df2037c9738bc90e0e24e449b849f093a12846fc90b51b421c3c97b922f0e1242c4388923b1a8a41dc6c68d7b1a4a3cbc89283e31b1e364438b850b274a39cc2b28f8d1b513d3e6bd9124a6fb2c144909137200e4db4489892928322694723937d1a7e251c8e389a91eaa1bec9738f4f0e8a26d47b5899b1dd23d8c37a805f250d3d8e9178a931bda254489b900726da248469f8d2b128e471c4d6941913523d4c7a6937d14263cdc37d92e7216a368491d89b526124c749c4899b1ec64c3c99d8a8b1a8e296c37e926d01823ce47a88f4b1ff22d846ad86f90e1232e493b8de901be2d1c5b98e6718da42dc67b8fe720064cac604870714ca322466581d319760d0475f4ccb92a244dc803936d124234fc6958947238e26b4a0c89a91ea63d3479b89b526124c749c48f63261e4cec5458d4714b61bf479c8f511e963fe437c80df13b63c7c7b48ccb264e334475f81d722413f9e9be8fe714261bec97390b51b422d843878d5b0df248bc3848ded197249dc6f480df15262d1c5b987111d924cb43478cbd22d23b946bc8f070376337c8b789db187a053c7b4811b22423db2636d2e70df61be406f90b51b421c3c97b8b6124ee37a49178b4716e61c4463690031d921a3c73a8d790c5a4ffa636c70f25ee31b4527933b265630245328d15264a18c48bb4e67a45e2a4c9c4933b1516351c52d8d0325ce1bec37c80df216a368438792f716c249dc6f48709168e42c45b987111a0243847338c6d13b6293c7b492f1264e404c5438f6f23ee35e43478ec920064cac80b8c0914c947de5b086350c5a345459f8c091e0a3a8a9bed2e70df637b437c80df216a368438792f7245e1c24858871127de06fc642937d23ee48ac37a90e11a613d3e4909137200e4db44898929283226947a789b51ed53d3e37d90b50df237246bd86f513363d3a6e4cf2d1b7d3d3e5099137200e4db44908d3f122624a44a391c7283226a44d28f551e9e4c746f689511a5626b479c8f531ea23d347a58f371ff2391c37d86f9245e1c2493b8dc91b7e4f447f38fcb04aa00948fc82b527ee1bf27e5c6fb25ce42d485886f901be368438792f7245643846df92771f964a9c7264fcba1624b9c37d8ded0df2037c85a8da10e1e4bdc72087070b36363c9b48a6520da2d8493b8de9124248bc3848b4716e61c447e590d321c645bc301862d1d9232ec59f90031a4e26d48794e4da1624b9c37d8ded0df2037c85a8da10e1e4bdc72087070b36396c6df8d7b1b1e44945328d452456438483684c327122d8443a92771bd2)) (q (ReplayFast.packedGroup 6 0x4b1c337923b23f933d684986f51a36266c77786450c8618245a38b0518c244dc803936d239e037c67a911d17c238f403280591cb649843898ec907aa0f341e887011426354c5b98b61097a21d48018ceb0dfa26d469b8dd7283641bc6748947238e25044ed933f272e26b44d38f5f1bfa37ec7ab8f491e8e3cdc98e8ff91776414c7418fb50e1237449e08ce709a23bf42588cc71242123c6a590711346349c7b593112261339e25e8ce71fc648ec28092851b31414e35190529777284c77791cf226e401c9b68d1b1cb6354c43a8ceb1a6e33a49cb8701097a1bf46eb8947238e26b47af8f57136a37f47a48f371ff2269c6fd8f47263a25043048b47160a2eec7f2892125ee4b1c91d8d4b1e324a9c4d18e3f201a4b7c7e68f6b23f213747b284b1261e123c9af9098a4c3191432186090d1e35943808e9507aa34d40cf916ba2d649848e94d65897a13cc6b28bf326b931866cf8141027631843808be326b61bf437c8f3909e61bec9618ecb0e224b9c3048d6517c24d7279ccec90e26318450991cf226e401c9b68be326b6354c43a8d9f0dfa44b46758d3719d24e5c6eb8947238e26b479c89b51bfa3d447ab892112821be4837933f1a9626a46fd8f4d1e6e3fe45a38cc90e0204ec0a08b051bd20f341e8871116e64b9c5b086090c8619148498de30df6266c9618cf520061bd403280591346395c4ed8f6b263a3d949c4930f2676296c64d848f20e2349c9938f691dd237cc8928caf198e44c49208db514ce384c79e4c9b8dea346c5a384b10926366483885e91936349c31f8c9f149e4c945338a650a8e15247574c6182c21be26edc2b51bb531766448f1e99931bec6648c5d18c2319468581c7037e06ec3a987110e021bfc87c86951c0250048678e7b09e63ecc389805900ca3c42700c6fb1a1606fc3808e01225a419c43a8ceb19c63e9c9ad81c703761bfc8c38c931952502499f871122fa4ddc257895121f2368c384908321c649bc91d8cc9249a284c4ed899b1dde401c9b68d3719d2375c4a392fd13563d7c7ab91c7134e3d4c7a48f371ff245bc6d0870f0d2a1d4c37c8921004a48bca0c870714ca3d1c4d1931d1a8a3ecc02c8065010a4a6c0a7849f2116472452c8a6f21561c04700923b199249340128a650e0e2c149ad86ff230e324c6d08b6113b6284c5b98c6518ba412c6e98ec920064eec9878f65136a3daa6e9c3b11e2142ae9ad871309e642aa94dc70102064a6c6e98e7b1c05351637d8d0b037e1c04700926f2476332492686f9004a29943838e7712423e9c9ad81c703761bfc8c3871122fa4ddc2578951160a41dc6a2912d19c6324c43a8da116c21a5487c89db14262dcc4cd8da30e12319462e904b20ce3e2c0b5816902e6433492b93951b7a13bc3898ec905723e6c8018203168e43128bec6fb1a1606fc380926f160a41dc6a2923b1c0244b46718fa726b6071c0dd86ff230e324c43a8da116c21c4434a90f92106276c5098b730ea6266c6d1870918ca31748259067199234048be8fb322b246b40b590cf09e613bc9ca8dbd09521c4c76482b91f3650244a89003210e08141018b4712421c1c53290c5a26a43148b9526f8df6342c6718fa726b6071c0dd86ff230e324c8b781bf0e023684388869521f2420c3a98da30e1233249378e2d1f461be468086f519ee12bc7d9801b219e48649998f7f1ad24852685cfa71a161c041ed8d0b0e023eb462e8c610e22420ca0d8be125b21bfc77f91951a6a48ec8d286f89a173eb47d3935b0df633247658e010e22420c6f1941b17c2340463486ff1dfe342c9bb80792272461c27984a919ee48ec8b7871302960d7492686f90206381a7d6c6fb01be1be27d3c6fb1f4e037c37c4fa79f4e48ec6d187091f5a1c0466486fb1d8a3a046de8d871d961c44a0d8de317c2019467c8efe9d8b1bec7d687011c0233247d3923b249a3b14710870f1d961c44321908323122f8c6d1870918ba318463281bb0ea61bfc87c918722de37dc5ec8d0125be31a404890e31a36361c0a782d505b21c4c9db8fb10c9a422ca004bd98df63eb438091891d9606ec37f918722de1c4434a90f90ea63e9c91d8ec51c421c3c3218e0117c6368c3848cc91f6605ac8678dbd272a2f6425482b91f36080c120934e9bef1bec7d6870119923e9c91d8e010dea39dc37c4fa79d8a388438786fb1f5a1c0476587110c86420c8c48be31b461c247d381bb0ea61bfc87c869524de37dc8c38e2d1a0233dc8b784af0dea3ecc0a790cf0df245ec6b44fa78df63eb43808ecb0e22420c89c86ff25861be27d6ce210df6368c38481bf1f5a3e9c92e51398df6317463090f9232a38b489c525d837e368c384925d0196420c62e8c61196e4a3469a86ff1dfe2ea48ca4fa7a4763e9c7c3925c9f5b058437c4ec59c421c3c37d8da30e12338c76292e71d961c047d681610df13eb66d187090e1e338c76292e71d961c047d686ff23721c4c912925c9d8b1bac92e4ce3838e06fc97391890e013fee38886eb25cd4896841868d0e1e1b7c35f92250c02180c765870121f23fec6718e029ff71c3c9128ecb0e0234d47fd52258e221b7c9734e218df636843808e210df13eb676381c903723eb26d1cc6118ca368c91287011d8a1c445ef86f518fa505c34a8c870dfe3f3437d8d0102ce06ec6b14bdfa44a1c04762871117be) (ReplayFast.packedGroup 6 0x3d2c7fc86fb01be2d1c78e86f523c6334c8388d2726524c9c9dd8f6917924d0a669c9db20de40149b692fb1a5626ac48986ff226e33ac6eb8947238e269c7a98f491e6e37ec7a3931d27124cfc9a08d4b13463dac7b2930f26762a2c6479113222a4c6c6e18cd31a4e4bc49bd8a872012355453290169e3b1bec02f801b1e3a3eca731d2c319021bec6d0870f0be6398c4da8cda9cc74b0c37f86fb1b421c3c7658e6325924b6a66dcf6f13363bbc4ed8da10e1e1bfc856895120de38c443a912d200a4db497d8d2b13563d7c489913719d6375c4a391c7134e3d4c7a48f4b1bf63d1c66d8ff91e1e2a4c384933f01be190c7658b7316c2387c5a38b051b2e1c4c7648de920e6400c9678a13263a24849a08d4b13463dac7b2930f26764cac6048a65277644547764e1f99022d1c5828f6f13363bbc71888751ab648ec06580c10192284c70f86f91242254490f8a650df63684765870f16c22dcc9fe86430e122a4c37e89b5225a41bc961900525de4d649a086ff13b64db4695931d263244dc7318df5122626ac4d18ceb0e263b247ab89291bfa3dac99f8de92006251c8e38f491eca269c79b930f1bf63fe499d8c5ca43f48ec0658e1f01821d146408d970df238c40128f6f1ab61bec6d08ecb243e037c38793fd274e085c191917f0c8a1c2467986fd0dfe470c9f98dc71a02376a640cb47160a365c7b7899b1c6221d43838295190248ec0658a131c3e1be44908951004a1bec6d08ecb243e037c3878b6116e64ff41918bc90c861c2467986fd136a1bfc4ed912d20de470c9f98e6300ca1c4c76490d926f6426a640c7071b2e32046d6921f0df532066cb8c81097a254437e86fb1336248437c906f25de34ac4d58eef0e0e38c4012908f2722251479f89a71ea63d4443a922f1e9a3d2c89693412632268c14a809b00da01e49de8b051b423b2c7c080df249a01945b08b7325862efc8bf93871aa2276c99f8185136a3d1c6a092cb1ed6336c77a8a131eca3fe47749119263a4c3c7b492eb27120b346818f7915222f9c84f4c818df63b2c3838c810dfa47e48368e7b1ede1bec7f58e31052a3e0437a8e83004a1be2741c099249a340415a87091d0631f48294feb9c621bfc7f58167249a2fe45fb51f99b421bea640c70719020a548fc82f70e264eb475586fca75b4eb46ca4eab8e0e0a5464082ff0dfe3fac37d8e310132368492681bb00ca3aac8364feb804a1be26cbcd971b421bea5fbcbf71fd5365e5b0870f17c62d1c6cb8d9f160a284c689907d1ede266c7778e3110ea356c77886ff13b644dc85684f32072401c4a886fd136a1c4c764871116e64db48968df50eee37a480186430df633ac7ab8d3719d2375c6958947238e26ac4d38dfd1bf63d247a38f37263a3fe437c816302be41bc99f8d29242239dc92686f5004a3ac4490870714ca50649d489a315263dac7b2930f26764eec9b78eeda636349c77690709a533bc437f91371c6221d46cb8d9f1a261bf48968ceb0df241bc99f8a1313b626d47b7899b0e1e42b44a8900726da34dc6748d2b135637f47a48f371bae251c8e389a71bf63d1c98e938917c640e437d87110c862d845b984f31d92400c3898de90eee2d1c582907d1a5235ec37a8eb121ca0ad454490b50c0e2a4c6a389211ec13ac6388870923c631f43038eb10e0d34a67a3931d271237a44da90ad12a22d1c14a870727521c2454990e51512351c4908f609de31be496186fca77f0a5484f82ff0e1238fc30393be9edf4b9c76586fa9ef3296c99d8a8b1a8e4c7e6f492f115024c7c7bc8a871ede3bc45838b471a523a8c5848cbd1a5e3b5c9d84ec78df23b1c0b081c31b614a1e02f928697c7365c5f153bb8e0e29949dd509ba232426a878c3db1d8e058487850ada15a31849ad86f10dd61c0438881c31b6142b637d86f918c242b43889093037e1bf46a9814702921d4c0dd8d1b0dea017c00d8fb31f0a06146874d1b8e0212f437e8da11aa642b497387110c12346c72d8ff31b2a4a543898d5721ee342438491e31d061c1c8d09052a1ef12f46ca8713252a346c388860921ee4b9c3228643278e1ddc7588707248217cc8f18e591b223c649e0913d1ba24a9c7ce829b20ba36f460090251f7e36648fd8e0c9d634b9c3888eb11a02414c7418fb51ffa1c226c8ccc718c612f46ca87130eee4f1c94a8d1b0c1249042f991e31cb236449d193c117ce40948fc8f9d1b3236f460084b11f7e123c7064e5b9a3642b438892e70c8a182487b8e5b226e354c43a8ceb0e0212f437e906f267e284c4ed899b1dde26d46fa8f57239e401c9b68d3719d24e5c6eb8947238e26b46fe8f491e6e3fe44d38dfb1e8e4c744a08da116c2190c5b98b47160a24846a589a31ed63d94987933b258e13cc28087131d923c3c85e8de920064cac604870714ca46dc64493251b32349c258848f20e14b1e38084bd215a1c4430492e70cde18fc4ed864324da4b1c389868f0c26341c9e28e02a58f42b43808711258e354c97384bd24da48ec7de866f1e3238fc68d86450c1243dc72d913710ea33ac37e906f267e36845b0864313362dcc95391f91fea44f47648cc720062f9c8d387071d6234045dd50ad9d9642b4380509398c2424c7fd8ecb19f5424e3048c6121261bd437c80df223a33d45f080591b624f5c25e8da11aca39ec389906d24da))) (q (q (ReplayFast.packedGroup 6 0x4cfc3888643168e356c99593990e0e4eec78f8dfaa7133dbc6408ca116c21bec7658b73282e3b248018713190a284c49086fd0df241bc977899b1c6244b443a89b51a3e2fcc37f90ad12a24d6498e89db26824c644d18f6b1eca4c3c52d8d2b135637f47a48f3727123bbc6fa8f571ff244dc675933f0e22190c5a380df1bd24a0437a913b00be006c7d98f85030a343c6e6813d02623e5c49b8c0f1a824dec77a8d271dd23da45829326a5034a0471f94170e2637a47b78c8119422d8437d8ecb16e63b248018c851426248437e86f920de4bbc4cd8e31225a21d44da8d1f17e61bfc856895126b24c744ed93412632268c7b58f65261e4cec7778df51eae34ac4d58dfd1e923cdc7fc8d3b122624a44a391c7134e3d5489b8ceb267e1c443218b471ab644d438391e30ace2c149d28cb915264eec78fc0c11e3d44d689a8c07250238fca0b87131bd23dbc6408ca116c21bec7658b731d92400c6428a1312421bf437c906f25de266c718912d10ea26d468f8bf30dfe42b44a89359263a276c69589ab1bfa3d2479b938926824c644d18f6b1eca4c3c99d8a8b1a76244c4948947238e269c7aa913719d64cfc3888643168e19bc14a91c3004a0c8c80493990e122a448f18be31e1e351c3bb923b160a4efc6e08f6117ea29ea89ad4170e2637a47b78c8119422d8437d8ecb16e63b248018c851426248437e86f920de4bbc4cd8e31225a21d44da8d1f17e61bfc856895126b24c744ed8d2b135637f47a48f3727124d0498c89a31ed63d949878eef1bea3d5c7fc8a5b226e33ac99f87110c862d1c89a937b1a82349c77a8ee91ed22c1499352819ede32046508b610df63b2c5b994171d92400c3898c851426248437e86f920de4bbc4cd8e31225a21d44da8d1f17e61bfc856895126b24c744ed93412632268c7b58f65261e4cec69589ab1bfa3d2479b93891dde37d47ab8ff9226e33ac99f87110c862d1c33786731ab618dc31c86ad0c0e1c245498cb92502140479e8c8f193e41c469390a51c5a3eec2688295004a24e49f58d411dea3ba47b492f124463d0c65f815f2241429606f86f5214a017c01b801b23a13cf66408f6f0df62fcc37f89211c621be46428ecb282e1c4c3888d1f0cde18dc303870919422d845b98ec9200642b4549928109de1404356863914261bf483792ef133644b443a89b512a24d6498e89db26824c644d18f6b1eca4c3c99d8d2b135637f47a48f3727123bbc6fa8f571ff244dc675933f0c86191406f8f3d2636330c6a08ef51dd23da497892231f2a1bd402f803700363e14999921900f24eca7cac7071c5a3e5482152238df2037c91190091a9d505e6408d1f1ede1bec5f986ff215a3b2c38886450df219bc71884f30d1e505c3848f2d197a49b491d9077274a35ec71f905f04aa1bd431c87070c42186482190c8997b320437d8ecb1e5a2c146428a1312421bf437c906f25de3dbc4cd8e31225a21d44da8d1f17e61bfc856895126b24c744ed8d2b135637f47a48f3727124d0498c89a31ed63d94987933b15161c4434794171526351c3848cbd1dde37d47ab8ff91a0644dc6758d3b1226190c3228b73168e32845b0866f1b3e4a1c37a8c69199201949c68ff5209a323c88991152636370c7ad92eb1a4e475c90590031ef22a1c9968f051dca4e649014ff5999232047b786fb17e61bfc7658e311a3e3cb46cf92870dea31a47fa8dd10e221a3ca0b870909e642b432186450df2037c37e86630cde38fc31893a51c461b747958083011a4d146f283b1075603ec71c8173219a4d9c75b93691906422a664cc811ede1bec5f986ff1d9638c468f8f2d1b3e4a1c37a8c691fea374426184bb160a1c4434794170e121be465c84f3190a284c49086fd20de4bbc4cd912d10ea26d4856895126b24c744ed8d2b135637f47a48f3727124d0498c89a31ed63d94987933b15163bbc6fa8f571ff2340c3228b731992037c6508b610cc619bc3398d5b27e636847d991ff0e0e29946318cc7219a4d9c9028e711a1a431c86090a728064bac8838e3f0c624a9c7e28f2b018214ac9a2927f075e0e9c1d88cad1ee24af2943d2870df531a664086fb1d961c447b78bf30dfe1a3c68f866309e618b47958e230c6a1ab426184bb0a16367c79694170e12191437c80df0dfa19bc3398e311c5a3bf48539403198e4fcc9cc91c318d208b41c38be71fe136866d0870f0c8a3bf48a792570ea64582640c6fd0df63b2c3888c810df14e669cc86f899031bec06f8c811b421c3c2f98f6f0c8a3b2c5b98b611c3e2c146cb899b1dde38c443a8cc9225a41bc96190050dfe276c9b69137215a4bec4898ceb12a234ac6eb933f1356251c8e38f5f134e3d4c7a48f4b1cc63e1c5098f371ff23d1c279868f24c64b6ca0b914f195e3e2c4908f1d0e122a4c02c8065224a4d046a5922f21b226d46fc89a326123bd47b5931d1dd23d949c48f691eba340c9788a5b26762a1c9938a8b1aaa4bac98f8e8521ca484478883b11b0d3d1e37d8da11cc63e1c5098ecb16e62d8470f8c811b2e1c4c7649003136a24847b792c313361bec6d0870f0dfe42b44a88e311bd2190c5828dfba586276c8378875225a40149b692fb12261bfc89b8ceb1bae251c8e389a71bf63d1c98e933f2682352c4d18f6b1eca4c3c99d8a5b1a5626ac7a98f491e6e4e2452f8eef1ebe) (ReplayFast.packedGroup 3 0x1bac7be86fd0dd634d47bd8ecb22d543c68789188a45b48b48c453efa7de4622640cc811d294b2e96591889a6b34d48c450e9a1d246227bdcf7b2311389671291889b6332046d85389837e462268fc3d523113b2e0e791889c6305848c44ec7a3120f6c7634eb99d7246263808c819902462437d4c81960a320437c8e310df63b2c68f93890a164ff43848cb91526367ca0b87131bd23dbc6508b6116e63b248018c851426248437e906f25de266c8968875136a2fcc37f90ad12a24d6498e89db26824c644d18f6b1eca4c3c99d8eef1bea3d5c69589ab1bfa3d2479b8ff91a76244c4948947238e269c7aa913719d6)) (q (ReplayFast.packedGroup 2 0x3b1c6d8935b25ce1c4475c86451a3e1c4c37e90f127121be46408e3101be4b0c9658d3521d248b45f086ff23de1c247fd8efd1d6e193c84586191c4936c69c486f91c6236c2878c6f9271243c43888f7b27de3df27bdd0f10e224e2437c86431d723df67188db0a1e343c437c4ffb9d8e1c447fd86430c12) (ReplayFast.packedGroup 0 0xdf6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000100000000105001000000000000110002000000000100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000100000000105001000000000000110002000000000100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000100000000105001000000000000110002000000000100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 97, 112, 116, 168, 180, 182, 188, 224, 241] 0x2000100000000105001000000000000110002000000000100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 58 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 57) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 57 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
