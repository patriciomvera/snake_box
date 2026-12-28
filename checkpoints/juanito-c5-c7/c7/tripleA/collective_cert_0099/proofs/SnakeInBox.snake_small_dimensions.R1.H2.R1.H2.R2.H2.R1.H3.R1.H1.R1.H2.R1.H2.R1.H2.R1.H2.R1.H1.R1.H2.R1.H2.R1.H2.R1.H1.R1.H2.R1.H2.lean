import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x2023c4708d1)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x107607262)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xdbdb035e)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13365f4bc)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xc5d84306)) (leaf 0x1ba2744681d)) (.fork (.fork (leaf 0xf216424819) (leaf 0x11d633270)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf15db3b4)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0xfe1ec3b86f) (leaf 0x14a8e4)) (leaf 0x10a20c02803))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xba56d2d8)) (leaf 0x1b22644b895)) (.fork (.fork (leaf 0x19a17426845) (leaf 0x11161b268)) (leaf 0x1ba3646a8d3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xe5dc4386)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x146685286)) (leaf 0x1141f7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xd2d9e33a)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x128e4a492)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xfadee3da)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x14e23c44887) (leaf 0x17e6f52a6)) (leaf 0x19a32c2684b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(cycle h [104, 112, 120, 128] (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 24 7 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 12 4 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 37 4 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 6 2 (by decide))⟩,(up h 78 [70, 110, 14] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 31 2 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 18 5 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 2 7 (by decide))⟩,(up h 76 [75, 74, 108] (by decide))⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(inc h 27 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 15 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(inc h 42 7 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 9 7 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(prev h 34 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 21 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 67 [68, 71, 83] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a0940a805) (leaf 0xb4561234)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x10be10266)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xe05b924c)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1de1fc3784f) (leaf 0x13ae6e280)) (leaf 0x2023c4768b1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xccd92242)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x122e3e272)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12d82a)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x14e8ec)) (leaf 0x420740c815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xbf57723a)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11662526c)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0x12a8a4)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x14785e)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xd7da8248)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x12de54278)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x130830)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x3103204c09011221842008) (leaf 0x2b9)) (leaf 0x16a2944a885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 18, 66] (by decide)),(inc h 1 2 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 26 2 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 13 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 55 [63, 39, 119] (by decide)),(inc h 39 5 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 8 2 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 4 3 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 29 2 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(pinD h 46 0 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(inc h 11 3 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 68 [67, 66, 72, 76, 100, 4] (by decide)),(start h 4 (by decide))⟩,(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0xb155b2b4)) (leaf 0x13a2644a893)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x109e0c264)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x12689c)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13f8ce)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xc958b240)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x11f63746c)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf45e1258)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfe1dc3783f) (leaf 0x14c8e8)) (leaf 0x1322240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0xbc5712e0)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x113e2043e)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x1298a2)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x14c69128a)) (leaf 0x2023fc788c1)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xd55a3246)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13c8c8)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x12f82e)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x15226444885) (leaf 0x1578fe)) (leaf 0xf21d434865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 74 [73, 76, 78] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 7 2 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(prev h 31 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 63 [59, 55, 31] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(prev h 3 4 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(prev h 28 4 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 10 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [50, 52, 58, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x11b886)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x10de14426)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xe2dbe24e)) (leaf 0x16a2cc52835)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x1428d4)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xd0599244)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x125e44274)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0xf85e93d0)) (leaf 0x20230458841)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x173ee02a0)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xc257d23c)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x119e2c26e)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12b826)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x156ea6290)) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xd9dac248)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x1306594b0)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x131832)) (leaf 0x19e3346584b)) (.fork (leaf 0x19a24446885) (leaf 0x1e23a4588a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 14 4 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(inc h 9 2 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 33 5 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(prev h 20 5 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 5 2 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 30 2 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(inc h 11 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 36 5 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x119802)) (leaf 0x1a626c49883)) (.fork (.fork (leaf 0x9a12422805) (leaf 0x108e0a264)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xdcdb2362)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1346614c0)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xc7d8830e)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x11e635468)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12c828)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfe1ec3783f) (leaf 0x14b8e6)) (leaf 0x5a09406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xbb56f238)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x112e1e26a)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xe75c738c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x14968b288)) (leaf 0x1121fb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xd45a1246)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x129e4c496)) (leaf 0x1ea394718c5))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xfbdf03de)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x15222443885) (leaf 0x1558fa)) (leaf 0x1b634c2d853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(pinD h 0 0 (by decide))⟩,(up h 73 [77, 65, 105] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 25 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 12 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 37 6 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 6 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(prev h 31 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 55, 31] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 3 2 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 28 2 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(prev h 15 6 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 43 6 (by decide))⟩,(bitC h 60 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 10 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(prev h 34 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 21 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xb5d642c6)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x10ce12422)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x12781e)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x13e6754e8)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xced96242)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x124641274)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xf75e73cc)) (leaf 0x2023045f841)) (.fork (.fork (leaf 0x1021fc3e841) (leaf 0x14f8ee)) (leaf 0x16e25c1b817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xc157b2f4)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11862926c)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xed5d3254)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x153ea053e)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xd8daa248)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x12f65727a)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x1025fd260)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0x19623c4688b) (leaf 0x63e)) (leaf 0x1c23745089d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(prev h 1 5 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 40 5 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(inc h 8 6 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 33 2 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 20 3 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩,⟨⟨(up h 64 [63, 62, 32] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 4 7 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 29 6 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 17 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 11 5 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 36 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 23 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(up h 69 [70, 71, 101] (by decide)),(finish h)⟩,(cycle h [78, 80, 110, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0xb355f2bc)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0x10ae0e264)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xdf5b724c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x13866927e)) (leaf 0x2023c4778e9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xcb58f240)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x120e3a272)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xf55e3258)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14d8ea)) (leaf 0x15e23c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x11d80a)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x114e22442)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xea5cd252)) (leaf 0x17e2dc59837)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x1468dc)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd65a5246)) (leaf 0x15229c52829)) (.fork (.fork (leaf 0xd219431825) (leaf 0x12ce52278)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xfedf625e)) (leaf 0x1131c5)) (.fork (.fork (leaf 0x1922a448889) (leaf 0x18ff182b0)) (leaf 0x15229444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(prev h 0 7 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(inc h 25 7 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 13 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 38 7 (by decide))⟩,(up h 120 [119, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 7 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 32 2 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 28 6 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 16 5 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 10 7 (by decide))⟩,(up h 84 [83, 82, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 35 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 22 4 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩,⟨⟨(up h 68 [72, 84, 100] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xb85692d0)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x10f617268)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x128820)) (leaf 0x1722d452835)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x143856)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xd1d9c336)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x13b8c6)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0xee0fc1b817) (leaf 0x12e82c)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0x18a29446885) (leaf 0x1528f4)) (leaf 0x1021fc2083f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xc3d802fe)) (leaf 0x1ba2844e895)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x11be3026e)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xf05d93b0)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x157ea854e)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xdadae24a)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x13165b4b4)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x105603404)) (leaf 0x1d63346588b)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x1a2334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 2 3 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 27 2 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 9 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 59] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 66 [70, 82, 98] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [31, 32, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 5 5 (by decide))⟩,(up h 78 [80, 74, 110] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 30 6 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 18 3 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(prev h 47 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 12 2 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 36 7 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 24 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x2023fc708df)) (leaf 0x1a626c4b893)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1328b4)) (leaf 0x19a3144684d))) (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xdc5b1360)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0x133e604be)) (leaf 0x1e23bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xc6d8630a)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x11de34466)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf1ddc3b6)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x15eeb6294)) (leaf 0x9211404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x11c888)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13583a)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xe6dc6250)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x1448d8)) (leaf 0x1f63ac6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x123896)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x12964b494)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xfb5ef3dc)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x181efc2a8)) (leaf 0x1aa34c2a853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 73 [75, 77, 105] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 12 5 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(prev h 37 5 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 6 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 31 3 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 18 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(inc h 15 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(prev h 34 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(prev h 21 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xb4d622c2)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0x1921a424845) (leaf 0x10c611420)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xe0dba24c)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x13be70280)) (leaf 0x400788ee1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0xcdd94242)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x13a844)) (leaf 0x2023846f8dd))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xf6de625a)) (leaf 0x1822fc58841)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x16ced229c)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xc057923a)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11762726c)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xecdd2254)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x15369f28e)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xd85a9248)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x13d84a)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1015fb260)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x2bd)) (leaf 0x1ba3344e88d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 1 3 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 36 [34, 52, 100] (by decide)),(prev h 26 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 13 7 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 39 7 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(inc h 8 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 112 [111, 110, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 20 2 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 4 5 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 29 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 17 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 46 5 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 11 4 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 23 2 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(start h 6 (by decide))⟩,(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xb255d2b8)) (leaf 0x13a25449885)) (.fork (.fork (leaf 0xca13422805) (leaf 0x10a60d264)) (leaf 0x19e32c6388f))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xdedb624c)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x13766727e)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xca58d240)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x11fe3846e)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xf4de2258)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1fe1fc3b83f) (leaf 0x165ec4298)) (leaf 0x12223c0880f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xbd5732e4)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x114621440)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xe95cb252)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x14d69328a)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xd5da4246)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x12c651278)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xfddf425e)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x15222442809) (leaf 0x158880)) (leaf 0x1021fc3c877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 0 5 (by decide))⟩,(up h 74 [73, 78, 66] (by decide))⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 25 6 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 13 3 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 38 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 7 4 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(prev h 31 7 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 63 [59, 31, 127] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(prev h 28 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 16 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 44 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 10 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 35 4 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 22 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [59, 60, 63, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0xb7d68236)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x10e615428)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xe3dc024e)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x14267d284)) (leaf 0x3e83f07c0f51e43906a074)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xd159b244)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x10815d) (leaf 0x126e46274)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xf8dea3d2)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x1021e430841) (leaf 0x1776e72a2)) (leaf 0x620b414825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xc357f2fc)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x11ae2e26e)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xefdd8256)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1576a754c)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x12581a)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x130e5a4b2)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x104e02262)) (leaf 0x1b63346588b)) (.fork (leaf 0x19a27446885) (leaf 0x17e2ec5b8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 2 2 (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 26 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 14 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 41 6 (by decide))⟩,(low h 122 [121, 124, 126, 114, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 9 4 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 33 7 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 20 6 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 64 [60, 48, 32] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 5 4 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 18 2 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(prev h 47 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 36 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 24 2 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0xb0559232)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xaa12422805) (leaf 0x10960b264)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xdd5b3364)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x134e624c2)) (leaf 0x1e23bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x120810)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11ee3646a)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xf3de0258)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1fe1fc3d83f) (leaf 0x1626bd296)) (leaf 0x11e21c07807))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xbbd702de)) (leaf 0x14226444819)) (.fork (.fork (leaf 0xc214426849) (leaf 0x11361f43c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xe7dc838e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x14585a)) (leaf 0x1fe3bc6f87f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd4da2246)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x12a64d498)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xfc5f13e0)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1922a444887) (leaf 0x1568fc)) (leaf 0x1ce38c33863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(inc h 0 1 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 25 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 12 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 37 7 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(pinD h 7 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 31 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 31, 127] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 3 3 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(prev h 28 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 15 7 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 10 4 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 34 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 21 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xb6d662ca)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x10d613424)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xe1dbc24e)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13f6774ec)) (leaf 0x400788ee1d83a068070)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x122814)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x124e42482)) (leaf 0x20238468861))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0xf7de83ce)) (leaf 0x1822e450841)) (.fork (.fork (leaf 0x1021fc30841) (leaf 0x1706d95b0)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x11e88c)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x13783e)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xee5d5254)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x1546a1540)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xd95ab248)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x12fe584ae)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1035ff260)) (leaf 0x1b633c668cb)) (.fork (leaf 0x19a2744688b) (leaf 0x1722d4548a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 1 7 (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 14 2 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 40 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 33 3 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 20 4 (by decide))⟩,(up h 96 [92, 80, 32] (by decide))⟩,⟨⟨(up h 64 [63, 48, 32] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 17 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(prev h 46 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 11 6 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(prev h 36 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 23 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(cycle h [82, 84, 90, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x11a884)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x133836)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xdfdb824c)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x1408d0)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x121812)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x121e3c272)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xf5de4258)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1696cb29a)) (leaf 0x3205c0a813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xbe57523a)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0xba15429845) (leaf 0x115623444)) (leaf 0x1ee35c69897))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xeb5cf252)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x15069928c)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x124898)) (leaf 0x1722c4548a5)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12d653278)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xffdf825e)) (leaf 0x1ae32463847)) (.fork (.fork (leaf 0x15226444809) (leaf 0x2b5)) (leaf 0x13a25446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 13 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 4 1 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 28 7 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 84 [82, 88, 92] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 22 6 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(start h 2 (by decide))⟩,(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xb956b2d4)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x110619268)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xe55c3250)) (leaf 0x1722d44a835)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x145683286)) (leaf 0x1111f7)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xd259d338)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x128649490)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xfa5ed25c)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x11e22443883) (leaf 0x153876)) (leaf 0x19231c24847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xc4581300)) (leaf 0x13a2544681d)) (.fork (.fork (leaf 0xc216424819) (leaf 0x138840)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xf0dda3b2)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x15b6af55c)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xdb5af35c)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x13e8cc)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x106605262)) (leaf 0x19a32c4584b)) (.fork (leaf 0x12223c46889) (leaf 0x1c2374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 2 5 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 27 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 15 2 (by decide))⟩,(up h 90 [92, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 42 5 (by decide))⟩,(bitC h 58 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 9 6 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(prev h 34 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 21 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 67 [68, 65, 71] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 5 6 (by decide))⟩,(up h 78 [74, 70, 14] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 18 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(prev h 48 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(prev h 12 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 24 5 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1c237c6e8db)) (leaf 0x1a626c4a893)) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x132834)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xdc5b124a)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x133e6027c)) (leaf 0x1e23bc758af)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xc6585308)) (leaf 0x3705e0a013a2504601c)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x11de34270)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf1ddc256)) (leaf 0x1762cc4d83b)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x15e6b5294)) (leaf 0x3205404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x11c808)) (leaf 0x13225c44819)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x111e1c268)) (leaf 0x1b2354698c5))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xe65c5250)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x144858)) (leaf 0x1fe3ec6d8bb)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0x123816)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x12964b276)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xfb5ef25c)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x1548f8)) (leaf 0xfa1b42e84d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,(up h 73 [74, 77, 105] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 12 5 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 37 5 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 6 3 (by decide))⟩,(low h 78 [80, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 18 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 76 [75, 68, 12] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 27 7 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(inc h 15 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xb45612c0)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x10c611266)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xe05b9370)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13b66f280)) (leaf 0x400788ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xcd593242)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x12363f272)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12d8aa)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x16c6d129c)) (leaf 0x1322540c815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xbfd7823a)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x116e2626c)) (leaf 0x1b235c64899))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xec5d1254)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x1478de)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xd7da834e)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x12de544a6)) (leaf 0x1e23a464869))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x1308b0)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x113189) (leaf 0x2bb)) (leaf 0x1d232454889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(prev h 1 2 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 13 6 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 39 6 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 8 3 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 4 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 29 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 17 2 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 46 1 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 11 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 35 7 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(bitC h 3 1 3 (by decide)),(start h 5 (by decide))⟩,(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xb1d5c2b6)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xaa13422805) (leaf 0x109e0c416)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xde5b524c)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x136e6627e)) (leaf 0x1e23bc6786f)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xc9d8c240)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x11fe38270)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0xf45e13c0)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x1656c3298)) (leaf 0x11e22c0780b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xbcd722e2)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11462126a)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xe8dca252)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x14ce9228a)) (leaf 0x2023c4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xd55a3344)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x12be50278)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x12f8ae)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x18c7112ae)) (leaf 0x1021f43c875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(prev h 0 4 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 25 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 13 2 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 38 4 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 7 3 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 31 7 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(prev h 19 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 3 5 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 28 5 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 16 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 44 6 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 10 5 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 35 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [58, 60, 62, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0xb7567236)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x10e615266)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xe35bf24e)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x141e7c284)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xd0d9a244)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x2b83703005d0b41502601c) (leaf 0x126645274)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xf8dea25a)) (leaf 0x20230450841)) (.fork (.fork (leaf 0x1021f430841) (leaf 0x151872)) (leaf 0x1c628c31823))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xc2d7e23c)) (leaf 0x1ba2744d895)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11a62d26e)) (leaf 0x1be3746d8d3))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12b8a6)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xfa1d43685d) (leaf 0x1576a7290)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xd9dac356)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x130e5a27a)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x1318b2)) (leaf 0x1d636c668cb)) (.fork (leaf 0x19a2744888d) (leaf 0x1722dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(inc h 2 1 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 14 5 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 41 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 9 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 38, 14, 110] (by decide)),(inc h 33 6 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(inc h 20 6 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 5 3 (by decide))⟩,(up h 78 [77, 74, 110] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 62 [58, 54, 46] (by decide)),(inc h 47 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 11 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 36 6 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x119882)) (leaf 0x1a62cc4d893)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x108e0a412)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xdd5b324a)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x134e6227c)) (leaf 0x1e23bc738af)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xc8589310)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x11ee36270)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xf35df258)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x161ebc296)) (leaf 0x9a11406805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0xbbd70238)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x11361f26a)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xe7dc8250)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x149e8c288)) (leaf 0x1fe3bc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xd45a1340)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x12a64d276)) (leaf 0x1ea394718a5))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xfc5f125c)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x15226444887) (leaf 0x1857032aa)) (leaf 0x1ca38c32863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(pinD h 0 1 (by decide))⟩,(up h 73 [77, 89, 105] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 25 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 12 7 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 37 7 (by decide))⟩,(up h 119 [120, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 6 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 19 2 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(inc h 3 3 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 28 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 15 7 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 10 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 21 6 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xb65652c8)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x10d613266)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x12789e)) (leaf 0x1ea2e45a8b3)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x13ee764ea)) (leaf 0x400788ee1d83a058070)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xcf597242)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x124e42274)) (leaf 0x2023846e8a1))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xf7de825a)) (leaf 0x1822e458841)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x1706d929e)) (leaf 0x14226410819))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x11e80c)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x118e2a26c)) (leaf 0x1b235464899))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xeddd4254)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1546a128e)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xd8daa352)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12fe5827a)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x102dfe260)) (leaf 0x3a06c0d019231862048)) (.fork (leaf 0x15626c4788b) (leaf 0x202384608a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(prev h 1 6 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 90 [89, 92, 122] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(prev h 40 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(inc h 8 7 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 33 3 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 20 4 (by decide))⟩,(up h 96 [92, 88, 32] (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(inc h 46 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 11 5 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 36 4 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 23 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a02402803) (leaf 0x11a804)) (leaf 0x13a2644a885)) (.fork (.fork (leaf 0x107145) (leaf 0x10ae0e41a)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xdf5b736c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x140850)) (leaf 0x2023c4778d1)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xcbd90240)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12163b272)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0xf55e33c4)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x168eca29a)) (leaf 0x19e23c2780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x11d88a)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11562326a)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xeadce252)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x14fe9828c)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xd65a5348)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x12ce524a2)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xff5f725e)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x2b3)) (leaf 0x19231444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 18] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 74 [76, 78, 66] (by decide))⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 25 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 13 4 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 7 7 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(prev h 19 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 28 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(prev h 10 7 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 35 5 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 22 5 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(start h 1 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xb8d6a2d2)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x10fe18268)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1288a0)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x1438d6)) (leaf 0x3ec3f87c0f71e43986b076)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xd259d244)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x128649276)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x12e8ac)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x17aeee2a4)) (leaf 0xa213424845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xc458123c)) (leaf 0x1422744681d)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x11c63126e)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xf0dda256)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x15aeae55a)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xdb5af24a)) (leaf 0x1762ac5188b)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x13e84c)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x105e04262)) (leaf 0x1d63346584b)) (.fork (leaf 0x11318d) (leaf 0x1c2364688c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(prev h 2 4 (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 27 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 123 [124, 121, 127, 115, 107, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 9 6 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 34 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 5 6 (by decide))⟩,(up h 78 [80, 70, 14] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 30 7 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 48 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(inc h 12 3 (by decide))⟩,(up h 85 [81, 93, 69] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 24 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x2023fc788ef)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0xca13424845) (leaf 0x108609264)) (leaf 0x1da3344684d))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xdcdb224a)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13466127c)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xc758730c)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x11e635270)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf25dd3b8)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1fe1fc3d877) (leaf 0x14b866)) (leaf 0x11221404805))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0xbad6e238)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1358ba)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xe75c7250)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x148e8a288)) (leaf 0x3f43f87e0fb1e43a86d07a)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xd3da0246)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1c220430821) (leaf 0x129e4c276)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xfbdf025c)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x18e29c47887) (leaf 0x15587a)) (leaf 0x1ae34c2b853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 25 2 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 12 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 37 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 6 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 18 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 63 [61, 59, 127] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(inc h 3 1 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 43 5 (by decide))⟩,(low h 125 [126, 127, 121, 117, 109, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 10 2 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 48 [64, 16, 112] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 21 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xb55632c4)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0x1921a424809) (leaf 0x10ce12266)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xe0dba372)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x13be704de)) (leaf 0x400788ee1d834058070)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xce595242)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x13a8c4)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xf75e725a)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x14f86e)) (leaf 0x13225c0c817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xc0d7a2f2)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x117e2826c)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xecdd23a2)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x153ea028e)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xd85a9350)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x13d8ca)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0xfe1041f82f) (leaf 0x101dfc260)) (leaf 0x3a0680c918c31044048)) (.fork (.fork (leaf 0x15623c4688b) (leaf 0x2bf)) (leaf 0x1722d44c895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(prev h 1 4 (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 13 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(prev h 39 7 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 8 5 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 20 3 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 4 6 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 29 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 17 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 11 4 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 23 3 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩,⟨⟨(up h 69 [70, 71, 85] (by decide)),(start h 7 (by decide))⟩,(cycle h [74, 76, 90, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xb2d5e2ba)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x10a60d418)) (leaf 0x1de33c6588f))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xdedb636a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x137e6827e)) (leaf 0x2023c4778ed)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xcad8e240)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x139842)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xf4de23c2)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x14d86a)) (leaf 0x13e23c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xbdd742e6)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x114e2226a)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xe9dcc252)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x14685c)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd5da4346)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xd219431845) (leaf 0x12c6514a0)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xfe5f525e)) (leaf 0x3883906a0c818a30842044)) (.fork (.fork (leaf 0x15226448889) (leaf 0x158900)) (leaf 0x1021fc3e87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 0 6 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 25 6 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(prev h 13 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 38 6 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 7 5 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 28 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 16 4 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 10 6 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 35 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 22 3 (by decide))⟩,(low h 98 [97, 100, 106, 114, 66, 34] (by decide))⟩,⟨⟨(up h 68 [72, 76, 84] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [61, 62, 63, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xb8569236)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x134838)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xe45c124e)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x142e7e284)) (leaf 0x1141f5)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xd1d9c244)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x13b846)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xf95eb3d4)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0x14a23444885) (leaf 0x152874)) (leaf 0x15229c14827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xc3d8023c)) (leaf 0x1422744a88d)) (.fork (.fork (leaf 0xb215424819) (leaf 0x11b62f26e)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xf05d9256)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x157ea8290)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12589a)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13165b27a)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x105603262)) (leaf 0x1b63346584b)) (.fork (leaf 0x13a2344280d) (leaf 0x1822fc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 2 3 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 14 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 41 7 (by decide))⟩,(bitC h 57 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 9 5 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 20 7 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 66 [68, 70, 82] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 5 5 (by decide))⟩,(up h 78 [80, 74, 70] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 30 5 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 47 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 36 7 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 24 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(cycle h [91, 92, 95, 96] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xb0d5a2b2)) (leaf 0x2c84d09612824c41012)) (.fork (.fork (leaf 0xca12422805) (leaf 0x10960b414)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x12681c)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x13f84e)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x120890)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x11f637270)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xf3de03be)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfe1dc3785f) (leaf 0x14c868)) (leaf 0xb21240c809))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0xbc571238)) (leaf 0x1b226444819)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x113e2026a)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x129822)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1458da)) (leaf 0x2023fc788e1)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xd4da2342)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13c848)) (leaf 0x1ee3bc738e3))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xfcdf225c)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x15224444885) (leaf 0x188f0a2ac)) (leaf 0x1d638c35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(prev h 0 2 (by decide))⟩,(low h 73 [74, 75, 77, 65, 89, 9] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 25 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 19 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 63 [59, 55, 47] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(inc h 3 4 (by decide))⟩,(up h 76 [68, 108, 12] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 28 4 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 10 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 21 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 68 [66, 72, 84] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x11b806)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x10de14266)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xe25bd24e)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x142854)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x122894)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x125643274)) (leaf 0x1c234450861))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xf85e925a)) (leaf 0x2023045c841)) (.fork (.fork (leaf 0x1021f43c861) (leaf 0x150870)) (leaf 0x17626c1d81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xc1d7c23c)) (leaf 0x1422744d81d)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x1378be)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xeedd63aa)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xfa1ec3a85d) (leaf 0x148860)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0xd95ab354)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x13065927a)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x103e00260)) (leaf 0x1d633c668cb)) (.fork (leaf 0x13a24446885) (leaf 0x1722dc548a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 14 3 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 33 4 (by decide))⟩,(up h 112 [104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 20 5 (by decide))⟩,(up h 96 [92, 128, 32] (by decide))⟩,⟨⟨(up h 64 [62, 60, 48] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [13, 29, 77, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 5 1 (by decide))⟩,(up h 78 [77, 80, 14] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 17 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 62 [61, 58, 46] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(prev h 11 6 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 36 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 23 7 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a09404805) (leaf 0xb3d60234)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1338b6)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xdfdb836e)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13a66d280)) (leaf 0x2023c4768e9)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x121892)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x12263d272)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xf5de43c6)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x14e86c)) (leaf 0x1a624c29813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xbed7623a)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xba15429815) (leaf 0x13683c)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x12a824)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x150e9a28c)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xd75a7248)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x12d6534a4)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x1005f925e)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x2b7)) (leaf 0x19a31446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 66] (by decide)),(inc h 1 1 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 13 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 39 4 (by decide))⟩,(up h 120 [118, 116, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 19 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 4 2 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 11 2 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 35 6 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 22 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(start h 3 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0xb9d6c2d6)) (leaf 0x1422644b895)) (.fork (.fork (leaf 0x19a1742684b) (leaf 0x110e1a268)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xe5dc4250)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x145e84286)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xd2d9e244)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x128e4a276)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xfadee25c)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x1538f6)) (leaf 0xf21a42c849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xc4d82302)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x1388c0)) (leaf 0x1f636c698cb))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf15db256)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x14a864)) (leaf 0x2a04c02803)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xdbdb024a)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x13365f27c)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x106e06262)) (leaf 0x19a32c4684d)) (.fork (leaf 0x340580a012223044010) (leaf 0x1e23b4688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(prev h 2 6 (by decide))⟩,(up h 76 [75, 74, 80] (by decide))⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 27 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(inc h 15 3 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 42 6 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 9 7 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 5 7 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 18 5 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 12 4 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 37 4 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 24 6 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35ee6b18d6717e2358449d8939120e242447a88f711d2234c6bc8873110a225445288b5115a22bc06b846b0ead35e647b88f5127624e4435886d01b211b43ab4d719aea35c449b4d75925234ec4954d719ae235ac6b78925124e243c4888d75116e235c5f689071aef23d43d688f697db2fb44764d759222243c45687a5115d35be6b58d6f117935ae6b58d61114d35ae6b58bf1112d35ae6b38d6b110d35c66b18d709acf358c6b388749ac7358c6b288609ac7358c6b98d5f109621344218845106a208440d8787103935c66b88d671ad635bc6b08bf1121a2fb4476890b11ee23d443a8887112e229c45e88d7116e22e445688af114a2254442887310d621b406e84710ead2fb66b78d631aca359c6b58bf11ac235a45f68d6d1176212c46a886111de21d44688887116e225c4534d6f9ade35844544d6f9ade2fc444c4d6f9ad635bc4444d6b9ace35ac43c4d679ace35944314d679ac6359c4284d639ae6358c41b4d73905e34d44184d6d9ada23726b8cd711ac22fc46b78d6b1aca359c47888f311ba35a446a8bed117622a444c888910f2218c4278d6d90861e444224bed91ba22b43d188ae9ad3237446187a7118935c66b88d6b1ade35845f88d651ac6236446d88c3118a35a443188791112226445488bb117a22b44538897110e21d44308bed106e212c051884297db20bc5f688309ad3359c6b1884f10a2211441b8c85106135c66b88d6117e235bc6b58d651ace358c6af88bf118222b44548899111221dc43c886b10c6213c42888431072007440d88209ad735946b588649acb216469b885a9ae335846b888aa9ac322746a0889e9ae32fc46b8889a97e3223469c888e9ae335bc6b8888a9adf35bc6b5887b10fa21ac432885917e2216a6b8cd711ade21fa6b8cd711ac221a26b8cd711aca215a6b8cd711ad221026b8cd711ada20b26b8cbe717ca20626b7cd611ad6219a6b0cd651ac221526b2cd691aca20fa6b4cd6d1ad220aa6b6cbe517c6205a6b5cd611ace214a6b0cd651ac220f26b2cd691aca20a26b4cbe317c220526b3cd611ac620ea6b0cd651ac2209a6b2cbe117be204a6b1cd611abe20926b0cbdf17ba20426afcbdd17b6203a6aecbb50ed62eca6a8cd511545356e6a88aa09ab3354454f4d579aa22a726aacd511535354e54c8d518ec62a5a6a7c0090f9e002a6a6c0090f9a002a6a5c0090f96002a6a4c0050f92001a6a3c0050f8e001a6a2c0050f8a001a6a1c0090f66002a6a0c0050f3e001a69fc0010f36000a69ec0010f32000a69dc0010f2e000a69cc0010f2a000a69bc0010f26000a69ac0010f1a000a699c76d0eca1df2698c76b0ec61dea697c7650eda1de2696c7630ed61dda695c6f9001534a637b800a9a4f1bd40054d258de6002a691c6f100153486377800a9a3f1bb40054d1d8dd6002a68dc6e900153466373800a9a2f1b640054d158dae002a689c6d500153446369800a9a1f1b440054d0d8d9e002a685c6cb00153426364800a9a0f1b1c0054d0580161b140044d0380161b0c0044d0180161b040044cff80161afc0044cfd80161af40044cfb8d02001a67cc67f000d33de33e800699eb19ec0034cf38cf2001a678c677000d33be33a800699db19cc0034ceb8cba001a674c65b000d339e32c800699cb195c0034ce38caa001a670c653000d337e328800699bb193c0034cdb8c96001a66cc649000d335e323800699ab19140034cd38c86001a668c641000d333e003863f00093336003863d0009332e003863b0009332600386390009331e00386370009331600386350009330e30d8002998318640014cbf8c2e000a65ec615000532ee2838002997314140014cb78a06000a65ac501000532ce258800a996312bc0054caf895a002a656c495000532ae2498002995312440014ca7891e000a652c40d000d328e2058006994310240034c9f880e001a64ec405000d326e2018006993310040034c9787fa000a64ac3eb0005324e1f4800299230f9c0014c8f87ca000a646c3c70005322e1e2800299130f0c0014c878782000a642c3bf0005320e1de800299030c240044c7f860e002263ec305001131ee181800898f30c040044c7785fe002263ac2fd001131ce178800898e30bbc0044c6f85da0022636c2eb001131ae174800898d30b9c0044c6785ca0022632c2e30011318e170800898c30b7c0044c5f85b6002262ec2d90011316e16b800898b30b540044c5780120b4c0054c5580120b440054c5380120b3c0054c5180120b340054c4f80120b2c0054c4d852e0012625c295000931261498004988f0a440024c45851e0012621c28d000931061458004987f0a240024c3d84da001261dc26b000930e61348004986f099c0024c3584ca0012619c263000930c612f8004985f09740024c2d84b60012615c259000930a60028257000d309e0028255000d30960028253000d308e0028251000d3086002824f000d307e1248000983b04440044c1b821e002260cc10d0011305e0858008982b04240044c13820e0022608c1050011303e0818008981b03c40004c0b81de0002604c0710009301e0378004980b01b40024c0380d60012600c06900092ffe033800497fb01940024bfb80c600125fcc06100092fde02f800097eb01340004bf3809600025f8c04900012fbe023800097db00c40004beb805e) (q (ReplayFast.packedGroup 6 0x34c2792c48d0ead3c8e02982a701c53c863b78097011e34b4193827906a93c7e6fb83171dee1c8a78ecd7b00a6015c74a87689e3701d478cc0851a593c5e193834e9e2b09143b44f139e261e146d24f138eaa2fec60280249e2303ac3ab4f0f842a0092618cc31188a2fec6964f0d8eba3c1c29181910ebd3c2e76a8ead07413c2605e878301813c1e0df875c9e0b0d543e883509e071b94780c3510edd3bfe3ae8bfd17f206fa77ec5170a3a3bee0ea875e9c4f389c3b84d8d8eb204746c64ef985620a9c15686b11def189c3b44ef5824a04a43aa8ef387a213a2778c2a706e93bbe195876e9ddb08241214eeb83ca0ce41cf4ee98cca197c6974ee78eae12243ee84869dcb1d640b58173182a31e46984ee381c61d5a770c07f00e634b276fc75d0a2e16842b34edd84521d9a76dc75709121f942464ed9876207ea76bc31706f13b5638386ff1a653b4e35886b30d161a746974ed186520cac2a44ecf837a1d72766c771062e3a82765c59b098615aa764c75f0eae11742438c910b0d3b1e229845d0ee93b160f181fe9d871d5c7358d2f08b2122270ac4bf1c293b063b8832906f53afe25384a303f93af635888050d713aee6c280830aa53ae63b8832906f93ade3aa83f50b860eea75ac77107520d84759c37d0f860dea758c3a91d5f078c0fe4ead8e1a1c146994eab8ee20a741af83a706f53aa63ae81ef1d353a9608d8ea49d4f07a40f18e6d0a2e1d7a752c11d02421d54751c4250a91385e3ae8e170acd3a863b8829f1ce53a7e21284b70aa53a7614287669d3706ec3ae4e998eaa1e2c74bc0270ea93a563ab868d0946120a6d8c7690ece17146d84e8b9d162cf2744ce8917153a4e7458b3e9d233a2c5a04e8f9d122e32746c7570d0e11842434e8b9672351c59d4e89970e35345c44e878eba07940dd4e858ee20da41bd4e838eae1da43468c2b056539de3ae81e51ced3a060f2875d03ca078c0f4875f0a2e1592725ce4b16a139fe7258b529cfb392c5aa4e7b96c20aec5b14e798b2216543ae8e77867206ea73ac1a10eb539ce1af83789ce3129c24f80c49cdf352c16e4e6d8b161d7a735c417085634ba734c6910ee20abc3b44e679a8a0c9c1304e658eb60ca40d04e63845e1d9a730c46301aa1d7a72fc761093a16d272ec3750ee1396e1b083789cb3119c2348d2e9caf08b43b34e5584ee09c46964c33986630d41cf4e5386f61dc2728c3770ee136be3af875d0a4e36ba727c4cb02761d7269bcd370022013a726c153062205b2725cb4d1a922d3a724c3d1096a13ca723c4ab0af616d26fec4fd1bf9391617b82dc9c871d8407f81fa98ef1d6463b8c8102e131ee1cd8c7b073d39060bf81aa9c7f137c25c84b31c7b1c943918d0d1a3234ca71dc755010604940114e398d4234ba71bc6890d1e34ba71accc30ee938ce28b875f03c6367a718c5170aa138be6c28421083a38b60718e2b80a61d52714c7711862389e19383749c43352c37e8e209c4b31b46984e2380760f543aa4e218ba61b3270fcce91c3b32646974e1b99d234ba70cc6951a5d385e6fc8e15899234ca709c6950d0e1ada708c36106f5383e15882ad0d62383631187689c171b8c31687229c130f6c2744e07855e0dd2702c759025a05aa701c75902e238060a781531a6137fe6c2807d0a9937f627f81511a6635346984dfb834a1d6a6fcc75d097e14642b34df786321d626fac76101ee16d26f9c5b50ec137c65ec8be89b13362458c4def9b122c5a6f6cd89162937ae6c48b1297db2fb44ef4de997da27726f3cbed13b537965f689d89bc72fb44eb4de197da27526b8cd7112dd35e66bc895a9bbf35e44ac4ddd9af2255a6edcd7912a937666bc89529aeb35d449a4dd79aea24ca6eacd751261374e6ba892e9ba335d44964d6f9ade248a6e7cd6f124135ae6b589049b9b35ac4814d679ace233a6e5cd671199361e6c388b29b93361c4584d619ac2228a6e3cd6111412fc65f888929b8b2fc44484d639ac6220a6c0cd8110e1370e6c0886e9acb359442f4dc19aca21726b9cd73106936fe6b988329abf357c4114dbd9abe20826ddcbdb101936e63b687469b6f1db439d4db58eda1cd26d9c7650bad36c63b182189b5f1dac0cb4cd799ae1a146974dad8d621acc66b88031a5d36ae0d4875a9b5316ec3b04da787a20f746d2c02d0ea9368e28b8d9d1b430ce43ae4d9f8ebe0d840a7819503ad367628b85231b3707043ae4d998eb607940f1875d0ebe145c2a74d9783ba07026cac1fd0ec1364e04b807d04e603026c8c4c1099a34ca6c7c7670c4e18cc3b48209045136360bc816a9b171d6c03e81a49b132c3c69f8b1097db274469e89d29adf35ac4848d6f17d9360e04c809b0eba34b421e8d451a5d35ae6b38d6b1b0535be6b58d6f11ad359e6c38d67116935ae6b38d6b1171361e45688af1b0b02043ab8429010e1d526c1c8d311d223ac6b488cc9acf359c6b088a49acf359c5f888949acf358c6b388849ac736046b188729b0321ac4368d7b9af61d5c1fb875500b21d626bdc05d0eb135c66bc8d7112b935e64a78d4312a135c66b88d6f1ad6252c49c8d7f1af223b446a88d7118622dc05088ac9af335d46b88d631ace2fc46b58d61129635fc4a689351afa24844838d7910e622146bd8895114a22e26bfc93b12721eac46e4d7d927624e448787b11221) (ReplayFast.packedGroup 6 0x1d5a871c0290ea943860128754a1bf15843ae50dd8b1a1d7a86dc54d0eb543662af875ca1af15a43ae50d58ace1d72869c5630eb943462a8875aa19f153c3ad50cd890a1d5a865c6110ed143266a48682a18f35042074d838122360a862c5e50ecd430e3078768a183184c3b450bf8bd61d9a85ecd4b0d9936de8148db6a17705c43ac50b982e61d6285bc16b0eb142d61008760a16707fc3b050b186b21dba857c3530edd42b61ab876ea15707ec3b050a983fa1d82853c37d0ee142962438756a147120c3ab50a189161d5a84fc54b0eb542762a4875aa13703a43ab5099848e1da284bcd4504c142560728756a12700ac3aa509180461d5269ccd3907fd423e2f48766a11b178c3b3508b8bce1d9a844c5e10ecd3fe66928ff89bfb05646fe5087830a149c3ae5085824a05aa841cc5d1a6142063048768a0ff020c83ec039017541ee3b783b11da2404a83cce2307a63cf43aa5077811e025c6964ff18e9e1c8c7f88726a0eb351432650738e1e1c443ba50718c5a1b84391506f8ede0eac836c33920313fe66888ff8a0d715bc70a84f0a0d3145c7864d739ae621227e8cfd113c9419e7e889e6a0cb3f444f45063946e28ea830ca371479417e51b8a38a0bb297c531505b94be299282cca5f14c13f3e7e78a72a0af3f3c53a50559f9e29c27e6cfcd16653f2e7e58b5a9f933f245c14fc79f8e2e4a7e2cfc51735414e7e889eaa0a33f444f6504f946e28fa826ca371481412e51b8a42a093297c533504794be29a2822ca5f14d5410e7e78a76a0833f3c53c503f9f9a2cd281ecfcd166d40ee7e58b5ca0733f2c5af50379f922e1281acfc7172940ce7e28b9ca0633f444f7502f9f9e29ea7e1cfc3179535e66bc896c9f373e6c5dd4fa59f4a2f026b8cd71130d38262bc8e08a05b30f461a80c0a05716f42dc8515040540a619d876ea04f0c6c18f8d30a04b010402185e0a0473d5c0ea50218eae0a8406680e8a03f361421280bb006e1d5280ec4b70eaa1d640298e04a03712dc3aa501986aa1dba80bc75b1b1601f40d680c0a02b0f4c1ef875500f602ea657c4eb195e13a2809c34f0edd404628684e89fb31d6c6c2841b1fb20682807c3d10ea940361eb83cb0ee9402e6bd805b090540266888d32a00f13c470a81e50eb940160448d2c9b2f365c3ae500382de1d62800c33d06b53ffe35a8ffd8906121c67b8e6a9ff707740ff4ff9996234ca7fbc4b709761d543ac805302d93fd628c85529fe714642a64ff18dbe3b527f7c3610ebd327e64e8c9f1cd93fb607a8feb80fa02ea7f4ce65182637ea7f3c5751de53f9628b85529aff01dc6bf4fe3980234b27f0c2090ed13f7e22c84611a5d388625e8e209fbb045c0b68c1b00513f6e25c84b31da93f560c38fd49fb304943aa4fd78a2614340ff4fd5822a3d7a7e9c76f05f60d3a6e7c231046a1dca6b7c0fb094e1d5a6dec35f073d357e3aa80230efe00a26bfc115031606aa6bac1250355359625184a703f536060688d2c9afb38542b34d6d9ada23926b8cd711af335e46be8d671b0e35845f88d631b0235946b98849108635d44a389391b96029c4614d7d9afa35ac6ba89471afe23926becd751292375c4a38d7d123935b66b68d691b96239a6b6cd6d1ae621246b28d811ac62fc46b08d871ad223226b9cd731abe36ec40588091b7a206c3c0881c9aeb35d46b78dcd11ee23d46e7890f0f5a24427e8c75913c23dc44f14fcf94de3d0c5364fcd965e35145984fcb8ee23f2c3ab8b5705622d627e5cb591cd22d5a7e4cb7f1a962e027e3cb910dca2e3a7e2cb971a9e2e627e1c77117920d8c5e34f9b9f361dc27d2cfa50edd3f060bf81a49f7f061c0d14fbd9dde0dd27ddc3d3096e13a27dccc491a593ede55285c5154d3ed604980950ee53ece092816c9f6311dc23c8f409f5f15943ae4fad8ebe119c2908e6c9f570f4c3aa4f9d8ebe16447ce4fa99a9234ba7d3c51d03221d727d2cbbd06762efa7d1c5530eb53e865e88bd29f3f3a9c3ae4f9d8a2e39b2752c11b1d4a1d6a7cdcbb71dde2ee27ccc5171ea93e5e0eb875e9f2b301c6964f938ebe07ac0c881d69f23153c2a88d850fc238b27c7c131026e34c27c6c7270fe21cb27c5c3131a61322e64587749f130ed43b74f8792e2132c4b94f85898e1dd27b1c7591ec605c27c1c7690c1a1fe43054f8187761d527bfcd651b013dce3ab80531ee53df61e883ba9ef72a942ea8aa69ef32adc55c821d04421dca7bbc5c30ea93dbe7b78f409eeb10bc2198d2e9ee7022c7714f7182fa143c3b04f6f8ed21f7c3094f6d89fe05543af4f418c1a1da27a3cf471e813dae3b8829d06e93da619487709ecf1d4c7b2c62d0d613d8e3ac878902dd3d8615b82b91a593d7e0d3875a9d4712dc7514f5d80a6045c0b54f5b9e32025c05e4f598eb601dc6fd4f57819203346964f558eba16442b685669ea71d7c0e98c0703ad3d46099812f1a613d3e1bc87709e333c2405d879d1e313d3619c83509e9705fc0c885529e9317bc2fc87749e8f07b42ca875e99db1da46768cf30c253d1634286990d693d0e0f481ef0ec23d062cc875c9e7f016c0714f3d811e01d40624f3b8cc619ac6974f3981a639846964f378d6a33743584f358b2616e2799c1d50ebd3cc63ab80e50f42039a797c075017d3cb63ae819103813cae12187689e5309fc3b74f278282))) (q (q (ReplayFast.packedGroup 6 0x170c3b451398ffe1c9289bc2151cdd44d63128768a2671d4476a8726a2531d7c1b18fef225144c63af8dfd21b944be57385f715c9443e5648ac5221e2b7456c8af315de361c6f08b23164244446e18b731b8d44b61a08f009fdf16447f7512b9af643aa894c51721b933be84090c319a233bc6975127a0524062892c341203134768658d1d2101448e3598ce71b5932fe141876e99271da439490c12102324c65f912187e61dd26b1cad315d93f165698ae89aa72aac55d4dc59b8a2b026abcaab1581415682a8d56a08341046a95061a0aa354a725ce4b20c13f1e5049060a0bf392c82f4e8f9412417a7e8cfd113ed3a2674489a6a07726344d34e7f931a26b282cc96512ed37664b2897c9ba337446ec5065a0ca37166e2905920834104748ce911c97392c73f903b207340e4744cddb1d113e467c887569bb7376c7474fff9e6e3ffa6edcddb1f8e35b47e24ffb9ff61d826b9cd731ac5444e6b991129acf35cc6b351159ae64452832cd7320c937166b98dc4a0b335cc82c50419ae64102748cd731d21392e6b98e4a9cff35cc73f503b9ae640ea81ccd7320713a266b98e889d1f35cc7474ddb9ae6376a7e3cd731f8d3f166b98fc49eff35cc7bf50339ae640ca6b6cd731ad9445e6b991169b9735cc6e5511f8e2a176288ec71507c5446e38a83faa2331cfc39e4d6b8646086a6b3cd671ad544566b388fea22f359c88b4dcb9b964452889cdcb22253dfe7bf88faa06740cc47d4d639ac623ea88bcf7f120144568198900a227358c4804d6d9ac635b27e1cfc3179d3e965d68fa49b832eac7d25037a06e2e926e3cdc7174940f681e8dc09ac335846e05111a07a2daa6c4caf91b11372657c8dc8a21f2bdc6e4510d959a2b82885cacb15c141165668ae29aa3354455a5053a0a62ad2825d04b208940be81790449f9f412c7e75109a05e3f3a6ddca01143140d65008a1a97db26dc5f64d719ae2267a6ebcd71133937366e68dd69ad735ac81a4f7f9efe23826b1cd6311c140ce6b190329b7f206c6df4bf1903a36fa6aec81d1ab93f267e48ba2a07f40fc5f84dc1a07e2db26e1d03f16cd3f367e68b6497e33f345b44d639ac623226b3cd631acd3dfe6b18f7e9f872f147e14fa597623e9281bcb79206d371e5bb9036a07b2c9c81e4d61964a40f26c4cb0d1b1137265858d889bdf2c246f74d87960e37ba6f6cb051bd937865818dec9bd72c046f5506795fe37aa832d065157937166e28aaca0cb37145544d51952a3542829ca931aa1356e5488d5aa0a32a3c6ad4d59951a3562818ca8b1ab1355e5448d569aab2a1c6ab5059a0b235526a9ca831aa937166e28d52a0b33714542504594ba41127e7ca5b2089411e52c9046a0af295c823504994aa4122821ca532091416e528905aa0bb293c82d5041a082417282aca4b20b937166e29054a0833714526504b946a412a817ca3320954136518904c9d1728bc826504f945a413a749ca2b209d41865149060a0c7289c8304e919d22418a82fca2320c537166e2905e9d2328946e2cdc5140d392e5058dc59b8a27d273fcdc513f12fb64e78bec9bd327346f44e7d939637a26f3c9c91bcd3f2e4e38de69bcb27146f24de39386379281dd03b1bc53f464df8de29b8b37147e8503b938237166e289a4a07326a46e2cdc513153a264c78dc59b8a25d2747c9791b8b37144b14ddb9b8a259a6efc9451bbd37764a18ddc9f8f3f1c6ed4dd9927e376a6e2cdc51bb13f1e6e289409baf247c6eb5035923a375a6eac91b1ba9374e48c8dd49f8b3f146e94dd1922a374a6e2cdc51ba13f1648b8dc59b8a23e26b6cdc511f9359e6b38d6c9b97372c6b64dc59b8a237a819c8e31b8b37144634f7f9b8a232a6b9cd731efd37c65ea8df09f372f5c6f84dbf901236fa6aec80b1b7d3e967d28d5d1f3540de81b90329f933f247e25037a06e40d27e4cfc91f8d40de81b8e8e9f933f24744503796fa40da7e4cb7b1f9140f681e9038a07f40fc81d4fcd9f9a3f2a81ed03d1cf940fe81f8e7e9f9b3f34725503da07a2d2a81fd03f16913f367e68b46a07b40f4748503fa07e3a4a7e6cfcd1d1540f6596903ca07f2cac81f4fcd96523f326a9ca811aa54116822902ea08f411c8205049a092410a82dd05b20ad417682e8fcea0ab41545249058a0bf288482f4bed97da40c26f4cde920a1379e6f390529bcb37948324de39bc6419a7e8cfd1137a37826ecc93d1bb137464898dd09ac7358c6c34dc59b8a37226b1cd631ac137166e28dc69ac7358c5f84dc59b8a22046e188471b8136fe6df8dbb103d441e3378766a20b09e43ae907704e634b40c183491e0d440e1ed83df1b0a02ea769ceef0ee13e467c8875a9fff3ffc3ab4e139c263b4a71fc4e31c7d383e1538e0ea10b42143ac507987b641e27ecc41d1fb1407e20e901ea02b0f6c80a4f5d9eba1d62778cef10ee13bd608d8ef4a203014c3ac4f359e6a1d82751cea30eb53a7e74f875a9db33b643b04ec59d8a1d82722cd4b1c89391e72387609c9b39343ac4d8f8c5a363a87fcd7b07f13c16782876e9d633ac43b04e999d32369287ecd49053134d669a8032a1f7353c18550f983b21d7a87bc1d30ebd43d62c7875ea1e716e43b04d3d9a7a1422878c5b70ec134ee69d8496a1df161c3af50ed8b121d7a875c16d0eb143a61158766a1cf0d3c3b750e58912) (ReplayFast.packedGroup 6 0x3da480b87591ee2383c9378df7216a3bd40d581830ee20a841558d2d0682406413a8c77243d49c67b48df7216a39727b4cf690edd383e03e926f216a405c3ac81791ee2383c9388e230ede364c7b4925509d247840d58183194a1dc2938c0bb018a30ac83b82a10ee1383e85a8df70ede3da472e526fa4de15ec90f876e9e4f230c79388c4a4df37dc85a807d24de1dc472e82a1055641dc8cd80c10ece19bc70785ad03ca3652937c77106521dba936c77106c6429a724ce151c9149ae5528211154d408e811875ea4bb1b9492e52698502439a933c771055a3972932c08f1e0d498e7a18d94a4c3473c3aa525f9eae43da92ed1d121cd496e05d80c5186e300c6965117811639d26e5cdcb1ad2445a92ccbff1e0d495e1049090a16b0ea43b84ca585420aac6965017a02e32946fb90b50ee21dbc1948c772155494e25586b098ef1dc472e84ab1df137de6fb8770a16b1dbc10187710652429c3388385203132961d48770994332846528e6ca02f405c10187711bee42d403e8759023642ec3b783291d7206ac63b8c1923f20e14856501787521dc28dbc2731a5942d63b790b500fa1d643b883b106520c6410191b70eaa473c80b850d24a613a492ac6e123a2483a929d1e1203a39d280bc76f06520ec403e85ad0b5615dc80b8287050209fc7b38766a4a3478473a524f9bfa43d285ad0ab0f7242d2926d19b018a1d9c711862d2111492e1e99088a493082c3b3524785420aac83b4f3f855a3cfa922c521219d490e1408fd2a48333a491fcce71d0147e617c91f89d4b1d6c09091f51d4948f635a87fb0d6d36ae08c8daaa3cf479c2785199a3321d7264dd0a31936429291dd09f0fda433a91cc75900ae421291bccd519c63f7a70bd027074147ae8f58e169fbb1d547ee8758a46b160484f51a58eba0b0415f91a4a4671d742cf92318ade145c70b513f85e644fa8a2c115228948be17983351e0146363af818d231948ae3ab83f5245548b63729012a4574614851522982a63e5a913c20f1c8945be18a916e9c7f1d8471f83ab243e42a48cfcedf233d489655c87bd156d488e5528217154d488604181251ce945de71183d322ee02ea90fc761075648760f290a8a4370774854521989663e8a901d11511ee23d42329202a42f1ebc0ed521591ee118c47a521393f628328dac973236a25c2908c9a31bfa2682907c6e5202539368758e4d029e34c2906cb6116c6482e16082bf1a59479673a90e723c247928b7c2f7065a049c8b7520991860264462520391ba444c90188c2a40f2b9c3e08ae49c431b7c71052059c321ad2901c8dd2226445446288f51cc2478a900c75b024639d28ffcaa50b9a2a9a874d0e90f76395a8fece191dd21aea8fdcae715ca08ec1198772a3f30bd469851f78eb6046c73a51cd808247328fac7f3213d47ce36e86df1a6547c64b98d9112e147be1a08f0ca3db2ae410f8ab6a13318cc31690990ecd47ae2b7875ca3d315bc8358e1523cf1f8c27951e58dca47728f1c4371b05405e73a91e101ea02ec80990171c461b948ee875ca3c345ac3ac51df89023b8a8eec4ef0fde13a28edcc6123b331fc69851d79dc61eb407651d589e613a436f8e14a3a713cc3f884eca3a30a043b351cf87a6388c3b391cd850202ea8e5c4b9096634ca8e4cd33096641aa80dce230072406c27451c795ce08e457251c5a0ee03028e1cd491a5947064618437118946fe83b8e86a37b350c81351bb824e34c28d9c4652365469e3b48623234d46e60c18f58a36f1d640299084a36b36446a78e4ea3673ce422d91b19a8e34ba8d7c09b1a593ea621e8fa91a5946a626891a8a35b01f477151ab8b9a42228c2c415084e34ba658c4b5196213ec27a918509dd43f615e90fca2232b1456c8af51b0e2c8c8888dc716e6370c5908de115de2bc45738ae515aa08dc55f8d2d1572088c55b4c9d99ee32728d4c4cf1a65469e2e19080a1331da484c8f2b040a373a8d2cd2d20ee060c78351a3830a05fc7364dcf812a024c6e79076a3432ea48138ba6a33f078c3af519d80f6406c84e519b81821e3c0624ca3994643928ccc1dd0ebd42861fa90a0a32f119422d8d2e9c5b1064716519589e21f6427551939a96409a8c8c7550072082402b8e3aa31f1d7c0c3918d829e3e5a8c5cdc11f8546268ac8dc0a30f115422f8774a30b0f243ba5183954a082c5535181934605544d0517f8a2218c4391517d8412015c848517b8ec23d0c1d690a8a2f31d6c28c84b321a145de0418754a2eb33dc6974f8589863e127aac4c3098e3b1a894c75d0ebe44a428b8ff91ea945ce7b887589e5b3674796875ea2e31d5c7ab909a9c5f38bc20e8756a2df081c737516d89fe13f4699516b897604a43ad51699c32386a8b3cce91b5945967a18f0ca2c72fe48b0cc3d1a59457e0598e74a2bb189c8914e2b883a10847158756a2b727c47d389f2a29f2b9c572914f0be21dd28accba91d5a2e9a8abc973026a25c28aac75f029e063487c4e198d3a3862793c09f013a34b2727ce4f1e4d454e0558f069ddb1da402b8eeca2a323dc06788f4a29f2b9c2fe8ae49c371adc3fe86b29ddb3bb43b45139a2721caa64ecc9d1c3545367a88e9aa29738542755149982e38928a3cd7b216d45160c08f5ea2873b5439651418dc2382289fc33f1e0144f637d8d32a27735ec02d80531f02)) (q (ReplayFast.packedGroup 6 0x1dbc33483390e9a3c0c89c4cd388561dc43b4868f1a8a1d848b592fd19a641d42e885bf0eaa1d9c092812b022e427c3f9875d0ede0a04980921f094e03d485186011d79334e3b4876125fa10ac3b8868f1a8a45ac33286690ede1d9c669909f0fe61d7493c812b022e487c25380f51db647bc980874f1da94c063ae876f067248bc0f28f0d1a6241dc187835d25ff4aec7a74ed58ed2189c3b08d450fe61d7434786b51daa1d743b78339245e07947868d3120ee0afc63d4ed58ec21da47f881e51fad47be3ae87610a4a147c3af81dd2166056c87c80d51e7241dc8f74ff18c4e3fc437e86fb1daa47cc89c52798fe61d743b08755243e129c07a92ec99a7199c3348cd3085635148b5819f033a049497b875502ca15bc1fa90a71cba1d747c08c4307aa49e297ec42b0d1e45ac84e819d024a1d541fa85d11f0241d41e883d50cd23fb405d84a725d94bee3b083b301fe42a297cc7690d1e04943aa83f50ba2189c8404f7d8ba23df297bc68f198e33143b081251aca1d5485580f524554b5656a8ad725aa2b4297ac76f06723c8478452f38ede09fc8364cdfa116337c8445231a4621d7296bc1eb25ad4bc63aa842507a63ada5f9cbf30ee54bbe97787609c731a6471c52ef8a1a15dc6f952ed884a0fd485152eb823a1d527dbd2231f6e1da2974c49d083a428a973c76925cb128c34686b0a5c73b9462f90b6a5c31d5c24f90a2a5bf1d842c890f2a37b46f475652dd9e860e7a96dc27b0ecd4b664f8908713e530de05d8c37018945368a6875c9c3b33ac70e90d6a5af0ce41d052d5959e48946a950c5a18a1fe484652d38c0a180c8445259980e49626c0c0cb1b014b466f7903d16424b3e6f08ded240e2baa966cbff1a594b2e77790ac99d7435467590d69913422464490bea59305e48554c6d98e231b41d04fe18eae3b8c78882ab1ead398e3b386331cc6189c7f052c79c4602f261ad0e7186a42b273dcb7516de39ec7e652c591ee23d490a8f390ebd4b0e19a90ac9cc323dc73088f4a5831d545f880171ab94afe461809111894a6677486b89bbb377494c52bd81ea040485252bb988630fc77552b99c4602ea95bc5b3020242a28d5d08923564ad610b8754a56304e4698503d964640f46e192b0a3072ae42ef8ab6a447488c8c18754a56701e469652b196e6371a8d4c973235225c286fcc9d1fbe339c86f515b93e227cc8ad85230ebd4abe28f90d0a55b0cfc85652ab862e3972954c4c3098e3d2470a52a79572177455b52a58eba145c86b52a39c9e25c289ac31722694a860298755096e44ea94fc2a5062e42d28f0cd8523c2150c73a529d8b2241bc3ae529b8ebe377e2c883390eb93e2e1878f8a98ff015c3aa51679c6e429264ccc9922ce1aca60acc1518fd432e86586ba97db00e483b80c69eb700e47ad50658ee20d741d08c75214d443e04180c6a0570dec3b85203862e1d6294ad0b9252a42da88bc75b024a445a8ffd1ff240538fe71f902b221d44468158e3f222140fe815903ea4c349848ff90649d2349848ff8e90a07347fc93090389bb749848ff8dda9baf375c5f64d73a3fe35ca889d1ff22253dfe8ff8f7ea06747fc8194d6da3fe35b26e5d1ff1b9537669308dd89acf359c6ef5115a3fe44526b0d02b1ac1371693091ff1b89392e93091ff1c9540f6815903ca06f38fc81b5059a4c241626e3ce3f1b8d3f2671f8fc89b8740ac6e14fcda0563f32744d1ff24c23a2282fd26123fe417a820d1ff24c2410294cd26112d14a5e930896a9af335e44c25117a22e1d6a94acc79183234c2928c4b724a13a7e3ad856f0a2e3a7a949c76907ea469a948c1250eb14a3e198876ea51b36142128e74a517129c2518ed89b1715ec2bb857320321d7403e8d8b036603026cbce151b22365a944ceef06c6394a925c7670b86492a943ce23006e13aa942cf431dbe435c7368ceb1fbd4a0e20e8571219d4a063ab8fdf21c949fe31186b89b1b1d6402b8d8ca16b42d43b8527d80aa0ab4771527b8bea17b43ba5279a0ee02fa712c3f5214546ae3b383d3235531fe63f8e24a4ef1d6c1948f5ea4eb109425b8554a1db1d7c87687f521dd49ce6bd90b6994b08442e287669b272b9c2fd8ae4a4df3734853512987360e746318dcd86ba34c2865ccf3219535de089811f1a6135c62df90749f8b481c7e24e0d855a3832843c189210e1d7a6ebcd791bae26246b889710f6e25ca6b3d1ff1ace24444878d771b99481e57d920715f940ae5a1902b0ece32fc5a2502b968619bc5a24e3f974237dc5cf4d799af249864af91e112c147fe42291ff0ece0f7c42151ff908a01144214d71930635c26e6d1151b99460e8c191ff0ecd477e6bd91de9ed309e4197906ea16b0ca472e5211a30248443af5017a02e37dc85a877105623974194876ea02f0ea43b84e0f87a63e0285ad0b51c1e405c37286e121ce1dbc1408766a02f383c80b875902f23dc47b4875d1bee42d43b792610aea1dc485392671dea1da437d87ff0dfa38548ca84f109d61d540458e651c7e07cc2558fef205549863ae8df700fa498473a81ab0ade1dc485392670ed21bec3ff86fd227241ac70a84b31fee13ac71f8e3d039244a2930d1e1024a49848ee4e0f8ee20ca43b752718f7e42b2932c18324c9402637d900922713da603e90b51ed21dbc93886e5067242b2938d2710ede) (ReplayFast.packedGroup 6 0x308c7118e54a53f4a7c3b84ed19da21dc2734ce6924561d5a76ad08f0fc642fa97bc187035539de00680110ee541ce07a90aa9f4b35ec7d24cb980ae1da2803c3391f5d3e9673480e1214546b65689225159d32c63708766a51f4a3c3b783a50ee13dce66c8d2ea51f4a3c7b9876919621d5c3ac805b0eae3fb43b892670f8646b2658cfed196245cc25190aa9aeb35d43b84c079bee49b2658cf730ed2151429f928f094632c26bac317054a3972704c77125121f0c9364cb19fda1dbc3b88759062e32c472e829f0552127c704925504e60a042748d2d0ece0f4c71180771ae92fe67f685a725233d0c8544f77988a365c7bb8c2b0175497681490d29f0317543aa4f738ede1dc41d285470a8a4a3c7b98e5d1f024a3c29f85450a8e3dcc8538e5d24ba310c3b78fed1c1209e413982811a5a1d9c03b86230cde4a44855917317f21d62948d28f0a7e14dc2a285470ee21dbc7b9926d1cba429c621925d1c120a043b3866f04f209cc3ac87670c4634b403b8fed25222fe637084e92496388c6bac75524b635d2948c4a30eae3fb42d19291239a1d548e792a09c133fb48739019258e1b946d7525d9fda12ac8548f8124ba0e1480c525d9fda12ac85591730ede497485686e50f7e38243b3525d89563fb41c290a8a58f388c963925d17f202ea959c08d256536be274928ba2e61434855525d9c464b1c05d8c3d20093dce6fb85450a6e14fc94787591ee6189c92e8761020237dc3b8862724ba1dbc9458ed902ce36bc24f87571dc60aac1508c069b5f3b640b281ab02ce45cc854876106260c5c92a84e9239e388c71d80bb018a369490f81e304f20a046018c1d1b5e36c46b58198a4bb1dbc3f5850d20e249743914c07861e0c4c3b78ed922e6059c0b281ab180e496c92a8fa4980f1dbc24f91411e221d9c6038d2d186a1b9417984e91a6230746d3528b8ee21dbc75d875500fa189c18b8df70eae128c3468499251612841fa8761215242048b985d324aa3c7c27484f10e520f248038cb926013dde6cb8e54a2770cdc80c51cd9e221d5c7f08d2d019639b27b9c76f0a8e15149478f810eb232c425584a30eae3fb403e8f73239a3b8c3aa8767239e44ea7c0c7710eb2046c65884ab09463e043ab8d7b1fda01f415082ab1eee496c0d54cb18ec204049644f818ee21dbc25584a30eae3fb403e82a105563c440d58c071a5a40b6816827320313dde0208f770ecd4a468b99290992b32543ae4f779c4600dc7bb8f80992b10f47d752919e3a4a4485b5025806e3ddc81253018ed23d2438d87011e820fb43ba521d87524872965c47b1dc53bc63b883b31de144d689a8722a3df0c5c3b44e55818a30dc9664f3d9e7a39526cbc0371f4b388c2744dcd87360e741a18dcca133189c84c4fc99f923e926bccd7913354a5e6bc89989acf359c94b4eef9186231490491e30eb9458634d869f0ee935be0c8817f213d48ae15887709fdb03dc3ab84a502021d82804c6fd2011393672687589d4b046c7524e0f9fca1d6a976d2ed0ead4ba697487569d5f3abc3b0527da4fa1d5a941d2830eb545de1ed9176a28b45143ad501b8082406a7eacfd50eb5473e1e891cea45f48bc3b75243a4861dba895d16b2255451e8b59146a0f71d5420d907a99a7334c3b74f7d9886429a669c7710ed21a3c6a28cc7198a1d848b58cd30eb604943aa83f5230a17447c08f7d1c1e0f543b382811fda189c840922b1ade4582915ccc7198a48aa8b0c31906521d841d880bd01762fe485a8eb9188645827b8c36506fd45868b09018a5f3320485352799f4e3e5a707ccc7198a1d541fa91851c1d4bf63af81e306c23e5a7bec75507ea3df283dc3d10eaa0fd47c052fb8e52201c3914cd38ee21da43b08cd325f641ec66a92fca0f71da43b88cd30ec21a3c21592fb0ede0ecc8b5907b24f21ccc97c80ff25e209fc7219019245a05947b88f6b09d238241ef8f19187a3c2297cc7b51c8541ee3b4877119a61d84347842b25f61dbc1d9876704f641ec3aa85d120ea1ccc7e992f8a0f71da43b0868f0ee210ac66992fb0ede1d9c13d916b024a04ac08e811720f60bcc6988eef0ebe3f94768906f0eb93bbe1878d4f0dca1d841d983671e9e429c1628eef068a3b6483a90db1ee2173c7d38d9709e141ee8b5877119a64bec215876f0ece09ec83d8760a5f74bec3b0856f03ca1d72669c7710ed21a3c3b08cd30e6633643b783b10c4e47bc08e87b51aca1d5485583f525da420406f83191cb947be66991ef0a561da43b087710ede189c1d88cd919aa1ccc3478d450af215bc3ae92cb1d7a35bc24c84a11aca3afc0b28f711e860774853926d1cba4c0486e8e6d0e9e49546218c950d763fc489c90770d4632c4839875519120a0478452cb8eba1d843b783b10e66079419c906f243e4b2c83280a918ba39dc607cc0f18ce34c28f7c7690ec21dc43b783b123de1ed497b51ef99a64be63b4876f0ee21d841d892f70ede0ec4399925525f14bde215876122d63b14859875f03ca1d7497b8fe4a5f31dbc1d887310e6610ac6a2916b02ca3dc4853836106be1d7c97c875d03ca0ce48379077259644148348fa2a5f310ac8b587690a2e41ac7d186fb25f1334e3b887610752334a93cccc719923ba46b8513d8dfa44f2980c75f0ade1d843b4868f0eba07748598ebf1ee2189c3a78ebd0d6a)))) (q (q (ReplayFast.packedGroup 6 0x4242836d06d1b0a10743b882a71dc603e43b0875326d53e76769832921a14dbe7fc84f0a6d74dac7158758a6d741b46c2841d0ee20a9c77180f91fda4bba836c76f20da38ac3ac529795b22afc57a9296a0db361420e906d1dc64dac3a980f50ec14dae6c2841d20da3b8c07a8fed25dd41b68368758a6db00546d24e778e5236941908e76995f1c8c657900909d541b683687530ec24db407a90a8a4e349c480c506da0da1d74734862726d610843aa87e70846104c9b78fed0d621ad49b88f370cda19c42208d2f0ece33dc7ce936d216648bc8b9877106c20d741b78e6f0ebe34c480c90e70a2e350c81486e5269e434a7cec77106c23e729b7c413084639a4313936b083a36149b783ab215212ac9298fe10ee14dbe20984231cd2189c20e8d850ec212ac9b792530ee23f867f0867106de44ea836ce690c4e4dac3f38423082641b48b48fed240a0eac19c90950ea642cc3b8917302f20dbc80c90ad0ce21b943df86b90ece38e48a083db073612e425984eb1d5a345a84ace690d6219c4837836f0ee145a68b4875326da42a28b4d36b20da39a4313921f24a61dc4338836f20dd41b673486270ec21d4c9b792530ee219c41b7906ca6b723dc8a8935aa1630cd417990b09cdf0c9417b820f062604ac7374e3f8df61bf4390871f20d536d67698db49e271d546028f129fc33f84771875f1cd20aac15085910a2e4dc48e6536ba6d6104c71f8e6919ae1dc48b4909526c21d6284acd470ee21d4c25587e7083a36148ec8ee3212a0b1c161902b0ede0c9c7ab875f1e6a43cc6ef839ea2d3104c71f8cd70cc2351c3b88e6926d61d4c255862708421d543f3841d084636148b48e1b2246326471c92df07523d3c72990e9073e0e7463a8c690ede34c477583270eb21d740298e33212a3ebc7ab929aa5bf1dc43a984ab0fce10746c291d9212a1dbc1d2902b073e0c9c19c8f570eba4b7c3af4e3f9c7e1dc49b993610eb14dce9b58e3f0ee21d4c255862708421d543f3841d0846104c6c283a90d6a3cdc929920526e238e4697866d08820e7c1ce8cf70ede1d9c19a8337067240a43ae8f9d26e607dc7ae87590eaa014c7995373883a36147f08e2b0eb14dc635a8f3719ea34ba71fd36b09561d4c9774f3399ea33dc3ae8f9d1fc23ccc8158e3f21293cce67a8cf70eba3e746a4875501b60ab41558efd19da34b47d782110b223ccc87b8c091c0204ac87051d99c561d627aecdf7214e3d8c7ae832523b14dbe3b783a50ee14dae9b5936d8ec20eac3b7536b8ec203d485453699592411481e536798ae31448b99027a04e1ca2874ce5318be3d3a6f0c325214d304e0c381da982330446098f969c7f0c9c7ab51698e9e45a2902c74f2409401603b9004a07b4d2c5648ac515be2bcc6c38d89207a38fc59091ad1bc131be63790e89ef7230c3d488c4a5474a8c4b9529795aa4b469a592d0a5b3128c3a985bca5a32bc49684d7d9afa1d72874d0e90ecd375e6bc89bb1bad35e66b38d7912fe4b643ae92972447455c4c452d99ace35e47c3897ea2b7456c96c875a9f6f3edc3b392231ef61da29b2c66f203136b634e8dac9acf359c935c93b1fda24e2909d34b0eb6456c50189ab1bce27f45088e93208640c45588e3f155e355482e903b20c637949094f7b9ef649ac3aa52838eb6145c941517da2fa1d527fcce151ff2347c3944f238eae01ec7914ff58eb612cc7fa52f18eaa12dc97853638ebe145c7ef8e6ca6c303e41538e2ea6bf2fc400c8d5ca6bb2d8471c8b62a6b711a43af5359937246044d5522595922b7456f8acf244a2b0a79dcf3b264e34ba9abc337073d4d3e8048722a5574aac3b84f61862e499a7a4cf491e814ad62e692b4a6972c743198b1aa68f4cec3aa5355a6aa1dc41d693470d5a1abc07f862d0c66189c3b3876904fa0a949a582c91ec21d6418b8f4f06c20e2c9a7875e9ec31dc41d680ff0eba07943ae827d0eb61dbc97983391da60c9c7908f611e1a3bfc5f680c10eaa108425b90daa6ab1dc49a3875b01fe15bc2bb921d0eb94d4e17d9340a68f4d1c3b753518c461d9a9a7d0a90b224c529a6d33903554d1e9a38758a6970a6c15b82c8a68f0eb49a353499bee49b29a3d29f0c4e1da29a2c50d0ae616f29a1c3f523de1d629a0c62d0ecd38b63ab8d851c5945363ae9077229945ae8b58758a63f1d5c851931f1db548063ad80832401378655f8de115b62bba68bc6250e52423468b913ca67f0d84853533d8dca439a99dc75700f63b8a90dd21b0ec13a763378e9ca33f07948cf4e318ada38c28b1c0bb22c602f25f9c76f05024c0a795c7691e563c541258bf2a6730ca43b7533786c60d8473653358d0e39aa999c0151a613e7e0f28f9ea66338e435c532f853e3d3a996c6270d614cae3af92fd06c2057c7a75329896612e489e8d330e5234866928d2121b94c9e71b8d70a64b2ffc77d53239a5243d2990c27d20fd4c7e3478fde9b371d746cd8f511c9e13c298ecda50f0a438298dc2bd07314c6614f8768a62f37dc7a74d359a6a1dca966cc4918724b3298ac5bd21e645cc1015313a2e642e2988c75d20ee3c1a987c03701754c3607a8df4a6171dc41af829d1ca54c2621280370ea94c1e7f681f521e54ac609e92b0a18b43143b35305884635c2981c76f05f63c02890c3ed224144d66fb9134a5934b243b0522b9852) (q (ReplayFast.packedGroup 6 0x42a2935d26b0ebd4c9e66293269fcb3f943ad535184fe4d42957d2af0eb547668ec8760a6cb3b4c9b250b1a1621dba982c66b26093b46768875a9c5b105c716533f87524cfa789d21d0ec13da67b4876ea56f4e7c95b5387a70e1dc2938d2710edd2fee5fd8f12a4572fec915533d9da64cf276aced50ecd38267698e08a37346e43ad4f3f9e7e1d5a7dece691f79301e7698c069a730fc469c53b7934605644d052978ece2b448f69296a76728344c893b2a32b19843338d2ea5371b7c25e84e8a44b2b749128ad09bcb379494d53af8ed24ebc8ca5207a2d6046c2764d879b0e3f82828d051212936267e88d29207540ce85b8313252938ae56a8e2a9fcb15c47f24d69a71640ea7bfcf7f1ad240ca6f1cde3212937266e48d89240e2bca8e0d1c11a5e4ed6461843d11894ece4d5911aa76344446e053a78c5a4e9a878c7f721e1395672a8f109c9746846a19158a063443498351118ebe2914694905d2221477e73491de9bc7415c828539da73a4172807c125201d4e4e6b99392a75b30849d653738dca05248084d559fa241747478d5520c24dca9a8ce9d05024d4435d50599fe21da26dbc6e107a6477288cd1191b6d49ae7008d3106d63e5a6e9cd791cfa3cd492991151ba649ac4bd8997135e3f2c70d8a1711ba3dfc6e89059132626ac6f1929b1426413482b9051212a40ec7e88a0f209e410c8188d17207a4b7c6aa905d20c6392c9048a1ca7432bec62093a0a75f4aa47b753919ba24e4292bc03924ad4996932875ca75b09cc8e253ab8cda3d929d4c76915fa47ec81e53a78db61c929a5cafd1b9246846e08769241a4d2a9d2cdd324d5423685f87db21194e8e9068d4526b94e86572903ca6974dfc9a58d309ca31f5c72851cda39a41629cfc7710ede0ec43a98760a73b418c7abc9ab223628327d4c8c3118a026c7d4522986ce48a2847cd8522d61f848be50cb8b86432c8478ce51a5d3c5e3b78e551e2e3d5a9cdce192479395613982791ead4c3e987803704f239526d6cdad0d653ea646188c523824afc7d45399a41a35049ae53939ba24e4a9cbcc091a594dde3af81eb26ed4e566fb8e5ca71f4e3c8305393a0c24e4682c938fa0da3a3a6ead26b1ba63754488938da42a35ca9c5cdd120b146c623491b11b014e2683092ce9ccf084c7335279a4f21d7a8ecc17921654e169c287590ee247643b48d85083a03d479f535786c24d5a6e1d3531b8530b68568c2d1e014e1e72887d31e9d4e163b084ab27071d843a992eea70330746d2537f95fa1da462b91c7234249829bed04926514dee4d1815113414de660e90e0a6ef1d7c9ba9022a22340ec6aa8fd125be3a3c56290612221312e6258ae4a6eb063c6964f33a1ee306477d4f5d9aaa4dce96f8ac52425497e19a83371c02497a6ddd29b1bc637944dc91812075498681e8dc0a2232b7c9094ddd8eaa35745f8800f00261dca909cd5715b64b54715caf51c554d7e9af87549c57362496852a59a9634c2833d067193134567d78d15254945768219329a062345a694c9a322da268287fc8f71b0223d288dcde3253549ee821905d1c5f40c46aa8d171c5d47366b98dd0a55f12cc9574c4d9892313496e51759aaa4b7a717d2df20794d6e9ad88f4a60f39fc6f1929b141a418c82490311a2e40f496f8d5526c3417482d8a451d1e4604836d03b1fa13f2698e8c1b21713f3670a8e1ca63b4c743aa4dc38dca1c8a967cd5715b64b5457792cf15d645a48338dc319322dcc7e68b71175e3f228ecd1d920da1dc49b08758a0db476483687610ee20a9c3a987611e8e1f9c9838e2f0eb147668ec87530ede1dc43b083b122ea3fb48e690ab02f21d628e6c7590fce47643a9876120da1d3c0f1875f1e8607948ba843f254a3a0468a875d097e44f426184c70ee2361420e84210eaa3fb493e84a909361aac22285170ede0ec431384230826014c7178f1105420aac8e68ccb08d249ec6db90f51e821d04648911b21fd47363aa80531e2212fc3b8875f0a2e34bc6a38d81239a43d469491f31c2a12e46d751758eb247643a9876120da1dc48ba8e6901ea38ba8bac1e50eba078c3af85171e861dbc1d886270fce108c209917519ae1ae4336867108821d9c74092a5205234549388f031f3a134c9944cd783ca1d7467b8cd6a2eb34bc7ba86610d7143ce8148f029eeb07943ae8d2f1eea48fa8ecd1d90c4e41b43f3841d0846104c6c28f4321e6078c0f2875f0eba145c8ba8fed088e10fc7718f111f5e39a435d8ce71a5e11a466bccf51d4d45d60f1875f03ca1d7428b8f430c4e1f9c211841322ea335c330843322b945d60f2875d26e21ad479b91751d4d43ce3b084ab21e545768ae8faea0db41b471587589f6f3edc90952d59f6e4b52935d26b1bb94d2e9a59110a2b7456c9358fb724c13a468ad926b1d2140e693590389bb749ac6ed4dd1a4d637426a8cfb71aa1354e7db8d529ac34d2c6b04dc5a2b649ac6e24d579f6e355a725d15b24d6392a744d26b1d11417e935915b20bd41068ad926b2081414e7db90529fa3456c7e84dd79bae456c6dd5035a2b6375c81a529ba2b627ea96fcfb7155d32669a58b1e9af335e44d94d679ace2602891cd791369386e8ad89fc9e6b456c4ff4d179f6e2ac284acfb7156545a69a58b209fc34d2c59152539ace25fa9a7c6250dc21ca29b5c227044a) (ReplayFast.packedGroup 6 0x391c7f684a31422415c46e89111d2641446b993a5208637449c59329132240ec56489ab1fa2446c5078fc71d1e417483091751aae2b1456d8adf15ea361c9f590ff21a214742ab902309e6388c61c50ff9bb23f8450a8e8b20ae41446eb910920a626bc7e58a111d26410c9948ac9208a2b1456f8dc91fd212dc25c90ff23114fae31390710dc244f43868724a7d34f1435c4e4f9c9e3cb29f3ce23089a02ea965cd7b2595497e7a38ddf24bd4f961fa868d21014f8e1e8803f0ea9416618b90589fe712cc7f952cfa25e4b3a701c7591aee380a9f0d28f0aa94f7e9af8f7ea7bb3b4c99c909ca7b73b4c99c8d8aa7b34ce486751cda39a40ea7cdd2d51f354f5e4d5938b13254f563709134a543063c77d53519c323ba43594faba2d612dc92b4d919a32364283ec28120f939567f48cbf04fe0a0472a87671af6014c02d8fab0eaa1da42169350a33b3fa46c2807d23394bde08c92f6a197058493c5351a6a2188c8e7841921953eae7f480531f564a828dbc19303b54e466ef83a09ad3418c7e38a1f1fa23e1c6b451a99af22854745905725be26bc7e58a111d26410c6ad8dd7221235449948ac9208a37444c889ab22362834831905d22ea2b1481e8adf2426364c83091a92721313629784d321a9486628f921898a33e849cc8c511f854e9e38393a6a4b33d1c3b78ddf0b263c046169259189a46da839d18322b2354c83953d39a9a38029e8d257279f045c0958d30a15f1f5485753cd9dc2471261ccc3318714c3e9d58766a203440403d8f111dc631149874f999f321d729e0c0391b1d42368468766a79715dc25b83d31fcd498e3b386e100b6014c3b492630ea93dde7888f771dc53fae7d3875ea6e71a6434a81eb073d30e661c80c29b17145c8674e498aea39248a54ef38af63bca9e4cc7125c53f9e370901099df439c631901899bf1d9c3b485c307a6492c66f8cee9a5734ac86e4df589b23872931c62524954b6e37092db277141ce6e38dc0a6ff11d49bf5027a04e0e8a79dcd2f083e3cea6f8cdb70ea940c682890309f433e846f852a5a54a45b27f4cfe90eb137166049092a1ff2b4456c92dd1a5a43fc960915b1b8a2b5c7cdcaf11b8d37c66f8939f1f353cfe4d791229ee325ec6b3513b84e644ea7f4cfe91ee23cfc3a9875b00fa41cc0b28e749fd31d6c3b883290edd445e140907e9b2b0a8468bc35f1ca540de604931c9ee33dc479f90370ea61d848538d1724e20e1407a8d949a2f3dc479f8753206e429c933876910021d9c3708d1724961d5488b87589a2f1d8481b8cbf01ea40641c28d949ee31d6c3b883290edd371e6b18dc69e7f1d6c03e8f3f22e61434839d03720e61d8279fc7591e7e1dc47b88d171e7e1d6c3b8876f06523dc437290370f7e1d9c89a8e5c9a2f1dbc68b875b06523fa481b901918c634c41878e5c9e7f1d6c3b8876f065239d48b58dfb222e1d547b886e51e7e498c81b8e69055a0a8415382ab0ed237d47f3875d0306189c69686b1279232fc80c4df58ede40dc3ad8df51a5a060c601875d23ba0f4c7118767050202fa6fac76f04e640b480c80f506821d846fa85730eb94f1e1ed86e123b93dc63ad875900fa40dc7b891730a1a42ac07a87609ee31d6c3b8876f065239d48b58d171fd237ec88b875524c640dc8738cbf1df230d48568f3f197e0ca414082790ece36dc31686e10eba492c0c1833f0ed23dc46964f3f8eb601f43ad87710ede0ca48fb87589ee334c41868f70a7931dbc61a83410dca3f9c3ae5263a06e1d6c3b8876f06521d6493193c91e7e1da403e8e751fda40b485584a31bf63e540b493c7222e1d548e7916b1cfa439c6c593731fd539f61408cb11cf9498e3ac8fed0eb61dc43b78329206e45cc9318769279612ac3b0925527814f2e8b98fed0eb61dc43b78329206e01f473a8dfb02c640b47ca84a30ec249549e04f959dc63c4415082ab1f2940b6816876ea4c71d6479fc771062e40dc3ad876f06520ab41bf836300b63fb403e8dfb1e7e475c0769087094607349318e6ca7933fb425590aaa78f39a472e53c5a41634b41af83a2a00309bc8004fc19f821d6a90ed21d0ec14b76613920d252d46be46188c5257e46ba61ccc39187a4b729e1cf8509e14f0631390170e4531a61cf8c6907394efe73482ad1e81425684a8e169ce70a847394c759e9e31d41d053bd86ba0d7c8a652d59aae4b528d2c38f072e46929dbc989135639fc9db92a327154eee93887669f8b05e47e253af8ed24ebc69cc3cf1a713d263b486271e914ee637290e69bd7349c8f94fc581ea080a8a5d1f32295497e92f875ea1e31d847f690f12619371e6f68dc716e640fc833d0671f8a37aa70dc767220f40a49384cbf997e441a79ad20b1a8238e268bc75b024e0cb473a4fbf8eb604547df5095868634c28b4c279065e406292bd2570ea939f674e93510d52492a6f4ced30dca42b264cc75b024e0cb473a50378ee20e943b74d619ac240da6e3cd611b8d37ae6f58c98a247448c6f44d799af239f27f0d1231cf9359e6b38996a4a7494c4cb52df9ace26526ecd253132937466e88dd8a0ab415496f4def9bde3f826f6cded22d1356e6ad90949ab3356468b4de99bd23cd273ece7d1e69379e6f38e1a9f973f2c70d537f8eae360484d5285a50a1d7a628cc5126fd4c0638b9300a6570ea49955315a62a))) (q (q (ReplayFast.packedGroup 6 0x15d494d8e48a7e3287c50e8f7b1ad94fbe3a68724a59f1da457d92ce9ddb1da418b8eeca27f44fc3b7507b8eaa12f42e9907aa7db1d840f290b2a3131d6c20e9218a54b05449524f799cfa484c71590611d1e3f4481d89a31342055c0a68f78a6474c8c7364c399af6015c8b38768a64b300c9924e518ee239440d582a9272d43fe8309041242a291a7d3cfa711ed355e7348e5c9c8f30d43ad524b8ee24ce49554d55a6864a8e6bd90b6a60f23749049038a76f44549d28f7f1ba2359c7f08a151d16415c8288dd72212414c6ed899313623f2c5088e9320864ca45649045244a26249db93072236471c50692a320c640e46aa4e0da672280a8b6c8f7232e23d28e8c76101fe0eb475753cb9c563702979d2f30aee1d6a9c6d113274a25ec4c889ab1cfe46049c5938d0ebd3d5e8219049148a418c8c08f569c572b1c55f8add1c5538be6ec9113274a25ec4c889b1224628547458de714223a4c82390512236283483190491e2e38ba84bc213010a425a73ecadb15b246b455f4ca39cd21a348f7d1ef1e9d38663ad8757247a1a5470c869d1cd6328c84f51019e6e4a02986c68b261948d63ad8757084a3b9c91a90a2a79b451c84f5235a28e48d272ac75721ca1a2c8a851c58e8639b2810cc4521ed4ab63b791f9255a34c2979c7710ede0e94979530d8cca3d929d0c29f27414bce2b992f29d3b0a7c1bf539582b61d62979c75d0ea61dbc61a92f3272a1d5c19c8e9ca72b431c92c4e9da0323a74938876709464b947b387691cd24aac3ac50c78b5e16ac2d685770ae61d743ad876f186a1dc41d883391c153df67be90b4a24b1dbc13991249c171dbc856901924e2382c3b34c9f9cd20d8c7294d178ee20ea468b4ca18ebe328464f90c69c1709fc74e834b069a3d947058e692729431e7ef90c6a75b4eb493953bd83ca4ef2770c037023a052a9d6c3f525d61d628ecd39f0eba1d4c3b081e523b21d629f5c2a91a592fce9cf88071c2d45463ab8d2f0d0e4a027c8d0871ebd473688a93a525be26bc7e5897b132226ac88d8a131d26413c50e8a0f1fa248248e64dab9a5a4acc0c58daaa71f1d7c5239181271d3d76830905b1eb939463b88e511cb94b9631392e4a6ef1da41269376a30f1d5c8c38f909c2338443b85167a2ce1d5a914d2290ebd4dde3b482a51dd94e4e88993a525be26bc7e58a111d26410c994897b132226ac88d8a0d20c641748ba8ac51af22854745905720a2375c7e79053159241149128dc9252e484c9629392a2cf3f7c8b34f31a56639d27d3d1b311e9497e60d8da498f30ed487352f3a5e61dc278bd05d26c2291c9c6938aa5e74bcc2b9875ca5e70ebc9798c3586521dc264acc9501814b9e1da80ff04053b761058edc9f671d6402b8fb29f23448485250cb8eae3324666841125014e463aa8037002a3a627a3cf47272143c67bd8d72a44b2b249124da99c02015c875500185e640028a5c4b30972452a9c1c50d0ae64752934c76f05f649a2739c7670c5a4232818d05320614f2678093c9029549663a992591ce61b943b8850d1e3e1d6292cc7530ede1dc41d28e730ee249643ae93831da64ce41b9836d0a1a3fa46d485911e8e15b48ce90f11be6128c771875921963e429c1cfe924b21d749c1877125ce30d48568f171b5239cc3b8876f1e8e3fbc87b8f3318f20cd469883130eb149669c1876f0ee244b478b8e731fd215dc6d48f4724b2497c769933906e60db462f8f3321ee3bec63c8fa71a623e74867833f0fc23c043aa8759197e0a0413f8053062e1d9c79887690c5a4b9292fc76f067242b29c1c75327054b9e7f4875d0b2236a29c1c76f0ee20e943af8fe924b236a2901c0b51e0136a62bb850d1b514966739876f0b22377c92c90ad1e020a0413f87670c5a32fc3b883731da63fa42bb919d2406426c7f69382a407480c97353db8ada4f6a896c76f04e644b2739c7531ce5431e29090c69ce739cc2868fe90aee36a2739c50d0eb23d1c5e1876f179a1dc47f48e730ada16447f78597270e3e8415082ad05560e947e18769214e3ae4769832524be0e843a990f11be612ac9bb8a1d22a22fcc3b3917927d54dde2ac9377219e36149d64e739fd215dc3a98e730eb21d7c3b88ee10eba1dbc1938ed3261a37cc25584a30ee2467481093ad238a45c47348e549dc33fa42bb87531be61d74986876f0ee23b841d284ab09461d4c3b787711cba499c73482a105561da49e691011cfa1d52770c7590eba39cc3af8753261a37cc25584a30ede1dc41d2876f0ee2397485382a1248e0aac77093cd279647429e6c76f20320d049e653cb9fd24f2c37087551b2e01ec0624ee19fd212dc80e8ff70eaa05740e8807b1e2139ce3ae87591e8e1dbc3b88fe90b26377c1d28e731e423aa47838ee10aee1dbc3b883251fd24ce47698ddf0b261d741d28e731e423aa47a38f07182e45943ac8f9d219e45ac3f0875500a643ac0e58c1507420d8c1ae836f1a62353463384b922da496487784751e613b8660b87710ede0e947398e5d20ca499c80c9271215a0aac3b48cbf04e61d9c3728c671dc234b47068d311812492c9318c5b18ba43828a8cf470b2e1dc47f783a122f246741568afb0ed20aac15091af054e2dbc2c8875f22a2445452389891f0e37645018a7d1fd21d644dd91811fc22ebc4d78a150ea64e0c2868fcb1d16) (ReplayFast.packedGroup 6 0x3fa43ae856f18021d62601d07d0ea930063ae875f18023fa46019385259a1dbc948924b1da6145c9f09255203a36bc22183db1c363eba6ffcd7b2065300e3ae875f18024b349258c031da61dbc92c8fe90a2e37fc816877125223d843b4862724aa4efc8ef8cdb180e33ec6bd92cb1e220aac1508d2d24562ffc6d7919b281e1d4c3b3850d20e1301e3ae875f259a1dc4948924b1da63d843b48fe90a2e37dc37d86fd180e39746be8e6d055640a46c0901924e23c4465f9262a3bf1dbc76992551bfe1da43138fe91cd23ef464f91df1c5a3b8c84d8df71cda014c6c0875504f230dc7e98cde99b74b343b8924b1da63d843b787690c4e1d743af925925224efc66d902d18023fa428b8ef119f635ec7718f11054e0aac1508d811a5a39b46a0922b26e236bc3a9940e9de31d743af9259259a4a449258ed31ec21da43138fe90a2e37dc37d86fd180e3bc470a8d7d1cda435c8148c9d203234ae65f86b899f7336c3ae90811e8234246938e151c3a33e467d8e6c9a4f349c69553bf99b61dc47f4875d0ebe145c23e847f08ea4c8c7369289180e4efc8408cf91a123f32601ced30ede3fa428b93e11f46300c3aa8fe90a2e37fc83e8767024a06ac9489255203a36bc711901504f2365492d4c039fd2145c9f08dff2522495461b901da5921d4c9a24dff9b0a01f47d1524b98023fa43ae875f0a2e492c8684f77986e1d540298f76a4971d743af8c01259a492c3b8876f1fd2145c99c8dff203a40b492c85552522300c76083631cda11d49bf909b1a8a45a413c8e5920523252601c75f0ee24a447f493390ed2189c28b8e6905560a846968c031f2a109423e84750eaa39b4092907d269206ac3b39081181217148704f958ee23fa499c875f0a2e3c447ca80cb245606ac9918e6d023649b49c1816527b5300e6bd80530eaa300c0d5811b24aa30da601c7691806496c8cd80c11c461d9c65f91a70b86405c38f9088a03b3fa4600875d0ebe145ca01524b9fd2145c92590d0986f473c6d74f619ec21dc2925c771055a492a9f0d3e11f454b3692c83a90ee13bb68b99070a6834d0435d54038ae24e142aa4fe5a70a3f929edc76101ea42aa600cc0127b534863ae875f0a2e3484a014c018ee20ea492c51f199fa34048f84e7d958a39f29edcfe9096e1d549ed807b24b203d43ac805318021b8425c87ed0ee23bb43af875d22d64a4496682a1055630dc711928b006e1d7c28b928722963fe480e4c379b4a30dc7f180c4a59b1d743af87590ee249649ed80f52522300496683631fd212dc3aa807b00a61b8425c8eed0a2e45ac8eb90e91e9e4c8c87a8df7280637f49898728a59b3fa425b875500f603d402986e10ee23bb43af875d0a2e4b3499d927d1e220aac3b492911cda3eb423491b11b023ba42df8c372163388c01c9088a59b3fa425b875500f603d437087ed0ee23bb43af875d0a2e4b3473482a705420ab43b492911cda1164230846f1dd21ae485890df21ae16fc8f1924ca59b1d5403d80f500a61d7c7f4851723ae4a4473653dba4b203d460083db1fd21d6437087ed1dda1d7c3ae93db259a3f14275929121614b3607a8fe90dc212e425987ed1dda1d7c3ae8f4321623b7c2758e3d02f21d4c85553dba4b203d48b9850d215542c67f486e109721d7c28b8e1509a63fe480ed0dd1a42346c3944c01a4b21dc4776875f0ece1dbc1d88c010eba3fa428b80f505021fb425b84b309721d5401c807b27e6031c21a929121ae134c80e52918b224a4280ed0d71f5e135c71e4c01a4b21dc43b783b10ece1d64776875f0eba3fa428b916b01ea0a043f684b709661d5402980391cde01ec9f9917d21224c7406393850ed2083421a8c01203a45cc8588ed326724f6c94190a926763c447a1837306de4b3486b8d151f5e1d3c7fb84d7227a40a460d9026a16349c461e8d951a5940767f484b70eaa4fcc9c287591cde014c8b5901d21723b641878c1b27b642c469853c9a2d61dbc25b875500720a040bc82fb2792490aa09cdf70e51504698e8c1d0355503e0bc8ed8a81b12dc3aa87250e5a45cc6fb8e049ddb3bb43b8540b8c5a1d9a776c6331fd218b431387670ed20ab47764dab9b561d6a650c41719414cae9958770a2d345a43b7535b998e4d6a95cc449197e361495c54099c460f826dcc77106c636e26d9c7550ece08446d94e2fa71a38ba9a5d22526954ef69de875ca6031c0c980522782b6489a61cc053187132866648ca0a5bb308496e514ba2964752626c4dd18994dfe6c2937e9f2b3e543ab5033a0661d6263ccc790edd3d1e2c98f46a1634e7c85853a78e9e4e9a90cd2190eb53fce7f9875a9e9b3d343b74d959b2a1dc2993ccc9264d37fe6ff8fe8a363119c8d853e79fda4f9a965cfed2595501e769926c9c6338c43ad533fa67e1dc280ed01d1fd13fde7fb8fe8a4b349643b04dd5a22637529adcccb26b53bb63ac8eed096e1d52a02c76f0502404aa01c4b92396343491854019f0e3dc280fc0ff203d4a960ac92a4a7ff3fa43ab920123ee1d546c28d5521454ff63b48afb225e38ba9add35b22da1d5a818d04720614fee25b8e48a44f38040af9226a70b10749c253f985e60bdc7005385a70a1d5a9fbcaf11bdd4f5e749904f143e28347c393d722354fd699c90daa7e701ec83e4e498aea0f448e953b39ba24ecc6b4529b87a2)) (q (ReplayFast.packedGroup 6 0x2ebc7d08bc3215a30b47808fc31da60ca47068cbf186602a4a058281016202d46e0875b1bae4b144618767159e44246b9938b132626c48918a151d16415c6a8910b0eb2460437089ab0ade3a8c3928de71bba1d4c5088e8914fe489c4dd8e931bca3f448288989208628347e38e8f26523c5c82a8e7d0eaa1d5c55b875314fe45d47158b6327324834352842b264e301485190750ed23bec6bd82171b892fd63b880fd07560cd41b0839f1a6a0e84636831d18c2307c6278c551c2e2fd40e1818f185a3c048968d2d25fe37dc8814bf5836a3ed497e8bf51df534d63b883ab066a0d841d092b918a6313c8a48c6101523c02881d10310021ca437082810ecd30167a9932517ea301469a5103a8161c9a7aecd79222a4e946b98dd11ace26bc7e58a171bb6264c4d5911b1426413482b9051206a3f3c829903b1fa2283c827904326522b24822922527663d74601cddb20763f447478e911f0e287a87fc3390edd35b66b6938b20763f4474790fe987b05dc0f390b2a7e737045d48713174d3e4628b8f90a2933a6c8a48f06a33b1dbc19c90aca5734ae410152278ec205e48594c7182361d849648179015e02c40a58c7106b54f6676993d89c531dbc19c8f2120d14b6e96d876ea7c34f848724fe7a5ce46dea0586b0a5cf0ed497380ff257342a481bc753206d492e6c29385249602ea7ccc6211f321c92808d3f921ed40de3b8875902f240dc0fc81f303ee431c8b9876f20224ae48db8fe70ece38a47698c35244e1d5c8ce876f0eae4fcc3aa875b218e473c61e8feb21a1489e61a8ed3244e3a8c6c28c029c5345cc0fb81f303f240dc3ac81790ede404495c91b7218e49549258e289fcf1dbc8638fe72206388c9138e28a36f1dc43ac90c704fe502c140876723ce1b848db9135202e1d5c2518f671cd2355c65190b5064a489c1a3875b082e36b463a93151f3a3fbc7275017a18e3f9c1e987550ee21d643709135202e01ec7bb92e509461da47b3926708fe3b4295cc76f0eb205e481b90c725720a043b383db1fcd4ae68b981f703e607e481b875902f240443b78771218e4ae472387571fd24e147f593f524aa12ac63b8ef31df2059c9a34e478ede1dc48638e47093a489c92a8ef30eaa3b8c3ad812501063992771d0c70ede489c80c87711fd64c547d1929d1dc61d7c8c7901ca5731dbc3ac8179206e07e40fb90c725721d5c7238c631b5e4ee4913cc351da1318e95c8757093a1d643b78e4703ee07cc0fc90370ee2431c1ed83d10ece1d549ee931521ce406494e8c630ebe489c97e52b9a2e607dc0f981f9206e1d640bc90110ede1dc48638fe9270a4f7492a8f1f18ed40463b890c7197e4044225844f1b5e4f749dc50118eb240443ad8cbf0ede1dc486392b91b5e3f9c9dc933d0ece458c01c87551d461d5c61e8f9d1fd7148c7f54c3da18e36bc9dc8f031fce1d9c99e90c722c630f471883390eb930f619390c7187a46748cd4c3d8ebe028c61e917106de408a8b1c0bb1b0a4f7295cc759197e1dc48638e2325724f74714c76f0ee2495480c8f1f017639748538e291886458a808ccbf0ede1dc48638c3524aa4064808844f258e3c7c7be4da9a79e36a2997c55d1e42393c1b2932e9c9f393c3ae4ee39bbe0d843af4f238c421cbc7ccccc30d6941e692a8daea5eb1d6c9c2909c9d673acc3b85037a06e1d6263ac77106ba31d2a05c281281530063b8835f07420e741a38c3f1a2d40de0fc81f303ee45cc0bc90370ede1d7c8b590c70ee2300497a828104e609e43b386e10c5a1d4c78f87230e4a346483c875b1f3242d46218eb8a0f31b847ed91cb25fe3444696907909d54bd63b892f50eae3fa425b87551e4601ec0298ee30ea639a492382ab05423c245f684ab261d4bd63a984a306721dc497a875b0652382a97ac4a3218e4c542c983391e061dc48b584b709721d5478f92ff25ea164c3b88f031e3e4bfc3aa8e471e3a39e487552ff8ee20d7c97f4e798eaa4a443b88e79014a02b483b9091185e389a73ccf03218e41a47838e79183236443b38e6f00723054063910f1e8e3bfc04290cf06ba34b476990011a613646863862d07b646dc3928d9109d530063af90c70eba30042c892d90ead2fee9a787669f331d6c8028e649d2b1c0438491ca9c8f4e147238fd8a267367c917926aa36f1b843168722a06f1dbc3b881f922e60d8481b8ed3267e46dc72950378ee21dbc81b83170ed244cc25b875b1fd20ca48f0875726863a52899c771206e0c5c3b4816702be37dc1b0876f22d607e40f99173236e394c7608627064e1d6c25c84b322661d4c78f90710e4e135c3b38f0b1d5a40a419b833506720e747c58f9917f63ee487b51b78ee20dcc3a9877124aa3c7a5fdcbfb236d40de3b883610ede05e48b581f903e607dc8639173267e3ae47a78327064a1d6c73484b7097212cc3aa903720fa1d9c370902d1c023fdc89590eb25d2015c3b487530e4a32bc7ed8f0b1d5a388c1a3839d187e458a816c3351e161d4c392507da0fa43ac7008281245d41f63ad8d7b00a60574974907d1b0a433c866858324f140de3aa862d0ece40dc02b86270ed140de19290eb1c020a049174bfd97fa40da70dcd190e4540763b78771267e4f547c58767066a49c2925ce23028e36ba966c1e503c630029f2d3e50ed14fd676993f49803300407a92589803) (ReplayFast.packedGroup 6 0x4b343b753c1a7821ad2966cc25259a431c28692d907624d1481b8f0121ce377c7698c351d461d543af8325066a38047b152cda4b230941d890c7259a143496c8f430ea64d148dd903706260c3c18b93d51e3e1da43b38f0121ce4cf4313868d1bbe30d41b68ea30ebe1d6c3aa922f1c023ffc9e78f971af640ca966d0c7259a1dba9a2c75326893f9e07f92b8a68b46ec9a2876f25cb3094863850d0b7a3d0c65f83b104fe4b943b483171fce39a46ab8ca31c4e42d4192834706ba0d7ca058281229a49de99887669fcf431c28685bd197e3d0c7f35345a18e4d142d885a925b230929a2d1bb268a3d0c7f783a90ede309465f8ca31fcd46ee2518c249fab3f548dd9276985b145c6fd52cd984a4b9c7a1850d25b13f567ea875aa52f170437e90bc9fab30d47ea4e138e9e384a94fc3af253d503ea078760a3db49644874c25a4b21d5a69cc6291a7130865688dd7131244549d292df1e7e28547e79053135e3f2c508904d20ae41448868c21184a47b48d78ac71ae62b746e893b327ae3724824905d265245d45619296a01f1e9c0d68451201e06aa92cc77124b24b343b74cb3896632caa09c039017d34d63b78281227d47fe0ee92b8996732cc27850f3a1e6416299acbf51c014b361d892cd266937e66c29385018143ce6a18f8a99ff341467f875d20d643cc6fc4edd80823b7483a539583c60d8477e4db39a1233646d953d38eb237dc89e93d31ec5441e88390d4a6ef1da418b93769f6f13dc69e536d8e9e3fc2999c62f0c3e3b1a722c15920054d667e593591bcd45be18a916f040e3e8c8b58e44a26f0f442bc84e8a5eb15e497a4f738ec2078c1d490b29c0f0ecc72152b193763f2a9e5cbaf1a06460c8ac93caa48b49143ad518fa31e3e2a692c76f05e65012850d0a10ead4ef63b88361074a429a850c68d214137564c98f8727154cc6998875905021dc41d892b91fda1d6c65f827904e64cd405880a9016a1d5c6ea8ecd1a5a4ef4692875f2562381c85386b906ba3dcc85683390eba3a7c3aa8057279e369489b93329ee71d6c3ab8d410dca357c21283d3211a3b9c91d908919ca11847b94d5f8eaa015c9e78d5f1b4a316c99952b19a821dc43ad8cbf1da60d1c192923b084a10ac3aa805725620d7469893cf26d94ac61cf93871c724ede73486b89a4b1dc41d8875b197e4cfc1b08ed3068e0e7c9c38e690d721a8434c8e6b24754ef63b88feb1b421d7c6cf933f064a49aa6d0d0690a2e36826eac77107624ae47f6875b0e9e3752998c77107621d6c65f933104fe09e41398281266a1d9c3ab87590e9e3afc6008769062e18b46eacebd1c2639a47de8d41082e3d3c69683690ebe3a1e290923a9803188c3468ebc98cb173c39890749b474aac3b450598e9e4162998d3310ee20ec405c92b8a6632f347d08bc31f862fd4522875f18aa313c8d083351a9a1dc41d889891406375c3ad8cbf11ba09fc13c827328160a0499a933125722dbc6d18767159e1d5c4878c6118ca319c7f680a9242a0e6c6008baf156e25c44618e871a5a37046ec8dd51ae615bc74f8d4112f64e2c96093bd132239fc81c87531362379c6f28a7f2246285c5088a0d1f9e4134827905320ae410c8859051265248945618dc915b22bd44dd8fd11f8e41748ba8abf1c562b549cc8af1085637bc6e38fa31aa612e48308d291d214cc699883ab01724ae2998c771066a0eac998832921594cc613c8bf50ebe1dc41d5875b1b464cc28dfd1bf0eb94cd607a92b8a77b1acc9868e389b470cd46d1851720d231b43ae835f20ed4cc65e68fa117863f0c19a83ab215a3b4c501875b05022b3c3b3827f16de502c139827911ba32fc5fa8a450ebe1dc462a8c4f23420eac6a686e126620d8c1af91af1a5a4ae47eb8d411fda03d405880a9016a1d5c4879215247610ac212939925824ef471c93350d721acc34684730ea61da457e875921de29fc9138baf0e52370469291cb1f3a15bc3ae8a1f13764eda9deca030eb6315462791a1066a314c6a6839b063e45245d787250ade37043a98f9d14fe12e43ac89bb1a52489c4c48f5ca66b1d6c1d592b901ea1d5c769923b08563fb46a08c55189e468471c86b30ea62ebc99a8dc0a47748ec3ad5335875642cc53f875f06be46bc6ea92b901ea243c3ab92151ae637446b380fd01e63fb46a083631406375c3ad8b6f148a0cd46298c4f1a9a10ac21293991c724b0435c8ddb0d1a4cd423989930ed22bf495390ef1362347c89191cb142a3e747e7856f20a61d7450f8e87277a3c1c8858e8b256204fc4c48c0920ae47ec74c90511f6e4e544d0533185021d9c370875b04fe502c19a83ab18aa313c1cf8c6d1c2e32fc3b892b91fae3fb407a80a90e521d5c7438df70ade3d3c9ec8e69082e10ac9984bf58ee20cd41d58c55189e0d841d0839f1c2e31845fa91ff06521d6c69a856f0a2e4f6497392b91fae3fb407a8757082e10ac7808e39197e502c14086b90ece39a43709413270d47fe19a83ab0ee20d841d08c61075642b25fac3ab17ea4ae2972c75325c92fd65fa833507561dc41b083a118c202e47804bf587563f5c3b88d35066a0eac1b083a118d60c746308c4f18aa385c6368bcd23422fd450e91fe9ee332fc7f351ff92e203d43ab91ff121e4e947b8897b25ce2dbc07e88dd07560d841cf8c0d1fda291c55b83a1183e))))) (q (q (q (ReplayFast.packedGroup 6 0x8f487e4c81a4b24764194875b1d4a04748fb80371da640dc0bc93cd281e3fb48518d7b19021da49d690b91f1640cc9718c1b24763b846d28517068a02847674c819fa63a9661291d906521d6c7699037076205e4a0792271fda1d542128ea503ca1d728fbcc2524b240dca078fed23b20ca43ad842502f2355485151d9984a496481b83b102f2503c7f68da323b21d6c8fb9201023636143aa8d55214547668ec83b1206e05e46d193cd281e3fb46408fd30ea9320661292591d664aac18b8425190235dc6aa90a2990330946408fa5200547661d890371b46503c7f6876923b2496461291f7240236147128754a3b30ec48ec876705f650128ecd1d9204a40dc1d88da3279a503c7f686650cbe309492c9037244e3d0c0bc8f7303ca0e143af875d214e145c7ef830f1f1643d48528d7702a242e28eccc25204a40dc1d881791c861da43138da3279a489c7a1940f1fda1ac435c91d924d23dcc0f283850ece1d7c8538df7061e3e2c9498d770eaa480428b8ce91af642e40a890dd21ea11c46385025a4b240dc1d881791c861da43138da3279a489c7a1940f1fda42b437282f905f61d9c6298ebd0d621ae481291d920323dcc0f2827904e602c48fb92ed0eaa04746a08f8b24dd350692c876925da0bec3b38d41278a0e248538df719d2497e6bd925f217133a63af85170ed23ff47a0908119d2339c69385c11c2a4362629ccbf2031368e6d18c24a79b0ec49e682f5066a42b26d1ce690d1a368a9e6d03702f24f347b9875e9d4b496461290a31d4a35529e6cc2506521d6c9e68755084a3b4c81b83b1244e503c0bc8c531d4a07943ae4c53984a0ca46298c4f24063d4474f875ca407309419482f502963a7c3ae833f24054f36194875b05ea314c6278179279a1d7c9848f8f0eba3d447704f8f8ade145c9ec5309984a0ca43ad93cd0ebe047417a8c53189e353481b83b1244e3d0c0bc842b2612052c7c78f510eba15bc28b8e1d1f3a4a143a291caa79b40dc0bc8f729b1f502c6c750b99af642e2638d03702f23dcc92c8c25206e503c7f683b102f21d7c85190e50b0231c49e6934325d6327a9e6d4072799327e92c8c2502f240dca078fed2146355485c8c9f061e1d541d880371b4a306c7c591f92585327e92c8c2502f240dca078fed0ebe428c18b87691aaa1d546388c9f21ca160498192811a8e33341d892271e86390c78d923b0c4e4a249b8920523b24aec2b78ceb09b23e8a638d259184a1d7c81b940f1fda327c872858126064a0485183b1244e3d0c0bc811b1aaa1d546388769275a0c4c18793ff010606aa9ffc11b217230649ff92ad0eb94ffe60c91f9036215bc67584cb1dc131c61b18eb2993f40dca078fed07621d6c1948c9f19a235ec6384cd1a4b2428a638c75b02360ca47af91f7076240dc0bc903305ea31c2981d259184a0ec41b191ef26064d246689037244e3d0ca078fed02f249b47598e5306261da466990a321ca3e941f990b927fe319476e92550c4e0794934875d0ece15bc2df90bf191243048448cbd09ce4cd4612875d198e33143af85850b02114c7638d27255235f46dc8d3d1a1a44643a453ff82f240dca078fed27fd47be6128cc5199239a471b91eea6070ca47699037281e3fb41d89227260635c495187549ae3496481b940f1fda439408e93031af63b4c6689075064a0ca466481791fa642e43b48d710c0232943b382fb007a48ec0a585811dca31cc3af8e57266a09ec7095303a4b240dca078fed21453f4e18b8d8c99a333546688cbf198e332481b940f1fda0ec49138ee90ece3f4c98182fb06521d6c91a8d7b27921d6c0bc92a327ba427c3aa87f31dc206dc3ae52a3984a4d0c9515235a4b2334485152a3984a49640bc92a31d4a48d48cc4edd984a40dc1d881791c861a2ca078fed1d7a18cc9a986270ed21d3ca058f65062e1d9ca038edc9a8330946148c27184635049a982fb0ece1d549c88037002a1da474b8da50b8a35ec8408df70ee236ac62b87610ea6128c9774c57a4b230943ac935318ae0bec3b382f505f205e41d890371c06390c6b2875f21463a342158ee91a5e3b5467286b8a4831dc46a4835f1a2e34bc7348c3f0d7249041cf4fd5a06e42ca709ce1318493ff692c8ffd184930b68438c2ca53b26ec88d4c35994a42c2972c3d31c46424272fcc250ee24bcc2868e5f206e1d626efcd7b1bbd4eb69d68c249fdf0ec43b752d985460ccc72e50378a1a40da863ccbf1da640a480c5037984a40dc86392d89d731d7483b9148a06f16a42d290370edd4d161d980ff257140de81b875b0762169c9a28eb91fde1d749728c34a7d70dfc74e93ea986b1d6c61a83b11e8633bc94e875f02fe48a47ea50378ede40dc2d38ea325ca41bc3ae50379d461d741d890370ed2451c7a19345259a1b948638c59068a3e74796916502864cbc2784ea38762451c7a192cd218e3fbc2c885971d4631641a28f9d07423fac6cf8c6124d53a8e7f783b1268a429a81bd2cd268a451c1d48c250b4e3d0c37290c7206e3a8c3f2927307da0fcc0a284f109d2321c7f3913919763e643138775195a1ad2751c5a71e863f9c6efcc2524b2377a8a3cc2524b2169c7a19345206e45ac25b91470eaa42dc02b876907523f9c6efc68d0c4e3ffa9a2d2cd0dca14349a2533583c64cd27e4cd7b1f914d163a98f1ea59b) (q (ReplayFast.packedGroup 6 0x1d6418b8ed328160ea4936540b8eb204943aa811b033a3d0c29f85451da60ea4a0581f10ede473c83c540ba51e1d642a383171f7a402c29b90dd022a049ca058e451a61502e3af8759024e0c5c612928f0a8e14dc7698fbd2016400c89887311aea44043b7940b19dd309661287530ec130963b8874f0eb230943b7939f0a7e4a3c2a385370a8a3b4c8ec8e111f7a39748539259279a3e946218d4b203249c48568de9197e09fc615880104e6401435c8d2d23a61d5409281ab1d324f846048c5b21c13a663aa90051ca23a6487082172161474e3b38fbb07a6327c846850b23a632346608ec69a9730942a385370a7e15149cf8fbd24b23b4c853835d1cba310c9478fa5279a1dbc8ec8335066e0ce41c2875d1faa45cc6a58769055234b49598db70ece45bc6bf8d30a5671d5409292b3260639447878d309a974bb49758e3f0eaa04949818d311a9639bc3b391e7269e47a43808f549c23309490a9115274a151c3b791d913124b7c81b8a7f179a2f0c7d08fc31c2229149cf853f251e15147698df7062e2ebc3b48afb1db630f490b81e50eba28747c3897b132226c49589123142e40d47e78e8b20a6415c8288c351d8239a47d293cd25da4bac3aa89bb024a49048148335066e0e441c9919f1f162e9c5b084c709864dec9af8dc1229e26ac7bf911b2716284c81d8e931fa2410c507932920c62b2482e904522ea40f45b7930b058a4a2c9815241a51e0c5c3b4876f273e151c6fb8c251db635dc90b8c351d8239a49768755024a3e94189853f1da6406493890ad1bd232fc13f8c2b0ece49fc3128273010606ac9f08c2924824f1466c8c6121624e047c553e198563a0c69682b5181235ac6d890e0986b1da43b7939f251e151c7698389070a0d7c80c92711bd232fc13f876725e218946d1929304e609e480281250d724f349e281ab1af630246d28c3521c1485e6128547251e0c5c3b48edb1bee1dbc8ec939f0a7e14dc2a28ed31faa3f5c0b38165242e0d7c9f08f8b25860cdc9818d4125d94c0e3aa92b30356504460e87671b4a1b846cb52c38ede406413982791afe34b29f0c76f1da633bc19a8cbf04fe49c48568de90ece13c42748da3269e0f6493f910519863d5290bc3170ed20c3c189876f1d8239a497692171a620cd41d08c612159485e3aa8fd502ca059c7eb8ebb035650440c08c1d0ece1d746d286e11c464772708cc250ede4e7c29f85470a6e15147698759206e1d3c0f18e1106c24cfc7b98bf51cd23e2c0af9259030e485a612c76f1da61d643a78c218ebe078c1b0933f17ea463a8fad1f5213947b68f68c209adb47b46b68c24a6674ccc6124f5da3da3d72601d1ed1805496692c93e0980330046124dd5a3da37529f2d3e51849428692c90a0a76747b49d94d559aaa30929a1d34318493e9e7d38c24a3134624612507ba0f630929ebd1ed27ad4ff661291ed27f9407e80f8c24a60f47b49835197a32e309270cd2591c31432e92c90caa61b4c346125187a4b2461a72ad2591ca932866508c24a2cf49648b34e2f984a47b47175101a4b2440278bcc2523da3c5a8e6d1ed23994e3661291ed2719454692c9150a72730948f69392a2db45b46124d69a3da35a28d4d1ed23514e2e8f6938a9ba347b46e853a5a3da4e926e9d1ed1ba54bc69788c24a5074a0c6125363a6c6309279dcf3b18494c9e9938c24a2434484612531fa4b24c7a7d2cfa518494b8692c92e099a7334c61252eda4b24bb2980d301184939867308c24a58b4b146125285a50a30926b2cd6518494a369468c249d3f3a7c6125281a4b24a02949d2931849428e92c90a2a4eb49d46125237a46e309290ad2151849326e92c8c9aa36746cc6125185a30a30927aacf551849324e6498c24a2b747b48ad4e91a3da3a4281cd1ed2071376e8f68ddaa0bf47b482f5041a3da41027ffd2591ffd3f667ec8c249f633ec46124fdf9fbe3092805d00b184947e66b28c249e733ce46124ee7a4b23b9a75fcebf18493b6e92c8eda9d8749647614ec79d8e3092764d2591d913ade75b8c249d1b49647464e83a4b23a0a738ce71184939ae7358c24993f0fbc61252eb87e630927c7c3ed18494c263478c24a1cb49648724f5188aa309271bce371849433692c90cca40712846124c4f8fca309286cc68b184949be3438c249a831a346124c7187ea3092674c41f184943d62158c24a04b12646124e258fd23092767c49f18493b862518c24a5c711dc61250fd893a30925f7c41718493e7620d8c249beb1094612525f88ae3092605c463184947de22e8c24987b114c612540f88da30926c7c47118494d4e2398c24990311ac61250bb88c230926bbc45918493c9692c8f24a14b496485253cda4b2428a752cea50ee147667528770a70f0edc1dc90889d4b30947528e69206e0ec40bc868d0ed20c5c9c3836323b20ca43ad8325279a489c7a18d771ee607941ae875f0eba34c485d851702a243726bbc35d1aed3a9681b81791ee63a9401b8c8126a6363a640cea51fa6309492c875f23b20ca43ad8c81064e10ac81b83b1244e503c7f68179082e07943ae8517187a3614752811d23ee00dc07e93cd1e86302c3b4925f275a3a34612875d06521d6c215856f1bea3e7292fd259184a1da46fb837306da3e2c92f90a522ce3d0484084631a8e329474b909117de00540068d2d0ee6) (ReplayFast.packedGroup 6 0x331c9ae900f02f605e40ba903723b64ae44c48f2514fe2dbc606904920a24ca4822903d22ea417482d8a47180643346ee4f579bae4d6c88a93a513124b7c7f08a151f9e414c6b98dd122ae26c49588a11209a415c8289045199e331c9ae8e931eae4ca4717903d12e625c48f891750282417479289a3254a268263cd1211e8137e66638ccb250147163b88ee10ec21dbc1d891c523fe3fb407f9140a38b3b843b0876f0ee239943af91c50ede0ec46658ccf1c6e35246639141250237b407f93451bf206e479050cd9996333c71b90bb18e237d48664c2198423b843b08c7922821dbc8e2cfed0ec20ec476c8bf9207e45cc8e2875f0a3e4db2610cee10ec24ce463c875925de332c6678e371a92331c90e81e507524fb47f6922722e64bb43aa8627024a1dbc8378339197e49c485686b918421d9c3728cf519ee4a0404185350a8614f4720910521de4a5c9b74e658eb61d647328ccb199e38dc3b88ee1243a3fb46688c710eaa1dbc19492209ccb1dc473292d90ebd39966c2875b1f820ca43b752d98ee23b8496c8fed1e254b666c287710eb61d6496c8c710eaa0494732876ea5b3333c6638ccb22cd3dae7ec83290edd45066658ccf1c6e331c3139204a1fb43f48a04f2593124eca8abc991132626248ab938a99c30ec43b7538986521dba6c3d03b1f96284474990471eae4144994922515e6361c9d993611fa245d47478ac52711384e3168e1299c7338c6708e809fdf145c7f78e0ea3a3331c662875b1cd6433a91fd0370eb1387e87a8cd71c3e48fc73551178ede0ca4856517b940a4bbc501524ba4961d6263cc75924971dc4925876e996326444d8524ba4961d746f6933920dd492e99c924b0a6212e429c8cb118f237b477083b301fe4ae490f8eb122f6348488b929f0ed1445e3af9117233e35f437d87290c3a483c3158f54a22f40a480c524b9bda3b841d992ef01fe381c925856f222e47443af524b9dc203fc789875c99633b848b98e06a26f12dc89b51178a2e49d43aa94030aaa445c658924a98f31b946f6933918f133c66788f249bdb09fc3b74d639ac637b2907c75d0a2e4c8c9185141a70a3b6a7f7d2ef0aa93d966c29385017549263b081e5268946b6733827f01fe3c22886ce93209e28745069209271a446a9f1c3d107b61d543b3812527c645f2822d045221a46b45634f9b83ca3f9a8add1cd20864ca473e8ebb241a3bbc960904122b63e6a8e0d1c124121d7295ad2b524913e063019166a59f4ff46e092cf23424dec9af9040a4730c5c91c4ca5994a3e02807cee10ec13a1646e8f5c9ac34e7c6b090b2a027404c6d18d2aa0431d7c1b490211d0946d67c391b4a07f3fb48ff54038a2e4bbca014fe59fca1d6a833cc5b212137b66f69067207d40c66eb8e7f1bce2844826904b223628348279030a5431d7c1b08f3925414c861068e96a15f1dbc85790e69d772d8c15f8b609ac31d6481b87709cf70f3427551db875a3f9a6c4d1831b123a3a60ccc1923b546d68da875c9b8f39fc94e506d9d1e3dfc836503fa07e371a6e6ce391b9941b69c5906ca5271da46a092929b8f371c73d8d609ccf025c83b8f1b04f20aa47334df38552389aa09c28128254bce6fa87549dc3143477087590ee240dc97987531be53ade1e98eb6a5af0d8496b53c386c61dc29f8c98920c64fc46b4528f8ece0f342ed90c4984b1d7c7ef8ca11ca938d676993cd1b461d628e2c75f21764712655ccab1c694bde1b392f71a61502e1d8876ea5df1dc43ac92ef28161da4612853f251e151c29b85451da640dc9e193cd25da35ec3aa81251d7606ac990900f1c0e40cc7b28cbf1fde33ba807d3210eb24a3ca05876927864bb43aa812525de3b4c29f85370a8a3aec0d58c2522e605e480791410dc2483c9ea8d9701fe3dac96c925aa6434a3ca05876927864bb43aa87590a8e4f346bd92ef206e30943b380391c7632949908e07210a37dc31390c10d623cdc35a8cf319aa3b0c7b9875ea6431d9c947940b0ed24f0c97687550a8e4f346bd8759007238ec106812525de3b4c29f85370a8a3aec0d58bfd184a45cc0bc900f2642483c9a280ff04fa4b6c14e8f43018e13c489c8bed1a5a344467f8c3b227a398c391520fa51e3094a05876925de4f0c9768755201e45cc3ac81251da614fc29b85451d7606ac2a393cd25d63e3c6bd8edb0c4e1ac479b86b5197e33549408cab241e1d7c7cc8f1f216d403e1d8876ea64345cc99086270d6232fc72e920f1e3d4c860bc917300724d1407f827d25b63d0c99080c70c4e13a4278844f201e1c8c67f9008a787502c6a08768a5df4a3c61292eea8171dc43ac8c25251e502c81b92eea8171d843ac8317184a14fc94785470a6e1514769940b27863ef4859922724b24f348b9876f23ce329c92a8c8f1f3213a42788c97190e32a28f3ced31ae9329e3b78fbd279a323ca038ed3194e479c92a84e9192e32d28f3ced323ce13c43b38de90672441a65ac4db190e3e6465a4ca78ede3b4c6558ca70d6e32fc8639007203132d63ba8cb5214e0d8486e4ca9995232dc3ba53c387521d8285bc759033605fc85b875d22e605e49e1540b8752502c7a18759062e309429f928f0a8e14dc2a28ed31f7a501c92c93cd201642dc875917302f2078c0f2875f21ba1d7427f84fd23aa47cc64b84f11eaa35d47cc540b83c6))) (q (q (ReplayFast.packedGroup 6 0x29fc52389bb26b644549d28ea513124b7c7f090350ebe46044d78fcb142e3f3c8298baf1f021da418b929f15fa333c663935d1a924b9c5b7874f179a37cc5fa8fa11f863c9c75a83611da6383499c8325231a3e4c5088d312342436c82691c71b8215e42b7905711ba287c8288d731d264114792927aa5cf1d4c97387609bfb1d4c9cf90a91fda2f0c6638ccb199e37f48a887591f021da43b883170ea61d8494f939f21523fb497990eb22d626ec9ad9115274a3a944c492df1fc226844d78fcb142e4cc47ea817517ee3f5c53f8baf15fa333c663935d1a9236149c28df511ba1d5407f920901e635cc7338fb30256045c5b78dd122ae504c05f8a030e9e1d9c5678e23006a006c5e68fa10dc247748fd8bf11f86468450f8ddb20623702979cd7b00ae4bcc6784dfd8ea64e7c8548fed198e332c66791510ea61d847c08769253e1d643b8939f21524cc419c8f051e023a94781906f21763f5c18b8d491b0a4e147908e29017e1d3c71193351bfa0dbc60c83a09bfb3d3c63a93c3266e43bc0a88dfd1a6212e463391dd1d514cc685d8fed1d4a0c5c6a48cbf1bda49bc4008e8d1dce35ec3aa828104e61d9c99886e12672049474c4c998ec20eac0f292b8a737331c667926f2735462e5d4918a9ce33c6c73850978552425a678ccf127994a7e3ac8ee10ec24a7c1d5876e9aab3554668529fa53e1dba90fc1e51d7d45166aa8d8519a14a7e94f9145243d4a7e3ad83290ee1487e3ad8ee10ec2079490f83391f021da43b8929f1d664aac1ae8e69193234c47f68cc7199e33bc93890ad197e1d9c6308e131b9a308264ccf810ed23b843b08eb50ebe4aac734921f1fda331c6658c991b0a4a02610cfed0c5a1ae43b8832918a53e067c0877118424e7c7b58ccb199e38dc7c087591eb630843b7939f0ee21d3c0f28ebf22aa42946bd8e5f17863e845e68fc3247e2ebc6e08ba9174e1c1438691cb06360c7c9de87170e320ce490f86271a924bb46a88755279e3c8476d8d8528261d9c8668de124fe33b465285c1212246f405a8f049bc332fc9b28f05252e392a9dec75f06c2463484a8f8b064a4ef28aace5f0eb230845e1874f1f422f347e18f810ee21dbc0f28baf1b822ea45d3831f273e331c66590bb232e1d7c8aa836123423e2c6f04c218ee23e043ac8f5b1996333c71b862718420ea48a08f4503ca4cb465f86271faa45cc3b7906f06720c94781839b0e4644e437e91bc98433e043b8923f1fda3c4a7c0cee10ec13d6e7ad8ee10ec13d6e3b8923f01fe3c4a72fce5f1dc21d8272fc1e51cbd3cf601c8f3d1eb5397e3b88e5f1dc21d8272fce5f1fce397c7b58f81184247127c0d23f244e1d628e2ca03238a3e043af923f1cbe486c07e80f31d7e42cc5238b6f0ede29fc90488dd1cca332c6678e37198e4d749ad8d49131247b46b38f1b224a44b43ac89bb064a0c5c0ba862700ae46047ae920525ae4d5c6308c1f1c9a00846ee51eda38a397c7c0875f1d7e48fc5238b6f1ed61dbc53f88dd1cca333c663935d26b635243aa92f11bea42843b3875913760c5c8c08df323da4a846964d67931248fc53f8f81148e4d6c88a93a5238a23749048d731ba2359c8ab89b1224640d43af9359142e3f3c8298a031422413482b9051208a397c90d80fd01e63afc8598b6f0ede39946658ccf1c6e331c9ae8d491cce504c3b38acf0c461d644dd831702ea015c8c08f5d1e4a4f5c82e9049240a45d46ac92d71cfa0ce493b83611c564dcc1928eeb156e1ae460f8c6b197e3774726801f017d3e068e28e5f1cca43363b78d491ed643343aa8e67247e332c6678e37198e42a48598ebf1bf23e043ac8c211b0a0c5c913833924ee3b4c1929413198e333c6658ebf1f0238dc9028df91b0a42ec95e85ff0c0a181c8b990cd0eaa1d9c9988eed269e1b8405f8e232162422c3538d0f21924f0c3a283a123964a5c8de52778ede0ce4837927124ed3dae3b78d490eb60ca48dc91251ed234b272fc77107523b843b051c59cca47143ac875b1dc2397c95c8fed0ee23b843b08ccb199e38dc7b5876f19a20ca419c906f24e242b465f87670dca0f6c9694e5f9dc21d84a058770a5734ae43b051c5a38a1d4c72f51c58ee235443ac4e658eb21dc473291c51aa21d4c72f4d518ede0e946a890fd0ebe0d849c28ccb198e1d847ea91ff1fda15e476d919721ee3bec0af819127b24ef287ed3851996333c71b90bb1bf243f47f692b90ec135460f281eb0ec21d7c85d90fca38b47140f28ee10ec147163b88e651842280c4dd935b222a4e9446e92091ae637446b38fe1142a375c8ab89b11f962844826904b238a291482b8d510ebe433485d876f06720e946a48f210eb22bec8978ccb199e38dc663935d181a45cc807817b02f205d481b91db25724af44c48a7f16de3fb407992eb0c4e414472a8f57208a361450f856f1f0e4e2c8868dc720862834994903d22ea41747e38f251fa2268c4d093071eda13e46ae8ddd2296320c69f8e23230e02fc34b8d2a981b30343b84c19982a30640e14c0d8ede1d641d28fd51dc21d828e2c76f0ee20e940f591c51dc242ca8e2c7711cca308450189bb26b644549d288dd241235cc6e88d671fc228546eb915713623f2c508904d20961d648c089ab2236283482790471aa247143b783a525ae07ac19c8361073e307c57d912f199e) (ReplayFast.packedGroup 6 0x4e847a74e139c261d3c9cd532ba7f23b843b88feb0a2e1d7c9958f729f3f3e7c9fc51399b422f0c5d78acf0ece44e49a791f1227931fe2b78ed31b164f743af916b096e31fc7264fab9b422b247c38dd91fc228546eb8e8b2096414c8228e7d0ade2ebc3af92150a2e35cc868938b09723eac72593cb276142866c29385017d4fbe3a793ef0d694cce65f8ded0d714a169fc81e503c63d0c28b856f27860e1499b928526c649c480c84c70986338c3b38ded26661ae269cc7691a724f947b790a11a12497c9544e7b898e39ea66ec767224242947fe8ec707b2337263cc4b3239644f43948e951a4631e29a4cee127f22fe489d87711fda3ac43af85170ade37dc9a490c5214e43746508c8121760d7c68f8fef2296472c25b8e231a2a1d546c18e709dab37d46c28df702ce0c5c0b290910ed2329476a8ced19ca39aa73bd3f902ea1d543b8933f06c237dc0b38f8b02ca39dc1ce4d7da7f230f40f1933f1d6a15f47eb8df70ed243546be872925d6131c98051018c5a4c3488051c3a1ea10f404891c31d8546de9fc8df50eaa4e146cb876f1b0a145c8db8f65017e4064873906f01fe40a46e18f2309e23e147d7c59d08723eba862cdf72692429c0e38e6c9d4b4fe43b78ea50eb133766728cdd2189415e9fc8da11f0e1dbc82b8a1d1ef641bc13c80b9258a3a128dbccbf04fe46da93dcda124f5322e08c8181269944ee89d876ea40f3bd4903850b19154d469fc876f07620bdca02518b975e1c745e6918aa3eb47d43ad4e25a1ea2fbc7129350a4cb499469650579b4235e450a8e8b20ae41446ec89af1f9628447499043265248946eb910920a641146e593a512f626444d5911b141a418c82e91751cfa2b147159213254e41848b6906ca5ff307c1cf5237a7f23d0c0f281e31d021d7c91b920ea5af4fe43b783ab067249c26d0cee114fd4fe67708760a02330bc8484cafa1ea2fbc9ae4efd9e6a1ae29cec75f148e46049ce51978eb6433c87291971df9384e7748e129ac74e349fe4ca1999a32828c1d1830eb94f4e823905099634b7c7f08a151d16413450f8a111f0e3f2c4bd8cb0a1b3436483a5143a6da450c8b993d299eb1d7c9b18cf51d85354e3ad81e303ca387c3af8e0f0eb94546767843322a1460e9248d2e9c4b38948fe52f98eb23e2c69892f921d547c68f8918327162afc81d8ad51fa22bc47478def20c2354c6b18dc11f861d3c7d04f398a2e1d7c79c9394a7971d9c56793caa47f0ecc91f81791c854b869c292e09f5348247d4875c9b17362c3ad4e079dc2381c3b0532d9a824cb27f3d23f1e263f9c3b38759096e1d548b58039195e1da418b80572022464484790eb016202841d481e50ede3d3483793f91da636843af4caf8eb248fc0f283a9216645cc8ed9227096e1d547f3876700723fb425984b90fda35043138ff1265a1ad465f8caf25ae3c7c89c8ead03ca0ea43b7906f06724bfc193839b1e423cbc90552d78dca3d32657ccbf22e6113c7a686e5195d36866d0923a9fcf1b843ac84b309721fb40f283a924923f9c3168fd71d7e4f54392930d1fb63ab43b7833925ae0e6c3af93650d661ac479a8e691c4d4d9632f8ee926ca314c735933924893f9e0f283a91fcd49263b88ee124923e043b48759253e1dbc6fe87711dc21d849b984b70eaa015c7d987670dc212cc25c83b1198e333c937862d281a3f6c756921f247a079419c8e3907354dce3b78ee126e63fb464c5373a53e4dcc3af90bb1f661d9c3b787591bfa1dc477087611d4a0ec47c087691a92331c6658ccf24de454499a8ee70eaa46b4733939b247a38e466b833925ce0e6c63d91730dc23dc47a58f051c4647748a453739f661d9c3b78dfd0ee23b843b083b103ba486c7f6934524de48f419c836126e536a66d487589f671dbc1408fb30eb237f43b88f810ed20c5c94f8cc71996333c93792f3233a45ac25b8fab21d61d546c2937722a243943af8cf727f24f028ced29f233a00e43aa8df5227d46763b78281233a44fc7a5c76f0ee24a7c7c087691a9236146fa80bf1cce1d5289fd13f24de3ecc3b787711dc21d841d88759253e331c6658ccf22a243949ee875f232e50140ee8f4b27f243e28ced13f24de3ecc3b787711dc21d841d88759253e331c6659385266a43949ee875f232e07747a590f927f24672808d16b096e45f289fcee10ec24b9c7c08769253e1d647d992f30ede1dc4770876107620a0489f87ed0af249bc18b8d4920221d541048e6f00723cf47338fdd1a6202fc0f8939f2452361478d875f1ade3b4c8925011a53e49bc7d98cc71996333c6fa8ee722a2465c3b8876f1dc21d843af81dd05020ec43ac8f4d06c240427d9c76f1dc23fb464c5335a70a3b3c940539f998e332c05f80bd1b0a3fb494052e78ee21d641d481e51fa937f63b787530ec207945e18dfd0ebe4b9c3b887590ea61d849cf90a91fda3e043b48317253e4bcc875874f266a0c9475a52e78ea629fc52389bb26b644549d287610eb23a944c492df1fc240d43af9181135e3f2c50b8fcf20a64e7c3b88fd5175e3e043b48317253e2bf46678cc726ba056c97393851bea23743aa92091fce35cc7d9812b022e2dbc6e88a030e9e284479293d7179a2fd47d0904d209241748238fc3279e46846ad932922ea471c9b48dc0a5cf1d643a98761273e1dc47ea815b22d6)) (q (ReplayFast.packedGroup 6 0x41ac39c852d21a54b766ec89af0eb2313c7d4938d1bce284474989bb22362834831937d1e2e45d45628fe1142a375c745904b27a641149128dc9175e47c41b98bcd1f8637049628d4725ba34bc89e93fca127384c9b6876721261da27e9ca45143a38343af9215222a1d74a008ed327121d6c9418517247626ec7f08a151d16378c9d287590ade434425c9211135e3e1c4bd88dd189e43d47d48d731baa4ac45088e9322ba48944d5911b141a418c82e91751cfa2bd46eb9109208a37247258d21255e32bc6c28baf179a33846e08fd30ed22bec7e6927b16de3dec6fe923f2516406c4c491389f9b1d748978d931f993f4e522875f0eb64a0c28b923b1376485488a8f8712f623746b98dd50eb215bc86884b9242226ac88d8a0d20c641748ba9401135e4ac45088e9322ba3f8450a8e8b1bc63a7c3aa8caf1b0a3f4c02b82a513122dbc7d5513d854a18b41b78e690eb24e243ad8df50eaa3f4c4dd8c4f21ea3ea45f793a51c1a3b4c6708e13227a358c50e924920a233b46d4513da7121d6c5f782a51c2618b41b78e6919c241b49d98a1d249241446d4ce6b1dd20e7c35086b8a76726ec3ac93890eb637d43aa8fd313124e1446e8e0d1da63e1c62790f51f52444ca00897b132226c49c68de7142244347d38d7323024ecc9be8ce120da4d947b98bcd1f423f0c37082a516de0dbc7f08a151bae32c482593d3208a0c5c2b79179195e4e946288f17047e45d473e8da9227a1bf437d84c9279647a4943908e9b5341b4370862d0eb24d3c8388c551c0236a49b390fa98ab31545f94c518eb20c5c9c4875b270a23747698f87189e43d47d48e0d19c2489c4c489bb271a446c50690631e2e45d488994011fc228546eb8cb1209625ec4c889b11bce284474993d3208a4df49a28b6f25723fb45d78df50eaa2fbc65793a521261d9c5678e131f42358c8c08bcd1f8631446d48c5523424d2c6e08c272589358e3ad8bef1c263e846fa875500ae4e1446e8f8713124e3488d8a0d20c63c5c8ba9113280225ec4c889b11bce2844749937d19624f4c5b78caf1b0a3eac6b15093a7121d6c6fa875500ae0c5c67092b91d0a3f549948dcb1da615bc6c28fe50072423c104917d21424344849815b0a2e2fac795836f24f13c569c4875b17de384c3b38fe51bea1d5401c90a10e9e313c67092491a6a39ac8798dcf0ed235043138f369b9f41dc02b82091b9e0a7c78a90991a823cda9b9cce1274a411ca024bf3a5522fca6fecf7b1e5202ea9fcc62725f61b94a0253939a824b828fed1fd22b24e4c6e04d63979a3f0a964cfc31f41462e5e1918a9dc33b849644da19b42358a6a9cd5327f14a7e1d493f8a47f48fc9fc4f9b9f364fe27f3cfe727f1387e70f93f8a2b736848ad52b99dc24ae293bd27727f14b3e6d092ce9b0f36846c34ce399c64fe279ccf3927f1502ea0593f89ee73b847b9521b9dc2486a7c0cfe727f149167f393f8a497492c9fc50319b4240c281fd03f27f1476e8ed93f89ac335849fc50b39dc242ca7eacfd527f13f4e7e993f8a68b4d149fc4d6d9b4235b29cad39527f13d766d08f5ca44f3b8491351bfa37e4fe2789cee11e253de66d08f78a7fb36849fe501fa03e4fe29f6cee127d93f5e7eb93f89c5f3684717538f9b424e3a68bcd1727f14e4e6d0939298a32f0c62851a99b4246a290ecee1243945d66d091749ba736846e951119b4244427bacf7527f14d569aa93f8a33f467c9fc533fa67e4fe299ccee124354bf697e93f899a73b846694e279dc23c4a5fccbf927f13da67b493f8a56f4adc9fc4eaf9dc23aba6b2cd6527f136366c693f8a0df41bc9fc4fc397863f0a820cda1208141866d090609ff73b847fd53659fae4fe28fcd1f927f13ad675a93f89d7f3afc9fc4ec59dc23b12758cee11d613a9e75393f89d033a049fc4e439dc2390a797c1df27f141b60f193f89c6738cc9fc4dcb82f64fe2994c17527f1410e07e93f89d0b03cc9fc4d999b324fe27bdc0ff27f13c8e0ee93f89b8707849fc4f6583e24fe2676c1e527f139c677090b29b070ea49fc50ab9dc242aa68ac17927f142a677090a89d6f3adc3aa4d6b9ad60ad2600ccbf1fca30043b34d1fa7f2347c0bc87589a3f3b847b951fda3021d62841c75b1bf639d40c590829cb74fe43b883a91cb533366628ccd0c5a1d3c8fe52a9866a1dba92fc3370edd4ec6139876ea3e34fe41d5876ea7370bd43b7505186721dba823c2f70edd430e179876e9f133e249fc4c4f864e1dba9d2c3250edd338667093f8a0a70d1c3b74c0f84f21dba7f2c2810edd4be697c8770a7433aec9d05151885e4542907d20f0ebd3f266388fc89f5f3ebc3ae5221a4421d6a76cced90edd500ea018fe4a5eb4bd43ad4c65a1ea3192982d3092609317662e8c0ea097368482590529f9f36847e79052a05f36848179052a21336848849052a227444c9d25115a22a4e929e9cda127a5378e6d08de2a6fb36849be515d9b42457276ccee11db143063b490c1189e430a8fad23b23ea3c3281dd3f90ee21d7c97e83611fd63d3c87b8f5321a248ec6228d2d0ade43d45f78d4723054c469fc8ed3270a36641b0835f0ebe4a0c9ec8feb26214b166d092c51ae64e2c81d8fd11d1e2b146ec8fe1142a26bc7e58a11209a3a4c8239051244a375c8259053208a1dc490990611ada291496083611a5a) (ReplayFast.packedGroup 6 0x30448c787589823367c3ac875f20da0d846c18d1f18be37dc18b83131d5a3e2c70087691cd230447998f531f2e40846188c1d1a5a30bc3138f8d27ca3dbc9fd8d091a4638527c6cf8d21c1367e9c285750ebe41b41b08d8318be1d641898ead1f1638046088d9f1e663d4c7cb902121b630c460e8d2d096e30bc8708f8d82ce42ca62fced306e2317c1b68759189e4e243ad93850af236647c68cc723121d7c867925f25523e2c70093dd1e663d4c25c8d2d237a31241ce50cf9b321d6c1d08e17237a367c25c90daa3134e243ad93851da615e46cc928323124f743ae84b920a23c2a663d3890eb64e1476985791b32331c941875d219e41447138feb22a5331e7c6875927121d6c9c28ed30af2366462783170ed2331c1b68371198a383465f8ded20a642a41cf8fed1a823bf2706cdf70eb22f347c68fa11f862ebc5d48dc1198a38344dd875f2302331c6278fa7222a347c4c492df135e3f2c5088d79142a375c658904b148e378c82293890eb64e1476985791b320c5c57d876906e233245b7939919d21d7450e8f871fe63a4c4bd915d13224e748ba903d1b2647cc9b28728a71f1d7450e8f87271d33269c4875b270a3b4c2bc8d99268933163ac83170c4e1da2674d05126ca3c0c3944f8da7121d6c9c28ed30af236646fb8759062e1da49a28ecf1a82189c3a786b50e9a3e327ced3431f3a33426cecced20a23672663ced3198e33a41b893890eb615e46cc8e70998f33a46638cc519920db476993890eb615e43ac831719a6057c0b387691e761d9c9fa875f261249e486d84b70eaa199c86c8ca500723ac40599090a71f4e2c9c75309a0da1d7a9fad3f527123b4c372837125061d7467690a901723d329fac66727ea1da418b8758a7eb4e2476993f50ebe4a0c3ae875b19d20db462f83711bee4c24632907519da39c485491731fda428c30092fb0e5246f487f83a0a7eb4e243ad8ce906e23b4c2bc8759062e1da49fa8d8b0eba48ec2c18edb1fda4ce29fac37119d24e243ad85790eb24fd41b683170ed237dc8f790e2a7eb347c9c4875b1da63fcc259875d27ea3c8c9b28cb2a3df4e243ac91ef0eb6319483692a91e16189c9b28728a1c741b4769875918be0dc41b691ef062e1da47c58ce920ea17447008ca519a63e5c60e8e711d62059c05b90e2a31b3c8c8c64eada816394a815cd8306c240aa7dfcd85270a3efa8c9d1931d5945b65e687710eb234544c490f522da445496f8bef1a5e49243ae8f8712f626444d88a1d225e37d43aa938511ba32bc6c28baf1fda3dec5b791411f4226ec7e18fe11f9640d450b8e8b209632147698e0d189e4e249d28a111f523a4c9c693d322364114506906326fa3c5c912917515e639f45628aef1bde4b3c18b80571f56460472d92dd227a09048d0876700723f72642c7591a2a262487a916d222a4b7c5f78d2f24921d747c3897b132226c49c2877113763f2c7f08a17206a2874745904b179a3fb47bd91411f423f0c3138b6f1b0615bc8978df50eaa23746579173175e34ec64292871b2e029c80d84c9097e150c25c88c3159e45645018ff91ae6370450889a3271640c47498f2515f64f4c9be8eb5208a2b248884c85a2e61d6468a8bef21ea34bc92487711b063d9469d8c8522763fb46fa87551872189c71b8d851ea248147fe92ab04823acc677909106ba4f3a69dc6e50dc250143b352058eb22fbc87a8d2f1c6e3fb47b286271bea1d5461c87711b0644ec7a892491a2a45cc64292049ea31dc46c192490eba35246fa8d851ea21a5c99990a1087234ec2ce875f06c24cfc815932502ca40446964c858eba15bc73d84c70ece13c427592710a5a321492e520595f63fb43ac8bef21ea37d43aa8c391a2a26248b6911525be34bc924875d1f0e25ec4c889b10ee226ec7e58fe1142e2f347bd91411f423f0c3138b6f1d0a360c50e912f195e36149948dcb22e62ebc7a08ffd19de481469f88c51f523dfc9fe938b239241ac681916b0a8645648488a031b82083456790309ffb1dc45f790f51a5e49243ae8e37197e3f949998ffd0d263b54890933f0ebe166c67a52058eb234544c490f522da445496f8bef1a5e49243ae8f8712f626444d893850ee23d944dd8fcb1fc2285c81a8a1d1d16412c46e938d2236284c74993d3208a2bec5e68fed1ef645047d08fc30c4e2dbc7428d83225e37d46578d852652372c8b98baf203233bc8148d3f240a40e47e88a0f20c64df48b391811cee417c1c7905b174e45d4930516797de43d469792490eba15bc8978caf175e1d7c522851722ce49ec76593f3224148165f790f51a5e3d049c288dd222650047c3897b22da35cc6ea89b10ed244bc5e68f7b0c4e35047f692051f423f0c5b78e85208637d43aa87590ee22bec5d78d152652262469f938d2072379c6f28a131d2626ec7f09035142e3a2c82593d3187241149fe91c91a064c029fec56f1bea1da43ac86271a8212e437e84f10986156c6498ca51a1238ec8684c3982ce30e499f875ea60326249c288dd195e45648358dc10a86280c7174f418ed2189c6a085f30df63d04391872925d64c0269fd0f51bea2fbc9af8ddd1f1634fc99f926d0ebe4d8c8b3859b224136866fa875500722dbc8f88fe5214228743b4875915f64e1446e8caf0ade3e1c9139365131236847178e6b1b2610f48f98d331c2a)))) (q (q (q (ReplayFast.packedGroup 6 0x4992934d0e70ee133f667e93890ee133f667e875902361dc468f8ce124d2381c913875f1aca368c3b39201251a1d5404181ab193635ec819939b2552445a64dc62d1d1a4f3464d853d1dd2387c35c528da51a3552900c11b240239d48a2875499fb34543ac526999c249a2681cbaf1a0633f48395223a5be488c92950e7a1ce4e243ad93850af24f6487390dd0ebe4e2467090ab0eba486c0558f230eb6414478650aba1ce4e243ad8579270a4f6485590e71da643743af8d1f27121d643ad8579270a4e946708feb1d9e1d9c7f28d992265430e3b390c318de3c02767cecf07b61b8433684eb0ab61142855d0dd0ebe45cc7b950e7a1ba1d7c87391731ee5439e86e875f1d62439c855875d0aea1d6c6708d3b22be3bd43ac50ab99c243743af8fc10166486a873d0e721ba1d7c05c8eb0a1cf33848738cef21561d6467090dd0ebe42a405b80b31ce2347c69d91370af24e14767921d1b461d543af93cd1af643ac0ad90671c0143ae6bd912b21d604949e78fa31fd648a2855d0dd20da1d7a97acbaf1b820e349644c7998f21da286ed0dd19c24bd490e90ab20324d141c290a6a15737b486e4f31a0a233b478350dda1ba338497a913aa1bb338497a90dd1e621d6c85591731a76327c89b87551e363f6264fd21d193d3f6667092f5243a1d6c69d8fd90eb2368c76790cb270a37e48ca92e11af615e46088fa322d644ac893875d265a200498e876707b611448448cd922a14c766708d2526e64c7460d92f8a65b3b3c99693ab0ed2495c3b34c11a5ea338428b91270eb93f6667092f52506449c3ae4f3199c24bd490e8e5d214e310c97a90dd243a3cc48028ce10eb2368c76790cb1fb237e48ca90e50af24bbc8518d7b1cba34ec6088755024a06ac9f187690c4e1ae4893875d17fa34b46a28c2f193a38ec711845097fb15e45fe8c090ece369c98253e38eaa049480282a927c634b48c887670c5a30248d5d1ab21c130462bc913724ea15fc6084f3199c24bd43ac8da31d9e432c67092f5243a3cc464fc35f214d3cc63ac8ce125ea368c7678fd9214643747988755193e34b46488c11211a338497a90dd0eb23cc43aa929b25ae1d7294dd29b280a40146928d4f210542361e88ecf0ece19b431686e10d724234844938719ca17249e39182993f338497a87591b463b3c7ec90a318e21da490e82a91cb9324697a87591e621d54696807719c24bd490e90dd1cea37ec92881830eba15d43ac8da31d9e3f648518c9107a2327c6bd8e4909924a943b3866d0c5a1b842288e730d7210c46609206a54b1d64a0286e521864774952917320053cc60928f30a1bb1d6468a90aa9a37346c86e52f5a7124bd2717cdd7222a32c481792df12f626444d88fcb14223a4c9e990451ae638bc9c58d871b824dec8d052f59da64a0c3ae93890eb64e146278ed319c248748288ced0af24bd491d924520d24c443a790771e9e30fc1cf52f59da64e2497a5351a74a4d443b350ab99c242ac05c8ce11ce233b43ae9403243a40641c290a6982345cc6708e7118223d0c8558ced1ee61d74a0190dd0a4e145c0598dfa9823338490e8ced0eba49b4a01ced327124a0a90ecce124393e367a1906d1a41487690e875b1f1a4e142bc94030eba3fbc3ac83170ed212e4608921918be37dc767862727263b6c9758f8f187a34ec3948e951a663d548068ea509d5500ea018ded18be41baa01d4030ed20c5c3ac512799da449aa01cecf182248743ad85791f1a4e1490c8c5f1bee1d643138d41062e432c6fc91950d72500c9b692b90eb615e49c28f4319da36648368f750a5e348466c87292182349c8f9536da43a1d6c62f8f8d0eb215e49c292191822189c6a08ecf1bf2432c8ca86b9280612e48b58313062e4e4c6fb936d1e8633b47b28d9920da3dd485c852f1a4244c466c87291bd643029b6d21d0eb63e3462f87590af24e1490c8c1126da449c3ae8517143a3b3c6a08df92196465405b8fa1265a2f347e18baf0c4e1ae4a0184b922b23704189921122d64bb43aa831715f63b6c9c98d7b13762dbc5019215222a3ccc9139029255226247c580b31a764d7c6d28d7d1efe005452293a32351500e3ad85792806354c3ae9127a0a23cca608cf8d243a1d6c2bc938518be45cc3ac83170ed2304476786271b46432c6fc928b232a1ae48938d532165449e8b9857909a642cc05c8ced224e3b7a608cf7b2515487690e87589a671c2c3818d32a817392c90891a91b81487662f8f8d243a0c5c3b4940b18221d9c93892a91f163e743ae81151f2215d4977927527261d546bd808328213e76a058c5f1d9e368c7ce92210ea930467678c5f1f1a0c5c3b4940b243a1d74370862518223e2c08a85751fb20f6c9828df70cda3f642ba876908a2457c9108433085e10c4770928b0eaa41ec71b93aea60b4bbc9828ecf22a219b42284c1187b63f642ba8cef255232fc93890890b7e3b3c8a88450a43b317c90e80b920dd3e363af906d1b0639c43ac91731f1a41443ae92a924be30443af906d06c2347c62f8df7062e3ab48c7816502be059c7c587691cd21d6c87b8f971f7e4d3c6cf8c31183a1d9c98e93fb1d9e189c69c4f8d8ebe41b46c18c5f1e6530463af906d1b06317c6088f33a03202e48544c11a55230443ad8759231f1d7c8368361231d3046828875d2552497c3af906d06c2) (ReplayFast.packedGroup 6 0x1da2949c7712786411c9498dfb1eb23d7c6c2808322d63adc3b48759062e4fae3b891f122764faa949cb6f0ee24f0c502904723e233f44c4913b20da1d7c5228759137648843aa83d30dc218b45e69293214e0d741c2838b07120d7c8b49271203242b45b08ba7200a34b45678cbf21064bd49288c09211235346db8dbf0b92172c694905725154bc690a9115137632c2949cdf727861dc48239293062e1d62949d2930eaa48843ac53e99d7a4fa29f5d00506be4faa9e1c77127861d5425b904719fa4bc47f791731b6d3fbe9e1875525e215bc25b8df51fde3dcc3af52f1a08e4f0c97887690eb20c5c8f8875d224a49941af8e9ca7871dc48f893c31d664f0c8f890a70ed2020c3ac81250356492c823862d23e2381c6fb90870e9e3bb46b28c011ffe33bc6ff5087a7861d64189830f1bee1da404181250356421c82386e123e2381c67e929723c212cc25c853925de4d3c9ea8e95191634cc3ae8f8d1cf63afc62a90e519a2463c9758ec6a5df14e48f092ef208e47c470391731fae134c6b293ed1ee63d0c8cf8ceb0ebe40a49408c53264d4a5e189830f1bee1da409286e124964bbc8f88e07252e47a48b98fd71aca4fb47b98f430eba1d7c2b78fef1936363c92790b8a3d31da437092ef252e18b40418e0719fa4d3c645875d23d247746918f83218235ec65292e49917020c8f88c8b19da42529e1c759010604940d5908725de4f0c93a856f0eba47c4892835f24c94f0e04181250356421c9e1924b25de411c8f88e070dc218b476191731fae142c2888d6524723d0c0e28ec90ed23284736875f193642ec6bd8d8f21723ba4993931d0d72309494791609d873b0c1b0875e9d87411c3708083024a06ac84391f119fa073c1af913b1d8649942b78e271bee4d3472e8fa50a8613a471f8cb91b493e968f88e5d227649942b790470dc233f473d862d0356421c9778e071bf2428c87285551f4a35dc61e912b1dd24c746d2914b09d6422468084c318f2394495a90e09b4b388c9728da5185e4e5a932c75d19da4992713c1ab210e073c9e18e0723e2411c370924b0c5a389c76492ef19fa15bc73d91210a862fbc27884e907b2130c764862d0dc21ca465590a521de35ec7fc92e5252e42f495a8768995742ec6559298a24315bc82386e119fa39ec8f8913b0c5a06ac84392ef1c0e37e485190e50aaa35ec6bb8c3d0e5212cc25c8ee91d2a34cc89087750ed2325c18b91911ca246aa713cfed17f2389c99b87290eba34846408d258ade3fba761d3c3208e47c467e8ec31aca4d347764ec3a49618b43708e0719fa4c347649101247a3cdc76185430a7a1a4c924869709e213a43ae83d91f094d367f68ebf1c4e4d243ae5047a3e21d9c93894050dca411c9a6905122761d743ac87711a4a0e041c2838306be0d849b29129200a1d7c08a8d7f185a39d40d58d2d25de15bc60e927520364c843aa4d258ee21d648f88767280a1b946928e071ca631147c581151f22488473a87551b0a4d0c8518fed25163c7a7c8d1f10ece49c4828875d0eb234943b88c45231e3e2c08a8f91062e1da472994050dca381c92592ef0ade49d478f86270eaa45cc0418d651f923ffa622d1f1214d394e8f88e53214e47c489d90050ee21d643b3927120a21d746928f8b231e04546bf8c2d1cea06ac69692ef0ade307493a875500724c82729c77113761d649a68fa123e21d9ca0290470dca49c46928d491cc23aec9858b6f10022f3472990a71d663f0c6228c411bee3e2c8c7876915f62b949bd90a9206a29148368e01182540d67f68cfd131247c43b39271269a41443ae8f871bb226ec7f0911512f626444d88fcb142e40d495f8e8b209649a446e87591a4a1dc47c5937b239a4f4c82281151a8637dc7d08bcd1f862ebca0290471c0e374c6e0918b17522e9c8ac83910e1a1c14738816722f638bc46193b501424614a08517b8eb247c43b3927120a21d74a0286e5140a45ec8e5856f1c4242f480d8ca51c75374e7c388dd239a49ec6e98d6926be4bb450250a999fa2624828875d1f0e37647f0911512f626444d88fcb142e40d495f8e8b209649a446e91cd27a6411457d8769175e40a47f291f11c0e42a4945907f1d5e4a441c887290eaa29145d393e51ede37042e98d2324f648c45028d68a69b47c43b39271269a0e5495c534d8ece1dc43ac91f124e24d343b48317070e429a9a6d34d1fda1d646f891f10e9e50148238d251c0e4fe4313914122e63cdc8c28755024a488404181ab1bbe4a529a6cfed0ee21d646f8926923e21d3ca02904724e240a46928fe51c0e37dc9a686270df61bf48a08f37214e46143aa81252442020c01c92f7035602fc3af81b324654616638918519a14d363b491f124e20e1c7594df1a3e249c47bd839525714afe50e8a1f23e2381c67e8f691f3641449f68ced22e63afc85492bf0ece1d64370862d27de1dc49c4913b20de314c05886b91be215bc7dd8755024a4d340c18d2d241636f26f8ca1f1cea48848b58df0a57f4b5c9c48770a09b47348ae8d79222a4b7c4d78fcb142e25ec4c889ab2236284c8268de3244a39f457a90351f9e41146e492bf25823d746b6915b25aa4fda6b4d1151f0e25ec4c889ab223628348318d6921e2287282dd05d20b6291c90a8e909c0f381c67087709c0f1d643b893891b4549963ae8f6920a2)) (q (ReplayFast.packedGroup 6 0x31246238c751e9e34c40b3815f19d234dc8928fb520d24342714ce87249233b465f906f1dd21d9c3b88c4f1d3e1d5401c90771c52428491d4d9ba55e4924676875920a24ae48218e852412390c5b78e9f242a1dc48738d151faa23744c49329175e4bc44dd8d9b247647448688d85195e39ac8b591251fce351c8ac874f10022f347d08fc31b824edc7f28c0f016a1d9c56792a722164e9418990ad267e310c62d8a451a5a4244960815d13423d72885d1151a2a262496f8fe1275a375c88590e711ba35cc8da9211239a3c949e9937d15862b64715917520ba416c52292c11bba0d8469692ff26354ede8ac8ced175e3e845e68fc31b8234544c490e711ba414495c8fed24122dbc8378f05189e48446748f3506be0d846968a4525823d7279ac39f1e9e3cd49db4ce9a0a233b46fb836d1e1633a26cdc7711e0233b43ac905125723fb47218feb19fa38a4834835f22ae02a48378f051b363f9c3a78801073e0afc35c4d9b8ee23f5499491732572410c7f6909d1b363c5463d8c3f18e93c0682886e51e023f9437087669c4b18b43a78e249c87390c7c48f7b1bda37f474f87551f363b4c916906f1e1240643ae902919fa34947078faf1a161d6495c8ed91e863a048b98eab1aea48c421d8f4123c53e6e7c48dfd247633f47cd875c9c87439c3b84dfd9bfa3e247214dfda70a361474f87551bfa00e43b386e11f124e147bd93551e52407c74f87551b0a37f471180390ece347c8b991dd0eba33b495c4d1fa2e6347c8928d8d25721b847a18ced20da3e34275875d0e5238547fc8d1a9db33b643b84e9f9d3e1d7467691f11bea3fb495c4df58ee21d6468a8e9f0eba41446c18ced208e37d495c8f7b279a3c848fa8ed31c6a49c463893430ece1da43169276a79b360c6fa9157279a4bb49a18ea10ed1455e6a08ecd0ed14e266fb8e691e9d4a4e9499388a05f4a4c81752f1a5264bc2826d293209935a69498d68a0b74a4c82d4e2fa52638ba7c6cf8d22ad502e949940aa71f4a4c9c74d9d9b3a455a8b6d16d22ad36869498da122ad4b7694992dca3fb4a4c8fe5285a50a455a91bd23722ad4f0e9e18c7f22ad38967129156995f32bc8ab51b7a36e455a81dd3c32076455a658d293196147d69e191f522ad42868509156a387470c8ab5197a786465a6ebcdd72095337666e9156a39347248ab52c5a5264b12995d32b22ad4d269a49156a73b4a4c9ce4fcf9bae3f3a884cdd722114436949910ca3a34f0c8e84fe79fce455a70fce1f22ad49de9e192769e4b4a4c792520fa41e455a671cce322ad3ce679c91569f033e048ab4d8ba786362a9f8d29327e13eee7dd9156a72b4e548ab4f5da5263d7291dd3c3247538a67149156a81b50348ab4f79a5263de280fd01f22ad348669091569c334f0c70c514ba296455a626cc4d22ad472e8e59156a6c34a4c9b05111a5264442847d08f22ad4abe9e192aea4f349e48ab5283a7864a0a7fad3c31fe94d8e9b19156a33f467c8ab5231a462455a976d2ed22ad383e9e18e0e9d3f4f0c74f5179a78645e2747d2931d1d41069499040a0d341a48ab506ba0d6455a7edcfdb22ad3c367869156a3d747ac8ab4ea79d4e455a740ce8122ad39ae73591569fd73fac8ab4cfd8a2e455a719ce3322ad381e2599156a08f12dc8ab51258972455a868d3c321a13e8e9e18fa2a1eb43d48ab4bef97de455a9c2d38522ad37d66fa9156a37315048ab4e8d8a76455a7cfd293141932969498a10a75b4a4c50a4d618a36455a91fc57922ad34962b791569b1b1fb48ab509da786427268fc52d22ad4c7e29991569ce314a48ab4d89a5264b5456a90611b122afa9a0ccbf1fca4d0268ac7710eb247c468a8e71263e33b43ae531fa2ae1d6498f83171a3e1d7c6c68d250ea93b5e76b87709a3f347c3b84e87a2ae4f0c5f78e86a12f313c6079096a63f1d648ab8769263e48fc6388df51a82428a98fcd151fda3b643b8523f8ee21da46a08755023a3454313923f263e3cdc6b093ad279a4a7e8ab8ced0eba15bc94f9156a75b455c79b8d611a3e1d7c9d68df7194a33b43ae856f253f387c67186b8a63f347c3af8755006e1da498f93ad1bee4a7c68f875f1b0642cc652d3c322ae33b43ae856f1c1e13842728f8d0e514a7e8ab87691af636146c78e6b21224a7c65290b3218233e47cf531fa2ae4c7c7468e6a9baf375c949d3c31405455e9e1875a9bab37548ab875ca71326ec658502f9bae442481792f1148d4f0e9e193890ee13cc63ae90771e61349625b8df51a494f0e9e192930eba46e48f891250ee2411c7038cfd0c5a3334676926520de41447b48ebf06be32fc1cf93e9234a1ae2666d04719fa47c4949875d2786381c66691731aca3fec3ac8e130ebe48846bb8ee70ea933363a790470c5a1b849e192930eba46e48f89125199a303c6968c431bee1c8a666ccfd0e9e4a4c3ae9249208e381c666862d0dc24f0c8dc91f1224a40648bb91e5200a34b46fd8fc11a8a06bc3af8fdf1d7e49b491e87250e96468a8f2d0470dc218b43a791f1188645de6fb87229887429c6218e5c99fb4a4c3ae91f11f354a4e8f892931c864f0c794917319fa411c7bd917723ca44ec9859004a5274f0c82391f119fa4a4c7388cd11cea45ac3ac9173244236dc3aa4cd1a3e24a4c75f87711c0e361404180770eaa3344638934327d6) (ReplayFast.packedGroup 6 0x382691f91b91d1a4c7c8f88ed31a7638247598eb51c3e3afc9b28ec9236d387e91f8e8d21ea47c47698e1f1d4d4ade91f93d11a12341c8f88ed31b463a3487a8e4310024adc70f90c11c123acc753cea719024a12860d0c121024b8c6c7929f1d4e33e473552b7900248fc9e88d091a0e47c47698da31a2a46e47468d3b1d3e1d5485992b725724d942748d9709e21ca426384c3270a1a9c6618d850ed2324c34f916c9b0b47c47698da3263e361489d8755212e38247598ecd1d6a34b4764835d1abe3f943b390bf07b233947c286971cd5357e8f88cef1abe42ba9c2ce9f0eaa48fc74691b923e2365c7698da3263e4e146c2913b1c86404c99986b920de33bc05f90c71f5e324c84b8eb31d9a34b41ae8d5ea7a348fc8f88ed31b4634545d791b91d1a43d45f793851b0a34ec7218e9f0eaa4f4440092c91b6a1cdc88f911d19c642cc95b92b926ca13a46cb906b09e234146a784c71ff245646e08fdf1996340499986b919de3ba49e787671b6650248be8c971a393f7e87a923f1da639ac7ef916d0e8a43b475a87689a03345491f91b923e23b4c69d936520d634046948da313124e1446e8caf2276390c5b78e9f0eaa48549da9401212e3b3475a8d2d148a4b044dd8f5ca803262490a911528023e1c4bd899113624ac465292f1247e46e48f88ed31a7641ac6808d291e7e4eb46eb89ab276a4a747cf904f27a6411434d869f1d1a13c426184c71a0a390c3b48cdd13764b5c6d04ce3a47e3a3498f90f523e23b4c7218f4319da41b470f8ce3199642ec9b1920f218a382467c90c71f621ae29e8d1f11da6368c68a91b91d1a361469d93d122e64d948fc8e1f0d6e431c91b53d1a3e21d548358d4f1c3618b431387670ed23f94917805727a1386e70d8724a47f390c91f8f01143a485488a875d28024a0c4dd8fe1275a3a2c6eb8f8712f61dc468a8989132226c49588ca51d264f4c8228d25255e33f4868912522b245ac3ac8d8b195e361446e8b6f1d3e1d548e08d491c0a1d3c964926f00ae0c5c84b9257175e46bc3b38dc11ae64e349c5911b1f3e418c9be9361159245d473e93cb2222396c9d98eb4a4df381496491c124de42ec6a48ccb1d3e1d54721923f1e021d746928d8b19fa434494187591c3a1dc468a8989224a26ec65792af11ba3e1c50e8b6f242a1da457d912f1c7a3d0c8368e1f1d4e4c8c8f59337148a33e48f99029262e4ccc80c8f05175e313c8d78e2ea62f41b47a18d150eba3fb47d8928b262e3f4c9a44e05a38249bc85d8ccb1d3e1d54721923f1e021d746928d8b19fa43443ac8e1d1a2a361470287691c7a3d0c8368e1f26464d0435a8fed27ce4a2c8a54e3da47e4ae48b690b29c0b47049378e9f0eaa390c91f8f010eba34946c58cfd21a24a0c3ac8e1d0ee23454892916b1b0a4abc02b8317212e495c702876722e61b8483887251c7a3e3468c8ebf229638543588e2321a632fc9cf809b2385470674f87551c8648fc780875d1a4a362c67e90d10eb238743b8912523a228747358ce31d7e470479b8d411b4631443b451c19c8648fc780875d25061d643b88cfd1a4a362c8e890d1224a338c8599329175e4ae48218e8526ca287490a911528023e1c4bd8d15131226444d892b1194a3a4c4dd88dd23824e3488d8f9f20c64df46b9938b26c245d473e8ac51fc24eb474593d3244a39ac6a38dd7208a4abc8ac8caf16de3a7c3aa92c91b82484c94391cb1a5241045f88d5d001e4ea46c9903d15f60c5c84b92c4a50f44948ac8baf1b8232bc3ae8d2516de1b7426493cb250e423c6d04e1d8c5a189c3b387690072423a964c74f179a4b22671ce6b0eba34947a1906d1c3e338c70e8e1526464d4c64086b710024a7a91fcd830ee13c063b88f011a4a287c90a9115241248fc46e8d731ba2488c6ea89b1256232947498d8d1d0e4924676875920a24ae47f68e431a2a2624949902f27a641147a68fe52762303c05480b1016a1d9c56791f51e0e3a6c709862d195e39ac60b8fa1179a4a9c7e18c091a5a0d7c8ab839f24164cca604cbaf1a2a262490a9115241235cc6e892231baa26c49588ca51d2641447218b6f1d3e1d54960818f1812376c5228e7f253a45747cf8ac320c62b6482e91751c5637048d0812b274a3a5c62d90ac9e9b1d646768fd5265245cc7808d251b1a414495c90431fda390c74f875520de3d347828c4f1ce241dc7148f31237e47d46338c1721ea3c548508f8b1a6200e41ae87670c5a3cd2738cced0eb241bc8288fd51e063c147a6932922e63c0469292b920863fb47218e9f0eaa0d7c738923b1e2a0e841cf8c61187e311c63a9148988f33b41af839f188e312461f83a1183e3f5499492b920863ed40288c751e9e34c40af8d369ce3455c1af8ced1faa4ca482892b920863fb47218e9f0eaa39c46ce906921ca428c6338c0b1af64c643a783a1073e305460f8c3f188e3ed463a8d371a614c668ab835f19da3f5499491732572410c7f68f1f26324fbc35a82bf073d4c66313931921313c06743924919da1d6482892b920863fb47218e9f0eaa3c046cd8cbf1dd241bc3b387711faa313c8b993291c5233a48ab8f811e3e434484e90691cd6373c77b8f3699d33a1c9248ced0eb241446cd8ee90ece1dc4714835f1faa4ca469a8cbf1e0a41bc95792b920863a7c3aa874f10020e841cf8c1f187e))) (q (q (ReplayFast.packedGroup 6 0x4e946278dc1226a43d433291d121ca1ae47f58e331e7249ac1608c68a26b48fc72191b9143a44248c08d1513121d747c38dd91e7e4eb47458de3208a26bc9ae8fa91f4e4e346b98de7271632946dd8e931f3e4574831922520ba45d4562921313764e3a838d23f1d3e34948368771268a18b43708eb11fda360c9b2836120e244d49869389214e396c79b91971c7a44f43b450b38ee248fc8368d83216645cc3a78fe71a4a1d7469d93d521e634d43b34d3ba47e3f9c692875d20a241b46c190b3268a1d3c7588fed22e6396c7348d3b27de1ac465f8f029a7748fc74f91b920da360c3a78fe71a76313c9d28d8d0c5a1d9c7f2922f1c0240ea69dd23f20da360c859917306c234ec78f90a69fcf3a7c91f8eb11fda41b49a28d83216645cc1b08fe70eba42745f7917920b2424c853509da47e41b49a28d83216645cc84e912519724e949a88da319c132e665c8ff0a13b3a7c84e4fe79d3e1d3c7f3909d247e41449248eb11fda41b49a28d832166372c8b98f2f1c4a3c549dd4ce1a47e3a7c316874f19c2345469d93a70e4a386c7ed91c90eba40fc9868e189e5f48fc9948f2f21654e7691f91b91c8634547c388dd131246049ce905d132235a44bd8e6126b63bbc8894ff1a47e1d3c89290471c0e1d548b587690c4e3fc43f89142a2d748fc3b390470eaa00e48b58fe519c20c5c02b90c31c9932e691f90470eaa3f6c70391250dc218b43a79143197250326e1d23f1b863a1495c4e9f9d3e47c491f8fed20da4ae274fd23f23723a7c7698eb50ed2189c976877119c21d6469d906d267e0d847b9913b20564d946fb831302ce05940af87290e463e5c87b8f53204231546188d2d1f1630bc9bc4eb5a47e3b4c75a4e9fa47e3b4c6a08eb50ed1390e8dc8a46a47f1d7c8dcc7590ee246e491f91f11da6390c74f8da325f218b467e8ced20de41447898ebf197e42b405880b50152428c75e8d7b20ca47dc7838e9b182e319c62e90671a6147de8dc923f23e23b4c3b88da319fa33b475f90a31af643948fb8d7720a241bc78980a920d202d40588c0f26ca4b5c97c862d1a2a34ec7218e9f1a4a3fd47d18e7b22d6342c8488c5b1bee0c5c39487691a664bac6554c5ba3e241448568c5b20de33b493b8e5d18863a0c6b58db099fb4b5c97c862d247e47c47698da31a2a46e469d8e430eba33f46928fa3242a431c9458cfd1a4a3e8c6858ff51bf2439435c8d7719ce34bc66c90bf211232246898cc109be13541ec91cb1d8e166c6998fb6a5171d748f88d3b1fda3afc9458f8d26921ca290ad1b90eba33f46928fa31a2a48fc8f88ed3242a3fb475f928b26923d0a90ad1b90eba33f46928fa313763fd491f8d0b22b23e1c50e92d7159e4be431691f11da61dc46d18d3b2276390c5b78e9f242a37e487290a3220235dc9648d7d175e3ba46e08a45255240648568c0f222a30a475d8c6127d1445690a91151a2a262496f8fe1275a32c46eb90e711ba48fc8f8897b132226c49588ca5221a4f4c822915d244a3724769913b1c862dbc74f8eef1a5a4e34960911b20723e7c7e890631d1e4174830917525aa39f48268af115ea34a46f78d02a553485488a87711a2a262496f91b90eba33f46928fa313763f849d68cb11bae439c46e923f23e23e1c4bd899113624ac4652910d27a641148ae92251b923fd468591591b82287496b8acf25f23b4c7218b6f1d3e4aa475d8eef1ae64e349c5911b1f3e418c82e91751cfa362457a92d116c24e8c1c9838318463f54853904d02be268275dcd15131247c476991151d763b34621876915f60c4c7c593df28154b5e97c862d247e47c476987711b4634544c490e711ba46e469d913b1c862dbc74f8755242a44547f2803925ae4dcc93894050eba2ebc8148cfd1a4a3e1c7d1916b1a1648447259025137635e46b491cd21ca428c8808cb1275a4df49e98d7b259235f46eb904526d637045228f1b20ba345c8ba93a0a5f348fc8f88ed30ee2368c8dc913b1d3e1d543b38fe500724b5c938875d205233f46928fa322d6342c81290a31af64be46fb8c4322563c6c98e52f9a42a48fc8f88ed30ece4b5c3ae8f870ee234544c491b919fa34947d189bb21ce23749b98d0b242247346b4937d143a3a7c8b58fe5245e368c3aa803924e240a481290a31af64be49af8f7f27164d848ba8ac521ca35dc6fc8d79275a44546588dd727a641149128e4b175e2b445e68e4316de3d0c95c8e85208643542cf857d1f4229147e18dc11ef24e8c611904ca1ab48fc8f887711da64b5c938902923721d7467e8d251f463d0c9b28da31d3e1d547f280391a1640948728d3b1c8643546908f9922fe3d52690d23f23e21dc476992d724e240a48dc875d19fa34947d18f4326ca368c74f87551fca00e468590252146439469d88011afa34843944f43a3e23b4c69d8f431f1a313439588010e5140963ae8d2523e2368c68a90e722763fb481292031d7e2fe4758928b1e323c248cf93491d02483c8f58ecd0876130ca078f48a3731d6491f91b91d1a4c7c8f88ed31a76390c9e8875d249233b496b906f20a239ac95c8767197e02a48568fed0c5a3c1c74d8771182e319c0a18f8b24ee368c9b29407267e1da435c84e909e23b2494783d9098a45829e8c771247e47c47698d3b1c86368c9e88d071a124adc8bf8e090ed2189c39190c126c9) (ReplayFast.packedGroup 4 0x26bc69290b30ee20d848368fbb0ece4dcc6c18fe5245e380493c90d113763f2c6528e9322ba439c9ce917522d62bec703912522b2411c87b8f53268a2dbc46e91091e7e4eb47458de3208a2ebc7d08bcd1ee63f0c9068dc123fa40f462591aea1a33a7c8684fbb9d3e1d747dd8bef1ac248ea7ddd23f0ee20d846c18fbb1cd2350476b87689f7748fc3ae906d1a2a1dc46c193650dc234947dd8f7320e24d143168eb11fda44d487a87289ee748fc8dc87550ee23dcc1b08d83189e303c0428cef2056429c617816702ca057c7c590e1183a4bf287ad23f1c863a7c8dc90b320da1d743b893451d623fb487a935d1f4234546929179179a3f0c5b790e711ba2874884918113123e1c6ec8f3f275a3a2c6f19045135e2ebc7d48fa7271a35cc6f3938b194a36ec7498f9f22ba418c912905d22ea2b148728e3321a244948ac89bb1b824e3c9094e33a37248fc9ae875d216641b468a87711b064d943708d251f763ac47f6934516de439c46e8f7306c23e1c50e8fa113124604719932b24f2464c0af8ba725ba429a872ce9f247e48ec87291b3272943d691f8e9f1a4a45e41b08d8320da43d46a2866523a2436487285c71e72497c7855135a47e3a7c8dc90b31f422f347e1875d1a4a18b45b790e711ba0d846c18baf20da37dc38b90a71752)) (q (ReplayFast.packedGroup 3 0x460468a89892412439c46e911325be3cfc9d68fcf135e307c8ed8b6f1b863b146e593291d3e3e1c692938d1bce26ec6528cb1223644346f18f9f208a4f0c9ee8afb208e37749f8927a98db48fc836905123e20e846368c61038644b49ba5365a37248fc6ec877106c2463483691f126ca37dc18b8f8b0ed234d45fd50a7a37248fc859906d1bb241448f883610742463485390ad18c23e2a74fd23f237242cc8f88dd920a241b43b88361073e0e8476293a51d3e0c3c0af8eb9189243da74fd23f1d3e42cc8368dd90ee20d8482891f1073e396c61f8f211e1a48ea6ecd1b91c8648fc50e91811a2a26243ae8f871bb2) (ReplayFast.packedGroup 2 0x3ac923f237242cc8f88dd920a241b43b88361073e463492490a7274a313c70b93651cb630fc7908c6d1c023d4c7218d2d1a8e39aa721d1b9247e390c859906d1bb241448f8877106c20e8485393a5231a313c1cf8e1726ca396c61f8f2118da34c463e8ae51c023d4c9068baf1f422f347e191a11b82))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1102000200000000100012000000000080010000000000001100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1102000200000000100012000000000080010000000000001100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1102000200000000100012000000000080010000000000001100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 112, 127, 169, 172, 188, 225, 241, 248, 252] 0x1102000200000000100012000000000080010000000000001100000002000000 hsat ?_ (by rfl)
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 63 ≠ false
    have hv : Q7.OrbitH7.ext p d 63 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 62) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
  · change Q7.OrbitH7.ext p d 124 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
