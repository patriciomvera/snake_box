import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x10960b264)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x1568fc)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x141852)) (leaf 0x1ce394718a3)) (.fork (leaf 0x1be27c4b81f) (leaf 0x124818)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x12163b272)) (leaf 0x1b635c698c3)) (.fork (leaf 0x12223c46889) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x14a8e4)) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0xee5d53a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x113e2026a)) (leaf 0x1b633c6584b)) (.fork (leaf 0x20220438841) (leaf 0x1ee35c5b897))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x14968b288)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1d22a452889) (leaf 0xe2dbe24e)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x130e5a27a)) (leaf 0x1f23646b859)) (.fork (leaf 0x13225c4a889) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x16f6d729e)) (leaf 0x5702e)) (.fork (leaf 0x1f22e45a899) (leaf 0x12f82e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 25 4 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 79 [75, 111, 15] (by decide)),(pinD h 11 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(inc h 28 4 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(inc h 43 6 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 22 (by decide))⟩,⟨(up h 92 [90, 76, 124] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x10de14426)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x20230440841))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x142e7e284)) (leaf 0x1de3a4738a7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0xdd5b324a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x128e4a276)) (leaf 0x1b235c63897)) (.fork (leaf 0x16a2744c895) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0xe61ac31823) (leaf 0x1656c3298)) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3d85f0b71642984b036) (leaf 0x12d8aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x13783e)) (leaf 0x378680cf1943184704e)) (.fork (leaf 0x15a2744688b) (leaf 0x1ee3cc6b8d3))) (.fork (.fork (.fork (leaf 0xbe13c25847) (leaf 0x14785e)) (leaf 0x1ea3cc59873)) (.fork (leaf 0x1822c456831) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x13766727e)) (leaf 0x1c23746689d)) (.fork (leaf 0x17627c4d81b) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x17a6ed2a4)) (leaf 0x12620c09803)) (.fork (leaf 0x17a2ec5a89d) (leaf 0x102dfe3fa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(prev h 26 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 41 7 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 34 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 51 6 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 91 [89, 95, 83, 75, 123, 27] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 35, 47] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 94 [93, 90, 78] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x133836)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x2b3)) (leaf 0xee19c1b827))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x1428d4)) (leaf 0x1ea39462865)) (.fork (leaf 0x1c22844e899) (leaf 0x12589a)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x125643274)) (leaf 0x1ea3746c8d5)) (.fork (leaf 0x1a625449883) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1616bb296)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x17e2e45b897) (leaf 0xf25dd256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0x13683c)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x15224444809) (leaf 0x1ea3cc5a8b3))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x14ce92522)) (leaf 0x1de39c6786f)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x128820)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x13466127c)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x17627c4e89b) (leaf 0xcbd9031e))) (.fork (.fork (.fork (leaf 0x1d21a433849) (leaf 0x151872)) (leaf 0x79072)) (.fork (leaf 0x3e85f0bc1762a84d03a) (leaf 0xffdf83ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(start h 1 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 12 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 33 4 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 50 5 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(pinD h 29 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 44 6 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 15 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 37 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 56 0 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(low h 93 [94, 95, 85, 77, 125, 29] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x110e1a268)) (leaf 0x1d236464889)) (.fork (leaf 0x1f61ec3983b) (leaf 0x2023c440871))) (.fork (.fork (.fork (leaf 0xa611c21803) (leaf 0x145e84506)) (leaf 0x1e23a473869)) (.fork (leaf 0x1ce2a4538a3) (leaf 0xdfdb836e)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x12ce52278)) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x1696cb594)) (leaf 0x2023e478881)) (.fork (leaf 0x1722dc5a8a9) (leaf 0xfadee25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1388c0)) (leaf 0x1c234466851)) (.fork (leaf 0x19a2b44680d) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1576a7290)) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1762d4598a3) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x139e6c280)) (leaf 0x1be36c6789f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x1816fb2a8)) (leaf 0x13a2340e80d)) (.fork (leaf 0x1822fc5d8b7) (leaf 0x105e04262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 27 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 41, 1] (by decide)),(prev h 42 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 35 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(up h 51 [52, 35, 115] (by decide)),(prev h 52 7 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩,⟨(up h 92 [91, 90, 84] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 47 6 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(inc h 39 3 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 95 [96, 93, 91] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x10a60d264)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1578fe)) (leaf 0xda19416825))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x13de744e6)) (leaf 0x1e639c718c3)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0xd8daa248)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x12363f272)) (leaf 0x1e635c698c3)) (.fork (leaf 0x1a224446889) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0x10aa13) (leaf 0x15eeb6294)) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0xf05d9256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x114e2226a)) (leaf 0x1ba3446688d)) (.fork (leaf 0x18622c41803) (leaf 0x1ea3945a8a5))) (.fork (.fork (.fork (leaf 0x28c3183305609c12023806) (leaf 0x14585a)) (leaf 0x1da3945686d)) (.fork (leaf 0x1762b4558a3) (leaf 0xe3dc024e)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x13365f27c)) (leaf 0x3e86f0db1a43284d05a)) (.fork (leaf 0x1722644a889) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0xe21a433849) (leaf 0x1508f0)) (leaf 0x6a054)) (.fork (leaf 0x1f62ec598ab) (leaf 0xfedf63ea))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 25 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 40 4 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 11 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(conC h 4 (by decide)),(inc h 49 7 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 39, 43, 51, 3, 99] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 37 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(up h 93 [89, 85, 125] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1348b8)) (leaf 0x1d232463889)) (.fork (leaf 0x1021e43b859) (leaf 0xea1cc2a853))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x144e82502)) (leaf 0x1de39c53867)) (.fork (leaf 0x1ca2d4568a5) (leaf 0xdedb624c)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x13c848)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x10e195) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x14d8ea)) (leaf 0x10ea1b)) (.fork (leaf 0x3d85f0b816e2c853036) (leaf 0xf8dea25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x11b62f26e)) (leaf 0x1c2344678cd)) (.fork (leaf 0x19a2b44888d) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x1546a128e)) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13866927e)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0x1da1b435865) (leaf 0x17def42a6)) (leaf 0x1322240c809)) (.fork (leaf 0x17a2d45689d) (leaf 0x103e003fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(pinD h 27 1 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 42 4 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 13 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 52 1 (by decide))⟩,(conC h 6 (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 123, 27] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 46 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 94 [90, 86, 78] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x10ce12422)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x2bb)) (leaf 0xde1ac1782b))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x141e7c284)) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2a4528a3) (leaf 0xdc5b124a)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0x126e46274)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1626bd578)) (leaf 0x2023e47a8d9)) (.fork (leaf 0x1ee2fc5b8a7) (leaf 0xf45e1258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x11762744c)) (leaf 0x1a233c4784f)) (.fork (leaf 0x13623c45883) (leaf 0x1de39c678c7))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1468dc)) (leaf 0x2023c4778d1)) (.fork (leaf 0x1822c4568a9) (leaf 0xe65c5388)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x13f84e)) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1b627c4d893) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0xf61b43582b) (leaf 0x1776e72a2)) (leaf 0x640a813024043084)) (.fork (leaf 0x3e85f0bc1762c85509a) (leaf 0x101dfc260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 26 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(start h 5 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 50 7 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 91 [95, 83, 123] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 29 4 (by decide))⟩,(up h 103 [104, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(prev h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 56 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 125] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x111e1c268)) (leaf 0x1b6334658c3)) (.fork (leaf 0x1021f43d83d) (leaf 0x1ba3344e88d))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0x1448d8)) (leaf 0x1e23a472869)) (.fork (leaf 0x15229c52889) (leaf 0xe0dba372)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x13d8ca)) (leaf 0x1c23646b859)) (.fork (leaf 0x1ae27c4b817) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x16c6d129c)) (leaf 0x87)) (.fork (leaf 0x1822e45a8a9) (leaf 0xfbdf03de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x11f637270)) (leaf 0x1b6354698c3)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0xc21642a849) (leaf 0x15a6ad292)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1762dc598a3) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x13b66f280)) (leaf 0x2023846e8d9)) (.fork (leaf 0x14227c4d897) (leaf 0xd55a3246))) (.fork (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x184f022aa)) (leaf 0x13a2540e815)) (.fork (leaf 0x17e2ec4f83f) (leaf 0x107607262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 62 [61, 64, 30] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(prev h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 53 6 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(up h 92 [90, 96, 84] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(inc h 31 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 48 5 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 39 6 (by decide))⟩,(up h 112 [110, 108, 128] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 95 [93, 79, 31] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x109e0c264)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x188f0a2ac)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x13d673282)) (leaf 0x1e6394718c3)) (.fork (leaf 0x1be2fc4f81f) (leaf 0xd7da8248)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x12263d272)) (leaf 0x1b635c69893)) (.fork (leaf 0x1a224447889) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0xc217c2781f) (leaf 0x15e6b5294)) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x12b826))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x11462126a)) (leaf 0x1a23346288d)) (.fork (leaf 0x12622c41803) (leaf 0x17e2ec4f89b))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x149e8c288)) (leaf 0x1da394668ad)) (.fork (leaf 0x1d22c454889) (leaf 0xe35bf24e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x13e84c)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x1b22644b889) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0xd219c32829) (leaf 0x1706d929e)) (leaf 0x5b036)) (.fork (leaf 0x1f62fc5d8ab) (leaf 0xfe5f525e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 25 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 40 3 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 11 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 49 6 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 43 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 93 [95, 85, 125] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x10e615428)) (leaf 0x1ae33c63847)) (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0xde19c27847))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x143856)) (leaf 0x1ee39c71867)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x12681c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x129e4c276)) (leaf 0x1ae34c63897)) (.fork (leaf 0x1aa2d44a815) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x165ec4298)) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x3d85c0b71642984b036) (leaf 0xf7de825a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x11a62d26e)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x19a2b44688b) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x15369f28e)) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1622b448831) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x137e6827e)) (leaf 0x1fa3746689d)) (.fork (leaf 0x1b62ec4d893) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0xfa1b435865) (leaf 0x153876)) (leaf 0x18620c21803)) (.fork (leaf 0x17a2ec5689d) (leaf 0x1035ff3fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 26 7 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩,⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 13 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 51 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩,⟨(low h 91 [92, 89, 83, 75, 123, 27] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(inc h 30 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 7, 103] (by decide)),(inc h 46 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 38 6 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 94 [93, 86, 78] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x10c611266)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x2b7)) (leaf 0x7a0ec1682b))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0x14167b284)) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1c629c51883) (leaf 0xdbdb024a)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x125e44274)) (leaf 0x1ba3544a855)) (.fork (leaf 0x16625c49883) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0xe61ac33863) (leaf 0x161ebc576)) (leaf 0x1ee39c5b877)) (.fork (leaf 0x17e2e45b837) (leaf 0x12c8a8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x116e2626c)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x11e23445883) (leaf 0x1ba354668c5))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x14d693524)) (leaf 0x10d1ef)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0xe5dc4250)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x134e6227c)) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0x1d21a432849) (leaf 0x176ee62a2)) (leaf 0x610a212422843084)) (.fork (leaf 0x3e85f0bc1762c85503a) (leaf 0x130830))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 26 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(start h 3 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(inc h 41 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 33 5 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 50 6 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(inc h 29 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 44 7 (by decide))⟩,(bitC h 54 1 0 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(inc h 15 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 37 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 56 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 125, 29] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x11161b268)) (leaf 0x1b633c668cb)) (.fork (leaf 0x102a03) (leaf 0x2023f44087d))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x146685508)) (leaf 0x1d239c64869)) (.fork (leaf 0x1ce2dc538a3) (leaf 0xe05b9370)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x12de54278)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x14e8ec)) (leaf 0x85)) (.fork (leaf 0x1f22e45b8b5) (leaf 0xfb5ef3dc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x11e635270)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x19e27c4788b) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x149862)) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x13a66d4d8)) (leaf 0x1be35c6785f)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0xde19c2782f) (leaf 0x15587a)) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17e2ec5b89f) (leaf 0x106605262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(conC h 0 (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 42 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(up h 51 [59, 19, 115] (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 92 [91, 90, 124] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(inc h 31 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 95 [93, 91, 79] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x10ae0e264)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x18c7112ae)) (leaf 0x7e0dc17827))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x13ee76282)) (leaf 0x1ea394718c5)) (.fork (leaf 0x14227c4e821) (leaf 0xd9dac248)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x13a8c4)) (leaf 0x1e636c698c3)) (.fork (leaf 0x1a22c448889) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0xe619c32863) (leaf 0x14b866)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0xf15db256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x11562326a)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x18624c41803) (leaf 0x1722dc5a8b3))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0x14c691520)) (leaf 0x1e23bc738cf)) (.fork (leaf 0x1762b45582b) (leaf 0xe45c124e)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x133e6027c)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1b22844c889) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0xf21a433849) (leaf 0x1736df2a0)) (leaf 0x73066)) (.fork (leaf 0x3e85f0bb1642a84d03a) (leaf 0xff5f73ec))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 25 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 40 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 11 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 28 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 44 5 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 37 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 50 (by decide))⟩,⟨(low h 93 [95, 89, 85, 77, 125, 29] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x110619268)) (leaf 0x1d232462889)) (.fork (leaf 0xfe1ec3986b) (leaf 0xee1cc33863))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0x145683504)) (leaf 0x1d239c728a9)) (.fork (leaf 0x1ca2d452825) (leaf 0xdf5b736c)))) (.fork (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x12be50278)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x1ae2644b893) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x168eca29a)) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3d85f0b816e2c853096) (leaf 0x12e82c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x11c63126e)) (leaf 0x1a233c66891)) (.fork (leaf 0x15a2744680d) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x1a61cc2a853) (leaf 0x1488e0)) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16e2d459893) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0x140850)) (leaf 0x1be36c6b85f)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x154878)) (leaf 0x19222424809)) (.fork (leaf 0x17a2d45683d) (leaf 0x1318b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(inc h 27 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(prev h 42 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(prev h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 35 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 52 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 123] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 105] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 94 [90, 86, 30] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x10d613424)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x2bf)) (leaf 0xee1cc1b833))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x14267d284)) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x16a2b4528a3) (leaf 0xdcdb224a)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x13b8c6)) (leaf 0x1b235c69897)) (.fork (leaf 0x16a2744a893) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0xe619c31823) (leaf 0x14c8e8)) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1ee2fc5b837) (leaf 0xf55e3258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x11862926c)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x19623c45883) (leaf 0x1be36c678cb))) (.fork (.fork (.fork (leaf 0x10c14b) (leaf 0x15069928c)) (leaf 0x1ee3d479873)) (.fork (leaf 0x1622b454831) (leaf 0xe6dc638a)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x136e6627e)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1b627c4d88b) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x152874)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1822f45d8ad) (leaf 0x1025fd3f8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 26 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(start h 7 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(pinD h 34 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 57, 17] (by decide)),(pinD h 51 1 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 91 [95, 123, 27] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 29 6 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩⟩,⟨⟨⟨(bitC h 36 0 5 (by decide)),(inc h 45 6 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(prev h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 53 [55, 61, 21] (by decide)),(pinD h 57 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 94 [93, 96, 86] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x13583a)) (leaf 0x1b633c658c3)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x17a2d44e895))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0x148e8a288)) (leaf 0x1d239454869)) (.fork (leaf 0x1722a453889) (leaf 0x12789e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12fe5827a)) (leaf 0x1b235c64859)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x14f86e)) (leaf 0x4f01e)) (.fork (leaf 0x1f22e45a8a9) (leaf 0xfcdf225c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x139842)) (leaf 0x1b635469893)) (.fork (leaf 0x11518f) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0x1b21642a819) (leaf 0x15b6af292)) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1e62ec598a3) (leaf 0xeddd4254)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x13be70280)) (leaf 0x1e639c728e3)) (.fork (leaf 0x13e26c4b81f) (leaf 0xd5da4346))) (.fork (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x185703604)) (leaf 0x13e25c0f817)) (.fork (leaf 0x37c3f8600bf16c2b84f03e) (leaf 0x1328b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 43 5 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 14 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(up h 92 [90, 84, 124] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 48 7 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 79 [77, 75, 15] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 57 [59, 61, 121] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 95 [96, 91, 87, 79, 127, 31] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x10960b414)) (leaf 0x2023045f8b9)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x1887092ac)) (leaf 0x13e26c0f81b))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1418d2)) (leaf 0x1ce39471863)) (.fork (leaf 0x17e27c4781f) (leaf 0x124898)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x121e3c272)) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x16224447889) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x15deb4294)) (leaf 0x1ea3545a875)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0xeedd63aa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x113e2043e)) (leaf 0x19a32c6288d)) (.fork (leaf 0x20220430841) (leaf 0x1ba36c4e89b))) (.fork (.fork (.fork (leaf 0xce12423843) (leaf 0x14968b514)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1722c454889) (leaf 0xe2dbe37a)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x13165b27a)) (leaf 0x1b235c4c859)) (.fork (leaf 0x1722644b889) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0xd219c32849) (leaf 0x16fed829e)) (leaf 0x5a034)) (.fork (leaf 0x1722d44c839) (leaf 0x12f8ae))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 25 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(pinD h 11 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 49 5 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(prev h 28 4 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 51] (by decide)),(prev h 43 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(prev h 14 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 25 (by decide))⟩,⟨(up h 92 [90, 76, 28] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x10e615266)) (leaf 0x1ce35c678c7)) (.fork (leaf 0x1ee1dc33837) (leaf 0xea1942a845))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x142e7e4fa)) (leaf 0x1de39c71867)) (.fork (leaf 0x16a2b4548a5) (leaf 0xdd5b3364)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x12964b276)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x16a2744a815) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0x1ca1b434865) (leaf 0x1656c3584)) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3d85f0b816e2984b036) (leaf 0xf75e725a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1378be)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x19a2744688b) (leaf 0x1d239c728e3))) (.fork (.fork (.fork (leaf 0x19e17c2784b) (leaf 0x1478de)) (leaf 0x1e638c59873)) (.fork (leaf 0x1e22c456891) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1376674cc)) (leaf 0x1ba3546685d)) (.fork (leaf 0x1b627c4d81b) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0xe21b435865) (leaf 0x17aeee2a4)) (leaf 0x14620c11803)) (.fork (leaf 0x1fa2f45d8b5) (leaf 0x1035ff260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(inc h 26 7 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 41 7 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 12 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 34 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 50 [52, 54, 114] (by decide)),(prev h 51 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 91 [92, 95, 83, 75, 123, 27] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 47, 103] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 38 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 94 [93, 90, 126] (by decide)),(inc h 23 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1338b6)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x2b5)) (leaf 0x620bc1682b))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x140e7a284)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1822844e891) (leaf 0xdb5af24a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x125643484)) (leaf 0x1ea3646a855)) (.fork (leaf 0x13625c49883) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x161ebc296)) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ee2fc5c8b7) (leaf 0x12c828))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1368bc)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0x19226444809) (leaf 0x17e2ec5b8b3))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x14d69328a)) (leaf 0x3dc3f8780ef1d43985706e)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x1288a0)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1346614c0)) (leaf 0x3e86f0dc1b63486505a)) (.fork (leaf 0x1b62744d893) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0x1d21a433829) (leaf 0x1518f2)) (leaf 0x2102202402803004)) (.fork (leaf 0x3e85f0bc1762c84d03a) (leaf 0x1005f93f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(start h 2 (by decide))⟩,(cycle h [21, 22, 23, 24] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(inc h 41 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 12 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 33 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 50 6 (by decide))⟩,(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 91 [92, 95, 123] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 44 7 (by decide))⟩,(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(pinD h 15 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(prev h 37 6 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 56 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 93 [94, 95, 89, 77, 125, 29] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x110e1a432)) (leaf 0x19e334658c3)) (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x2023e440879))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x146685286)) (leaf 0x1f23a473869)) (.fork (leaf 0x1ce2dc548a7) (leaf 0xe05b924c)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12d653278)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x1ae27c4b893) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x1ce1dc33847) (leaf 0x14e86c)) (leaf 0x5)) (.fork (leaf 0x1722dc5a899) (leaf 0xfb5ef25c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x11de34270)) (leaf 0x1e234466851)) (.fork (leaf 0x19e27c4888f) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x157ea8290)) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1762d459893) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x13a66d280)) (leaf 0x1be35c6789f)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x181efc2a8)) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1822fc5d89f) (leaf 0x105e04406))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 42 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 13 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 35 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(up h 51 [59, 35, 115] (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 92 [91, 90, 76] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 47 7 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 95 [96, 93, 79] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x10a60d418)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x18bf102ae)) (leaf 0x15a29416825))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x13e675282)) (leaf 0x1e639c718a3)) (.fork (leaf 0x3785009f1342584701e) (leaf 0xd95ab248)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x13a844)) (leaf 0x1e635c69893)) (.fork (leaf 0x1a228448889) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0xd619c32863) (leaf 0x15eeb656a)) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0xf0dda256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x114e22442)) (leaf 0x1ba3346288d)) (.fork (leaf 0x14624c41803) (leaf 0x17a2ec568ab))) (.fork (.fork (.fork (leaf 0x101147) (leaf 0x14c69128a)) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1762b45588b) (leaf 0xe3dc037e)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x13365f4bc)) (leaf 0x3e86e0db1a43284d05a)) (.fork (leaf 0x1b22644a889) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0xe21a433829) (leaf 0x172ede2a0)) (leaf 0x72064)) (.fork (leaf 0x1f62ec5583b) (leaf 0xff5f725e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(prev h 25 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 11 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 49 7 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 0 (by decide)),(inc h 44 5 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(prev h 14 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 37 4 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 55 5 (by decide))⟩,(filled h 49 (by decide))⟩,⟨(up h 93 [85, 125, 29] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x10fe18268)) (leaf 0x1a232462889)) (.fork (leaf 0xfa1ec3986b) (leaf 0x20238440861))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0x145683286)) (leaf 0x1d239c728c9)) (.fork (leaf 0x16a2b452825) (leaf 0xdf5b724c)))) (.fork (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x13c8c8)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x16e2644b893) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1686c929a)) (leaf 0x2023f47a8dd)) (.fork (leaf 0x2f85c0b71642984b036) (leaf 0xf95eb25a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x11be3026e)) (leaf 0x1e2344678cd)) (.fork (leaf 0x19a2b44e88d) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x148860)) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16e2d4598a3) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1386694d0)) (leaf 0x1be36c6b89f)) (.fork (leaf 0x1422744d895) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x17e6f52a6)) (leaf 0x15222414809)) (.fork (leaf 0x1fa2f45a8ad) (leaf 0x131832))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 27 3 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 42 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 13 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 52 5 (by decide))⟩,(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 91 [92, 89, 95, 83, 75, 27] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 94 [90, 86, 126] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x10d613266)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x2bd)) (leaf 0x1622b41882d))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x141e7c4f6)) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x1ca2a4528a3) (leaf 0xdc5b1360)))) (.fork (.fork (.fork (.fork (leaf 0x107125) (leaf 0x13b846)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x16a2644a893) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0xe619c31843) (leaf 0x14c868)) (leaf 0x2023e4748d9)) (.fork (leaf 0x17e2dc4b837) (leaf 0xf4de2258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x117e2826c)) (leaf 0x19e31c4784f)) (.fork (leaf 0x15623c45883) (leaf 0x1ba36c668cb))) (.fork (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x14fe9828c)) (leaf 0x2023c4778b1)) (.fork (leaf 0x1e22c4568a9) (leaf 0xe6dc6250)))) (.fork (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x13666527e)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x17627c4d88b) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0xda1ac2582b) (leaf 0x1776e75cc)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1822f45d8b5) (leaf 0x1025fd260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 26 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(start h 6 (by decide))⟩,(cycle h [22, 24, 86, 88] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 41 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(prev h 12 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 3 (by decide)),(pinD h 34 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 57, 33] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 91 [95, 75, 27] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 29 5 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩⟩,⟨⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(inc h 45 5 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(inc h 15 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 53 [54, 37, 21] (by decide)),(prev h 56 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 94 [93, 96, 90] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x111e1c436)) (leaf 0x1b63346588b)) (.fork (leaf 0x1021fc3d85f) (leaf 0x1da3345688d))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x148689288)) (leaf 0x1d239464869)) (.fork (leaf 0x1622a453889) (leaf 0x12781e)))) (.fork (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x12f65727a)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x16ced229c)) (leaf 0x4e01c)) (.fork (leaf 0x1822e45a899) (leaf 0xfc5f13e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x11fe38270)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x10d18f) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0x1b21642a849) (leaf 0x15aeae292)) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x13b66f4dc)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0x13e26c4b88f) (leaf 0xd5da4246))) (.fork (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x1857032aa)) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17e2dc4f83f) (leaf 0x132834))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 14 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 92 [90, 96, 76] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 48 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 39 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 95 [91, 79, 31] (by decide)),(pinD h 25 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x109e0c416)) (leaf 0x19631c61883)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x15787e)) (leaf 0x14227c1081f))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x13de74282)) (leaf 0x1e6394718a3)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0xd85a9248)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x122e3e272)) (leaf 0x1b635c69853)) (.fork (leaf 0x16224446889) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x15e6b5568)) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x12b8a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x114621440)) (leaf 0x1da374688cd)) (.fork (leaf 0x14622c41803) (leaf 0x1f636c5d89b))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x149e8c516)) (leaf 0x1da3946686d)) (.fork (leaf 0x1d22e454889) (leaf 0xe35bf37c)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x132e5e27c)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x1422644a889) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0x1d21a433865) (leaf 0x150870)) (leaf 0x5d03a)) (.fork (leaf 0x1f62fc5d83b) (leaf 0xfedf625e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(prev h 25 5 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 11 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 47 [39, 63, 15] (by decide)),(prev h 49 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(prev h 28 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 43 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(prev h 14 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 37 3 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 28 (by decide))⟩,⟨(up h 93 [95, 125, 29] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003405004) (leaf 0x134838)) (leaf 0x1b232463889)) (.fork (leaf 0x10a177) (leaf 0x1a233c2884f))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x144e82286)) (leaf 0x1ce38c63867)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x12689c)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x12a64d276)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x165ec4586)) (leaf 0x1f636c5d87b)) (.fork (leaf 0x3d85f0b816e2c84b036) (leaf 0xf85e925a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x11ae2e26e)) (leaf 0x1a233c668c9)) (.fork (leaf 0x19a2744888d) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x19e17c27847) (leaf 0x153ea028e)) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1e22c456831) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x137e684ce)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1b62ec4d88b) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x1538f6)) (leaf 0x12222408809)) (.fork (leaf 0x1fa2f45d8ad) (leaf 0x103e00260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 22, 38, 70] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(bitC h 58 0 4 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 42 4 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 13 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 34 7 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 51 7 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩,⟨(low h 91 [92, 89, 95, 75, 123, 27] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 39 [35, 47, 103] (by decide)),(inc h 46 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 38 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(up h 54 [53, 50, 22] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 94 [93, 86, 126] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x10ce12266)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x2b9)) (leaf 0xda1ac1682b))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x14167b4f4)) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x388590aa14c29051822) (leaf 0xdbdb035e)))) (.fork (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x126645274)) (leaf 0x1aa3144a855)) (.fork (leaf 0x1a625c49883) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0xd619c31843) (leaf 0x1626bd296)) (leaf 0x1ee35c5b877)) (.fork (leaf 0x17e2dc53897) (leaf 0xf3de0258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x11762726c)) (leaf 0x1a233c6384f)) (.fork (leaf 0x13623445883) (leaf 0x1da394668c5))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x14685c)) (leaf 0x1181ef)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0xe65c5250)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x134e624c2)) (leaf 0x1c23746d8cd)) (.fork (leaf 0x1762744d81b) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0x1d21a432829) (leaf 0x176ee65ca)) (leaf 0x2402803004003004)) (.fork (leaf 0x2f85e0bb1642a84d03a) (leaf 0x1308b0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 26 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(start h 4 (by decide))⟩,(cycle h [21, 22, 53, 54] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(prev h 41 4 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(prev h 12 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(inc h 33 6 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 50 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 29 4 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 45 0 (by decide))⟩,(bitC h 54 1 5 (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(inc h 15 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 56 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 93 [94, 95, 89, 85, 77, 29] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x11161b434)) (leaf 0x19e3346588b)) (.fork (leaf 0x10c17b) (leaf 0x2023fc4087f))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x144858)) (leaf 0x1d239c54869)) (.fork (leaf 0x1ce2dc53827) (leaf 0xe0dba24c)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x13d84a)) (leaf 0x1c23646b899)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x16bed029c)) (leaf 0x7)) (.fork (leaf 0x1722dc5a839) (leaf 0xfbdf025c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x11ee36270)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x19e27c4780f) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1498e2)) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762d459833) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x13ae6e280)) (leaf 0x116a2b)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0xd4da2246))) (.fork (.fork (.fork (leaf 0x108a0f) (leaf 0x1558fa)) (leaf 0xba1540e815)) (.fork (leaf 0x1fe2fc5d8b7) (leaf 0x106e06262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 13 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 53 5 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 92 [91, 90, 28] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 31 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(inc h 39 5 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨⟨(conC h 3 (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 95 [93, 91, 127] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x10ae0e41a)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x18ff1862e)) (leaf 0xde19c17827))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x13f677282)) (leaf 0x1ca38c62865)) (.fork (leaf 0x1822844e899) (leaf 0x12581a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x124e42274)) (leaf 0x1e636c69893)) (.fork (leaf 0x12e25449883) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0xce19431843) (leaf 0x14b8e6)) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x17e2e45b8a7) (leaf 0xf1ddc256))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x115623444)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x18628c41803) (leaf 0x17a2ec5a8b3))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x14ce9228a)) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0xe45c1380)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x133e604be)) (leaf 0x3e86f0dc1b63484d05a)) (.fork (leaf 0x1b22e44c889) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0xf21a433829) (leaf 0x173ee02a0)) (leaf 0x7506a)) (.fork (leaf 0x3e85e0bb1642a84d03a) (leaf 0xffdf825e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(prev h 25 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 40 7 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 12 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 33 3 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(prev h 28 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 44 6 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(prev h 14 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 37 5 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 52 (by decide))⟩,⟨(low h 93 [94, 89, 85, 77, 125, 29] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x110619430)) (leaf 0x1b234464889)) (.fork (leaf 0xf61cc3583b) (leaf 0xf61cc35863))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0x145e84286)) (leaf 0x1d239c72869)) (.fork (leaf 0x16e2a4538a3) (leaf 0xdfdb824c)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x12c651278)) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0x1ae27c4c897) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0x1696cb29a)) (leaf 0x2023fc778bf)) (.fork (leaf 0x1822e45b8b5) (leaf 0x12e8ac))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x138840)) (leaf 0x1a233c66851)) (.fork (leaf 0x19a2744680d) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x156ea6290)) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x16e2d459833) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0x101133) (leaf 0x1408d0)) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x1548f8)) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17a2d44e83d) (leaf 0x105603262))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(prev h 27 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 42 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 13 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 35 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 52 7 (by decide))⟩,(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 92 [91, 90, 96] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 47 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 24 0 0 (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 94 [90, 78, 30] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x10de14266)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x63e)) (leaf 0x1722dc1c837))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x14267d4f8)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ca2b4528a3) (leaf 0xdcdb2362)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x128649276)) (leaf 0x1be3646b897)) (.fork (leaf 0x1aa2d44a893) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0xe61ac31843) (leaf 0x164ec2298)) (leaf 0x1fa3ec798db)) (.fork (leaf 0x16e29c4b837) (leaf 0xf5de4258))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x118e2a26c)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1be36c6b8d3))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0x150e9a28c)) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1822c456891) (leaf 0xe75c7250)))) (.fork (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x136e664ca)) (leaf 0x1ba36c6685d)) (.fork (leaf 0x1b62ec4f89b) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x1528f4)) (leaf 0x11620c05803)) (.fork (leaf 0x17a2ec5a8ad) (leaf 0x102dfe260))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 26 6 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(finish h)⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(prev h 41 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 12 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 34 3 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 51 5 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩,⟨(up h 91 [83, 75, 27] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 29 7 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 45 7 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(up h 53 [61, 37, 21] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 94 [93, 90, 86] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x11361f26a)) (leaf 0x1b633c6588b)) (.fork (leaf 0x2022043c841) (leaf 0x1ea3545a895))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x148e8a512)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1622a452889) (leaf 0xe25bd24e)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x13065927a)) (leaf 0x1f23646b899)) (.fork (leaf 0x10d197) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x14f8ee)) (leaf 0x5602c)) (.fork (leaf 0x1722d454839) (leaf 0xfcdf23e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1398c2)) (leaf 0x1b635469853)) (.fork (leaf 0x11718f) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0xc21742a81d) (leaf 0x14a864)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1e62ec59893) (leaf 0xee5d5254)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x13be704de)) (leaf 0x1ce394718c3)) (.fork (leaf 0x13e25c4781f) (leaf 0xd65a5348))) (.fork (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x15687c)) (leaf 0x4207c0e81b)) (.fork (leaf 0x1161bf) (leaf 0x108e0a264))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 28 3 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(prev h 43 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 14 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 92 [90, 84, 28] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(bitC h 6 1 5 (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 79 [75, 71, 15] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(bitC h 30 1 4 (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x122c5de4bc588d615042274bc385a60bb25d7c22f175e171a5e0c435176d2efe27484ae977b12245794bbb88d211ac2ee4bb98352188c0d54baf8b760f945d74bb7890613a42694bb5891a2bca5d9c04d057617125d8c2070ba12ebe2dd84dd05aa0bb25a7c5c505762d3a5d6caf71736106c2304bab808a0a942e44ba98b9606940d68a5303862bd256ac4a715aa12b25d3c0a5036d2e9621084a69747167c2b9854b0b592e861dc8b9a973f117c32c8460973b14242858af2973711b42338af697330bc42dd4b97843e080a5cac2f50b752e4e044808b15e92e46025858f0b892e3e10a8384971b05ac0b48af09717283c50f4b43968622225c4cb43110d2e1e5a18884970b2d0c4414b839686220258ccb190f3d2e0658c879c96ff2c643cd4b7d96321e625bdcb190f2d2c5658a879096f32c543c74b77962a1e325bacb150f152dce58a878896372c6c3b94b7196361dc25b7cb1b0edd2db658d876c96d72c6c3b54b6996761d8a5b3cb230e152d96591870896c72c8c3834b6196461c125afcb2f0dd12ca659486d896bb2ca436b4b2b96561b2a58fcb2b0d912cd635d8b35163e1ab25adcb350d512d662dc82bc96af16d41534b558b7209e25a9c5b702912d462d98096969f16dc0274b4d8b66009a5a5c4cb0cba133a5a4c48309d213225a3c5cb082214ac28c4b45810216f25a1c87d15fe21fa5a0c77506561dda59fc04100792cf637086e3151b0a8c2e14b1b8ece2bf43b44b158f0a1e1c58bc5c1014e02a42e283370b992c963ba860b0eed2c863d08b1d818e170258cc793160a1e52593c2d700ca171a59cc7530ea21c94302872696671cec03b873c96772cec3a6873b0e7a2cb459d8b3116461d3459986fb0e161c7459d8b23165e1d34599874f0e661cd439287270e321c2459c86f8965b1c3c301871096671cf439d86f10bfa1bca59dcb3b16662c8c3868b310dfe2cb43778b290dbe2c9c58c8b1d16422c9458b8b15143a286c3374b15962a19f258bcb170d152c96592869496432c843514b1d963a1aca58ccb190d852c9e59386d096672c8c5988b2f16522cac39087230e1e1c4438586fb0dfa1bc437986eb0db21b2c5998b1f16361aac35686a70d362a3434c4b338d761ad435b807b16652cee5918b31165e1cdc39c87250e4e2cdc38e870b0dfa2ce637486e10bf21b8a59bc7270e4a1c3c3008710966b2cd434b8af90d312cd658d869a96670bec2de4b238e022c0c3814b31965e2cb43764b2f965e2cc45918b1f16361af435f86b70d561ab4353869b15161a62598cb2b0d992cbe59486da965b2cb45958b270d9d2cb659486dc96571b1458086c696531b4c57d86d4964f2c6459186c096332c7458c86b0963b2c8458e86a096432c945908692964b2c945938a1b143219b2593cb150cf52c9658b868896472c6458f86ae96332c7458c869e963b2c8458e869096432c845918a19142e19aa591cb150cf12c8658b8686963f2c6458d869c96332c7458c868e963b2c7458f8a17142a19a258fcb150ced2c7658b868496372c643468b1b163a284c5088664963b2c543394b1b962e1a0258ccb1916362854509866696372c5433a4b198d062c5e2db867e962b16cc3384b13801218dc0054b11801218d40054b0f801218cc0054b0d801218c40054b0b801218ac0054b09801218840054b07800a17b40034b05800a17ac0034b03800a17a40034b01800a179c0034aff800217940014afd8002178c0014afb800217840014af98002177c0014af78b7216d42ec4af58b6e16cc2eb4af38b6a16e42ea4af18b6616dc2e94aef801616c40044aed8b5e002a575c5ab00152ba62cd800a95cf16640054ae58ab6002a571c55900152b8627c800a95bf10c40034add885e001a56dc42d000d2b66215800695af10a40034ad5884e001a569c40700052b46202800a959f100c0054acd868e001a565c345000d2b261a18006958f0d040034ac5867e001a561c33d000d2b0619d8006957f0ce40034abd862a000a55dc2cf000d2ae61668006956f0b2c0034ab58592001a559c2c7000d2ac61628006955f0b0c0034aad8582001a555c29700052aa614a8002954f0a4c0014aa58522000a551c28f00052a861468006953f0a2c0034a9d8512001a54dc287000d2a661428006952f0a0c0034a958502001a549c25d00052a4612d8002951f09640014a8d84ae000a545c25500052a26003825300092a1e003825100092a16001824f00012a0e001824d00012a06001824b000129fe0018249000129f60018247000129ee0018245000129e60048243001529de0048241001529d6004823f001529ce11d800894e308e40044a6f84520022536c155000929ae0a9800494d305440024a67829e0012532c14d0009298e09a800094c304cc0004a5f8262000252ec12f0001296e096800094b304ac0044a57816a001252ac0b30009294e058800494a302bc0024a4f815a0012526c0ab0009292e02e80049493016c0024a4780b20012522c0570009290e02a80049483014c0024a3f8076000251ec039000128ee01a8004947300cc0024a378046000251ac021000128ce002801f000d28c6002801d000d28be002801b000d28b60028019000d28ae0028017000d28a60028015000d289e00080130005289600080110005288e000800f00052886000800d0005) (ReplayFast.packedGroup 6 0xac460a4d1395fe10f420f84089a232bec02f804b00792fd62e8821117e92fde57e8bf69833172c0e28c189a1f2cec1fe4d0d8ba215d428285669a17170c1c5863f07112f9e5f38c0097732ee42e54d0984161742683c2030ba1341610685d09a0706dc2e64d018752171267fc3a50b8933f61c385c299f70e2c2e14cf9874e171267bc3a30b8933d61ab85be99e705bc2e44cf195fe1022677c5170b952c3e587859c99db01bc2dd4ceb85da16ea674c2ef0b75339e1e985c699cb0f3c2e34b5997662d62671caff026d2c2e58584fa99c306942e54cdf82e2172266ec1730b91336e0bb85c899b305d42e44cd795f600f266ac0730b75334e03685ba99a301c42dd4ccf835a172a666c1a70b95332e0d585ca999306e42e64cc783821732662c1bf0b99330e0de85cc998303342e04cbf960200da65ecafd062d32ee07e85c4997303fc2e24cb781f6171265ac1010b8932ce0f085ce996314642e54caf8a36172a656c34f0b7d32ae1aa85be99530d442df4ca78a3a172a652cb110b59328e2b585d0994315942e84c9f87aa171a64ec3850b85326e28985ca993315b42e84c978ad2174264ac5670ba1324e03f85bc992301f42de4c8f840a1742646c10f0b8d322e57d829899130c2c2de4c87861216f2641c3d70b8d32161e885c698c70f342e34b13962608f2596c1c9039a176a638c02504e216fa5b7cb6f18e21d6c3ae87530ea22ce45968c710eb62ce43a887530eba0c342de873d0e821cac631870f164e1c42596c5bb012216f439d87410e56318c594c70f05c61c42638cc7116521cf439d8b2d16521cec6428c711906318c396871316c2312c59e8b5d163e317c5ad86a50be21a9a642cb290e7631c42dd87270e56320c6314b2d8e4a1cac5968c6299071c3c0318710990324dc602893898ff171c1f28c0c98fb055c0ac8af098f7030c2e04c798992196c2674c7789e210d42304c75810616f262fcc5f0d712ca6594874497972f2c4f14c7397962782638cb290e8d2cf659e86e49897312c37a4c6f904e0edc4144c6d8b860ec4191838a98d724dc25a893898d32c1c57a4c6790c62cec4304c65906a20dc41388291036187c4094b3591da11bc4774b6987421712599c3df079d2cde2a881ef0b992c8e05281be985730ac13b85bc9663060c5da8b4a988b2e6c6228af6972f2e5c2e84b2f84ca113259dcb3b165e049c2e04b2f87f216f259dc5c7023a04842e283fb0b792d9607580e915e12d9e15b8306963705ec25a85c8962b06ec2e64b1995f2097a592c5c506660ec41d24c6198c22c9458c8b1516e21e0c58d8b6716ca2cec5978b3116461d8c3a887650e1e2cdc59987110e1e1d4c3a886e10dc6019c17585ba96671ba437e8b330e221c3c3a987510de21bcc03a82f90b792cce38586f90e121c7c3998b330e912d965b2871916d22ce43974b6796d22ce45b387330e962cec3b24b2598ae1eaa630c7bf0f7a31843d68b250f5d31865b8877f16f22e04595cc570f512dc65b88b2b16521d2c6308b670e692cae3b08b290e8a1cec39e875f0ea6181c3a84b2998c21cc43978b3718c72d8c38a4c6196c62d9438d4b6396c631846318b291656317c59a4c63967a1b9a630cc4b0ded317e62f85bd0d6a09dc35b4c5f8d6a30ac35b4b0990de2c244384c5d91522c1c4554c5b916e110445c4c5992c613b44b04c37986e172c4da8547136530de4d98c1b13692f2e5e589df186227725e5c5cb1796277c61b89dc97972f2c2e84b5f93fe2c445004b21940e2c4c5044b6796ca1c7c5b38c4b16621bea5b2cb6516422cf45af4b2198961be259ec6e10b861b8c59e8bab0b75315e62b8b210b8e0d343d04c578b7e1e8406085ce98ab226c212889c98a703e42e24c51976a2bcc21e84c8989f170c2ba8c4d86520e12625c6f117661bca624cb0315e9311e26e826b08721132622c40f08a9310e1d983b1173531061c485c2987f2c5c5d9839f01f130f661c83bb177530ee1c185c298730ef41e08b9a986f084c61885ca986b08242e84c3386a616fa58ecb1d069a171a618c5810b8530be21184b0985b0bcc2dd4c2b80621702614c1c3038a2bd2613c1a1033e2bc2612c4990b91308e28a85ca98430c442ee4c1f933614bc4ce4c1d89a2191c2694c1b83d2173a60cc0931771305e0e0860f037530560438af7160e2e4a609c5a5091e0b942644c1186c60d7c2ee4c0f86c20d9c2ee4bb5891e2ed2606c5c706920df41e74c0b88722bca5e5c9dd13be2f2c2bc85c89813171c1fa837b07a5301e1f283ce980b130c25e8af698071f6c3f84c01810a16f25ffc49b0b912f560c68bd497fb12c432084ae97b313745ec4bfb8b7a047c0434bf986922fde18f8316961b271c58689c897eb06441064bf382da2fc621a84d097df266c4ce85350a6e2bda5dec4230b162ef25f6c5bd17d7048c0434be9810e16f25f3c5bd0bf602025d9cbb3057216f25f2c90f12412f8e4b58b0b12d92f5e4f48bd697c316f408f808097bf18a41054bdd875617125edc19104092f6616a85a5086a13325e3cbc713e52f5e5e389f0979f2f3c2e44bd5842208325e9c13f0832172a562c5bf06a62b141a84abf957e16fa5decbbd094d2f4616a85a5099d2f3e0b9862302e92f364cd81c713392f2e4ee821713bd2f2625f85dc978f27b458789ee957f2afc560834e977b)) (q (ReplayFast.packedGroup 6 0x26344c84de79322267a6f2c7d501b21f5a625c7c31a512ce60508cc496e32dc459c8c4a9bc72c846388b609bc31f541ae87d69bbf266c29e899c9bbb1f5406987d696172c2c2ee4b158b9a2c543128cc49bb716fc191835d195537663fe88049baf022c2de4ac399f22b0c5b44dd581ba037c5784dd3805633026e8c5cd131e2f346ac8993134236a26e7c88b17a622326e6c58b044617326bac9571aea25626e5c88b082e22326e4c4b11562129a6e3c319197936e61d78db89b8b2bdc622840f1b8718ec2294d9b8b8a0ec46cd4dc1865216fa6dfccbd15e52b1e5638c409b7736ec2de4dbd963a16fa6ddc11f192136e61da85dc9b6f24bc4a04cd7807e335a6dac941129d36ce06285c69b6307ac6594add883612c456e84629b5f2e6c57b841b08c52a6e6548a9b195536b64c28dab9326268258dcb1b15e936a66b08b5b178e34b45c08bd716dd369e1d98af69aff35fc2e74c2d889e19542284adf95be12ba54fc3b3056233e254ec5bb04ce113c54e8a9f0c7a30b26d2c29d191532362e3861519192a86134844f154230ca6d1c0c50b9d368606285ce9863160c61885c8953b2a7c54e8ce89b3f327455a8c4096af172c6c58b569b3b0f7c6cb83d8997332ec3068cb89b370ccc6804d9998c6192c6734b1984c62c626cbc34b06922bca6cac265163130962e4829f0afe30925fbc34917ed30962e4841518492d5e2e58ca7195e10441938af695b732bc56d8c229b0b17246c28b569b2713fc2808af29b23102c6784d8f818a02e42df83df163a320a6c0c4ff1b0136366188211192d28ee51c8a3b19a1362e295852d15ed362606280b90b7e2c746034d879a2e062c0ca85cb0aea32526c2c045151b2a342dd4d83967604646734d81881a344a6bfc61919652f565ea85d09afb039c0728af09af704ec6714d79833a066c5784d77819e034457a4c17982e1732618cc31042e172a6bac18309c61722669c5050a0e2bca5d1c505083a33c2612c5c909b23092588c4db16220fac5d14cd58b7633542fb8cd29ae7010c6764d279a4e24b26b8c915125935be48a89269adb23cc4834d6b9192237262ec8c911c52c265848c5c9a3b20b44204d21905a211a692cc5f102d2e0e400881696ff200440e4b6b96d61fc262bcc570f992e163d987cc98ab315c3e34d298f661f1a695cd271a5624a2693cd271a52245a693cc671a4e2422633cc5b18ce23d262dcc5b18aa237a62dcc5b170a2dfc5c1889298b7316c4654b859a462e1469288589a47347c69188429a3f347c690882e9a3f317c68f881898bf317c68e880298bf2dac62f87f296d72dcc5b587dc96e7315c5b987c8967f2bec5118b8d167d315e5bd8c570f692cce06285c70172032c59985be97f32bf4283837d17f135a6200827e9acf13dc13e4d658b520aa26b1c12901392f2e094802896bf06240284c3783ee026a5b1c23501312dc65b88b6298972dc43a08c4b186e1d625bdcb7116f62d7c3a14b0d961a2f2a62ccc59179534be5868d2e9ac331646974d5f9332269a6aec997134d356e4cc89a49ab3265c4d24d5792fa262a6aac97d1311354e4a98b5c9aa324d44a34d4f9266251a6a6c9351289352e49989449a93243c4914d4791d223f26a2c8eb11f9350e47588fe9a832db446a4b43909a2d0a69fc84f168534f641288389a77208c41c4d39904a20ea69bc7f91019318663087e89a6b31843f34b638e822dea5b8cb7116c61c5a5b8c7130e592e2e4fb8b8a96df27d45c54b7993ee27ea5c0c9f513f534ce69987d0965734cc3e74c619a6631843e94b7d96fa1eda699cd3316562e045bc8b6f16e21e02699cb7d0f7534c65be87b8971727e45c54bc793d62f1a5e5c9db179534be4ec8bca98e7275c6394d2d93aa31ca586c9b1161931664d78b0c96b726b45ad4b1f93562c7a5aec95f16b92cf64ae8b3c97c7256c5f18c5912c92f8e5f1896e9a57244c694c9051a4f23c4633c8db18ab316c4634b6d91322db25bac89716e92dde44a8b7698bb22445bf4c5b9706316c62e888f18aa227a62ecc5d1159316e62d88ba9687217c5a14b8990ba2e225c3c85b170d2c2642b8b84970734945c18b0910aa319c4324b09961221ca692c83f1a4720ac690c8151a3f1ffc68ec7ef18bf1f645b5c7c516e7315c3d84b7b8eae312a62bcc3718ae2dec5b987790eaa2daa62bcc570f4530de39f8b5f8e261ca25b0c6a716c12c863528b6097172e2c5908b5f14092c865908a0c97172e2c61b8b5f140530de5908a0a961b2c344e28c3713752c3658689ce96b72d6c4e18c3713712d6e58689cc963f2c7c4e08c37136d2c7e58689ca96bb2d7462c896896bb2f8c4b94b3d967a31644b34b3d97c625c25b6cb6d167a31544534b3d98ba22d25b6cc5b11852dd65ba8b6d18aa22925b6cc5d11652dd662d88c096ef2ddc5ba8c5511452dd662e88b096ef316c45f4b7f96fe2ddc62a88a096ef31744574b7f98b622f25a1cb4316fe319c4364b7f961221ea5c4cb8916fe319c4354b7f961221e25c3cb8716fe319c4344b7f961221da5c2cb8516fe319c4334b7f961221d25becb7d16fe2dbc3be8b7696fb315c3d34c4b98962df45ba8b6d0ef5312e62b87a496c32d846258b3d16ba2c7c5ad8c5e9a370cb42e14d1984da31c42dd4d17833217340c985030b9534564de8b37137d305615b85bd1766) (ReplayFast.packedGroup 6 0x2684497899312823a8c73b4bc9896e2f2269cc57b161d34f669e8d39104e20a440f88130c3e20425b6c22f184e341a590c5cb0aea308a675c5c30aea367a674cce9156633aa5bbceb519c938c6476847311dd306e60d85ca9aeb35d47184b5d96ba38c26aacb5d1aa92e1e5c38b7696572cac3f14d339a661f92718ce311641372e718898697c72f8c49d894c96eb2dd46e58b6d11ad3af65ba88d29c672dd44684be397c638ca59ec95116793aee2cb82230b893ae672082e30b793ade75b85c307de04442dd4eb78b7e0fb42e14eb59c820b842de4e2d8b76022c73c8cd09bd737ac2e34dcd8b1e17142c58dcd1c593ace0c78df49d6302e42e74ba389122e8a591c5cd043e2c8a59fca21167d37ce0ab8df29cab123472a4e5983ae3962712ce250b81322e1b6829b0556322a6cccd990b8d3abe1b8831d069232f26c0c4791b012e166f18b849ae735cc2dd4c758b7a012463a4ead843e171264cc58b19313aae2bb8c969d53163c64b4ea784ce114a752cc2719c537ce0cb8df29d47253c59e4ea195b22bda593c3211979306e6668ccf1a36306c6544c3b8b8630ec64e4e419c822c9c2dd4c018b7a31d42f98c009d3f35d46aa4e1b9c3631ac2e44e9d8b7a31d42fa8be89ad335a42ab4e9b927a3a66719894b17c53a5e1f28e8e9d2b14e44ce4c0f8faa303c3eb4be18b7a00bc5f04cb999721712749cacb15ed386e49b817d127138262e5897f130626546af8d61178e38245eb8d2d1c362d6a748c48709d231e2747cc850ca633926dac92f1b6a2cf2746cbcd17de1732745c8ed0c4e23ba729ce53181710ec6054e89818a1702743c2310b4e171a618cc310b852c562e681c501462c5273fc2d3053a0db473f4e279c4e16ea61dc64d187537c649b8df112713a162e2881118de206c4184e178b7e09ac70b4e378b761c9c71b4dad96b638c46d64e839692190c5db4cc589a6190c2644a679a06299c6624e81890212145794e7f890a0ad46454b2d811a023c5968b929cfb0b7c73e4ded83ca37b2632c83718ca204440d4e7d890613ac63c4e7b904e38a44144e43973a390a68dcd1b065616fa73cc05f00c22bc272cc1c703aa173457a85351cb139de7188984994b0f8c2a18ca49ceb17340f68d029ce717340f68cc49ce3074429785cc9cdf0b9c1728af29cdb172409e8a8c992732442ff8c929cd72ecc2534e6989be136466e4e5f8b8e0b9c72f4e6787be3272732c4e9094d398e1bd8e618b1e15ba546c5c919b617dc66f4c078b8e365c6034e5f94fe29ec72f85c696d30fd45b44bab97562a3272fc3df1b2e339272ec3750aee15ba72dc37b0b1a15ba72ccb0115ed33c62108cf09caf15d42b74c51969213a421f8c509cab14147274cbb8b8a32d42fd8cba9ca70b5426e84ca9ca3030c2e04e4f88723642617c4e9185d393626f84d919e5392e5798b9d084210e46784e4985aa0ba451d4e4785be16f2722c4fd1c87162c2b74dd785aa0b7c6eb85ba9a37025468d85ca9c83018c17185bc9c7f2cd447b4c6198c2038c2e24e3d886a13742664e3b811a023c2ed4bdb8ba208445ed4e39830610d460e4e3796e22dec6ff873a9c6b0b6c1a582751b29347e27882df099134c626f84f509a537ae64f86471905345627084e50bb9382e5e98e0b19e136a66d48d151bd536a62e58d15132a357c70d8da89ba334546e84d539a2a36a262ccd1518b135d66ba8d52963f345458f4be39aea2f8a6f1cde31a612c266e58b0896ef372c5bb4b619bc62d8468f884696eb372c5ba4d419b963502595cde316552df66f18b7c98af2d846f18c569a67378c6994c5b9bc6372c5b08c5a9a4b378c5b08d249a572d846e58de31a55319e5b08de31b96319c4834c5596c2378c62a4d239bc62d846914d5796c2378c68f884096d7378c5b08b6a96e7378c5b08b7296f7378c5b08b7a96e3378c5b08b7098bf378c5b08c5f103934de69a8d369a4f378c6e58b611a4d358668a8d60961b34545864d2f9a2a34ba5adcd1516b52c865908d569aab2c846aa4b3d9aea2cf25aecd7512aa2d72719cb2112f138c6590897a97a7105c5e985c89c5f172c57a8c29027a3332716c5cd014a32d2715cc650ff62012714c3c3077e2bda713ccd10bde33b2712c6191981388e06485ce97572eac2e14e2186f6171270fc753061a1d4270ec0c50b8d386e4d089a3183e263c4c84e198b7e098470bc3e9195138564cd8e031339384e5b08de30f862daa708c4e909a9383e68a89951bd2357c6978b5b1c1b2f1c6968bd71c11382e219843715e531861b785c29c0f14bc0e985cc9b9f0f7c2e14d359bc634d46e787c11682381c6304dcf965631825a0cddd0f592c862e789751a2e25da6f1c7751bc61dd43bb8b211682170a590c0950b7d378e2e58d1b0eed345668a85ce96c32d846f185bb04de2c826e5cdcb1b9e17226bac95912ae35d427385ba9c1327f45c54e0796fa34ca702c1eb1a05380e29e853b15ed38060bf81810bb537fe3a980910ea137f616c82dd15e52a7e54f85c49bf7163c2cb8d0495bf0c7454d4ad795ae2b7a6fcc5c307620c9c6204df78a8e306c2e54df5827637ca56cc44f15b211326f9c14719c537c6536817d15e937165cd8dc49bdf2e6c57b841108a9370e6e184549bdb078c2ed4add894e2b742588ab115ed37ae4ca8d5f1b5237a64d089a3179a))) (q (q (ReplayFast.packedGroup 6 0x1c9a7b2ce331ec92cde59b85ce9eeb16ec3938e409c1b23e47064d258b8634946378f0c9ee710d422b84549ad7236459a8d6a9ee3191c64f4b8b9e723a164028e84978f2f1c5c54f6f9d7a2392688c0e71a212f763208bdc9edb364c7278af29ed72dfc7a64b6f863632f25c0cb8116dd3da67428f38991f18b46474f6796e234a27b2c8e51ec723e47904f61924a35ba7afc8c51a5d35262748eea96eb24c44a04d2f98ba2cd47a04d5f9b9638244c98bcd1342357c6974ec5944628947624d3f9a7e2dd25a1cb4316e9350669f8d4096f32d0c6a04bc7978e2de25c0cbc7170138367068d489c17383448f4f219c1a2472595cb2b1e4134ce6998f209713212c5c44f1f8fc23c7a60dcccd18353d4e7a985d096db2db42e84f099e1217426d8cdb10b9d2a0e5418a851c153d76220815a9eb731840764eb79d6e044a7a2cf450b8d3cbe2808f2e97332e642dd4e35886e38d2796c0c30b812fde1bc8501066a2fda5a9c42516a52d4668d8b509e2f292c78b4b09919e355e6ab8b089c7716f471d8f2d0bb537466e8899c96d3171415b8b6899c705046714f559eaa3a62798cf3113353d66298899c9eaf20f479c4eef86d20f62610c8311a413b2e4cd899d0a6626745f78ecb0a6230827a6cf4d1ddd3d5649e8b87924a24aa5b0cb61170d3d4e1088b8d18cd3d462e2833506d633fa79fc9411e7d307e4c685cd0b9625fc60f8f329b5735646d54c0398062dfa6abc7fb1aad3d1616883f51e893d3e59d8c9e9adb39dc6b64f4d9e9a20c2666c5cb199e18246664f4d98de204a68ecd1d161131264cd899d17de075c0ea8c489c27209c41481031c253d2e0918c909e4713d46dd4f359326383c6af89831302307c79a4b5598562d5268ecc731a393cbe1b58f2e9c7f38fc7914f4991c23d027a3c84917113d161b483e119cd3d0e3ef8f1e9e8323dc7914f319e62267279fcea31e652f5e601880698e7300c5c14e3191da23bc71884710bb92c7e58f8c7317ad3cde73b89d31e6d3cf648c8f3b930624ac74d4f39908a2e1a79bc9931e6b2684697cb5b1a5d348e6918b089e67356473b8dab9b56354a798c1d503ae2bd2797c335164d3cb608b8b44987b0c8c1ef8ac5195609945648e1f1a1530e661c8c3c9e5738ec74e4b9587be170a6b5cd6b17293ca6209851e9927324c2de4c4d8b8615fc6264f27904e3c544144f25967632d2695cc6101c23392709cf1515e93bb65818af69ba314c429985dc9df7174410782191a0934b66968bd6958f2b1c77d4da9958e372c6d48dd11dd938265638e0896532b1c6d44e0f958e383a789cf131652384a6b6cac71ba1354e5638d52972b2e546b64b6196523c4c5b04d49972a35225f2cb9517c9315e5948c569a4b2ca47898d249d932e547898b291d9234aa62acb2918a9348e5948f131a45355e5948f131aad2dae5948f1316d52dce5948b7296e32ca45b84c039e26300a62fcf131652317a69bcf131a6d34d67898d350ff2203a693cb951e262ca47648d26978f2b1c5e34bd7958e2f5a791cb9512153c8678987f69e3f3c4c3fa4e0d972a24325d0c4f304ea117261ecc3d17422eea633c5d11a0a18746474da78762369a62dcf13172a2ca462d8d6d1d16319a697cac71a5e3832703ce071606380a78ec5750b853c6e7898b2918aa300c5a08b6a9a4334845c34f19886a347a78bca6d14ae2bd25ffc41517fd3a2e74588d8958f2b1c2e689e50b26279a563c9e51d76279a5cac901090e240a632c82118c92b465688d8f0b812e665cc863917292b365668ac69e2b0edc08285c49e271fac63087ec9c571714409881f1c553c4673b89929e1f10f421f8af29e1b34745844ec1904e040c4144e41965216f439e8dff16e538de255865f09512dee5948b7b1c6d2ca63878711165239042de4eef900e206c7774c6198c23b042e34f0b9c662392784c21103222f6c30e8d049b5b3a8c6d64f079aca0afa70fc37106e62bca5bdcb7b16e2387c39e4bff8b9213645ff4f059bda32ca781c5cb15ea04f45d44f019a3633ea77fcb87106221125c3cec9170d2c267648b0897133b245c44d3f9d9234fa5a1cec91685316e7648c5a98cf3b246334efd8b9608440c68cce9df726342e68dcb132636a46af89831aa6260460f89a09df336cc2e04e618906398277bcdf703ce2b6477ac26b0b7d3bce2e885a5090632826ecc83518ca31bc6ec4c2d960230a2622cb9b188a09a46164e079ce2381c57a4d179a2e173a714ce290b853bc63ea83650fad3bbe41987fb17053bb64bf89829d272a6c7498caa9dd7136421a8c1c9cb3266c4ce85371cb13ba62e786171b613b9e67a863b19553b966708d1b9a36170a76cced90b813b8e26c8bf09dc30f741f385dc9dbf169453e8a7b05ce314276ecb0715ed3b6e5298cce9c0b38142e64ed982d217246d085c70b4a13645e04e5b8b4a396a76bc5cd014a39d273ec5a51cf92fc62748bf09dab2c5c73a4ed380923a72767cecf0b993b4658b83350b8217340fa8d029d9f07d45d34ecd986208446514ecb861e0c4c5f74ec990a63adc4284d339a661f0c3e54e59933639644ce4dbf99a636fa66ccc9b0cc6308a535ca6d14d63362534c4d909be39a45348cf29d8f050c6714ba78b9a087c5d34db1832a36c2762ce79167d33be2e58cef0cae32ba761c0b90b813b061bb85c29d7f) (ReplayFast.packedGroup 6 0x2a142e081fd069232f46f58b171676295457e802b005a3c5c5788cbb19ae321c6754a559c4a295451d8b9315ea2fa40238a34950739bc20e8a8299d730a42e64ac19d0e2f026dfce8709062d2c32d8e8716913f262e581d91f923dfa6e6ce87045e171c2418dcd05ca36fa6e6c22f0b8e3f0c2df8dcd1b2e107472a4a858b8e0b7c63c83051b3136fe2748c789b9b08bc2e38dcd06ea170a6e6c22f1bd62cec2e38e8719ca2ddc7e185c11f9a120c0fe8201045608b43178dcd16760b942df8545195209942dd8c7119562a6c6df85c1087239542128a8514ae364460b4dbf9b7e2b042e18ceb0aea395c57b83990822171428f8c3f09d22b5a6e6c5c31b9a395a542ce55084a10e42dd8a850b9a305c5968cd109be13a460e4a8588162a147254a519756373c64e4e5786ea395a7e6c22f0b8e3a1c24184dd1f993146241822f0b8e3a1c62885bb09ba3f3616a8b4a98a33a1c11784830b8e314416a84dd169531461178fc30b7e3a1c317820103fa07ec0ff848318a23f345288c091ca629342e185c706ea07747e58af516022e4c7288e7916a230dc08a822b045a1704536802b15f63b140208b911766012c66a8a3914f23adc67684df178133562e0802b1cf2170c2df85c719aa38b475b817f14ee29d408b8a591c7638946988b171d5e302a53cc5c50b8229dc53c8a75022e38ec71284f5162e3ed2536cf7f0b813f2e7e58a8d14ca05ec5368cc70b1630ba65fc15f197d394e743822f03f607fc7e185bf090631447e68a51181229342e385c307be0dd47298f151496290c5248a4719f6337463f85bb09be171c2e08b4b1d72300427a8e389ca708bc2418e871ca63a1c117820103fa3f0c2df85c30b82171c1ba848303fe07ec02184e91c7233745228ec5197228d42c78cc49ca716ec2e382d509ba2d2a63fc5c705aa31fc14e8e529643048c7694a358b76010c518822f0906394451a4fcb97a604f47e58b209813171c2e1837505be36641828c7894a308bc2e385bd1d0e120c7d14a4d9f8616fc11785c70b860f7c1ba81fd04023a1c5268a51181207f43178a4d14a608bc7e185bf0b8608047438a510b8239cc6288cbb0b823dfc57d85c7190e0dd472f84e9177a3c3c5d98e8315a530262de82df1b3230247924ad39d8a16ea51ac5bb1726171c2748e391cf22bc451a8cd0998b05f427485c705aa331425684b115a60ad46034c0d949a293c7124fcd845e35242e34c51845e171c6a48c511f9a04ec2e585750b853f362e08e871f9a31442b0855d15fe120c7e185bf03fe07ec0fe8201045e171c31782e51cde365c65e8b17181a3a1c7e84c0d99e62eac6e78deb19f62cec1c78c53176613a42538425084639d27e6c435169131467e185bf045e171c6e785c11f8616fc6118aff090607fc0fd81fd040208bc2e3862f1d0e31445468fcd0ade30341728e6f1b2e32f46f58b1707322cec65a8c530b8a2ecc2c58ed71ce6109478b8bbf160212f47148c40981b171c6068ce506963f3c5988cf298a316fc61185c70b760b546288fcf19e6137c5a54fd189be2f027e7cbab193931462e385bb05aa31427e6c3750b85308e5e9813b18463f2e2a285ca9f9304ec6704fc785aa13745a54d13985611725dac2e705ca2e745798bb51a25389e0218e269c97120c7254cd7808e335a7e2c57519a615ba627c37507be313a5c8cb911d893f0e05c85c09c8b15d42418e4498a30dfc1be8c50959b367c5668af69f6f3edc2e84fc18b4a174474385a518cd311621a8c449f2b378c2e087c30f963e5266fc8051c5620846ec4a419482291466f4f4d95e637f46ca4c5f96f6378c3e58f43100e317c7a685c29d4f11b47534dd19ba2266a7a5c5bd00963d2a7dfc5bd0e7a37fc62a4fa7918a35aa612c5c908fa30926c8c41f1b2137963ea87d70b8237947d34e218b7a00bc5f08be71c413ef62e8858b1de5323627a8c789bab171c08d8dd519193eee26e82d5090e2fc27dccb4b09a610f47374d5f931e357c2e64eef85be3bba7dbc21f17613d3e0a28cc69f4b16f45c98af5008e3a7276dcedb19c1352623a8d489b7736ec7d24be18b7a00bc5f08f4f16893ed667f8ad51b4d3de61f28f789b130b546c44b4d813e2d32777c3f51ddd3ece5118a271f012ce67968e789f2f17347cb8b389f630a7c6264faf87be0ca46554f8588ea13ac7c24fad8882136460e4c3d987a170a7d5cdf71965342e2e1832319562b246854c87866a3aba644cc890c8a321a754c5d106f63aa27d4c5cd014a39ca7d3c0d515e93aae2e883751d552cbe21d8b2e9f4b3d3c6484f71818a3dc46c74fa389d60b7c63c4de78b9a263c5e68de69f3b0b7c7ce4fa188ea35227cfcdf719653e761b483f51b1d3dfe0648f7e9f370f7c2e14f9987be37aa7cbc1cb039e38ea7c4c5c502463e227cacc4b1f272d047a14f9187e2327a7c7c0a11ce53e360508b4d81aa389267bccf719fe194c2e24e959d2a266a68ccd1916992b5e56b8af7064a3a4a7c5c2b3094d3e262e2821f014a314a7c3c3df1c3e33927c2c4d918161342625cb8518963c7a5b3c3f516cd3b4e2de80891da53e0e2a48cb29b8f0cc46e34f819c463dfa7accf5913353dfe0618af09ed71fec4028f6b0b8531d62de808918e93df66728645193d2dde0868b769ef70f847bcc2d519c93dde4188b889e8b2dc45bd873d1e8a)) (q (ReplayFast.packedGroup 6 0x48c6e94cd999b217427b0cc9f0c8e320a6b8c9111ae23d8254cca9908b939c64cd899d0a7639c477685bf19eb37742e04b13830e07cc5894ecf8b9a051c7674ddf931e24bc6a889431d3e3a8c6d48e771d3236ac49e8ddf19012e562df8d1b172a33d2728c575191d3f2e05c85ce9d2f171c16a8e9694ff16fc53f8a7b0a8a09946c14a5b9d76162c5ef4eab8ba211dc7554cd9832a31a25acccdf1e8d2ec661a862f17612abe5578b58972f35f45cb4dc18b963eac6598dc119b12e965d28b1a9e9f3d3c49b4a8b95162a12732c4231cc929865308a5b1c9935162e681450386331a6a1cd431a8a3a2c4724a4d8ff6337a694cb7b1a51394e16a84e91c7930262e584110a56329a742ce8114a93d5e5b28f571afa3a12725c7cb1e8537367a38b891b9a20f2653cca70b952b5e59b8dbc987f162c23b856e99b333642e54e579cde2d2251ac4e9083a129a51dc81f10693d2646c8b351e9133ae2e880e118d13bb67788eec9e2f0f942e18e1f06520a7464e4b9987c22e6252ac4dd17e13dae7b585be95332a642314b07856e13ac56a4ac38b8a0fd415b8ac29cf72eac67d4bd989d22f627c5c4851f1531a62e8821f17bd32c609c8ce296df0cc45b74ca7994e19246584d87899a197c2654fbd984e345c2e88fbd0b4a120c6c34b579bee2d5a7a7cf4f12713b067608c691cf52e661508b989c2f16fc6cb85450652385a5b0c449088e32a2690c5bf06923f1264ccb9d19313dae1358ca898973c4c3fd8b8316f6312c7b585c31a422d847938e7b160e37927d8c5c307be3ec265ecea31d32357e5ae8d5e950b29ec53e8f0f09d21172665c123014a38926deccb31b7936260628d890b8d39a61948d8295833ef42e64d879b0e1732571c45d15c61182541c0c90b8136661178e870b8e0b7c6cc4dbf9d6a13226caca7b181636527ccc3691f313bb66f08eed1bc937360708e858b861fec7424cd399a617427e4ca9f1735328675d858f17bd3e5e5ce8fbc994717445b28bda99a7334c2ba8ca2983330647cb4ea9986208447544d539d7619845fa4fb78ba208440c68fb698a324644988d511d3e35646288d529933162c64c865119413f361588bc909653d867b0893e9b2b0d2c6ca4c8f8ba2323c61a4f978b962bd46148f969cab01a40358cf29ceb0b542d184ef1c79360e2df8d971951389e2dd8b931c4e2bd2681c0e501ce31f2644cce50b822c7405d85be9d773aec2c985cc963310dc58c4ab184d60f9417b4ab995722ac46444b2b96561f546998b7d0f5e1eb430d87d698bf17442e385a504652dae2e685c50b2a089268ccd190b7d3d366058f4c987b30f42df4b6196c22dac62f4b9196d62e42685cd0b0b7d2a8655085be9f033e042e74b21964216f26c8c4ff1b2133c627f8cf09f673ecc2e74b4d969a17027bccf790b8d2d9e5b385bc9ef73dec2e34bff97fe1722680cb370aa52f7e2e88bdf1a0d328e2e88ca30cc23252642cc850b8d34460b58d1097bb17145ee8d00991332242de4e8f9d1e171a5bbc5a716ed3df67be85c696372c6c49b4c9999321742516ca2d14523792531ca33145e3792629cb3b07ea314a6d2c48f1b49297652e8a631a0535b62e589811ad9391e0918e471b0532ce2e7861719653e1e7c385c6974b2c146404e638b1612c2717c5c71b2e3e1a663c5cd198e18446614cb786ca30ca525ca4b148a32da7cbc13d19993b565e98cf2963724e470d8b1a985b2ecc2544cf9871e31027e2c5bf063a385a631cbd31b853b1e09c8ec6990b32143278c62982f184c6604ea59d4a2bc2688c0411a2131464d089931cee3a8c7cdcb8712853ec67d885c29f8730c42ba8c669e9f12e426085dc99e3102c6784b2d97262cb47a74b4b845e171c5a58e7d0b79335e0d88cce96972d2c2e04b9198be3ce25a5c22f0b8e2d2c6a485c8967f13a45fe4b4b89063a1c5a584e918f12d2e2e1822f0b8e2d2c0ff82d50b76010468885c506f6080475c8b3f17662e4466b82e715f6120c7e185bf03f607f4115822d0c5e3a1c7cd8e87045e171c1008b4b05aa16ec5c881ff008234442418afb1d722cfc5d98cd71f8616fc0fe862f1a3631442af8d1b0b8a0dec1ef8c1718813e6e7cd82e70b8a0dec7e285cb17662e7467c84f5094e30b42128ed519fd33e61738b9d0b9a07b42e2837b1f8a172c5d982d50b760b7c75c8cf90b9a023c03c808b1f2e38ba67ccc1719f233fc59d8b17168a299c0158f8e9f373e6c731831d07022bcc67f8b1709d22e9425384251ce9305e1738b9d06f63f142e584e9185b17342538ad5084a369c6168c169697120c11785c7169613a47754b4b890608bc2e38e8716963a1c11785c703f607fc7e185bf090639547e685630abe29447e48dcc969716ec16a84dd169537362e58f7f027633cc2748e389f93171c28385051cde13a463c4e5589d2346c24181fb0c5e3a1c63c8e551f913e3e2e68af518523e3a72ac22f0b8e3f0c2df831f1cde107472a4e6b9cd62fa2627c93f1d313e6e1178e870b8e3f342de8483086a347a7e6c5c10c5e07ec6288fcd0b763e6c020822f0b8e170c7e185bf1756313c7e44f9b83b207ec11785c71f8616fc6288f9b1b9a18bc6708dbf09062a0c0ff81fb158239a46df84df045e171c1008fc30b7e31447e685bb1f3637342e5862f19c204ec09e8ccb1d723a1c24185c306ea) (q (ReplayFast.packedGroup 6 0x2aac7338a8b1dd22b745d985cf1a2e3b0c2e04b97972e08bc74385c71cde29841cd8c8515222a12530cd9315f2399c56e8bb309fa174464f85c09d8707b47c48c611d8629845994ee99a2e13f42e78ee90b9238642e28f170b8e31342d08aab0b86168c29184410a4e13a423185d11d0e33640728c3918c22a6456e8a37171a3f0c53d8d9315460ab467e83271b5d29ee27f8a7b1d9a3f2c2e04c4d89fe140468b84fd0b9e3ba42e48e190b8a3c5c2e38e6f1cce2b745d985d10b8617047c48c611665386656e82b51b26173c2e084ff0b8638642e380b91d99386606285ce993f17146be8f88951f2a9c6c98a8f15093ba62208aab15ba149c2918f8588ea13a4771845d154e2a3c6c94aab8b862b7455585c5056a364c2e784ff1f0a171c76680b90b813e1674485ce95572aac7c285cf03d6399c56e84fd0ba2140427f8d171dd216fc64f8f1719b2171c63080e51a0639bc2e18dbd1f060f7c641839b1c32170c1ef8fb1189a364c24a8497165d386670c8fc315062e3270cc5bf0b860f7c1948e191882367c64e8aa31b0a3c1c5574c9f8b9217047d08c9e9dd3174410f85cf1dd211040ac81571a062e5c6348d09090e172461884d917fe127c7d684d11d72375278ecc0b1de92aae5558d9309fe13f42e885cf045e171c78e85c10172173a78ececd0b852aae56e8aab09fe140427e85d10b9e08bc2e38e6f1d0e13a463c4f859f0a2b7473382ff0b9e07ac27e85d10a0213fc68b8f1d1d0e32cc6de85bf05663d3278ecf1d0b8e2b7473382ff06020bf463c8aab1b2629f460b85be9f0b3c742e38add1cce0bfc18082fd09fa17447c28e8718f22aac6c98a7d182e16fa7c2c5cf02ae399c56e82fd0a4e149428084fd1a2e3e2c7c28d92982f305c15b85c49ccf149c29285bd1cce3e2c6c94e678b7a3c742e085cf09fa17447338e8709fe140456e80cb0b8e37f45d982b70b8a087c05285c3190a3b046294e678b7a399c2808d1709fa2b7427f8dfd144e3e12733c5010b7a13fc6fe8add09fa345c7338a251f0b2be453d85d1056e3e142e285c91afa31a2733c5230a4e173c7338af91e3a171c27f8d1715e229ec2e7843b1742055c6598ecd0b853c7627f85011bfa2b7427e8d171e3a149c2928f8a9e3b173c2e8822f056e17146758f850b913b362df85451d99399e0f685c09a0b34142e18c310652399a530ce691d0e3eaa64fcda10b8d3ebe7d785be9dc32dfc7154f178ba208bc6754ec18b8229ec2e780e10b8e170c76080b90b7d2c3e58784bf09762bda70cc5c3065213fc70c8f171b252b7656e85c70b9e03142e04add8b82173c05c85010a4a3c6c7328e8109fe16fc2a282651cd2170a766c2651cd1376651e8a3f19213b062a282651d8639a278dc4851cc92d0e274848509912bae13584dd089d2d6640d8f7696e32dc478f87c31ecd33d65c28bd719ea1eb269bcd3716b12b9e69a8b7f1a7a28ec5734b2d965a173262bce5d18ad3c8647d8f209c1723ec7054d4391f2382a75ecebd1a85365675e88e69c6738cc6a14b8990662e2279cc8331e712cae595880a9a6734cc4044b7f9a66202a69acd331a693c4e7898b7e97073c4c5c14b859e26201a5bdcb7b1709378e5bd8de296e32dc45c24f458a8a3d127b8c0cb1ee12e5e5cb85d0993332642e84f1794f63c5a7cbcf970ba13e667cc85c6972b024c5ca4a35890228d2665cccb0b812e665cc85ba994b15f46524a7d94fa36525d8cbb10ba12dbe2808b6e9f1713ac7c54d91886636427cac83d16f6378c6998f9515d62d0c7a38f1b1d813e8e7408fa29e8b0ca46c584150afe147a678c439090233c2708c4351c2139a62df83df1cd13c6e3e185c10b7a1cf46ff8f1a950320f43e18b2b0b8a20445408f4516863e546ec4b599a7a2d62573cf4716852d665ac8b429bb337647a34e5d96e2378a760c80b100e319251dc5c5102231bc51d4f279e4e28b47788ec095d734d44058d3c9bb3202c40f8dd89c8716f439e8dff18ad2a0640885c51a6a34ec69e8c6f0ffa2022617c5a71c463d4a60dcded1afd35b646c88e11c7d36d64c08d4d1d3e36d46b64ef589ba0b546c34ee79dce16fa72dce5b05aa16ea666cccd1dea306a780cbbb0bba15342314e6b8886112c60e4e5b8b9e396c7358e6f15fe3dfc2e04e6b8b9e39ac72d858b1d6a0b7c2e085a5086a2edc7808afd0b4a120c2748c2f1cca2ecc0c8843509be0df453e8a811c8612445708aeb1cba31f42e48ae70a163b3421183491b8e2b742a6854f0bba3b840628f7f03b6327c09d8a61159e3c745d58ce09e0302e42df4bab97563c0272ec37d14fa2a047218ae70a163b340c884231cba3e042e4819116962cdc2a6854f187e2b5c6598d7f0bba3b6409d85bf1bee0f7466d4f8195ba02e42df83491f0216f401785c91db235ec0b38dcf1b75336e66d85c315be301256eca9915b939761be80cb0a16371c05c85be9cd716947354c3f9efe1702735c5cb0b860dd47224b45968a13d47354ecd98623b3461f85c89e9716f40178f4a9cb7396c2e482e70b162bec5ce84770b4a39742e14e5b89d2108c57d82e7173a120c16f85bd1a22171472d85cf008228845118b8d1cc6124c2e185c51cb630c471c8cf317a62ed464385bf0172170272bc5a51cad374e2e080d91ba530de06285c0982f17040fa80a5024600bc60b4dd38b82) (ReplayFast.packedGroup 6 0x2c1c2e680b90b7e0f7c1948bf714fe171427484231b2216447408af3056a129a683c97f13522fba5c5c7fb1715322e7408c8a960f173c58385c5043e065468385c519b210d42d2857506ea06540f685c5014a087c5db8b491cfa39145d18e5709be16f47d48a6706423e2465d81230092295c57a80b90b7e29445fc8e491de9341e2e48d0709d23baa583cd490b922da42e78cd90b922c1c2df854506520f7c6568a7f06d232845664b69886a2e8c5b48e60959b030c5664c87990e393a650c1950b92328427485bf06520f7c656836915862d5413d8d65018603247b88b8d1ca2367c6208c3b1bf22bdc1c88d85154a2b52566c0c9171a39445ed8cee960f02e42e74b698a0e395a5a1c2e5168539861b485750b4a3982561c36907ea2b0c5b48a9f15ee2af47408b0695b71c9c2dd8dff1022312a677ccef15b62b3271ece3d05aa3ce41b48d8f0b9d3ce62e28f391c7a38446af821f0b9e065416a8bdf18c2363a79ccd490b9138466a48e109917322c5794c0398063ce2549cf1f01723daa6cdc5c50b22366a77acc2b162e38925f7c98d0b9a32045f78f3e9b2312046c84e118b9a38f41f08c2b05aa13742e78e110b4e3bd454984391c3e339c084822f0ba23e5c73e84831b4a2f445d98f229c23137416a8e11090a2fc2708ce110b96173c1f08ed506e23c741e480b91ed53b562e78e3d07c23dc2708c5cf0b9238f41f08e110b8a0da47b84e118b9e0b547088a55152b121c7844f7786660eb26eecb8516822f5a772ce5d1dc23b946ee85bf0f5a2e147bb4aeb8a42329a5abcd9f16ad2cae1ba85a51c893b965eb8ee49dff206c77f4e3d9c7a169c7294ecb981a2ee2755ceab12222f944e88eab1b6a24447b14b0f95d22c3a6afc2d51c2316947084e3d8b9e02e416a84e91c7a0f1c41e89a90b9e168452a848509022f642e88d490b9213746af891113a610d473a8949166a24943e18ecb1cba1f2c79a8b2b167616fc70b826b0b963c245ed85c514762b9c6e683f507e22bac46c8d4717ca2a547b18ed505aa295424084851c2e26044a48b351a92244476587c31cba1f2c79a8bd90ba2172426e8d5f09d238f41e3883d0b7e172c2e78f09165628ec5ed8dcd167617141fa8aeb11b22a547b18ae71a8e2f94492892f1aa23a7c1f889a90b42274c21a8e7508462a5c59b81ed08c62a644c6846b1eb22aaa54bce7517b2174427482d514aa121471e83c50b42120470b85cb1a92172426e8d5f0b9e354c78485c507e2108c54b8911166a3b2c72e83c7107a1f0c3e58f3515ce2cec2df8bdb07ea2bac46c8d4717ca2cac51d8dcd17ea08440c8898104d626a44e98435129224941f08c2b018603240ed88c5178a3a9c7858f4f1eb23d8c6a5892f1d3e25047518e771b5626340da81af198233345dc813b149e3d745a88d6302b92a5e2e781910b7e09ac21a84dd1f3e2a5c5e282b11bb13b566da8bc51e9d2a567b78a951ed137665e48e3695d7173c21a8c2b08b207c4575815702c637647bf4aeb8b9e06447cf8aea9d4339e47d24d2186923c7254bc4dd0b7e09ac1f08a971a422b146058ea09863329c6188ed499cb3ad40848ce49d631fec66f4a958ff620125c4ceff170a206a772c81310363b945c44b9997323202793cd390bb93bfe77f8f271e712ad64668ab4952f2a5c54a8c3295573d3c79f4c258b4a362268ac36717912e661ad8f4e995b2a5c54a8cac9d971cf4181873a9d1b3a347658b98956b365455a4dd186463b9a7acc99b133a3d646e885331a293dde409881b0b8a3ddc5c48f271dcb1fec6394ab19e723c9c77f4c51922231426e8cdd117de0a841888ab09d4f2a8454b8ea71bee3b9c5e98ee49ed716fc1948f6a955303cc5d84d0f87fe343a593c501164d2a9e2de804901122fa2790c4df09a538462418e109abf121c5f84be3928624f45f18b3d1abd2b0668b818b158131764628c5d1a5e3c846284f2994761ff466f4cb38b9e07c46594e4f95e63a042108e4e9c2313747084d579e1a3c9c6ab4d0788fe11ec6834cc98b9a33243168cc29ca330c47284ba388162e8a78fc0cb0b8133de6ff8c571e6a3d1c7bb883d103602dc3d68b84956b3d8c7908e8b9d1623825f5c5bd009600bc5c9805f17d533e62e1831d19f23aba7b5c5bf0a8a3daa556caad156a33da5bdcb7b1e3e1f0c6944f398ff6170c77f8f3918de204c6394c35986215d461a4d0b9a16367c57b8d8b1e5132de1348cb69c133c346f28c729e6b3d0c5a08b709b97372c79a8e089dd331cc5a08b829aef35dc57a80d51dcd38160cb81471c092b762e18da18b8236842e08add1dd213f468b85cf15462a9c5548afb0ba230945558e871efe3ac40b485bf1a0a0ad47564aab886a2d0a6d0cda10b8d3ba62e08d931dd22aac293852309fe345c54585cf1e1e171428084fd0ba213fc1178e870b8e39bc1b48b3295172a2c6bf8eb11b4237dc73485c69e1f14045558f0f15ba13f42e885270a462e5c73381691f0a1722733ce671b421702733c5230a4e2b747338aab1b262be454784fd0ba22ecc64f85c70b9e0da42e0839b1b1d327e64f85c0972f13f42e88d9315f22aac56e85cf0a4e140429184ff1a2e2e5c27e85d1043e364c57c85cf144a3b0c0708b6c9d87140456e85cf09fe171c7378ec306d217041cd8d8e9d8713fc2808e6f0a46149c27e85d11b26))))) (q (q (q (ReplayFast.packedGroup 6 0x31840728d7d171a29747e18dbd1882367c7b58ee715362b246868bac953f161c54f4aa392222cd446c87ad16fa34d439e8b7116fe34f451d8d411a8e2f944088c6f0b7a274c4d485bf0a8a0ca47b58a9b0e4e2b6c67b8f6f119a3d2448c89311f3635447518d751b523a646b88d6b1a4628b45d28aa29a4716f46ff873d0ff6348a544cde11dda2a245d64d798b9a35e47678af09b330e441c984a696cf16f42758b671b3238f45834c31986232ba60fc97f0b7e24bc6a88e9f183e2fbc7518a9b128214fc7a74e2f96860b7c68f84811c5d36865c681951b423f0c5ab4b678b7a0b7c5b34b598b8a20446378b589c1f26042e589d30ba2246c49889411d4639dc70789831d323f2c49e4d43966a23647858e0d131e172c5e6898113a623347a48d4318a231ac4928db49c171cf43e18f669d17300c4664f3d9e923cf263bcd251a5d3d9646288d9166a3d9261ccc3918ed3bfe2de8dff0e7a3efc7744d9986d236626eec8cd1e9136661fa8d9898ab1cf43e18f66994b16846524b918f862e427c9cde30f963e4c62a8ddd1dfd3b766f08ef11db92dce5b98ee89a87350c7458e0a9c1f383c7438b289edf23647b78a5a9c7f233c4708e3e9f230f6c7c84e438b8a20446378f889a1b2c1c68684830ba134365838c958b9e17442ba83750b4a2ccc64a8d0d0a0e39ba52dcb351ec52c1e5838a5b01ca039c72185cf18c209cc13a8a5f0b9a3c7c05c80c90b7e309c2a283df06523ebc7d885c9171a3f0c6208d9f1592362c57b84111936147c27e8f529f6315fc1ef83291f62367c7a24a5f9c8609cc5838a5b01ca039c30e85cf18c202940ca81ed1e3e02e40648f7f0b7e0f7c1948a5f15ba15147d78d0b0b922e347e18d9f1882362c564851f08222bda52fc5bf06520f7c2e78ba71f52297452f8d7f1f063f0c0d18faf1b3e31047018ac91936104457b4d0b8b7e0ca42bf8a9b18c2342a7c9cf9316f5296e72185cf1f3a171276ecedd1bc93cd62e28c6f10222f5c40d8c210ff631ca721cb070e7a1c9c2dd8de31c863cd45bf8a5b0ff6337c6e680e1107a34dc40280e501ce18742de8dff0b9e318479f8fb31a0624947de85bf0f5a0f7c1948fa11e2617244888ab11d7a25245f288c50a8a2ad4656892f1aa232ac19485cf014a06547bf8a831c0a051c0b48add1d4a3f0c6114cab8b9a2cac655819f1efd32ae4e985bf0a8a0ca42e781f11c4636f45c68f5319563f0c4bf8c411b3e3a7c5648d069f7b173c05f8fbd19653ece5838a5b01c23cfc39e87270b76378c7218f3516fe1fec66f8dcd107a34dc40285bd1bfe26a446c8fb30b7e1eb41ef83291e262ac475e8ccb0b9a36044888be51656274c4628b3514fe233455a88e10f863d0448c89311f36354478d88131706355c7d38d71167a2d745c78ac69b03332c2e68b0718c23ecc2df832907be15fc7d88d811b3e365c26c8545187a3112665cfb30b7e0ca41ef85bd14b62c1c07280e10b9e31846158195163a3d845418ccb159e2c1c52d80e70b9e16f46158fb30b7e0f7c6308b1d1efe2bfc66583290afe367c21a84d90a8a32dc61e8dc4959f17245c68fc31882367c1ca8acf09d210d42a28a7f196e376c5aa8daf1ace2bb46874fb38172173a79fc7270b761f0c7df4a5b960e296c79f80b90b9d3cfe2df83df065215146568f3f0f8616fc1ef832914fe17146308fb30b9e169473085070a0a39bc5994fb39e36274c2dd85c50b7e0f7c2e78fa10b9225240ca8e230f5a16f439e8adb0e4e378c7218f3516fe28ec6e688c5119a244455a8d351a7a34fc7198be518de20446ff89a918c2263c7d989d3122223140ab8b650ff620f45c18f0d1ebe24644988f9b1aa23a8c5ae8da91d3235c462d8a2d174a2a8a7d9cfb31afe2e347b88b3b124a24bc6a88ddf032a16f475981e303ca2f5477d8f7f1cf2087451e8f2a9bbf25fc74f8ddf125624647af8e711f113cfe2df83df065229fc2e68f1b0b8939c65168e71174a3cfa551c93d1f9724944954a5b9a922c1c52d854506520f7c2e28fcb0f5a29fc6568b691292274c48888d90e7a1c9c2dd8de31c863cd45bf8a3b1b9a23147858b351ec634d469e8d3f1c6638342de87c315b623344708f41123224c46a88f9b09d2171463788111bfe26a47518b5d124a24ac5518e991eda36a278dc4e91edb2fdc21185911d02129c15a8f6c954724f46b88ba51f4e28b47c44a5b94b616fa5c7c9491d31296e05c85ce994b136c6524f898ff6348a526cb7f149a37325f1c9d317c53cce75189d31e653d6e7ad8b6301dd2ede7678d7c960f2c1c2e74f459b263d12583cd49160e17345db85c90b762cac7c485bd1a22296c5ed81691efd296e05c85bb1f1216f45db85c91a2216fc19483df160e15146568a5b033e3dfa52dc5bb0b7a34442df832907be29fc2e68d911c3e2cac2a28a5b171e05a47bf4b8f9f86319c5c78cef1b262a8c78d4f89817216fc19483df160e17342e48bb70a8a32b45958f8917b605ac0b48f7e9f1317342e485bf06520f7c53f8d91084613a47c4819f181205ac7bf4c098a8a345c6048e1f06520f7c61a8ebb1f16393c6cb8dc715ee0abc71b8ab7157633ea7c4ce1f16560ca42a283df14b63e2c6c98e4f1b2e30246e38af7055e372471b8487156e2e3c6334ba395ee0d9c6ec4c35986a33ba722c3df0a8a0ca46774bb78b8a) (ReplayFast.packedGroup 6 0x3e4c58b842306520f7c0f681950a522a0c6e9845d1b5e2e345788b071dea2c0c0ef8ec71aed3e4e4c68f931ede353446288cd1e9224644988f9b1d4635d47aa8dca99a717441ba8cd29a1b108c5958d490b9210d42748d0d08c2117422484450a42307454a8ca6954735242e4843517e2173c2df83df065229fc2e681951546384c73e8f171c5d384e2e780cb154617342e785bd1a9217246888dff0e7a16fc1ef83290a8a13a421a819503da2e9c2128cad014a087c53387ad17e2394c39387c31a522dec4888b3511b226a453f8ee71952374c7098ba5189616fc1ef854506523b9c2748435195a17346a485c90b9e29fc652836916d23c5c7c88f6107ee0e545aa8bbb0af63102625c813186e3b9441e8f950ff6312c6a38eff1ede2f947868d4d119e35b448c89311b3a2cd43d685bf08ce112477688c51782349c7648be29b3b118c5aa8aed1efe37ac57f8e1e95472fc421a8b430b7e17141b48aa305be367468f4aa39546032c2e74d9d87ea12046ce4b5588c2118c5aa8d691d9d32b62368cad08c12a8e6a4891111b22cd43d68b7d17e2394c3938b7b16fe28ec69a8d3d0b7e173c2e28b671bfe1cf45c28b591a7e351c5f28b6913a60da43e189a907be0ca42a28ca512923b9c54d8adb1ede2a8c1178f991f220fdc5cc8d4d122223144668f49123224c47cd8cbd127a24944954ecf95ca3402551cd490b7e17141ef8b69129223145514bf18b9e032c5f885a50b4e3b3c2e78fa10b922b442e28cd91792370406485cf0b4a17440c885bf0a8a0ca468b8b470342067c2d383df1ed6343454d8a7f19e2387c2e284eb0b92309c6be8b8d15f630d47278ebb16de2bdc1578ab9084638da6e0c5cf09d6030c2d38e230b7e0f7c2a28329153629fc2d285cf1f42172466c8cf11c3e17446178dc1171a31f47e18afb1b2633ba5f8c5cf0196173c7678fa10b9216942e88ad10b8a344463d8c7d179213ac5f88dc18b7e0f7c2a28329153632a453f85a50b4e173c7d085c919b233c470f81f10ba2388c6178b8d1f8637047358e450a023a0266cc5d10b9e17340ca8cd91c462eda568cbc91f3a173a5e4c5cf019616fc1ef832914fe173c2d285d11d9e3e842e485bd179217146bc8cf11c3e24946888c7b18fa1eb439e8b7116fa2dfc71588131a6a34f43e18f671bfe24442a28ca512923dac7738a9b0e4e3b9469f88c515a2173c63d8fa10b9216942e885a706520f7c0ca8a831b6230bc6d04ad19c662f945f885bf0b9e3e8448885c90b4a274c2e885a70b46191c4d4832907be388c6178da3171a20f45688fc31f262ad46208d9f1592307a6bcca831af12f265e485bf07be0ca453f8f1a97e3067c7bf4bc98b7a173c7678fa10b9216942e88e23179235e663d8d111af12f265e480cb0b9d2f261b485cf0c8e363c3d68b7d0e7a2dc45bf8a3b0b7a31bc40885a50ba2169c2df83df1ed61c9c67b85cf0f8615141948a9b15b6191c76783690b9a3b9c46288cd1b2a3e844888d351a7a34fc75e8be51a1a10d427481951c46263c01785c913a6168c4d48ca512922cec1f88f2d171a2f242df85cf1d9e3e842e485bd0b4a17442e681950b4e388c1ef8f6b1a1a0fc40178b3b1e5a2fc45c687ad16fa1cf45b88b7f147631bc408872719ee1f0c2a2832915362b6c1b48ee7118a23346ca89111a6a34f469f8ebd17ca263c0f885a3194a131470a8b0307660ac4559842509463dcc67f8bd3162e3b446f98cc91c4a087410c8f7f01b6036406b8d77008238045354e15898a204421a836918de16fc2e78fa1122217243e185a513a6169c2d189a90a8a1eb465289491bde38546f083b1065e2b2c6918eaf18ba25fc6a9850f19fe370c24e8d3917752fc62df83df0a8a0ca454d8ee7086a13a42d1864714fe32947408bf109ae2d84641835b15ca119420d841d19152f265f884d716c2320c577835b1d2a0d9c5728c0f1c4a11946918b17083631746d38af712fe0ac41088dfb19fd2ace21a84e907660ac4559846b17762f242c38e36956711945728bc919f63104559857b1615322e6458af699070da419483df1b7217742bd8c409d9f173c7678c831d9e3e742e74c838b8a320c0658bf2990717146a485c90b4a17442d385cf0b9a07b40ca8cd9186e2e9c6308425019610d427485a70b46191c2df832907be32947b58c831a1a0fcc61c8461177615ec6204ecf9a92172421a84e90b4a173c767843509d2169c32385bf07be0ca453f83691aa216445fb8d9108463a147408c8b15e634345f882b508c2310c5b08b9b078a3dda6a8c3691a9217243e185a50ba2169c32385cf0b7e0ca41ef85cd03da06546a88cd919d62a0c052821f01ca35f45c68a5d1f8636f46208395190535461b48c6f0f5a2df469a873d16e22dfc69e85bd1bfe3524488843509d22cd446c85a513a6169c2d18647135216fc1ef832914fe32944a48811147623146a08d4717ca2a8c1a483cb078a3a14740883d0e4e34345f88f47170a135c7b28f69119a3d2448c89311f3635447518d751b523a646b88d6b1a4637847788c0f153e2eb2767c5c51d9e032c5f9c5bf07be0ca453f8d911c3e108c6a485c9086a13a42d285d10b4e191c2a28f6b19523434230845d16c211145f98bf11e1212147408d9315d62c9a767c5d10b4e173c2df854506520f7c2e681ed032a336454180a5043e)) (q (ReplayFast.packedGroup 6 0x34b45168a6316b62c6c75f4dd19a9e24ac74f8d3b1ab23a8c6b08f11178e26846e84d1d931e17345e688d9166a2df45b88b7f147620442e28c6f1a6a35046a38be51a9e3a7c6ac8805107a3da43e188cd1ece3d2448c892b1a763a8c78889a116b62c345c08b1f1bce260c74d8c4f126e24e470d8d6f09863b7468e8d6a9ab735844d08b811ba32d6c6964c818b7e32045cc8dd09cef39dc6ad4b959cee2652619c9311285353e4978d4e9a7724bc4a14d359a6a34ea69ecd351a7935864e88d609a5b27446964c1193a63582543c9d31a5930be2d28c2e9a273b4c6894f9186d23e42560c19115813d867b085c6970b2dec5c24ba58b7e2e9413485bf0b96062c49b89391c362e9458d84b918522a1c6088c33172a37dc5dc4d1398ea2a9c27a8d129eeb1cf43d68b710b7e1c9c7ba8b8896132c247a44db593a6171463788111a6a34ec5bf8a3b1a82351c5f28db51ec63c2c5ac87fb10093d0e2de808b00562d125b9c5c518de204441e8f0d0ff62dca608c937127232042608c1098af315c7a14b9999020d645cc4ddd918a37726cdc5c50b22366c7e44eb585be3ad47694e7f86d239fc6908f78962708740928b12992b173c05c8c94971724445c58ab49dc7348c7af4c5d93a625243fd8c731e1a317448884751dc5325664a85bf0b9e2fc41ef832914fe2d9c6788e1f162e2fc42df83df065229fc5b38cf119a60d247408e6f09d231e2669c5bf0b9e334c7d085c917ee17146888c7b18fa00bc5f883df065229fc5b38cf11c3e391c7738ce5169a03246138b8d15e232c45c98b271f463a047378c8d17cd2c5e2de82df166532562e8848319292c9e0178b4d19ca07c45938b17018a374c7be8b2115e92fde5f885bf07be0ca453f8b6717ee33c47408e6f09d231e25b3c5bf0b9e334c7d085c917e20f7c1948a7f16ce35e42de8fa3186e0d241b88f7c96cf2d9c58e85be96cf173c66985bf0b8a2d9c1ef8545065232a463880c91f4224443d68b7d1ed61c9c5bd8b7f1bfe2fc4777873d170a31945ac87c315362b6c6378d35102234ec69f8ebd17ca0da46728ee7005e17340ca85c903e226a453f8ca5129213a421a8b6913a631b4583845b08b208b4115822f1f323a3c7c88b3b07ee2e647c68f2d118a233455a8d4d1e423abc26384d7124a2ff46cc892f128232f449e892b12323d7c6918de1181e15ec2c38b0e9d5f17141fb8b3b0a8a329422a84111b4e3abc1978399072e2e8c77a4c6d97e210d45a184e90b9e334c2df85c516ce0f7c2a28329195231c4064836919ca2a6c7738f6b005e17340ca8fa103e229fc6528c6d045a08ac1178f991d1e3e4459d83f71f1a3ee420d841d1b4e2bcc7b984c709ae137c67f8ebb165a39ec6684cff8b7e0ca454d85c51b4e33fc2df83291536369c1588c1509423a4c1ad8f2699ff33fc58b832f1c4a2bdc68a84ac9ee710942e48f2d171a08b427485c5032a30747b984a509462f4c67f8df3162e3b445788e2503f2086402080db01ae31027dcc5c507ee10d45a184e90b7e0f7c1b483291dce3dac6528fb915ca131c7674ae5886a13a42df83df0a8a0ca454d8ee7183a2b942e283f70b7e0f7c2a2832919523294233844518862eec2bd8587155a2af41cb851f15d238da556c5bf065217141b483df0af60e342c38cff155a12747498d3895cb17141fb843509d21514652846515ca11542088da71d5e0cbc1cc83971bb22bda7dcc435168613a42df83df06523b9c7b5836914fe32947408ecf1f7131b62df83df0b9e171463683f716c23a242df83df065229fc5f884351686107457985451536171420d8da70b9e334c7d085c90b9a06547118b67005e31b459d8f2d171a3b9c7c683f716d2274c48887ad16fa3dac3938b7b16fe37fc777873d170a31945ac87c315b631bc69a88111a7634fc75e8be506d233944c789a9194a252446288cd1b2a332426b8c8315de0d6c74a8367181e30547128d23162e317467f897f042237ea664c5c50836369c2128fa10b922d9c01785cd16763cb45c6843509d20da40ca81f10a8a0ca41ef8c1d1ee612942518bd319fe37cc58b8abd1da23dfc7128cc919f2087410c804101b2036c06b8e070a2238046184b618b9e171421a84e90b7e0f7c1948bf11dce29fc5b085cf018a16fc7d08bf1086a2d0c2e284e907be15141948ca906d22a6c7738f6b194a3e44551846508ce11246218bbb183a2acc2c38e931bde34e4197849d19fd2d867408fb909ae2d842328ae5018a320a790cb8d086a2d0c2748e8115e63c847dc8aff15e201046688b93165a07e45344c419c0233ca757c5c506d20ca41ef8eaf0a1a3102767c4d716c211945728ecf1b7217742aa857b0b0e35941c68fcd1b0931b62e283691ee2173a641c369194a3e446414aa386d20f7c6528ae51d9e15546b28aa3086a15141948ab31bde36146364aa389ae320a669cbf10b7e0f7c1948a7f086a2d0c6698bf1086a2d0c72985cf0b7e0f7c1948a7f0a8a2a8c6788d931c3e365c5798d83190e2c9c2e28d0d045e3df42df83df06522fc421a8b43154633c46cb8ee714fe387c2e785451ca6364c6c18af3164e321c2e28d0d045e20f472384e9084632b45b78c810f5a1c9c5bd8b7d16fe38ac4098afd1656274c3e18d291a6a34f46a489110b922cd446c89a9129216f439e8dff1a223b9469f8d4717ca) (q (ReplayFast.packedGroup 6 0x108c59f8c1d15c213047804eb18b7a17442e785c91d62344466b81691efd335e2e88eb10b7a172468885cf192a172c0c88c8f0422319c2e58f7f03be076466b4eb18ba2173c2e48eb102d605a47bf4eed907a3da43e18b851ece1c9c79a84dd1dee3bb2758c5c5192a172c5e68c8f0e7a39742de8dff0b9e25241ef89111302032406280b91e3e20f43d687c316e23d9c5bf8eb115ce3d1c7458be51352333c70d88c51eca353474f8ccd0b4e3a5c3938cf51ed223347a4891916ea3a8c73b8c11178e2a1c5ad89a1172a260c74d8925125533364c089111cba2b9c2e58e8b17ca353474f85d1032217241088bdb17ea06bc4928db71d462c344c18e9b125624647a488cd1ed23d5c67a813b199a1c9a667c9110b9e031441e8c950b961cf472e80b90f5a2dc45bf8eb11e8e17143e18f670b7a37fc78f8949191e20446378ae71d162f9466785a71d2e1c9c67a8f691ede26a45e68981118a23347a48919124a169c4888d4f12563a7c6198ea31cee30445e38a8716b626845ca8983189e35bc5b98d6a99af04ec66b8d7a999f26a4062883d019217442e581910b920844488898117b62fd40d781b3124a23147b28d4f1d3e379409d8d7b03b6333a6f2c5d1122217244c08f570ff623347a48919125630cc7518b0d13063a6c6278937127235bc0bd8e091ad5323e58e8c8e9beb055c6fa4d3b922217244928b3f1a9e3a7c6ac8c11178e2a1c5ad89a11e223a8c6db8d3b126e24ac0bd89191bca31da647c5bd0ba2173c2e48c8f1af2173c2e885bd0b92323c6888d3302d23dfa699c5d1192a172c39e8e5d191e17343fd8d330b7a37fc2e785c903223c5c7db8c6104223f047bd872718ae3ac46e683df18ce2ddc0f68ba7043e029409189251a560b946f584e9084a2524488843513523e3c5818aa71a2630ac0168aed15c635f4680813b0aaa2a346b28a4b1b0a33ea7c7cf951d162f9439e85bd1bfe315c4028c950b9617340f685d103222c8c0e280a5043e299c5c9883d02462f344c789811f1e379405c802b0f5a2fa462a80f501e2300c40988271ede2e0c6a78f0d1d3e233c6ac8f49182224645e3892b150e30cc6d64c8f8b9e17442e48c8f02d205ac7bf4a459022206c2e28c6f0b7a37fc39e8c210ff63ba2647c5c506d2173c2e685bd192a172c1ef85c9191e28a45178a31148a37cc09d8ecb1ec22cec7968e791f4a3dfa6f9c5bd01120da42e78c950b9617242e8821107be29046f98ecb1ec22cec59c8e9c948b32542e585d1191e231470d89a910221cf472e85c518de34d42e785cd179a263c2de8dff129224444c088d9166a29146da8b7f1d62169c1178d411cfe351c39387c317ca3efc67a89251a7d323e39e8c950b96173c2e480b90f5a323c09d813d1bca3b2c7058c950b9639745b88b7f0b9a3ac440885c518de34d42e785c90ba223146a089a9179a263c48889810c8e169c5ed8e23194637347ab883d1c6623343e18be51b2a3d9c62e4e0b922232542e5873d1cba17242e785cd0b8a02e43d68b7116fe3ac44088c6f1a6a23146a08c8f027a37947058bd716b238cc5f289a9179a263c4a48981107a39fc7b487270f86233455a8d231a5e24645dc4ecb8ba208bc7118ca29773249479bcd4f12563a7c6198f36981b172c6148af5181a07645dc4dbb8b7a00bc2e885cb03222f6c77d8b131efe28f46dd8e9d030a02340458b931bda30a47654c8f992a172c39e8e5d0b920f7c2e885cf0b7a17342e2836901721eb45b88b7f1d6220446378d350422323c4628d4113522f344c78dff129224444c08a8d17520104679892502fe28842d3822f107a39fc7a387270f8638cc5c28be51ed2233455a8d4f1d3e35646088bc7150e2d6c4d08f111d4636dc69d8939125605ec48c8de51dc52ea66f98f7e944316f402f8a211be617442e5819104222f6c77d8b13194628f47b08b3b1d3a02340458ded1751323e59a88d9192a172c39e8e5d0b920f7c2e885cf0b7a17342e280b90f5a2dc45bf8eb1135220446378d35179a263c6ff8949042224444c088c51a82351c5f28c8f0b9a172448885a10b46169c5fd8db4991f394c705872719ea323c4928d3e97f732045808ba4948b2dc405c87ac9b6b24946da4cfb87be0e6c1ca839d146a33ec18e8e6e98af2dc45a08c56979f16f401785c9008602245e78a4517f63a7279bcd591d463cda7b1c5bd005e17342e48bfd094e2ecc7b18dbb1852059c66180a11d7d34fe462891116b23d946a78e9f1ab230445e38a8716b626847888ea31a7624ac48c8f49119a3da4085883c991f2dfc69e85cb0b9a3ac459a88d90ba206346478c671b9a249469f8e8b1b6a350c49b89391c363cd42618edc968b17242588dc9168a3d0c5c48b9a9f93260c5864f638b7a022c0158f4317f72fec59d8f6097131724021817d179d2e6e615846117362c1475fcaf502f639b2799cd4b1b6e3a7c7994d5b9aba356a5c0cc11170224946db8dad150d3cf675188cd1e7a2c3279dcf3b161b26042e58b951bd22d6c5438b81161a357473b8bcd13193a2e46c8b351a8d2c6e4628cdf100a3d1c7b28d4f1ba23a7c48c8d591e9235844668bc71636300a5bec8d9166a23145be8b7116fe34f466f8d411a8e2f9440285cb0b9a2f344c78981107a3d1c3e18f651e163d9c6e88eab123224dc49c8e1b1e9205ec6f28e8a9637) (ReplayFast.packedGroup 6 0x172c2e781910b92084452a8c6702d605a47bf4c678ba2319c7e0822f1c5d29567ce85c495cf32542e585c90ba2173c2de8ae714aa344463d81230322084406480c501863c7c7bf8b8d1ea631f457f813b03b232c476d8af50b9e3c7c1ef80b9192a17242e585d10b7a29546888f7f0276064410880c901863d4c0ec8ce11a363b9c76d8ae7171a31f46588b931af631ec091802f03e203645548c611762374c07b8bed1926395465f4aa99e3e16f46728bed1ba603dc5544af595ea010c75a8e4d1f0e10ec6c34c7b832231ec6174a5589d229525c4cb8917f929562e88c950b96173c0c88ae71c4616f452a85c90b8a0da4017821107be030c7b88b8d16763a840ab813b1af629040b38c929d43030c5188a2f145216f47508f7e94ab173c2e885c914aa05ac0b48f7e94ab17141b485cf07be295459d8f7094ab29547988ebd0b7a022c58085c50b9e0da457383df1e3e2ccc5bb8e9d1766323c2e283690b222c942e88c950b9617241088423086a28d47328e371cde131c6028f51151a310c6314ebd992a17242e585d10422173c0c88ae70b7a00bc79881d9146626344628a55191e108c2e789a90b8a0da405c87ad0ba208bc73f87270e7a16f46ff8c570f863efc67a8a45119a244472e8b7f14762d6455a8a811d7a2f9472f8949192a26042e58f3712322dcc6974a33981a28cc7814f3194aa17141b485bd15ce173c2e88c950b96172410883df17b62fd4798808b0b7a17240618f1f19ca2f8474e8187147a2d3c7bf8c7d16be04ec7598227151a29bc5b54f31992a172c79889110b9e031441e85bd1bfe02e43d6873d0b8a0da452a8d890e4e2e147b48a810ba2397464a85cb0b922f6c5b88a4d1d7a2f943e183df1e3e339472f8ae7005e323c0c88949042226044d488c51a7626346fa8dbb1efe04f47368179144134ee5c28f69119a24442e88e5d0b8a2dc45268ab5084616444088d3b1e6e3a0448c8d2f1c86298c7788de11dba30547764a55992a172c2e485cf0b4e24942e888c517b626a42d185a10b8a31bc39e8e5d102234d44a483df1222260406280b91e3e295441e87ad160228b45bc87c316e232047b38a4d1e6a38cc55a88cd17ca35346db8e9f1d462c344c18e9b125624646978f0d0ff631ca52aca55098a173c78f80c3017232542e58f31086a2b9c64784230ba207c42d385c917b617142c885bd005e064410883df124a2e2c2e481570276338c7d58d7b151a2bd45508167160a30b46494b8b9efe39e45c58a3d1d3a2634649808f011a3bec589816318352e2e48885c518de1cf472e88111a6a32542e585d10b9e169c46280c5107a2de42e48bdb01721eb45b88a4d1c662f943e18f671c4626a42d185a10c8e25244c08f57171623346a78d9518ba3a7c3eb8ef11ab22e645c04a5592221714637873d1cba204469a8c950b9617442e785a7118a031441e8b790b922f6c05c87ad16e229347198be50f863c7c64784231352168c2d086470b2216f46ff83df14aa1c9c5c28f69156a23346ca8a550e4e1eb439e8f670b963cc446285bd1bfe25244c089251b92353c76e8e9f1f123d7c62e87fb131a316c5d28e0e985b30146164ae78b9e17442de85c915ce344475881691efd2e4641e8b909d63173c2e88ae7192a172c2e482110322319c2de8d111d6217242e580b90186077c0ec8f7f027635ec5468edb19c229945a9814b16c62d42573c5c90ba22b9c2e7816b02d23dfa573cae70b4e173c2e8822f15021f0c758898d11b21cf472e85bd1bfe252464a85cb1222260459a8e531a8e1c9c4d48be518ae3efc5bf8cf5148a28ec5ac8f6f1dfe386c6a68e9f118a23347a4891916ea3a8c7888d5d18222f1c5438b5b1bd2260c74d892512553bfe488873d1cba16f46ff8ae70b4e394c3938c5716fe28ec2e285cf0ba208bc3e18fbf19ea2d645228f6f11b22a0459a8d4717ca323c1b489a91cbe20f463788111d6226342748423192a172c4a489810ff63bfc7868e3f12323cda5a0cb411c953cde2e28591124a3cdc72c82b1076637247a88e8095cf244439e8e5d0b9e031441e80b90f5a2dc457385d1192a172c2e48bdb149a3a2c5f28f1f0186064421a8eb1131a323c4a4821107be26044d48c1d1452386c02188c51eca353474f8f3b144a04ec7ad8e4d1bee2a846248d5917013cee70d873d01721eb45b880c90ba226047ab88cd1e9224644928b751d463cea60ecc8f0b8a0da42e780c51352244439e8e5d107a02e43d68b7115ce17446378c950b9617245ed8a4d1d162f943e18f670b222044758898d0b7a37fc4a48981118a3d9460e85d10e7a39742e28c6f192a172c2e485cf17b602e43d68b71149a23144888f65018a26a441e8ae71d162f943e18f67019220444a48b3f144a24946f24c1d966636243938b851ed223347a48919183a2bfc73789251e6e3cf472c4c1d8ba21cf472e85cb0b922f6c05c87ad16e229344888f65118a031441e80c9124a379279ec2b11ddb0ecc7a84de59302353c74f8de4967f16842e8873d1cba171464a85cb0b92173c5ed80b90f5a2dc452689111eca23146478369018a26a441e8ae71d162f941ef8f7107ee3c7c0618191086a16f46ff8949042226047bf813b151a24946a78e9f167e13147ad8df703b62a846bd8c8114ca36dc7768f3c9eb7338476d8f5b16a12cfe1f883f709d2)))) (q (q (ReplayFast.packedGroup 6 0x2b9c5d385a506ea173c72f8b33090616941728e5a974f173c06285cf15ce2e9c54085c9192a172c1ef85bd06ea2b040f8802f0b9a2c742d28e4719ca3b4c6a280b91cbe32241728aff1efe2fac7a58a2b18192bfe2e680a515fe051c5798cc7063a30a46e98ee69e9716941ba83df0b7a17340f88b1d19ca32542e58ac11a8a391c7a58beb0096061c0c28b15038a3a7410d8cc7011a05847824a818b9e031457385a50b8a2a043e1883d192a172c63788110b9a2f344c785bd0b9e1cf472e8dff122226044628df51696252473f872718ae3efc67a89a916fe31945ac8f691c662ad44668be5124a374448c8d2f1e1a1fec7744df58b9e2b9c2e48c95118a37d42de873d1bfe16942e28a81107a163c2e68b111cba0dd424183df019202e40618f1f184a3dc45c687ad1f221c9c1fb8c97124a2dc45c289490ae22dfc6328b591ed226a47188e33119a36545fd8eaa9beb2b9c2e685cf174e32542e5837515820f7c2e48df51d42173c2e68ae70906172464a85cb0b4a17147548ba7118a0dd47968b4b13522b0454087c3107a20445e6898f0b7a00bc39e8e5d1bfe0f7c4888981017230940ec8f710f5a1c9c59d8b71170a28cc5bf8c6516b23da45168e33156a2334692892517ca34bc48c8e789d433dc459d8ea09cf325246e84f2d87be2b9c79685cf06ea2cec7b84f2d89d22b9c24185a50b9e16f45d385c9192a172c1ba8ac10b9a37d42e28f2d1cf239fc1ef8e391c462bc458e8bcf0b92120c71c85a51d5201046798bd30b7a2f04534843518f22b042e68df51cf2163c0f88fa51bae3d0c7168e2108ae31c40b18f9f08a13e962e68fa51852028466184251ec52e9e2e780c5174d396e72d8c98974f10d42748ae706ea120c2d28e5f174e3e547488c1319313e565d3891111b22cd45738d5f0e4e16947ca8d4717ca20f41ba83df1692391c39e8e5d0b7a37fc62b8b7f09d2120c21a8dbf0b9238e464a85cb0b9e26042e6898f179a249468889491352395c5148a2f1462386c5538e271a9630ac3d68e9f170a35646328d611e8e2f1c6968b5b13423c447518db71ede2a245c84e5795ce16f42e78b490b4a2e9c68885cd13522f0426b8949124a263c41e873d1cba37fc6af872718ae2dfc588891101721eb45c28c651e8e395c2c4858f0b0a303c4098f749caf20f439e8e5d0b7a37fc5738d5f0e4e315c5bf85cf0b9a2d2464a85cb06ea2b042d28ba71a2202e43d68b8518ca3d1c4d4894909d2120c0f68925179a263c48888d9166a3e546a38be51302395c6148cc7084a372476e8b911ede374448c8f49118a2332748ce5b1d212a267788a889a2316f42e48d111db23dfa5d3cae706ea169472f843509d2120c5d38b7d182632625becba7107a2b9c2d28b490b7a37fc39e8d5f0e4e315c2e78b111cba24442e6898f12922f0426b89a916fa16242c78585181e204c7708f47124a3dd25becb7d0b922b9c2de85cf16922e9c2e689a912920dd42d283df1c8e13a424184351b7e357c71c8e571b1a28bc518804318ea02246b98aa71c4e33445398a71005a346462f8bcb046d36361ba85a5090632542e585c91b1a17340f68bcd131e244446c8b351abe1c9c7ca8d4717ca20f439e8e5d0b7a37fc62b8b7f09d210d46df8e39158226046148925198e3ea4212821b04422d14047808d1bda30643fd87ad18aa2c6a7bacc950b962f3446c8b350e4e3e546a38be5107a16f46ff873d130202e43d68f751ede374448c87c31611395e0f680b91cad2df62e48ae70b7a173c5a48ba70b9a26a42d28bc109ae252464a85cb179a263c48888d9166a357c3938f951a8e2f9441e83750e7a39746ff8c5716fe2b04588898101721eb45c28c651e8e2df475d85890b0a3ea460781c5172237c47b78d4d1d3e356c7888ea3124a36da5becba70ff62b9c2d28c950b92173c05c87ad1352252439e8911124a2df272bc0a506ea16941ef8e4709d216f424184351b7e3d0c58e841d1cae0c746e98ee6974f244446c8b3515ce357c39385a51f2a351c5f2883d06ea0f7c5a48e470e7a39742de8dff18ae2dfc2748483086a36fc2e48e39192a172c2e78ac1162226044a484c91cb617344c78bcd03da029410f8ba71646299c3fd8425038a337c5c98f471712204c4d480b9118a3d947ba88cd1e92246458085891be235345ba8e9f1d46356478889a116b631645e38b1f1bce260c74d892512552c062e48211168937c61ef8df116022c746404b898b1e2e247a18c2896931cf42de8dff15ce357c39385a5086a32541ba85cf122217142c78b491de630844a48edf16862e7405e87ad1c82249472e8c5716fe28ec3d68b8516b226a44628f651a7930862e28ae70b4a2d241ba858f1de632542e58c6f0e7a39742de8dff1abe1c9c62b8b7f1476204421a8b3511b224444c0883d1f2a397c7a387c31a8e26a47df8be519ea3da47b7894916862e742e6898f179a24946e889191e92233c78687fb1dd134f646c8b351cba315c5bf8a3b1a7a35046a38be50f5a2e14408881b0b9617345e6898f0b8a31bc4c08dd112323d244668c210ff63ba25a4cae70b8a2d2472d88110e7a16f46af87271cba37fc62b8b7f147631bc2e78b4b19ee32542e589111302031405c87ad18aa2e145228f6f129226a446289250ff634725a4cae70b4a10d45a44ae7886a2b9c71a85d1192a) (ReplayFast.packedGroup 4 0x1f5c7788b991e652ebe7438c471b453a1e05c85c0952717042dd85c31b460f8454985ca9c2f16ec5ec8da296f7368c2e88bd90b75368e2e785c7018a17027e3c5cf0b8636cc63085bb1f8e368c2e38b7b0b7e09ac70b8e87175e3dec14e83491e39385e7e38da316f6385c2e185bb0b8e0b540c88db318c217040f88bc302ae340c2e28d8f1efe3e7459d8a3f147a32426fbc5c50b7616fc13585c307c236cc6308df71dee2b6454e8da7157e2b141e28bdc978716ec2df826b09ba170c1f08bc3163a3e7c5628fc518162b6270bcb7b1b46171c2e58c478b7616fc13585c307c213746238bc31c2d2dee05c85c09b47368c2e04fc78b7617442418fc716f617027e3c5c70b4a3f1a6d9c5bb1b663be46af85d09d1b3a342dd4c478a8a102c6234db38b8236cc2e74ef99df23a1c6278af70b4a173c2dd8d490b923eec5ed4af78b76170c62785cb07c2173c54985c099d316ec2e583e10b9e2a4c2e04ad995b233a454e8af6989f173c6d985c09df316ec7298ef8986724947994ef99df2173a5e1c5bb053a2f0a5c3cb871865353e4928d4e96f703142e74c9182ca058c6484d439a8617325a0cb4116f53f264c08fc89d3724442e48e9b189e24dc49c8e1b1ade05ec7048fa695cf352457385bf0172173a573cae70906169478c85cf018a)) (q (ReplayFast.packedGroup 3 0x11b46cd8e8d07e20f147a78b191d0a3cbc4c08c329bef385c2dd8fc71b462dec7dd8ce917ea2a4c59a88c50b86171463787251bc6204469a85c10f862d045bf8f291a8236cc5268e3311b23c2c70681af124a25246a48e5309ba0b5421a89a9017224446fb87ad188e3d9477e8d291a9e041c064813b107a3d5c3fd8ddd1302244448c8b87125635547518e9b1f9133a66d18ce90b852a4e70b8fc7166a23142e185c518de1c946f188111a6a17043e18b4116fe3ca46a08db316f6293471988d91e1638346d185bb0b9a263c5498bcd124a3a1c2df87ad1a522ebc4c089a9129235247298e751a8624442d08f351eca) (q (ReplayFast.packedGroup 2 0x2f662dd8bd91b45385e6d18e171a92172270bc5cf1b4616ec70b8e538b4e394a70bce171f8e2cd446285c30b8a31bc3928de3102234d42e087c316822dfc7948d411b662dec5268e3311b23c2c7068da318c216ec549842319d237dc4c68e11129235247298e7505aa10d427489a9122216845cf8ae31eca) (ReplayFast.packedGroup 1 0x5c31f8e17042e78ae71c393f1e7e38da31a9217227e3c5cf1f8e16ec6d18bd90ba23eec6d98e170c3a394c5fa8c470b953f1e2e780b90b81))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x4000880a000000040000000000000000000044010000010080000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x4000880a000000040000000000000000000044010000010080000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000880a000000040000000000000000000044010000010080000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [43, 52, 76, 86, 90, 174, 205, 207, 215, 219, 234] 0x4000880a000000040000000000000000000044010000010080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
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
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
