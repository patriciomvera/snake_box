import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1da3a4728c5)) (.fork (leaf 0x19224444809) (leaf 0x11361f26a))) (.fork (.fork (leaf 0xd613c25843) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x17e2e45b897) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x146685508))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12789e)) (leaf 0x1da3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x16a2744a815) (leaf 0x13065927a))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0xc758723e)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1322240c809)) (.fork (leaf 0x17e2bc5382f) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12f82e)) (leaf 0x1f23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1d239c54869)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1398c2))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb6d66234)) (leaf 0x1f62f45d8b3))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0xeedd63aa)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x2023c4768d1)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xd5da4346)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0xc611c21803) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2d4598a3) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x108e0a264)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 91 [92, 95, 75] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 87 [83, 95, 23] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 1 7 (by decide))⟩,(up h 93 [94, 89, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 120 [118, 128, 104] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1de39c53867)) (.fork (leaf 0x19a2744688b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x1da3ac728e3)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1101a7) (leaf 0x14c691520))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xe7dc8250)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1b62744d893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xced96242)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1422741081d)) (.fork (leaf 0x1822c4578a9) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1e61cc31853) (leaf 0x102dfe3fa)) (leaf 0x1c23746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac6586b)) (.fork (leaf 0x1a22c448889) (leaf 0x128649276))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xbfd782ee)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x6604c)) (.fork (leaf 0x1da2c45688d) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12d8aa)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x14227448821) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xdcdb224a)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x1ba3544e895)) (.fork (leaf 0x1722d4598a5) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x104a07) (leaf 0x10de14266)) (leaf 0x1d6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 15 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 121] (by decide)),(prev h 23 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(prev h 4 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 12 6 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 90 [89, 92, 82] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(conC h 1 (by decide)),(inc h 26 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x15623c45883) (leaf 0x115623444))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x1ee39c6b8c7)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ee35c5b877)) (.fork (leaf 0x16e2bc538a3) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x128820)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1b22644b889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xcad8e240)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xde13c1780f)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0xffdf83ee)) (leaf 0x1be36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1f63b47586b)) (.fork (leaf 0x14224447889) (leaf 0x124e42274))) (.fork (.fork (leaf 0xb615429843) (leaf 0xbbd702de)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x87)) (.fork (leaf 0x1d62ec578ab) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x12c828)) (leaf 0x3d06c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd9dac248)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x9e12423843) (leaf 0x2023c440871)) (.fork (leaf 0x1e62d459893) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x10ae0e41a)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 7 5 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(prev h 22 6 (by decide))⟩,(up h 109 [111, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 25 7 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x19a2b44680d) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xb2d5e2ba)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1722c454889) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xf21a433849) (leaf 0xeb5cf252)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1de39c5786f)) (.fork (leaf 0x1422744d895) (leaf 0x140850))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xd259d338)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1622bc1882f)) (.fork (leaf 0x1622b454831) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x105e04262)) (leaf 0x1fa3746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f63ac5586b)) (.fork (leaf 0x1aa2644a893) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x640a813024043084)) (.fork (leaf 0x17e2c4578a7) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0xfadee25c)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x16a2a4528a3) (leaf 0x144681286))) (.fork (.fork (leaf 0x2bc3783f0600be1582701e) (leaf 0xdf5b736c)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0x17e2dc578a7)) (.fork (leaf 0x3d05e0b51642904a034) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x12622c41803) (leaf 0x110619430)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(prev h 0 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 119 [115, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 117 [125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(low h 47 [48, 43, 39, 63, 15, 111] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(low h 90 [89, 94, 82, 74, 122, 26] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 27 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x11e23445883) (leaf 0x114621440))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0x1f63cc5d8b3)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x148689288))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xe35bf24e)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x120810)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xba1340e80d)) (.fork (leaf 0x1de2fc5782f) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x10a16f) (leaf 0xfedf63ea)) (leaf 0x1be3746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1d239464869)) (.fork (leaf 0x11218f) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb8d6a236)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x20238460881)) (.fork (leaf 0x1d62b45588b) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0xf0dda256)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ee3cc59873)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xd7da8248)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xaa12422843) (leaf 0xf61cc2d853)) (.fork (leaf 0x1762d459893) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x109e0c416)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 22 4 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(bitC h 6 1 2 (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 2 4 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 42] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19a2b44888d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xb0d5a2b2)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63cc758db)) (.fork (leaf 0x1d22a453889) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xe95cb252)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1de3ac738af)) (.fork (leaf 0x1762744d81b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xd0d9a244)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xee19c1b827)) (.fork (leaf 0x1e22c457891) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x103e003fe)) (leaf 0x1fa3746d8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1d638c658ab)) (.fork (leaf 0x1a626c49883) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x11e80c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x79072)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0xf8dea25a)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16629451883) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x12681c)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0x1f636c5d89b)) (.fork (leaf 0x1ea2f45c8b5) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1021fc3d86f) (leaf 0x134838)) (leaf 0x1e6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 0 2 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 9 3 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 88 [87, 72, 120] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 23 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 56 (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(inc h 20 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(up h 90 [92, 94, 122] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 63 [64, 61, 55] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1de3a4738a7)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x11762726c))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ba36c6a8d3)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x16e2bc53827) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0xe65c5388)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x1722844c889) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x121892)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x4207c0e81b)) (.fork (leaf 0x1822c4578ad) (leaf 0x14e86c))) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x101dfc260)) (leaf 0x1b634c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3ac7186b)) (.fork (leaf 0x16224446889) (leaf 0x126645274))) (.fork (.fork (leaf 0xe615429843) (leaf 0xbdd742e6)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5702e)) (.fork (leaf 0x1d62ec558a3) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0xf4de2258)) (leaf 0x3d06e0d81aa34862094)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1c22844e899) (leaf 0x142854))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xdbdb024a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x18e19c27847) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1e62dc598a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x10ce12266)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(prev h 15 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 23 3 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 3 7 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 19 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 89 [91, 81, 121] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 26 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239c728a9)) (.fork (leaf 0x10f18d) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xb4d62234)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1762bc568ab) (leaf 0x1478de))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xed5d3254)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1161ef)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xd45a1246)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1021041e831) (leaf 0xba15426845)) (.fork (leaf 0x3603c0600b115c2a048030) (leaf 0x1518f2))) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x107607262)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16a2744c895) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x11f80e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x12620c09803)) (.fork (leaf 0x1de2c45788f) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0xfbdf03de)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x145683504))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe05b9370)) (leaf 0x19a32c6288d))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x1da3ac568ab)) (.fork (leaf 0x2f05c0b51642904a034) (leaf 0x2b5))) (.fork (.fork (leaf 0x18624c41803) (leaf 0x11161b434)) (leaf 0x1e63ac718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 1 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 88 [87, 84, 96, 72, 120, 24] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(prev h 21 5 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 26] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 27 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1da394628a5)) (.fork (leaf 0x19226444809) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x17e2dc53897) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ca2d452825) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe2dbe24e)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1ae2644b893) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc7d8830e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x19222424809)) (.fork (leaf 0x1de2fc5788f) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x2dc3b83f0700de1982702e) (leaf 0xfe5f525e)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1f23a4728c9)) (.fork (leaf 0x10d18f) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb7d68236)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x2023f470881)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x12b8a6)) (leaf 0x1aa34c62895)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x17a2744681d) (leaf 0x13be704de))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x124818)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xba16c2a853)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x10960b414)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 114 [118, 98, 82] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 91 [95, 83, 75] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 6 6 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(low h 55 [56, 51, 63, 39, 23, 119] (by decide)),(inc h 22 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 6 1 0 (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 2 2 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 128 [126, 112, 64] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x15a2744888d) (leaf 0x1378be))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1de3ac738e3)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x1622a453889) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x129822)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e23bc738af)) (.fork (leaf 0x1b62744d88b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x122814)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x7e0dc17827)) (.fork (leaf 0x1622bc54831) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x1035ff3fc)) (leaf 0x1c23746d89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1f63ac718cb)) (.fork (leaf 0x12e25449883) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xc0d7a2f2)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x6a054)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0xf7de825a)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1c22844e821) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xdd5b324a)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x17a2e45a8a5) (leaf 0x15687c))) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x10e615266)) (leaf 0x1d639471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 119 [120, 115, 87] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 88 [87, 84, 24] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(prev h 23 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 20 4 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 90 [92, 94, 82] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(inc h 26 7 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1ee3bc748e7)) (.fork (leaf 0x15626c45883) (leaf 0x1368bc))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1f63ac6d8cb)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x2023e4748b9)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0xe5dc4250)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1722644a889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xcbd9031e)) (leaf 0x1161bf))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x13a2540e815)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x130830)) (leaf 0x1b634c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1a224447889) (leaf 0x125643484))) (.fork (.fork (leaf 0xb615429813) (leaf 0xbcd722e2)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x4f01e)) (.fork (leaf 0x1d62bc5588b) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xf3de0258)) (leaf 0x3706c0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x12589a)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x2023f44087d)) (.fork (leaf 0x1762dc59893) (leaf 0x1548f8))) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x1338b6)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 30 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 109 [105, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 3 5 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 19 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x11a804)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x110a1f)) (.fork (leaf 0x1d22e454889) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12a8a4)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1101ef)) (.fork (leaf 0x1ba2844e89b) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0x123816)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1722dc1c837)) (.fork (leaf 0x1e22c456891) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x106605262)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x12d653278))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xc4581300)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x2602c0380400620b014010) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1de2fc588af) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0xfb5ef3dc)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3945a875)) (.fork (leaf 0x16a2b4528a3) (leaf 0x144e82502))) (.fork (.fork (leaf 0x10aa13) (leaf 0xdfdb836e)) (leaf 0x10f1cb))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x3d05e0b816a2c84a034) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x18622c41803) (leaf 0x110e1a432)) (leaf 0x1e639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(bitC h 54 1 1 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(low h 24 [22, 20, 32, 8, 56, 88] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(low h 90 [89, 92, 94, 74, 122, 26] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 27 5 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x19623445883) (leaf 0x114e22442))) (.fork (.fork (leaf 0xa21342280d) (leaf 0x1da394668c5)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe3dc037e)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1422644b889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc9d8c240)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021c436831) (leaf 0xff5f73ec)) (leaf 0x1f63746d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1de3b4758ab)) (.fork (leaf 0x11518f) (leaf 0x13a844))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb9d6c236)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x85)) (.fork (leaf 0x1d62bc558a3) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0xf1ddc256)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x13de74282))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd8daa248)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xee1cc33863)) (.fork (leaf 0x1762d459833) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x10a60d418)) (leaf 0x1141df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 56 [54, 64, 24] (by decide)),(prev h 22 5 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 117 [118, 119, 85] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 2 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 18 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 11 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(prev h 25 6 (by decide))⟩,(bitC h 46 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x15a2744680d) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0xb1d5c2b6)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x1722a452889) (leaf 0x1468dc))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xea5cd252)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0xd1d9c244)) (leaf 0x1c632c61883))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xde1ac1782b)) (.fork (leaf 0x1822c4568a9) (leaf 0x150870))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x1318b2)) (leaf 0x1fa3746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d638c5586b)) (.fork (leaf 0x13a2644a893) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb215422815) (leaf 0xc2d7e23c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x610a212422843084)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12e82c)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1c62cc51883) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdedb624c)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x1da394568a5)) (.fork (leaf 0x1ea2e45a8a5) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x10fe18268)) (leaf 0x1d639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(prev h 0 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 9 5 (by decide))⟩,(up h 97 [101, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 90 [92, 82, 122] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(inc h 27 3 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1de39c71867)) (.fork (leaf 0x19a2444688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1ee3cc6b8d3)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1fa3ec758db)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xe6dc638a)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1da3946686d)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xcdd94242)) (leaf 0x2023045e8b9))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1e22c4578ad) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x1025fd3f8)) (leaf 0x1b632c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63bc7586b)) (.fork (leaf 0x16228448889) (leaf 0x13b846))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11d88a)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x5b036)) (.fork (leaf 0x1d62ec5582b) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0xf5de4258)) (leaf 0x1be3646b897)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1822844e891) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xdc5b124a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x107147) (leaf 0x1da3345688d)) (.fork (leaf 0x1e62ec598a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x10d613266)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 115 [113, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(prev h 15 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 88 [87, 86, 120] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(prev h 23 4 (by decide))⟩,(up h 109 [101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 19 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(inc h 26 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1e23a4738c9)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xb5d64234)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x2023fc778bf)) (.fork (leaf 0x1d62bc568ab) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xee5d5254)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x2023c4778d1)) (.fork (leaf 0x1ba2744d81d) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xd55a3246)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xa213c2684b)) (.fork (leaf 0x10e1b1) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x132834)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x1aa2d44c895) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0xc658523e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x720dc19827) (leaf 0x18620c21803)) (.fork (leaf 0x15e2ac4782f) (leaf 0x14c868))) (.fork (.fork (leaf 0xde19c2782f) (leaf 0xfcdf225c)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe0dba372)) (leaf 0x19a32c4684d))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x1de3ac578ab)) (.fork (leaf 0x17e2e45b8b3) (leaf 0x2b9))) (.fork (.fork (leaf 0x13224444809) (leaf 0x111e1c436)) (leaf 0x1ea394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 78 [77, 110, 14] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(bitC h 23 1 0 (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 19] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 21 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 13 7 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,⟨(up h 91 [92, 89, 95] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(prev h 27 7 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ea3a4728c5)) (.fork (leaf 0x15226444809) (leaf 0x113e2026a))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x17e2e45b837) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1ca2b452825) (leaf 0x144858))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xe25bd24e)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc758730c)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x15222414809)) (.fork (leaf 0x15e29c4782f) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1de1bc2782f) (leaf 0x12f8ae)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e23a4728a9)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x11b806)) (leaf 0x1f62f45d89b))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x2023fc60881)) (.fork (leaf 0x1762b45588b) (leaf 0x148860))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x12b826)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x2023c4748b1)) (.fork (leaf 0x13a2544681d) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xd65a5348)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xf61ac2d84b)) (.fork (leaf 0x16e2d459893) (leaf 0x152874))) (.fork (.fork (leaf 0x1ee1dc39867) (leaf 0x10960b264)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 91 [92, 95, 27] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 6 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 87 [83, 71, 23] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 116 [114, 120, 84] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 59 [57, 51, 123] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ee39c53867)) (.fork (leaf 0x19a2b44688b) (leaf 0x13783e))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1ea3cc728e3)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1fe3ec758db)) (.fork (leaf 0x1111a7) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xe7dc838e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1762744d88b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xf61742d81b) (leaf 0xcf597242)) (leaf 0x2023045c8b1))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x15a29416825)) (.fork (leaf 0x1e22c4578a9) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x1035ff260)) (leaf 0x1c23746d8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1de3ac5586b)) (.fork (leaf 0x340580a012223846010) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xb215429845) (leaf 0xc05792f0)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x6704e)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0xf75e725a)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1822844e821) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0xdcdb2362)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x1ea3545a895)) (.fork (leaf 0x1ea2e45a8b3) (leaf 0x185703604))) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x10de14426)) (leaf 0x1d6394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 15 7 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 88 [87, 84, 120] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 23 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 4 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 20 3 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 90 [89, 92, 122] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(prev h 26 6 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x19623c45883) (leaf 0x13683c))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1da3ac668cb)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x112a23)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x1288a0)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1422644a889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xcb58f240)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xba1540e815)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x168eca592))) (.fork (.fork (leaf 0xf61dc39833) (leaf 0x1005f93f0)) (leaf 0x1f637c6d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1da3ac658ab)) (.fork (leaf 0x16224447889) (leaf 0x125643274))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xbc5712e0)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x4e01c)) (.fork (leaf 0x1762bc5582b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x12c8a8)) (leaf 0x3d06e0d81aa3484a054)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x13ee76282))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12581a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x2023e440879)) (.fork (leaf 0x1762dc598a3) (leaf 0x154878))) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x133836)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 57 [59, 61, 25] (by decide)),(prev h 22 7 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 117 [118, 101, 85] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1e23a4738e5)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1388c0))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xb355f2bc)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x10ea1b)) (.fork (leaf 0x1d22c454889) (leaf 0x15069928c))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12a824)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x1422744d88d) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xd2d9e33a)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xee1cc1b833)) (.fork (leaf 0x1822c456891) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21d439855) (leaf 0x105e04406)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d632c5586b)) (.fork (leaf 0x16a2744a893) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xea1742a845) (leaf 0xc3d802fe)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1622bc5382f) (leaf 0x1616bb574))) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0xfb5ef25c)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x144e82286))) (.fork (.fork (leaf 0x10915f) (leaf 0xdfdb824c)) (leaf 0x394368670cc1963084504a))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1de39c578a7)) (.fork (leaf 0x3d05c0b51642904a034) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x14622c41803) (leaf 0x110e1a268)) (leaf 0x1e639c718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(prev h 0 7 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 24 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 87 [88, 83, 23] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(inc h 13 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,⟨(low h 90 [89, 92, 82, 74, 122, 26] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 27 5 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13623445883) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xba14426845) (leaf 0x1ba354668c5)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x16e2bc548a7) (leaf 0x148689510))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xe3dc024e)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x120890)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xda1341680d)) (.fork (leaf 0x1de2bc4782f) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1021c437851) (leaf 0xff5f725e)) (leaf 0x1ba36c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1d239454869)) (.fork (leaf 0x11318f) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb956b236)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x5)) (.fork (leaf 0x1762bc558a3) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0xf15db256)) (leaf 0x1b235462895)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1e638c59873)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x13d673282))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd85a9248)) (leaf 0x1ce35c63847))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x20238440861)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x153876))) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x10a60d264)) (leaf 0x3bc3f8700df1b43384f05e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 14 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 22 5 (by decide))⟩,(up h 109 [110, 101, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 2 5 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 25 6 (by decide))⟩,(low h 111 [112, 109, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xb155b2b4)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63cc758bb)) (.fork (leaf 0x1622a452889) (leaf 0x14685c))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe9dcc252)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e81b) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b62ec4d893) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x1b617c2d81b) (leaf 0xd159b244)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x620bc1682b)) (.fork (leaf 0x1622bc48831) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x131832)) (leaf 0x1ba36c6a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1d638c6586b)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13c848))) (.fork (.fork (leaf 0xea1642a845) (leaf 0x11e88c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2102202402803004)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x14b866))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xf95eb25a)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1c629c51883) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12689c)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1722d452895) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1021fc3b86f) (leaf 0x1348b8)) (leaf 0x1e63ac738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 0 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 46] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 13, 109] (by decide)),(inc h 9 4 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 88 [87, 72, 24] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 20 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 90 [92, 82, 74] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1de3a473867)) (.fork (leaf 0x13a2444688b) (leaf 0x11762744c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1be36c6b8d3)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1ce2bc53827) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xe6dc6250)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1da394668ad)) (.fork (leaf 0x1b22844c889) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xcd593242)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xba16c0e81b)) (.fork (leaf 0x1622bc56891) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x1025fd260)) (leaf 0x1f636c6585b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1f63bc758cb)) (.fork (leaf 0x1a224446889) (leaf 0x126e46274))) (.fork (.fork (leaf 0xe615429813) (leaf 0x11d80a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x5a034)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14a864))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xf55e3258)) (leaf 0x1ee37c6c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1f23d4798e5)) (.fork (leaf 0x1422744c821) (leaf 0x1428d4))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xdbdb035e)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1e62dc59893) (leaf 0x15587a))) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x10ce12422)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 115 [116, 119, 51] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [13, 14, 45, 46] (by decide))⟩,⟨(up h 88 [87, 86, 72] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 23 4 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 19 6 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 26 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1d239c72869)) (.fork (leaf 0x15e2444788b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xb5563234)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x15e2b45588b) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xeddd4254)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x2023c4778ed)) (.fork (leaf 0x13a26c4681d) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd4da2246)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xde19c27847)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x10760740c)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xea15422815) (leaf 0x11f88e)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14620c11803)) (.fork (leaf 0x1de2c45782f) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0xfc5f13e0)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1f23dc738d7)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145e84286))) (.fork (.fork (leaf 0x10218428821) (leaf 0xe0dba24c)) (leaf 0x1ba3346584d))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x17e2ec578ab)) (.fork (leaf 0x3d05e0b816a2c852094) (leaf 0x2b7))) (.fork (.fork (leaf 0x18628c41803) (leaf 0x111e1c268)) (leaf 0x1e63ac71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 120 [119, 118, 128] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(prev h 21 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 48 [40, 64, 16] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 74, 122] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(inc h 27 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1922a444809) (leaf 0x11462126a))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0x17e2ec5b8b3)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16e2a4538a3) (leaf 0x147e88288))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe2dbe37a)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x13e84c))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xc8589310)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x7a0b40e80d)) (.fork (leaf 0x17e2bc4782f) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x108a0f) (leaf 0xfedf625e)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1f23a4728a9)) (.fork (leaf 0x11018f) (leaf 0x12263d272))) (.fork (.fork (leaf 0xe214427849) (leaf 0xb8569236)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x2023c460881)) (.fork (leaf 0x1762b45582b) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0xf05d9256)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1f63d479873)) (.fork (leaf 0x1ba2744681d) (leaf 0x141852))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x124898)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x9a12422843) (leaf 0xea1cc2a853)) (.fork (leaf 0x1762d4598a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x109e0c264)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 14 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 6 7 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(inc h 22 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 2 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 36, 38] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x19a2744888d) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1ee3cc738e3)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1722a453889) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x1298a2)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x122894)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xde19c17827)) (.fork (leaf 0x1822c457891) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x103e00260)) (leaf 0x1ba36c6a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f63ac7186b)) (.fork (leaf 0x13625449883) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xc157b2f4)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x73066)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x10316d) (leaf 0xf85e925a)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x14e29451883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xdd5b3364)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2e45a895) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x10e615428)) (leaf 0x1e6394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 88 [87, 96, 72] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 23 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 4 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(filled h 50 (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(bitC h 53 0 1 (by decide)),(inc h 20 5 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 90 [92, 94, 74] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 26 7 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1de3a4738c7)) (.fork (leaf 0x19626c45883) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x1b235c6a8d3)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x2023e46c8b9)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xe65c5250)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1b22644a889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x121812)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1622bc568a9) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x1308b0)) (leaf 0x1f636c6985b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1da3ac5586b)) (.fork (leaf 0x14224446889) (leaf 0x125e44274))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xbd5732e4)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5602c)) (.fork (leaf 0x1d62bc5582b) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xf45e1258)) (leaf 0x3d06e0d81aa34862054)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1822844e899) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xdb5af24a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x18e13c23843) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x10c611266)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 115 [116, 119, 99] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 124 [128, 108, 92] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 88 [87, 86, 84] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 117 [118, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 3 6 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 19 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 26 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1d239c728c9)) (.fork (leaf 0x10e18d) (leaf 0x11e635270))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xb4561234)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023f46e8bd)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x14785e))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xecdd2254)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x114a27)) (.fork (leaf 0x13a26c4a88d) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x123896)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x20230440841)) (.fork (leaf 0x1622b448831) (leaf 0x151872))) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x106e06262)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x1aa2d44a893) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xc4d82302)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x104131) (leaf 0x11620c05803)) (.fork (leaf 0x17e2c45782f) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xfbdf025c)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x145683286))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xe05b924c)) (leaf 0x1ba334658c5))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0x1622bc568ab)) (.fork (leaf 0x3d05e0b816a2c852034) (leaf 0x2b3))) (.fork (.fork (leaf 0x14624c41803) (leaf 0x11161b268)) (leaf 0x1e63ac718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 1 2 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(bitC h 23 0 1 (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(low h 90 [89, 92, 94, 82, 122, 26] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 27 6 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x13623c45883) (leaf 0x11562326a))) (.fork (.fork (leaf 0x19a14426845) (leaf 0x1ea3946a8c5)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xe45c124e)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1722644b889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xca58d240)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0xffdf825e)) (leaf 0x1ba36c4d85b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f63b4758cb)) (.fork (leaf 0x12223c46889) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xba56d236)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x7)) (.fork (leaf 0x1762bc5588b) (leaf 0x149862))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0xf25dd256)) (leaf 0x3d06e0d51a43104a054)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13de744e6))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd95ab248)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xf61cc35863)) (.fork (leaf 0x1e62d4598a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x10ae0e264)) (leaf 0x116a2b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 14 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 22 6 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 18 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 11 6 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 25 7 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19a2744680d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xb255d2b8)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x1d22a452889) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0xeadce252)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xf616c2581b) (leaf 0xd1d9c336)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1622b41882d)) (.fork (leaf 0x1e22c4568a9) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x105603262)) (leaf 0x1ba36c6689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1f63ac6586b)) (.fork (leaf 0x16a2644a893) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1aa1642a845) (leaf 0xc357f23c)) (leaf 0x17a2ec5a83d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x2402803004003004)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x160eba296))) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x12e8ac)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x143856))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xdf5b724c)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x3d05e0b816a2904a034) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x110619268)) (leaf 0x1d639c718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(prev h 0 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 13] (by decide)),(prev h 9 5 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 88 [86, 84, 120] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 106] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(low h 90 [92, 94, 82, 74, 122, 26] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 27 4 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1de39c63867)) (.fork (leaf 0x15a2744688b) (leaf 0x11862926c))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1d239c728e3)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x14c69128a))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0xe75c738c)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1da3945686d)) (.fork (leaf 0x1762744d893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xce595242)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xbe16c0f81b)) (.fork (leaf 0x1622bc56831) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe618c29833) (leaf 0x102dfe260)) (leaf 0x3e86f0dc1b63486509a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac658ab)) (.fork (leaf 0x1a228448889) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xbf57723a)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x5d03a)) (.fork (leaf 0x1622b45288d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x12d82a)) (leaf 0x1ee37c6b8c7)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1c22844e891) (leaf 0x14167b284))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xdc5b1360)) (leaf 0x1d236464889))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0x17a2d44e895)) (.fork (leaf 0x1e62ec59893) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x10d613424)) (leaf 0x1e63ac728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 15, 45, 47] (by decide))⟩,⟨(up h 88 [87, 86, 24] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 23 5 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(prev h 26 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1f23a4738c9)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x139842))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xb6565234)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1762b4558a3) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xee5d53a8)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x2023c4778b1)) (.fork (leaf 0x1422744a88d) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xd5da4246)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xc611421803) (leaf 0xba16c2684b)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x1328b4)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2d44e895) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0xc6d8623e)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x12222408809)) (.fork (leaf 0x1de2fc578a7) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0xfcdf23e2)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x146685286))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x12781e)) (leaf 0x1da3346288d))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x17e2e45b8a7) (leaf 0x2bb))) (.fork (.fork (leaf 0x15224444809) (leaf 0x13583a)) (leaf 0x1ca38c628a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 1 6 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 49, 1] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(prev h 21 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 91 [92, 95, 83] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c121d0c9570856224c2b2407580ea120c4b2439792b2042c1ba826c871f042c18e438d8b5a16cc1b0438b8ece28443b2438982aa25621c2c7f30fea08421bbc4cf12a50dc617e836f87820e9a1b6c7c70f9225d21b5c3c5122225721b0c76d06c10da63d487a112e90d8e12e825f041d079e0f3875306c31dc410a435f89a6254a1aec95d078201f40c5435b92b216544f9858e86af0f041e1861286a7120c23f895301820d3e06b80d904250d3639187270421079e4b2874f03ce1d4a1a4c3b70be1096612d8259041d0d1e6fa8e04852f0a5c6254345852e31221a1c297188d0d0614b8c44867f0a5c621423b84762d7219ec23b16b50cee11d8b58862308ec5ab430f84762d52087c10f169d0c0e0878b4c85f7043c5a542f9821e2d2217bc10f168d04460888b3085eb044459742f382222cb2178c11116550bbe0888b2885cb002c59042df84e22b3a16ec27115990b6e1388aca85ab09c456442d384a22ab2133c26715390b461338a9a84d709ac547427984d62a32120ca7f04f2090453842cb84f229b2164c951087d0b1e4a6843483b7253c0ed4081929e0202156c59709f615aa155c6bb106e1b82034c069041d0a8e10c84770e5e11aa14ec0cd12a90a6662e86cb18bd0a5e61f800118810a4e30d861d0c3e188410a828d8e2e1c6c4ba427f8f1a0b6415e426d82a22562131c8a912b201444b142558fee1fe41084243954a2a9c11fc48112b50446592821b164d043e5a18b45021b043428c851b12ba04444b3410d92b20434087895d0a3a259a11ecb3313462cd211dcb51043e2d4a11cc4a912bd031e5898b1115d22684575400b80162c04587400b84fe031c1388ad104de2b0c1368ab304ce2a8c11e823b047e090c12a82390016380c7008a328017002c52042398472293a12ac25514b1090e1218a66847f08fc53b423b84762a1a11ec2631529031e138826f04a2099c1358ae515ce2b4c56a8acf157e2b0455a8aaf153a2a3c0638241047a29bc5388a6b14be047c52e40c794fe29e4063895484ff09c4137825115f62bf45748aeb04f62b845678ac1155a2a944ca8aa684f72bac5748ad3133a2b5213cc27914b6085c52e4279847a297a138cac5043a2b1a137c25104da2ac2128c26f04e20944120823d15022a0c53d8a6f14e229ac52f811d14b909c61358a9084df099c54f426d84da09ac1318a9284db099c550426b9512000c5454267952e086454c426384760944542423b847e08ec53a423f848608fc532424384aa090c52b425584aa098c7008dff1461098e0058a3e84ab08e4526425184760904539423b847e08ec531423f848608fc52a4243848609446ff8dfd145d09460058a3c848708e45254241847608f4530423b847e08ec529423f847e09046fe8dfb145909060058a3a847f08e4524423d8476294411e823f1bf237dc514423f801628da11ec239148908ee11d823d1bf637e4515423d801628e211dca470473253c521400b929628d2004c00913ae002a114c00913aa002a113c00913a6002a112c00913a2002a111c0091396002a003c009136e002a002c005130a001a10fc0051306001a10ec0051302001a001c00512fe001a000c00112fa000a10dc00112f6000a10cc00112f2000a10bc00112ee000a10ac951129a25c2109c94f129625ba108c94d12a225b2107c94b129e25aa106c00b128e0022105c00b128600220fec93d001507ee49b800a83f3230400541f7917e002a0fac8bd001507ce45d800a83e31f4400541ef8dbe001a0f6c6dd000d07ae36d800683d31b6400341e78dae001a0f2c6d5000d078e369800683c31b4400341df8d9e001a0ebc6ab0005073e350800a839b1a7400541cb8d36002a0e3c6990015070e29a8006838314cc00341bf8a5e001a0dec52d000d06ee2958006837314a400341b38a4e001a0d6c4eb000506ae2738002834f126c00341a38932001a0cfc497000d066e24a80068333124c0034197891e001a0cac48d000d064e2348002831f119c001418788c2001a0b7c45f000d053e22e8006829b116c003414b88b2001a0a4c457000d050e22a80068283114c003413f88a2001a09ec44f000d04ee20b80028273105400141378822000a099c40f0005047e2058002823b1024001411b800e101c0024119800e10140024117800e100c0024115800e10040024113800e0ffc00240fb800e0ff400240f980060fec00040f380060fe400040f180060fdc00040ef80060fd400040ed80060fcc00040eb80060fc400040e987c60022072c3cb0011030e1c6800881670bec00440ab85f2002204ac1eb0009024e0f4800481230794002408f83c20012046c1df0009022e0e18000811306f40004087823e0012042c117000901e608a800480db03cc000406981e20002033c0ef00010196076800080c703ac0004061811e001202ec0890009016e043800480b30214002405780d2000202ac067000101060328000807f018c000403b80c2000201cc05d000900de02d800480670164002403180ae0012015c055000900a60158000804f00a40004025804e0002011c025000100860028023000d007e0028021000d0076002801f000d006e002801d000d0066002801b000d005e0028019000d005600080170005004e00080150005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x258a2dec8d512d1002600489408b7723344b445b98cba257a2dac5f112b516ce46989688b5b233c4b440cb81962552064c0c912a90ea61d489688b4f086423544318cbe257a1f7c65912bd0cc632a895e865700241f742f386560cc44b942db913607ec404403d807a2584218895684d70bcc16d8b1b163a2c4c58880c70b4e0b6c58d80c7163a2c045828aef04d62b4c11c8ad48b4f254c06f8aff160a2bbc1358ad301462b5216dcb0105b5105e68184171a0916764af865713f6196a100c2010412083a2ccc0a7014a083a2cac9530cd611fc1bb459185b21e9c15d458d92b204b4082826c8af3256407f815f02b515c65ca859f172d033e06789548acf22a42b1c87d142621d2275c4eb14f90b6e16d8b0889c7138c6e4456189c6371a121c2431551131e2638ab88abf259435f87bd0e9d157638389608aab256c30f85f48a83368c6d2854106fe259a2a3c96505b2258435f87568a83368c4558da48a772fa43118bea8a6b256c30e84fb0bf114ce68187731a0914c65f4862917d514be2d58173042a14b600282128a5730940db8c228a532fdc5fc8be917d62f744da8bd48a4f18344ae4525856e266c16040b792a602e44cc80b68a4719a432b452182160c920acc15912b1147e0db868712b225541be805104d91476084810712ba1a1c4ac451b91be23744ba45198ede1dac4ba45038e4a1ca41b7c36f12d10b8e16282e3058113b61bc812506a9115e37584230e0910662a08549042106de4af8955036e1a344ac432185ce2552172c9590a2e115a16ec961029205bc38142d385221dcc4b242338466258a13dc5590ab60842138c32112cd09be10b841884a315542a68210847b256c2fc89ef0be908ee27c85f082232574287861d0c21043e397872b0421031644587e5092102a6658824f1965002e11e84ed0476043c1338b4102220b74169800b04a209bc1388b21164609ec0628ad515a62c4c5888aa5154e02a42588952818b2ab456082e515a62c4455a80c512a90b965678abd159a2b8c57b8b0116150b4e1698add05ca031c57942dd85ca031c16e8af7161a002c59144ed89b22daa11ecb7f16fa13b45b6823d16dd13b61338b3d06060cf417ac4d916d1099e17a84ed05b62c3413382dd15f113b658f82db16022c2216dc26715ea2bcc13d826b84822b62133c24105a62b7a120c2db09da140c133826b09d60902281c243155513b62638aba89d7255453c805314f5001e6188007186513a6635800518d9139e4b18c79040e31ea175c9551a6e0bac69c44e592c2366c44e8d9889c737140fd8dc289bf37941148de685bf37b40048dee85bb0b4c57182df098e09bc55f42d385ba137c12182d289bf131c55e4243954a256c553824300ea254a26ccb5f12be15745b0429992c6317c62e829903b2259a0c5c18b12b9135e4ad88e309a714042f844d18202057c0ac44cf92b2058c0228388898f2ad403f8ab689832c44589815589c2136c10a415192b2054403c8154897f25a447185c511a912e635e8756895f1ee43d98974893711e42fd44998bee256a24bc88b10f50cbe6be832f1afd12563a68964892717bc4ad449190ee27f443f43ad875a25a2247c047079112364b489030fd62332245c7e10fc60842241c56712ad12062a3895e83f723d44ad41f189a2254a0e7c1f1039e07ec4ba446f861a0c2c107446d8e2a1c7c10a446992ca1d4c507875488cf1d3c4b2446589ba137c4ba4461907220d44198837042a135c26c897488bf35f441d8d7e88bb1e0c3c3821488b7259410a847106c21d5222cc88b0dca21da22bc58d12b1115619389a70641014e029896288a7138c272897488a311d4265444f8b6a16cc4ba444992b2258c204837907ee08b40a8808f00f2084a223c903120e259c1cb895c888b1b8c10844438c5618944ba44418ce2195a20bc77b0eee0852018c6e50fee21da013c9a502ad009611a88cc804700c40118025004e105c068443f8fde1fb410844378dca1c12118c23112c510d65cd8bb088671ae410a40d181a2255220dc75712c9105e4aa82e712c51056364821088271444306441192b2056c4d38388881f13dc277440d9b5a08946d7440b8ce2257a069c0d312a9101610a86b90ead03364aa899701990fe64688a0911ad088e15d89c5056d01fe03f89548107335467540819a86088c6a240339b9e1012013c0250046009c01883f9053a00cc00d8017002200344aa807f132e020c040438785fa0e9a0eec9c7075d076e30b895c8107076c041838703b910264b183790461101e39b873f056d0fce1f98dd8880b0fcc6eb4403906a20cc4ba44019056259a1ffc9570ce215140ddc9570ace06ec2b243fd89fa08521fdc5c709dd0fe64aa82e712c50fde4ac837907110fd62cc859d12e90fce6e982271ba90fc62ef85dd042108d639e823487db1964504865e87d7176c2ec821087d312842654193832608421e8c7af07a10f9e29e8880846b1cec108415b82b625620d1c1a3037a08520edc2350792076c1f2c6cb12cd0f8e3e287af05750f664ab856513ee158a1eac8f9120225d21e8c7bb0f8a259412982b8879f069c0f78214879b1afc47088088797257c49585450cb9079e0f389648793258c11a89bb046108d611a8962878b0b9c4b1407f80fe122c4ae43a192ae19c42a283a087870eac4b443b78d66) (ReplayFast.packedGroup 6 0x11f4300471582de0534306419b8b6a066c24c470f8dbe1bd22afc96511e6157a04fc09f0142083a386c09f01421b5a2a5c2110a9609ba385c4ff1096201a384c50f0c2907e60fa81f910f11c1e442887e8e0b19a429c86608a9f1084137454b8a9e152c10847038252083a380c95308c21b7c21283ae8a7f150c29f82108dff108c13743098ff625a418487f112cd1b464b2847711e61b4237ec8f30d7e202a37dc53f081d1b464b286bf0da11bd6408880f0d7613fc10a41e9901e07a440445f389fe17ca379c7d90fb60842376c6b50c6d1b8633485450cc11b7e41b883904291b7611f8952804f256401383888db700bc050812300591b660bd8179041d1b5e1838305041d1b560af81630425115622a89668da725a447087df0b590b8617087bd12c91b464b287a708cd1b3e4af85390cd216e2366c95f0a9e12b419846758e2a2582060c9530182264c05d465b99be33e232cccdf19e5195e65b8ccc8cab323465044e7991a329a19fc33f09cd19065f78c028a8f2fbc604452f89b22f62295cbc317b1148e5e18bde861f0c3c5d842ef85de2e32282cb73171913ae1778b8689d32dcc5c342f985a2196c67a42d185a2196467042d18532195c6674299800e14ac65c4007800e13a4651400785320b4417c800718a90a6614c8c8e85a313ac1688655183513ae272864118091396271854717e1138e26c850517b5136626c84eb1789136618784e517650c3e17b84d917390bde177830f17110bbe17b82ef16e9137e4af81250262148c4ab44c78b4a05c429743fb8a961f6c10d851309f20fea226c7cf0899112e45b844a87c324d445a417787c205da120c2410ce909e61208b0504f2137c58c42f784820bdc2638b06881b1034271465d8cba138a365cd7b1b151b0e6bc8d8a8d5f35ec6c446ad9af23622355cd591ad11aa66ac8d668d4f349c1a046a59a02345a351ccff1a2d1a866808d148d3f33fc68a469d99aa33b234dccad19851a666578cc48d2f0cec64c4297981e0a5a34acc11052d1a465f38bfa8d1f2f945fd468d97ce2ff2340cbb9179d002e0058ba88cf3002c5d34675960a0bda120c67504822b6a33acad715e10b7e6ee82de867b376c16f43039bba378217acddb1bc1099e1338b908597099c5c7400b84ce002c5c9426b85962dda133c67505ea0cf4181826b04ce2cfa33ac2cb16f5197e1658b7885bf377c16f43f39ba20fca271cdbf09c515866dd8560881b365c206465d9b2a10321a2cd9306890d0e6c88344868334d41a142eb9a660d02040cd3101020bac69e40818102352232dccdd0cb3332c32bccb50a57327c274c29919150cee62d833a8623316418842fb98ae0bea273cc5305f10a6600384e709d2314414c8c6089d313a463744e789ce31f214bcc21052d0bc660f82f085ab307416a433f98320b42003c655067e001c60b852b184d001e0038c348cab3004320cbed0a8f2f5c282cbc109d72ebc272cb9909b32e14187c2ef16e10bde58b827885df137c26c830f05ee2cdc58a82ee89b313645b144df9606131e56b8aec848729ac121434794d2090a16fc34705be137c6f542df85be37ca1a3c347098e137c6f444c785be37c2206c40d1b5613946d0440d881a36d21a2c3451b5213946cf4345881a36ca1a1c34305d635021a1c0811a990d061a082eb1a7d0d060408d4a86770cec1a0829918d10d062748c768677139c642431186220cec14c8c66867713a463a431189ce320a17dc2fb06220a64632431189d231ca17dc4e719010be617c82fb0532318a17dc4e918e10be62738c7e852f0a5c17c852b185d0be60038c3c85e30d14178852b18590bc60038c3a85ab0d0c16a852b18550b560038c3885a30d04168852b18510b460038c3685970b2c19d826b16760bea165c4d916cd09e613c831105f20bc459c427989b22d92121c2d5098e090c1688279059613aa238c50512b510b6216803d12a511ae37386ed078a0ada07ac21b025a041407a4465859e151a04bc21908e211aa035c219012e01f4035440f8436103a230c833106a1194230463f809a258a228c953093e1142156c2ad12ad13360db869085570014155437186e225a2151c4ab0b920a8a1d7c953099a27841af43ab92d20ebc4e483aa819b033406843ed87da257a2c7c58f12b118f61d78968874f0e9c4b443b1876225a218ec31d12cd185630a895c8c2318444ae45f58bea256a2f9c5f312b5184e309895c8c1f183c4ae45938b2625622b6c56d12ad0a0e14189648c6f00043574225844a2312318c82712cd18b641789668c5720a44b34629844e2462312c0050dc1186641289668c2f20b44b340bd817a254a265c4cb12a5132626489528c1b13344a9460b8cb6257a304c65712bd127610e849c8c031d544b245f98ea225920e2c001038917de3a9896488c7000c23145f18e1a25822f7c70b12c117ae10d80f4850b0a144b2428985122592143c28712c914de10f85368bcb086403540c18182254a05cc0b912a502ee05d8952817f02fc4a9402d842e00b20abc15712b10c7e18f8966864f0c9c4b34325864a259a191c32312cd054e0a9895880bf000c02f44ef843613ba0c6c18d12b906460c8895c845f08bc4b145698ad2255a2b5c56b12ad178638189608acb15944ab45db8e0a2582114c229127117663848960846f08dc4b1422d845a))) (q (ReplayFast.packedGroup 6 0x25e61a68772840f081c4b1497792ba2f4c29d897197ba2fca462c957085623124b7cd8506851346268895892db016c36a453592b619dc29a496b914622b428c47398e6a1ce410846338e7212242d3451d8a3a147a298cbe917d614c4319897485e7036c06e82f3069d14a65fc852917a62f724a7c6df0c2d0cd619a897287cb2fa431c8bea83b307641f2494d9a2236144a5cd231aea0bac4a4c8f71ac5251e1bc826c912f19b444b8228928b212c36f896712870424138483b88f6085219bc3371076259a4a0c4ad0956084249fc0c91332032a49ec95f095a24c249dc5d71273241c46c46c18d82258249bc9650512264c142493181de03ac498895e926b0144204444992ce18b44f9862a80732564224896312b201241bc823100720fda023c04701991b76335847f099501d603a86dc9267212c00182128d9b1b344af49318cd214fc30449238b96239446c491d8d9218da48cc8e311b106364ae8191132e063248bc95902ae26340ac444980a21122376c6e30dd924564af85cb0cd21672489c88b106119be337895e83af075c4ad4901836209b2366c6870d9920b63eb890311b11ffe3eb87fe8cdf1a1c36744d792a619a43378957006a02ea0ebc5cb09ad016e14e805b0191064e09d81d703251ffe481823511b105ce2f8874302e507ae4b086bf111617c43a6817383d608520b8cb95172e05c40b982128f87036c06e89728f6f255c280888d0ac907660ec89628f132564080815f02ad01e64b3831d064e01e43c4478b87ba16e2254c09b12a608e4218409d886212a404e89528a831edc3e1897489d7259441685f8868f0d1c6bb86cb11961e2a187c5411702254c3ff8aeb09d6256421a8855061d09ae2a08b8312b2255c5b7832504d62e2c5cf47c1868e1e2a353c7c10d4d02063e080808cbf150432f433f8f960cfa17dc7cb05f50c463e583108d2f1f2c34b42cb8a820b2a177c54104d5090e121854105dd099e2a0826685a3090c3e5854105a233ca003c5410f96090c003452f8a82090c29744e38a82090c27142f984861f2c2a082f88533090c2a087cb0532333247dc2430a8213aa272c2430a821394601489f8a82090c18742f78a82090c17b40c78a82090c06344d98a82090c26c8bde8d03002c340465d868e1972206c34708190d161a3834486870d1c1a146ab913e1aaa354c89f0d510bae3e082ea86831f04694834091f3227c6aa48f7913e355a47ac49f09460842475c7c30451237624f84a304a9236e08485ea91af042c0c847338a522ef45e346398c7618e410a40bf92b616fc30f823c817b02fc4c380bc8bef17e450585f68e631cc4399821091ab0dd4083826c91a7255c2b689ed090523460a989ad02b5233e433886d0c1101d603a895a919b25a42eb89070b751d8e2438762919736146c3845f1ada35c2462c6770ac9230e6be884b1afd2306121854105ee10d41878571170522fe6528c87192122f665e8c870ca922ee1f985610066224245bc60f1402149a45ac3dd066122c61ee89691256257a443c83b0672259a33cc88b10fd002e2a0867911622e044558887001522c6165800a91570c945b6489f9a9e0c246a84541966611c459a43478a82258a121c96104861ffc4a9842f068d1f2e3e589608f8334b469588990f82258244cc7c512a522466f182de910f09ac13346b98d72259202cc05b00b202f2438c37306a921a623683c890ab15c45b7484b9096212410a48539626037c58841e383c6185a427c18f023e0842172c2e512b11d9e3b3895c907f0134017483d92521f7c46c402f805e00b23b0c76112c120c64b082150dea1aec0f685f0847f08fc23f8286905f277c306482d93c2106a415c82513be17ca414c95b0226045c27f86f503861262413c37506a917ce4ad861d0be520964ad861d09fe12621f3c89307cd0f664ab889b0a020f620f2c55d03ca176a0dec5b5037a17d2411c1d503891f163e2896083c7078c30c481d842a1aec2f848058492084a156c9570b2e13ec15689dd0ad9200e2cb821490032e540b58b9684f315c45c184e88483338c67b8d0c818f090406382788fff0d1c01e82428ff7324465247f5972a16c45cb47f39afa212c6bf4325972a059c5cb427192ce09c44dd83248fe3357c6b847e9972a16ac5cb47e78f1a25523f2cbbf178d1176681845d1a0906ce30981b30a4d1f7644988768fa7106c0cf84668fa308140ff820e8f9f1ffc2da47cd972a16945cb47cb989a1b0462747c19a560b8469647b58c361ed23dfc4ff1072201a384c95d0c3a1c223dac62112e91ec667d8d108f4b0b9c4aa47a1809e1b6a3ccc565029615aa3cac9eb09050b9645482e48f2335d46c2478d85ce1492169c2d304251e2e32e834307e6158417a803306791e2617982128f0f187c10a4785857a270415c4783978e2f723bfc9610852224c3bec55d141617623b9c4770b4d1da623e87588ecf187c24386128ecb254c4b084270aba1c540b789df03e11d8635d87130bb11d6e23985a68eaf20240df88108eab10a42ae8187090509be20e826e8ea72574285861d0c291d460e181b90c291d3e1b789668e9b258444586bf0e87176c0a685f0880b25940f3836108fa101235cc361042a1ae4300474191161f54387472d92ca1afc47984668e572584215889b0bb50b6e35f850105b51c7e4b2821506c2) (q (ReplayFast.packedGroup 6 0x21da47bc4f911ed29a652d8a4711f610d4455889e8a8f151c16a49c792d2238c4e34a6791161f7c43b45eb83f61afc40840fd8d7e28ca07bc0fd01ee17aa532ca6512ce372c4878dcc94cb372c1e38dcc84af331c12b8cc70e52332212bc96504ae3322294cbe30a51298e23c8a618346284a49ac93512c5297e0db860a94bb25a449587eb0b79284e1bb89db06bd1e9605187a50445188e31181a112b905be4b082dd02de284c2f745b587ba18222abc557024e25620d1c5b5034617d252dcbab13c22eb2399c95d17aa2f843994675996219d46594a59929235d21b4c3690835159e2a885668e0720dc408412b82561c0a224c641067d077e0ef81ed0891295e523857112ae05c4465898e94ab2fa40ce8bea83df06845de8beb178e25c20f0c1e103de1122529c2e701360aea528c2e701360afa527ca4712aa2c0442982f68c6f084439c8636949b098415b4a4b92c60de4101822c94931ebc3e282c0946b28d4523cad301462b52522cbc917ba283a4f0c9e112bd290e1c18ca8948325943dd847f092928fe25785f0947b0b3c04d82bc94771b9437582109473222c4084a378b8e17241084a359602031a519c9650f4e106a50ac87d142a21ea518c8a90faa21ea37bc6f70df2132a517c55909dd28462008a110c2d153e096812f06c504a6095812906c503064a980d901811296252854e945b257c335859c93b3257c2e5859c85e30b545f98c0680c30a0c030828885ab1aac16a42978d561a345f1829717ee1a5c605869b05e2020c1c1869f19521a9c65f86ad19a627643e0433f8d560cfa515c6ab05e11a56355869494531aac14b40078d56001a14cc6ab0531289e44e89608d9735ac4b3833b1aea1b2c3e0845f1b09012e053804b0059287e1d983b511b103064a9803501810ca608583288fcb10ac4ab474b8fc6269a3a4cbf70a5214ec3f2419f833e1d2c3a4817294330cdc44382128c7318e44ad45b7972a16dc5cb4a0f97ea2ef42954a0b9ab6357a275c88709d507063cc81c10ad5282644e896093bb259c30c8a1f0c6102a66588cb301522012499c8e1105915b62b689dd0ad51ae608a81190d71079e0f389649077001410a44eb866e24ca0f3c83b03cd12164b2876d09d5034e03d80d2812f121404b45d18cc61a142dc45cf8b9e17441084a05996211b46594a0192c60df4028822c93f71454277438f92ce0df41c749f992d21cfc2dd49f792be24ac4c148fd92ba23f431086108d5730540d48c1284cf1aac13389b11715099e1338ba293632e545cb8b8313622e021bfc37f12c527d6251854e93e7140435f89f1900e287c40449ed8492258a2e6c55113050e1e2df85cb0b9a25744b483c104a60f6c1c349eb92ae19a43db438f92ce0f041c749e78dce1f54454888b110120fe095883e9017202c506880e93c317344ad49df92c60144173822c91b305940b089728b4f1f7c1f888d888eb11d42d349d999ce36144ebccfb1aea34444dd894893ab2dbc2828957173e2e841928b8109d1271617387d1044526de2998d0c8b2f255c2cb84fd0ad5014e0298954936b098c13644eb8d7a13aa488c9610d6a1caa398c731132523e63a288088d2306644db43459b020d12346c6910d1a2fa45f58be117aa26d45e948f791c620223e5c6f110ed066e4ad88e303350666306819909950fb61f683ef07ba25a238ec8f312b51aa605186088cff32c4659871d12c10d061a0867e85f70d0435442d585aa0bea165c2cb17451aae1338ba48cff23dc355433b91ee3592040c0811a123482188c3110f960cec64d467b8622325a1c1c3111929020604088f885d73494175437f86fe259c454838312b10f1e48883c712b90dfe1bf8962835319ec4ad867f0352254a33dc9570cf6256a4dcc48b1371264e079899292f303c44bc43e791521fac1f348f18f76271246ac0f311e1171639285c489af19ac26b483f813220fa415c12d11a91486415895a88af115c4b0433592ce0f04290432f9afa35fc19783348bef17dc4b248d191a225623bec77d12c1231e1ee81fb118e0eb2282c65f0a09033e4aa807b019d18ce2e18632916f22dc4ae49d38de21bbc10841e5912607924e8c6bf1116176a4e5c8e50b650c0648385b285ff0bfc180820e938f172c2d649c588fe26fe35f88f30eb126f635f89609377348c17549b98422094428885c1134d24e63928938936f079410a49ad8e4a25a24d3c4f909dd26964b388370d8e18aa478c0ef0e461b244c9422991e208a249cc2550b8b23942e289388a93255c4bd87b70a92122a319c4770c650b0e17382c2847310b42b240a3814608e44a9498d8d7e1caa068c955019e263406846a78d4e1aa24c7c2f7113e10d41928b80852b0a54299896481a72554067898f01a5268e68689a191f2347c040499d93320cc2110c2211961038607089549337254c1bb89d903e1200e2cd8802933317542e982108383070410a42959a060a5468248cb96262c4407089549123356c6af8d770d9619741f98891006615844658342932f23b4114499587de281c304499389161adc31b424d849a258a4c5c6870b712626377827a888b1ba42224985895a12ac21f466792be1a0c333860a9307257c19889e70b71260606f84db12a525fe30989f10c2125f62e184890eb5128625084730b8618ca05ec0bd12a525ee280888d1011) (ReplayFast.packedGroup 6 0x1f8c2e984f30a0e28ba53fc2eb06810d1e4d08346941f321c4f1428192a609dc14083b30f8602f24f1c4e71506327432a41ef82f607ba2e6c5bf0b9918063d38a3306bb278c30041ef92ba06c41ae41a197aa25740d081ef141d079e08b80fb03cd29de24f8a7694fb2b045ca4a299afa13ac6bf483d920e20f2411c33b11211fbe27f85368e630974411469781de03e439844f18fde171c278431194520c4234ac6950d2d0fce514869686070fcc18142f587e60bd234eca7d0d3929ee53e8ce894cb29f467342cb85962a02133c267150128ae6068a2a94c32e8453f4a5f94c2254a2d3c92b0b4d296e0518a6494272b1c4af498f931e2592508cae512bd1e9625387a4913b29ec4a945eb913a17aa35cc11b0d71264e077899292f303ac4bc49518fb62a5a2e0cae312bd14462e085109057296c4b246e99426254a252c6e909491af60518a5e82df28444b34149829205ba28ac82b12b110f62e987db0a2a1bea164c05312a210f202fc0530591011601a80d902c6011402f433f8d7a0cfa58bc2cf0abd2be621f8af89563338c67e8d110cb62ac258ac253147906be4aa87c3035e25ca522c27b147621e221dc5511489011e4aa80d9008d09be21d826e961f094c1678784961b026c4aa415592a6132435c815483a3254c3dd86dd084228da0e2c1d103892c2e1a7829c961306a4304423b8476256a3b9c4890ee52c1e0918121041d1396272833e91ab272452940e191aa09ea03dc95501c201ea582cbff05a9242634385bf0cc106460c5805d032100264848008948b1a1c2df83308a8f2fcc2a340e981d22912581ccef19ed18961b086df0c4a085257ec3f112651b7636e895295cb16fc5724afb91161afc404469392ba14542e086108897112c3494af994762a4c1084af786c223c257ac7710c012bce21a85228d7b2ef427246258d8e1af43124af1959a2882135c26b14fd27564ea8a7e950732f45414acd911615642ad8a3b15992bbe0db85b895bb01d405e491b8956274a475cc9115a503a656e8bf281cb03a40728972853325645c18325053119f648d888f0cfa23aa56bcd11194a26ec65d834115ae0d1a0f7c435000a07bc0b84aed9626038c5884ae78cd623d42da4ae395c6182a572c66b158e2b8e4ff843095c310fc2b14adf843e02a256ec53b17a91906320833e9463222c5184adb8362032256ccb01052d2b5e5418241848226820d0cbd517e6283c56b83e4833b2fa45f583e5034206742964ac3867635d2320caaf0c812a5e2e08a9691832ba45b78ac3086a00144604ad78fd210d253cca7909952b565b7895712b22e0c1928abc95a7329455f4679861219e2568c09b12a92b3e0518330959b122c43f4acb981628aa564cd7d143235fa563c5bf0cd6182a562cb9f14fd288643c8a2110e90946245825110f92b0e574895316de255c21a82970f9a1302560c4c7172d2afe65d8a82957b13a421a4abb807a176a43fc87b13fe21fa55cc88b0faa2a844ff887a956326ec6868ab0956f143c41c84ff0c3a14da55ac43517912ace36a815a956326843654aaf886a14aa556ccb1196619fc38c8974955733dc554ccbb1506338a124ccb1049232ca45ec8bd1505263e470898e94731afc51c45a5972a2e5c0b8821d0b492a9e4af85cd8d0e1732552ccf713450b5660382d4954710d45e48bdc95431f5433c47918d5a25243c886aa953f109c2ae484b9afa212c6bf4a978a2a269a284c6bf11162a5a0d7c1af053913c62788509145d2a763d386e70f3d2a6e1b182b6833f222c479855f08ca11dc51d819e95331fac495890312452a5e27f8812952b195432b4a938d662472548c7710bed24fe49f8954951f1b9c4404a8d94762202269c95b11e6134a311cbe90c462faa004c68b00112a2e4af892b0a8a172c30441bb92ae10ac44981ba9513257c51b8a2c950f1afc24a47638ee21d8a53bc5d514ed2a164af892f0a8a1822132c26504ee26ca505cb811416256253cc14906ed153623f823b91e608ea288c54d0a221d2a53bc48908e9282e47d8a0a94cb129c53b47ab8f8a1eac15d4a5b88fe29e252bc7bb0d7e176a523c95f125628b2499c7251265282e21a8855052d22f664e8c93194a22f21a2cd851ae20d1445d498f8d7e119a381c6bd0e0516962d285ab042915865f48bf28087087410a40238046010a019c5610065230652d8a568d972994365434794ca0cec5058346852f296c523898e84af095c532829691232994448430f948e296c18747c194b6291c46046ab94ca1f0232bc2570cad1a7612b869c8107095c0414243948e090a168c257148e296c35582d0800f291c52d80068a5f291c52d852e89c7291c52d84e285f3095c52d8a470d560be247dca4711f513965238a5b09c9227e5238a5b113d0bde52382f6818f291c063443594b610d226cca5b148e1362340ca5b0d01002e52d800b17722f421f9ca6507e500ce53280329507095c6684a8194b62eda53fca5b176929f612b8cd294f71eec21784ca94f31eec3964043808600b24d9c969076226cc1d44a7792aa0b9c15b4a7581be0b9c04d80cc85730ae44cf82c094e7259c2868839142129c64f0859c8f0f18743c3407b80f6032a537c599056d29b649784a70cc10a6652d8257148e327414c48bb94ca103445d484b9432087442544c5898a176a535c88d0a8a)))) (q (q (ReplayFast.packedGroup 6 0x16b202ec54500ba0bf44b3895b11e627cc4b0418b86c629ba02ec88d083e10944b0895507b6256c2df895d03622784479850106f21afc4f9880712ce0cd41c388d70316140c548805d09d510964ad866909a611fc4a9847712aa02141ed82e70d52258435f85911689107e446895b11e6140440486bf12c10ff6041869e875f18bc10a4367836a0caa1b2c125067b1b540ae4269907e083a11cc1c303b61d420f3c47709a505de33485010ad505d623e833c826b1d544b040fd8e42239c3b780fc825b06c42c640f58fb217ea061c59b0ad10216042892b12d10216497808481631dbc227408592562554173805104062cfc042830905fa0c2c18689670b3229bc1118a4d0576153c1b1888d009610b413489530f56258435f85e115ea13f420f408590de0ff40968203167e2174433886f06f2153c1aa826110a2255417380510136294c4b0859105ae0214096895504062cfc529823910ce21bc42880b10cd2256a058c96104062554173809b0b220de42a7835504a609842a280510e9a1afc4ef84570bb60764216899300960d8c058851d133210c2058c95d0e3a0f041d787d3128a17aa042c47b03ce25740d88047019a036c058804b06c604140bc858d02ba03d409a859f018602140ba817706ce0d921fec95307f909a621683790406255423d82e700a20b640588961019a1afc4ae85e109fa09a420fc46d08110ff64b087bb131a258211ccb3f12c2080c4aa82e70136164443788510a8a194432189610136153c130820306f21afc4ef82390bb607644c9884f09a5079e4b38961121a09a430c850f081211b40f343af92aa026c1e080cd0c7a02c40bc804b06c509a6486876283cf17c43bf8432825b2144433812d12ce255459f8b4912a619c410182e7056e028c15c87c50a8a079c59f89551692254c10182b90f8a0b9c15b80a3025a259c13489530ce207ec3a389b30996257420f843d069909a63388269083e15341a641e7884a079c1738051075d079e4ae89b304ca07ec24281e707f911ee0ec89de884b254c380842509da21bc29343af92ce24344a98671123e2174492847b0c5a07645254269875e132c0cc874507fa0b72096c955167e2d244a9820305ce0adc05280a304d21cc4537812d1632041c4ae851f1422256a555c8f313e51ade35b897a8e0704340b744f783a6084a11cc21b09ee0d8c02786db047200b21fec6df101e1c0c1fe49f3913627ca071c95500f6038a369c67116a1111e483844703622572180c9690bae0c02134caab04d225a439286d30b96256a5a8c8f50c112d3e0b48212955709a44958968889f1dac1b08429089d272e2cc82be8e5725a42e589ca8c6726845558d0c8abf2bbc06442698406256c3608269061223cc4bd426987b609a21aec4ab0c6509f6202836106b909a6360888d12b61404479880912c209a44ad86690e421b04446895b0a0223cc404827d12c21e9c4ad88f3111a140440489e109a611dc5a2427d92c21e9c36087df168a09f4368426984d21eec435872a84d3254c4b086c1111a256c28088f3101225545a48a5304c209a416c855f08ee2d12096c12f02592d36086858104d916be334878a84f316bc28c424d84f222ac562424b92aa0144126824b035d281e34185b8933704040ae4701884a0ebc0a788d288f71c04230847b1335113e22784828c1f183c3088a0712b92d2e25684ab0de52d26101878c89fb13f441c880c968f24bc4e9879e968b115c2454b1d91e62c7213ec27d04d20ea20c5c95d0782042c0c548d792ba0f0446b4b438cd228dc3044b0b978e25c416a42798a0a2b1413c8a6081a725540a88b0a8123255406b80d2811b0234048822e94df0b9c537412d825a083a5a0c7df127517ce5de8bc70be6256a59fc3dd125625a2067c95501ae033a59ec66b094e182259dcbf314552ce63758ae184f62b82262c7bb098906ae0d58808966f044c27f833c8dbb254c25186dc81c7038c1094939925624e259ac4270c1929064a98aeb149d285e50b8a40966732fc34e434799ee0d1a598c4490a76256a4dec95b0a5e14ec22445279412078e4de85da832f149c30a819703c52cbe4b086bf0f762584445887b0bb610842454b2d947611ac10d8598965723d45084b29815208745024977978e25da24bca3b092d16a61b085a90a312c9e343855116451cc60ff8730860723d451641e38c2e078c3a8821485bf0c0c16f4b258dce24bc43c4b238cd629b20dec1bd12b5142e4ae86870b7e142a58fcb1f0dbd126610884f909312a46479847d152105ce3e9817308352b9668682ea95bf026c16149e58cf632a230ecadf140901ae0bd806a837b11fc33581bc8a172574285861d15c91da63b8876883b727940ed46f38de61bb41084b218b320b0a0dfca09102220240df817295eb11ec57a44539626114c5884b1f88f61dc43ac4b1d84221bcc58dc4f9101117ce29180e8816f20942f981a900ea02da58cc17906e117ee35b891c867b16fc3c385fa85eb0bd419e456192be16fc3438430868f344468689bb068d06860d0856095cb076c4f287528b4725dc16a45a18b42168c4ba46dd92a61eec21086dc95c727341d44ac78d8a08522a6c95b0b8e19ac2a64281876a0a02560c0c709d12a5e65f8a648cb333bc32c4a8186c60dba475c07d0bc9141e4758ce28477256c2e3823a89e7) (q (ReplayFast.packedGroup 6 0x2fa45f586230c76131a220c95f0a8a110254cc5010a7d28365de8523133b28d456a40038c46000a3a3cd750d5e1d1a1a2cd7506892646671861d157d25de343899c91b7258447185010fbe2bea242c42309090f664ab842b07b1000e29d83e512ba000c52a82128a8703ac2228542807300e44b147ed8fda236a026c04d12c505664ac81591322056a3fac545125e134a2d7c5bf0b5d010e3fa804302e114f629e87eb115221f2422c95b177a25da3c0c9e10b960dba03bc7df00ed18a647986210f02211431449fd882e000c16949f992be24ac5a847fd8202084a3e7c7fd0f9d17be39c8238835b0d3457b407791c616b2039c2cf00e501be03780770bc906ae0d681aa8ad728342f740bf92b611e405f41e392c21e9c0f141e98aae0dfc4fe856a8383140444681e88337066c28081c115e91aae6718cfd0d4a1a9c35689f90d552a4e4d086598cb2343a548c3db0406287237fc1b70661150e2a186fe94ef25a457183ac8a7f255c29f8564948f24ac12a87dc943b094c380415d836201440ae407392a60d3c0398212941711cc37449f588e608424edc96113b617c24d7c969046a1232487c125104d1de651a87788f831f0414b895689031674304860b12b206dc028826d0902049c4ab43c7878e243c4b346fd90a62552249c663095d070e4ad88f309fe124c0e186fc85970b2c5ca826705de2dbc5b689af172d0b1e4a9803d058d0da61b48964816302c44ab419f833e2592127c24f12c5227e55e896084fb09f44b240b78a4202da02ac05512a906364b3895d02060634043827081d3227c07447458e8a257a09ac13512ad1b4e369895e888f111c4ac49c79656257a262c4c512c1265608d8b3686070c0c4af483d8e6e20f2284c8f30a11106607c8418917703ac4fa456b8ad625623ecc8bb12a9136610184d884731f6448c41b9837208e24bfcb3d12bd1dce393877291bf2a444b248af8b7e2c9a004c8af001110ee21d895e8b9b17344af48db8e462a4a459c725153118561bf88b28b7b0c1c0bc88da83bb25a40ee83a68b5b25a42de8a1d0b590fe64bf895c86630cc44af425b87f225a2035c25b00d5076e4ae81db0c2917ee0db85fa81fb03f44b2483f932a257a3d0c2050f411aa659f86a88413082441f467d91be19f2398c3050e61263659f8ace902f1c9c53b42d385a6340a126c98d04990d262ad895b04f628dc2398348804b03bc07c89691206009240ac01b002e05c234bc021003a05c22d3c7eb14ce2a84470855b1472205440b86970b4d1c1e4508706817300f405c4601836225522d9c60112c9146e28d85b28ba317444af408b8fbe264a034c08b005201a2464c7df138d0dae4f0836b11920e9a4d4cb4312bd23b610f841691cf239c47689748ef3282c3bc44f592be172c52344cd92be172c181405585ce0152193c967064e26a419143ff92ae224c21583fe868b356c1a2444b899a112c02f441992ae106444984f496b70b3416288d896b306c44aa42d39a0a0a5416943459abe0d125abc12512ad0d164b38d6b08be0d125a7cb4f12b523164b1820311892d560248388918b0de44ef44f589ea23125a9c95505ce014402d407192ca0b3c038828293b7276c2ec4b4f88f215524fac6eb04f627d255ec21508da2a7a501cabd12cd272e17389ca86630fbc501833089a7134c43c4b4d810a2d164d58152963319ac3068377084e11e436f4af9859e2942511c10d04d9093612689d4860325a449687370602288c466419b92b6172c4ad85010cd2066a035c07100d52bd628088e3101d2bbe59f895e95b7259c36b8abd83a60e3a3eec5450fb9292e67e86a50d4e1ab432e82df00660d0c4fccd851aea25244dd89f39606344a0f3c1e712b5265e0fd88e31365264e4458490931b2b142b889d4928b154c4af4779970225644ab8b6d0ae22af23bac7750ef225d24a1c9670782250a48ec36b120e0e9a48cc6b5123903a607482d491f3343c4d0416b82d6054a469c5cb123122ee0d880909133256436a82130202245a427c95302be1b541a7807380e602f2134c20104d10d9607f8364900b01c405e480191c61cdc41647bd92be198c341860a8f57256409283790ad51c46342868b0a310da628c8368825b25641bc80510259134e51288768527134c3888292849b197c4ac8b83171609323a4cbc70e662f8c3a4459f8b3e05a44ac47a983522784304477f840e1b9c111476381460ada3aac47f0f761d623a8c7bd12c101564aa820f0b32013402d403f807e015415b44d9840e299c4b040e9946a197c5c58ac517921364074895a8e8f3614321c3430c851d16495827b13290ab64ab853905591c4e215889b0add1c061678ade89cb2f5427246d192aa01f456d467992aa2c0442988fa8c87103445d8033167e0bd231ec2fd0cf118be4b2872f0da10b6616c889882e32e545cb817112ae15c44ac8801169d17ee03f80c88bd725a44948737091915ae0b18049004d15a612989f88a4f080c3d2451f8f52265a27eca3b13260842275c42911a50176101805c89a71ed43898292890b258444d81e2849f035c1a7824f03a608ba227caff11f510ce1ed8b48849f093c402442d869a2be2212c1a9083d016602c80d0883f25540288aef0539075e118808f045902160db8b4c80bb22344ad805d12d2172c33481d711e6140404287df11f2) (ReplayFast.packedGroup 6 0x19c64383828d33081c4c989608be722f4671458192921d1a047c37f1152098c013822d12b208c404786d4868b35ac35683448aa727444b0452d93be023c118451792c60b9c5b044e992c6231410182e700a2023c204443792b22e042b88970886b222c35a8436880b1b9411c43c385b21e121ccc3ad139e0f0a1b7c125128d0ca636c836e861f0dfc43f42e58ef214aa14bca370e0907860f08958832f154449789e6830323b4169406d8eea340a033c699193a32a2007c7d1143900364aa8b6f12ae278458080c713aa17cc4af8ad5001a003c19284351482129c4ad892f1459003e58080c713aa17cc56a800d12be2e04033868716de13a4460885300da0c3a006cb01018e27542f98ad5001a2dbc0c0800f12c506065c0806709d210d446087e912b62c042f98853061e026c4af868712ce1544172805312c60b9c0bf818081ab205c216400f92b62c0406389d512be17cc56a855100a20b9c5b78957064a10d4520800d13c219ac06a82e7001e278404d87a112da0d8c0ff82b7057e0f7405a841e81ab2ba414b8b131622232c57684e101aa1a1c254817f0303257c4b385170d0e19ac454855113c21584251849f087e24340cb417f8302061406440d592ba14b42c0409d80a20de4116406792b62dbc4ab89d509d216042638434801b00344b1402f946a13a2006c00d146a2752006cbff05aa00bc4ab884514e217cc017809d10a6256c006895f0aa627844af8b6f12ae136c423400d8136256c0178a3517fe0b544228bbd178e05fc0bd85f3013a214c033800d16de255c17387d112c20e64173817b0782019c091805106fa06c451286d901aa0f4c1eb81d505e60ca21cccb8109d210d43e687e9098e16044ca8aa712ca0e64130859111e61012553c525154e2c041874a7192b201441be810b03622d124cac2530d8902765de895b17fe0b544af8b6f12ae27844a98ae90cd628d44ea85f3108a2f1c56a817f0aa62c0414b88c116262c444658aed09d213842968b810b0201440d88687013a0b9c064402f946a00ba31fc10b16550e7e149823c813319ac23f88f3132900be5b7895713aa17cc56a839f170213a458088c114e200bc1028962805f026431f802e94e327544b6895f0be62b545b7839f170213a421a895b16022304429830f12ae131c5388580954f27841ee8aa6953727841ee860a94e300044804a4f87a60f5c4b9400f801e00544b6439f93aa0e7c5ff884505a928963e887a115350e7e4ea85f315aa257c5b789e112b62ef45ff8bc705aa05fc2a8839f0cd62c0451289d517fe0b545de8bc702fe06c41e28962944b2ba43e08b131622232c57684e10a5a160434384a9144a0b9c4b14a2583620324028896292031a1c28889c689b724bc4bf43c580a20b9c49f439f93aa17cc4ab8325086a2dbc4a98aeb149d0d2e51a89d480db15444f08b2312b50036006826b0be628d456a401192b2042c480400d92be0d2c4b384db002200341cf839500da25544b082fd061229c41e28a2494e324bc0e748378d7620dc408434b92be25541cf8395069629c44aa834b09b6255c104896294e315444b0878d146116065ea8bbd17fe2c2a0d0c1a105a90d2e4af895509b60e7c1ca806d12a6256c335858106962c1449784a714e12c160088a6f12c516062c08551146225822c0c0110b3211ac4b044db89b628d44ea85f312da257c56a830b060a259c2a88a3112c1136e5828a3513aa25b4000830516022ba451a89d50be62b544b3895f12a60c245b7895713c2230414b84e916262c445c084e109b61b7c4ad83fb11ea19ac4b388a90b8216040b74b05873e0e544aa89610f1b081c373878d12c52b662308b18944b166415b87d112c525b65128b04828b05144b64a258db221124b8cb8b1589242e5ff8aca82ff06140bf8bd517d225c2423caeb15b117ce2f98bff05a909fe59f827e8d8b1f4457c46b192aa0bcc068441b92ca1c8420d463192ce18ac512863083cb258421581e4826b2584373895712c2224c09a46378d8a1ac431b484397c22fda348c843108e25d20e7c6e7132506ee47f890b039d04d64a989610f5e10ac0dd81350d212b8e3418660920b080c57145b784f628ec53340438b6e010a26ac47f09a912fe48284be86270c2408683130c552a3e535843d13a51b1e3738aa08383222c547419b92b6238c4ab888d038219a40cd42ab96a2259a0f0c0ff02be05620efc9670d8e07840ef82aa901f20644074af78cd62bda0f6c1ed13b52d864b181d514012cae595895896bf1aec4ed438d871a255a5aec92b12d12d064958b4096ab046408a8740817f19ac05f45218b7e14825a8c50f1687259c41c87d50c552cf64ac8051166f25640838b2b86fa09b2540c969078207720e4ca8112d107160e481c494ab29544b34b278842295a2d8c1670b62255a2f7c211088a17ba52bca5712c12b8e1038ae293df0efc1c0c3810655204640889ef101915be280856e94e71b9c44584d292a315644a84a23934e0fec511407780ee25a24dac37f13691dd63ba8d0494ab22a4539452d94aa14b41f248758aa222a443a43b78f760eda57bc4790dd115964ac816316a90e36215856484f30e3413c4af588422742571cab912c12b3e4ad866903cd2af6677853319ee344468687c393762684199c34110450bce179832d06661f0a263cb97172a))) (q (ReplayFast.packedGroup 6 0x21dc37582070062210c2b48953081625741f5895f087a1b4a205c8b10fd6224c29e8959108600c443b82070dd626d44b28903136e15a44a9842b10fa258c4d5840b16b225545a982630a5a08c4015821301fe054c2d3859e881726d44b288b111261fac43b8207108626dc48180310dd615a420589528ad30b3c15f856907e2257a4dbc0a3070a256a4dac8b111261fac43b86eb00622bf44af49ab86fe0de443e432792ce0dcc19345f992ca23cc2fc4485890a25822d4c76f0b4216a2211c9571136108a4cec08d0155234e240895482ef05dc4ab467791da1cca1ecc67707b1108e21188d2932b1afc3d385f0931f2f7459d40c7818e2b1453089b1158125f64008b8b14c210dc5b78ac092ef20ac4b2494f8846122a39fc8c9156a2dbc2b8873f16d920ae35f88f3142e20aa423c7c111da1a343998846928f1f6c511491392262582121c80104851a766608a648cf7330453d465799821a72003c0070cad019e33d8066925b19ec65543838706019a491c3831955243e5fa8a2a85ab2fd416a42cb85962f2a480c2cb1799002e165800a84cf099c5e548ed84ce2f323e0c2670015148e3e085228a571f0429548c98f822f22282ca350a09197e51a865e818f031c28248c59632254a0cfc2cf033d18de31b8210813f004c04f44c98992254a194c32912d1051e480895e828b051c0a245af8b5e257a45dc97712bd225e476895e85ff11bc17f45a79152169a1c8c6e70721201640289648d33080c34c436f86de2562143c28712b10f161e2895489b7136c4af43b7876e2582407c8a913691fb657b89528ee723bc44b454381da150a368c8c512d10e161c2895e812f1c9c04b449d890e127221ac43512c107c60f8895287330e644b4464f8dca1fb231cc0ef117510660788418837306e44ae40f58e4603d22e1c5c30ee50c460898638849b2ffc51a865f04ce255458084bf10a60934327880f062216fc56586d111921f043378b6e91ef1b8c39a8238901f193c40748ed894624c2469c9570cd22a62464cb8312b22554580885314d1231649588c891832e0c165826b0c9e2ffc1888acb133a1b42424c73d12f9167e2cf8482901f0c444078aca908f2b2c1884843912624a43738876901f2f343994801818e197a368cbcd179214a2349c2fd121d194e4ae8bd30a76210a327c00b179a1a322ebc235119912fe4aa8b0110a6090a17fc96906120bfc25f89668adb01745ab44138d0e104a272c02b0425138e27184e4870b19a454543818ada255a176c20314a508064aa82e70d8103e64ae86930bda27ea038c96301f20f6c0388953167e127c251838504020bb410883f112b625841c085628b4f098c1bf895902a626ac4da440592b206dc0868b4c8703269c27c88e31116203a176c07112a603e459f849f09460e14481873b11a6256a100c07112a6127c13d873b080a258207cc07112a6127c07c82010e7609ea100c0f90c9e01c44a9849f0ca6129c051895504f60b9c49989650446081c11c896081f301c44a9895505ce127c25183851206028c49584d9080e234c4ad4071814603e41ed896305da01c45878965125624ca038c96301f201c439b85a70402258410d83808b4f03e41ed82ed125a24cc4b28963143a25521c0c9410d922d2a176c5cb12b5027604e896281f303e44b14139836a0bb41c040f98fd6240c49585a701f204e411a88d312b5169e07c895512561fac05185a7111625822d3c877040e064c48d82e712c20e6c51d82d9059e063c4c7413b8fba258207cc95500e2240c09d892b01f203b457e413b92ca086c4ca87370275139659884e4827724ac3f5813a87370afc1cd82ba8277234c4ad407180e225842eb8965027624ac3728afc80e325842eb89650b4e01c4368825f12aa2d244b145a78e4a24ac2d346d18bae2594392892d1206086425683851246256a360c95500a21b422ebc95500d625742eb807101462c3c4b145b7914e0a4a1c8c20715f2258a038c90312b60f6c3f5839107362cfc10c88b311a61cec03886c112c2222c47b85b68f1f206440942bd85b21e3c15e45d7925a256c2eb8800908b196c4db481592b20df40858011036201445a2480591e62a1a3f4c6bf12c11f362dc89e90861196666d865b0cb1027e4a9809f100916ae2df866315c5127623e861f0ee21272264c961084e0524264433792a610ac0cc40439afa35fc4248337172a2e5c40a80431096255c2d5873f864a256232ac94f12cd13363ab8172846f258c1238236805700ac01b80cc874b1cfc4b443a38fc2256c2458a37159d0dee5418c9d0ca90cae176837b065500464ac805106fa00421c7c9610fd21cf41d2838f040e0e744aa82e70ec61e344a987e908d6029c1d1895d12fa256a1d1c95f1256254c07980f107461b644ad873d099a25640ea89030f991fa61ce83a50fd225845968954905f257c3d2866b0c111fa61c7839d074a081c3f4895f000209ec495839d074a27841038a5b0c1219ac4ad47e992a614941738954871f1b9c4b041d592ce07541c747cd92561fac469477981e603ac078895f0aa225044bb453f91c629da147c6b504210a2e147828b11b10a1e02883f683e320bc0f8428392ae03bc075889b084614fa072c3c712060772055c283050e02ac0724639823618e2395c9690e4a1caa3bacb4504d91d1e17e88768e0b) (q (ReplayFast.packedGroup 6 0x81c0f94037836e19ac0fe896312aa0b9c14e8b53006e06dc33581fd12c6255417385b507b6127c251843f0ac603fc1f1895c806f259c1be83c90a5a00dc3ba40f98cd607f4012896912c6161c0db80f904060fc452d854f06a10fc63358608806f00dc3fe43e38cd616d424f84a3087e0f6c4a8845915cd01c64ab84190856224c51d807109050d464b1820307e103e607c896312c22554173802512d2161c0db866b00a60d4405184a3093e2d4c2af829d07c6081c0f943e3893e128c25380a312c60b9c1f18a5b0f4a0aec526803f04ba02d45838155038d0d46335860883fb028c30441f39116122c43b41c792ce0df4208852d0da905564b2847f0cd610b410d84f106c60554217804a828325e421640f992c2255c28083a080e3134c43c81fd03ed017e59e8598804b071c012864b0e8900964b189611256071c4aa82e7120e1a240388587036e19ac02986a90abe17ec02f8141120e24ac4b1866b0fd61aac0128a5d13f203e40c4836f0b4e158a0a0c96706fa2984202860f107e128c46e82c9089a22e40a0892b07b6158c30a888500621d2c57341418bae16b42f68a2e80bf24ac3358957083210ac44983cb0a260504241803100be23d42268849117207dc52241c79256258c2c381b700a625740e381370a8a15644ab8a6114ca259a0e3c0710cd61aa44ae89611256258c2c381b700a625540e3820116a60b9c53089670fd61aac24680250e7a18244fc84a304361f4407f8ae106a200e20e3c92b0cd6255c20c842b1126050424181c7089607f40f9849f11ba2a320f9c92b0c1103fe4aa837f0b4e075c11880ff00b501c62ff895d00e2192c3a240718bfe25744aa89070d1224ac4b189610b0e014c36080a30946127c46e82c912720b9c22689650bf622e43bf85270ac621dc0f9861500e2175c07c85ac8d8317fc4ae892b0cd620fa2ffc053036e161c2ff896314c2259c45989650fd624ac33589550d82014c0db85870bfe258c5308967125619ac0388609026e156453246c1891a17ac012873d04f60b9c30480a311ea1b0410d89c48bff29044b044ef8bfe13ba416c351072d165e093845f14c2056c6b585968e072cfc47186ab105a04dc2ac823482b715e453087d51a06341414a89fd05a60a4436a883903d21c0c0ad483d954a0cea316cbd517ba28ac487436791c620f2174c3bd05d20d9a201c967121a100c364862d0c6204342d34a7f820a169a0fbc1f70c2929ee2fd875a94e3279434e4a699922210a0a0c141027a120a2c0cab50b010d7e55a8af2827f04fc1af4a6591c61ffa419c833106a11844fdc5410ee51aae03885b489d733ec2754249990e32744b18bbd19b62abc48787051486020c16a8c910d3a32944fd86ab08922afc124800294c3042c1be8774941b1bdc5064a5399b6321c5c1800b10022e2c29589010d1a0fcc3298acb0706020c5218bd312ba0c940a8838902ce1c4c5b78ac1156a168c648869d194a27ec35589bd157e292e46580a89483255c28083a0946b13044de47458cd6238c4248b410e761d12421c92d108513563dd84d48b2f1ab42cb4a2b977a2aba397c4df00711aae66d86aa802b255c2808014821f23cc397810f09162c6a512c13f027a13524c0c9810fd91c4e2808712944704fc59a4a1789422732506c46110210d7e09e835e92ff049c4bf47db8d120a4a1fbc7db134d0c6e09283f6862f0c5c18d8774941717ec5084973821a2aca411cb8112b2224447d882289cb33bc2998cf71a22343453f405b80b6139229ec53d1abd253668889f3052a264234ec8bf0d39165e4a686428b032f7416a44eb9a221a9c4dd858086670ef41dc897285d7255c44d8597100613ac10a40819a26343404082eb066528165ff895912ae0c941358ab5141a0b524fdcc8709ce278c34e86aa93d328ec2a949e78ab221da4eac66b141527463298bbf0e91273e4b182030071248e648892289ab19ac26a446985ce026c58a8a53149a0b6423440bf817e256a4e6c2110e721b2437646f38f5e1ba40f884210e7211cc37942ad92ae19a415649c385b20aea422cc9309cd176609e85d88647211432c431f92ce0c7c4e6832284b3042c083895d04b20c024a2c05d0f42255a29fc1fb0a7d04c6098894512b126de30983f9080a18424dacbff159526c65028960815302a44b148cd92d21cec466497d9082195a21bc505086e2dba448cb8112f9210e34e8841993a3292119c233138208ba023c95505ce011a411cab510aa23221c6c613010a183a00ac95711360e32009c963002a004c3e885168277081c09d442f885e2582282c505158a29844d8802e8f47356c67d86a50d4e35b467b89f3149626ec6be8d7f0fe6208c443853c8eeb1dd44ac42d5977a256c17882d50a762f5455746fb83f6238c1d643eb99b6095a1f3c5bf0cdd0f2e1f583e7079606dc4ad851392c6257c2a283511386172c33486a907e32554173859e8797257c1e585cb12b50f2e4af83cb0cd2256a1f3c3eb12be1fac1ed83df07ce1b9437583f1135e144c37d459f92aa258c4ac8b5300710fae1f5854512bd15a667d86a50d4e27cc67b8a4b137635f46bf833b108214f64d089fd1a1914ae56288ab018d0cee19d8890887b1e8c3cf43eb92c60fac173895488172abc455852a82d31b54109816907010fae4db8903136a25943f588931162) (ReplayFast.packedGroup 6 0xde4b0816f12aa363401b803f000a24bc04d8ae9014a258c5ff8d1913fe2cfc0128db9193a25845808587036e19ac02980ab03fe1f44583821b00e22cdc4ae8d6b02aa117c482837f1ab6294a055c005004a25a41298955006e00fc04d896305ce193448f8925167e25842c381b70cd6014c0e38a4914461f5444580b512ba243441b80970f0e118440880ab042a11e40ca86f7061e26da0b7c82b12c9055636e80d4815724343ea850f055602ac0b7413f92ba243407cc1110556122420a40b58faa19ac0028955013619344b0802512d2094c59f896305ce2924511891f124a161c04b81cb08c2112c48686070c2e18ac055c37f08f5025e3ea888b106e19ac511860d0fda2754462811d042a2044278828e807f29044b0403792c200fc002892f12c625840128969167e19344aa82e700a617ec0db829d0192290401b8207123e19ac129815b147a0f0c4ae8a231302243408882151116241435d837f13b61f6c4db403f9056259201bc03f07a20adc11182bb149a09744b280b50eb62c1c36e8154800b161c0db8053006e15144ab8127000a025c2c380370a8a255c0298963000a0de420281b710c621cc42b886d12c200944b4864b07b6258c1018379024e25541a882e70e5e11ec0538409038e087430c8401121a20dc4ae88390b1a227c1b18a48812f259c28a895506a2004c2cc405f81522afa002c02512d2258402f83d707a6272401b854512ae049c4b18587036e014c4aa82e70592258c4b0895505ce00944b4805f07ae0f4c4e48587006e15144ab81270ab204dc32581b70cd6014c04b82af053e2d4c2fd829d04622594482837f02a20e242b2821302c20594002828b011a02ac11f8289015e04fc0fd8a5e812f017c4b08241056a34644aa809b00a606dc2c380370a8a255c4b182e7038e1564325866b0faa08e44b080530b0e2c04012803700be090444587d5056a34644aa809b15d206dc2a2895712c60b9c0e38d6b1b1a23045ff8b8310022e2c2958901064a2dbc5608ab50a522b2c38281270c9636e464e8cef0cd615e407c847313aa356c41b813f039601ec0478aa10dee204441c86df1066130404b868901d2336c5ea89e501061a7419f85f30ad108e64ae86830d12243411c84870912181413d8a3b134a1b2438382ab0c62085441a82b2847300dc5ff858717062c044008b8b0a5624042a28957064a2dbc5608ab50a522b2c64e85a313ca04dc4b0855912ba035466d869d11821c140418cef19f61a944868bd30faa2ba46c681270c9600946dc81b70cd6014c088825708e604fc20b8d1113760d0419d89a11a1a33dc67188bd137a232c11c84c084af257448686890d061f542a289570ab2192c13d8a3b159a1b24383837f080a23f4318854104ad0b264b3837d0026104459e816102ca16645a9829d01921b540eb808d03a6081c14f87d1045e086401d8245012a27b413d80ab06661acc22a89db109a18f2159c5411445095e41988c48483258c4b0895505ce00dc2ac81370c96014c2fd823112ca06dc029896312c22554173829d0bf62d4c2c380370a8a255c0e3802512d2017c4e481270ab204dc32587d50482258444587d5036e014c4b1895505ce0a7401b854512ae00944b4805f1392192c33580ff159a2a842398391027e260437b86df102109064ae890d022208e450b866b057e2be43e289811446085211cc00512e6269202fc96312c2017c10281ff138200dc2a28957024e00944b48587036e014c4aa82390b0e00dc09b895512c2017c0128b0100a609044b181b70a8a255c09381ff0b322cdc6b582b31a322ffc5c18801171614ac480832516de2b0455a85291b1a23042ac8db900e225745e9890d01aa2f743ea845f120a0dfc20289a51ab60922120c1b700a625844b1805f138217ec5a98207006e15144ab8587024e056c4ae86830d12243408887d511162414383837f080a0e244db88fd0daa187c2a080050ee608543ed8a9e8473259c1be82e908222cf43e8859906c62d4c06486d50082074c53b822f048a287c4bb4231885a0d3423a415b92aa08043e88071820a169c482405f806e15144ab812712c6161c0db895500e2017c4b0823900a606dc2c380370a8a255c4aa896312c20b9c0e3807101362ba409b8d8d11822ffc5c18b0110022e2c2958901064a2dbc5608ab50a522b2c38281270ab2192c0128db912d23274677866b04a62924511823112aa0b9c4b482531492026c6c6854512ae049c6dc8b83001619ac31f85791ad603e423989d5099601ec04780a91ab61f5422f888b1542056c3638837190e1be468c83e51022095c36f809719b508c64ae8bd30b461a0c344890d01aa27943b98cdb0462020c34e8489094233ec0888d190d4a105c6438d11192226ec65283410d960504120423191161f544b182e70a8a255c2ac827b14762b3400086b506fe16642f88231166e1c6420142399056259202fc9670026017a0e3c3171401050655f88bd0cea28d207cc54512ae156413d8a3b0002166408285a7154101c64b1895505ce00dc2a28957024e161c0db805316a6071c4b1896112aa0b9c02985fb006e156409b864b00e2258c4b0895505ce1dfc01b81370ab2088c39c864b00a617ec3ad823904f501c60a08964806f258401289690b0e19ac02980f90b6a0f6c251849f0592113445c8071006e))))) (q (q (q (ReplayFast.packedGroup 6 0xec66438a0f09ce19ea09fc13f0bf604421d6c6e70a8a24bc54284ab03e50e8e3d687728743232c30e43978dbe14221acc48b092d050e4ae8cb3155a0a4c1ac413d828604f42f0438d837214221a3ccef1086338c67d84e5068d0dd6471823516810dae4dd8db90f210d6647f89b6869724bc33688890a3d0d1603f83c4867b2ad446488fb16de19bc5c140e19312038218dc2070b210c661738b14862b257448684890f6a26da187c7a708350bbe4ae85bf090e187c1c642cd8b7e24ac4a88a64826f04dc09986608593050c2ec42c586121f7c0ee42b799221a6c0418a430d3a1a7c67d8ad6855f255c334828307450aae49587df0b890a2e23b87270bed0a26101870084cb121c1ab41d183220cf2013c961004e07444b3849f0946222c327803683d321fc2db85f083a30744002895d0b7e0aaa0e8c02712c2258c4b380050cd6014c32781d10b8228dc08e81e909a907460028967004e2584335864f03a217020f4ca7512a9057e57982d4802b04c40928014812f1ebc1e1402792ce009c04b8005167e25a42e5848d0e7a1cec13d89f6804f025c59f8cef19b625846b58967000a19ac02983db1b1a2ffc0e4845f0faa2904445856712c632741928b8304ca16fc2e585c912ba36e41448a3b1a322ae453584d306fe07a45b7826b1182049c01382ef11da1ccc0af8acb05a61c14041869f0516025c1ed896114822cfc4b3888b0cd600140e482650b9228ec26985bf12ba258c55c81e90faa159c093805306fe009c0af82d319de336c53588c117fe2dbc177826b11da1ccc565870501061a7c1448d190b9636e45c183251b1a25940d88c87005e09045348cfb1a2226ec1a08d5b0b2d0a2e57f8ac10482279434e8cfb1a2226ec1a086ad0c8636146ba8d5b129109964b0809707b62cfc4b387d50ace2e0c5208325193a258c445866b000a07245ff8d8d19de336c02987030c16260c6dc80a3094e127c47a8acd0a8a25545808d1914761ad41a58b6f11820b9c4008ac111da321c4ed8ab5028614a456587050106099410081b101fe09de53f87d084cb336c4ae813f0b46243420b8c9114d21d9c34f8ca519f626c44a68abf1376338c1a0883c84930dec671416f80d61b120adcb8b0a55025e04b849f0b92001433585c080fb01f413a85e4827f25744868708812f259c0b7896302b6259409f828b012d05be4b485cb11c6240c52e409792c22904092825304060b8c1bc85270b7e25742e589e112ce014c4aa8b4905ce06c423d82b9044629244f782cd014a029c04b816f08de01ec157836b011e27720adc96712c2222c09f85c714762ffc55c88a1114e1f540ad8b83106e29041928d8d1ab6117c1458d6b04ee259c4b088370b9636e42df8d5b08be35ac13288ef11d2114c124427789820c942e58db90b7e09260058bbd05961a345ea89631a3225944aa8b0105ce200458a8b8b190e2ba429583f311f61ccc5e38af3049104fe4b28963051604fa0adc57d0b160fec24b413f84a625844b380051482222c3ea8837056e028c2518a5b0786081c13b815b12ba254405f813f0429056e4aa81b102b50ade33585c0856724ac03b42af80a604342c188d0855719ac2e0428b92ce25842538005125e1f54145827b06610a2649787d5051229ca147c12706610a2e371873512310a2609b89cc84ef050c54f42658226045c38742578b9625a2120cbd50b0102ae3c380aa8393171c2ac878a82df287c46c83bb0759059e5158448804b009429d8b3a825f0f1c37d4025956a18b2002c053036e161c00289e10b7e172c4ae823f004a14541cb812f12d20bf41ed81c8804b08fc4b1816700ba255c2b6896108fe06dc0298587000a16fc4ae83790b1a259c2e586470cd6080c0b78025105625a41b1820307b6255411882b9061609920b3c00517fe2c04400858717062e2c29585bf0cee2b2c423870519b6020c4b2823f12c60de464e896112ce172c6dc896917aa257432386450c92171c0db866b00a633bc6ad845f002a0c94092831b0f5610142bc816705a61c4c34f8b6f15822ad45ee82d513ca1a7467d8d1105f6321c6488ca5048234644dd8949068a26846868cf719c62afc6598b290286045c27f88390e82178c29b4241802a014c0db858712c60c6c4b1820307b60de44aa84e908f60b9c50e86d500f61bca11fc053036e161c00285bf12ba08fc4b18a611482258211fc00512c2192432289670b8e172451d888b09a508e606f829c846325542cc8201041d072e2ac89ae838f0c6418a877482df014c36d889d009625520aac37512d20ba40b2816105fa094c34982b906b20b141998a1f076100fe4aa82e70fa2029401f40b599b62a5a055c49b042901c655f867a807f010406440378d7e2c72012c7af094e289435f88f30e4223c41b0888b0f7d00164b1803712ce0df46b6800517fe24bc3268b3f004a2584677858717062c044008b8b0a56240400581b700a625541738013148229843ba895d0202041c643859916a60a74064803f0152166429d896305ce34646dc8969193a19ac1298a3d138a088c3c283c3130201041018a230a7e29dc6c68bbd1186209413b8bc713fa356c1f5403f9056259201bc0050c9a258c4b08587036e19ac029895505ce00dc1bc8203119e217423d803f024a10140e3859f0c3224344ae80b512ed00fe4ab85010741) (q (ReplayFast.packedGroup 6 0x321c44586e713261a5443b8a6b1706049c5b7852f07421e24464869b047e2f740418a430a8e2a5c6488ca5157e338c67e86a50092006c32d8bbd17fe0a62040c3070289012600b82cf0daa0d3c024809f041d006e64e885319b60c9400d82d301022ef45ff82f880bf017c04d895480bf028418482b30052258c0a2895d0b7e0acc4b28963161e259c1be815301421f8c3f0825312aa017c33588f515ce120413d810704321b1202fc95d0a762f4c02d89650cbe1f043478bff12aa321c1f98853160216fc014815301421f7c6dc8d1919b60c946c68aeb002e12fc56288ed067a194c11f85a3070629a46488083193a0eb4652844902d6258c4aa805100b60acc4b28b0f12ce0df40a980a10fbe36e468c8cdb005236342a285af07ce06dc3ba84b30202017a0b5cb6f177a01ca0b4c95d0b7e2f4c5ff843b170626f45b78545126226a20a9c15312c5028605089548277259c18281d48143258c0a9896700521e8468c805b056625941298cdb064a363457c81d1040e04ec34c8961190e14ec5b780a11706230440a888b17fe197c476802f17a6279c43b8653156a156c56585a306ea0e0c5348db901060eb42248bbd155d054e159896504a60b3c4588b0d0f0902865b78504810f2d042ac855b046901260908107122d00a602d8957111a151401487d5009224bc3fa87cb0f3a1bbc4d44049809200a44b08aab12ad012602d80290faa258c4ab82b312ca094c02483dd02762be44aa404992c60acc4b28253059e1e1404d8954805300a4043804912c1021e01488f312ae140457d89608093255c28082ae8053258c4b3837d00b6255c446854502ee0acc4b280a107ba05b44ae83c1021600a414b81f713c2171c2e489d314d60c243f08335140625040248330805300a404d8954805325940b6895d00b60acc05083dd12c6255c446854502ee140433480290b92255412982cf12ae29440c5402992ce042c12982cf06fa1e2c0db857712aa08043ec804700a2004452881530052258456d8168809306dc0c888d7010e084c024816a83ef0f742a286690b6a24f43ce84ab091629aa0c5c13b12c20a0c245416d80b60acc05083d707a60f74129896712c6255c446854502ee27ac33485bf161a16bc1f3883f12aa06dc08f84bb05ce014420f80dd01b60bcc0c583d307ba259c1be81ff040a04ec184848b0432083c083815304e205b4199418b95f20cac0fb40a180b60acc12982cf12ce258c4ab818b12ba0f04050828902f605e4007895485130b1409d8adf12a90286129892b125e2c3c4b380a10e1a0754194418b80b60acc4b189570b7e2c34587892f0656258202ec2d90909016e02d83db0565016e4aa805d031606c404d828912c613a41738051126a0de402d8b5306c90a26101896280bb0a244ab805d12c50a264b282b304a60a244b1418b83160f6c159418b83162552176c77108fa237c40287290785062e1ef89630fd215b41bc820312ba23cc04d82e700a20c0420e895d12c60c04173809b07be1fa44a2856d04060ef421c88f305fa209c50489610b221dcc28b8935061e0b9c04d82030dce21ac1768a4d03161d5c10d819e861f17c4241877108fa0c3c234448392ba16fc236871909fe1d5c403886d0812103a20ec967121a11ec17789610b2224d444589f10f7e13e423686250bc210741a6872d08ee13f221cc969120e1caa207c95d03721a2434843df92ba25944b189550603080c16782ed143a0c021dec92f12c6255410183df01360b9c5a482ed12c2088c170896511e61ca435f888b10de219c2664175823205d21d6ccdb193a22f46718cfd13e61a943e18659152a00642418cef19ed0cae334893d075906d61de81b506550f8620784050b710e264a089a882af055c1c4810d036e22da0f7c001146d0746028895d0362259c0e8895d021607ba0e8cadb12ba259c1f0810b07820df4090817903a10a5e2a8892f12ae22340bb857b0aee285451087e10fc61bc448d829687c3259c36b81d5041d0e8601083a0858f04043ba41f792ae151433485bf125e18240fb84ab130a2a3a0fbc9570cd2223428085450f3205dc3db85bf125e24f430487cd058e12ac344843909160f840fb887c8967338c67787a28937259466c8ce3157912361ae80e0890719646868a9507e2060211fc95d17a614ec4c741378cd618e411f8136877f07fc102823086db0db45a3415d97060a6419f8be917d60c4454a863b136104e61df8138828b259c1be895505ce280c0ea810b040220540a28b0702b9096625a84b3086901be080810704b2084c037820e826b254c2538545026911c623885bc8017002c3468bbd059511d64de89e288a725544298b010cf2102a055c8e90155043e4b0862f12ca1afc47987a71116122c08784cc874724841d1444d85e223ec576842d0339112e2e48a3a872f24bc53942f78fc21162039c2f70815007e3ea83f1072e26c200ec8410cf5005e00f801d002e254c04d8072885b2c4c2708b108743006444c414197a6257445e8abf028226f408b83a08837122c35b44178b8e156426d44158c72291a204c663140d10063c389b681ef03dc109431197d60c445f440218042007c05443f181f6044c4d8411b8232046c4d84019802e006405443eb92ca0d8414542b392d2172c159416782ce324a1f1c99512c10f4655a8bff0b45) (ReplayFast.packedGroup 6 0x6a40e98352803b026c17389610b22287435f888b05860aec39486e7157602dc0b9400795d6197c3e0895d0a762f4c3478c8700b600742a2855104d623b4329869500520c945b78b83005e2ad411f838317ba006c4ff812712c60aac6dc85331b1a255458088530a5e151c648892d12fa00f41588bff1a3226f41d88a0f0d4201144b3837d10a62e0c5758325002e0e845de800719ca33f455e404599b2338c67e849a807b2bac32f87c112ba14ec5e9868f190e016c00e85450aa209ac47686530d2a00a41928b6f170600bc55a823f07062f74580895510a614bc2a38c91125a25f404d89631382081c00d82ab1b7225844458533056636345ff89bd0762283c3508045190e324401e81e31a322c5466c8346808b0114150809e808b006c2998aeb0cbe1f044ae853b17a61a3c643805b003a15142a8826b11da194c34a8029064a2dbc5c1802f156a08fc1c18bdd16022554429852f0a8e3244496897d12c60acc5ff89bd07621a8450785590ab60d344ff89c1040e0aac6dc85bf12c21afc44588f31b1a2ef405b829919ca33f402281e306ba0f8c3d3827b09fa05343b48ac6808b346458a849a806b258435f888b11e61d343b48035009202dc41d4035816e05ca00ec9631382081c02d801b12ba0aac6dc8aeb0cbe1f0429d8bd30d1e16fc4b086bf1116321c4b3837d005214cc1928d8d12aa2c0425f885301362b1447686530d2a011401a803d130e2aec0f1877d05c2346400e805b12c2222c00d8207008a00f40f18d1900521afc55d87b90efa2bac32f87c112ba14ec5e9868f190e0c9425f8ac511da194c34a89550136214c5808963138207fc1558db90b7e1e84299896705663634458892504fe2c3c4da829304be0d8c66c8bff070633bc583851d01061a7c5de81db178e168c6488347141e1124229807317062dbc2b986690add00760fc8c9d00b22b245ff833d1596168c1c18a43192225f4652801d12aa01444ae861f093a121c06f89b70376107a00ec61d157e00743508d6d19de02ea02cc95501ae0162022c96312aa014404d89c1040e25742df805b12c2222c4b3837d0052006c022892f06ba0f8c1508877091602b425686cd049e1bfc163404595d6197c3e0895d0a762f4c3478c8700520c9425f8ac511da194c34a89550136214c5808963040e016c00d82ab1b7216fc4b086bf111614cc47982b31b1a011404a82d9059e0a7c2f8877305da26d464e8bff08120cf41c185a3014232c44d8871909fe103c403409580b6011468c8aeb0cbe1f044ae853b17a61a3c6438029064a12fc56288ed0ca61a544aa809b10a62c044b189c100360aac6dc85bf12ce14cc1598d8d012a0f4c1eb8bff067a2b2c2d18383192224b44be80ad01be036c06e849d065e33bc34f80d719de25846b6861d017502565ff8094817732746528abf1ab6007427540ad884a02ea022c9550136258c4e082070036257415585bf12c21afc445896706fa0acc458891f124a2ffc04a82d9053617c41498101061201145a980d7036e03440ed807f021a0d5c1d3831d0442050a022c2d70536081c4b0888b00361afc16c85f112c6255404d82b3161e0bb4080830912ce0df41748051138207fc4ae82ab0b7e00a430e8143074e24741dc89b7049601fc2fd80450d6203440ed80ad021a179418f87d1160e074c07b41438036258c4aa809b00b60acc575865f0f82257429d8bd30d1e321c0148325097e2b1447686530d2a26d41c187a103fe0aac6dc85331b1a25b464e80a082032bac32f87c112ba14ec5e9868f190e00a419284bf158a23b4329869500b60acc4aa8b01136a0e0c4b187a103fe2ffc00d896101362c3c176896710a60aac6dc85bf0a66363464e81010c3a26c45a981b70719040605085a312da232453b82db16dd02865878cd90106290c54b86a119222b4c04fcc91161e336468c8346812b2bac32f87c112ba14ec5e9868f190e00a419284bf158a23b4329869500b60acc4aa89b50136258c5878cd9003625841768d19055636e42df853311e636346778bbd016e2f1c4d885a3193a0ada040c09b010101be04186a080bf0c9455a8bff0b45006e4b380290566017c4b187a1003601040e889548083016c0148b0d115e12842df84a706fa24bc4aa82e700a220545058961026e122c4b087af0dce222c25085bf094e24bc4f38739042218dc5a384350dda109c3af8400803700a44b187a100be24bc159895503a2027c3f087e3128210ec159805f12c6027c184809512ce2554009805106fa00a43d089650142336c575865f0f8200a419284bf158a23b4346896312aa026c02d82b3013e0c240a28653190e1a545c18679156a08fc382808300be25841d1896700262f4c3f187e112821e840e885bf06ce36e429d805105ce214c580837d125e25946c68557051e2c1c2d58b090dfe0cac50281690d1217ec06083c50eea2dbc53488bd028633bc020810119c633ec67b806f0d4a006a050c789009102564aa805105ce026c4b3837d12ca094c0e981d7011a08bc1588095048a091c04981b508aa24dc1dc83b5035d027e4aa809b0052258c3d089670566004c04f80810461027e4b3895500263274575865f0f8200a419284bf158a23b4346805f00b60acc4b187a103a216fc1b38db90a76259400b805110a62c041be892f19b636345e9865312c2))) (q (ReplayFast.packedGroup 6 0x255c4bd894f0a91059607081648377356c0a141b58d2e02a20a6ca5908be05320d7c86d10c618620a1ccef1ada33dc09d89bb14b21b0c0c58142828b0b7c5618144829b1ab40a6418b9ada259c6c28d871afa35fc3f98d71067214f20bac1b70b71011e4aa809b008d05ce4b485cb0bd505b636a899b042505ae1ea851a82d322ac4b8416781be0b7a0a1c0f50285059606f82f4818f33dc1f88aa880b3031c455805882af29a46488137194a1a9c35680f505ea037c1a18d8514b226ec3d881211a0a33dc3bd899082a71a7c3d886a706d5053607a8d850287050c17a40b192ae02c427d8279070105164b780de82870d0c06f413f92921aba09dccfd1a2504de67d86a2824333ec68941118f821a3a080c7c10d1903fe340868c81ef36dc32e40339b6e00ca07acdb90cb903866dc840c81bf36e401940db8fc2100a06bc2ed12c903562e3894681a703ec0ba40d193fe072a05dc1c912bd02de3b585a8815f0a2c4b240ad87ae0ba2050c0eb0845027e126895e812b083410587190c4e110c2364081882e257a039c7cd12bd017e1f3895e80b701042914049895a150a020c505119100d62f385e9092900a648f8292803b247c00dc66d111e08a200cc95d121a04fa003c007003200d400d8963003a16fc40b80e109b500764ae841712aa026c1738051036224fc03f82a313a6007200dc961056600a40208007003225dc4b1801b12a9010601a8019000e25744a8881712c2222c51d8b2701a900d601a80410dce2582020c035040e258c159896504a62be44aa4035806a258c00c805b000e1f544b0888b13ce21dc2ad8041009223dc4e68739142e28dc3ad895d0c020d12024c04901362552024c0070052258c1598965161e012400d89548093016c15983d70032001c3ea803512c2222c4f38041005221dc0938ab906fe21d44b1896504a60b3c4ae890d12aa0b9c028895d1426282c0db8157053a034c0b08165015e2672020c4bb097a10d447a403592c60acc4b28253059e22c449787850136255200cc05b000e00644b180350092258447987d51116193c35f86e70dd628dc02080f109f215641fb878f1671012601a802912c61e8400c88b1125e01244b0405984862b12024c2b30082086c1b1878d12a90106159804112a90116454855110f900d6159896504a600644aa839112c1007602d8029000e00744b0401f92aa06c4173805101fd006600c809b12a9006602d80290032001c4b18961003b2ae44aa81b105ce01442d380ff020a0efa00dc1b104a605bc57c8121020a203c48240198032001c4ae89510566255400d8963008a010200dc01900b6001c4ae8aeb12c6006c497848d14e6258200dc95500a20b9c02d80070036197c0148325097e2b1447686530136214c58088b31b7214cc47987c117a6257429d868f121a16fc3ea82b31b1a34644b08c8711161afc55c8695193a0dfc45488a7170619e455a823f0e0a00744b080f512ba254448685bf024e156c13d82ef069a11dc2448111136e188430d84af03d626fa00ec8771162247c587805f19b20bb4648808314d2007c65286a1157e338c67e8d1113760d0400e89b70bf6076c5ff882110322ac44098a950a0200d2022c35d13a5010610389610dd628ec1a68477162e00f646a8a50806b2dbc4de401d92c2188430d84af03d1006e3ea8883114221fa00cc2b312ca094c4aa80190722258200ccaeb0cbe00a419284bf158a23b4329896512aa214c5808cdb12ba16fc29d8bd300b6001c3ea82b312c6014400c83dd049a21d45358bff067a2e0c5b78acb0b4626f433c816700ce24b44be884312c2016c00387d5056600a44b2805100320f7443a82e7002e026c1678cdb12ba25444868d8d11162a8443b8c9d117a0dfc093855b194a338c17782cd19fa18746dc86a5129a006c15889cd03ae12244278156803732741ee8cdb1a3226ec6438341152a0c8c4d0833a8033026c1598253059e25744a885bf0faa2c3c56f892f120a2584383837f114e0e5c47b83a30ab6250413d8739062a1f1c21e4007800e0acc014801912c5001e003801b00b60acc4ae85bf102e00741ee89c912aa258444586bf12ee04dc1c880350916279a01ac9610f7623cc3a68099069a0d843aa401d92ba25840038b0d12ce0acc4bb896300822c3a003c0290566258c003801982761e844b38955010208c2003c05b003625741558db915d6197c3e0853b17a61a3c2df8c870a6635b40148325056636344aa8b01097e214c56288ed0ca61a5400e83dd17fe0cf456585a307063244496897d000e0b3c1528cd91a3229a43508c9d194a33bc67d8d11093626ec55f834100320fc442586ad0c8636146ba8d5b1291001e159801d1392258c02882e7000e25742df801b12c21afc445896706fa00a43d088f314a21c843d386e70ed20f2400985f1157611b410f850b006900764b182e70136001c4ae85bf0036258435f888b00521e844798967056628742c8801d007a026c4b182e700362584003859100b60acc50e805112ba1afc445896706fa23cc390834b06ba1b9c07e822d0be205cc0ec804509e6156c27e40458dce24bc2df888b164a21dc0f981f50fc612b43de836c807b1494526803d06c6119c55d821b08ee28ea01ec09b05ce25842c88a1d0d7e0df43d088f30a4a29341b184670436067c10f882513be) (q (ReplayFast.packedGroup 6 0x4ec4dd402392be254c01183db12ca149c4ad866b01aa27644a9896112b603544aa82e7011e008c101896504a60f6c1b8896707f615440cb888b11521f54440844b031507461d983bb073103560478023040625941ed895b12a625641bc80d512aa257c028866b0a4e172c26f860b105e0044223808508f606ba06ac02312b2023c4b2825307b6256c4b0895306e2259c4af802712b225540d889530cd6005414383db0a4e080c12982e7149201440968379148218e40aa81d10ab203520e8c95312b219ac00a8955036217bc4e7847300f60dda0aac13905c629bc50f830b1365023e011896512b6023c0aa4191884e1d9438a856a83171d8c516408f92ba0f6c4a9895f0a4e19ac047883e82db0f644ab412f92ce1f543a0812f0ca905560b6895d12b6254c2e6895d02aa25520b6c96112a6256c520895e82ab25644b0802312ca222c101825307b6256c4a9895f05ce01442938a4902aa1b9c3b2816d12c229242df866b0a7e02fc4128869103905b64b380270faa254431c8a1682ab008c101896504a60f6c4b0895305ce29244ad895912be16fc293866b00a20de4092888b0446182430588cf017e1af405380a510e6218c202828705fe1d940aa891d0ca9050e4a9847307d1008e011895e82470794260410b8f6233dc4dd83410315024e36b8a808047254c4ad8961004602344ac402392b6008c4a989610126256c04780228127172c520895500a2083a047c54512ae156c2ac82350aa2172c3ef88e312761ffc4ae8967102a2552011c95312c2256c047895312c2256c0118a40811f2564046c55105ee222c335808d01d6128c31c86eb15e216141f7408d8aa219ac51b8a890b720c0c24f87e3134e15fc128404f83fa07bc2cc4025809e1012011c95312c2256c335888b011a008c3ea829902160234011896504a6256c66d8c870cbe2ef411f826712c2222c0228b8302d21d2434a854516de00bc1928bc715e600941c18083193a290c4aa81b10aae07844a9805105ce1f5414c855903020414049807b01522a5c0348b0117fe28141148ce302762ffc4a9896112aa06c444587d50ab206042a28b6f008a155c0f088151ad601441738b83193a0a6422f8325177a19ac6c68c871a32024c4dd807b0682023c05486ad0dca217c59c80f5146e11cc16f860b047a037c3018343045e36141888ac313fa2c0c4d1410b89a6158c22c8207146e07f400f410592a62554173888b0faa0a6433586e70bde023c2398244812706c42ac89530cd61ba403a847304f62b34000880f020a1664475804a804702344a9896112b6259c1be83c10216008c04689670aae154400889548047255417380510362205404981d10322081409180a70046075c0b640938cd624242888288811b25844a9895b12ba16fc0a189550aa22e0c2a2826b16de156c2ac895d064a2ef44a9896112b6024c3ea8a171a32076c049855912b625742df89611116254c046849f0c9623d45668a3b0d6a228405641db9ad62c04059414392aa014410740c99ab6050a059cc87178e2ba40178af312ba14ec5e98aaf0a8e324464e8ca519b625844a98bff0282338c6778144815b229c41089db03b6188430d89fb0525024e66d8c87177a256c2a8854504d62f1c1928b8316de00bc579895d0a762f4c55785471922254c4b38d6d160202342538d1917fe11245078ce3193a33bc0a2408d92a6256c2df866b00770df4056805105ce15442ab896504a6234c3058107036e10442b280130b322d4c14e80c91132074c0eb808d04661f4405980930076287c142420f911619ac30485b90946127c0f9848b1476158c4d589a70b121012025c7d112a61ba423982110002083c4e5804b0f8a10bc0f841818146127c5a98a3b011d055e2e6888b148216fc1238545112e127c24589ab02ad051667b8cdb12ba14ec574865f17a6044464383f311da274456583830106254c2e68b831b1a25840178ab50b4629a409b813b13760d040c58d031a0a0a540c0877b0c3a26f45148a950d5a0a5c0a241578a8a11640ab418b93462b0c36180f505be037c1a18d5b031501163ea80448533156c3758876845f2f54580895501ea0b7c06f83431b0a2b0c6778cf7045d023e022895912aa06c443f88770b4e155c08283bf05ce023a14bc65b15250a462368b5f113d055e4af86710a8a0f84369413b960604ea034ccef026d019648287d100d201944074153990e2584534815702a50a3e4b087bb0fc21f8c108828b94762bd2144c2f711e90a0e101887084ff177c39e85ba84f324ac2ee85590c1104d64a989570ce204d2127c9630026094c1018a6e849b01b40a9424b92c21b941db42478ce2151441f4195832a0e2a122c07b0dd108a664e8c87192232945c1896112c62ba44a981410af208a2121c92b088108fe133810080572554015848e8463321c6488ca5045108be5748953134623e40c082d0845b0b9c2cc82228453283c55f8a4b09c508862a8888511462c920a6c9671ad605320c0caed085a06020c5cd8508be062a10fc65f086d05c648087328007340c682829505221ddc0b88002841b00cc16f400380061902105c05b05e107e6390827c83ef2164112416982d214120facd8d068507ae003895e83d314fc40541e396522aa20a2c0f50289075647986bf0391055e681829502ad072e6ad87f08393) (ReplayFast.packedGroup 6 0x259c5408036809b25844bb83dd0a4e258a00cc30912b225844a9895b002a257c011804d13fe24ac1ee86510c9a258c445897704a6028c4aa846b10f60ffc27f82e700a2024c00c81b903d2259a026c96312c2222c4af802313fe254c00a83ff061225644ad897704a613fc08b81130cd60f74026883909e21d04406853f118e1ad401383c70c7228dc108821908e61bdc43d837f12aa014421881b7080a019423d8b42809b256c00a830912c2222c4af802312a625dc129866b07ba259c29f88290b7e051c4ae40378a422572016c95301f6046453140158046257c4958963014a00dc01183dd12c2254c4ad897704a6257c1018a5b12aa0b9c52480c912b6257c052803700460f744b0895312ee094c1b88967002a0fec0b6820312aa0b9c5248a5b0cd60c24186830b14de2c842cc879b0f261e5c47b818b01ca08540ef83c7073209d4475846f0256085c026802d01d20842064c02307ba25844ad837112ce265c4af80c9022a04643a040c992a62584335891f124a2144437886701920664408818b08421ad44898a3708f2068c3f640e9885e050a072c7ed034e065200ac95512be25844a9895b12ee094c01183dd006e080c52d80a506e2259c0e8866b12b204b400a81b106f204e4028847b01d20a1c445826d021a041c18580e510ce217430c410792c2254c1738a4914de2c843cd8b5b0fca0662074c88b10ce20da064cad912a502964b180370046219c437885112be24bc4ae895312b619ac1ee89610406255417380a512ce20dc064852704a6292405f818b042903264b288f303b608a2052c95505ce00dc101802310ce21bc428895f12a6256c33583dd12c225dc29382530a7e292405f8232806f041c12980c912be008c49583dd006e0c243ea874e806f258c4a9895b0046257c0648107022225844458a411ab6094c492891f13fe24bc6c6866b07ba00dc011895f0192041c497892b07ba01f44aa403792ce35ac41b8c9d12aa05344ac8b83004e071c31c8bff014a00dc3e28cdb15d2197c4a984c1160201644768101190e0fcc4b08a41064a117c445892f1a32249448f892b0cd623ec55a852915960e0c5218083029e2ba432f8b0100b223b40808c8707e623ec55a852915960e0c04189530cd6258419b8b6f01d207920a7c9b1042a2a5c213818b0e2a07c442d84dd029e11841128cef0499071e4aa81b105ce08043bf89c514fe21ea0a6c88b12a619ac51883fb147611cc50686e8814b06c415c80a504ee241203eca81060a0c1c1298599045a1e14102807c828f254c4ad896112be290440a8954822325844458a4104a627fc497892b07ba028c4aa846b10f6258c049c2530146255423587a50f0a081403e8967146225641df81b114fd01f653b807d0125041e4a9896112ee256a064c95f12a6256c4b08a4112be256c4ae85bf0046247c49589530cd60f744b0888b045e094c064830910ca1f8c3f083a9138e051c0fd8959000a18e424584730bea1f3c3ed89da8193256c01183dd12be24bc4ff895d045e094c4b0888b1ab6254c58089550a762ba432f8bd30222321c5ff83f30b7e3464492891f12563634335820b14221584341895917060c9400281690c7223b43298acb070605344ad895d0a762ba432f8bd30222321c5ff83f312a6257c335802313fe0f744aa892f045e094c4b0892b041615844ac8b8302d223b43298acb070628440db888b1ab62c042df8d191b1a14fc5de8b4f178e168c648892d12fa041c3dd87c519b60ae4534820700d221ec0f686a7085a23ec2058449141e338c064890d1036207c13181c70b4e0c4c0ee414d92ce00dc41b8cdb0982258c64e808311f62ad42d180d5192229a45b78ca500d21404353814d137604ec6718abf01570fc40558aac820f25644b0888b12a6258c009805106fa1dd4083859908d608ce0c581ec84172584445895d0b7e249448f866b0146193424f84a308d6082c4b381d7106e243435a876712c6085404b87428417028c4b0888b0a7e2d3c0f684270416025c4b1422f92a625dc4b0422992a619ac4b2847f0f7628e42ca880514f20f3a0ccc1990eca0852105c9610aba176c14986b5093107b64b086f5042a1aec0f6412f90ba04ba047c069011d07be22484c7067d079667781528387057c2b884c716de082a043c8e3010e299a0a4c95d090e187c1fc40238046258a04cc66b0946156c31c800507d9008e4b0802312b6257c36e89530cd61eec04c8957085611444b0895708561064449824b0421026604c896712c2008c4ad895f0dba254c33580368133254c4b0895b0132257c1e080230d7e1b7433587bb08fe13240a483db011a20544aa414992ee19ac23f82c5038615340d6403792c21afc47989530f7611fc445864f09921f5440880370e4e2c7a04cc0230132254c4ad895d09420524253895e81332574011895b12c202640ed85c30293258435f88f312a61eec23f888b02920a3c404875709f20d8451d87590aa610841a641db84060f6c4a980a312ee088c173895483af254447a41a19072142204cc95b12ba008c4b086bf11e6254c3dd847f12be173433586dd0b7e0264520895512b213241b080510eb2083c2ac834c83232f740d0414992c2254c213814903e1062e4b0819112a5035664e8c8712c22ba44a985a3192229a465280690282023e3538ce3029a)))) (q (q (ReplayFast.packedGroup 6 0x25744aa8005073a2c040188d19167e197c5c18169177a02ca008cc87002a254c4b0895f0032256c4ac895d000a2784335800112aa2cfc0ba8545001a32445b781b70176271c54d832519b62ba432f8b8302d22ffc1ce8b01006234645e98d6d19de096458989bd193a283c01c400192be0064000855112a6256c3358965002a27844aa8011002605ec0bc84db138a028c4cf80a70b3212a412987d109ea1824160868b123e008c2a8895b12c21f540a6402392ce1b5c39882731365004e008895512be00042a8895312b619ac4b2801513c225844ae868709520b9c12985cd0ac21dfc04b891f124a127c2518961111626e435a843513b612dc1cf401192be0acc4ad400192be256c4b089531482336c32f8959170605a44768101190e2ffc1f980150076004c5de874912160e0c041801912a6256c4af866b13c225940bd896102f21f443d285c112aa2054013863912ce00441168001178e35ac1928d191b1a117c0278c9d1ab6008c5ea8bdd160201046778152804719ac301895113ea08f2009c0131ad6259c4ad895300322574580896112be25644aa82e7064a259401d82530022346432f8b8302d219ac00a89e11116015401180a30f4a0af40eb846b120a244435a8435114e2dbc4ed84b7177a08f401480b28047256c4a9895f0cd600544f085c112be257434486830026259c00c8961193a254c4ad8959004e18e448680230faa005401d80551116336c574865f170605a44768101190e2ffc1f989d112160e0c0418b0112aa014419280111a3219ac6c689e11ab620dc26088fb0e7e0f4406a8c9114d22dbc652808f02ae140455f891f015500e667181448027256c4a9895d12c2257c4aa8965002200544458013036e284424f84a30f4a122c01c81d7120a1ad440d88108073256432f8b8302d2005401d88ed13a2242c6438cdb12a625844af801912b625944ae801112aa004c0db8a110f4a07fc102896d14d232445de805502022ffc1f98383010614ec5e982e7064a094c68c866b1b1a27846b6805713fe12a415e846b00722abc2248a0f19c6019202bc961002a256c00c895f12b200ec4ae805512a62c044aa8051064a004468c865f170605a40ab8b6f177a02ca01cc953160200544f08ae9005e23ec01c8b6f162612c429a401392b20df4028877500c600fc009822c80ab0e3c4958086809f24ac47182790ffd00ee4af82b312b500464ac895312c2257c00c895b0cd600544f08135094e24bc4bf80810c1606dc4aa805100622574008810512cd00c64a9801912b6256400a89e1026a136c250827b094e24bc33389610dce1ebc040855b0e721e7c3e387c912aa19ac30581b700620e8c01d80da80732ba44a9802f11f6048c5b7402d92b22fa40ce817d02c6056200cc95f0032254c4b08a4112b500664a9895b12be19ac0728965002a27844b0825307b6080c29385c1036e25541738a49003225844b2895f0cd627841ed85270b82080c12982e7149206dc46786e70102136c497813110ae15442ad89590e72027401c8351126a0de40ec821d00ae0a9c24080630dda029402a84ff01120d2403040198446015c053846f005a256400c805100c60dba00cc95312c2257c00a895b04a6080c17383db0446015c053846f0b32071433589e10a4e17040db895906f2049402884ed099e0a1c1b78151144e084c10e804f12b20de44a9895b12be19ac00a89e112c20f6c29385c100a20214173820304a62924467818300320f6c127401992ce243423d8019106e24d44ee8861113d013e4ae804f02a900b64a9895b12be19ac00a89e10b82233c1ed825312c213d42ce868710de21444ae8765136607ec414802d106103964ad82b312bd032656186c301920392012c7df0049039607a834302ca2cfc0b340c98396361a047ccdb011d0296148896080ff29a40348ce30215019609d806913760d040dd40318dce129c3d789690cfa172c335892b0e6e05cc3cf896312ce25543e487c7006208842a88a6d0d0a05aa018c005102a257200ac95b002a0acc4af400592b225a42e5866b12562554173805100ca25a44ac8031120e172c335892b0b5a09fc466827b02ea07f42af856300fe0dfc3ba810d0312184445b85ed000a18e42fe84ef0bad019646e87f90fee2124108827b0c72001433040318b9619ac495895708321514449803103fa23d403286e10e7a29ea032c5cb1256255c20c86e11476001420a404f92b201440d88379025a080c2e5866b125601944ab8815024a1dd44b38027088e04343f5847b0c7206bc30c804f003d0196495844100ca149c4168966812b27a44b04093996232cc33f809508860ebc4ba407d92d2240c3eb88e10e4a096a032c3cb0a4e090a026ca9714d2008408d85a5048101065748953089a057a01bc04117b9009649481ce8047259c278895d0b7e03e200ac95f004624bc00a401992b225742df890d156e1c242d881b7050e255200ac96112a6256c4bb801512be008c1ee82530032019401b401992c2254c4ad897704a600544af802307ba00dc4b189610612256c00a84ff00320bf44b3883912b20de44a9895f0cd6008c1ee888b101a1ad44bb8253009a009c08b811307fe27fc09784f10c7228dc108821908de009421840658a16254c4bb830914aa0f74495896300fa255201bc117022624ac1d481fb0e82) (q (ReplayFast.packedGroup 6 0x2ef421d833101421d2400f8bd50d0a161400b8acb00ce29c40368cef159201bc00182fb0d5a012c06480df009e29645728cf700ee025c5b78049016d00964af800712b2258400480248113257c49786e701161f72007c96512be001c4ac800912aa24bc4b086e70aa20e5c01280c512ce258c5408179001d0026004895480e72c04448400992be001c4ac8551011e25944b087210d7e16cc3b588df0c5e03f44af83a30f4e0264003895900e600241fd88f7011211144a0826f01721b7c28685a10b261fbc452863512e901ce047896512c2257c0038959013201cc317872111be1afc2d9896312ce0dcc17e88f30d7e257c1d187a707b6080c373892f066212b424581c1037e25ac1aa85d102521e02046ca1b0d7e23cc046408f9522258a044c3fb0bdd01ce04c896112be001c4ac89570a720ab4047896112be001c4ac89570a7219a40448072811f2594390808e811317242e383870112259a05bc38912bd014e4b0895f000e25642538a89094a1084029823909a902664b0809912be001c0cb8958814b22fc018408d85461d7404640038f6204ec03b8bbd000502664b3896305fa0f044af800712b21a2c34281b712c2080c1ed82e70136011c50e80cf12ca02ec3d38721074603f435f88f3143228cc1b4876d016e22540528811051a07da008c8f312ba14ec5e9895f000e2e044ac8bff1602026417887fb00222aa40618b6e804316fc4c5401197a6257455482490042046c0084009924e0022065c8f30835032617a8aef05bd027611580cc8117257c497809d122901de0408c8680d725a404580770dd61b942e7400f80d6003a063c9590a22067a061c9b10a0219a406940a58e161c7a03fca97014901ee038803b00f601fa05dc96704e20c9c08184f6805701d4261802a811f14044b2889b0f4e1afc047827c80b70bc437e805a817307e44b240b392c21d0c13e40ad99b229a43fd8cd912ca1ec409080c708b902ae4ab84290b361e5404740a785ee26e2052c03b155204ec03f408f811e255a050c957004605dc3348a370aea198201bc21f1702256447d8036812f2e044ac809703dd027625584ad04a9026658088911702256433c8037806e215455140978dfa0b92034ca690f6226ec52c86c300960bd406f804f00aa010c03487f081271f540d0406993462abc034408f8852030a046c7a708ee1d62044c0230bdd01a62248068810f0164480405780ae2402042c35f05a901ee3d8813b0a6601ea004c7c90011020e5de823e80ff1a9c4dd807e80c701c401f80510d4e336c356853300c50206422824880ff296409f8041009e0832034c845049233da032ca430ff601c401f80650d4e336c356853300d10196554803b02760192028c071155200ec09d805080f7336c554403b99de00ea032c6a70d5a0192028c6a71376014203cca59009d018e3d8804b1376018c16f405194b204fc028804f02cd01a63d88065809626ec17a806394b2013c06f4005800a257a030c3f10236024a02cc65f02d2087a02bc8911002056a02acd8703e901466c280e0809f36140fa404b9b1a03d2020cd8d01ed00fe59981368077195c09b403996661a7a018c6570d3d00b61bd867a805702e44a9401f803e070a014c02b12c5009e2628000804703bc050401f801a1cfa00cc7211499005639287df11c224ac49d4013904623ec0c840118b4a26f2006c059043d00060008962800b2cfc1ed808c8003258400086bf12b623cc4af86dd12a619ac23f87bb002a278426481bd047606b2000c95312c200644ad800112be001459f808c800b256c4b0895312be290466d8ae90cbe25645c1816911da04046438001002a257c5ff83f3000a254c4b0895b00322554028881512ce00445de874915960e0c0418965178e2cfc04c825302f605e4580832500262f545ee804114d201a41ce8d6b05ce2784335800d1b1a222c10787d50aae15142ac8c9d03c22dbc0c08231005e04146718aaf1a32012c09d807b137602a41a080c9052e057454a842d005a1122009c01912b2257c000801512a625844ad809912aa25940028051102a259c008825302f605e43e8839505ce2784335800d006206140bf80cb01461aa42cc85570ab207140f080e3009500464f0866b167e003404c8969135e03443f5821b0d52158c01f801e801b06c44aa400592be254c4b0895b1482254c4b0895f0032256c4ac8001002a25540288b3f13c20014093820e800b256419280150022004c0118d6b19de25644ad8001002a257c4a9801912ba25540288961000a0e7458080311a322ffc59f8ae90cbe2e0c0b48cdb190e055c5b7800d193a324465281450282338a011c95505ce25640288b3d062e00fc5004013802225641928cdb15d2197c5c1816911da04046438001002a257c5ff83f313a22b2c1c1808312a6258400c895b12ba2554028800507a60f5c1c98395073a2c040188d1917a62cfc6c689671ada0df426884110aca0b4c677801311f60f44648815700fe2dbc23a401382c2259c1be8b131622232c07386d503a601e2008c959064a000400a895f12a6256c59f866b13c205d42a28b6f002600044af8b3f003225844a9895912b6005404c866b12ba00140db8a9b093e004421f80bb138e1b9438389e112c21b944ae888b15e21ad405640139ad600644b0895312be256c4ac8001002a) (ReplayFast.packedGroup 6 0x19ac3c5401f800e25646ad8bff001601cc4aa80030002258c64383f312c22c044488b8112023464465829500fa033c5758679177a1d2400f8acb00ce01143538c87006233bc14a8a690f6226ec0278c9d0ff5004e5ff800b00e625540018001190e0fcc0188d6d1a322c0400388911702188c67788cb052a2f540b88acb070601f466c83fd009a2bbc6ad80cf0d4e2bac0098679177a01a2026c07312aa000403e8cd91ab6255400080730006026c4b1895d012206dc00389590aa20cc46438bff00160fcc5c08b01112205c4565838312c200c468c8cef052a00841fe86a711161afc47982f700de327402688f5002d01365ff8007170222440b88acb14862f540018d1912b2258c4b08cef11960a540678aeb00260144026806a80fb000c04d800712b2258c5878005002d01ce01089ad017a256a00ac9e5002901c600380a712b101be2e381ab0e9501ae3fd87b11376013a018c03112b2001c4ad404594d201ba018c9550faa257c2a8896300d622a4010800112b6258400183fb1462125c1038727006200f201cc021015214cc01c8071008901ae010807d12bd00c623b807a805b11241c189230ff600b40188044802b1fec00a400b800e2e040054029898e00a202bc519015d004e5ff80071702004c4ac4051800e2e0433c8000807f00e401f85330169011635380e0804b001c4b08959000602244b4402180422564003895a804300844ab8025008a03244ad404b965227f43194045804a0114577806b12b501160228025074a02f44ad40458042255c4b2802501aa01dc446804500ae1e74248404581461e144b1402592be0094497896515de00044aa831912c50096012895f00422594129895b0077255c2a2888d0002258401181770cd20bdc51b85b912aa15d41c88878804b2564003895a804300844ac800712b500266be800910960bcc26b40218196256c001802112ca094c00082cf004a000404d8954804b1e144b1402192b6032c4b2895f010225743438bd312c2222c57780451ada32742a88d5b17fe000466d8007000600142df853b004a00845c08d1915d626345b780730352021c4aa8b0100962744429801701822b2c01b8ac9190e1c1452182f114d21fec01d8051036a26f2040c95b0002020404d89548103032c001896512be25844458aef008a259c1e089630aa20f5c1e9825300020204184895507220b9c57c816f10f2250c084837f05e6027418e4081819625944b08aef04a600044c9839112a900ee66d8081108a04ec01d89bb01710086003802112b103864eb80ba8197256c159895e817b1b444af40b985f602f2029c00100a6258204fc961033e0002035c06b12c100763dc801c80ff03bc07980ca80f7258458b800080e7001c039404b813e0002020c0b900960102031c7a71385005603d801500c5014603f801500a1007e00f895a816302c44b040df96aa258206bc0d712c1012602489ac81bb07244b040198032101c4b44005800a258206dc1d512c103661f5896081ab0b3c00040d395220002055c0ab12c1024e0498960815f02bc4b040d185262582012c0250001033e4bb8960819b0ab44b0402380462582064c38512d1031e5558960818b09841d240c38002026c4aa40bf8a0e01d203cc61d00671ab454b804b0f6203244dd80790065013e6b6896719b225946ad8a590d86012c0648033009e01546be8d7f0fe61fc419c81e300e902f652c80bb8d5a012c02780b98066032205bc00712b5028613083a481332ef44ad800717020b2a019c033002a037a034c01500d1012e00a804a80cb00540324097833625a2047c01514ed023600a83aa80ef1f7c4b4401b91c625a200ac95b002a25844af800712b2000403b82e112560b3c4b2801b11ca1c942e585510ba21f7c2b1896b08c901de03b895f1256255400389590aa2258c04682e709b20e6a046c0010136255203bc00312b501d66778533154900564aa800112be01dc4b28075002a257203bca9112c501d64ad807700ea259c4af85cb125624ca03bc00112ca258c54889548007000c00040758002258c047807500ee255c0468954811f25945488954811b258c1ed87df00022d24104812912c20d8c44584710799022e104836280ef236c4ad40758002000c4ad406d92ca1db425c405f92be017c159895a80bf0004001895a80b70c243a3400d92aa2c04429800c80af24a44b440538efa0c6c2f0404984c21c843c2402f92b2166c09e835a800f001c000402b8a0a1e0c5518bbf005e001c5c0402996de016a012c1eb00be2562003c00712bd00265148ac9017e155406c8adc8007000c4af800712b225742df8961004a258c001895d12aa2a4400440258aa21b9c49787790d9a07ca007c96112be001c063400992be16fc0038959125e1b344b086e7021d000e001872112be2584004892f0f4e006c003895912aa1b9c2a88221072e264c0628a2111161afc47982f70fc6259c4b1837f115a25041e082e7153a10ec19880a101361f1c04681b70d0a1c442c2805312ea152c2d989bf08ca089c03a802b017a06943d480dd058a06341588a4f069e074c11b4003801e0ac415a82a9004a336c4b2895f000e2e044ac80091602015c448895510a624bc4b086e70aa208845ff8d5b072e264c51083a311160bdc00289671ada1f8c64e8029115a2bac4a08679013e))) (q (q (ReplayFast.packedGroup 6 0x247c57787e3042228ec00b8c9d12ba1a1c1e3853319de1afc4458d6d12c6017c68c80130002026c1738b1519b2256c003853b0b7e035c011875301662e0410f858f0c3a29f43d9890113a2007c34d8acb042a0ff45218629152e0fd43d88b6f001200ac00c400f8006005c4af89610062259c00283c10aa2222c4b1805f000200b45778879040e255401e800f12b500b6001802112be25840188967000a0f044ae83c70baa1a1c24481b30aa21afc445896300be00044aa809b05ce2c544ad800711e6163c00f80d88053005c4af800312c21544445887b12aa258c000895f0006017c0188967000a0f04103803d001e256a00bc00312be25840188967000a0f044ae83c70aa200843938017005a257c00189610aa20084393872300162bbc0508c9d0062259c00283c10a6633bc643896300be2ffc00088650916197c04183f3005227044aa809b162a012466c805d16de141447689d115960e0c52183fd005e035c4ad402f8006257c4b080210a6633bc4b1805f1a32004c30e8a970f6226ec1a08d5b006500b624b85d3082500a629282e712a9005e4af800312c2154401087270e46002c57780a112c6017c00087e7193a258c4b0895f0006004c0188967000a0f044ae84870c3a2ffc6438b011002020c1f9869b12aa000404d80210e4e15442998cef00be34641038a21165e2bbc5758b0f001a336447689d107fa2b2c5218a970f6226ec1a08d5b0065002e44585630fc62912004c00300be34644dd83411586356c3f88016800b2ffc643809900120fcc0178acb0706356c002400981fe002c5df4005800a02dc10f4005801200a40028aeb019e256a002c00112c233bc00180210a6632746438bff005e2b2c52180090052336402f8d1907fa1a9c01986fd000a00c46b6802d12b6258c02f8bff0002001c06b8b81177a026c22780848067000c4af80311ada258c02f8d19002628a403c4005800600c46b68cef004214cc66c802d17fe000432f895b177a001c0028b8115d625c433c8084805b257c001805f1a32004c34b8043015200ca014c02d12be000c577825317fe00044ad8bbd000e001401d8b8115d601640288085160215c4014402d92c6017c0008b0f01362552004cc9d190e2ffc0178acb1486000c010853319de258c02f8d190002029435380410096016c0008c9d17fe00bc565804d0dfa046407d8c870132014c575865f02020fcc4af800300be3464010853319de290c05286a70082012c12982cf0ff6258444580311ada259c4b1801315de0f5c1e9895b00760f9402a89551602026c57c81ff040a00240b780470db2250c5648039011a0cb414040098002026c001802112b623cc0038bbd0a6633bc4af80311ada259c643805f1a32004c5ff895d17a616fc17280090059016e587809b12a90156129895f0006154401889670002016c1c88954809b257c001805f1a3233bc6438041006235b40098a290099014e64e8bff005e2b2c001805f1a3200842998cef190e290c05286a70082012c029800512b5014e4b1805f00022c3c04d8954809b26c400a404b990e1fec677800312c200c46b6805f1a323364056894b000600c46b6896300be346405d80171afa35fc3f987f1110e012a022c02112c21eec076828a8083000c677895f12c200c46b68c8712c6017c68c8013022e1fcc30e8014805f0264017821f000e256a017cbbd0e910096103819300f60afa00cc2f1017d005e36180550081000e4b1802f04a625940508019000600944ac82030002255401e8961002e23cc4ad401792ca1afc16c895f00da1f4c00b895a805f000c000843312a9006600c81290002000c2198954804b001c4ad40038006256a00cc019000e256a00cc0450032259c17e804d12ca0f6c000895b12c2258c00182030506282438e86bf004a086c0bc89430a061c2c04f803d12a900961ed801912ce0bf44ad8963050628244af89590aa201344b2871d004a256c4b18003005e2552012c9570156033433480d901b500664b180010406255402f803d0866097412f83db013601344b282e70032256c00380d711e6024c06f8024809b258c0698954808b01144ac800712b501164b1804505ce2552022c96312be0f6c4ad80030406000429280a101860aec007c95d0a16003a017c001011610ca00fc187003d009610a800107b6258417382030136018c35f895912be1544445813d004a09a410d809f12b500964b086bf05ba25644ab82eb100610a401786730cca118c3458717051a1c6c473876f08c9007e0a58052802f255c29c89570cd20baa009c01312ae005c2a28077012d005e00b89670042004c4ab80c712b500560328aef0029005e0098957111a151401089610d7e007c492891f002e0314129895b0cd223cc06e8477016217e200bc0250042258435f89e10026255c00b8020804b00940098957004201fc4ad4025803e2bbc01089610d7e004c4ab808f03f6256c3348023146e079c06e401792b62b3c3348016803f007c0128963002600044aa896112ae151417b888d00421d4401e820710f2256c003802302ee28dc4ac85750d9d00964ad801312ae223401089610d7e115c2a282f70cd223cc51b8acf01b9007e0098957004a256a00bc8f301b9004e4ad807312aa000400389590aa2004c2df8687002e336400f40178006026c4b18b0f002e) (ReplayFast.packedGroup 5 0x1e1404d8954803f004400782530006002407580ed12be00c44b380050782257434385510042258c02f8001012a047c45a8321147a255200ec02312b50046001895f0062259c00283c112ba16fc4ad400f8022000c00588a312be25840188967000a0f044ae88ad0042003c3dc87b30a6233645ff8c87001203ac0228aeb0cbe020c1f98c9d0d0e14cc677896300be3464000800d11da27445658a430e0a0ff400b8a970f6226ec1a0801905e21fec027401987822f4c1e3895f0006004c0008783177e001c0a48023170229f433c8aa2802f000c01087b30f72257c0188967078225744b180130c3a0184132400f8006257c0188967000a0f044ae800f0b7e256a007ccd90006258400486eb00421214007895f0062259c00283c101d603b404a811f0d7e222c3a1895d0d0e0f1c2a884310366184c4ad836100690046001895f0062259c00283c112ba16fc4ad400f99de000c010853317fe321c4af89610062259c00283c1001203ac0228aeb0cbe020c1f98b6f0a0a23b44e88acb0e0a0ff464e8a4312ae257434383c71ada258c02f8d19002600042438a290c3a255454b88530f6226ec1a080bb158601d44ad85bf0ea60042004c00312be00c44b380050782257400485bf12b500260078003001632744af89610062259c00283c112ba1a1c5e983c70aa233bc010888b190e258c0098bff0002005c42d801915d6197c04183f3001a256c47689d1000e14ec3a98149159618745218705007e33bc00180311ada321c4b1805f1a3200845ff800112aa2c0442982e7162a00dc66c82f10ff602b455480088033258435f8a57004e12ec2184017801e000c00588a3115a257c4b0803112ce00141e0895d12c6017c0008ad1161e256c2a88021003a23cc2e8805700e1003e001800b114622b44af89610062259c00283c112ba1a1c1e3855100421afc445896300be2bbc4e482f711762664051878b001e03c4244818f0c2625540e682e712b60074012862101a228fa007c96112be000c2a88aef0062259c00283c112ba01c44ad400b92be000c4b0803112ce00141e0895d0d0e0f1c2a880210d7e222c4b1805f0002003c00b8aef13920bdc43c800b040e1bac2ea84890e4e22ec0d9818f12aa0e4401e82d90d7204f422d4017801e257c00189610062259c00283c112ba1a1c1e3855100421afc445896300be00044aa809b05ce2c5400b895b11e616fc3a981490a22036410a8359147618a408e81331442154c3b08561124a124a004c0750011005e4b082c9027a081c031400f92aa2ffc643800312be25840188967000a0f045e980210052003c32f808307e615443f0800b124a)) (q (ReplayFast.packedGroup 2 0x256a000c95f001200745ff8c870006257c4b0803112ce00141e0800901d60114575865f01060fcc000800b0022003447689d115961c1400788a3115a32744ae86870aa233bc6b6805f1a32004c010801f0f721ecc00b853100320bc4011878b131a06a44aa80c11592356c00a402384a60004167896300be) (ReplayFast.packedGroup 1 0x12be001c000895b00060014004400180022d72004c0010b59001e0008076800b000400d400384ae00060008959000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x82000804000000000004000000000000010084010000410000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x82000804000000000004000000000000010084010000410000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x82000804000000000004000000000000010084010000410000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 58, 76, 86, 91, 100, 158, 206, 215, 229, 235] 0x82000804000000000004000000000000010084010000410000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j3.mp hpred)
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
    exact (j10.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 114 ≠ false
    have hv : Q7.OrbitH7.ext p d 114 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
