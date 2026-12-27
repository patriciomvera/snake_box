import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de39c53867)) (.fork (leaf 0xfa1b43284d) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x820e41a819) (leaf 0xc758730c)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x640a813024043084)) (.fork (leaf 0x1b22e44c889) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12f82e)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x19623c45883) (leaf 0x148689510))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe25bd24e)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x17e2dc4f897)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0xf61742d84b) (leaf 0x114621440)) (leaf 0x1ea3746c8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1e23b4758ad)) (.fork (leaf 0xf21dc2b837) (leaf 0x141852))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd65a5348)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xde19c17827)) (.fork (leaf 0x17e27c4781f) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x109e0c416)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x112a23)) (.fork (leaf 0x340580a012223846010) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xee5d53a8)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x11b806)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x122e3e272)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 12] (by decide)),(prev h 6 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 28 5 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(prev h 10 7 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 25 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(conC h 8 (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(prev h 17 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1e23a473869)) (.fork (leaf 0x1e61ec39863) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xcf597242)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x7a0d40e815)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x22c2581b01e03005c09006) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x19e27c4888f) (leaf 0x1468dc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe75c7250)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x1de3ac678cb)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xc217c2d857) (leaf 0x11ae2e26e)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x20220438841) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0xca15424845) (leaf 0xdcdb2362)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844f821) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x134838)) (leaf 0x1a233464851)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x7)) (.fork (leaf 0x1aa2d44a815) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1a214427849) (leaf 0x12d82a)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc05792f0)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x12a64d276)) (leaf 0x1ea39462865))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 15, 3, 27, 75] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 15 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 30 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 12 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 112, 16] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 4 5 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 34 7 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xde1ac2782f) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xcb58f240)) (leaf 0x1e22c457891))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1322240c809)) (.fork (leaf 0x17627c4d893) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x1005f93f0)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f23d4798b5)) (.fork (leaf 0x19a2744888d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0x9e13425843) (leaf 0xe45c1380)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1da3ac568ab)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x11762726c)) (leaf 0x1be35c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1e23b4668ad)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x142854))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x12581a)) (leaf 0x1ee2dc53837))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x20230440841)) (.fork (leaf 0x14227c4e899) (leaf 0x185703604))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x10ce12266)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xf25dd256)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0xbc5712e0)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x126645274)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 22 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 14 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 29 4 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 26 4 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 18 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 3 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0xf21d432855) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xd2d9e33a)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x4207c0e81b)) (.fork (leaf 0x17e2844f897) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xb215c29817) (leaf 0x106605262)) (leaf 0x1a233c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x14224447889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xea5cd252)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xb355f2bc)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x11ee36270)) (leaf 0x1f23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x15224444809) (leaf 0x145683504))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdfdb824c)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0xde0c41782b) (leaf 0x2023f44087d)) (.fork (leaf 0x1c22844e821) (leaf 0x2bf))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x11161b434)) (leaf 0x1e6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x6704e)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12e8ac)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc3d802fe)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x13d84a)) (leaf 0x1de3a4738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 9 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 24 5 (by decide))⟩,(up h 103 [104, 101, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 16 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 0 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(inc h 31 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 55] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 27 6 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 5 5 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xe21bc3384f) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0x120890)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x12620c09803)) (.fork (leaf 0x17627c4e89b) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xfedf63ea)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x102115) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14968b514))) (.fork (.fork (leaf 0xb214424809) (leaf 0xe35bf37c)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x17e2dc578a7)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x115623444)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0xee19c2b837) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xd85a9248)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x720dc1a833)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0x10ae0e41a)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x10ea1b)) (.fork (leaf 0x1a625c49883) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf05d9256)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xb956b236)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x124e42274)) (leaf 0x1c237c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 22 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 9 0 0 (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 14 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(prev h 28 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 59 [51, 43, 27] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 11 4 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 25 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 18 3 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 2 5 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1d239c64869)) (.fork (leaf 0xea1cc32835) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x820f41a81d) (leaf 0xd159b244)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x151872))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x1318b2)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x3e83f07c0f51c83505a074)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x129822)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xb155b2b4)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x138840)) (leaf 0x1c23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x14624c41803) (leaf 0x144681286))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x12689c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x20238440861)) (.fork (leaf 0x1822844e891) (leaf 0x2b7))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x110619430)) (leaf 0x1e234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x5602c)) (.fork (leaf 0x16e27c4c897) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xf85e925a)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x11e88c)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x12c651278)) (leaf 0x3d0760e81ca38852064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 9 4 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(low h 122 [124, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 0 3 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 27 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 35 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x102a03) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021c437831) (leaf 0x13666527e))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xcd593242)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x1025fd260)) (leaf 0x1121cb)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x19a2b44680d) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xe65c5250)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x118e2a26c)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da3945686d)) (.fork (leaf 0x102a03) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xca13422843) (leaf 0xdbdb035e)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e821) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x10de14266)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x2023c470881)) (.fork (leaf 0x16a2744c895) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf45e1258)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0x11d80a)) (leaf 0x17a2b4558a5)) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x128649276)) (leaf 0x202384688a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(conC h 0 (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 56 [55, 64, 24] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 8 3 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(inc h 23 4 (by decide))⟩,(bitC h 36 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(inc h 15 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 29 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 26 6 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 128 [120, 112, 64] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 86 [85, 82, 94] (by decide))⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 34 3 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1ea1d432855) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xd4da2246)) (leaf 0x1722d459835))) (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1422741081d)) (.fork (leaf 0x13e26c4b88f) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0x108e0a264)) (leaf 0x19e32c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1a224446889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12a8a4)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xb5563234)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xce19431843) (leaf 0x1398c2)) (leaf 0x1c23746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x1922a444809) (leaf 0x146685508))) (.fork (.fork (leaf 0xce15c23843) (leaf 0xe0dba24c)) (leaf 0x3703e0600b91682a04c038))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x17e2bc4f88f)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x11361f26a)) (leaf 0x3a43686b0d41a630849052)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x79072)) (.fork (leaf 0x1422644a889) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfbdf025c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x11f88e)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13065927a)) (leaf 0x1ee3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 10 4 (by decide))⟩,(up h 90 [89, 92, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 25 3 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 1 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 13 7 (by decide))⟩,(low h 92 [90, 96, 84, 76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 28 3 (by decide))⟩,(low h 105 [106, 107, 109, 97, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 21 5 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 36 5 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1ee39c53867)) (.fork (leaf 0x2d83b03e0700da1a82602c) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xc8589310)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x13e2744d893) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xfe5f525e)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x19626c45883) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe2dbe37a)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x15e0fc1780f) (leaf 0x17e2ec4f89b)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xf617c2d81b) (leaf 0x114e22442)) (leaf 0x1ea35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1da3ac728cd)) (.fork (leaf 0xee1cc2b837) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x124898)) (leaf 0x17e2e45b8b3))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1ae15c29847) (leaf 0x10a60d418)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1a625449883) (leaf 0x159eac292))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12b826)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xb8569236)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0x1ca19422825) (leaf 0x13a844)) (leaf 0x1fa3746689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(low h 54 [53, 56, 62, 38, 22, 118] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 22 3 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 87] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 45 [47, 61, 13] (by decide)),(prev h 28 6 (by decide))⟩,(up h 106 [98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 91 [92, 89, 95] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 107] (by decide)),(prev h 25 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 2 3 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 50 [34, 18, 114] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1f23a4738a9)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x122894)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x13a2540e815)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x103e003fe)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x15e27c4788b) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe7dc8250)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x11be3026e)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1de3ac738af)) (.fork (leaf 0x14622c41803) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xdd5b3364)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xbe16c2b853)) (.fork (leaf 0x1c22844e899) (leaf 0x2b3))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x10fe18268)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x4e01c)) (.fork (leaf 0x10e195) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xf75e725a)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xc157b2f4)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x13c8c8)) (leaf 0x3d0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 23 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(inc h 30 6 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [41, 43, 45, 47] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 27 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(filled h 13 (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 20 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 4 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1de1bc3382f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x121812)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x19222424809)) (.fork (leaf 0x17627c4d81b) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x1308b0)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x19a2b44e88d) (leaf 0x14c691520))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x1288a0)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x117e2826c)) (leaf 0x1be35c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x1da394668ad)) (.fork (leaf 0xf61cc2d83b) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xdb5af24a)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xda19426845)) (.fork (leaf 0x1822844f89d) (leaf 0x1568fc))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x10d613266)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x2023fc70881)) (.fork (leaf 0x16a2744a893) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12c8a8)) (leaf 0x19a31461845))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xbd5732e4)) (leaf 0x17a2c4568ab)) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x13b846)) (leaf 0x1be33c4f85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 29 5 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 12 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 26 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 128 [127, 112, 64] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 98 [97, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 3 6 (by decide))⟩,(up h 86 [85, 88, 94] (by decide))⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0440680b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0xf21d42a835) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x123896)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x13e26c0f81b)) (.fork (leaf 0x14227c4781f) (leaf 0x1528f4))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x107607262)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1a224447889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xeb5cf252)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xb4561234)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x11fe38270)) (leaf 0x1c23746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x2023c4768e9)) (.fork (leaf 0x15226444809) (leaf 0x145e84506))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xe05b924c)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x17a2b44e88d)) (leaf 0x16629c51883)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x111e1c436)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c0f817) (leaf 0x6d05a)) (.fork (leaf 0x16e27c4b817) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xfb5ef25c)) (leaf 0x38c358670c818e30843046))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xc4d82302)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x12f65727a)) (leaf 0x1de3a473867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 38] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 24 7 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 1 2 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 81 [83, 89, 65] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 27 7 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 47, 79] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 21 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(prev h 5 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 36 3 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xe21bc2782f) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1721e41c835) (leaf 0xca58d240)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x18620c21803)) (.fork (leaf 0x1762744d893) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xff5f73ec)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1f23d4798e5)) (.fork (leaf 0x15a2744688b) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xd216424809) (leaf 0xe3dc037e)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1ee39c5b8a7)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1368bc)) (leaf 0x3d06e0d81aa34862094))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1da3ac6686d)) (.fork (leaf 0x1021e42c839) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd95ab248)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1722d41c835)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ae1dc2b847) (leaf 0x1338b6)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x2023f47a8ed)) (.fork (leaf 0x1a626c49883) (leaf 0x14a864))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf15db256)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xba56d236)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x125643484)) (leaf 0x1c237c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 60, 92] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 22 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 14 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 11 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 107] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 126 [128, 122, 118] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 2 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x1de3ac658ab)) (.fork (leaf 0xea1cc2a835) (leaf 0x1408d0))) (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0xd1d9c336)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x105e04262)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23dc798e7)) (.fork (leaf 0x19e27c4780f) (leaf 0x1478de))) (.fork (.fork (leaf 0x19a1742884d) (leaf 0xe95cb252)) (leaf 0x1822fc5789f))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0xb255d2b8)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x11de34270)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1de3ac6786f)) (.fork (leaf 0x18628c41803) (leaf 0x144e82502))) (.fork (.fork (leaf 0x102145) (leaf 0xdf5b724c)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023c440871)) (.fork (leaf 0x14227448821) (leaf 0x2bb))) (.fork (.fork (leaf 0xc21642b819) (leaf 0x110e1a432)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x5b036)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc214426849) (leaf 0xf95eb25a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xc357f23c)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x12d653278)) (leaf 0x3d0760e81ca388620a4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(up h 117 [119, 101, 85] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 94] (by decide)),(prev h 9 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 24 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 95 [96, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(prev h 0 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 31 3 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 119 [117, 103, 55] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 27 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 20 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 5 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 35 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1d239c72869)) (.fork (leaf 0x1e61ec3a873) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xce595242)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x17a2744681d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xea1742a845) (leaf 0x102dfe260)) (leaf 0x19a32c6284d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1ea3cc72875)) (.fork (leaf 0x19e2444788b) (leaf 0x14d693524))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe6dc6250)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1a233c668cb)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x1378be)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1e23bc758e7)) (.fork (leaf 0x2022043f841) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xdc5b1360)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xa213c2684b)) (.fork (leaf 0x14227c48821) (leaf 0x1578fe))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x10e615266)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x5)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc214427849) (leaf 0xf55e3258)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbf57723a)) (leaf 0x1da2c4568a5)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x12964b276)) (leaf 0x1da3a4728c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 8 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 78 [70, 94, 14] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 34, 58] (by decide)),(inc h 23 5 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 15 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 64 [63, 32, 128] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 26 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 4 3 (by decide))⟩,(up h 86 [88, 82, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 34 5 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1ea1d42a835) (leaf 0x13be70280))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xd5da4246)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xea1941a825)) (.fork (leaf 0x1be27c4d81f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0x10960b414)) (leaf 0x19e32c4784f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1a228448889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0xed5d3254)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xb6565234)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x121e3c272)) (leaf 0x1ba3546689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ea3cc698b3)) (.fork (leaf 0x13623445883) (leaf 0x1448d8))) (.fork (.fork (leaf 0x18e15c27847) (leaf 0x12781e)) (leaf 0x17e2f45d8b3))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x1de33c5788f)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xf617c2e85b) (leaf 0x113e2043e)) (leaf 0x1ba35469855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x610a212422843084)) (.fork (leaf 0x1722844c889) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xfc5f13e0)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xc6d8623e)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13165b27a)) (leaf 0x1ee3bc738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 58 [42, 26, 122] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 10 6 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 79 [77, 111, 15] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(prev h 25 4 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(inc h 1 6 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 121 [122, 105, 89] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 99] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 93 [94, 95, 89] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 45 [46, 47, 61] (by decide)),(prev h 28 4 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 21 6 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 6 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [119, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1ee39c638a7)) (.fork (leaf 0x1da1b43284d) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1721041c835) (leaf 0xc7d8830e)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xae15429813) (leaf 0x12f8ae)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x15626c45883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xb212423809) (leaf 0xe2dbe24e)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x15e0bc1380f) (leaf 0x14227c4e89b)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x114e2226a)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1fa3b4758e5)) (.fork (leaf 0xee1cc33857) (leaf 0x1418d2))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x124818)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xee19c1b827)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x154878))) (.fork (.fork (leaf 0xae14c23817) (leaf 0x10a60d264)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x2023e47b8b9)) (.fork (leaf 0x16625449883) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19e13c2380f) (leaf 0xeedd63aa)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xb7d68236)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xea19431845) (leaf 0x12363f272)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 92] (by decide)),(prev h 6 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 87] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 28 6 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 25 6 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(up h 124 [123, 128, 92] (by decide))⟩,⟨(up h 73 [74, 65, 89] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 7, 103] (by decide)),(prev h 17 7 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 2 2 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1e61ec39853) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x820f41d835) (leaf 0x122814)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xba1540e815)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1035ff3fc)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x101117) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x19e2bc4888f) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe75c738c)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1ea3cc6a8d3)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x11b62f26e)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1de3ac738cf)) (.fork (leaf 0x12622c41803) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xca15426845) (leaf 0xdd5b324a)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xb215c2a853)) (.fork (leaf 0x1822844e899) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1348b8)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x87)) (.fork (leaf 0x3283505a09812a24842014) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xc214427811) (leaf 0x12d8aa)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xc0d7a2f2)) (leaf 0x1da2f4568a5)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x13c848)) (leaf 0x3d0760e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 23 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 0 (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 15 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 30 5 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 12 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(forced h 2 1 (by decide))⟩,⟨(low h 74 [73, 76, 66, 90, 106, 10] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 4 6 (by decide))⟩,(up h 86 [82, 94, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xde19c2782f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0xcbd9031e)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x15222414809)) (.fork (leaf 0x17627c4d88b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xb615c29813) (leaf 0x130830)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x19a2b44888d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x128820)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1de3ac578ab)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x11762744c)) (leaf 0x1ae34c63857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x12589a)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xba15426845)) (.fork (leaf 0x14227c4e891) (leaf 0x15687c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x10ce12422)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x13a2644a893) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12c828)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xbcd722e2)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x126e46274)) (leaf 0x1fe37c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(prev h 7 7 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 29 4 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(prev h 26 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 3 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0xf21d432835) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x123816)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17e2844f88f) (leaf 0x152874))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0x106e06262)) (leaf 0x1de37c688cf)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fe3dc798b7)) (.fork (leaf 0x16224447889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xeadce252)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x11a804)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0x1021842e851) (leaf 0x11f637270)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1de39c678af)) (.fork (leaf 0x19224444809) (leaf 0x145e84286))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xdfdb836e)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x2023fc4087f)) (.fork (leaf 0x16629451883) (leaf 0x63e))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x111e1c268)) (leaf 0x1e635469893)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x6a054)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xc214426811) (leaf 0xfadee25c)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0xc4581300)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x13d8ca)) (leaf 0x1de3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 24 6 (by decide))⟩,(up h 103 [104, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 123 [121, 127, 91] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 31 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(finish h)⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 27 7 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 21 3 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 5 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xe21bc3382f) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xc9d8c240)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x14620c11803)) (.fork (leaf 0x13e2744d81b) (leaf 0x14e86c))) (.fork (.fork (leaf 0xb615429813) (leaf 0xff5f725e)) (leaf 0x19e3346588b)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x13a2444688b) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe3dc024e)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de39c578a7)) (leaf 0x1ca2b452825)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x13683c)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x13e675282))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xd8daa248)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1558fa))) (.fork (.fork (leaf 0xbe15c23817) (leaf 0x133836)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x110a1f)) (.fork (leaf 0x16626c49883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf0dda256)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xb9d6c236)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x125643274)) (leaf 0x1c237c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 14 6 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 82 [86, 114, 18] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 11 5 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 11] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 18 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(inc h 2 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x1d239c54869)) (.fork (leaf 0x1ea1d439865) (leaf 0x140850))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0xd1d9c244)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xbe15c0f817)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0x105603262)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x10e1f5)) (.fork (leaf 0x15e27c4780f) (leaf 0x14785e))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1298a2)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xb1d5c2b6)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x1388c0)) (leaf 0x1c23646a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1de3ac678af)) (.fork (leaf 0x18624c41803) (leaf 0x144e82286))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xdedb624c)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xd219c32863)) (.fork (leaf 0x1c22844e891) (leaf 0x2b9))) (.fork (.fork (leaf 0xc21642b849) (leaf 0x110e1a268)) (leaf 0x1a233448851)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x5702e)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf8dea25a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xc2d7e23c)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x12ce52278)) (leaf 0x3d0760e81ca38862064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 9 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 24 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 57 1 0 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 0 4 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 27 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 20 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 5 3 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 35 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021c428831) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xcdd94242)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ba2f45089d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xba1642a815) (leaf 0x1025fd3f8)) (leaf 0x1a23346588d)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x15e2444788b) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xe65c5388)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x1de39c678c7)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x13783e)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1021f43d85d) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xca15422843) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xde19c27847)) (.fork (leaf 0x14227c4c821) (leaf 0x15787e))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x10de14426)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x20238460881)) (.fork (leaf 0x1aa2744c895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf4de2258)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x11d88a)) (leaf 0x17a2b45588d)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x128e4a276)) (leaf 0x3846f0dc1b034050060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 56 [64, 40, 24] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 8 4 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 23 4 (by decide))⟩,(up h 102 [101, 104, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 15 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(prev h 26 6 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 128 [112, 96, 64] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 86 [85, 94, 70] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 34 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1ea1d432835) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd55a3246)) (leaf 0x16a2cc52835))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x14227c1081f)) (.fork (leaf 0x17e27c4d81f) (leaf 0x153876))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x10960b264)) (leaf 0x1be33c6584f)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16228448889) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xecdd2254)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xb5d64234)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xce19431823) (leaf 0x12163b272)) (leaf 0x1fa3746a8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1ee3d4798b3)) (.fork (leaf 0x11e23445883) (leaf 0x144858))) (.fork (.fork (leaf 0xce15c27847) (leaf 0xe0dba372)) (leaf 0x1101b9))) (.fork (.fork (.fork (leaf 0xde0bc15827) (leaf 0x1be33c4f88f)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x113e2026a)) (leaf 0x10d1d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x2102202402803004)) (.fork (leaf 0x1722644a889) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfbdf03de)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xc658523e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x130e5a27a)) (leaf 0x1ee3bc738c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 90 [89, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [77, 95, 15] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(inc h 25 4 (by decide))⟩,(up h 103 [101, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 1 5 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 121 [122, 123, 89] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 13 7 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 28 4 (by decide))⟩,(bitC h 40 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 21 5 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(inc h 6 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 36 6 (by decide))⟩,(up h 115 [119, 123, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1ce31c53867)) (.fork (leaf 0x10216d) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0x120810)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x11620c05803)) (.fork (leaf 0x13e2744d88b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xb615429843) (leaf 0xfedf625e)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1962ac45883) (leaf 0x14968b288))) (.fork (.fork (leaf 0xb212422809) (leaf 0xe35bf24e)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1da394568a5)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x11562326a)) (leaf 0x1ea3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1da3ac728ad)) (.fork (leaf 0xfe1dc2b837) (leaf 0x13de74282))) (.fork (.fork (leaf 0x1021041e831) (leaf 0xd7da8248)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1622bc1882f)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xee15c29817) (leaf 0x10ae0e264)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x2023e47a8b9)) (.fork (leaf 0x16625c49883) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12b8a6)) (leaf 0x19631c61883))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xb8d6a236)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x13a8c4)) (leaf 0x1ba3344e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(bitC h 53 0 0 (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 69 [65, 85, 101] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(inc h 28 7 (by decide))⟩,(up h 106 [122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(inc h 11 3 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 25 7 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(up h 124 [122, 128, 92] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 2 4 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1f23a473869)) (.fork (leaf 0xea1cc32855) (leaf 0x13866927e))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xd0d9a244)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0x5609c11803) (leaf 0xea1541a815)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x131832)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x19e27c4788b) (leaf 0x15069928c))) (.fork (.fork (leaf 0xba14426845) (leaf 0xe7dc838e)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xb0d5a2b2)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x11c63126e)) (leaf 0x1c23646a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1de3ac7386f)) (.fork (leaf 0x18622c41803) (leaf 0x1438d6))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x12681c)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xf61cc2d853)) (.fork (leaf 0x1422744c821) (leaf 0x2b5))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x110619268)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x4f01e)) (.fork (leaf 0x10f195) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe214427811) (leaf 0xf7de825a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x11e80c)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x12be50278)) (leaf 0x3b0740e51c431052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 9 3 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 1] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 0 2 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 30 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 27 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(filled h 14 (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 20 4 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 35 3 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1de1bc2782f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x121892)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0xba1340e80d)) (.fork (leaf 0x1422744d895) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x101dfc260)) (leaf 0x394368670cc1963084504a)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x15a2744680d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xe5dc4250)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1ee3cc5b8b3)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x11862926c)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1da3946686d)) (.fork (leaf 0xf61ac2d83b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xdbdb024a)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xea1942a845)) (.fork (leaf 0x1c22844f89d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x10d613424)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x2023e470881)) (.fork (leaf 0x1aa2744a893) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf3de0258)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xbdd742e6)) (leaf 0x1622b45588d)) (.fork (.fork (leaf 0x1ce1dc33863) (leaf 0x13b8c6)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 15 3 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 29 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(prev h 26 5 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 128 [124, 112, 64] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 3 7 (by decide))⟩,(up h 86 [85, 88, 70] (by decide))⟩,⟨⟨(up h 51 [49, 59, 115] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0440680b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0xea1942a835) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xd45a1246)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xf616c1d81b)) (.fork (leaf 0x17e2844f81f) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xbe1642b817) (leaf 0x1328b4)) (leaf 0x19e32c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x16224446889) (leaf 0x148860))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12a824)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xb4d62234)) (leaf 0x15e2b45588b)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x139842)) (leaf 0x1c23746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19226444809) (leaf 0x146685286))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe05b9370)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x1ba3344e88d)) (leaf 0x1662ac51883)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1358ba)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x72064)) (.fork (leaf 0x1722644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe214426811) (leaf 0xfb5ef3dc)) (leaf 0x1111c7))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x11f80e)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x12fe5827a)) (leaf 0x1ee3a4738a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 70] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 11] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 1 3 (by decide))⟩,(up h 85 [86, 87, 69] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 81 [85, 89, 65] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 21 4 (by decide))⟩,(bitC h 34 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 36 4 (by decide))⟩,(up h 115 [116, 123, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xde1ac3382f) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf60fc1e83b) (leaf 0xcad8e240)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x12222408809)) (.fork (leaf 0x1762744d88b) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xffdf83ee)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0x1f23d4798d5)) (.fork (leaf 0x15a2744888d) (leaf 0x1458da))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe45c124e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1622bc568ab)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x116e2626c)) (leaf 0x1b235c69857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1da3ac5686d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13f677282))) (.fork (.fork (leaf 0xc611421803) (leaf 0xd9dac248)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1ae15c23817) (leaf 0x10c611266)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1a62cc49883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf1ddc256)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xbbd702de)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x125e44274)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 61] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(prev h 22 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(up h 122 [121, 124, 106] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 14 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 29 3 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 11 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 26 3 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 3 3 (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1ea1d439835) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd259d338)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xee15c1b817)) (.fork (leaf 0x14227c4d897) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xb215c29847) (leaf 0x105e04406)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23dc798b7)) (.fork (leaf 0x19e2bc4780f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe9dcc252)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xb2d5e2ba)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x11e635270)) (leaf 0x1f23646a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1de3ac5786f)) (.fork (leaf 0x13224444809) (leaf 0x145683286))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xdf5b736c)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x2023e440879)) (.fork (leaf 0x1822844e821) (leaf 0x2bd))) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x11161b268)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x6604c)) (.fork (leaf 0x16e27c4b893) (leaf 0x14c868))) (.fork (.fork (leaf 0xe214426849) (leaf 0x12e82c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc357f2fc)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x12de54278)) (leaf 0x1ee3bc748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 9 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 24 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 123 [124, 121, 91] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 16 4 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 0 6 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 31 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 119 [117, 87, 55] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 27 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 5 4 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 35 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1e61ec3b873) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xced96242)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xde13c1780f)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x150870))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x102dfe3fa)) (leaf 0x1ba3346584d)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x15e27c4888f) (leaf 0x14685c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xe6dc638a)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1da3ac668cb)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x11a62d26e)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1e23bc758cf)) (.fork (leaf 0x2022043e841) (leaf 0x14267d284))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdcdb224a)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1822844f821) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x10e615428)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x85)) (.fork (leaf 0x1aa2744a815) (leaf 0x14b866))) (.fork (.fork (leaf 0xe214427849) (leaf 0xf5de4258)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbfd782ee)) (leaf 0x1da2f4588ad)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x129e4c276)) (leaf 0x1da3a4728a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 15 5 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 30 3 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 64 [62, 32, 128] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 12 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 80 [79, 96, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(prev h 26 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 4 4 (by decide))⟩,(up h 86 [88, 94, 118] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 34 6 (by decide))⟩,(up h 114 [116, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1e23b4758cd)) (.fork (leaf 0xf21dc33857) (leaf 0x13be704de))) (.fork (.fork (leaf 0x17e0fc1d82f) (leaf 0xd5da4346)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x109e0c264)) (leaf 0x1de33c4784f)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ee39c5b877)) (.fork (leaf 0x1a22c448889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde14427847) (leaf 0xeddd4254)) (leaf 0x1fe2fc5789f))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0xb6d66234)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xd219431825) (leaf 0x12263d272)) (leaf 0x1ba3546685d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1ee3cc698b3)) (.fork (leaf 0x19623445883) (leaf 0x148689288))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x12789e)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0x1ba3544e895)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x11462126a)) (leaf 0x1aa34c62855)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x2402803004003004)) (.fork (leaf 0x1b22844c889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xae15429843) (leaf 0xfcdf225c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xc758723e)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x13e84c)) (leaf 0x1de39c63867))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 59 [60, 51, 43] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 95] (by decide)),(prev h 10 6 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 25 5 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [87, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(inc h 1 7 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 121 [123, 105, 89] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 28 5 (by decide))⟩,(up h 106 [105, 98, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(inc h 21 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 6 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b0c5564f279dca2a92792cecf14993c8e7678a4a9e433b3c5244f1f9d9e291a78ecedb14553b5676a8a1a9e373b5450c4ed79dae2832765ced714153b7e4fe8edf1d9627ba78ccedf13d53c5e47186f49e2b237c2714f1391ba09aa788c8e101413c3e46e80869e1b0e5c47a4f0b84ce1b8c47b4f09916a3c1e37888089e0b239c04d8f03875a03da780c8eb0bfa25f42fd4eff86263a7277ec5930bf53bee13d82c49df303ec4734ef797aa2f5c77ac6f304fa23c2779cbb71d562ee2778c65f0cc2198c3328ea30ec61d9c4824eef831223aa776c8e711e201141668da701f53bae47380f71b3203f2774c86510c623ac02788f09dcf23bc1578da3056d38965118a251d8f137c04288f29d8313d404f88ec9d872aa47548aaa9da32b145638ecd8b3e23ac0a685a111d93b265708ae31d8b05ac47485bb11d53b4e5698eb115a93b8e54a8a9314ce24e45344e2394fa03bc53f4ee59dca2a3c53e8a7f1db23b9476e8ecf151e388c51e8a4d14be3b947678edb151e388c5488a7514ee299c5348a5b14963b8c51d4ed994a224d45294e2394fe29f4519892d14693b967728e231d9e293c76e8a411db228c476a8a211da63b147648ecd1da23b0c7608d711ade26c2760cec1137d3b0e76189cc9da33b444eb4ecd9d9a2792764cec913e93b167628a049da73b4c5094e239d9e3b7476d8ed51dae298c5328a5114a6293451e8a3f146628d45168a1b141a388c7658ec713da27bc4f489dd1c4a276a711c9fd13ee27e40788e229dcb3b3c76e8edb14f229ec5338a691dc2297c5268a3f1dc728ac511892514493b865348a6714a224cc5294edf9dbe276475289da9dbf3b1c4ee4e238a72239a767ca431d5e291276ecedb1db228ba76dcedb1dba3b3c7658ec713fe28044fc89ed13de27a44ee8e2313b53b7676b8a0e9db73b5450e4ed99db23b5c7698a109db33b5450f4ed7940e3ab45044ed5942a3a9c50b4ed39d8a3b3c5014ec59d923b144f94ec99d9a3b244f14ecd9da23b344ea4ed19da23b4c6b78d6d135d3b4e76089bc9da33b0c4e54ecf9d8a3b2c4f84ec59d923b144f04ec99d9a3b244e94ecd9d9a3b3c6b68d6b13593b3e76089ba9d9b3b0c4e44ecb9d8a3b1c4ef4ec59d923b144e84ec99d923b2c6b58d6913553b2e76089b89d933b0c4e34ec79d8a273c7638ec91ace35944d34ec99d8226d2763cec313853b167628ec71ad2359c4d44ec79d8226da762c9c51d8723844e04ec191ba26ca75fc00912e6002a75ec00912e2002a75dc00912de002a75cc00912da002a75bc00912d2002a75ac00912a2002a759c005122a001a758c0051226001a757c0051222001a756c005121e001a755c001121a000a754c0011216000a753c0011212000a752c001120e000a751c8e311be2402750c8e111ba23fa74fc8df11c623f274ec8dd11c223ea74dc00b11b6002274cc00b11b2002274bc00b11ae002274ac00b11aa0022749c8cf00153a46466800a9d1f231c0054e8d918a002a745c8c300153a2643a800a9d0f1f640054e858fae002a741c705000d3a0638180069cff1c040034e7d8dfe001a73dc6fd000d39e637d80069cef1be40034e758d92000a739c6c7000539c636280029cdf1b0c0014e6d8b5e001a735c5ad000d39a62d580069ccf16a40034e658b4e001a731c5a5000d39862d180069cbf15dc0014e5d8aea000a72dc5730005396628080069caf13fc0034e5589fa001a729c4fb000d394627c80069c9f13dc0034e4d899e000a725c4cd0005392626580029c8f13240014e45898e000a721c4c50005390626180029c7f12fc0034e3d897a001a71dc4bb000d38e625c80069c6f12dc0034e35896a001a719c4b3000d38c625880069c5f121c0014e2d890a000a715c483000538a624080029c4f11fc0014e2588fa000a711c47b0005388600384790009387e00384770009387600384750009386e00384730009386600384710009385e003846f00093856001846d0001384e001846b0001384600184690001383e00184670001383600184650001382e00184630001382600484610015381e004845f00153816004845d0015380e22d80089c0311340044dff883600226fec419001137ee1d980089bf30a340024df7851600126fac289000937ce14380049be30a140024def850600126f6c281000937ae13f80049bd3094c0004de784a200026f2c24f0001378e12580089bc309240044ddf848e00226eec15f0009376e0ae80049bb3056c0024dd782b200126eac1570009374e0aa80049ba3054c0024dcf82a200126e6c14f0009372e09780009b9304b40004dc7825600026e2c1290001370e09380009b8304940004dbf824600026dec0b5000936ee05980049b7302c40024db7815e00126dac0ad000936ce05580049b6302a40024daf814e00126d6c0a5000936ae03680009b5301a40024da780ce00126d2c0650009368e03180049b4301840024d9f80be00126cec05d0009366e02d80049b3301640024d9780ae00126cac02f0001364e01680009b2300ac0004d8f805200026c6c0270001362e0028025000d36260028023000d361e0028021000d3616002801f000d360e002801d000d3606002801b000d35fe0008017000535f60008015000535ee0008013000535e60008011000535de000800f000535d6000800d0005) (ReplayFast.packedGroup 6 0x202c4cd880ea0330e9447a50178b0215e2807c75d201d405668f8eb91a41404e63d836918f940466778cf1105220ac751500f8aae1f6a806c695046a3e9a805c10111cd40264778437087a23dc2c28ea31fea1b643f5500591ce24a407d4fef8b7220d27dcc8ed0b3a22dc4044ec1813a3b044734fd5989e318a803c5b910d61c2441a5003996e3adc65c4fff9a7e3ffa7f0cfe111f2115447a500191ce08ec07d4e618cba23b27f0c8eb1fc223a401a88ef006623946d18da1006e36446c98d8d1b1e3ab47528e6111e23e3c7c990010592105c77a884b1e2620dc41c85bf0e1e3a7c47a84552006134c7208e43110222dc47682351f463ec47d38ecd1cd2401a801c03311ca3a947568d8f1b1a364c01b8da31b3e00d47f088eb2006398480088ef11e20b2420b8f9311d2212c41c870f106e16fc74f85051f1e3bd47608fd5047e08d47dc88ed1fde14a445b8551200a2042803ce771d4540167fa8ea29cc3363c6c68d91006600dc6d08d9f006a3f848018ec111d23f347dd80f31f723f6a734ce691cc22032801c8eb11ce08ec07d500191e210441644e779cee3fd44064fb59f6a35227ffcfb51a8d3f7e7ef88f29ffb205c40a89049ff71f541d788f09ff316cc2cc8f7a9fef22c445689049fe33fc42a44ff591de3a0474187209fe7239434a85090a4939de4778e771cf21c827f8c9790a953f9e1348fe69fdf23b445b85950caa39b44094fed916e16544044feb91621adc4694fe9901a202441288b112093f9e37088f69fcb23a42f48e670bcd39a673488e89e27170441b4e619cc223a27f0c8e9006a23bc7f08fd111ea0e944784fcf8faa12a47454fc79f8e23b27d7c50509a13f8619f83371f9a23ac7f080f51d823ebc474803511de00cc4728da1006e36446c68d851b0235e46ba88f506fa0e944788fcf046a3f6c78887bd014623cc1928019064e09b47894fe3884e1092734ce6b1cd21792789c8ef12ae23dc3708f129fc324ac4734fdf864a255c1934f639d463d8c38386cd0e4d3f7630185fa9f8b180c30389049e1f33bc1f18cf09fb334cc21c8d349faf23bc391899d0e413ed66a18ebb1a893f6e47288ef1f9a3f44475884b0e1208fc39288390e6a1ccc7454fb9806a23bc01988e51b26363c7d14fd38b3a20227eacfd51b1e36346c98d91006600dc01a88ef11d223946d18da11fa6363c6c98033006e00d447788e911ca3e8c7dc4fd39fa623c47c78f9305923bd47ed845711e93f6e4258867106e16e47d88ecd1f4620247d488b71f4e23b27eacfd511f13ebe7d78fdb006623947638fb511ce3f5c7ec803511de3b044748d811aea3f44475823f046a3c44051801901123c3c49388f5006623944738ec10faa3a2c01a88ef0e1223a4425803706fa0e0c7e287250e6a20e27edc8f1074a23d27d7c8f908aa23d2745ce8b11cd3f1647688eb006a23bc38488e70faa23a44258ec1006623946d080371b22363475287b90f7a1f147e28831107216fc436885f031a3b3419b83291f5e239c47789830a0a151474f87350daa1c9a7d7cf5d0a86155439a8faf0e4e1b547df4fd988ae23d2730ce611cc617927ebc8f511d236346c8803511de36847e983a511e13f5622a88f49fa73f347e78fd19f2e23d27e7cf6b10da3f2a7e6c45711e93f2e425870910713f2631b86351d3d3f1e45b859d0ca53ece3bb8fb29f8b239c28c851b0a913f0e477874b10a21c92745c543130615127d7c8ed1f5e194c7458fc1916624127dfc6330c623a7a7d4cfa911c93ee647286950a12148a7dac8e9006a23bc6d18da11b22364c6c6884b1f6a23c44958f8f1f260b2477a88671f7216e47c888f49f7323ac11d8fb11d9a3ee447c845511e93ef62e088369f73202445b809b11d93ed6474803511de3ed46d08d911b1a3ee447488eb04763eee477870910963dac43688389f473e8c47a4fb99f2e23d27dbce4b1d3d3ed622b88f49f671dd474f4fb1832223aa7d7c8ed0cba265c32a4fad8be6263c2fa4fab8e921d2c4824fa98a46260c2904fa78d463dc2780c5dd1e013e965b081f716c53e8e3de87c711e63e8617e83889f3f1b7444c87e29f3b39d474f4f9b91da18bc7ccc8b70ca53e5e22b884b0b7221ac7cac70910653e4e4788f8f12b60b227c8c45710ca20da7c7c2cd11e13e3631788f89f173aec2274f898272162c47b4f87847608827c2c8e90d2a17047c04f838da21c8a7c0c8e9092a212c2f34f7f852a0a4474e4f7d91da22e43294f7b9d5218ac2bf85789ef323e4315889f11053dde476813f03cd3dd647585990be53dce754857f0b7e15e27b8c1a304413dbe4a582209edb0d9c1b18ea09eb716cc7ad4f6b831623aa7b4c89f11460c827b3c8e5010208940734f6591f226544444f638e9a1d1c7514f618a4e23927afc79b0f3e3a8a7aec52b11c93d6e2cc85789eb323ac2fe898b0bed3d5e08281071d413d564a686429ea723b40f3894303c53d461ca88e49e9f1d144784e7f91e61e2473f878a9e9b0c2c1838e9c9e970b4c16c8ea09e93358c6b94ef39de62f0a7a3cef317813d167798bbe9e873bcc5de4f419de62eea769ced315bd3cfe7698adc9e7b3b4c56d4f3b9da62b6279cced315ad3b467688ad09e6f3b445674f359da22b32799ced115953cc67688ac89d873b0c55a4f2f9d862aca796cec315613cae7618aae9e53)) (q (ReplayFast.packedGroup 6 0x43a66c884ad11cd439e42390a0a1cb23cc7b690e391e60bf41c78328a1c3063c47550df8292051c47686af11d5437644b88911209436e4788293075641aa86cc86b209e20ba86bc86b11e1435647b8263086e0f22869c79d0f322412868c8f704be0f7c1e650cf89ba138447280e9122e039a866c8ed0136432e22490b89efb23b42798f7c9e4f16fc2e18e9e9c4708e412088ed0d7a239a770c1bb03723a72767c8eb0b3a363a76ecf891f753b6e1bc87a111e53b9616588f09e47173c2e88e9e9e4b3a942444ec38b96171c74f4f899f1223a26f3cdcb1bce3a72768c8ed0b2a198432b4ed386ca0d844814edf98560bac61650c5a18a3b7c7698ed11e5e2b0c7618f251e463b9476d8edd1d9e2a945498aa714a23b847118a5314a22a545498a23144a036c28b88e49c4728ac51f8e2314a6294454a8a93146628d4076852f11cd388e5268a3b1496298453a8e2315153c8e7918a5b1e4e3b8c5384f259e4e3b8c7928a75151a3b945534edf9d922bb2862caef15fd3b5e7648aea9e5f3cbc76b8ed5151a43147928a769daf2a8c76a8a8714fa29fc5508a9512762a4a76ad0c514e629c477090c99e42295a862cf211e462972790cf21218a432476a8ed7218e3b7a864ce251451431685a8a38a18f431c86288e713ee12b44fc50c791e2431c86288e713f212ac4fb50c791d627e402a89f6a18b27dc6c889f8a1872ea475a8baaa1832f8c7598be4a17f2fc485f8bf117e60a7447a50bf91de42fc5f888f5054a2fca85fc8f10e1a2fca85ed0bd11ce32b41d88caaa17b32ac7fd8caca0df23a483788f71a162164686506f9a1639a46864fd99fb234d482f8d329fb323dc7ec8d3520de34ca7eccfd911f13c766a98ebd1aa942ee6ad8ebf1ab93c967918a611e4a42d476e8a3c9e473c8c85d8e251e3942ee85a8a3a9c4b288c71288e50106289285cc1dd11d942de5b0820d16c542d65198ec1146942ce5498a950ada159c75150b180f201ba6e7c8eb0312373c0c550af9d4642b67578ea0a15723e444d8625110d42a62c985f8a14f1eec3da8904a1473aac14b90a2a1331d4484c50a5909220c2851c25904a9428641b89a11061427e26c8642a13b20a4408503791ca0e5c1c790371ec1426e67783e719e142663aa8ea2a12f211c41a50958a0e123424450938ee6135c26850918a623d82847cecd1d82193c0ee508d8a0a141c74f508b8e12211441a508985f2421e3a788eea10b3dd474f4e3f91d617dc7318e3f1d45420e47b87e713321fa2731c8eb1b1e398c2fb508185f60bc4750507b91da112483d907f91da3fd483ec0951d4141ee47681431ced41e663d8c7d20261ec4479507791f222044d188869dff0c3c77f507583ce23b2839cdad1b620742838c831132620e2837c42b20db417c47b506b91e23d2c75080451f2541a647c88b51101419e1a98def06b141962f488e8a0c71c2447a839511dd418647883ad00960b1282fc89d085e23e282ec5531d45416647782b71dce23dc1e883c91bee416282dc899111141666eb8ea0a0af14a447250559eae3a8401d80eaa0a705240ee5051834e01ba827c7130e2a3a7a6c8cd9100a223aa826c3df07c23a82825c0c1018a3a72824c7610ed63a8a823c78911e53ee63f188f69cef07b40f24ff583ba078c6e8903d83de3a827e1c84b108e213c47b8263055d3d8e677881d19e13f6e3d687b31d453eee0e8892103a93fb621c82690fc20f2a734c403109a23ba6c7c5f311d53f8e1808fe29b23014c25788f09fa32d840fe8b629fc315bc2b88904a07f135c2914d8d8c3218744824d939b2623e422a88f49b2723a401a88ef1b46364c6c6903f1fc23f347e888f10592212c2dc886f106d368669d844b1a793f867f0903f11d200d4477803311ca368c6d080371d5a36446c98d8d1b1e3a944758fcd109639a480688ed1fda363c6c8803311ca23a44758ea51b1a364c75680371b42368c01a903f1fc23f34734900d11da1a8434d88ef1096360c7dd870904763e8c47a84551fb63d8c2778fc320793fb64788f8f1f260b2420b8ef5116e20e441b88091fda204438785bf1d9a23d47df8e9f1f6211542828fa309de08fc4408ff50cb2390c7518e550a5139a647488ef109623ac4728e6911d23f2c4774e6991e23e3c7c982c9082e3bd441c8e69106e1c3c2df88f51d3e11547d18fa91c82134c72188811d4622dc73b88ed1d9a08d47d84fe191d200d4477884b1fc2115c47a4fd99a6634d47ec88a111e53f866c78d8d1b3e40fc8158fe111ce03ec49488e9006a23bc6d18d93200e23c47c78f93059209f44378fb89f5717ec4bc85f89f831e943d18ea2a0331c3c418503fa07e40644784fc391de1c247e187250e923f044759027107220c4444886d10d217542ec818d1f563b343358e8d0b61411636986d511ee410e21b8320a08324fc0c6503f806a23bc47a88e908ae3f2a7b1c8ef0e1213a42778f63207b3a7c2df88309f97218c7e5503b903e208c4824f639ec623ba81ccfb3110140de26d88f2a06b0b24478503396322cb2818cb6103e62d8a817c5550aae3fda7ccc8ed0b2a3e6280ec59b203940b64bd854ca05703fc47350299c82396c74f502791de39c473a8722a04b23b435c84ef0c663f1a7e0c8af1f81408e4728e551ca61482810c3ed1205407e4758fb112823daa80ec8b72037) (ReplayFast.packedGroup 6 0x484c76b8f3f1e6e3cb47978ac0a4273cec57e52119e762bea7a4cd4d1e913ed66a08fb49fb334c47ec520f9a5e3f6288ccd2d223148366959118a02b342480a520b9a0e4052863cd05218d42f668190c69e33340478c4ecb99523b2a78dcca71e35400e6529003217a32c2801d00319794826634920798aa48166229203985e43e660c8ef7a17e300a795cbd31e553cce5e88f329e6b2f3c79a50c197963cf285fcf41217e43045e48ef717b143068608be6a17f42fc5fa4ef397323bca7a3cb971e8d3d165ca8f44a1872e447a14f41a4023d048618b8f21f22e7a861d0c3175948065bc91ff96ca47f65a791fb967247e659591f7962e3ca65828f319d922bca79cca9921693b268378ec91e723cc455d8a971e513b267648ae4a0df2a0478eca5514d53c7e4f48f1ea177279c78f4f499e9242ec78e8d58a17742ec6b04f499e9241bc78e8d56a0df42ec6af5015a02a34748378d12a02b405469350c7a18e346c8378d10a18f40546924f199e3234648378d0e9e3340546914ecb9d9642f465a4ecba006330278dcf1b217a32ca78dd003197d389671290bd195d38968018cba9e573cac7128ef717c138968608bee9e5742fc5fe4f339e663cac77b8bde9e5743045f64f33a17e2fea79acf351e663bdc5ee4f33a1822faa79ad0bf17f13cf679e8f351dee2f6a79ad0c117d13cf685f8bf69de73bcc79e90f9174d3cf68618bb49e8f3d1c79e90f917493cf68618bb29e8b3d1479e90f917453cf68618bb09e873d0c79e90f917413cf68618bae9e773cec79e8f2d157e3cd279dcec915d142d685a8f3b1e663cac55e50b59d922b9a78fcf1f216a389478d8ecb1e32431a8fac497222e23928f9cca11e1a327a7fdcffb0762239a848c8e50e2642348278ea709ae1dcc84884d0a3e3367c47781071b4e046447282b11e1a149a84acf27209e3a7c25390949feb3fd447650f398f631f483c90f2a13b1ba484e50a991d618048544f9590963e52849cea7212547be753850521253f8e47c894b1fc547b67529094a02f3aa480b51eb9d4e026403750519d4e414282dd05b11f139de476813f1ced47a67558259077209528f3ceb70f521f6a8f2cea700ee0c0c0374feb9d52058c0a38130a07f2394286903e9f5f3a9c7d74fcf9f9e239a7d3c6951f4d3afe75f8feaa3c7115c41b51e19082217441a4f71844a3dc28efc8f91136220a7adcea91eb542c60668ea7012e0c0c0d590b0a3bb2394292897f1eb94016802902aa3b73abc05b51d98bee23aa8ebc5fd11d5475632d88eca3a7195c47651d18cb223b28e7ceb50d8147362fc88eaa39717ec47551c98bda23a28e3c32111e5471675586ca9d733ae443b51c38fca23da8e0c74111e146fe07388e4a37b0e2447a51bb8a4623928dcc52111c946de29288e4a36b3abc2814f119d823c428d9ceab04a946c63c588f2a35f3ab426051ad9d6e1f6a8d5c72b11dd46a639488eea34f1d0c47851a5879223da8d1cea90261468618f88f2a33f0c8c479519d864a23ca8cdc32911e5466675b83b4a32f0c9c47951959d4e01ba8c9c0e311c9464607288e4a31f0abc477518d9d4a00c28c5c18d11d54626759828ea30f0f4447b5185878e23da8c1c3cd11ed46061e588f6a2ff0f3c47b517d9d6205828bdcead00d545e67548578a2ef0784476517583c623b28b9c1df11d945c675a824ca2df0794476516d858e23c28b5c2b711dd45a615a88eea2cf0ac447751658fce23da8b1c7e911ed458639088eea2bf179c474515d8fd623da8adc72311dd3af675e88d0a2b31c9c4775157859e23c28aac2c511e1454e44288f8a2a3221c47c514f9d7e234a8a6c88111f1452e44488f8a293220c47c514781f2239a8a2c0f711cd450e2a488e6a2833a9c268513f8a86239a89ec54b11cd44e62a288e6a277151c47350c991d216e442585ea9db323dc42a905f1f71445e01e88ef093223a2796cf2d222e2a7454f8a9515263b8c76c9117153a3b8c5498a95153e15644738a7f150629b48648a5101aa294a76cc8e5021a29f45418a6d21923b565288a53019623d288bd1171daa29fc53e8ed91daa29f489d9117227243245378a551e3e42d47128f1b1d96431c78c89e7123227a289dced514fa445c4728a6914da44e48644ed994ce29b476c90c8a273294405f8a529f8331ec7e08c7ca26f0d647b6836506c206640ce8902a26b23e445b862f20ed44ce06880cf1d3944c6472869309ba3d82897c61b1ebd3fce47284951fe544b64738243009203da895cb130c122c52894c2fd1eda0caa7cfcf9f11ed449e07e88e6a24b23ac3008efc9cc723ac7ac8e630c0a3a8a891c7a90f5e2412890c8f1058a0b24137911f9b4e3a8288ec865223720dc4cf882ea18f431c4fd4ed59daa2a1a7eccfd91a7144667ec8d36a22f3b545444e259c4a289a85ad0b5146d445642e8836a1af0a6414e829321ae20ba889c8ed0136090c85c51118e4a23ba887c0d703564412886c1d3127a075a885cd1510ce345a884c1371bba0752883cc2b05b630b2882cea7061642c2881cb610cce2d8a880cc7b0f4231f287fcb610cd22d8a87eceeb1d4143ee47782af1be20ac287ccb9d1c462e6a87bcb6f16e22d845b18b55129e2d3287acc2b0e9e30b2879c7ab120943c632988eca1df0acc47750ed91de43ae15b8917056537066e08dbf1ddd))) (q (q (ReplayFast.packedGroup 6 0x33da99ec6db1d454cee34e915ea6733c7c85d8f3120663ca48958b02a66f0b5416b8902a66b3d2c1389156a66701ec0f781d6a663189431488ed036e08d4110532f982e23c461c8c3b265b441c60f8bff18113e8647a83911f414cae589861911d14ca666191f3199e23dc60b88f11816307c61d8c4d18be31cc6438c971e36332466b932519a6331c8018c93190631bc62d8c4b264f30d461b910717fe48fa992d10b19d24bac91b920f217a4c8e7da9321a41a3ffc98c531f9e4620ba98ec7070e163a7a929c84b25454ae622a90769edf3dbc83b52a78e1220d2862c84510714c5e85d8aef262e431285dcab71f122ae278fc8e91e3e47d485d52b7a56e23cc95392b911dd47ce6508c9f263647cc92988eea6374bcc47253199aa23d2298bcf3b24254c567258e47227d4c4e96c927f1d414c4620a840f10714c3e36686e523894c3654a810d152539ee73d880ea5434a84475530b9d3e166c7b94e31a28638c489f530991f222e48a9529391da13a494953078aaa155c482530591e63c2c26e9046a607364c020918c9f5f13bc7d7530191ca1a7424a8fa8a5ff215c97d52fd91de213488852fb9cd223da97ac25b25e94be6478886b0952470273ed1111cfa456a97bc8eb009a23ac209814b02ce3bba97ac27723654bce97987c7073a23ba979c7c311e53a2e47384f31d153eb67d688ea9cf739ec40451d791d618042c891d6a50b23b445b9284a5e30b8475052ef8c023a8a976c60323b14bae67b8cf91e1e337c67152e98d9e4712973cb13033e2c52972ced31fbd4b8e5b0866d16c54b868958b03241142d662d8ee398de320a79fcf3f1dc642d288bd117092a464a96fcc3525bb302460f52db9626185c58a51bfa37e367c8c952d991e601f41b38fdea5af31ec1bb8c7ca5ab23ac2c9880f1cd6472a969ccd319c54b4647392cf81364512966c20122194ace95988ea9c6723ac767859d1c654b2e589861316294b265aa92c7966e2cfa962cb610cde2d8a7edcc7b1fb631f2961c84b10614b0636891c4a57f0a8c14f8e9ca57b06c40d98e9ca57706a40d58e9ca00f212c80352b9978a3f9c5e35253993e494c65052b7978a3c2c5e352b58af645e2959c59d10ca3b3c719ce3323954aa632f92a8a50b23b43309284a5632a54549811f02423a82957d1791d3d4aae95588e6a55b3a8c7af86e70f2d4aae11d9144a55319944824e3f98e6321a71ace1b1c2e38d471f52a7978a4a245e352a59082212448252a39e4e20c2950c8651d9d3b6e76d8ea0a53f198c75151b58cc646d294ec23d12054a6e11b88e6a53316cc2db8e9ea52f2cfc5aa5295909644427a7c8f1094621ac7a752938cc64742736ce6d1cca4752948c8ef092a21548ad528f91ca137434e91baa5031a54940506d887641b2946c8ed0892052c889528b91ce034c11b9144a06f1d643ab89049ea33d441ca8551206d4a26785826511e54a1e8bb893f22e94a162ca91d4a50720fc41c52818b6a1a3a82fc42720bd49fe479826106c6466a93ec8ed03da04fc9314e59891e4772822d04511e5395e72b8e59239d49ee1dd83b91d39414618980c320a145a62e4886b105d459e8b3895522d149e647681ef012a45da93bc8e509b615447b04e81a2c63a047dc52758da64712939c69124e317043474e619cc226348e8526f8456240a6edcddb22fd49b6222844b229949ae0c981991ed949a640c881b1d45499e44d91489d8f3b1c472526591e623dc13191a5230e375c872526391da45bc4979074a08323ac8208f6aa0bf417c8a4526184620914481525f84b646ca92ec1452345496e04091c6a4b3170442590a0a0a3026403a9050a0bf417c21c88f6a1cf1704873525791f222648a452558a224502929c39f0f7e23ca928ce7310113c2e78586df11dd493e6438c89202631bc926cc5118b5492e6688ce4a49333446704e25998a328c712524798fe3242901d20318e1491662b8c70a487315c63552419862311a85fd0bf183548fe6028c1aa183301461050c3a18643028fccb6716f548065b38b809e8347dc5a84f3d96762d427a1cb3b16ad3ca67948b2ca40b2bd45864ec99d922c1a904caf5160d481e90392091901481e901920718d9480e901920518b1480e87c9203189143e677b90f918653bde85f8ef7183942fe85f8f431e7a3d045e650bfa17e301a7a1d1ff1e8648045c951ffa3fa47fc5be51fda3f647f45b451fba3ee47ec5a951f7a3ee47e459e51f79e5247dc5974f299e623ca458d4f319d923cc45844ec99e723b2457b523d9aee35d4752804b1efe00c2807c7b91d6e403a857c2fb0ea61d6c17890aea477230437b4fd9919619ea78ec8c9115541be46484e49e4311642034f3f9e7e3c8285acf3f150642d48378a9a9e733cfc79c8f1d1509405680a8fd8a417482c7ec520fa02a483a91cd20b241d48de6768cfca46b33ac67e523399da33ea918cceb19f548be6658cdca45b332c66d522b99363b2a914cc791919489e63b8c8ca44b31e4645522398ee322a910cc4f18c9487e6138c3ca43b30a461e521b985230fa90ccf2b18213bce5c38ef2a42f2e24779521596be2dca797cb5d16e53cb65af8b749e6f2cd45a350c5a18a2c92790ca831e713cfe79f8f2114b13cfe52a8a6e9e93352c7a44ed79a96353a909d213161d431690990c516213cee79d8af8a427) (ReplayFast.packedGroup 6 0x23d292dc8f3086e496a9e0d06d27814d963839364a8bf23d41d2829323794b0638792c0a27714243538555227551761fe8e6911d2170485050458da241126edc8f70266376aa2dc8f91132220a7b3c8e507223d9aa2cd06d11514c2e70a930aa1d743ac47754578ea642043ad9384a7630fc49d851eb8366035c18991eaa8ab0ee418782792145459e8b388ee9e2b3b1c78a532ba6562c52902d2112409514e17f835ea8a3239c0489126a89f361c6c08f6c9ea73d4c476544d916a452a73ec84b1cf9512e20083ff120551263149148a88f01348aa54458d5e18bc9405443992e3c6aa20c4a91b1d50fe0b3943d809a4632a1dc2270446240aa1bd43711f150e644c914aa86f1dbc44f8625261150d606c8e9ca86712548fa918ea8631dbc47c542f819203aa9c5c8e9091a4e2aa16c8ed046a051483a542ba66e45aaa14c7b72359509e30291cc9ea708dc7a95425a6163a7a9f1d3e311ed3c962458f24a847035c8ca530b9c223834310930aa057239c893891b205550868f9922ca83f3004604541da7fa500448150e9a1d212ac475500b91ce449c48e900aa83736b46d881d2a833320ca0bd37f1926400a943cd891b0223b481e8091250d36365898d8d1629505658981a11629504e089855911cd4006473804f2001504694388eca81f36dc6de81d2a81b36cc6dc81d2a81736246c088ed046e3fd2a04c8e51ec225d482b52ef8c0a4bbaa03c6b10d1d44be5898b1525b644baa02cd891b0e2a5454992b1022623949a588e6a67f23dc6668cd319d248dc91c8fb526323ffc906933f21794fbe6d993eea807229475e54019856422461653ff8dae47129fecc2d18560b9417a93fb91e243d447753f99856258461653f785ca0ba44815089a1120ba44785247a48e3892990ccd519d24c9491b8ccd2472492c7da8cf926414fd661691070e3623ba990d0bd26414fce7b18ce327e3333c66953ef9b7207429f6c38f11e54fae086856711c94fa64738237224d3c1e4318f06a7cf21949f2cec3105d4f8e2c488471f714f86152829d11e21c3447753df91da2d2c88193dd96aa2daa99dc8e9092a4cea986c8e514d24c327d2d1d3130247527e8cfd11f4a240a81ec1ed20794f6e47586010b22472a87fcb6116c643fc3388904a1ef2dc487b8b4b16a94f660da81b722993b964788ee512b240d27f8cff111cd4f5e45a905aa7ab23b411b81f10882026c8ba504b9d3a412c8c653d3a5c64b14751505391da112482953d18c4a4e22810ccef19e2426c810536b96c24dac5b153cf812e46529d8c3ef1d4220a49d853c1913e4f029e6d37d19ad4f2e04d8f0aa793254c8ce53c791e609849e153c5a28a24c48a34f0b86b225641ab5289a5123c2c47753c391e6466c491919ea78323cc1cd808123394efe1d688f0a387470c47b53bd9022262c40553bb81360d629dcc04520094ede47b889923853b1e0418ec6a2bb18a444f888aa387470c4c3915ca76b3ab41b88ea0a76704d40e753b19d5a3a8a875cdf31bea43aa9d7c6ef23894eb6476916f125245da9d5c2e712054ea6425883aa747388c35793a2a74f212c8ad53a3a74623b29d2c8731e114e8e04d90b8a74322d4445539f80fe46727dbcef91b5e451273ace2d1cea3eda9cecc1511e230d461b90f5180248fa9cdc8b722994e6647381050126449a8c9d1931b664642976c8eb0d5a4bb29cbc3ad272b026c1a9505d8aa241729c9c89b1ed2098c47b539191ce44ec4c0913c9bab073c6ea81d2a71f23bc12e916aa71b04240858902a71723a42c4884722bd479604c91e4a1d3015487488f0a71323e445b8880a61b3cfc79c930d14f94e1e479938723414d4e479808126a610dc9c3c963238d4e167588ea2a70723d44af8fa0a4571ee43e28904a60b23cc44f9304a4174a24477531d9e164c748e2510ba216482a8f9d1f32455389666191f31c493c668858f18a00747cc8015211a1764842861d2b721853cd695b8f34a3fb42ec78f91fd17013cce95b8f32a4334adc90c4f3ba1763cea909d0bb24253bde85d92b71e3e3bda85fcf1f21764adc85f4f41a1763c7c7a051fba1763c7c8fd50f99e3e42ec95b90f9188d3b2678f90bb1d9147fe85d8f1f23fd4e0678f90bb23fa2dea794d0bb1e3e3ca2798d0bb1e3e3cc279cd0bb1e3e3ce279fd0bb1e3e3cfa8fbd0bb1e3e47dc5ab4f37a62e3cda901d0bb256e3c7c9015239a21648e280ad10b2029483e885920ea18f442c86350bda21642f2917ccc3245d48b6661922c9e3747cc78d4ecba3e63274765537f9986331a9beccc319913f9e3e28ebc9e173c2c7f388f2a6f708dc7b853799d3a3bfc13c8352a6ef1a4c9b3537582c6059c74e537391e6098c1c782fd238d4dc649b8220a66324dc998536fa0622dba9b6c83d108624129b5c6770cea3a8a9b4d19912054d9e35985c90d1d4d9637692c0a6c71dc43b98e9ea6c3239c05e9126a6bf37cc750535d91e60bf47b68fdea6b730ac8578c2ca6b32d841058b62a6af0db41b98902a6ab0a5c14d8e9ca6a723cc040843723414d4631788ec9c6b23ac478886b1c6a3d3a9a7c8ed116e16748ea534d866a0cdc85c534b952a15645494ed594a2294c76a850b11c942d64798c53202642d29a4c8ed0892052c8b953479d8213bc476844b22e94d1622b88f4a68749a48b153419d3e1b5c3f6533f9ec6)) (q (ReplayFast.packedGroup 6 0x551c98b8b351691480ea5695471daa484c9014fb59b423ed27ffcda11ffd55dea568c4aaaeb551c5995573aa8e2cc2ab8d4ad189955be04780712845450e8368429229140b68169142a38323c43e784a7238155b601f918ca8575214a15529f8cc24a7a8a3c091228d55ae979918eaad322f4a4655678466043ca2852f98f9e4be2991c13d234543e6aa394ad1daa3bdc920954f21f1483e6d0920f264555968188b4aaac73ad4481556196da2cdc79e555f908e1704418555d91320204479555b8406240aaacc8eb095221ac8ec5201a4023d12aabc13529c555564228830aaa71ac430f92729b3336646d2901eaaa323b40a59262a6a3110c224935111f1553e60a93f9182d36866d08d3b117e34f26d0cda111d943de5ad90f6a8fb212c789526ba4d651f4769554d9ec225dc7ae554b91f2454475e8ff6aa93082c1038ea0aa8f2c9c0d78b28a6df23b45a68b5926dd461e8c3893d23053ce67669262a61b40f4886550f9906543aa38ced528e255149868a671e71551647a83952a59550e03d910caa830ea4473553f88aa452aa9ed3cd19cd3fbe4258feeaa6f0e6ca9b553ba3f2430a8fad1f511d154e66e98ddd24c554de01d82b8aa6b490c92351c391ee20648e1553386b624bc1ae53bd9cf23a0c9de553196c207ec5b1552f91ea257c8de55178736545aa96c8f5075654ae05e91bca7db521c3b793ed237954a676a88e714fa4d2c7985075a07a41d2a93ced51e724c3276aca5114a63b5406a88e6a9bb2d045aa94dca993026ca645525a6fe308aa91c70f0e223a7aa90ce9d01320d4aa8fcf4b04024cda79ccf391e7e4d2c53f551d89e61e5aa8dc8f5126e46f2a8cc5cf22f1545e479826326a5434647b825f21a224f48c35485871a52129c2c3710f5a4e129cac44927294e5e13d8449272d42066159081185954567a28b6b16fd515e61594571859544e6ec8ea0aa23371c85c550fa82e334aa80d5012299543685a9416aa1716744095509846e068c9b85507a38e36dc8cd550391e61374a814f45a4263d12861d21321853d1e9098f46a42f484c90b4ef3a4263bca77bd2131ded42fe90990bea1f3484c87c5505916e5232a81c8f3113e411aa80c995229553fe4469306a70b4e1475054fd873623caa7dc863107153e606488e4a9ef0344024918c9ccf16348bc8e670bfd53d604d93e8a7cb21ac9f254f382960f72a78c8e50f7a53be24a91baa9db23e444f876f22a553ae473804f255553a628486930d1d526670a8e1111d612a4a4c54e791ee04dc1f0917ea633316c63a9229284248c491c8fb526323ffc90690bd19ee339c9e69443190e493ca72d10118cd4b1e5b790f722064b1aa71c437039d509e47584a3284d5386589861b1629537e615875b185953768188b6aa9b733cc67a8f63199e49229d8ccef19e220ac9d854d9985630b476f92f0a74322649d054d7894618148ec4edda9863b72a6aceb31d45534e476823722ea374485c54d183da0752a67c1d503a2519c76391baa99b375c8c354cb894a5202a64c2372171531e7068e110b6616042cb92ae9b7336e48ba54c58122502aa61c1f103d6240aa60c09120154eb647681ed02864eb2a5fc62b0c5a3a7a824cc2b209230b2a5ec8f10826013c8aa54bb8b3645e2a5cd46907e620daa5bd487229952d6836842722a139a673488f7108e23a293bd26303da41fa99ec8e5267a25d493b54b381360ea41a951e78aca479aa58c5630ad24042909cb8d28ce2e2a917d22f242652bc5855213a4262c82a57cb13162a2c0c4a38b00a95b310ca438c40a76333bc9d88cf0a8d351a4a55c86311e138ee71d8ea2a95341b444c919ca94f156c2ae8ea29cbf392472f8e9ea94b1d3c17088f0a94723c402783ab22a95286750903d00fe503ea06940f2836476aa4fc839132220baa4ec8e707523baaa4dc8ef071e098c77353d1900a337a786cf0d11dd3b867558ee1257a23e49e888eca93323ac7618d8ea92f23ac2549480a92b388c11a91d0a4e31ac42849270a92714243475491a82e523e6418c852202319c9214d9190ca4bbc2dc85fea1d343a46c888e6a91b16744328808a9170b4c47754899dd23bbaa43c31511e947b670791eca90b0e4c481529191de1b4c94853ffa6c64ffaa41c13723094cf699e88e4a90323ac35c8ecea67b136c2a89056a76f23dc44c926926864edc2c2933c9d17239c3e78e8aa8ff075449381d6a8fb06540ce8f6ca3db3c9c8f6547b96c2081c5b1547991e6465c493919a9e5b2264a3952a3908e4a8a90ad2151e5a2d845b18b59169a253c5a5547791ee226c7dc4e51a36e39448dd54759f723a348b24d7f9af235fc77f8275074a0d4aa39c8f92292265c8a54feb826a3faaa38c8e714fa3b5479f4f35985630b4883876911dd4df64798ed3120610d48cf50fd91ce3bfc1d4906721f947ce8f9937c9d973b2c9be522d9d9648b27a2cf451e6948be9098b22a6fb4df49174f2ba6fa3362801d00318fe3252799cf33256e3cac609546f9e66303a9bfcf331819400e801937e9e37326478d543581ae50d2a36d1f50bd951ae80988f31fb6184430790f2a8d3219420b88eaa8cf23a411686a311c9482e06a851511cd4d0644c9340a63b3854827931d24164712a32c8f9035e4e6a9a1d34311ed4dde2849376a8c70e9447a52f5853e0c1c97a54618622) (ReplayFast.packedGroup 6 0x4c7272fd3e10e2d5926b2488f4a7bf115447a521389aa484aad8c0b92b615536aa688e4a3cf1edc8f354b99cd252e2a36cf8928d94bd61dc92f4a5831dc4960513ba276239a78bcef51e2d588eb1193dea91f523c85a54dda9ba4f7a715ce2b1cbd47e68fc90c2a71b239c9c69360a773239c08393b8ac432a545499621256138967128cf09df3011408c8ef8ac9b1d8c8d64f579eae3be2abec59b2af9592e06795c38116570aa01c7c128054e069c090c2ac930a4c4b39544ac8f0fac1f48ea0a3b701fc8ed55f5abea33ba8a3c82119e1504e4739413228d591685c8db122dd590e5b59200aacf559c4735623ac465372b20c5991e1138e671c91dcabfb57f481e563f9e564c827a2cf89039d47f68fe8f44a35346a44cf9160ab4723c437895a2ac7b1afc8a7563ba0663d0a8fccf41206247e2b1cc895229553b6a5f94eca5f323c482792f8ac6f4f346698ce719c633dc6799635a17a4462a46c8bd0dde5232b19c4f11fe14be647886f125f158c69f0951aaac7085c10d90b89dc73b8c78d52b7a56e558c8795577986e55dab11d62316d558be47a82fd2ba30e3c8de5057a0ba423482b52dfa5be5742a4cc8eb0d7252627e7c8e70d723f3a7ffca9502322a4a88cd0151e323ed488c8ed71ffe3d22b16c4a3239958ae54a8a930abe15847fb55b99526046cadc562988aa452444f88f89da3260476856279d625362b12d3072a995806b0088e6ac47440c5a6561bac36430a856ccef19e240441f883ef2159588675994a6a17f42cc85f55afab5e239ab0fc8190dd22042a95c3a92a5556ee22a88f8a78b026c12193c4a46f339c992923719a6333c7b195baac3b3cac673561babd647e2b0ccc0111de23c460b91072b51551e6158c2d29be551ab0bc29311e14e764159608a7f355dc9fc939cac2b307cb025613a7be40c45b554998b2e5262b08cc7b18fa0dbc1ba8902ac1f2e0c7a3560d80fe44a2b05cb1d2ae5548677f9520a71f0b4c9c74f2d9e5a23e2b04d3b52831581e04a81e8ac0b30d4abb560391f2227c3169148ac03090c78255ff91f222dc7df9076abfb0bb4a6155fba41240caafcc08122514f869f088f4ab7b316c637537b81764dea993c2d323114cbe667932f2ae2317c6338c732452508466f9327265255dc63d8c7d25ae56f43d993b0a2e725248b955f791da06940a29112abeb3b5467855f3a2664f3aaf8cecd1f6157be8198b40abdb3bd440455eba0663cf2af4c2fd22ef3db483e4dd39ba645daaf3c3a5075223c4a4b88e69e6b30ac6168f350eca24129c2cc7b18fa4b5c9c255e59e32578e88c8ffeabc3026488755dfa47e515c92055dd9816307a9c2c7b3270942164758ec32109576e17e951aabb33cf4a9d55d7a82e302464195d5983e31bcae9cc352ba355dc62d55cf98560b8461655cda64e55da7b7d371035e3dbaae5c8f104de0b4c7c75561aa923acc9e953df96822d2c9ef8b552ac156f66338c612b7957266379418a0fb0d741ac826f20f9571e5bf8f44ab8b40cc5a08b54ab8701c48ca55c18136534aadfca6711ca239c53e934b1e8156f66399229249e5084a219231279a339caddccf7217a483aadcc11d120556de04d912ca36709d48d9542b91de0a4ca1555b5a5be55da8ffd1ff21853b561f783f11d4149be114926ea747388c35793a311da252404d9172a9af535c475548f98ba31bca478ed519054ea62e093a8ab6715f42c79518ab6300e491e55af81364f128c6c039231956b68fc9247218656a492150bfa17e43e492095aba20e2ffa8aec8b522b956a691f9240ab4f1b449d755a58db61fb2a24c8f9113e5122ad1d04f238147664c491d89f5f3efc7d755a1a4fa41faacfc0911d41502e456914aa8cb06b40d1946511d949b604988ed24da502aa64d4c911d956766339534a06f30ac81b8c2cab37123c2a991dca5d31b949745095a12a3a7a9d4c709275149c63179270a12b3a9484a55998b2e45e2acbd4332375461e8c388f69cc744944758ea3093e398aacac6e90ea6469a8e4c8e90c02160c8e455939d5e49a2ac4cded2b1156468338ff4a5bf305c47888ef1802441c96f55698de255a2863d0c7241d563e96b8ea12b1b31ec1b88c7ca7431dbc9d05327982e23c46058c1f264d453e3e8914ea76b31ec63e92d7276a3f6aac5c4d71f5d56266fa8354ab0f23dc70c8e1d0b0e4d0aac2c6d70dda4712ac1c44b088a416a823c6d7208d5606a619262aa932d84aa48b629e4b12747918f251d3d406e934881120361ba42ca8ea2aaff41747b0557d917a3c1a967c3a9259d55ee7578ea2aaf3050c8be556baa9a55ac7b052078f9a2412ab6c625116e454a6c9cd932ad942ee85f92409e3f4d5c75052b798f60dbc63e4e259042209c48252138c463ebaaa3c7531d453b568098c509c7b38f47a754db99be338ca6d520da41a3ffa98ccf551e7136866d09318a643368499054ada95a3b54aa392131c4a4adc78f90bb240e324299fcda1267d4c966d09324a6533684a569328a673551c76a9338a48352b492051fd9daa551c8fe5221a95a48827ead4ad1fa93bde76a95471ded42fe76a9547217d3d0676a95471e8147ee76a954723f53b2676a8ec8a3ff3b54aa391fea7033b54aa393809e533b54aa38f289e633b547984f3f9daa3cfa819d547206547deaa38ed523ed3cdeaa38f36a62f)))) (q (q (q (ReplayFast.packedGroup 6 0x4bea9ddd1dd1eba46dc763931b238d49760d18163026a4972a59c8e701a60ea418888ed046e52cc9dd809b1dd637bca698ea0abf72c0447588e915de44acafd51c98d3a4722971c6d3275d3d067a092e32a7545e62de9178a3ef47dcae3548fa462523ab7bcc85282d5bd609f90e11bb2498ab79c8ed01365042b4ec1ed2d395bc693596efa51251e2835d3ad20d55bb6afe90ecadd70b9c77255fd83da07bcafe82ef05ee3a826d6c2dd298551de2c49476ac6b23cc1b38db723394166a839058a9b7337c66a8ce329b633e4b1a4ef191e251a477491551d0725748b64e799cf23a0c40556d3ada61d747784db79b6e36b41ac4dbb9b7636bc1ac4f7f9d3a3dfca1ed37528794f2647993c9233d5ba659f936f16b64b1ab73cecd0b3a42e2b72c609032e23aa929c16924a623a2b71c26306553c363df8f0cadc3239c74e913300963edab6fd04d2af33a8481e9578ac2723c413d83a5297a025c95f5623a7c20a4caaa88eea3ef549c9088b0b2c162d048fb96232c255b7613c9394a41f42f490754eb91ce0eac06994eaadb71fe466f52b7a56e31ea9c0cb4d270138967128ceeadb31f3c2758796ad5f3b34870531b87324c6a8cac07923294b9e5898b1511d244ac47592e72d5d4e6e47c862f27355b5e45b90c311da026c83352018c5e45329e1cf6d278555962288453120547f618494b6ac27549c9088b0b2c1648248199613166e47ec8fe956524015b566c08d831b0a436ab69d2a90ebe3bc2b68d27d069a41fab67c13707c24602937c8ed034608d4937568fa4fa5aecb4750cb91da052c86556998eca5a62b66d687281d4a063599280ad9704d47dd52f185d64bc2b64c1351d394696b0c9242a99b53348d256c7a06a37b48aa563fa48658fab62d55119bd470e47b86db23855aee16996baa10723dc4239082ad873f54911540390a6500ab60cecd101548f6155923caa3f0b4c16c951ead7f115c47a56bd827e3a829d5d03d05c6530a85bcb6116c642dcaa4820305c64eaa75ec6971d79420e47b85851036420a94ec22f2539547eb4f951ead7709bc8ab564fac0a593cae78edf2a9254eab5ccb0316155ade54a855f15255ad636b93e2ad670e94027809b048644cc081567b91f218a444f9148a4df40f493e8ea120fe01ec223844124de4432a07d03d281e3a82a09c8e7282659eaa79c44929e544e689e8985227153ce13d94f2a9271a54a494f9f91ee21542c08f9ead63090c47656af832e3a82b56c04720695aae47b8fb9908e3ee275ec7bb1d795aa69778b02a7af23e43b793d69d7b225475e56a791de1ef4b445439a87223e2b52c903298608a40e956a383ea4cdab45c16d2d155a861f58f8aad3f08241028ea0ad3b04fc0f4569b95de4b82b1bc8e7009e090cb1b56998ed22412b4bc48d23b9503e03d940ead2b0cb41979154ad272cfc9eed3dd2b8d4b86902960b25c255ca7abc8e71b9e3d5ab48c8f7026e3eec6ee917ea983239c08294c09bd737ac6f8916cad0f07b4b4352b58b1e4ad2b1bc8e7075a56baa47cc67291e493ca0b8f1b2c6d5a3eb46907ea28f451c677568d808e0b64772568b82ca3a72b44c8ef092a212ca91915aad0f04dc7dd568596d63d1ab41d3e11e7e549c53e8a67017a0ea483191bcac8f2a5454981192c8d56e6331909eac8f5014b2395b8ad0320444c6880cacff07fc8be567d91ca12442a991b6acf704647504e619cc223b2b3cc4372bf159de47c862f116e4542b3acc392ae159ce38490c49c9f54ec88192b09e834ac47a08e4e9cf743d46004e4fa20654ea997d32f11ed532ea6588ea9c67115c47a534f8dba1cb27e3c8ed116e23ac2ce8fc7269e38cc7278e7aa56f31f41ba92b6ace353647579048acdf385c7ed566d872a517ab35c8b725714f3e77f93ceacd323c460b91072c294e0e1d49382ab87570c74e4e6d98b65074b024e7b901e39ec7368ea2abab3024aea5667a7a63ab4aa44f498f7a540a7dacfb51e914eee18893baab7356e454a56659dea1bc4a5953bb87524eea717ce291c5e5202b31cc831e355986a478f1aa5c74b8c859565fa8de308ab2ecc851e35589eb139048acb72a547f08a92ac9f305c4788c0b2c9e307c5ff91072c094eee22293baacb3167473d55918486026c1d49590a94f2a54a538a92acaf182c3068904acab3cfc9044f19987255d29b5c61f29d1537eb02957729be48fc9b5953a9d17239c25486b91d15578ea9d9328a02b33546718cf9217a40547da8f492bc63c646798cf51e1e3334924565397fe593aa48d2452921374e4768df9207a374c7504df99bf209bc1aa5613966e2cfc7a19612aca331d4643512da26644b2b27d0c12c0a55dc87a8c17247d44666799118a5632cdc8fd953b2aca4e02b1fd247200658faafed4c305e657f2a8fd51f03fe4cda910c0911fe9556e5b08b63216e556a792c50f1c163c927d7ce131c163eba9ffce0f1c2a4ffa938c69524e156ce31395b2a98f385431894c69e67115c47a4feb877606a47f55217a42e3cca779cef31e65486690b92189daf3bcc90c4fb59f6a3b5aab8d57124414d86ab88c60aaeb55c462f522fa45e55d27a3cb851e8d55ce58f9572a18722fc22588eca0af415c47255f9872257e293bd27711d953b6a7688f8ac7358e447c559bab3623929d4c863275155b6ab688f8a3db382c8f6531d9c26) (ReplayFast.packedGroup 6 0x5ee647a968328e223c2bdbc8b50ede222aa7ac8e7075253d2bdad0d1207939f647784951cf93f8e47c8443076e3f8abd9cb5916dd55867ff95609b7b1ab435f8904abb35cdcaec561591e2305487a96149b6336c46de8358af630c6c6ea56bbad7623babd7c86b288155eea70957aae3b0bf4b8e57ad874a5aeabd5c3a52e295ea634486370c6a5e42bd3cb37206247fabd2d2092e1d48ee91d8718af47430c83b57a1a0da55748e353bf90c64efc778579f91da1114a64550b90ca542abced2692d0143361ed90cc9f7b211c7de579b908e3c4abccd68f11dd4de645b94c8a0a7414c9bc51659f124592bcbd46908223c4abcad0c3088a4542bb6d12b11d15d3eba788f8a98b5314476515fa2be23a2b56c8f11e96104cb569334ae0351a443297009bb33764bb6514f91761adc430914eaec35d8447c5489a8d252227bbc1ed1eed5e4e16982d929415e468279752a9a304dca6855e9874a57a2bc7d3e129355c5647882932e295e36a34947d11dd544ea899262af171704a4953c991e63db49e457898b925e1e432882e9f071ef47c15441a88223aabc2d06d08524522bc1d2a51e255e067749034aeff39a41fe8836aefb337c914556ba4d65af2aa5d0dd2a954686479843106f64682b7fd6ff2ad55dee13190e2aef323cc17e927ea2bf12548af532382664c8a957c74f05e223ba80bd46910c63b92acccef504f6541294cd2992b31537e60f960529be30b2a8bd51711e55dde3b987711c665ddc95157758722445abbbc7710ee638cc793884711ea521c9f09777297e42843888e2d1c4e23c447783a52ee95dde9f087710ee638cc793884711ea521c85088f1074a546cbbb88f526361dc43b98f270b12405c9578e752a46389c4778395251d5dde47a8e33108e1dc43b98f27106e1ff495c5775aa360e5498d928eaee7068c931577191d6181424d91cc9eb323ac24f86051eb15dbe276879f0f2d50f6062803928795db647590e1123e3ec2abdd2db2af64b9aa03c62f280d5dae2dc976990ca20da76dc5b91d8a170447582350441447e2dc8f9111e9464e8c9911f22cd587e431961e9f833f047568edaaecf23d41d4962ea8531e9ca14576591e60e449ae576386024522bb0c89b2e5d3d1603c8f44aebf23b404d9074aebb41b420e9150aeb70c44a5b57598fea337a7b3c8f70b12211c74054f9a9f23d9a99ad3351d415d5e475886522495d56b93935aaea7218c417575191e60bf4a5e5173a2e642e298fc863263d51dea3b88f6ae9f22d4a2689952299537eb0294df0ea630aaba6c22525760882ba5d4172026320a8edc09523b55d2643188f0a69f1ef424a8855269d5d1e6dd8ea0ae8b52c47124e3ba3ba394471d5743889254827bac8eb095221cc7ba4f9b91e209bcb898df52a660d6c4768ec10d623e6a75fc8711d7d5d06477829929353afe3e98ebeae0b23bcb8291aaadff47d47ae55418a125504b7f573f83e20fa47c5573da6063a72b9dc8f926c65122b9cc8f91f6641a2b9bd5272bf54cce0d1822526655c1e21b9706a6734ce447454e791ee539c4aa96ceae6b3c34a8d52c5a0624b144765733892a1a54296529ba1d212a494d9144a9b748bc5778f3aa3ef23cc1828778a5ff23bc97f8404ad1f5a3c4785591ab2223b2b5ed6bd11d5504e2ac9412aad755ac47256e1adc2239aa1ecd7928793ca679491f6ac9f593c47853cf9aea4f3a792ce0f1e4944160d39104a6ef18a49bb55a39c16568aa5ed4bd11e554b6a9688f4adf35be447b56d7916a5b5a8e4d1c911d145e631a9178ac470a84b114ef190c63bc2a79c41329e55aeeb5d88f0ad9f5b3c47b52818a124a02b46d68d11e13d267a488f2ab2b56544785015a02a536a9b5c6b126d55cc6a1a88f4ab4f1db4ad3515d8ede4572b97c8f922a226948a4572d911223e2a69d3e129a547a614891e89d7b216c75e5139a272239aa01c6a128054d963b893649db73b6c63d52e1a5c223a2b95c07f27915136a2688f8a073383c70a88f9116a40e2b94cd851b024b9ab93cd8b1b0e4b9ab92c5b9212d5c8e479825d06c651e2941c85d250556deadb88e6ae43010c0838102ae3f23ac0218fb11b4a040ab8ecf6d2a65441604c9104a443455c6ce9154a93b239c04d949ca75b4eb4b6a88ed2442436ab8dd71b11f1594eb2988eeae373efc9c44ed39da651e2b84d70911e554466e59510a403480447c5719826e0752a7fc89329fd5c5ea348836ae2b3d2cb895513a1c25c04a89571391e23e3c48f9156adc30eacb70564190d65902863ccf31a52431ab88c8f301023bac8e34edb98fa4b5c76d570f94d2239453e88e720664ce45898b1525b65b94b10570d88ae23d2b85c8f304c6496ab84c257238d4cee474857f26753ede47383ab009e3eda7ebc84b1fad5c1e03f81d0ae0b25dc8ac539f91e610d41bd939ea3831c548e055a391e2218cad156bda082438402396bcae07218ca4f5701a1c2366c77756ffa41646f2a5ec07f06ce4672a96c3912a593a0e4788413009e3a0ca5e4ed9886e3b62b4dd69b11d15bf647b858911363a0283ad07511d95bee44d9152adf3162444d9162a9a73bd439c9154a7e334a479593d727e24c928f4c27723d137be0268feb1d394b0e2e092c2a45331d49149421246248e47da920d217a33dc67393cd2886404c6434eeba0da10b48a852fb90b2)) (q (ReplayFast.packedGroup 6 0x4842b90c45511f15646a4390c3075223b4ac880bd0136090cb904f4d91e63d34b85581188ae23d29b5cf3f2a4e29fc9b58a68b0072d14c015649aff63b5c5bb97fd2c925fec76b8b7730225ff2b24c8e72c922cdc2e0861f0d22439ca0388f70a265f94a8b90772e7619447b9564991ea115447c5803968243dac08ce4f017644d4aafc8f32a2e5f8caaf88f6aff72cdcc0497fb3022187cb4d8f3f2a4e29fc53486b12f156046c0898032c92059c0b1980eb02329f479f8aef25c1551625391ecb01f23d482883a91dfe0e549aa951aac935f545778f3aaffb23c45778f3b245e4c5cbfe964911e25ff410f8aef1e7648bcc07954515de23c4bfe980f11f260449708f3b245e602490c8b4526de087cc03554591d62c0caa288f50526087c9708f3f28e229f4a4383ab30015516c048b45243243dcafd936f1682551447a8293300a51c2aa2d20911d258042e088f505264dacaa2970eac932cdc5a1921524325ba49708f3f2a4e29fc53e8a692c9223e4c09927111d1604e4768b4d20625ecaaa2d8052a89604679f952714fe4ddc534580f88aa23d2afdc8ed1696440cbd9580d84be43b2bfecaef1e7648bc47897fd16ee3b5cc0492e11e7e29f4c0188f1301a23a4bea81632bf5603614988f4b0172d34476931720623cbac04d317168a4852c03d66d300b521c9cd52c7968a2d64963580396ee5ffc76b5801acf658bc47957ff81765fec11b8f70abf723d477f9470affb5ff45778f3aaffb35d414a97fd1dae50f44758b772432536c47495fb2faa16d479f9527168a5ba49b78a7f14d24dac59b57fda9b64c5c14a8d75242a2d14bfe88e9287a5f52bfecaef1e755fee5a588ed262e3cbc90a9103166e2d0aafdd211245e4c5c6ba8aef25c22d1490a921921ee50f4afd8b40aff341b4214972cafef0b6c8ab57f5a1864542bf9c8eb0b8a23ac3598f74a18b218c8624e4f88aa23d28fdd1fb1c9d5fc67549362ab1323bc12f958921dd5fbe4758873284d4e962cc93a4afdb3b3492857eb9d5e57d2bf4d52325854e0696188ee9c9f393c9c053e3884646f2a96d3e10e1254b447851a9a35223ba9c9c8f307364e4c8e3928904c64f8abf3c84122295f9622a88f4acdb59b447a4ddd9bba3eea9e3d3c711e55f8e9f087092ece23ba9e3c363278d5806473804f2c015f866d88ea0afbf09bc6f98354a3cb23d41d28fa123ca4afab91c8f305fa5c8aa11c073011a0c2c0d99422a06b36246c08225207a01ec0d1910ca983239c05d8237298157ce34d91cea92f525c47553f99c2a3ecc9d750b598ce42d27cece431f39394647284951ca159a6b3493f92c09476e0f7836723b54a5647795232529538e04094e2a05723c416f9156ab873bfcae14dbb91ce024c6dd902aa47f5814abb954f247d5c260408dd4ae1723cc1cd970aa9fb53f4b84558b8c66562aa8ec8bd2a393ae640a8eb8a08723cc03c90429af73feca8d4d7d9afa35ecaf95633ac66239a9e7c6350d66524abedc8b92c9b3efc8a653eb952a2a4ca0293eb28ad3a6ea3490e90e7e3bea893c8e70752449a74acf6d1d4252ac1ae4e97a7c246f274cce991d2e3a5474d922b2c995f0633681f311d95ae663d87ab18f95f661c788f4af870f6c85c568387aa5a0abdccc1711e2486c90f95ab26fd5a0e1ec9154af0352e4bc050c9820e0114081535391da498c81e82df1b595f7657797dca0e30614ba64efb91e20e9477d4faf8ee63ebabeec8f52fba115447c57dd91d25f74a4392e11e7e29f447a8f3b2faa115c11d845520e223cc3b893531e764b8479f8a7d11ea115cbee907111e61dc43b98f270752521ca938a670a3a177c4258b1511de582c1ca8b0b2a3643245815353a6a63cfc53e83a92a4e299c05e93e12d065ee48de88f111de037c02787112bfe5f0a9a9c7710ee63c9c41850719e764b8479f8a7d11ea115c1d497dd290e549c53380bd0a3a147c1c88fa127c241c447b93530ee21dcc79397d90bbe2c5486496b8afb34f8441856b9ad72582a838c84720e25f6458197c0a6a75c2c9a988ef25124e9abeed7dd25c23cfc53e952714ce23d405e8f3b28ce5194bed88e92faa3e1c9ba816300ea4f3a6f6d4a31bda40d2864d3e121ae5f6483888ef0bc64322bedc69511d15f7647497dd25c23cfc53e952714ce23d479d94670d2a115ca3297db053e5f7c47857dbafaa02f47c384572fb65f7c478827529455f7e7e588eeafbb4b84a938a6711ea3cfc53e80bd072a0a5cbee88f525c23cfc1d48a7cafbb0c3c8de57db830205c45818b132f7d495631b9254afb3177c2ea8830afaf572c47752fda7ee4bf2beac8eb160244acbdf57d38d3a1a5459b8b772fa35ba4b0757cf88ae23d2be6d0c3083e4532735ce6b1cca4732be5c5570f9a44f2b47c8f1074a5a3abe4c8ed034607cc8b74f178f3e5b62a50cd811b125282b95cf6d2e563a82b9bd7371e7936c647680951b6245d296ac8b125a948ee13a8de92a65397e72f923b1e2d5bd647596f511d94de68619378a43b1cecba9521ba4364874aa78c22a92f21cca4b57c7aa4e4822be2c1050126040abe1c8ed0136040a9e1cd8b1b0a4f0c47957c1962a5efe585960aab83570447657bd8c92192c6c74f399f5a3b3c79c4fdd91d61ab47ee57bb886e5a1a8c9d2bf2a595eae4788d891b165eaaa55c26f295546468c890fb2325) (ReplayFast.packedGroup 6 0x3ba46f64df588aa52fcb14907726c61ff47bd4ef79f9623c41d2884b2ed623ac80c88310e221154aff88ed046a114422993e1106e4eac0d1927d22e252ac9a981451dee430cad0826f1bea455478f907c9def212c80c88310e221154aff88ed03465dac475823524fa3f2c47893ab27c245c4ac7893708a2114c41b8b0319fe4ae4a5f8dfb16ee501c4768aef1e7e5554b078c1720622d3459b8b3f16aa5454b2f94ab2c925ee40d1823524fa323c478884b1b5a0b7c6ff82d721123a845898bff280a40d460488e514ce307c24a87bd1dee45849b086dd28024904ab89225199e5082920cc67182e2ddc4769031169a2bbc79f8b37167e2d54a8a8c09183e501caaa960f2cbe58149b08c73034608d493e8c8f11e2212c9a9814b19be36b484d82df1bfe0b5c8448ea11626501481a88e514ce12543de924122c23dbca474f1f809a3bfa6fdc8f71f3e4d8c82d54ab91da068c11a927d11e20e947729713009a52ac13a95a11d4240f4497942d1d3a01c48f54f6f8dba333a6d6c8ed11e2068c11a9353028a49f41d28dad1ede23b40d1823524fa0e94a5582752b423a842208341237a37eca1d9371221a01c49ba4f6fa2aa01340bc8eff1ede54cc1118df51e3d45c647681a311d608d493e88f1074a11442298d811b0a011c9108ee5224209d41738da905c636b4b5e821126ea45c404c956508825042819c2ad22ad3d3613a9712af5b23c414997aca75751a420888369b5b36b49d55123a2464bbaaaad3f926dd6016be395ea9e07013c7814db3969657aa93fc8f305fa4d7493f8db31d4146068bf8955230153764768b4d20625e965aa9684a6d75e14b6653dd980223bc78c957526b6307cb939531181257bc9ee4f3f9e7e582cab994af2ca9486ea038b0b2ae65f545789654afa33cdcbe856499e864fe490a936f2c9155d661d9574a6c330ec9b05571987655c2abbcc3926c13bde77b9576a4833bdc920546fa8de486a7cbd46f18494dfe9bf921ab0074dfc6124f4796da3d1aae3cb6d2b8d536ea6d8b42b013536c5a25317a9b64c5a917d22f16854fe69178b449e8748bc98b5339a6723d0a79ed3391e79481699c8b40aa4f549c9025211aa4e484279fcf3f2409570e89995c2ae575cac4795335a66a23c272fce731cbd4f3e2de93ceafb75f6c47c5193a32623d2bfac4452fe95f2ebe588e69ea723b404d8f52a943361ca504f779eee23b27c1cf8311dd52264329488af432264bd0538fa71e23bab9fc4332e7d50f614a943cade7430cb7954bb8c6252eab27d64f2b693c967068f24a05b40b44734e0f9c1e4fe2a80d50111f13a662b58e989afb0c4c6be558b8ee6562ab4dc70f2b4d568e70695a2a927032447a580b9e6623a4c0594db292629a4a93969b30125cec600980330165cec6008f97017618a496188f527c20e549b54f97a9263e5c5818aef2f49600ec0192171e8e53745a6925911ea23c406497e5300a59b2b90d3632c51602e7cb8b0329b6524c53495272d3660245bb8ef32c1e600c474980b1f2e524c53495272d36536c5a28b7730123bccb0782252bf6068c47497210c4a23acb9d8c0101764dec76d816302ce23d41ca955511ee59ac7a6580b95de5e9653495272f49524e7cb94db11d65cec60094930c4a18a4c058b771de6583cb9088e92d361a7479f8a7d206605ac31d8f80a927524c47450338c5218949bd88ecaaab55549f0936aa9273e5ca6d88eb29263b142e08b7711ea40cca498f971d8a170447a8b7729b623ac05d823b2ffe3bccb07980f258e1704762937aa58f23b45a592c72d365d3475582971f5e3c9a819c0c914fa3cfcb4d9809168a3bccb0795fb046a3dc2904cf3b2f7d524e7cb8b0329b623aca498b772412524cb9d8c0120664f84384871d11e223d47ab969b28e2521c17e8f489eaf5cec60088f501921c244788b771096536cc048ef32c1e5c8499d95231eae484a819d73b1802212c418520991ce29fc79f969b30122d14779960f2bf6600c9bd8aef241240cc589816f11ea239c9e2c3a927893d5e1ca948728bd524eb9d8c0129265cec6008f9711d6239c11d8f56a927524c35b86a70a121a744259115106223d4a3e871f2e6623d476384dd09aa23cca9182fd1ee64e4c3fe975cae675ccc2ab84552a953d5e47380bb11d64964a3e92c311ea23c4a3493e10756013c6f6821d1ead5f4690a97d09f2f3e5c53e8f3f3022484491786250c52602c5bb8ef32c1e5c8457792e0b0236044aaf88f5019259b447a829301922594b1797faaabf23d40648395290e517ac08c8e911e25cec6008f33200d45a63849168ac93583c77957d1afa23bca7cbc8e901765cec60088f5072a115c7cb88f10b72212c149883120321c44a5f936b91ea5d9c1d488f3237a521cb144fafaa4e29a479f8a7f09aa3ebcbb388f2aff758a44795721968a4dbab9dd73b11d15ff64768b4d20623cbab9dd4db262e5cecbfe8b372e422cdcbfd8ed724322ddc9b58f332c914dae5a592c70b824dacb4d5721b0163b5c90c8b7730262d14b90969b1e7e549c53f8a7d14d202ecc0888f52abe1154314928111d623b40d1889f28924ae4b979590ae435c8447a573b9686485476b921916ee5ba447a981308aa23e4b9d927114fe3cfcb4d55458e2a5512bd7d7af11d5603e01c8167053653dab9dca692a4e2bbc97054079e7e))) (q (q (ReplayFast.packedGroup 6 0x23ac42588e71f0e464ca965625ac4a23928e9d3e11d2e3e84a77d31b260154b641c8e972a5a4c6ca7788e4a32723ac473823b11e251a4a5594891b8a4afa8efcfe10b8224dc22a85bf0b863b14425976b11d63f2c47894670d3a4cc4472972111e60bf48ef8ea723263a9c47988f110965dac4758ec528ce4cc41d2869d11ca474c425976b11d61a7447288f1074a23ccb1a946726621ff43209150ac6b20e49f08fa0a3a7474c76d81b1257e3e828e9c8ed116e13bc8e99150a327239ca96823b1f0e527ca448dc52325477e7f084550b7e170c425976b11d63b14a3393312e725c8447982fd0d3a23941c88fcb11e20e942ed86990d3e24dc22884532a463a7ca4f928328d2218486e9159229a477c8a497cd27121fec47b906d2c6a23b48e29779046a4a2474296bca3a718f48e94e85a4d6466a8acce7122b1437686e8ff722a14566a2f91591d0a456a8a2caef1e793cd660b8c09183e55d46398c87288623c4a9d964f2652316c4468c6f1e6a320cb1fd5a92c7d3f8649b8fcb11e20e947f0884b10624f8441b976b11d64eac8a28fcb11e20e94425883127c241f447982fd237a4c6c7018fa111ca3f8445a883710c21c4480c91152ed623ac9d5845508a64cec7be94670d421a6c8078235220a068c7d3937504ea455c8aa922102f24d4c7df975d2e7252ec7c481cf28fe0c6c0ec81db28a5403e45a88f110964eac4768fbf09e65f6cb97975d2e721e443c792b52976166c7c491d31d1e4c1c482900f1d3246b475196990cde3b94b8981d5009a09d495d4f7da676212c80c88310e2241f447993e11f9623c41d28fa111ca114c22a849505fa46f41c5931b1c063f8445a976b11d64eac7d48f7d20fa23cc425883127c23f2c47883a51f42239424a82fd237a4c6c7d48ec72676406438884530716380c7f088b52ed623ac9d582350346457c8328f8920525d748fb4f7d91da3efc27997db2e5e5ce43bb92b50b363df478a91d30d56139c74790231fb219e4105820704060834481902b1d42011cb75514591ce528c774823b069e4512815d02b11e14cee425901910621c4483e88f327c23f2c47883a51f42239422a8fe1297e4cecb9c4fe1a0fa23cc425883127c25dac4758fcb11e20e9417e8fe1126e58047d091bd11ca4c6c728930109aa4ceca914e519fc2212cbb588eb203220c47e588f1126e580483e88f327c20e947d088e5092a0bf48de931b2c5e4eac728910511d608d447288f12c020bf41d2884b211a3c7421b831911ee54cc2c082751f024dd47d34e519ca2441411a82fd11e20e947d397b126ea0c7418c923b23653946728967d1e3a41b421b900926853c760d188eb046a114c472849507164c6c70188f12c020e94bd88fa922be41947638f8923ef07440e781ef298608440d096bd205709bc81557b18346441411a82fd11e20e94a338fa726ea09d4910971d2f6254ca7f0d07d109620c49f088372ed63f2c4768fe1126e23cc47883a511d6212c9d58fa111ca49c47294fe191da3f8459b88b7109620c438890191f7e41f4479901305fa3f2c47883a518ce314c9f08c8f222a20dcbb588eb275633fc5bb8455126e546c694914d22a23e84b17931b11ca2ffc24a8e5323ee392cbee51f791ca125447688b70e223efca9191f72976166c3bd85811e3a41bc78a8fa90d4251647478fa49ca7239c85894aa9e2b23b478a84e91ca6474abeed31729b6485476b8a6711ca23b45a58861182e3a9c7238e43281246ec35094ab269653fc2ab93072fba333c87f8e8f167e5f4c7308b552f72549429b95151faa29f49118aef28423cf4af154ab91e20e9447588e729d64004a518ee90476024c13a912126ea373a7f0c8b7109620c438890191f7e41f447982fd1f9623c41d2883710c24f8488a976b11d650949858455126e546ca8091511f424c6c7258f9d112e2244472930128123f84800507d909620c438893e1203220dcbb588eb1f9623c49d5845508a6114449b95ff11da08d40d1907d1f9241dc86188b50ffa0e94b009171295656849a9826f1f36051478f9154a0fb212c80c88310e221154aff88ed2ed623ac49b8fcb11e2580483e8455109620c4388976b11d64064aff883727c23f2c47893ab29da0eaca518ee91bda45c447681a3046a5b42a76ca7d16ee212cbb588eb203220c438884552bfe23b411a8b4d126e1144229883727c23f2c47893ab16064c5c60b8cff116a1dbca7693d92a7e58e459b888f2ffa40c4a6d97b32c1e485cbdc8aef2caa3cfc59f8b552a2a597c75b83a52d1e0d241a6903323793ade4308c1717fe302460f957117fe2cdc9eb88f711da08d49f08c8f182e23c442583a524fa3adc9fe94012b9e3b7cb388f3527ea49bc7f2869b11c93ade75b8c512bc21e0c3c387851f42239424a91a91f521a6c7d396991e9a4dd275bd60511da40c49eb8ccf11ee44045a68d292aea4894a108c5b18ea321ca2193f1282e320c92295a92a7657ac5898b152e5253846c681a1215a3adca6196c51b4141f642588310e22115483e8dfb203257fc47688371bea068cbb588eb046a24dc228845327c23f2c47893ab1dee49f48b88a7d295636b4a518ee926a60b7c6ff82752082051475081672b8541f6425901910621c4422a95ff11da20dc0d1976b11d608d49f08fcb11e24eac86188b51dee0e948b88a7d2b42) (ReplayFast.packedGroup 6 0x314c4168d2911d6305c67f82a307023f9c107823b14fa377c59f96e916aa583cbdc95251faa488c9928deb02ea2c4caf58aef2ca937ae67f8fcb10965dac4758fe10b822ddc22a8d2923be170c2df94ef1d8a58d47388c8f11e224dc8ea8bff08a6114459b882d074a0bf4a348e13220a23b45a582a307023f9c107823b14fa2c0c6ef8b3f16aa305ca6d96e92c1e54948098c6718a64c5c90a8ed72f723f54911932515de5954af58b13162a49ac2e994791db237aca5e92e6ac7f45448a488b71ce2475488288ec9e8b3ecca26535daa363e849ae5759a6963b22992cc6718a6305c47895c71812307caba964f18e642d4927941728863cac765933f264a48dc21b8cd319be5d646678feb0fda3d1495f4ddf95de3cfa91bcf2b246e4cfa7f3cb7716064c5ca6d921517fe3b5c6478e7118ce404c6298eab10c22174a3488eb182e23c442582212e9a519c11188e514ce2bbc24a97051fce549cbe391592ae643fc59f96e916aa583ca8a97b92a4a30247ea8c1f244655d46398c8728863b2c6ef8c6718a60af47748c2b11ce29f4b02934b1e7a42d4a9d963e9bbf3bbc7b58dcf1d9a49aca3c8deb1bbe4bc49cf93f69bbf319c6298c1711e230ac6ef960504f642d473c94172af656b26efd71307f645b4a348838ab5b3cac99095eb2b59441617e83a511d608d48828f7111ca5a24a99cfa3257e0514a9990e0ac6b0bf447883a528d21144229845511d6452ca3990c31d2b23b4b80823522e249f46d88e94a3bf3f8422a85bf0b86477ca5f89950e1e527ca7788f31fc23b148ef862510965dac4759635046a170ca5f870f293e51a40d796f51f9623c41d285bf08aa377c4ca93310c5a24dc228845305fa4754b8e839107024c6c4728495252a409c8a590c31b6257a49789368ae3b0bf41d28ddf2a365c04b8e90c326c65402b8ec8eb046a51a4b7a83a52e02430c49784412a0239c4a3b971d2d7a3604a1154efa6c64b043fd914aa6d3011c7724ddf9f665d3ab8ec3a51b0a09bcb8e56bd91d65af4750926b1bbe36a40ce8da526d15c0647582351b625c028efcfe110965dac4759635046a24dc228845308aa16fc2e18ec51f9623c4b9c972111e60e94b0082fd23be430c45b94ef11e60bf41d2884b2ed623ac11a8ec71fbe3b1c47982fd11d6212c1c8931b071e239424a84d52a463a7cb44949f2522409c944946911ee417c6da919e9fbf3f7cb698838a9df53bcb69949f1fbe36dcb80951aa3bf212cbb588eb1fc224dcb1a8fcb11e211542df85c32e7258041d2972111e608d48ef845108a63b14a80975d22a2226c44b889123aa23dc98082fd1f3a474a980d49f250651a443093011d8e390c74f8e712ad60e449ae556b91e60bf44759779233a0d9cab5530191e60bf447589372c020e94a77951b05460a7c95e88f311d624dcb0094ef2ef20bf41d2951b23aa08d422884531d8a4c0447988eb23ca4b640a295332d794c0647293012c4a544c76288e526024c1c3dc922b25521aacaf98619297a5af2a89d22b211a5bd475a8e712e0a544c6c080952845544e47582352dea0bf41d2845108a65af4a898ea125e249ac0a2819d1b4a4afc8cc80991e165592b80d46905fa0e94475823505460a7c95e96f52bd23614b8096bd028a44dc04c92beada74f84a8d4fdf91e623aca3487ef2df23f7c6dac36706c655aa9aed31b2d122392a11d42326ba4afc6da942c9e17110478555339dde49ac1609532a9df0e44a775635a3be3f8422a89371d8a212cbb58fcb11e223b445b86252cd642aca80975d296e454447988f7112e22441d29635041e5b4c7218e4b295623c447983a523a6527c9418861044a5892a55c8e7295654b2b69cfe12c6a083c425976b11da3f2c47889370b861154312966b11e616fc8ea88b722a2224444b90ab11ee5d74a808ec52a463a7ca4f92831ce251a443094ab2da6089447254aba8d223c41d2893711d6239ca759001009e025c7b58dcf295636941c0927eac6b3f842e084550b7e170c47686252e7222dc8a88891112e5d74b3591df126e3b14425976b11d63f2c47896352a46527c8c98fe10b7e3f2c425976b1d8a17048ef88ed116e18942e184552cd65d74b9c9151112e2244b1a9523293e2184a3495011d3e39c494188f1126e23cc8ea8bff2156333c47b8c8f296e34a458188eb182e33fcb578fe10b7e3f2c425976b1d8a17048ef88ed116e18942e184552cd65d74b9c9151112e2244b1a9523293e3a7c75588f1074a23cc8558ccf11ee2c0c64794b71a5224dc4758c1719fe59b41c88fa1278e2ffc96c82a325ce4aec88156af91ca5a24b69931b0f7208546c694bd2205464e47394eb1f0e025c8c951d5874a0a4cb1756d3a60e548c476884b2d125c1491596d30d5657cc8ea86192d5d440e5bb9317169623b48818f2f1dae23cc8098c6718a608847c38e2314fa4a4ca03962727622c2c90f960b1faa4fe491195fb2842583ca928f1918e6321ca2193cd246648e47da920d217a33dc6738cdf100218fc8ea563591e20e9422a88ed215623cc8a894b72a0224dc228845311d63a9c7238e431c9658d48e9949f25062184b12966d07223e8415192bf1d0a23dc96c946911e623ac10a8de71b8a43847779701291249ac160931306b606546ed8f1125fe3c840514e85844218fca4a56359c96390c75388f1074a)) (q (ReplayFast.packedGroup 6 0x104ca2190b519be4ca2ad3c8f318a24d8ca3295a70b8216fc2e1936328ca3b14425976b11d623c411a8edb1ee2519c47284950f7a4b0447287bd092a135c7d49600a583548c74f949f0da24b047c194690e5a3bd414983a52fed569e4768b4b116e51ccaff8f2d2c72223c38795a70da24b04974949f25063bd43ff946910c20e948ad86d111e212543de90451f05456e4728a69044a3e1c4738a7d1bbe5f4459f96e916aa583cbdc8fd522b61ed485390ff1b1a323cb5b95151d92597c914515b94d223c41d28b4b11da31444798c1722b6124c2eb8aef27a62c54be395152bd6597ca9d8c8f265d456e478904522b548a6af5953b265d411639682932fed383ea9d92e72bd54ca67659417246d5c269449164ac9b22dcb26516d94ce58d2987d18507d650ea74ad63b2a2a571c709d0311b6558feb1f906d1c2621847f0882d28d2212cbb58b03262e477c59b94db242a170422a8d29126e11442298b770b7e3b144758fcb182e23c467f82fd20263a540d7887b10fa4c84585930f05260e045ff8c8f1dae45b4b93947b2e12582c4728a67167e5ba424a96352c1e3e0cb1d97b92a4a314ca8a93291faa30241b2926b183e55d49128e0f1b0e360c47586d3208a23dc66780792bea4afc7f5813b19be4384914822f1cd9383e707910522b62d2c7498f34a2db17045bb931729b64854478829317fe3b5c1d2906d105a51a42df8ec511d6305c8b6829305fa0e9442582bb057a4bc417e88eb05d6369c6d482e729f23dac24a9705045e3e0c9448ed2a5e33db497882fd1c2601fca5e90452b4e5a9c1ad8daf29f14bc675092f11be25bbcafc88e4a2db30ac90f932906ca0d849358f6d008e45b47b5918b1dea09ec19d929d1d9a471493a880b221e23dc95f83e7026a371c7f6530f9fc220b4b1f8e9510fa4c3c0d78fcb11e20e948368e1328d224dc2df884b2ed623ac7298dfb2d364ebc97188f7199e46ac9448c5310965dac58188eb1fc2170449b91df26422c2c17e8fcb11e20e948368b3729b61154694845108a62ddc7628c1719fe3ac46c18d871b165c9ca3d9709026e57d4b0588e514ce5f4459f96e9092a3e8c82e96352c1e323c8ea951b2c765ee45ff9111071654547ea95251812307caba968928020f9484496051fda5c4c62d83d92ef95a26b44822128ce088c8dc8ec726f946ae8d5935c9bf73f2c425976b28d23f842e091df126e394c416963f1d2a21f498781af20260bf447883a520da115469485bf1d8a2c0c67f8c671bf65c244728fa31dca4c3ca3489371ca65c24472901305fa23c41d284551a5211442298b0322123ba453e962f294d44266c58d8311d623c46e79155045e083c77a8dd5238a49d4040928911ee239409b9109092a07548c2969f2a3e4bf2772cee523aa3ba453e94a69bf73f2c47883a51fc220b4a34893710965dac47591ab2c7e3a5443d81af05fa3f2c47883a520da3aac7098fe1105a51a48ef84550b7e170c425976b11d63db49ae86d125821e0c6fd8ef522ae45541ad804d294a3a84839808f2d914ca6478829317fe2c0c47585c126422c2c80982fd20da384c430885d105a51a4a6d8b770b7e3b1460b884b265241b41128081222e41148ce878322b54ca64728a67092a58d47c1957318a652f4a3c96e91faa4a24b078e0f220a456ca928c6711da2d2c3dc8e93244651d4948d0ff1e695bbe24a97051f065bbab44c20f253a5a7c0ea5709844a5c22a53cb77166e536c9908b0b2e4e582cb74960f182e2ffca928eb1294e384c42584952d124a447c1928911ee314c994839124b54ca659b94db16ee4c8458597272c165f44b74960f2f723f549118ccf167e51ec53396352c76323ca8a942126522bbc95851ab9b02011cb468ee522420baca7c84951f464442a52d7ad294a46aa9aecf6d05fa23c41d2935d2f5a09bc8ab94a51be251e49e1931b11ca125494a535d9eda0bf449b8ea12e5601fc8cf928926b93a5617e8fcb11e20e94a348fe108a2114c22a85bf0b863b14425976b11d65ce474a8fe108aa16fc2e1973905fa3f2c47883a52c7e41b47558e1323be34a449b845108a6212cbb58cff0ee221e473891d526ba0a8c1c092bb297a4d7c58188eb0b823aac47885bf1c260e9473891d526ba0a8c95d932116161dc417e906d297a3b14a349105169623b45bb9317166e536c90a8bff1dae323c629887918ce404c430885d105a305c42584952d125c143e2915921fe5eccb0797b92a4a3f5491194751e6a58d4533822501025c446ea81cf233a37cc75092f124d6011c8c5916d1b7e0cec88792bea6bf239411280812e2237549af4e95af9a4e24a328e94a6bf46748df935ea6432bbc79d5475962a4b9c6c685d32ef251d279acc5318ce404c17e8c1711e2582c59f8b552a2a302460f957518e6321ca218ecb2bd63cd4a9d964f1d6a42d4a0b8f2b246e4c8499f8cdf248e3fac92192bf2b5201e4a0092e4ac6b2bbcbe3575991ce29f4bac535d85fa4d72b1fce1328d23f842e0893708a2114c22a85bf0b863b14425976b1f9623c47a2963f05fa3f2c47883a5035e384c7f089370b7e3b14425976b2c6a21fc73891d526ba3f2c478884b2ed63f8476285c10b7e114c228893723be51a470996351ce2170c8ea9105169623b45bb8b03262e2cdca6d921517fe3b5c6478c6720260bf41d2845529de) (ReplayFast.packedGroup 6 0x4fbc18882fd11e608ecab981af2d160c3c1899375062a3cb447b88f928e641b40698f87044623a4ad388ef08a2114c1c3804f075a0d0c049834706623e3cb509714a7df040c9f78dcf255647d471391671d3e369c85b93bea557013c1d692ab11ca040c2ac91dd211a265cbf6899711ca013c1d692ab0ab2477484692510b3a191cb8f8b63277d5a56a4f946910c63bc443290172d2a0d047c5548991da4f540a293372912527c47695f72242560c8fa916711ed44864728ea9009e0eb447695f701363c141a081031f1e15648278e4923b9373ea3488651b9e4482b50d3372a3e5a82b59c1af11f21894a8088ed028a4de26c9caef1e763d0c18888f92c160bf4479823b2ae606bcb45830f06264dd447495a7180223bc647845708a2114c1c3837f01a63e1c5bb8c511a520c540278eff1d4a364cc078a672a4e4fe490a8ed704465acc319862528e63cb4b8d8b3720da23dc66796e9167e583c9bf8fd5277e2d84aa4951f28f95aceb45831105fa23cc11d9573035e034c187831326ea3e1c11188f911d2569c4778eff301e23947bf91f5070e364ca33845708a2114c1bf8315009e0eb4476927d27aa3c14b5993370ab2477472495a108a2114c9ea933711da026c93e804f075a430c45a928720fe374c13797df264e0b441b594f6ab4350e447b947d2b423a841a0811129ee0b429dfc99711de441c6008cff19be0eb49df8ef52b320d041a1832f02063e2c80b949f10121c4c3258c17169654945aa8f192a2a56d4b608da0a77f23bc8838c0119fe337c1d693bf293e1c4c9288c171f1e192ca9282d516963c648108b552f1a3682b60d5f5022240827c5cef5266e547c15f8f8b1dde0fb4b60578daa2a56d2a3ec8ef075a09bcae5825f277e0b448b5949f297216fc82754f7881a5592b5fd04f293d5a2e474968b06220bf4479823b2ae606bc47c913524fa23b431a8637061e013c1d685c12d7e4e04bc894f706220bf4479823b226a49f447695f7028a0d04a44926328fa07bcb8a88eea9ef3bfc89996b329ee5e3478283ad23ea56c4ae588e5282614247d391dcaf1b5fa4477568b86220bf4479823b2ae606bc47c913524fa23b431a863706260c3c02783ad2d1623a42e0979127025e3493e85c12f22444c1a091551f1e51a40bd8da728fa5f5cbaf5113a2264a1c0bd9120af1b5acc6e195f724c60d040f791552e2a5e329c0d3e105264e02ab9c313061e4dd4069831111f20c541d6957311ee5f341c3975b229241a445b906d11da026cafb91731dfe04fc6c9950901a60e1c18888f92eb622dc18a97cd05fa23ccafb8eff29ee23b404d804f075a040c782926d2b6223a447785c12d7e3f82936c8e50a1215648fa91dd1f4e23a2a84d50928ca114c474822324da45d49ea907f1ba6569c0df826f2fbe23bc8c28355295f0daca25557385fa23cc188831528b5582eb05831528c9582eb0582fd11e60c4447c966b2519582e209827b062223e402783ad035e4a34318863308ae0e1c8aa904f11d2218ca4f5527aa4e582cab994af2f8d569675192692b4946de01d9166aeeb0204bba55a788ae477e67f8fcb109623c460b976b11d62c0c7f08ec50b8617042df8b7708aa24dc69491df166e536cad3884b2ed62c0c98b91df166e536c90a8fe10b821154694893716ee16fc2e18ec511d63f2c60b8cff236e212cbb58b03262e477c59b94db242a3f842e084551a5224dc228845316ee16fc2e188eb1f96305c4788cff28d220b442e88612c7e3c9c7538e2b290e4d8c7d98e4d1c86391c7258c5318ce323c8ea901317fe3b5cbee83a50b823b14475823503463b6c7b8946711ca1254a9991baafbb23b45a588b722a25d74bee82a3053e0e0495f92bb1f46388c107823b292a3e6487888e714fa3a3c3f98ddf2dd2583cbdc95251faa488c8b680812e22073caab9708a2db4c845858bff16ee23948b684951cfa1ee43e28d8d252139f64728e7d20ad3e8e5bb931729b6485476b901311e20e946338c531d8a305c99082211616519c11288e522da1254ab991bb2dd24c6c3dc87c51f46583ca5e90ff2f7254947ea92231e6a2c4cb789474afbb23c48ea8bff20260e946478e4b1c9a521c42e94692a363e8498d88e5092a5f72715d63f28d23f84228845308aa170c762884b2ed623ac7e588f128ca593447682351c56430c45a8e772bd20e9417e970122e138ae7f085c110965dac2e184552c7e59347e588ed11d624dca328ec5046a3dc447284951db6519c793886110ba51a4228845311e24534a9f8e2b1c8241b4aa691bb29e24c6c74983a505fa52f493e96012c4a53fc75d88f72ef25af28dbc83927c21c3ca9191b71d4e323c9f0931729b648547628c1711e2521c9b18fb31f3a392c6298c67074a404c7d091d52a3623945338bff263612549088ed723762c2c2ea900d15de2c545a597c72c1657ac59f97d31d2a5ee4a928c091faa307c91195752c9e31cc85a924f282e3c6c7958ecb246e4cfc66f92f5082637bc77d51b7a8ca593499088ed169a604c585823520623b6cb078f7128ce485cbdc88e522da1254ab98b3f16aa5454b2f88e511d61154b2688ed046a51946478d29126e305c47883a505fa404c8ea960124fa3e8c5ff908d1f5230248db84d71c82307c2ac8c532e725f34ab8957523b6319c8bb922318e653648b88c872c0a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x227cbca8fa728c252caa95d52b11e937f68318e96a7c74f8483193e2aaa723b4aa988e91ddf3e9c47988f51f63569c10f92ab11dd5d8e1d28fa0a017402cbb1555391da23c47d3886311e623a4a4f955311ca49c4473821f2fc5554e47a8863293e3e9c47980c92aa65f8c47352c3a7d647fabadc311062a51ca968cc0b183e59a285dce7b21753f867f0821d11d24b4447288f52aa623b411a80c92eb64b0caa988ed0c52227cbca85c1019243a425484a72ea6418cb90962908a6086c2288f73290e3a5c76683a11f623bbc8b78dfd29854b0e47884552fc95d6e479975b27020e947d0575b91ca23a447890e7275223dca8b88eea5b323cc1c882fd25b25fb2bf2c0c92cf6521cb3695a711dd554e31480c92aa622dc7d3930b0a225f94bad914d11e639d4ab18391258623c4a2f88eea5a343a496888e9278a3f8447253c58b82521c47388f507524f1405e88ed1f4e23cc1c88fa12a5e4e0447852d191ea239c1d490e901a64b44476845527355f065b197c116c1437e6c58d8929b1388670b8e192091387e70f8e21209136066c08d8329b1455678c8e7b29ed378647c86292ec1483e5779526a9ab5354973553591e6314c80995349d73217441e8eb8ab431cf439f8838a59f49cc5aa53c5a78a239a783c8f90aae155486e4fe191ea115c7f08f0711f223d48ef88e89e0f115447a518ba1d23b342f7918aa22748fc62d57739eaa3b34bb94fe19fc223cc47a911321d23c1c47c8629113e3e9c943914911da1dc479194e92f193c1e22a88f4a5a3239c12192d09ccb1bc443188111cca3c1a939caef2409427e477829305b246da7f0cfe111de23d41c7909f08aa23d284fd39b290e427c47892730a12239c346952ea4e7187c889927311d1427e10f92aaa53f4a7c84f4fe191da23d48748fe1241614244738243259d3f868898fe108aa23d27f0c8f90c5249cc47455f38ce657cab3bcb551f15444e3419112ab67173cb9c509fa13e3a8aba4d60526c15d0647797412e92526a6d0c2992e915afe7bd96bea65b597c99654f7981253daab1c8632d7d504eaf7963aaf4b2cfcbd25113a226504cab18533130a444c47788e91b4256cc4785563a22623d4874956311f2226cb3b978d11d9558e22a88f4a2271a14889956311f223d447484571fc1558e22a88f4a227444cab188f111de14cc4c295b391ea0a4c1d2821f255623ccb1483152a3659b49799130aac723d4add88f711de43a42f891130a6614fc2a08a7d094e517443184a1262e501c6ef9809242a3004358955524324d2c35386b7199e323c47a88e915de1704ab1821f08aa115c8f18cdf1a5233fcba997492fce2124397873d21ba30b460a921f2b6623cc62995a12026098cb17949b1faa537485695251e324894a109231241e33dc67393cd2886321c6398c67086e0ce487155b3afbe479ca1495b31d45558e35888ed0892052c47a94551c461a4c10d8453043a1144ab19551203e3bbc04c8de10816455447982fd071e098c935919b0862437c481829b0742546a8aac4dd113e3d542bf9720a22723d488988f111de0a4c87488e711ea087cbc6976711da3e9c4795113a22623d422a88f8a227239c47788f5222623d4874978ca22723b445b975b1f4e23cc1c7952f0b8223a2a97c8f50752087cbf1952f2ea53e9e7279134a1bf49ec74e90df026a468aa09c8e90b123e12ad8c2a127015e3647383a901364a2a6d0d34521cd53de7cb96b2afbf23e49b1967aa50f1dccb3d55a1a40a545c53353bb81c24eea741c8f104f60eb4741547d818e4c0aba4d3e105265d244175583843e2dda890d0c31cee41fa802c3f51cd242826cdcd9b1b4a40126cfcd971b3e4012baacf3d2a76300447795a92eaa43e2b71c4372dc557de7279076a59323b45a58625259155d64768b4d2062586aa58d4b1202215ac712532d9e324cb4aba5693a0625a4a7c5d0312a2936e647388ed012236e2ad7c8e7075256bab29d6692ca54fee8808c6718dd402e18688f4b0073024c014db99b72402a840d2cf11cd46e6a3391b89b635f1caf5953b182a23c4ad493eb21f152ce47681b511ce52cc11b83a91b61551e60590c09fa722dc7e95267a4ce23e2acfc8ed2b3e41d2824d0492a8e23bc88388f0a9b3536484093faae3f59d4aa79570afdb23bc7508f4b236d4efea9397d515e146de1ca91b6a557475447a4dcf91ee3a7493d813521a94fbe89596552bd5486e580921aad673c64aba954faa9e307a9dcc8e707564ee2b4acc510f06314ab05d43d1d395226473804b1e09603647782d33019465604c8303232943be477933721dd364e472850926795a2e220973ea69323c416a83a322ad5ed60f7904d2f694a36476809b251a25249a4557385fa23cc18888f9062a0c4c187823b2ae606bcb4580d326ea3e1c1bf838708a6114422b946711d2569c4778d93044a088ca44968b06220bf4479960b047655cc0d780d3061e0c4c9ba8f87062a23e411188e92b4e23bc22b845108a60e1c02783ad132e51cc796906d11ee5a5418883152c1623e417e88f3047655ccb4581af061e0c4c9ba8d932d663cb447b8135199e51cc836863301a63e1c1118c5116ee23a4ad38c0115de3cec7a18b37245e485476b822514ce549cb74960f26fe3f5459f8ea911de323ca33845708a2114c1c3837f1a52013c1d6904f2b96) (ReplayFast.packedGroup 6 0x391e47492d911f223cc8ea903925b223e472388e911e2218c389871511ea5c34a5f80c91e0e391c47887092a2e23ba783c8f71136211c8a88837116e3b1447682351ee14c8e67795f5077a526a723c8f311d24b6447c8e4723ab23d406495a723a9391e47488f110c65c34a4f54478776104c93d92bf288d5f96bf28e4711ee4c8c4769039046a23d40648f70a6474b6447c88b721554af679390a09c8f391c47a553785b254dabadc457293d391e72388ef25b223e4ad388e89fe3421c8db51c191e23ecc3c991c09c8f5f944748e4725b203247f8975b11da08d46ba88f91e6659b418a830f1dfe569ca8096031ef24af40a2909f2186558c99196452f563a82badc8f9113e5d6cb364ff181924aac4794e4791e24b6447c903901925f944748f3310c6527c3898715297e545cb3588ed046a3dc2b15c8f9116229f447388e910c6527c3898715297e2bbcb2a8b032ed63fe442488412ac639d4b158e471fe23cc47838a68a2c716e485090d722c558569689614afcb23a40b4816b02c6059cbf288ef241623dc42388f501923bfcb3690a111e1482ebf288ef02c6059c47a8eff019259b4478839525b223e4905889f128a05ac0b488e92ea636843898715043246f4aff94bf2e4223b4bca8f731d9a42e404c834b21464dd2905c8f524165f94a8b88eea41723dc474884701925f9447788f302d605a495590a111e13ee6944826311ee162444d8fb8a783488c9e057e591d24b6447c95a711e948ce91c9232a6cf48347da52d988aa23d288cd53d19ee42f491294192842334c7958ce322314eae9019418af8b08ecbe250c9875a026c864513181763e1aa74caef2a4d553e67f90bcad4707e4b5157b7913e52fcbdb50f5aaee43d4aa7541facea5c7c87ad0f5283d458e423884b25f64162bfac25f05de43b29e0d42127814ee647380bd277158de809943da44a5944916943ca67348e499c5233a4663ed2777cc6f1c42574ab3bcaef1e7d48265779208a4e7316c94653c19c7e50f29a2d235279a3c3c66f53a9a83242f466992ea9e47334c8964fb1982a23c490f8e7b26fd4a369138c6f28423cbca1ed231288648e4a9e93399f6a33dc919d0bd2419400e6419002a493492467a4f2b9e5648ca94ccf2b19d14f369e69232a25b4f34674521598ea3222913cc73244d3cbe6398c889e6f3cdc7974f439e86485291ccd2924714836694920ca2833b1c8a057b5af6a23dab26d64d11f13d167a288f8aba3574447a4d799af244b2a35d46b11e95deebbd88f2a36f46dc4774e119c22385494c57abaf5623c28b9d17311d946068c088f6a32b069c8ca5205a40a4ce26bacd7528793c9638a8f24a65b4cb47f05205aa4e481281cd03911ea4a3447c8fbd22ba23cc7d888e8a07323a494688f91f7a23c4314903920d21ddc45a91511e4652dc9d4821f11de4d149e09753067237f2843c2fb210d4a9e43192a6a51b115447a57fd8f965472b34cfd5244958564778bff2c2936c696d9754aba30a4cae85531982a23c453f88e72a6236c2a58d3eb1e795d16ba2856529615bfe82e96fe9f7b3ef422b88f4a4bf23cc12d925f0666466abe2c3ad009e5f12961d605258659a2781c0971e054c5e98b97fcaecb0204bb2561598125852b58d6b12519483e90792732ced54c6ad497c12a624d6ab51d6a31e95535696d94e129a94e0613d9742a49f319c92754f3a09a53ca7d0cc092a9d493e927954f18e5595e6339227244631cc8098c5129ed553eabb954f26c13ef67de88f908aa23d283cd0792d72595aaa9ca950ada2a4a896c8e701360ea4896546b872a54aab2bd65728d54b0e4738a7f25853f8660a88f12cbe45527dec62911d223d47de88e911ea3f84aa98fa127023bbcb1b97f51f6223ca7dec8f711363ef42c4884722c61fbc22a9150afeb239411a83a50b8218a444f8dbb2bee5fd445888ad043e569cb0091bd11de1424a748f0d04361a9c898968f0aae4a949d556379dde4e041d286910c5258dcad392d908aa4d9cbf2920b11e54b6611a88ef2f561154bf292d9027e086c10e8dd924c55eae13797aa9f433f847d088f5074a0bf44749259270223bcbec951aa3ab47544774fa190c63f84aa9862911e657dc7d088f5074a36ecbc68fa70a124f8c47485c12fce3c4c424951b205e3c3489853e39fc223d49f188e89f4f3f8447a88e511d24f8e1d28863293e5f9406493e2af1b3f8447a938111d13e8610f9600a417482c7d054b386220c5492b4fe1aaa63f8431488f110c623a434885c121ce4964bf3949f1e2623dc47788f527c2212411a94b311d21704aa988f110c608d478988492fce3f8431495f7116222b4bc68629113e57dc45688b12f2a23c447a8dbb1f4e218ca4f871527c249644778f130b821a4406490632a5646f422a88e71ff64a1cbef96bf0afe084c10d8ecd1006498c84791a71eaa44e48678e870abe4a92bc6c8e509ba5e3428494e9205e1a9ca0487b72f055e3647a88e72f1a010ca3054b391e6098c17e838f1f8647d4a599541043e5f8c473913b08aa086c75f90dd1e0e5f2c9e2906d27763da29e2c8632f2a45248478e472d7d52ce47890e711ee23d492c88f311de0bf4b8588e4a27735ec89d4dbb86220c54b3d54618c52227cbca88f51f4e239c121809b07525184b3d948720ce087c6dd8ea1027e45caa30c8f50c52)) (q (ReplayFast.packedGroup 6 0x3aa4baa8ccf11ee5f447d88fd511ce29fc9f58c5b11ea323c22a845108a654c485788eb11d223c480388ef0b725d049de966aae8323dc47588f110d65dfcbe150afa84e23b2a98d7c719fe23c459b8cdf2ea61c4c38a95ff11da2d34aba9531248a559c88c56c1af8e2cdc4768b4d2aea40c40d190f92b5229f486f8d81046e41eaaced245242a510cace9101244a5064b60559d98ce595c92194212dee5c36669970ca02b4ed49ad92252ca256a4a109443248a54f4a0c901527e25672a13d7532cd61c4c38a8fbead8350849f857c391ce08dc0d18f530136525cbe197b4aacf239c1d4949729ea57d4ab396c0a2334854a21928d29ca4462b20ccdf11d616e443596410b32319ca1390ad25194f4e60a8c011812307c47788eb0b7244ac478886b166e5db4b0293d30d7230ac61690df1b0257acaac93db215e2d2c3048d87026e0f84abc53a5a09a070c0df9180a92f239c11b80d329393e4622b88f4a093305447895a92a623c5c82453eb982a4fac478516391d2458c47a88eb0b72211c7c853099f7e4c228b1c8e511e2458cbaa949719be23dc6678a6724222cdc91793bf16ee5f44b74960f1f622cfc58088eb11ea44b44738a7d274a4d2c7e68ec911d223d417e81a308a6114422a8c8f086e33fc60a88f1166e23ac8959007223e16e49b78e9511de39a46d097412cbe507cbb6838f237a43d41d093c1204257d411194a0a25b21acbf1975b11d15d5649b88f4a92f458c5bb8ea911e223ac53388e511ea323c22a949711ce29f49a588e916023b2447588f1095223dc7878ccf10d633fc9088b37245e4efcbe896e92c1e3ec460a8b3f2256401c2dc936f21523a544778c0111da2d34b2f941f2eda40c487a8aef20264894baa942118ba5944a2193cd24723ed490690bd19ee44b4669941918de480c6338e2120921dbc37888b51ebe5b62a4bc8e910d65f8ca4f51fbab16526486c53eba5a258149f591fa9f9b23ac4768fcd11d6525c47653a591ce23c49d288b51cca58cc28292f8a92f525c8128ec2a2c7115c47a570799de4ec41df81ef2e0d558622b88f49e833d0470d9560a18f33dc863546da69643e2bb6cc15166e4b44bb695749b9757ac962953aa533335494c53d3a5a25814a9d8e211c3e4f4ab86d29926733cac99c518f908e16e441b4ea99d5223c447588e9231e21ac42385b9106d42ee60a88f1217643e28c7c45711e942ce8598f3c9b8f04d49aa4ea99d5223e422a88f49d533aa46e388f111d623a4708845711e938462da86350c6e43626e3cc5314ce484459b922f277e5ba45bb960f167e23ac474912b16022bbcbe38e951fc223c46e390070b7221ac67f88f711e6384413197d11f623f5475481af086e333c60a88f5191e0e3c22a845108a6463c47a8dc71c2223cc1c788eb11d223c480385b911ee098c75481af086e5c349de8dcb2e825c8c872907b041e5342b86c8f111d616e447686330c625e428c7ccdf2ea65dfc6d087152e8245ac8c78f0111da55d4afe92d118b65c34afa90ad2e0e5284302946728d94ef647586330c624362b19c8f111ce12a443593a5116a1bc43e792f9234e58cc9de905c9b8f115c47a4f019f9a3efa708c8f111d623bc708900711d1384622b88f49f9b1bb44398fd29d533aa449b88f4a7534ea49064ea99d5223e422a88f49d5323a475488f311e223ac47285b91f9a4a0447397e32ea5511647585b910d61abca22850d21b23c4c70885971e013f365339211166e48bc9df96e91e8623ac75488f1200e300490c85b9225633fc47b88f31f9a10dc6678b3f16022ddcb078dc71d5223ac7e688f70b7223c480388f304c610dc47a838f05fa5dac6d092fb22c6526c4b5948321c9371e66f97532ed64f8438a88f5191e4beca4d8455071e2bbcbe38e951b8e4b64ba8932324c9371e9d297389b9739a4bb54ea988ae23d2aefd4192dee4b5caef9242a08723cc1859042a6df23ac2ce887309521ae47d64fcd9f9a4dba80ad2352029558659b953b2ac247eab86d63711e54dbe47888ef11d6401c47453bfa4224efa96ccc5311e63ec496c5809b0124dbabf2d2bf074a46f2723cce3218d4b667f08fd527814756761911c9f6f239c11d8fb6a18f4f348634e77886655929e0cc6720264f0281cd0391cee475496c88f91c8e5f9447488f52e1a23d41d280c925b223e478382351aea59b47998eff062a11442298ea91b96371ca80960324c6430cab195112c8a0d0cb8996a32e295c36ad388eea07340e473b823523aa5c346288e4725b22ddc47a88f911d259e41ca88f9301603247838b4d11e2218c60a889f15de3cec4748c8f1e6633fca4f95a70e261c5460097b7297e319c8a495f72e42521cbbb85bf256a3dec8de952b199e3b343fb93d11ff629f4b158cf11e7e5554b078fb12a4a3f549ee9227284248c491c8fb5241a42f467b953d288638fc63d81a3269959e6ad388ee9cef4b6447c8e471e0e23b28eac8f523aa23c447492d911f20a4cad388eea3ab5f941fc93e111d2218ca4f570dafca23a496c88f92e1a18b431583f72ac64754478570da5b223e4bf28e472e1a3c1c4768235113e23a48a4979511ea4754bbb87730ee223c447b8f272b4e4014477949b1f72068c73b96789e0f189445b95f6ae1b23a496c88f92e1a5f941fc93e111d2218ca4f570da3aa23c2be1c3d72f85) (ReplayFast.packedGroup 6 0x2c0457798052a764304b028c5b287a48cc677909b2c8e43e29f8d3f11ffe4eaab1bd211245e4efcb74960f18a6300459f8b552a2a53dc7a1921926fe3f544798cdf199e56d462d963719de3f04aec96189fa73f4cb8d527388ae23d26e5cccf244e50845a688f71b9631ec63e92d720061eccae693b124e5372e5a68ccf11ee2cdc71f94432a7a48d4975923919a63ed4a0c920d18de42f462d8cf71b965732707cd811c1d3f0662988f3199e23dcb1b8cf110560fc47e09225284248ce66788f72ca24914a2194192a7a334c975d23525d648caacfcc6f275354f46778cf1246a0fc44159239276a4ea47da55bd981238fc60f94432c0a56f4b8654e798b64914b2896632e19480645c92009f432d2c7a38c172a4a39647d0524da78249349464f4194fe3d04473570791d65c1c88e85b911d15c1e22b88f49f43593c7d053898c624e2277cc38f2085396659b8a67277e2cfc5a58b551cb15146a288ef91d415faebf59706a80b4ac4b0c4f419e8250129d6c8ed11ee4eb4b6a90c312865fe4a73959ea8a3239c08994509b3f23bc4738cef19e2426c1f683f1217e4ec47a58ed509b601146cf8d9b23e245ea85fc8e7046e5144088943b2819501659b8a6711ca56a4a028e1f1d6251ec85f4e59b00a571ab27cc092c9d3f4e3778fd2ae8b2394ba28e592159593e60b8c1f2c9d434e973946ca5bf31bc74a92de9ec312942a7540b911e502a99bc227266d414ea689792a80b2cdcad490df1b025364aa494049dfb045c48152cb9d86532aa64d4b926696016580980511d551b653388e511ce29f4a36570da44a5064a10970cab2f2394131838f0f0e565a8a3d14720213d4e47681a30892239ca4b8f532b825324a62933507a65ed2b27cb3714ce5cdcb275405a80a43e29edcc5b2b393a6e47682370346361c6c494c51286567abacca672eb223928ebd1d71d364f6a6d5cdab06a5372e6e592cb2ae94b567ed92d511d63f6c83c8efc9c1f56a46e5cb37215a4044b948dcaa0072cdc96b958d2006383a7a0cb3714ce5f1caf58f4111c93c1647380d3046e3c1487492a0a72b239c1d6827b11da068c2249395046e026c189948920a551163179444a0075f04a3d93b4a50338449404f919f2223e422a88f49e8f2cdc53393bf167e2d54908922f2dd25cdc7a34e13ad0a384c7a3580591d22bbc8959804acc3319c62d8c6f19be333c47b9661248654f491a92391f6a483485e8cf725d633bc6788cd307e220ac9da9002a3cf479c7515615ac2a316a712c8e520225d1471284db0f6e3d828a3d1472e8a389486987b723593e467c895f71e4a23ac2e486af2565535ea2a8e9ca35b1d543e491ac9e4b23c47c895f711d617244358f2511ce1acca6b88e89e4b23944788f912bee3c9447585c91d524a6c31b86351f92413c71a88f10cfa1a043768e3c9c6b1bb471a529b91e23aa47c888f52bee23ac2e4886b253538f671e8e391e9d4a6e476965b075223ac25181a3043e4a6c47681a3013623ac47286b30d0e19fc9f4856d23ba38dc8e68ecd27465e7cbd1565ba186111483b55f79d523e44afb88f508aa44d2afbc8eb2bee239c4788f912fe61724b2d86372f9e4362b2dc8e5250223a2afbcf9111d617244788ea911ea57dc7c8868311d63e44478965b1d5223d42e4889911da21ac9d097f108ae23d2bf8c82f0e2a393cbf855f7abee18dc31a845721b157de47588f50b9223b443595f72186068c94d57f1abee430c8a497f10d66388cb979149290e0ea404d93a32dba419c0a19133293a5d1c89353a19d52596c44c8f912bee430c47586a50d6a23b42e488f110d6239447a93a1115a0ea4a59809b27460d64b328ecd101a49a426d87b326da115c47a536da14220bc9b687dd0fbe1c543db951926c61e32b2dcf9111d61724be7965b2586507c7c888ed11d61724478886b11ea068cbb4565ba23a23babb4c8ed08924a6e06988ed11d60ea404d929b2991507e47888eb1f221acc2e488f710d65dfc47a92c32f8623b26c7d5c120fd4b0ebe788ed1f2223ac2e488f110d63aa447a97530e261c547e492c303464f7c06988eb20ee4de41d4809b25373b3494d8d8ea5874f7c4788b3714ce4efc59f9211245e5ba4a6e8c152f9e3e4447585c9223a3004a9288ed20622d345aa8b0115de5f1c474912b2bd6590c3598c09183e4b0c87a8f43242e3ec4a0f976910925f9c53f86a50d6a5d4c38a87131f92323c4728ea911ea337c67f8ccf11ee41dc45690f3206e596c8ff95a918ba50f4a4b90ac9c8f337c667953d11ee4e14856941919ee334c66788f719be42b47234f919f2223c447588e922c621ac8c7516388ae23d2780d66b0c663c0431885cb2f213e467c888eb11e221ac67f8ccf11ee299c9088b37245e4efc5bb97d12dd2583c7d8916318a23f547548c15167e2c0447288e915de44ac80385b92f8e300474a8fe127d64d2caa288f5191e11547e68f0f27a6316cace96c12b16526486c4fcd91d623c443585b90952484459b922f277e5ba4b078b3f22562c04be38e951fc2300447797d11f623f5460a8cdf1f9a4dbc8548b4d2aea5db462d90151b06361cb2095f526c64a3488c8c67248a1bc445a9048a7d7305459b8a67277e2cfc47588e922562ddc5808aef2f8e3a544788f91200e30046048c1f22c63144908922f2dd2583c7f088ef0b72))) (q (q (ReplayFast.packedGroup 6 0x459ab9cc8f5126e5c1c7c888ef255623ca8e5c8eb2ed623ac2dc88650d7252342ce94cb1f7e472cb9c85dd1eb55b5647496d511ca3e44b83927321b6493447a88e7075a23bc47588f72eaa44b410b821b288a3844476809b292e4a2ca4482c32f12596c6bf94c52a423fd46e981352a22097c8c1512d9f2249cc86d924d11ea5b54baa88eb0b7244b4a139394a25b5c1c6008b3716ee3e4493990db249a23d422a845108a65b54baa8c6719fe239c477910711d6333c47b8cdf225a3c0462888ed169a323c81895672e6d5b567c8970711ea23bc14988e7075a23cc17e838f2a3549364748f912e0e23bc47a8293249a49cc6008a6724222cdc87c922f277e5ba490c9107182e487c47390db075a319c67f8b3f199e23dc10f845308a21154b6a970711de239c7c883ad249a23d414990b108aa44d2b6ac8ed169a53749ca90312ace2d54a928cdf2cea323cb178c511e324a3462d95b5300a590a858c21f2c5e23ca926d70711de239c93990db11d616e447a8f910526493413d90b101a64e54b6a88f71e1e11545bb83ad19fe29fc647962f18a2396478286490c9a41da72ccf912e0e23bc8838c171802299c9088b37245e4efcb74960f2a4a3c6487c9219243e59d46338b01199e23dc4728b4b1cb23024ada924f18b6510c637959d2e1a58649c290032aa63b22858d6d511ee23cc1318437071e42c487297512ef25b3ca41927b29724182926c8f508aa239c069845108a63e44b8388ef220e30045339211166e43e491793bf2dd2486460b921f16ee583ca92967524e6436c67f8b3f199e23dc66f924d24e623ac88f884910ca527c66f88f508aa239c0698f912e0e23bc1498b770b72436c1d68cff199e541445b859d191e58bcb2c88f31cbe4ae471697711c523b3cbde91cd0d521aec7d085df1c4949364768b4d2062559c5aa95151812595cada924f245a48c491c8fb5241a42f467b953d191e510a7d0cf9111de441c6008a6724222cdc87c922f277e5ba490c8c17243e583ca92967518ce39647d095b52499436e4748f9111ce49cc86d956911ea0eacb8388ef052623ac708821f27da115483454c9a99236249d65569aad25c1c7c890db1f8e23d43b782170426086c22a920111de23b447396d51d360eac14988eb0b9223dca6494d11ea5532647b96d5209a4eb46c594c921a15346a5c83c129a24cd27e3cfc711e9436e47488eb24e6436c435956911ea3e4447383ab2e0e23bc14980d327da115447b85b9293e5dfc38987152fb65f0c47650db91d23e44b8388ef2ad223d447383ab0526436c7a990db191e239cab4970711de23d49398b771f220eac14980d327da3f1c22a88f71e1e33fc45c947320ee41b40d78dcf18a22bbc47585b922565c1c6008a67166e4efc880845511ce034c53f8b3f1602333cb2a8e951e8e2d2c11b8649254243a48404f47982e3d1ca7b8a6724222cdc91793bf2dd23d0c90b946f1faa3e44580964f1e82539a6e7c8e701a6114422983ab11de0a4c47b8263071e4bd4ae8938f22d60c5c18594832a3e373c0e98d77041e5b8286dd78911d5520eb6a88f7209a520c86d4fc7ae0e23bc47988e701a63e441d582932c5d5e26734911f11d155a69398cff11d623dc45a88652ad21724bc493e111ea3f1c987876f2ff25cb422a88f4ae5b41dcb9686350c6e1a2c647979111d25c1c47788eb10ca23dc2e4977f19be239434a959718a23e44b8388ef220e2cdc53393bf167e484491796e9226a53746008c172a4a3c6447388e50d2a43e490c937f2cea2d345aa81af220240c41d58ccf11ee087c2298d9f287a316cada98052c85565e3c19596a61f23ac43295690b923f1c7c8970711ea23dc47984370436114c9874fc791da18bc47588ed0d5e3f1aab4c8e911d63e44b83927310ca23d4229845111ce0eac477829301a64fb4a3288b508aa452c836956911da4c3c8188b4d16ee441c59b964724e623ac432970711de46847c888f508a6239c1d5829301a64fb4a3288b508aa452c836956911da4c3c5a68b7719be29fc533912d191e4fc2b23cc5111d644ac8808c0114ce337c67f8c8f2c8d468647488f511ce034c7c883ab2e0e23bc14993ed116a49cc22a914b28ca55a4476823711d62194229845120da4c3c47b85b92efe46848368f9111ce0eacb8388ef052623dc47282630f061e1c1c794cd22d650cc9c7979328a246e28d0cc51225644048188b4d16ee337c67f910718022cdc5338c8f2c8d4c3e47383ab01a623bc14988f711e6098c1c788e90b725dfc8b582d705aa4c3c479807f234242fa987cf4b026e4c3ca6855699f22239c47a83ab2e0e23bc14980d327da22d49398455229645345338b3716ee23ac4328cff11ca18cc2ce96592ad252347618fd327ce203c64788371c5a389c7148e8d1cd63a247488ecf2f7a473432286a90d762d2c5b189052c6e1edc71d85df11d14fc666788ef220e30049088b3721f248bc9df96e92432583c9bf8c172a4a59d48809031167e2d54a8a95b52aee4894a1088eb19fe2c0447b912b15de6014a9d961918ba5944a1e944327e25faa87cd22f1e855cde5339211245e4efcb74960f167e2d54a8a94f718123d0c90c937f1faa4a3462d960521825cdca9d5647999e484491793bf2dd23d0c90c960f26fe2cfc5aa951518123e5cb8f8f19244a508453f88e711ee) (ReplayFast.packedGroup 6 0x55cca8d838d25e65214a1d933d28124ec476392cc9fa713cc47c88652a0a1ae47e987951ec1396e7ff8e5b11e93cc659b8aef2a4e2cfc47492051e624b1272dc8f3071e23c414983a505fa546aa6ac45511e94b16a8a9359166e3a54a8a92c529a93ffe7ff88f908aa23d2707cead1c1d52f647982fd086e52f4bbc8ea09fff23bc47495a711e956ce2e895b29d6731bc6c095d2a33f23cc21b807f06ce0bf48cf4efd99de33c484d95f507da045477e57c1966e29fc79f8b3f16aa239c53397c12a2a571c75995491ffe3cf26d2cda511f2115447a4f8591d2170447286951f0a1ef424a884b1cb640fca918830af833cfc59f8a6711ca2d54a8a95c72f8242ca6d2c8f12e0e239c6d288ed11ea026ca7555f191ea0eacae854a384ea528a6d2c8b711ce23c46d295f1200218bc47a83ab043e44d4a5b95d111e5400647895f1220e36945339211166e48bc53f8aef1e7e5ba459f88e92e0e239c0278c1716ee5f44b07921f11ea323c14983ab08ae034c67f95a708a6114460095252cea4004781970711ce22dcaf888f711e223d40698fb729d6400410c821108a2114c1d5829327da54fc836834f2e313c0e78196012b9658bc9ba8b4b11e6314413a8b551e325c4ca1990b72a295c6647882932e265c54a8f9718a00323c4af89107182e299c9088b37245e29fc5778f3f16ee5f4490f96e92c1e23a447a970711ce36940698fb72b4e3004a9296750756400422b8cff0526323c11d8b3f009e57b447b97072be223c447a829311ce0eac0698fb729d622dc229845127da54fc836823b28ca4dc411196a0abdb5804ae5962f2bda2d2c4798c5128f62d5478c951528655a861a896a0abe323bc47495a711e9369622a88f4abdb22dc4788f4b1d423e3caf68da52b3257c2b50c8f1069e0cf4b8996a11e953c0e473823b019a3c0aaf6d0172bda5c4ab83d70711f2115447a570791ca23ac7c897072daa372c9b788ef11ee23d422b8cff126e11544358f0f220e30045339211166e43e491793bf2dd2486459f8b01199e23a4577912b250216e4be3963b16ee384c74a937f18123e5cb8f9805191e4aac62894f723f623b45a695752062068c22490c12c0a316cace946d23c623ac25485b910d608dc04d96e72f5e473429d85370bc2177c8ee580591e623bc49b92aaa3f723ac43591faa6df5c1c5339211166e48bc9df96e9167e3e44b6a8dcb26de53744769031034623d447b88eb11de115c67f893708aa3004533921121f248bc9df96e924324dfc59f8b4d16aa23b44398cdf0952441c5808ccf11ca23a457798052256447c940949f0b72590c647884916ee1ce497690a9181254ec7cb971f21825814abb970d249e21cc66f8ccf0ede440445a963d1e2e451cbc4524f98ce595c92792ab2842510c62896612a7a316ca3692eb18de4a3411b8cd319de54e4b04570d91de4aac479559f98ce337c667959f11ed4dbe9b788e8a7030e94a2a9380a3af1dbca264dcb9b9623a2b9cc76f2899372e6e58c8f2e7223d422b8cff126e11547c8970711de0a4c6008a6724222cdc87c922f277e5ba490c9107182e487c47296d526962cfc475912b23ae23b4a6e81a32a4a59d4b8697390ede475c47681a311d623d42dc912b1b96323c22a8f912e0e23bc47296d5269623dc5338865289a5dfcb4a88ef220e305c6008b37277e2cfc908922f2dd25374a928f1921f2486490f9675169a2d5447681a3206223dc787845719fe11541498b01199e2bbcc0296432b6a316cace96192d825e9c5bb8a7d042e0eac86694c8ae1b0e949558c511e3223b42248c67182e300459b93bf167e484491796e929ba54945a68b55206223dc78788ef1602333c57798052c863024ada924f18b6510cace8c6f2c325c34bd392d72b1a41ac53e51d791d623d422b85b911ee372c7878c8f2e7224dc22a8f912e0e23bc1498c0114ce484459b90f9245e4efcb749219220e305c90f96d5199e239435c927116ee583ca92967523ae5b5447a84572e72115445c876f11d61ae42dc88652fce16749599757299658f4a0596391fba3d7cb8d89050dde5ff28ebcc672556475c6288f1911d616e48958cff166e4efc59f8b0125663f6c71f8aef28865f1c96f970caf13323c8839577287a316c9558c509b9723a447a845711d62194647973919fe24dc22a97071802299c9088b3721f248bc9df96e924323e444779107182e487cb6a8b3f0b725dac4248dcb11ea115c475976b109216e4bf388f72e0e23bcbc4886519be323cb9c8cff08aa30045339211166e43e491793bf2dd248647c89107182e487cb6a8b3f11ca1dbc88088b5289a472cb1e9465281623b45a694dd260e40c45aa95252cea5a5478c98052c8656d46679225284223bc14988eb11ee239462d943d246633bc6789619105254ec5bb86b30a121a547318f512e89372e9558c511faa372c22b88eb10ca527c2dc966b0b3a22dca6592511f7d372ea6e95251e32333c63392272842305c6008b37277e2cfc908922f2dd25374a928b4d16aa23b48188cdf160223ac47b8aef300a5f1cb218c092b6a372c9278c5b16ee510c63786b32a7a3d6497592d52a1d50ce6678c67244e508466f8c0111ee3024ada959fa49e316ca21959f25195a5683688ef05262394628969504c60e3c3c3916b28663ea4a3390529ea347747a882d923ea)) (q (ReplayFast.packedGroup 6 0x1154a7992f511d2218cbad87150e2657fcb5857c1ae0e23d4228845308aa53cc97a975514ce5a746008b7715de23a47ff8ccf11ee337c431975b191e1c5438995ff169a5f049088b3721f22ddc76b922f2a4e5ba4b07937f18123e5cb8f88ed034640c45a688e708ae33fc11d8a7f2fc649f4a4e96012ace3144ac78c1529ee50f460f8c5b25a25814a58953aad3f3604b4f941ca693072c9a451a3826a06a48d15349837a4dc2a79d2f511d253cc47388f311ea034cbf18863293d53ce22b88f4a97716fca5d4ef991e6098c77c50fd91e65dec19c95daad3b23a447a845723bd35e64738243013635e4b4e90fc9fff3ffc97a88ef0e12218ca4f88e89fff115c47a52f5a5ea23e422a88f4a5eb23c497a88f505265c1c7ff841311ee3faca79827b28aa0e9477d8eff2d1a4d24b8992bb1d3a0b5c22984512a3e55bcb8a904d028204dc8be9719032639dab8cc8f1074a09ec7f58efb1dfe515495d8e9d2ade5c5409b82932e26547cb8c933703a210fc6d554f391e223d497a94f31fc623dc7ff970708aa410c1dc96131fd65cc44b5829304f6518c77d8eff288e46f415482a72e7241b48c281372ade5ab2a79c8f525ea3ffc47897070526104c478827b28c6455ab09c1af034623b445c9076a40b2bbc53388e52696481447495152c862ddc79e92711699410e82188f52e0e23c47ff841325ea23dc22b8cff11ca3f8c47484551fd60a4c5339211166e48bc57795272dd23c3c60b8ccf21f209ecbd58e832c26518c77d8eff2d1a455caa48a7d269653cc90288ed16965a149389145242e5ee45bb8c8f237a5744ae3953b055a0aa4628965f2b9a586460095771faa4f6a821c8f52e0e3ffc97a88f71fd65154a1a533784464cda97ad2f511f2115447a561391e2239cb0994eaa5eb23d447788e908ae477aa79d60729e53f8e7ff88f31fc623dc13188f12e0e3fac47a92f5071e410c77d8e9cab7b4cb4ade56e59b165b94abc4fe391e63ffc47b8fe311ea23bcad388e89df723c4209804d05463beab03c449034608d40a581ef2c0d55de4788293220e3c64abb8c512b6a0e3ca8a938f2a913ffe47a97071ffe58e4bd588f1074a535447288f71b4a23a4966829314ce484459b922f15de549cb7490f9167e396ca6e92172f722d345aa88ed2062441c9a58c17034608d422b8cff229e2ddcac185090b825f9c64795db18a23f54a1988e911f223943de8ebd1f0a3fcc8179076a8673004a928f192866590c79e8a7d009e55cc04d845108a6084ca8d8103071a4bcc2ac94091d8e443498694c3081a5a328a7ca67166e3ffca6a8aef1cb62d34a938b3f242248bcb7494dd11da40c447888f505264b3447c88e92c72115c67f83a521f2485cbdc8b55220e305ca8a965f2cea323caed8c51265a569ca195101aaf655d2b1cd4d511f2239447b970711e2369447488f5259a475c836876f20d2502c7ff8e5b11da115c11a81a3116a58e414983a524fa44042848695043e17048a797e7260e477424691f51f9250fc75591eb11e20e94476834506923bfcb8a814524f147aea8d92f30426502476391eb039e04d47bf510191e223d41d288f72e0e3ffc4748e5b11da4b3422b8cff046a44044728da529aa0a4c5339211166e48bc57795272dd243e459f94dd242e5ee45a68b552062441c9a58cdf182e333c5bb95152cbe59d4647948d2b6a55dc91294212bb6314462d9233287a58646778cf1213654ec1f68f3d14fa013c069957301361144229951b020652140878efcabb70e3caed548dab4e23e2966c8f51ffe23cc1c788f105260e94aed4e5b94ce484459b922f15de549cb7488e929aa23e44788fff220e23946d2934b182e5c1c45b88f5052649c45bb97d12c1e487c72d83a52f564b3483b8631291a323c49b95a72556300462895251faa3c64a198f3114fa55cca8d838d25e63a54be38b0310ca54142ce86b92cb25d6c7398e5f211a129499e8d909d2b114c2288b37167e3a549628b13162a505497392c90336559404a93571e154a366679227284223dc637928d242a510c9d4548d88ae33fa966c8f51ffe23c41d2829311e60e3c17e951a9cb723d44728da529aa23e4474845719fe5c1cad38453126e114445b8e5b20ee18c43b784f324e22ddc59b8a6715de549c59f8fff2696337c966908d291a1bbc58197c72f1256d47988e9514fa44bc29e8796af13333c64788f1220e305c9088b37245e2bbca9397d1243e5ba4b078c012a4a59d488092ab18a23c6491294212f560e9447c88f723ae41b43b79465052622dc474978918b633bc678923310525864abd92b114fa013c11d95730a7a546cbb7838d20424ec4111940d2836040a966c8f52e0e3ffcbd588f1074a535447c88e51b4a23a4ad38e5b0ede22dcb1c907709e649c45bb8293166e299c5779527167e4d2c96695b51e6229f4ab9951b25e64cf499588f9116e21942ce86b92cb23f4c29a8d90a6572c0cbe38e95258a44bc995957b25921bac325879710161f443e5903aa59b333ca6a88f91b4a2394b8388f111ea23dc4748e5b191e3ffc8838c1714ce484459b922f15de549c9388b772fa2487cb74960f2b4e3004a929675220224dc9558c511e324894a1097ab074a115c67f84530ede5194149934b19be5e2462d8cef19e2426c919882907da20acb0c957b20ba3f4c58192b114fa) (ReplayFast.packedGroup 6 0x33fc47c974b1f72239434e838f18a6239c9a58a7d16ee319c533889b201616241b18367191e4aac97388f1182a3ca4a7b8c092d3a307c99c950d29be5814adf94572b722d32805c89b201651e2a6ec8f5255724dc955528189de3f3a8dac4e923695a7663390131c7d467e53388e511ce29f49a58f3caa6b319ca9a57e191da0ea411b94972b825f82ba5c8f508ae23d447788e92e96477c47c4e1fa1be387cabd569fa1be5a7a99cd4431d96587499c4f5d89aa3d72be0c69d0b123d527ffcb7715de3ca2942c2352aa146d626c855123693b464768625116e3b449424ee398ce404c77150c58e12431297ac70929f55d2e22a88f4a48b4914ba55707a0265942a5dc5812975416682c88f908aa23d2953c84b254d416647488f720b22394b8392f51ffe5f0447a845528aa467c22b8c8f19fe3fac787934b2d3a30046678a6724222cdc87c922f24e2170494088ed169a604cb5894f32062052c2249607046a068c90c8a7d29d2498c8b994d9167e451404c94dd16aa590c74e973d26fe302497b904d2b1e41ec7cb971f182a097c13997b5200a56f419e918908a61144afe55bd98ce56f46288437071e46140e29128af6b09cc224814b07ba52e4bda519f91d2239447b970725ea5f0482c919f11ea4e941db84572a8a50d475381ab21ca08d404c93032195439697a919f11ee416447297c111ea115c9d294351d4e0edcaa2930311d950d647b97071ffe416447292f52f82467c47a84572a8a3fac9d283b9286a4dd4b9e90e5046a068c110845308a2088c0d182350892052c47b896b076e218c1ec949f0e2657fca79907f24c6097c0f895fd037e070c8c494af2309439647b88e52f82416497a919f11ea115caa293a5076e23b4ac59302a74b23a447b90592e0e3fac7ff88f528aa50d49d288e525ea5f048cf88f508aa115caa2958b26054e96476814b0892581c11a81a324c645cc04c93752e7a4e941105303abfe385670a9562a33f3ffc47a9707233e4162b9ecfeb286a4dd49aa973ca33f23cc47b8263086e438c1b28361233e515477c8feb286a4dd49aa8e9d260641348728141026e46141ff840108a65594935967ea0b34164be088e525ea23a4aa2886326e623d4adb8ebf0b821a548808457293e3c4cbf3871310923f2483b978b115a40bc35397830f9a1edc6c99099212156de82c969d1802299c9088b3721f248bcadb981324322bbca938b3f29ba4dfc5a68b5511d24bd447297c126e6323c43188ed206223d49a58fff2e0e333c47b8b77046a53ccab0975508a61144bad951519fe4f847848c0918ce3e5cb8f9657284243d480888ed20622d3459b8a6715de549c59f8b552a2a302447488e51c2e386c7108553094253842479605183e430460a95750e625f1cb5491aea0234044b598c512ece4aacb295011a0622cdca938b3f16aa54546048cff19be404470e8eaf1fb64d6c71f96052886307c860953d182a54ec91a83a51e7a48e453e8fb5009e026c9068103217a3bf467b501199fe218c66f9011246248e47da920d217a33dca9e94431c7e31ec63e92d72d723f6c3d694d92c0a307c8608c1520061ce439e97c7160616e4bb592ef0b265f9c42485ff0d5a3fa287acc671812323c66f8fff25ea333c47b8a6711ca43d4acf928d18a23174131838f2ece4f04955952919de33c460a8e0f1da9426695a8ea3213250a2784c71310c623943e786f1116a1dbc7848e651e2e41a48eb8e5d209e423426b84f1255a1e5c2a987812811416622a88f4a203239428486952b35594e60a9529183e2cdcb02965321be387c88055b7a5ea22dcbe0937311ca562c47a88e92b6e115c47a55b7aac618c495c4ed587e210dcb068ed4a6e75a746008a6726e623b497a95b710c63ffc47b88f519be5c1c82c963b11e6098c21b94f311d24394bc7949ea0b323cc47b84372ef60d941b082fd10c6416447483ff08025174bbf949f24c23b149f081a326e2576c1d3943aa6e74dccadb88f519be2394be0969d18023ffc97a8a672c76218ca4d93e1293e23a2a4dc8f711e6098c8cf82fd116e218c1c78437293635ecaed90e507523ac409b88e9230a527c84e8ed50e26417480e9681211a1cdc9c8563b91ee23cc131919f071e5c8c9738cff086e333c9088b3721f248bca2e8e69077a23a45778b7729f65dac67795271dae4f845818c8f167e5ba487e95db2f8e583c1d2963b258a108496c5373ab6e33fc47a8fff11e60e3c47b8263086e337cbe0969d18024bd4b838ccf14ce484459b90f9245e23944748aef24e2549c6478b77167e5ba417e977b233e4dccb918ed72c1e0d841b292e720b20ffc2008e69253a53ecbb590a127c22c0c76290fd2bb65f1c9a483a524be0e9c1c284552c764b148c0943b25b24dc49e4930325754166479838f11ee098c21b8ef920b2371c86a51c190c61f3c378957d23825472adbc45711e953ce4768235034649f29e4c8f3086e33c4afa83f100fe4f22be0d70725ea239cbe094f32b6e5f3c47681a311ea08ec10f96d70136596c22b88f4acb75ea4b2d9511298a35e2b6bc8f527be1dbc83484572f515f3e9ef9134ab6f4bd4be094f32e0e23dc47a88e70476087c1d493df226a23b40d1949d24ba56dc77f97cf2f5241dcb6b9120a9e7239cbe088e925ea23d4479821f08ae1704bf19752af835f04473970711ea)))) (q (q (q (ReplayFast.packedGroup 6 0x55c2a6fd4df27be23e2a6fc8f329be23d444f876f116a54faa6fd4df11e64c6478388f8a633115447a54df91ea537c47588e511e613745bb974b14ce23b45a6823508aa114c228893711f24c6414983a52c024d2c474869d2b4e3d9c7bd9649241e29f4ab9809b009e517c081838d263615647d4940923ea1234846943f2e424d8c7708f65260a430cb7993cb1bc63804a25564991ca23cca6f88eb11da08d447a845511f223a47bd8b7714ce53a490896492aaa583cad38c0126fe24dc98c96011ece1a741d2974b220e319c64784dd18a253dcbbb95e51faa333cab9809b009e4e5ca10945f02064c6c2ac8fa92812123c282939d2ac656e4637539d99be333c6338f2f273a510c6c18e46abcb23cc62894df11d623d4476974b2632441c49b960111d22ddc5338b0329d24844aaa960f08aa23e4ad38c0129ee5ddc6678c672c924dfc7ea8c8f2842579457782351ece23949a583a5169a29f48fc97292e4e4b6ca7093b5215a38fca2193cd24723ed490692272a7a337ca2a8feb04f64bdcba155e591ea115447c95a7180223b411a8f6718ce323caa395d318de3cbca2190472c32490cb7b95e4a897512c8774f7b8d3a227c47684dd0b7e15fc7bd862b2ee5411e476823511ea11547b388f918ce323c47288632a8a527c38994bf25725c84b8f85bf256a068c93e93b4aeef2bbc5bb8a6729be2c0ca7492112c925554b0788f511da115447c88e92b4e30049bf88e50d3a23ac49b93192c024d2cba5910711e6227c2288453046a2d346338c8f18a2211c2c481a32eee500c82392672716424cadf914b28163de43db8f0d297e4d046c6945f1d56206c7fe96db062655cc9ba8eb514fa47e491893b52c221034b7a539d98ce3cbca21953d268a48e47da920d244e553c6778cf1273a4b4a918cf631f2e3c647ea8e3f28863b2c91892391f6a4834913961d283231bcae995472bba300460b884525e94c6647988f511da115447c889f29be23ac11a88e509ba23c443188e90d3a527c38a8713297e5c842df857f26315a5e47b8ccd1ec65ad6a9e93cd26cd57967919345247257947da50d3a8325bdc96b958d21a6490a823c8e50d3a23cc26e8fa9208e1234be04f6791f2227c472869d11ee420c7b396b520ba5f042839696a633068c98c8f7aaf8323e4bbb88ed0346227cbe094bf2186454abe0c589114e1a7426e94bf0c865f04be491751d9a3b047b991ef1d3d537e47994df11ea4f7c47c889f0ede22d4a9f54df91e64f7c47c8f0729be239c47a83a911d24f7c47c8ff910ca23cc840948726c65d6c716928f2c6142069ef88f911d2537c47a88e701a623b411b908121d2026c479889f0b72219447295bf2c061edc3e096292a7e502c0d790c326f23f14b7381832399580ea6f88e927be580c47a88f91ff216e48d8979111e14a3e98d928eac0723cc47c87732c0559beb378e1d2bbd585660a9614a363239c4798f0711da08dc04d94970756034c44f88e509ba5d2c98291b12a7e58a486181af1b725704750826f06e237e499354df91e65d2c47294df11f223a47fc97b51cfe1dc4a43936311ea42341d282932e6a4a3a73fc8e91cfe537c47288f31da21edc3e088f50c0216e447c889f11ca54fcbf3940b1fee40bc6de95f29da3239447994df11d21a7473f858311f23b4443285b9224a08d484988e52a063fe434e88f309ba3ea42468e9f1cde23d4432975aa12723e444f84dd0a0a18b484991531eaa068c9a34e7faf6a23a4a6f88f32e9639fc78688f505264a94a4383a52a354a9647288f329be23a473f88f50f821edc47c869d0b72227cadf911f2a7e58a4bf3940b254a40bc6de8fc50c72473ab5ad6b511ed39fe47c8ff911ca1a742dc88f3113e13747d4848f091a4d8cadf8e7f2a0646c4abf8ea3211a1ea43d78e6f214a478489189051b7a395abdad4df11f223a47fc88f311ca23c4aa293632c06558a9b3d239244e4d9ab8fcf2f28865064791934524723ed490692272a9e33c4b6d92d2acdf314447994192cde577e60a95df11e15796af2920caaff239473f957eab73574c60b92dcab0b413cac255bf91f222c48a554df88aa23d2af2d2272a9e3c3c66f92d2a24b42a44bc9124a48f491c94c9226a2af23c420482d722ad4926809941925a6319c6299535265a490c924969d2cba54f491a954f2bc9442eba48e7b247d5816b028e7b299d4b3eb3b92ceabcb57948858fb4a447404cb3456e59b06361cb72556f862606acab75389a71223e2aa7ccf92a9d489e67b954ea497334c9254f9798163e5aaf2ccff2bc948e667f9238a21733fc8855571aae2489a7eacfd5244d59d6b3a9222a6c355c49115225acea489287bd571244957beaf790f6a47f48fc9b054cfa47e3172b02d60518b943f687e88f49f773eeca675309a61223e2aedd5db11e9502ea0588f8ad235a4482c4fb1a42e3ec2a86d60f2fa23ec2947d28f11c9411e47988a7208d36c660a8db111e142eeb91972a9c3f387c8fc4db19b6242ea942c8f303464a1417e81c9038e471a77cc8f31fd610dc77c935521f95f865338a7d1e615bee47c86252df54e2e474869d27154af642392bca0cf23b4473809b0752521c833821b2fc14a3e246928ea247180c3039122a6731dccb0154c790d616e4a63904f212d3ca613d83a52e854e2e2e1938aa4cf23e4bbb9266a017) (ReplayFast.packedGroup 6 0x319c5339211166e48bcc0990f9243223b48188b4d29d24a5cb42937f2a2a53dc7ea884703465d2c4788c1521424b7476d8223283a574c6378f2f28863b2c801961ca813239426b85052811400ea0c90032cdd45166008a6724225d8459b922f302643e490c88ed20622d3447a94e9252e5a149bf905911e63ef49eb8c6711f222646478c5121a65d2c47288e714fa4d2c8a2964329ee3f54a9494e5220e0a4c474884721ce5e5c0d191012d1e305cb4693852f2a4d4496e8e3f19be551eae9944318de48d2a72d76120b223c487388e8aa533144bb0905911e63ef447a93d718ce30045339211166e48bcc0990f9243223b48188b4d29d24a5cb42937f2a522394473934b14fa4514b2194f71faa323c869974b16ee08d449b953b11d22bbca7293f318de2c0c79794431d96551c923911311ca23e4bb090592806211c473889921a623b470a9703214256843b985050e761cc4762943922924034722959b227a40bc2a88eb90c2a174cad25113a226587466f8feb25ee4e02923d76120b223cc7de88f527ae2cdc5a694e9252e23b48188a6711ca239c9a58a7d228a590c8698aef191e314460088e927e62c0c5bb953b242248bcc09968529ee319ca728c6f1e5e43e490c937f1faa510c7659547108e24dc7b1974b11e236c4b378e152142490cb0e8f2b1d4e14147628cdf24724034a2a8fb52b365cf49069385248d54a6bb0905914ce2394a948e7b2eb159be628966ea9d3299ca744e7b95e24fcc581568fae960a4c86988ed2ec2416442382352f2e5a3a7dec45511e947cea2191f32c39575660b8c67180223b48188b4d2a2a575488950d3aec2416447588e9108e447a889cc6728325bdc8d2d0032349551e633976111da40c45a68b372a8e444c6378f2f2886434c9e65761aec23ef447c8e7b0c5256cc45a88f52e964574479838f1bc223dca5a91fd04c6466c10f8da1067246f27dec45511e939eebb08e7b1f794d1671f93449f7b23d47de88eb11ca23e49bb88e707521724ba58da10c52576c479913520ee59ec86190669cf7115447a5361982a23c49b096751cf64b72885cc1511e2577488554df99be5ad2bb0d76129be5d2c47a93f9117a3a2c06993df11f21894474930b2e9e52dc3bb95f12ac623c2745d4df2e96537447293f92ec223c474588eb11ce537cba590ab1e8650dc47a8ef92b4623c447c94372e9655f48e08fb306d255b4836977aa1574fe4bb08f43117a42ac47b4f4388aa23d29fcd4df2e9623d495588f110c64fe406997e32eb623a29fcc8f527f223a47a195a711f13d0e22a88f4a7f32394ba588f529be4aac47888e711d25514bb0930b14ce484453e934b2cee4fe47a18b7718023b5c4318c1505fa404c633838f191e3c3c47c8fb90c4a22dcb7d96fd18a624dcbad975d2ac642ac74b97792a0e438c2778ccf25ce0da47e791b51606515cbac8fff243e57bc96e96c32c1e574ca1094f72e0e31bc7718fc2adfb23e444f93632ad95bee47c88b70c4a4c2c472869d11ee211c2c4889b2df65bf4a3b95871ce2417494f9425211a123c7ae4f0f88aa23d2bb0d4df2e965374bb04fc3a8323c8abb0d4df2ec23f0c78788f911ea23c4431974f0ede23a4bad93e12e9610dc87e57619f863c3c47c88b511ea239447b889b2a7e5d843ba938b297d3c3e22a88f49c2b385495e5345a842510cb5a4fc3a9be5d2c47a92ab11e2218c7e187092eb623a2791d61d1e46337c9a28f0f26cd3f0e7e18b03262e299c90894e92aaa5d2c47a94df25562ddcb078fb111e2218c60a88ed071e323c8098c672b7608d45a688e51802549422a845308a224dc47c88e92eb61c4c38a97e3297e239c53e934b241e4b3c96e93fd15de387cb4e94431d965be40d1927d208e47e4b9494bd1ef65c82823d4df11ea5d2c1c7845511f223a47dc88ed034656ec11a927d255623c4431975b0e261c54a5f8c8f14ce2ddc7e18b03182a4844a7495552c1e3004a9289372fc629f447288e726962d3490792dd15de387cb4e944318ce404c98b8fb108a2114c96793fd1d965be421b960d2b52411ab06cd812c1a5362823d04715de2ddc4768c6729be404cba588f5255630546008fc316064c5c533921129d25554b078fb108a2549422988e5126e23c443188e92eb65f8c473934b169a29f4add92cf27fa115447c87130e2a52fc7dc838f046a3d8cbe0900b250a337a823cccf11da23d422a88e911f25d2ca6f92ab11e2218cbad87130e2a52fc6478a6716ee3f0c5818c15242253a4aaa960f1802549449b97e314fa2394473934b2b762d3490792dd15de387cb4e944318ce404c98b8fb108a2114c96793fd1d965be4b028c6f2832411c9248f232a6a337c9258f0f218d5be647c88f72d2e211c44d96f92db6454270fcb4d11da5d2470f910a9f875d2c47a94df255623c44318fc30e123fbc4744fc39f8623a29fed3612cea4b749fe94011fa25452addc8eb11d216e4a6f95bb2e9623d495592a711e156ee47588e91f875d2c47a94df255623c41c788e50d3a16e443293f321ae20bc41b88f72bb63f0c3898e6904c656ec7fd83a923ea45ac7fc979111ce472484684d509525654b7f4fab9f5623aa9f9c865231d4f3647b8ccd1ec64f347919366a46b5064765961dac3a48d491c8fb5241a489c9f9954ea6734ce447c54e5aa8e444a87bd0f729ca)) (q (ReplayFast.packedGroup 6 0x51ecb938b3714ce50e4b0e93cd1f6a4d8c66f8feb28aa48347528f29244e2d2ca569298a5975d844749059108e447aac5c8f311ce36cc47c88e51f7a562cbb092cb20b14f7e6d988f911e25514474527191ca3ef493888e8a5632394473934b14fa5c9c5338aef256136ce22a88f4a827504c7c58db2a487490c9ef88f89b6736ccae3524391ea5d2c92190f91f7a5d8482c88b711ea1dbc44c953ea48723cc92180d32ecd43e647a92432e960ea487c924311d24f7c47a83a918ce3ef4bb090592976211c45b8c8f14ce484459b922f2e96239489a8b7701a6576c628951d220e3bccab9823b009e546ca7493f320ee3cb422991df08a24c6cb7497d1035e18cc3b893631802583cab18f2725463a942468e2d26fe305c741958f23c65c5ca928cdf2d863bc480b8f1904ea3d2ca8f8e3f2c96570ca2193751b823b2c7c38fbb2d2e10cc99b4ef391d25d8482c8847223e23aa87cd5db11e554767de88b72ec241644788e150c6641da90ccfbd116e23d4bb090590ede2264a9f524391ce490c90c88e92a3a490c90c976127ae4162921ca6724225d8459b922f14fa239447396772dd23ef4474924311f249c45bb960f21f23bcc633958519be5d2c47a8c8f218a441ca6e83a511e63144aa2958b182e5ee4b9295232b1e3becb568c012d864d64ab796072a4a2d2c78c92971c7e5454a2192dd1d96574c637941929ae4f32862c8e92486561466f88e711f223c4aa28c532ec22cdc5339211245e3ef4472927116ee29f49a596772dd2543463388f320265b0c47a974b071e0bf47c88c15191e583c45b90591c2a43147988ea70c6630047f08eeb25ba5a7485d94431b023b2cae98c6f28324f34a2a973ca9af3faca6b528191ce4a04a63524388aa23d2965c8f9116e3cb483b877125963efaac6d0df1b025522b7bcc6728325bdc96b958d24864b9ca02558591ce5614474946f2e4654767de976120b223e4a5d95a311e65374ba555a391e623e47de84f32ec24164ba588e511e2568c37887cf11ea3ecc17e951d071e0da4a3c931d211a3a7c9848fbf228252a2b91d58528de23e43b7976120b222647de88f5117a54faa37c45511e9486622a88f4ab0b23d4ac2974b14ce4844bb08b37245e29f447288e7269659dcb748fbd243223e4474927116ee583cbf092ab14ce4844bb08b3721f23ef447c88e524e22ddc779946f05fa5d2c1c79013116e319c82c88f1182a3854aa290c52cbe323c3198c532e4630049b091551dd65cac96e969d1b02551aac2ca6724225d8459b922f14fa2394473934b2cee5ba490c8fbd11e644d45bb960f21f23bcc47c88e92a8a5ee460b905929765d2c6339585220e323c47a958b18a24fcc79688eb2fc21dc49b1958f265a4a8cb618e3f0e22510c6008ecb2bae5872a91d5451f7a5d8482c94bb11ca562cba59523269e0b6cb898ef527fe3c9c74f909723da43a480b57259f7a5d8482c94bb116e5d2c47588652e4a16e42ce86b92b323eb4a6592b321d23a7c7c78e731e96564ca8555459f7a5d8482c94bb11ca562caa252cb91d62194965558591ce23e44728fbd11e6562cbb0905911e223a4a5d9545aa8a3a7c9b19584ab1f0e947de976120b25d2c63d8c7d25ae4ed4ac787b31e965ab4b8a8e19008e3bd480b979ca433115447a4fbd9f7a23a447a92192e96467cb8180d32fc5467ea6e88f09f7b48647de88f52e964aac4784fbd91ea4864ba592ab2ec223b48188a6724222cdc9179813169a29f447288e72cee4a5cb4290591f7a23a48738b772a2a23d4577919f2a763e5c87c921728de5514431960d108e323c90c974b182a442caee975b23c64f5c92288e511ce4d2c53e976111da40c45a69059166e299c9f990c5160636c2922d3e10b7e314cb0292451e8a488cb83906d21fa510c76593ccac1b4864ba588f52c1a48648098c672ec223b48188a6724222cdc9179813169a29f44739677252e5a147de88f920b223a4423974b11ea0e3c64790d321f2218c8738b77034608d4a6e94f32a2a2bbc60a8fb12cbe4d848cf953b22165a74a218ecb210631bca0c91e3126e4f34b0e8ec5232a0884131843719be5154aa8973d038244a2b06d2ab11e1420e60a95dd2ec2416487388632e960e3c47296152c0a314c8418263086e5834ad48c0121164d94762850509ae4dc4a3394f0a1075d8482c88992e96239484191c326b64174ad48c010f7a50249b24fbd88aa23d290cc8f524323ef447c91df11d14d96431908b26ca3c9a7dec45511e9486653392112ec22cdc917981321f2300490c8c5111e6434c4769031169a4164ba588f5191e3ef447c889927ae53a463392972d0a4dfc8a282430752026cb588cdf200653ac8838293009e55cc7bb88e915de5e6c87393f328d23bc480b8c172f562c0cb4682751e965494be3958f207a3c64b348e3f28863b2cb0e95d52b06068c10e951b285a48f4ae14f7791da04fc7bb9173035e5e52a75d76120b223c487388e8a0075d84869905911e63ef447a93d7228a5ac466f88ed01360ea41218c0114ce484459b922f302643e490c9031169a53a494b968526fe319c6478c512e9623945bb81a3126e4f5422884532a2a23a457794f727e63f5458197c72006441c149804f2ae653ac081951b0ab24c6ca048e15182e575496e95d318de3cbc8f9500398a25d8482c88f327ae) (ReplayFast.packedGroup 6 0x517e0d781a328be4532700c8f3086a074c700919c9e0f3c1c6d988e929c223d422a80c911f237a447b884725ce3c1c47a845511f237a447b88e9108e36ccb939729162a2c4c8cb845511f223dc4238db3019208948d19765214220c4b8b88f12f564f841d288ef2d8e3e7c80c871120723f2492b519791e602041c88f6d05fa465ca5492892d56174c850883111e20e94b6952e7a5ce55ec75793b71b6601ec47c88f711d2211cb939729162a0e447b682fd29523a042e990a1106223c41d28e96a76f4edc479576591f2170c2df8edb26c63cb44764de99bd223c491f8f071b6623d4bb28455019208944748b151626066ca0a88632346527c9f087130e121c5447795ff11da3b6c6c4977f22d64b9a6f4cf071b6623d4bb2845511f223a45898de900f64b9c97d91a329160a4cad388eea91709bc1d2948b2f2e05ac0b8816f21425b1abcbc45511f20e946d9822526e21704bcb91df21425aea8d1c8f9035e068c83b945f916e23b2a45c17502ee5b1c16892f5291537a67838db311ea5d940648455044a2c4c6f4945f11ea115447c8f0723be23a2a2fc8ef072a35d4a2f830f1dfe0c4c95d9375234649740b988ed226a4dc26f4d415162a2c4c0cd8f071b6637a447a845511f2569c4744de991ea032491f822511de0e546ba945f1bd20c4c2298451276610cc1e183c1285545ae477825f11ea0e54875916b05da5a2cab24dcda3be23ba97dd2fb109637344774d89844a5c9cb948d89206a4cccabd940f11ee3e2483688471d0140e60b7817526e14e262e09388aecb5c9cb94976511e54e267629130a0d323e483493890c66558abf2d7e511e944c611291309e0f115c47a558d88aa23d2a7bd4f71e325634b214dcd852660328c0c8f71bae04dc8c057a591da40c45a68b37280e48bcc0997a4aa1b5ba4a8652ab91ea4aacba54dd19ba237340e6523fae3e5972ad5c8ef1802441cb9d921ea7674aec9d98e9ca3b33cfc4758b01225647626cad66d11dd4e661c888f4aec75d8c47a4eed91e2239c1d68eed27323a826e1cdc31b2a3bfa6eed51711dd5566647966d1fc24d1276dc1a31db55e9679f97a49f8b23ac7e29558a4af4d8c92b5605ac0a57226ebcdd71bb95776aee97492b5648fa9f7cb0127de23aa9a2d6c3268958b696e8c672c595c7eb8f88ed11ea115447c88b71e0e23cc1c88625296e40e44758865019223a42dc975b2bce3a5ab8fc8f508aa23e422b971f23be23a2b8fc8e911ea115447c971f290e5d3c17e88f32c5236ec5bb8c5111de602c75988f1220e305c90f95c5213e319ca8088b1116e323c1c38383180240e4475886508a6114422b85b927e65dacbf388492efe333cc069808ae3f23d4b8f88ef019259b2b8fc8f508aa23e422b903911d623c4b8f93391ff223a2b8fd71f2e1623bab8fd03911d623d422b886511ee463c474580991e2441c60b90c315de3cecbea98092c1e549478c8fd528425c7c0d78f8b14fa08dc6c7571fa5ba574c637971f242a31ec96b92b728860cbcafa915729bd571647a903911d6219422b88f7231e23a2759c8f508aa23e417e88f32672115c81c88eb11d23fe67fc9562a2d345a4759911aa70b521ca2f4eb38b9a0882b16d62d1c323cba9f7c8e915de4fba864c0bb046e43227c5cb4d11da486c7c54f2f98ce31444798e3f1e5e3acc9c2562d98a253dc96e8eef98a223cc71f8f2f1dde3f6a8ecd65528255dc647586052ee2126c8ec507991d641e4b168fdaab93319c80995c8a437486c58088eb11d22bbc89596552b895946b2893fb242959766d9845711e9469662888f3182e300496e95d318de598c8d2965caec323d422b8db2ab0323b40d19580a4333144b0a8c6f2cdd36ceba58db311ea0a4c478886327c25d6c4744db39b66486447a974b01a65d9a6d9d2191b6623e4bb08fbd20b25d2c473921111d252eca6e8db327be568a908ca6724225d8459b922f11ca239c9a58a7d2cee5ba490c8c8f11ea36cc47c924328f65c9c6c58d871b063ef482c8f632e96319c8098f9124e22ddc95595db11d2583c4788c152a1a4f7c1d3928118a62c0cbf096c325623f84b0a8e3f1dc631bc76594191e5648e457791df08a258749e68fb51802337c21b8137209a5dec906814124d6489c8be96df253207fcb4f8b4b29593e46bb0974b29ba3e4290ccdb311f223cc90c88f51b663ef447991352b162ddc6288c8f11f222dc92197272ec241645339211166e48bcba588e518ce23a442394032a3a441c88f804f29d250e49f991df08a61144b7497d10ee61dc45818c012c1e3854793937f182e3a0cbf3883719be218480b82d7256e4cb4b1a9412a23f23a4bb09059108e447c475532da65a4b747ea95d318de4854b319234adcb04dc6c38d83209a5b92ac5d58b1b6623ccbb093d720b1562e6d98fbd11e644d45bb8a6724225d8459b922f14fa239cb3b96e92c1e5f4447c974b2486562c47495452f72305c9ef910718a2323c47a947b18ce0e94a918c012a4a3c647ea8aef240a4b74ae98c6f242a510c76596f725962c0ab7bcdb311f25d847de88f3226a562c47488e727be23d41d295232a8a23949a58a7d16ee31446478a672dee36ccbb090591ec63cac91c88f91f7a23cc89a974b2486562c47488e727be23d41d295231802319caa28c172976441c472934b14fa2ddc6288c8f116e))) (q (q (ReplayFast.packedGroup 6 0x5d8c47695b1035e52dc4798db311ea0e44040915129525574775816b29f623cc1b083651b66032411288eb247e02049f0870911de114c22882152aca53f4935974d08164384a3e8dd12e55587e66f961f25ea599c600951508a61144a0e932ca03f0e4411288eb247e0204229845124d6407c8708dd11eda36646cb514d9b6623a4ae490e711ea032447983910b8616fcb1188eb02d6211cbb188ed2b62089491f808127124dc4473845308a2388c117914d290e3804a1793e1105a1c24389904f1cea3a5c6bd88ef1f7e13bc72a83a1262a38c494490f120365594935840b23154a2622b80c9044a088411a88e905fa0e4422a80812dc623dca5488ed28e64a24ad891512ec25aac7c48e152e9550be474884729f54536b1188eb11d2572487388472ec623b42df95b1229a5d84ab157639b6608940d18235214205ac9b888f4ac4723a442385b9214223ccb118db311e223d40649762ac4723a447888f50b72588a6cbcd97285d572622a88f4a33b36cc9f08709233958566299615199a508447995c9279956a6ad496052431382e7058e0d0b965e428d1c1ad23454ee69dc91a4a7675c7c9d94f23a1ae3c8ab35c4552cd623e28c0d1812cb95576aae8df311f1527606488f4a4b3032447a5125a24a23aaa3cc2251b6550be112942e9d2f521c74b55ddabba442a81ad71f20694a26944877f28f15ea6b8f8b3729b55fe6384884b10695e6e91f8b3729b55c7eb8f965ca7735c7cb2e5493a92623e26d3cda711f138ce71988f8ae975d2c47c512ba25623e2ad8c8b711f1569ead388f8a3bf477c47c5599ab3223e2aaed55d11f152a6a5488f8aa0b541447c5363a6c623e27d9cfb311f13efe7df88f8a9831dcc47c51d18c6223e2bb0c63311f15eb64d188f8ae2f1dc447c552b91ea3bfca9555f999be319c99657bb886e098cbdd95f8a5f723c497d97172f59524ea4995a711e9524e47a88ef2926435cbb0913511da474447894c111ce02ec8d185c12e3e0894ad893b907560e549c2979b11ee5e04bf696cd2ff2430cae0578191de23c4c0682d32f025dfa8e8d0d723a244d4476949311ce08dcbb080bb23461704b8f82252f52439c92c975310c623d483b88f711de4f84bbf90c3116a40d4a4e94f520a2026c1d4946b2b823a84ac49487061e00e406e97852765524e86b91d1226a23b48d185c12ec2524c47a97a921ce4964ba9886320ee23dc47793e10e2a418cbbf90c320a2085c10e845108a643ac71993631f1224f4a8c96871d9a097cb76916ea1d723d42e0975308a6114410e821711da414487388f724b223bc431977f20c64f84bd4971f2f0a5a1c12f90eb21da5cfc17782ed2bfa560476e96a522ea3b347638ec122f24954bc85493aec2524c8e888f12ed6521c47a966d1b995dae47a95a721ae5d84b8f91d1226a23b447a979b11ee40d447895b12926468c2e0822511de427cbb588f521ae5d84478979b11ee44d4ad893f2aed723ac359976b10ca4becbf696cd207a5fe4861966d042e087479c927721d204f48c68efead0f5c7cb43903511de0894750940f00763b9c8db8e4f04b23674825536b91de427c97d938526d54fceb8f88ed206a53cc79b579ba3a223c4ad890d7226a23b48d1979b27e6516c82d946911d618dc31a90c3046a0e94bf497989e6f23bc47897ab2fd9474622b88f49cab23b447384e91caa474286bc45511e9503ea07902dabfa46da72ace5520594abe477825f255e43b2727c1a52d95369e71992ab11e55d2e71988f311e25374ba54da39b46369c0754e33a90e5d8447a80c91c66393c478966d11de477c4744e4f9c9e435c4d187731c661dc48958e0d2ac623a286bd0d711ea11442298e330ede5d840648e4f0ee61dc4a4388ed046a3cdc06494870752218c6fe975b11d13cde4738a7d1e6e59b41d288ef1bfa494c98f8f709e6f5d8460a8c8f18ce3cdcb8f88ed266653cca6c88f520a208d40d19031169a03241128ec310d612a49f2916921b242849f090630e2a23bc6008e692e76487c474918f11ee538c6288aef2f4a5a14b8f8b371e7e4a5c8c78ccf11ee23bc47a80c9044a1acc9e78fc91cce29a48c89621276a3cf401d80392c8657d4a6b8cdf2ab15a169318f709e6f2c0c47497612e3e2cdc5a688ed20623cdca03922f3026377c94b96851f62305499994f329b2068c1128c671e4e4af485088f7199e212ca718c0118a2549478c8fd5284257ac5779654abd7314460a8f272142212c60095251e3223bc95e8ccf11ee23b48188b4d2ec25c7c59b8c671e0e57acb2192dd2c5a574cba99791288631bc38a8f232cde5064aba93b516ee3f2495a5263a6ea05f412c96ed24c5435e47a8e330ede5d840648c8f18ce393c4d187730ee2521c4758ec321ae1dc43b98e3323aa23aa86bc8ef2cda435cbb088f5019259b44788e0d2f21435e9b1912b21ae51ac4738a7d11d223bc600973b11da40c4b8f8b371602536cc098b4d1bbe4a5cb42937f11d623c42548ec310d620dc8d18225231e212447b8ccf29c62bbc89290850b32595435f907918a25b0ca108c1511da40c4a6d98132d0a54945a688f11e0e57acb2194f71c7e5fcca218b771e4655d490c512b916e3efc8a84d7d80ea35f2797d69d1e5d41d647681a320e93c1e78388eb225623a26f9d4a91be65e82a2fc1ad28be23e28ced76311e1) (ReplayFast.packedGroup 6 0x21948c788e8acd759ac76c88ed10ca36cc47b949d223a5cec473937b046e5e1cbbf93e127aa026c47a946b08a2114ca4b83a92b5e4e346e197f520e95cee88e949d11ee59ac76c88ed10ca36ccb9d82352f0e5dfc9f0925911ea0884828845108a6498ab9dcdb3293a4474600973b199e23dcb35971f166e2ddc76c886521ae536cc09960f26fe3d6471186bf0d5a5e1c41b977f11d241ec7ac89790d5a1afc7118b01223a3004a4e8ccf11ee59ac5bb886521ae20dc47488492fce4494879940b191e36ccbc3906327c2382c86b92592e765c7c76c8b3729b6604cb07937f11da40d48188b4d2862521c7199363270a319ca3581370b32305453e94d915de5fbca9293ef2cea4764a9d942125ba442cad48f2f1e45502ea0592072e3e36cc76c88ed2cd623d486b90f324b2323cbc3906327c223dc432949d2efe4474600973b16ee2cdca6d98132c1e4dfc81a8ccf1e0e502c48290371d5a603484f96cd30064824b494ead980236ccb9d937f199e23dc76c886521ae3054a928ead1b663b644769051199e23dc4328d85255e097c87d95f52f76469c876803918a21bc46fb8f1918ce461c9a2927b19bd3ab6b668ead1b0600ec8db9087232256548f3507ba7c22124bf388f1182e43ccc069525220e23b46d990352e3e23d464780c9072a427c9c296cc9e47510c79156cd91da36ccafa96cd2f7641ec8368c5119be513478c96229eb344746008db3293a5cec5bb971f1db22cdca6d98132c1e4dfc47b966b11da219486b9787106e5dfc9f088e910923d648928fdb11ea0e54228845325f651042548e0b1eea558c6478ecd26c6502c5778f3b2faa5a4c9b58c151f8a39246c290df255e5eec8d38c510de2201cafc4e499db259ac47b911d10ca20dca4e977f2f0e4f846d983951d9a4dacb8f88ed1c9208dcbaf902d1e71392676c88ed10ca435c6d98e4920ee450c40196cd1fe2469a97dd49d1b6623d41ca80c910ca59ac5bb88f7199e4474474912521ae3d647ed978727c25dfc600973b2e3e3b6459b94db3026583c9bf88ed206a23c460b92fb270a441c84f95252a6e5fb4afa96cd18a241b478c944d2296489463390c31c7e57049168a7d1bbe5a4c96e95d318de598cb5a8cdf27a25b947d54fc58f9a1f4c7e2536b9b660324b8f88ed301a4dac90e90c91c933924722913ea19323b411b90c92ebd54de04082632a6e4c3288ed66b22395276b35911d11dd59ae2dc88e89db33b642dc88e89db33b64b359761293a23d46d9911b11de0e5460090d7226a468c06497a92e165c7c59b822516ee21946d094792f0e436441b8f2d28e623c460b8e6911ee333c836980d213e23a422884532d9a55245a597b32c1e54947df90d71db244d447a8db3223623bc1ca80c92e163684a4e94792cd65d84bc3845310ca51cc83684512c620c3c86c88f11e5a468cb8f82252b621674928968321d201340bf9070a1d336cc86b8ed9226a5c7c11291a32e16446c47788f51b425274b35976121b20e5406494791e5a51cc8368865106e39a4228978708a61674ad892512d0643a447b88e911e26034b1894811f5a239c711804b26e23bfcacc8eed1b925a427dfcfbf1c523e4cb41950529a606040c393709c5338a447788f1220e36cc60b95ab191e300486b8e2f2ee242a44738a7f1fb6486c9f795152a764b74b0c95dd299e4894b28942128863c8ca48976718a13e4e0c2817f26e15a0e47b88f12d063e4c8c08f4b9e96547caa1566b91ea59ac86b549d91ea435c76c91d12cd5446e432911b0b7223a2b85d0d71db256c483b91d12ec223d44749563074a23c2a3cd0d726c64e1470588f0a347468c86b4ed988aa23d27f5cfeb2c1556a660a92dd18ce56a44785383a70623d2b49c8ed169a5a4a86bd0d711d236cc76c88f728f25c2c47795a711e951e647a82fd11e53b664748ed9108e20c4a3c8db3293a4e1c47488472b923b64a6e923f28f2527c6d390e71b6623cc040964d0da65d8ca2f92750fe24e648e39165039d593647488471062170cbb1964ca93b23b4a4e8edaaec723d46d988e911e20324a4384552cda477c477538791d2211cae48ed91062170ca6e923f28f2527c6d38db311e60204a43945f039e4e649c388e91db2211c4188db328f2527476d538791da593493a86d30fe24e1c8b2c3c522c93b664798db329ba23d4064919c9b4f572447488f321ce53746d38ed8ac47319c9a24da791ea36cc064919c9db341b44238db3106251e42e18ed90da644ac47688f501923b6a76cc22520da23c476c8f891b4e51cc476949d1db5537647790e711e2537447950e791d2211c8508db311d2572487388f5019223cc1c88c8f0b8616fcb1188eb02d62c0c5778f3b1e0e5efc91f8b37108e5d8c5a5929711da56c45bb979b2dd2583c0408c53229a06bc0d581a928be454477594b71f6652a4633836120265f94a8696c32aba38247028e07045e556ca8a8fe11c7e510c76592f5203e51a498896732fc623bc53e95172caa586cb0a52f5ab9223a44238db319be4bd46ee9696aabb588cbcd88e92b92439c5bb88eb247e2cdc5818aef1e763c1cbdf88472ec623b4ad8914d035e52dc4798db311ea0e440d581a9019216fc2e1945f1f665f94a868c15202602048a894a906ca319caae8c8f16964a5cb74960f18a6587cae488e921ce4534423962311d6)) (q (ReplayFast.packedGroup 5 0x5d24a398f2f245a337c63395f52d6a4aac9dc8aef2ca93756ac688eaaadf23b4bb091d108ae521cad8956f2b1a23aca9f906d11d237548ef95631b663cdcb0b88eea8e736cc476948728e641b422b90d71e5a23dca10845120d20c4c18788e9068a2594bb091d1035e5c7cb3688eb08a60e1cab188f12e26582ca8f96caacdb115cac650699b660324834966d2843115c47791df11d141a64768457290e23c483488e8aba7435cba490f72ba65084b2894429bab36ccb8f8225035637529cdcdb32736435c05d938311e54e6e47a939b11d6115cac64dd580ea37529cdd48711da4e6c6d991e9035635f28f4cdb3290e47a46d9948728ca5eb422b816b11d2218ca355465a8ca44c28f4d37528ca44c27f5cdb31fd60c3c8f4546b9b660c3c7ca88ef052e51aabd6d48728ca5eb447888ed290e3cb495f8db32e3e5f1447b8137290e08944769465226251cc474816302d641b4ad394b91baa375c477917f00ea46146f2960aa57f36cc47891311afa058c95f94a326e95eb6476948727355f16be288ef2f5a23a477788f4af8b23d46d997c51f965eb44769385290e3cb447b88e9301e23c41d582931dde5194bf693892f015f166d98fcb301e5f144784fcbaf5a56344755443a8865ad2c07d80f2f5a5634475580f91d25eb4c078fcb11dd603e6d9823b2f5a02ec11288f5301e54ac0d481632e0e0882a95cdb311ea0e54a95829725753d2e6d9971f044a3d2a95dcdb3257635f474e57ad88ae23d29c2cdb321ae23cc05d9382a90f23d4a4388ef270a23ccbd688e910965c5ca608f2722561c4422b8830a90f4e14479971729825eb4a4388e91b663ccc89580c92cda23c47938e0d2f2144ae89588eca70b36cc0649487044a0e44040938511e2115c86b877d0efe5eb47198f89222e23a4b5596e3026e513c1b190551eda239a88bcdb3044a23bc47491171fad3db66d9845721ae38cc7c4971729825eb43bf938511e202041c880c9290e089447695b111d25aacb7181371eda46fc84a91d125714e166d983910192089422b90d70efa1dfc9c288ef233a23a4bba93a69e5f3cbc70c969c9b6736cc22b88f4ae0f5c1ca4951dfae0e477a719d7071c6541a6b839068a2575c1c89555b1ae0e56c2b5ad7072d69569eb8395a69ddf5c1c8ef539bae0e4e6aa1cd707287157feb8395fe9e5b5c1c7965473ae0e51caa60d70729814746b8391d09f1b5c1c7c65761ae0e5d82bd6d7072f595c5eb8b970788aa23d2b28d6512e0e23cabe2c0bb2f89524e86b949311d143deba490f6ad3b319cb4e8eeeab1b563476c88ed293a068cb35549d844a36cab35d0d72cd6524c474566bacd6) (q (ReplayFast.packedGroup 4 0x58cb2a88ef2a5629f28c7d18f11ea36cc86b8eff1b2a3bbc064822511d23b6cb8f94872ff1463e47b8eff21ae36cc47a8d950192463c77f8ec5108e23a2762cec52141463e7b8823511d621ac8c788e8ae3f435cb8f88f51b6608940d180812aae41441c880c911de5eec9aa8da3236d365622b88f49ddf23d422b8eef2b1a23aa777d0d71b6623d477f8eef2b623654647905118a223cc06497a9044a2ddc22b823511d22bbc7b88edb02ce058c9ba8eab290e3e5495c88ef180223dc667839529ae54ac9aa92dd206a096466f8a7d23c65d4c79f8e690e2a5434b748ee72bfe583cafa94f32cbe5364ae9548790c63bfa95cc847106d56c6b8f8b369b2b3bbc60a4eff91e23bbe77788eb1e665632777d0d711ea36cc4748eef08ae23d2777d707044a068c06482350442058c0b38eef1dfe365286bc8f508ae435c47695b1257223b422b90d7290e56c46ea943911ed375622b8dd511da5d848e8956311d137566ea845723be23a26eac4571baa36cc47888ef052611441d2956f11da06bca4382252b6235d4229953f20da441c6c3807b1e963d349d951079b6623c44779107182e56ac22b90d7180223b47c68b772e3e2cdc9cd8a7d280e48bc5a5909f2f565524bd9960f2a4a55bc7f5958d1606377c94b951525ba43dca438f2d199e) (ReplayFast.packedGroup 1 0x3cccb8388f508ae23d46d995b121ae3bfc8c780c9044a3c1c5bb958d11d62c0c11a9321290e5efc4748aef1ee2504c76d97f902ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400088404000000000000000000000008000000008000000820100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400088404000000000000000000000008000000008000000820100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400088404000000000000000000000008000000008000000820100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 53, 59, 87, 123, 218, 226, 231, 235, 250] 0x400088404000000000000000000000008000000008000000820100000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ false
    have hv : Q7.OrbitH7.ext p d 61 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 113 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 48) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 48 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
