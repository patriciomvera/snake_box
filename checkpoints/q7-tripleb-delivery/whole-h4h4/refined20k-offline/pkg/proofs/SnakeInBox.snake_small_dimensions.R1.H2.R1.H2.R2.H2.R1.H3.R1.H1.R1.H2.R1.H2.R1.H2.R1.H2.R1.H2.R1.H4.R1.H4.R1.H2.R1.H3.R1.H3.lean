import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x11ae2e26e)) (leaf 0x1ce2dc53827)) (.fork (leaf 0xa213c26811) (leaf 0x1ee39c6b8c7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x14d693524)) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d432835) (leaf 0xe75c738c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1376674cc)) (leaf 0x1a232462889)) (.fork (leaf 0x1021842e851) (leaf 0x122814))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x150870)) (leaf 0x2102202402803004)) (.fork (leaf 0x16e27c4b893) (leaf 0x102dfe260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0x12a64d276)) (leaf 0x1722dc5a839)) (.fork (leaf 0x1ae1dc2f857) (leaf 0xc0d7a2f2))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x15eeb656a)) (leaf 0x1de3ac738cf)) (.fork (leaf 0x15226444809) (leaf 0x12d82a)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x14267d4f8)) (leaf 0x1b235c69857)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xdd5b324a))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x18bf102ae)) (leaf 0x7e0dc17827)) (.fork (leaf 0x1be2844f81f) (leaf 0x10e615428))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 30 4 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨(up h 40 [39, 38, 8] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 44 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 15 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(prev h 38 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 9 0 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 55 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(inc h 34 7 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(up h 43 [47, 59, 107] (by decide)),(prev h 4 6 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 49 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 20 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(prev h 41 6 (by decide))⟩,(up h 107 [108, 105, 43] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 12 7 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 79 [80, 111, 15] (by decide)),(prev h 26 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x122e3e272)) (leaf 0x1822c456831)) (.fork (leaf 0xe615c29843) (leaf 0xb7d68236))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x156ea6290)) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1f61ec3983b) (leaf 0xee5d53a8)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x141852)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x3903a06c0d019422024) (leaf 0x124818))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1538f6)) (leaf 0xda1341680d)) (.fork (leaf 0x1b627c4d893) (leaf 0x10960b414))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x13e8cc)) (leaf 0x18e31461883)) (.fork (leaf 0x1b616c2981b) (leaf 0xc7d8830e))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x14d86a)) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16224447889) (leaf 0xfcdf23e2)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x148689288)) (leaf 0x1b23544c859)) (.fork (leaf 0xee1cc31833) (leaf 0xe2dbe24e))) (.fork (.fork (leaf 0xba1342580d) (leaf 0xee1cc33863)) (.fork (leaf 0x1c22844f891) (leaf 0x11462126a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 32 6 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨(up h 41 [43, 33, 57] (by decide)),(inc h 2 2 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(inc h 47 5 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(prev h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 11 0 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(prev h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨(up h 45 [41, 13, 109] (by decide)),(prev h 6 6 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 52 0 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(prev h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 43 4 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 57 [59, 49, 25] (by decide)),(inc h 14 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 6] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 28 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x11ee36270)) (leaf 0x1622b45582d)) (.fork (leaf 0xae15429813) (leaf 0x11a804))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1478de)) (leaf 0x1e63ac71863)) (.fork (leaf 0xee1cc2b837) (leaf 0xeadce252)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x13a66d280)) (leaf 0x1d633c6584b)) (.fork (leaf 0x1c61cc33863) (leaf 0x123816))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x176ee65ca)) (leaf 0x14620c11803)) (.fork (leaf 0x17627c4e89b) (leaf 0x105e04262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x13d84a)) (leaf 0x1fa2f45a89d)) (.fork (leaf 0xb215c2a819) (leaf 0xc4581300))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x14c868)) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x15a2744888d) (leaf 0x12e8ac)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x145683504)) (leaf 0x1b235c6a859)) (.fork (leaf 0xde1ac2782f) (leaf 0xdfdb836e))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x2bd)) (leaf 0xda19426845)) (.fork (leaf 0x14227c4e899) (leaf 0x11161b268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 31 5 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨(up h 41 [42, 43, 9] (by decide)),(pinD h 1 0 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(inc h 16 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 39 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 10 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 56 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨(up h 44 [43, 42, 12] (by decide)),(prev h 5 6 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 21 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 42 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 13 5 (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(start h 6 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 27 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x126645274)) (leaf 0x17a2e45a835)) (.fork (leaf 0x3503a0580aa14822014) (leaf 0xbcd722e2))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x15b6af292)) (leaf 0x1f23a473869)) (.fork (leaf 0x14622c41803) (leaf 0xf25dd256)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x142854)) (leaf 0x1b635469893)) (.fork (leaf 0x1d21a433865) (leaf 0x12589a))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x184f022aa)) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1338b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x134e6227c)) (leaf 0x1ce35c648c7)) (.fork (leaf 0xfa1742a84d) (leaf 0xcbd9031e))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x16bed029c)) (leaf 0x5602c)) (.fork (leaf 0x1aa2d44a893) (leaf 0xffdf825e)))) (.fork (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x14585a)) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xf21d439855) (leaf 0x128820))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1ba3544e895)) (.fork (leaf 0x16a2b4528a3) (leaf 0x11762726c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(inc h 33 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 3 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 48 7 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 18 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 12 1 (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 26 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 37 7 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨(up h 46 [42, 38, 62] (by decide)),(prev h 7 7 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 53 5 (by decide))⟩,(filled h 21 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 15 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 29 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x138840)) (leaf 0x1d22e454889)) (.fork (leaf 0x1a21c42884d) (leaf 0xb1d5c2b6))) (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0x14fe9828c)) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf21dc39857) (leaf 0x1298a2)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1386694d0)) (leaf 0x1d633c658c3)) (.fork (leaf 0xe619431843) (leaf 0xd1d9c244))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x173ee02a0)) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1422644b889) (leaf 0x103e003fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x12c651278)) (leaf 0x17e2ec5983b)) (.fork (leaf 0x3582f0580ae14823016) (leaf 0xc2d7e23c))) (.fork (.fork (.fork (leaf 0x7a0e41a815) (leaf 0x161ebc296)) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x13623445883) (leaf 0xf85e925a)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x144681286)) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1942682d) (leaf 0xdedb624c))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x2b5)) (leaf 0xf61cc1d833)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x110619268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 31 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨(up h 40 [38, 56, 104] (by decide)),(prev h 0 4 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 45 5 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 16 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(prev h 38 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨(up h 49 [50, 57, 33] (by decide)),(inc h 9 5 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 55 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 35 4 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 5 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 10] (by decide)),(inc h 50 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 20 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 42 3 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 13 3 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(start h 2 (by decide))⟩,(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(inc h 27 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x124e42274)) (leaf 0x16e2d459893)) (.fork (leaf 0x1aa1742a815) (leaf 0xb9d6c236))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x1498e2)) (leaf 0x1d239c72869)) (.fork (leaf 0x2022043e879) (leaf 0xf05d9256)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x13de744e6)) (leaf 0x1ae354698c3)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xd8daa248))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1548f8)) (leaf 0xbe15c0f817)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x10a60d418))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x133e6027c)) (leaf 0x1ca354628c3)) (.fork (leaf 0xba16c2a84d) (leaf 0xc9d8c240))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x1696cb29a)) (leaf 0x7)) (.fork (leaf 0x1a228448889) (leaf 0xfedf625e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x14968b288)) (leaf 0x1f636c6585b)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0xe3dc024e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x2023fc4087f)) (.fork (leaf 0x1822844e891) (leaf 0x115623444))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(inc h 33 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 42 [46, 10, 106] (by decide)),(inc h 2 6 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 18 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 40 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 11 5 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(inc h 37 5 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨(up h 46 [45, 42, 38] (by decide)),(inc h 7 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 2 0 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 43 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(prev h 28 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1398c2)) (leaf 0x3b05e0b015a2a85202c)) (.fork (leaf 0xe615429843) (leaf 0xb5d64234))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x1546a128e)) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xfa1ec3985b) (leaf 0xecdd2254)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x13b66f280)) (leaf 0x1a233c6388f)) (.fork (leaf 0x1ca1d432863) (leaf 0xd55a3246))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1528f4)) (leaf 0x15222414809)) (.fork (leaf 0x1b62744d893) (leaf 0x107607262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x13065927a)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0x1b21e42c857) (leaf 0xc658523e))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1656c3298)) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x19e27c4788b) (leaf 0xfbdf025c)))) (.fork (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x146685508)) (leaf 0x1c23646a859)) (.fork (leaf 0x1de1bc2782f) (leaf 0xe0dba372))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb215c2a853)) (.fork (leaf 0x14227c4e821) (leaf 0x1358ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(pinD h 32 1 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 46 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(inc h 17 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 39 6 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩,⟨(up h 50 [49, 58, 114] (by decide)),(inc h 10 5 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 24 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(inc h 36 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 44 [43, 60, 108] (by decide)),(inc h 6 3 (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 51 6 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(prev h 42 7 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(prev h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 28 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x128649276)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0xee17c2c857) (leaf 0x11d88a))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x15deb4566)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x18628c41803) (leaf 0xf45e1258)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x14167b4f4)) (leaf 0x1b23544a855)) (.fork (leaf 0xf21a432829) (leaf 0xdc5b124a))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x1887092ac)) (leaf 0x14227c1081f)) (.fork (leaf 0x14227c4b81f) (leaf 0x10d613266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x13666527e)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xfe17c2b84f) (leaf 0xcdd94242))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x14f8ee)) (leaf 0x6704e)) (.fork (leaf 0x1aa2744a815) (leaf 0x1308b0)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x14c691520)) (leaf 0x1be36c6b89f)) (.fork (leaf 0xea1cc32855) (leaf 0xe65c5388))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1f63ac5d8ab)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x118e2a26c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 34 3 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(up h 43 [44, 47, 59] (by decide)),(pinD h 4 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 49 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 19 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 41 4 (by decide))⟩,(up h 106 [108, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 12 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 79 [80, 75, 15] (by decide)),(inc h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(inc h 38 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 47 [43, 39, 63] (by decide)),(inc h 8 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 38 (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(pinD h 23 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 44 5 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(prev h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 29 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x11be3026e)) (leaf 0x1d22a453889)) (.fork (leaf 0x1a214426849) (leaf 0xb0d5a2b2))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x1468dc)) (leaf 0x1ce394718c3)) (.fork (leaf 0xea1942a835) (leaf 0xe7dc838e)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x137e684ce)) (leaf 0x1d234464889)) (.fork (leaf 0xe619c32863) (leaf 0xd0d9a244))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x172ede2a0)) (leaf 0x2402803004003004)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x1035ff3fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x13c8c8)) (leaf 0x1722dc54839)) (.fork (leaf 0x3583b0580ae14823016) (leaf 0x11e80c))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x160eba296)) (leaf 0x2023c4748d1)) (.fork (leaf 0x1922a444809) (leaf 0xf75e725a)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x142e7e4fa)) (leaf 0x1ae34c63857)) (.fork (leaf 0xe21b43284d) (leaf 0x12681c))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x18ff1862e)) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1348b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(inc h 30 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨(up h 40 [38, 36, 104] (by decide)),(prev h 0 2 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(prev h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(prev h 38 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 49 [50, 51, 57] (by decide)),(inc h 9 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 55 5 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 23 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 5 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 50 4 (by decide))⟩,(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 20 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 41 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(pinD h 13 0 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(pinD h 27 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x13a844)) (leaf 0x1e22c456831)) (.fork (leaf 0xe616c29843) (leaf 0xb8d6a236))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x157ea8290)) (leaf 0x1d239c728c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12b826)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x13d673282)) (leaf 0x1a233c48851)) (.fork (leaf 0x3903a0680ca18822024) (leaf 0xd7da8248))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x17e6f52a6)) (leaf 0x13a2540e815)) (.fork (leaf 0x1b627c4d81b) (leaf 0x109e0c416))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x13365f27c)) (leaf 0x388690ca18c31061842)) (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x120810))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x168eca29a)) (leaf 0x5)) (.fork (leaf 0x14224446889) (leaf 0x12f8ae)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x148e8a288)) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xe35bf24e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x2023e440879)) (.fork (leaf 0x1c22844e899) (leaf 0x114e2226a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨(up h 41 [45, 33, 57] (by decide)),(inc h 2 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 47 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 18 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 40 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 11 3 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 37 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 7 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 52 6 (by decide))⟩,(forced h 1 0 (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(pinD h 22 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 43 5 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 28 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x11fe38270)) (leaf 0x1622b44682d)) (.fork (leaf 0xe616c2a853) (leaf 0xb4d62234))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x15369f28e)) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x12a824)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x13ae6e280)) (leaf 0x1d636c6588b)) (.fork (leaf 0x1ca1a432863) (leaf 0xd45a1246))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1776e75cc)) (leaf 0x12222408809)) (.fork (leaf 0x13e2744d81b) (leaf 0x106605262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x12f65727a)) (leaf 0x17a2b44e83d)) (.fork (leaf 0x1b21842c857) (leaf 0x11f80e))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x164ec2298)) (leaf 0x1ee39c5b877)) (.fork (leaf 0x13e2444788b) (leaf 0xfb5ef25c)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x145e84506)) (leaf 0x1f23646b899)) (.fork (leaf 0x1de1bc3382f) (leaf 0xe05b9370))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x63e)) (leaf 0xa213c2684b)) (.fork (leaf 0x1822844f89d) (leaf 0x111e1c268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(inc h 31 7 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 46 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(pinD h 17 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 39 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 50 [49, 52, 114] (by decide)),(inc h 10 3 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 24 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 36 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩,⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 6 0 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 51 5 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(inc h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 42 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 13 6 (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(finish h)⟩,(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 27 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x13b846)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0x3502e0580aa14822014) (leaf 0xbdd742e6))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x15d6b3294)) (leaf 0x1d239c54869)) (.fork (leaf 0x14624c41803) (leaf 0x12c8a8)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x140e7a284)) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21c434865) (leaf 0xdbdb024a))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x15687c)) (leaf 0xf616c1d81b)) (.fork (leaf 0x14227c4d897) (leaf 0x10ce12266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x13f84e)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xbe16c2b84f) (leaf 0x121892))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x16ced229c)) (leaf 0x5b036)) (.fork (leaf 0x1aa2744c895) (leaf 0x1005f93f0)))) (.fork (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x14be9051e)) (leaf 0x1ba3544e85d)) (.fork (leaf 0xfa1d439855) (leaf 0xe5dc4250))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x14227c4e89b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x117e2826c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(pinD h 34 0 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 3 7 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 49 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 19 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 41 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(inc h 12 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 8 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 26 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 22 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(prev h 44 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(inc h 15 3 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 29 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x11de34270)) (leaf 0x1d62b4558a3)) (.fork (leaf 0xb615c2a853) (leaf 0xb2d5e2ba))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x150e9a28c)) (leaf 0x1d639c718a3)) (.fork (leaf 0xee1cc33857) (leaf 0xe9dcc252)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1408d0)) (leaf 0x1b633c6588b)) (.fork (leaf 0xe619c31843) (leaf 0xd259d338))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x1518f2)) (leaf 0x11620c05803)) (.fork (leaf 0x13e2744d893) (leaf 0x1318b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x12d653278)) (leaf 0x1822f45689d)) (.fork (leaf 0xb215c2a849) (leaf 0xc357f2fc))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1626bd296)) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x15a2444688b) (leaf 0xf95eb25a)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x144e82502)) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0xdf5b736c))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x2b9)) (leaf 0x20230440841)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x110e1a268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 31 3 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨(up h 41 [42, 43, 45] (by decide)),(prev h 0 6 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 45 7 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 59 [57, 51, 43] (by decide)),(inc h 16 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 49 [51, 57, 33] (by decide)),(prev h 9 6 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 24 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 35 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 36] (by decide)),(prev h 5 4 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 50 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 20 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 42 4 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(prev h 13 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(start h 4 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 27 5 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x125643484)) (leaf 0x1762dc59893)) (.fork (leaf 0x3503a05c0b015422014) (leaf 0xbbd702de))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x15a6ad292)) (leaf 0x1e23a473869)) (.fork (leaf 0x2022043c861) (leaf 0xf15db256)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x13ee76282)) (leaf 0x1b6354698c3)) (.fork (leaf 0xd219c32849) (leaf 0xd9dac248))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x181efc2a8)) (leaf 0xee15c1b817)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x10ae0e41a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x13466127c)) (leaf 0x1ae33c648c7)) (.fork (leaf 0x1ba1742d81d) (leaf 0xcad8e240))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x14e86c)) (leaf 0x4e01c)) (.fork (leaf 0x16a2744a893) (leaf 0xff5f725e)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x149e8c288)) (leaf 0x3786e0db1a43284d05a)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xe45c124e))) (.fork (.fork (leaf 0xde13c25847) (leaf 0x1be33c4f88f)) (.fork (leaf 0x14227448821) (leaf 0x1368bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 33 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 3 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 48 5 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 18 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(inc h 40 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(inc h 11 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 37 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨(up h 46 [45, 14, 110] (by decide)),(inc h 7 5 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 53 0 (by decide))⟩,(filled h 13 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(inc h 43 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 14 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 55] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 29 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x121e3c272)) (leaf 0x1e22c4568a9)) (.fork (leaf 0xe616c2b853) (leaf 0xb6d66234))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x1488e0)) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0xf61cc3583b) (leaf 0xeddd4254)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x13be70280)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x1ca19431825) (leaf 0xd5da4346))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x17aeee2a4)) (leaf 0xba1340e80d)) (.fork (leaf 0x1b62744d88b) (leaf 0x108e0a264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x13165b27a)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0xc21642a849) (leaf 0xc758723e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x165ec4298)) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x12223c46889) (leaf 0xfc5f13e0)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1448d8)) (leaf 0x1f23646a899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12789e))) (.fork (.fork (leaf 0xb613425843) (leaf 0x20238440861)) (.fork (leaf 0x1c22844f899) (leaf 0x113e2026a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(inc h 32 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨(up h 41 [43, 45, 57] (by decide)),(inc h 1 7 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 47 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 17 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(inc h 39 7 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 50 [49, 18, 114] (by decide)),(prev h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 25 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 36 7 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(up h 44 [42, 48, 36] (by decide)),(inc h 6 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 51 7 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(prev h 21 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(pinD h 14 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 28 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x12964b276)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x1ae1dc2c857) (leaf 0xbfd782ee))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x15e6b5568)) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x15224444809) (leaf 0xf55e3258)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x141e7c4f6)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d21a432849) (leaf 0xdcdb224a))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x15787e)) (leaf 0xda19416825)) (.fork (leaf 0x1be2fc5089f) (leaf 0x10de14266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x136e664ca)) (leaf 0x19231c62889)) (.fork (leaf 0x1be17c2b84f) (leaf 0xced96242))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x16fed829e)) (leaf 0x73066)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1025fd260)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x14ce92522)) (leaf 0x1be35c6789f)) (.fork (leaf 0x1ea1d439865) (leaf 0xe6dc638a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ea3946a8c5)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1378be))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 34 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(up h 43 [44, 59, 107] (by decide)),(prev h 4 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 49 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 19 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(prev h 41 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 12 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(inc h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 38 4 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(up h 47 [43, 39, 111] (by decide)),(inc h 8 6 (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 50 (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(prev h 44 6 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 30 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x11b62f26e)) (leaf 0x1622a453889)) (.fork (leaf 0x1a21442784d) (leaf 0x1f63ac6d8cb))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0x14685c)) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1d432855) (leaf 0xe7dc8250)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x137e6827e)) (leaf 0x1d232462889)) (.fork (leaf 0x3803085e0b816028020) (leaf 0x122894))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1508f0)) (leaf 0x610a212422843084)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x102dfe3fa))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x13c848)) (leaf 0x1822e45b8a9)) (.fork (leaf 0x1ae1dc2b847) (leaf 0xc157b2f4))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x14b866)) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19226444809) (leaf 0x12d8aa)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x142e7e284)) (leaf 0x1be3646b8c7)) (.fork (leaf 0xda1ac3284d) (leaf 0xdd5b3364))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x18c7112ae)) (leaf 0x7a0ec1682b)) (.fork (leaf 0x13e26c4b88f) (leaf 0x134838))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(inc h 30 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨(up h 40 [39, 38, 104] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 15 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 38 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 9 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 55 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 23 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨(up h 43 [35, 59, 107] (by decide)),(prev h 4 7 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 20 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 41 7 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 12 7 (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 27 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x12363f272)) (leaf 0x1622b448831)) (.fork (leaf 0xe615c29813) (leaf 0xb8569236))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1576a7290)) (leaf 0x1f23a4738e5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0xeedd63aa)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1418d2)) (leaf 0x1a233c64851)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x124898))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x17def42a6)) (leaf 0xde13c1780f)) (.fork (leaf 0x1b627c4d88b) (leaf 0x109e0c264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x132e5e27c)) (leaf 0x1c631461883)) (.fork (leaf 0x1b616c2581b) (leaf 0xc8589310))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1686c929a)) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1a224447889) (leaf 0x12f82e)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x148689510)) (leaf 0x1f63746d85b)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xe2dbe37a))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023c440871)) (.fork (leaf 0x1822844e899) (leaf 0x114621440))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 32 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 41 [43, 57, 9] (by decide)),(inc h 2 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(inc h 47 6 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(prev h 17 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(pinD h 11 1 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 25 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 37 3 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨(up h 45 [37, 13, 109] (by decide)),(prev h 6 7 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 52 5 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 22 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 43 4 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 14 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(prev h 28 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x11f637270)) (leaf 0x15a2ac4682d)) (.fork (leaf 0x1a615c2a853) (leaf 0xb4561234))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x152e9e28e)) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x1ee1dc33857) (leaf 0xeb5cf252)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x13a66d4d8)) (leaf 0x1d636c658c3)) (.fork (leaf 0xd219431825) (leaf 0x123896))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1776e72a2)) (leaf 0x18620c21803)) (.fork (leaf 0x1b627c4e89b) (leaf 0x105e04406))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x13d8ca)) (leaf 0x1fa2f45689d)) (.fork (leaf 0x1b21642b855) (leaf 0xc4d82302))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x14c8e8)) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x15a2744680d) (leaf 0xfadee25c)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x145e84286)) (leaf 0x1c23646b899)) (.fork (leaf 0xde19c2782f) (leaf 0xe05b924c))) (.fork (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x2bf)) (leaf 0xbe15c27847)) (.fork (leaf 0x14227c4e891) (leaf 0x11161b434))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 31 6 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨(up h 41 [42, 43, 105] (by decide)),(inc h 1 2 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 46 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 59 [51, 43, 123] (by decide)),(inc h 16 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 39 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 10 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 24 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 44 [43, 42, 108] (by decide)),(prev h 5 7 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 21 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 42 6 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 13 6 (by decide))⟩⟩,⟨⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(start h 7 (by decide))⟩,(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(prev h 27 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x126e46274)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0x3503a05c0b015429014) (leaf 0xbd5732e4))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x14a8e4)) (leaf 0x1d239c64869)) (.fork (leaf 0x18622c41803) (leaf 0x12c828)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1428d4)) (leaf 0x1b635469853)) (.fork (leaf 0xe21a432829) (leaf 0xdb5af24a))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1857032aa)) (leaf 0x13e26c0f81b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x10c611266))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x134e624c2)) (leaf 0x1ae33c638c3)) (.fork (leaf 0x1ba1742a84d) (leaf 0x121812))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x16c6d129c)) (leaf 0x5702e)) (.fork (leaf 0x16a2744c895) (leaf 0xffdf83ee)))) (.fork (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x14be9028a)) (leaf 0x1ba36c6a85d)) (.fork (leaf 0xf21d439835) (leaf 0x1288a0))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x11762744c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(inc h 33 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 19 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 52 [50, 56, 20] (by decide)),(inc h 12 3 (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 26 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(prev h 37 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨(up h 46 [42, 38, 110] (by decide)),(pinD h 8 0 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 22 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 22 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 44 4 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩,⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 15 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 29 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1388c0)) (leaf 0x3a05c0b015229852028)) (.fork (leaf 0x1a214426811) (leaf 0xb255d2b8))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x15069928c)) (leaf 0x1d639c718c3)) (.fork (leaf 0xfe1dc39857) (leaf 0xe95cb252)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x140850)) (leaf 0x1d636c678cb)) (.fork (leaf 0xe619431823) (leaf 0xd1d9c336))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x151872)) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x131832))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x12ce52278)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xc21642b855) (leaf 0xc357f23c))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x161ebc576)) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0xf8dea25a)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x144e82286)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0xdf5b724c))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x2b7)) (leaf 0x1722dc1c837)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x110619430))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(pinD h 31 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨(up h 40 [38, 8, 104] (by decide)),(prev h 0 5 (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 45 6 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 16 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(up h 49 [50, 57, 17] (by decide)),(prev h 9 5 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 56 0 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 24 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(inc h 35 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 48] (by decide)),(inc h 5 4 (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(prev h 50 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 20 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 42 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 13 4 (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(start h 3 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(prev h 27 4 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x125643274)) (leaf 0x1762dc598a3)) (.fork (leaf 0x1aa15422815) (leaf 0xba56d236))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x159eac292)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x2022043c871) (leaf 0xf0dda256)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x13e675282)) (leaf 0x1ae35469893)) (.fork (leaf 0x1d0360680ca18822024) (leaf 0xd95ab248))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x1816fb2a8)) (leaf 0x13e25c0f817)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x10ae0e264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x133e604be)) (leaf 0x1ce324638c3)) (.fork (leaf 0xfa1742d84d) (leaf 0xca58d240))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x1696cb594)) (leaf 0x87)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xfedf63ea)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x14968b514)) (leaf 0x1f636c4d85b)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xe3dc037e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1c22844e891) (leaf 0x13683c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 33 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 42 [34, 10, 106] (by decide)),(inc h 2 7 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 48 4 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 18 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(inc h 40 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(inc h 11 6 (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 25 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(prev h 37 5 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨(up h 46 [45, 38, 62] (by decide)),(inc h 7 4 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 52 7 (by decide))⟩,(forced h 2 1 (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(prev h 22 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(prev h 43 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 14 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 29 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x12163b272)) (leaf 0x1822c4568a9)) (.fork (leaf 0xe615429813) (leaf 0xb6565234))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x148860)) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfa1ec3983b) (leaf 0xed5d3254)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x13b66f4dc)) (leaf 0x19e31c4784f)) (.fork (leaf 0x1ca19431845) (leaf 0xd5da4246))) (.fork (.fork (.fork (leaf 0x17a0f41a81d) (leaf 0x17a6ed2a4)) (leaf 0x19222424809)) (.fork (leaf 0x1762744d88b) (leaf 0x1328b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0x130e5a27a)) (leaf 0x1fe2fc5b89f)) (.fork (leaf 0x1b21642b819) (leaf 0xc6d8623e))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1656c3584)) (leaf 0x1fe3ec758db)) (.fork (leaf 0x19e27c4780f) (leaf 0xfbdf03de)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x144858)) (leaf 0x1b235464859)) (.fork (leaf 0x1021c437851) (leaf 0x12781e))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xee1cc2b853)) (.fork (leaf 0x1822844f899) (leaf 0x11361f26a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 32 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 6 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 17 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 39 6 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 50 [49, 34, 114] (by decide)),(inc h 10 6 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 94] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 25 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(inc h 36 6 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨(up h 44 [43, 12, 108] (by decide)),(inc h 6 4 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 51 6 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 21 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 14 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 28 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x128e4a276)) (leaf 0x2f85c0b71642984b036)) (.fork (leaf 0xee1642b847) (leaf 0xbf57723a))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x15e6b5294)) (leaf 0x1da3ac728ad)) (.fork (leaf 0x13224444809) (leaf 0xf4de2258)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x141e7c284)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d21e434865) (leaf 0xdc5b1360))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x188f0a2ac)) (leaf 0x7a0d416825)) (.fork (leaf 0x14227c4781f) (leaf 0x10d613424))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x136e6627e)) (leaf 0x1ce33c63847)) (.fork (leaf 0xbe15c2781f) (leaf 0xce595242))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x16f6d729e)) (leaf 0x6a054)) (.fork (leaf 0x16e27c4c897) (leaf 0x101dfc260)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x14ce9228a)) (leaf 0x1be36c6789f)) (.fork (leaf 0xea1cc32835) (leaf 0xe6dc6250))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x13783e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 34 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨(up h 43 [44, 35, 59] (by decide)),(inc h 4 3 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 49 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 19 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(inc h 41 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(prev h 12 5 (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 79 [80, 71, 15] (by decide)),(prev h 26 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 38 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 47 [43, 39, 15] (by decide)),(inc h 8 5 (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 54 5 (by decide))⟩,(filled h 41 (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 23 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 44 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 58 [57, 50, 26] (by decide)),(inc h 15 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 30 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x11c63126e)) (leaf 0x1d22c454889)) (.fork (leaf 0x1a21842884d) (leaf 0xb155b2b4))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x14f69728c)) (leaf 0x1d6394718c3)) (.fork (leaf 0x1ea1d432855) (leaf 0x129822)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x13866927e)) (leaf 0x1b633c658c3)) (.fork (leaf 0xe61ac32863) (leaf 0xd159b244))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x1736df2a0)) (leaf 0x640a813024043084)) (.fork (leaf 0x16e27c4b817) (leaf 0x103e00260))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x12be50278)) (leaf 0x1722dc4c839)) (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x11e88c))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1616bb296)) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x11e23445883) (leaf 0xf7de825a)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x1438d6)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0xfa1b43284d) (leaf 0x12689c))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x2b3)) (leaf 0x7a0ec1a833)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x10fe18268))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(inc h 30 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨(up h 40 [38, 48, 104] (by decide)),(prev h 0 3 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 45 4 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 16 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 38 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(inc h 9 4 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 55 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 23 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 35 3 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 5 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 50 5 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 20 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 13 1 (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(start h 1 (by decide))⟩,(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 27 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x13a8c4)) (leaf 0x16e2d4598a3)) (.fork (leaf 0xe616c29813) (leaf 0xb956b236))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x149862)) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043f879) (leaf 0x12b8a6)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x13de74282)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x390360680ca18822024) (leaf 0xd85a9248))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x154878)) (leaf 0xea1541a815)) (.fork (leaf 0x1422744d895) (leaf 0x10a60d264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x13365f4bc)) (leaf 0x1aa324628c3)) (.fork (leaf 0xc21742d84d) (leaf 0x120890))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x168eca592)) (leaf 0x85)) (.fork (leaf 0x1a224446889) (leaf 0xfe5f525e)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x148e8a512)) (leaf 0x1f636c6985b)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0xe35bf37c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x2023f44087d)) (.fork (leaf 0x1422744c821) (leaf 0x11562326a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(pinD h 18 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(inc h 40 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 11 4 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 25 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 37 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 7 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 52 6 (by decide))⟩,(forced h 1 1 (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(inc h 22 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 43 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 14 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 28 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x139842)) (leaf 0x3b0580ad1542904602c)) (.fork (leaf 0xb615429813) (leaf 0xb5563234))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x153ea028e)) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x12a8a4)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x13ae6e4da)) (leaf 0x1d636c6584b)) (.fork (leaf 0x1ca1b432863) (leaf 0xd4da2246))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x152874)) (leaf 0x1322240c809)) (.fork (leaf 0x1762744d893) (leaf 0x106e06262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x12fe5827a)) (leaf 0x1822fc5b89f)) (.fork (leaf 0x1b21642b849) (leaf 0x11f88e))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x164ec2582)) (leaf 0x1fa3ec758db)) (.fork (leaf 0x19e27c4888f) (leaf 0xfb5ef3dc)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x146685286)) (leaf 0x1c23646a899)) (.fork (leaf 0xfe1bc2782f) (leaf 0xe0dba24c))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1a233c2884f)) (.fork (leaf 0x1c22844f89d) (leaf 0x111e1c436))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 32 0 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 46 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 17 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 39 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 50 [49, 54, 114] (by decide)),(inc h 10 4 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 24 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 36 4 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 6 1 (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(prev h 51 5 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 21 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(inc h 42 7 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 13 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(prev h 27 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x13b8c6)) (leaf 0x3d85c0b71642984b036)) (.fork (leaf 0x3503a05c0b015429044) (leaf 0x11d80a))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x15deb4294)) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x18624c41803) (leaf 0xf3de0258)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x14167b284)) (leaf 0x1b635c69893)) (.fork (leaf 0xf21a432849) (leaf 0xdbdb035e))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x1568fc)) (leaf 0x1422741081d)) (.fork (leaf 0x1be2844f897) (leaf 0x10ce12422))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x13f8ce)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xbe16c2b81f) (leaf 0xcd593242))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0x14f86e)) (leaf 0x6604c)) (.fork (leaf 0x1aa2d44e895) (leaf 0x130830)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x14c69128a)) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1d439835) (leaf 0xe65c5250))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x11862926c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(pinD h 4 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 49 5 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 19 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 41 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(prev h 12 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 79 [80, 75, 111] (by decide)),(prev h 26 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 47 [45, 43, 15] (by decide)),(inc h 8 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 37 (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 23 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 44 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(inc h 15 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 29 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x11e635270)) (leaf 0x1d62b45588b)) (.fork (leaf 0xe615c2a853) (leaf 0xb355f2bc))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x14785e)) (leaf 0x1d639c71863)) (.fork (leaf 0xee1cc33837) (leaf 0xea5cd252)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x139e6c280)) (leaf 0x1d633c6588b)) (.fork (leaf 0xe619c31823) (leaf 0xd2d9e33a))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x176ee62a2)) (leaf 0x12620c09803)) (.fork (leaf 0x13e2744d88b) (leaf 0x105603262))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x12de54278)) (leaf 0x17a2d45689d)) (.fork (leaf 0xf21642b855) (leaf 0xc3d802fe))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1626bd578)) (leaf 0x1f23dc738b7)) (.fork (leaf 0x15a2744688b) (leaf 0x12e82c)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x145683286)) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc2782f) (leaf 0xdfdb824c))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x2bb)) (leaf 0xba15426845)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x110e1a432))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 31 4 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨(up h 41 [42, 43, 57] (by decide)),(prev h 0 7 (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(inc h 16 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 39 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(prev h 9 7 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 24 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 35 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 44 [43, 42, 60] (by decide)),(prev h 5 5 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 50 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(pinD h 21 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 42 5 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(inc h 13 5 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(start h 5 (by decide))⟩,(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(prev h 27 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x125e44274)) (leaf 0x17a2d459835)) (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xbc5712e0))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x15aeae292)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12622c41803) (leaf 0xf1ddc256)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x13f677282)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0xd219c32829) (leaf 0x12581a))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0x15587a)) (leaf 0x13a26c0e81b)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x133836))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1346614c0)) (leaf 0x1ce33c648c7)) (.fork (leaf 0xc21742a84d) (leaf 0xcb58f240))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x14e8ec)) (leaf 0x4f01e)) (.fork (leaf 0x1aa2744a893) (leaf 0xff5f73ec)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x149e8c516)) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0xe45c1380))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x17a2d44e895)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x116e2626c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(inc h 33 5 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 3 4 (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 48 6 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 18 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 40 7 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 12 0 (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 26 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(prev h 37 6 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨(up h 46 [48, 42, 38] (by decide)),(inc h 7 6 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(pinD h 53 1 (by decide))⟩,(filled h 14 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(prev h 22 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 43 7 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 14 7 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 29 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x12263d272)) (leaf 0x1622b454831)) (.fork (leaf 0xb615c29813) (leaf 0x11b806))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1566a5290)) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0xf61cc2d83b) (leaf 0xee5d5254)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x13be704de)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x1ca1d432825) (leaf 0xd65a5348))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x153876)) (leaf 0x13a2340e80d)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x10960b264))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x13e84c)) (leaf 0x3045f0bc1702c050040)) (.fork (leaf 0xf21642a849) (leaf 0xc758730c))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x165ec4586)) (leaf 0x1f63cc758db)) (.fork (leaf 0x14224447889) (leaf 0xfcdf225c)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x147e88288)) (leaf 0x1f23646a859)) (.fork (leaf 0xf61dc39863) (leaf 0xe25bd24e))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xea1cc32863)) (.fork (leaf 0x1822844f891) (leaf 0x113e2043e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 32 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 41 [43, 45, 9] (by decide)),(pinD h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 47 4 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 17 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 39 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 50 [58, 18, 114] (by decide)),(prev h 10 7 (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 25 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨(up h 44 [42, 36, 60] (by decide)),(prev h 6 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 51 7 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 21 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 43 3 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 57 [59, 61, 49] (by decide)),(inc h 14 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 28 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x129e4c276)) (leaf 0x1722dc5a899)) (.fork (leaf 0x1ae15c29847) (leaf 0xc05792f0))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x15eeb6294)) (leaf 0x1e23bc758e7)) (.fork (leaf 0x19224444809) (leaf 0xf5de4258)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x14267d284)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d21a432829) (leaf 0xdcdb2362))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x1578fe)) (leaf 0x15a29416825)) (.fork (leaf 0x17e2844f81f) (leaf 0x10de14426))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x13766727e)) (leaf 0x1d232463889)) (.fork (leaf 0x1be17c2b81f) (leaf 0xcf597242))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1706d929e)) (leaf 0x79072)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1025fd3f8)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x14d69328a)) (leaf 0x1be33c4f85f)) (.fork (leaf 0xea1cc2a835) (leaf 0xe75c7250))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1de39c678c7)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x11a62d26e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(inc h 34 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(up h 43 [41, 35, 107] (by decide)),(prev h 4 5 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(inc h 49 7 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 19 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 41 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(prev h 12 6 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 79 [80, 95, 15] (by decide)),(prev h 26 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 38 5 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 47 [43, 15, 111] (by decide)),(inc h 8 7 (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 56 (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 23 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 44 7 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(inc h 15 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 30 3 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x142c5354b6583e615e25b1c77d0f212d863e1816d0f892d7e15d858896bb145c2ff851a96b72604542898296b3067c5924b5791b6094c46e4b5592a2254c299853514dd2d4e10782e8952701ac549856e96a322bc4614b4f92362a0c48e4b4993462d225a6c43b0ae92d2e2be847514b62d0a543ca8713592d2654389aa968f13fc13e8578968b0be41764b438a3215f25a0c1830b8e05fa59fc3fd0a292cf621e843a96770ff421e843496730e341b54b3785f20b9a59ac2ff166704c41744b3185fe0ba2597c9510562254a596c997060e2662595c4d50b152a1e4d38a8713512c9e593856e96530ffc2be4b27878a17d41e34b1f963e15b2592c13f02fd2c8e0898572964304dc0c04b1f875617d41d44abd957a15f258ec1f70af12c6e5438316963306940c44b1783b607545344b1594ea0fc420683ee962709441268a6c962304342b94b0f8af212442a0849c961b0a141774b0b875e15b2583c4cb160d2c26112822714d12c1e2678a6e960b0ecc2b64b03895212ac5354b01844608845344aff893e15e257ec1fb040229b257dc9c513a92aee55d882295f32aec4104af79576207a57acabb10392bce55d881a953f2a7c39f4af1953e1cf2577ca9f0e752bb654f873895d72a7c39b4a8f951e1cc2574ca8f0e5d2b9e547872c95cb2a3c3954ae3951e1ca2546ca8d0e252b86546871095bf2a343874add951a1c3256dca8d0e152b66558870295af2a6c3554ad595361aa2569ca9b0d4d2b4654d86a4959f2a9c3444aa1954219e2566caa10ced2a8e551866a952f2a8c3344aab8cb62aac54b864c95972aac3244ac988f21452563c27b01312b161ef83e10b152b0e539837109620daa560c09d0add2afe41a8837157b11ec0e585789577205c53b88189573042c2b949f18ade02644f8809e956f15042b9803d0af12ad62b884190bd6105a559c6810d0628fe1bc805d0af52a4e1c3806d0ae92a363838a750e112a3e3928727153b15cc06a80d70aea10042be4a998e2a16fc38b4a958e821d0c548c0ef0ae52a7e3998a7d0e692abe37986f10d8a16dc3634a3d8db6025436e4ab195621bb436d86dd154a2ac45548a9b0dda28f434d86ab0d7a2ac454d8aa70dda28f437786d30daa1b1436386b90d522abc34c4aa58d5e16cc3584a3d8dba1b6c34885ab0d252ac65588a3d15361ab4554869f154a1a3c550867f153e2a4454a8a99153a2a3c54689d313a2183a546ca8d0c392a3e547862a953b2a7431a4a999532190a54aca950ca52a465488662953f2a7c3384a3d95362aa45538aa115461b0436186af0d621aac34d869d0d221a4c34586790cd628f454b8a930c961934323863b147e18e251ec65b0caa195c04b8a3c95632a6c5548aa70dae1b6436286c7155a1af4355869d155f1a2434085a50d052ab636386c50d5e16bc3584aab955618dc538863895572a4c31d4a3d878615ba54dc6a114f61a8a554caa7154a1a32553caa715522a6c54b8a930cba197c32b864b0c9a191c31d8a3d0c712aa6551866c954f2a8433d4aa5954a2a8c54f866e954b2a8433e4aa38cca29e43334aa18ce629cc33a4a9f95222a6c3304a91952a2a443284a9595322a543204a99953a2a643194a9d953a2a7c4e889cf0c192a7e546861a953b2a3c3144a9b95222a5c3274a91952a2a4431f4a9595322a543184a9995322a6c4e789cd0c152a6e546861895332a3c3134a9795222a4c31e4a91952a2a443174a95952a2a5c4e689cb0c112a5e5468616952b2a3c3124a93952218b45498a951392271c3024a95951a184a549ca8f0c412a465488a93139627243034a93951a1852548c623151f15a430f4a8d8aca1842545c0090bd2002a544c0090bce002a543c0090bca002a542c0090bc6002a541c0090bba002a540c0090b9a002a53fc0050b36001a53ec0050b32001a53dc0050b2e001a53cc0050b2a001a53bc0010b26000a53ac0010b22000a539c0010b1e000a538c0010b1a000a537c56b0ace161a536c5690aca1612535c5670ad6160a534c5650ad21602533c54500152996242800694c7120c0034a618902001a52fc47f000d297623e800694b7118c0014a5988c2000a52bc409000d2956203800694a710140034a518806001a527c389000d29361b4800694970d9c0034a4986ca001a523c363000d29161b0800694870d7c0034a4186ba001a51fc349000528f61a380029477001c1a280049473001c1a18004946f001c1a08004946b001c19f80049467001c19e80049463001c19d8004945f000c19c8000945b000c19b80009457000c19a80009453000c1998000944f000c1988000944b000c197800094470024196800a94430024195800a943f0024194800a943b0024193800a94370b6c0044a198502002250bc1d1000928560e78004942706bc0044a1181be0012507c0dd0009283606d8004941703640024a0981660002503c0790009281603b8004940701d40024a0180e600124ffc071000927f6037800493f7013400049f9809600024fbc049000127d6023800493e7011400249f1808600124f7c025000127b60028023000d27ae0028021000d27a6002801f000d279e002801d000d2796002801b000d278e0028019000d278600080170005277e00080150005277600080130005276e000801100052766000800f0005275e000800d0005) (ReplayFast.packedGroup 6 0x2bec5b68acf13712db65d689c096b72d6c4bf8b6d12e92d6e5ad898897732ee44be8b6d12e52ee65ad898695972b2c4bd8b6d12e12b2e5ad8984952f2a5c5d78918952f2d3c4924acd959a2ebc48b4acd969e248a559cab3175e244a559cb4f123d2b7656e8ab3157e2102559cbb3109d2b765d8885c95cb2b9456e8abf107d2b765d9884c95cb2ec442d4ae795ce2b9455f883c95cb2ecc4254ae797622162577caef15ce2afc41d4ae797662122577cbb110ad2aee55d8aef1786201a577cbb510292be657c8aef17862012577cbb510252bde57b8aef1786200a577cbb510212bd657a8aef17862002577cbb5101d2bb65768aef15be1c745734aed952a1d225d3cba715da2b9456e871a974f2a543a34ad195a22e9c5598acd152e2b2c5dc4bd186a62f442b64b75920a240c5ba890304e624125bac4f30af52d1e5a3827f0add2efe0c780c502a52e4646d88dd17222efa5cec57d08de2e725c3ca77090e11d42324b8982ce02fc5c48b86966f15fc10782f9166e17241764b9794e22e5a5bbc5210a462ddc5ba4b3994e62ce25d1c08114e6019c1088135174531562b683ad0be22c12629c1810b8a0612628c57101f216ec07d4c4f8afe0bb42e482e6989b0bac2bf4c4b85c615fa624c2ed0afd311e21b8574988b10e42ba4c43886a15d2620ca8108bd30fe117857a987b29dc2324c3b8a3a15f261cc5170af930de28a857c986b146c2be4c33893a15e2544ca89064530c61d5856c985f0ea42b64c2d875a15b2615ca7b071530a625f857a984f29dc0d94c25897a15ea611ca830a013086250857894eb29d405a4c1f845a15ea60ec2310af5306e119857a983308dc2bd4c1795060a0a60ac2350af5304e53e840a982329cc0274c0f83ca15da606ca71004d302e08785729813078c2bb4c0794fe074a602ca8505b9300e07f8570980303e42b84bff81f615c25fec0fd0ae12fee0ad857497f305742ba4bf7950206c25fac15f0ae92fce0f8857897e307ac2bb4bef83d215da5f6c1f90af12fae0f7857897d3026c2b74be7813215ba5f2c2e50afd2f8e1e5856e97c329cc1b54bdd879e15ba5efc3c50add2eee1e6856e954b0f242b74a8b95160c925e8c02f0aed2b7e56f8bd10df61bf437986f1155e2a945e886fb155e1bc437986fd07b215bc36e86e10d962eec357808b0d612a962b680a50ade1b6c37086cb17762a8635783a50d612f465e88aa10dba1b6c5528aa10db62f7c5e88bdd17761b343598ad1174e2acc5668a9717722b2c322859f0c8d2f7e55086db17a215b436386cb17ba2eea552c6c50d962a945dd4bdd8d5e01ec3584bdb81ee15c25ecc087010629a25ebc09f0add2f5626b84dd0b152ee65dc865895432a843724b2d965a26725e9cb2d13352f4655086e695672acc3424ba7974e1a525e7c57500d206ac5d44bcd92ee150c4bc4a11818628440a94bcb9116080c4464bc98f8611043e24bc791b6134446e4bc589f215ba5e1c7fd15aa1fea5e0c7d10fa61f0c3e287b90b961ec25dfc4d90b152ef621985749557079c2bb4ad98aee07ac2ce81e697072e0c1ad856e947b15ec1068269046d2ab6044831f03152a6e0888572955306fc18282a2954f1334264858a956310342078a6a95ab068c0d4857508ba15ba56bc147028a29a2546c1f50af12a3e538834a953f12c42568a6a958315bc56085a901412a66127824b0b112ede5db8a99153e2a3c5708723151a2b5c56a8ab1154e2aa454d87030de21c143578aad147a1ac435786f30de21a043418091074e15b251ec6890d3a28f435886af0de61bc4348869301260ed42b74a3d8d561a6435486bf0da628f43744ad595aa1ae456c8aaf0d9d2b5e56c8aaf15ae1b4c3758ab10e092a6654a874c976f1d843af8bb70e9e2a643a84bb795c21c7c5748af115472a543a54ae195c22a8c55086eb176e2b5c36a4aa38e022a8437286db0dba1bfc37985b90de12a865db86d10d9e2ab45ddcad30d692ede5698ad50d752b4e5698bb717762a845518bb915552eee5598686976f2e9c34b4bb997722edc2b7865506b6195a5dcc5790ae6195c0208654976f19545c18656976b2024540880a9767210c53f88449763214424b8852975f2ebc2b7891104fe243a5d7c90f168e24425b6c96d16da25ba596cb2d13320bf44cb4b2d965a15fa567c9b5151226da5d6c9bd151626fa56bcad50d7e2b5c5d38aa90d352b5656a8bad15662b3a5d6cba70d312ace3408ab30ada016c3414abf906e2afc2be81cd10692eae02c80570af613c42b64ba982b215d25d3c69115261a4a5d2c6f10de60fb41f38a6e974701540274ba194de2e7e53d8a6c973b14cc28e4b9b92a20ad44a94b998a7614da5cbc38f069e0d2a5cac2090aed2e4e105820514d92dee2ba8b7b00ca29b25c8c8db11ba2d5c26f857a940705842ba4a07940e280c0a74b8f85d215fa527c56f0792293c5c6c3d314dd2e2e1d8856c9713169c0a94b8782ce02fc0aa4b858912123c5354b83807e15ca5c0c2ad055e29b25bfc57b097a17f425f4a4f8ade0f2452783c496fb12ec2bd4b7b82b205745058b7982d229b25bbc3e907d6162a5bac5270a4614842928a6f07c62dce1f2858a96e32544294895296df136c2708a6e96db0b2c2bb4b37841e2cda5b5c99f062a2682596c99713322cb42a3857a96d30c141174b678a1a)) (q (ReplayFast.packedGroup 6 0x34b45744c5799c234b462b87ba95c32b7c5704c9b979a326a5adcbcd16b531c65e68c7097732f345dc4baf979a2eba649cad1192532465688c90959b2dd45664a9796ea240454b4d4995a224b26a3cad1125d35161cb839b14d527d65ed89f517f9350e07480eb14d12fd60698bf49a8315c41648bdb005a00c458f4d3f96c21f4269ec57d14de32fc2378b42957b073455e4ba191162e844464b7d89e22df269dc7c302f21f1269cc1dd03be29a269bc19118a52cce2bf8311166534d637983d90de12abe2bd88b316ae2aba699c4690a2534c60cf81869a5f34b4670876515b52ede0fe81ff0b112a3e1aa834d151d2bb63bb8d07084215c2551c895112e2f2c42f8ace977b310c2fd8bbc95bf338456f8aa30ec62eb45768bb695472a8c5db4bad9a0e1d3a568c927198e24a2670c715018e1c5a5e6cbcd0afa33842b94d2d9a5a2b445e88bac9a5b15c42bb8bad00622b425bacb750aed34ae525856c95db2bb463a4d2987420e045f04cbb822a32ea693c6f3014a1bc268bcd171869349601b803b0ade13ec2bc4d2387420e8c5354b1594d62d9c1ff8b1494872f8c5218bde9a4317bc6164d1f87aa0f5c2c54b7d86ee2df2527c56f14de0d5c5274d1d8ade0f441bd8be296730e0459c4d1b88f2147a68cc1a51681299e2be853f14ce30ea617c1c7184d292e52582730aed292e27a857a964f15bc1ab8b26949b29345258c2e964f15bc1c28b269a2f297c61b4d1587ba0f6c2c54ceb833e33aa689c95912b62cbc4a189469a23119c61e4d0f8eee04ac3bc4d0d8f8611143e24ba7858e0c0c5444aaf9176233c4724ae995d22abc5d34d0b90d221fa684c777083e1de2683c777023a1de2682c8db04b62372671cce30af1340e49b89469a032bc457d4cff8f361e8a67ec0c5029933ee3e184470f892dbe46d8b6f11b933e616a857299ef04cc09a8a6899eb2094653882699e71bcc37880af016229b2677ccef0add33c65378b0708da131a677c1a517cd33b646988e899d703b40bf4b2583422c92674c5390a7a162a673c93b19cb25244ac4ce388f215046104ce192ee0b544bc4cdf99362ebc5438c6f15e22d2457d4cdd887e29ba66dc43f185533663d187b899af05fc2e1818499ab15bc1e8837d17c5334e2bf813719a30bfc5f24ccf8ada0ddc2278c3097f315b41e8837316152fee5fd85c117f133362b88c010b7a300a665c57f06222cd2501c57502ce032c5014cc98ada2ddc65f835118a92d765ae857c998f14442bf82910a1e15f2662c0b901c229d2661c57502d201945fd4c458ada0dd41e88b0a967b15d41fe8b3c969b2d342fb8c44997b141465e4cc1823e04945894cbf8a4a149c5374a3f947e15b2501c57517ea16b45014cbd88d22e1a65dc0c117f932e62bd82ff00aa30fa59acb350afd32de22c8574996b050c0a08a68996706e46134cb1822a04645894caf819e29d2656c115023229b25ffc571005604645ff4cab88e630f2654c57709e609cc2bd4ca7838215da652c8e911d62d5c46788b11175328e49a8944956724ac4838ab2994323844794c9f916e234264ec8b711952cb644888a6959f219443d4bb390ca22025dacbb517652db63e487dc98b31f243f14c6198ae1ed257ac79f0f692bce3cf87ba95b72b6c3c84a95952a1dba577c7550edd317e54a876898cb1d543b44c6b98d231ac47a4c6998ce31a44714c6798c6319c4664c6398c6319445c4c639786318c4544bc3957e2f0c4494abf97622afc43e4bb19762317c5778af310592ec65d8886698bf317c57a8c610fe5317e62e8c5f0fbd317662d8c5d0f95316e62b8c5b0f6d315e62b8c590f41315e56d8c570f252b6e5718adb0efd2b8e54a8ae30ed52a565758a950ead2b4e4ec89d714e200e458b80269743082c25184a5040a2e82574cae915a52e9e57486e1174e2db437c4aeb95d22bac56786e296b72d6c5964c6d98da2cb2638cb5b18e1326e6368c70993325344af4c97929e257264ac94d12b9324e4988940992324c449f4c8f91fe2a5a646c8d911dd322e46b88ee991323644764c8791ae23b2642c8af1189320e443889c9903222444e4c7f9112227a63ecadd10e12aee3f38aba98f71fa455d4c798f821f5263bc7c10fad2b863cc87aa976f2edc3c44adf976e1e1a569c6e115d52ba65748ad30d6d2ba635986cc95f726bc57d4af1935e26ca63acc750ee52a8e63a8770976f31d45db877495db2bb43ac4c7598ea2a8c5788ae915be2b843904c7595da1d72639caed0eb52bee4d88afa950f26945434b2d932a2cb2638c99316592f4e4c88bd298df263c5e94b5b92d62d6a636c96916b52ee64b38bb8975f25945dc4acb92c62b2a54bc90d152d2b364858acc969f24245a78baf12292d3e5a7892098d7237c634c8c918cf22d4632c8a518c7223c5e1c879157f2ec44314add90662b72572c83115c92b9e4178ae6976720ac5774bb195e62ec45d98829157e20e25d9cbb3108d2ec65d8885495771fe455d4af98fee2be257bc7f515ed2ed63f88af495e731845798bb50fde2f0c3ff4bb5976a2032630c7db18bf1f1c62ec7b318b71e7462cc78f18af1dec56dc76715c72a543a94aeb8dee2e9a54acb6d152a2bac57187190dea2b6a54aca950e892db636f8acf8d661b22568c64715a12eb63228ad095f72bec5d68acf13752eb65d689c295f7) (ReplayFast.packedGroup 6 0x1e6c57a4c5998b22bda54cc53b1bf12a2e13c8a8a981315dc1648c08992721d46c0887696d72dac649857d133e15544d04b6b96d615d2649c99f062626825e0c7bf178133066608c93153138860bc817514d9387e09b8c769c3b1e2c09c878c9a7f15d43d887bd1a7d386e2bf82f9042a2f9270cc57f043a385e1888e038afe380c6254e1581522fa26f6c955119e251c4728dec9c2702a40514e1185160a246cd4e0f9aca2522706c487091a29aa705c1a11b2a0612704cb6d17692f465e880310ae1305e1378c16987b29ac6b78c3c9a4f2a842b786db1a6a2b8a575caa115d6349a550c6af0d622a84045856e9bb71e943dc8dda9c0f335c2b84b5386222d4a702cd491105380e2ef8b8e9c030a1c63b4dff95fa05c45db4aeb95d62ba469a86dc9bfb0e142634dfb9b3609d46f34df98c0614da6fbcad508922d026facb430c0230d25edcb8b1616361c0188b4b17b536ee1338dba99bf095c26d8cde9727222c5c9888c9be72bdc3e687e09b57222c6d5888c9be3110c6094def941e29b26f6cd8f126d35365578d8e977f15c40c780c5177e27d45fe8a01141e2e046a68a6c9bd702ec1514b4f9b922d3c6708cf51a5a31a447c4af79b922bda635cdc918d52ed66e48bb495f3372457c4c7b9b9231ea55dcdc915752afe6e48abe978737245e14cdf99be29b26f4c19f02fd2a2617a8a889bcf09a4106826499df15bc01e8cee9bcb03140c78cf700aa05326f1cbc7118d33fe3e88bc1179233fa594c311061a2ca42ba4de185f60c3410e813705dd377e3bb84230ef1377644584a51119376e5b087cc9bb30bdc5444dd792aa255c5b889331945355e4a889530a6a355a6eaca7f14dd374e0c78a009ba305ac0b285889b9f03bc5ac4c458af20b4c01e8bea9b7315b46dc85eb188937362af857e9b970f8c1f48b549b931fb45a587ea98eb31d43b2876c99f3228c4508213096615ea6abc9511aae254a6d8cdb119f215e42a0857c94270534509814e996f2b540c58b41025e32da6e3c3851485371608d81170b112f861b78be093e315bc13b89f094eb2b5c58a8a749b8715541868c369b8323944738bc7118e3272595c4d3165536fe0a98a01141e2bf26decab715712e5e10984af0af528a65148b969b7709ac2c44db98ada0dd41e88b8a9b6f054c2d38154992704840948b12972f2ac45cb4ae78f8605d43e24c158af630542d38c189a8f06042d8818698ef15fc17d8d7c98f331e463b87c30f8a1ef43d885cb0f5d2a5e54b8d4699232a5c6484af795ee2b9a63acc750f09351e6a38c929b6b351c49e4add969e238447c4c6b95a233d46968ce118d52b965728cf515ba21ca6d9cae510dd3526572886c969f2d3c6a44acd91fa2b326cdc08d1b3536c616c85729b5f022c1ca856e9b5b022c1d2856e969706642b8819b08aa15b252dca5b08ea2d2c2fb8c3a95932b242be4cbb997615c25a2c5090afe143c5a24a2b945e28aa617c28d185d36ae2518b93094a337a6abc2bf1aad2e9e1388ba6997b12b465e4aed95da1de2577cc7315dd2ef65de85749b5312542498a6a9b4f0b1c16285889437286c2c44da591f62b326d1ccc70a122f926d0c0eb1b3f00ec6064d9d832606342c44d9b811e29a26ccc57f063e2e3a6cbca2b14d52c56144828b14d128ae5158a27084e2c526cac081010a29a25bacb751921364e1378588972b2dc42be4d839b062e542c44b83970615ca6c8c8e51b1f352447b8b4e97f727ac4f1857516f201845fd4d8d8eee04b43bc4d8b814e0f642b74d8997f615d26c3c56d161617ac5c54a05885a10ac5354cf393d627a437986f119e6029c2b68d350add27fe4ff8a049b0b2cbc5aa857c972b222c5ca888c9b07223444582070aed360644585d7111932866508ad09aff12cc107857a940b28140a74d7d8afe2f942ed8c4c9af715bc27d8bde961f15e423c8b0e980715c460185a117f934666a1808b1a3135e605283e70ad92b262a08ac89adb0e641b684291ad935de07280e714d128060a68a0102a535d62ba87af17921ee43e64d278ada1b1c6934ce7975e351c6734d7392b22eba6b8c11902012df65be857a96f3059c5bc4d6f896a12dc5354d6d896e0e0c5f04c2f843206d40ea8c2e97831f4c5e087af0f712a362bc8a8d0ba62d926b5cd0d19f629ba6b4c0811acd2d7e4a8895317362d7a6b3c0671821355e15882bd0afa29b42998d569acb351c49d4d63837629b26b0c5cf1835357e12385d30489357613d8578947f016c51f4d5b89c232fc6acca7904ae29b26abca7914dd355623b8c3c9aa721d444b8861159d2e361e88b8c9aa315bc55285f31775353e0a68a0d02a12e0e0208b830af135360de82a0956715c40628c8f8052039c5ed4d2795d22bac69386da983f15ec60f85d9187d337e53e8a6e979b2f3466f4c6d979a31b25bacb75191d2b465688b7515652b2e5e68aca969f2dd45a74c7399c231ca5daccf517692ec66708cf51a5a2ec44404ae799ea2b9a62ecce11a5a31743f14ae599ea2b9263eccf518f92a566968ce1152931d66708c7498c734b467a8ce118c6232a55fcce119ea34b455f4c6199c234b46304c5b99c234b462d4c679a5a33d46708c66978734b46708cf51786229a62fcd2d19c2317a6a5cd2d19c231743ee4adb99c234b456d4ae399c234b45714aeb99c234b45754ae999c2))) (q (q (ReplayFast.packedGroup 6 0x15f45e68a389663083c5984d1d8ade13e468e4d759aea3962668ccd10bc23aa2757c5e117c932ae2838caa9d5b2ba46324eab913238ba625c21d18953aa610a8b309a63038c6984c4b861a312a753c0e31d392ab60718aac976b2e7c4ac4e858f361e8c5798e84990b23544744ae58f36316c7048e251a9537fe6ff816f176d29d64f089dd14e92f765ee856e9bcb277c4eb8de498f731ec5724abb95762b9263ecc7b18f92bc655d8c7c950f2a1c5784e2b9c563212557ce2b118138be71588be98eb31d47174e2d8f0638b2711c3130afa155418a8574949b29342bd4dfb83ae37ea70dce1b0afd2996532857896d72dac2b74e519ca215fa720ce410ad932ae2548caa96a72d4c2bf4de1850a3782514ca251451296e52d857c9cfb12c473e4dd9859a3762550c36d15413a5e74b8e229b8337045574ad381ce2b4a5b6cb6d17692d3e5a789529d4b0bec5f24ce18afa0ffc6704c1180be30426a5cd4b17692bde15c82b714d9392e72589509bb714b44a94b7392a2254c298895316aa372c2968b729d2f3a5c6ed4c5d98ba2bda751c57507fe109c6234ea185f637d658a8be4948713dc6714a618af211e45304d1d8ade0e142be85531a3a2f8c5218cbf1bea30ec1fe847117193a7e1cc839d14d53a760c78137030d30ae1be8c2a99fb0bec67e4bd396c62bca5b6cc6116c22db2565cbaf15962f4a74dc60309d92a065688a8117213a665a58ccc9c63225c7184e979d221f3274ac6f301521bc2569c08515a5394e37880ab1ca52f865f08a6a958715542a88e9295272a4c5614e938afe08747014e9197921ec2747c5031bf12e7e4a8895316aa0afc15e8b9e94cb15f42378a65187530260158c089d1b15f4292846f187534f62bf813f063e380a51cca3b146a28e469e4e8b9b6a252270dcb151c353a2609f8b529aa70a9c2ef82a0943321842bb857910ee2f2c7224ddd911622346ee8a1898630d5c6a84d1f8a56347a524ca49186136067188d811aa5378618f8de09d0f21fc73d4e859c462d843e64e838afe0a1470f4a5f91b6237412a82590b11387e70f857e94cb299452f4e7f826e0a3c1468e7e95f31f9457c4c29864204dc6a34dd9863209ac6ec4b81850a2e046144e818f0238b273fcd9b030139f61b88d289cf722547184ac5958a32fa73bc7cd1ced39e609d813d14d133160648cc49a5310a46944ac388522b0a603c1fb180d39de43f87e115ee21a273ac5f90a6d2f3e0678bce9c97392c4a94e7387fa149c1fc8e71887a304a5eccbd91acd39be0a785bb02a139b65b187a49cd72d8c57a4cdf91b623746828cde9cd30ff429a8b5c97bb0dec5ee4b2d959e36ac5964e6790d621fa66fc4e119bd399643f88cf1cc7225471888ba95472a8c7184c038ae2063c0718c029cc315e40e181fb1639397e7108a7f1ad539765598b149c471e947114ab38ae2063c5594e5b94fe2e92647cc8f0ae1388e3d78d750f72388a72cc7e115ed395e5b187a50f7130460288c109cab1b142b6856f0db634d46304e53815a16225f7cbef0aed309e0e28c269ca30c241798b8e9bb3065c6ec4bef97e216845f74e4f85f603141648b1505453936663850317870b245e14b6b8106019c5f34ce5992a35946728b6a955b063c09b8aac9c970af415f8a6c9a0315fc58a8c769b8322f44678dc11a022392724c54b0a92162a723cbcb10bd39165678b2c94bb298c52e8b4294c32e145304e43970630325bdca0316f52a0e5418d9c9c830d441e98c549a2311ac6884e3986de2ac257fcaff1c7138fe0ce818d030d2f362fb8bcc9c7b122c71dc4fb09d938e65e68a4e949329245854ce199c215f271bc4f118612ab60d28aac96932c1c1ba8b7e995711a46554bd396b62f4c5a44e359a0a29b4719c8db04ae2372551c8770af221ac43f8aa2979b28d451c8c68949f34745274d5991b623746828d5916dd2bfe5198a3718d12ce61b78b3894bf297c57f4bdd947228dc5c68bdd0bda3472710c7c31c421f12634c57d197e30ec5ae846f07fa29ba670c553159134b61fe8b5c99a315fc10a8cd099eb29ec5374e279c4e2c2a568c8db04aa23725a7c52d0a62162a61bc57d186e29aa57fc57915fe17b46104aa188522ce250dc46916f928662518a6e9b9332846e48d0196ae22c25a4ca87169234025fbc44107b22fda6ebc57d1286251c6eb4c6f98de2d2270ec6031c39303e6078aab1432286a70ec4f1094e0e4c27c84ec99f333e470e8aa1169d31ae67c8aa11c3a31aa6e4ccf9154238746e48ad119ea34b46708c6911e534be70e8aa11a5d2dae5b58bcc965b33e45964bb19c3a2a846e48bb098bb2a8470e8c5c990b33e46424b5199f22d4254acaa11529318e67c8aa11c3a37246314c61954238746304c5b9542387462d4c6799f238745508dc918cd317e5508c5e9a972a8470e8d4a95b72a8470e8ada95c72a845714ae995422ba25b1ce1d16c5315e70e8aa118ad2b8670e8ae095bf387456f87990f592a1e5b58a8696932dac5a44e3199f222aa717ce1d0f2d38b670e87949c5733e44564c29818a0bec1554c3796ce0ffc61b4a618af213f41ac8c32949b29345838a6f14c230a2714c57d0aa6140c23c8c3a99bb10f466e4ad380522b4a713ca4b181d2f0e06282fb05452afe70e8cf915422afc5968c93178538965b087ae95032a042c44e238f9e) (ReplayFast.packedGroup 6 0x38042bf4ec9834a3b225ecc21f17b13486690856c93b7276c5c54a8984e22a224f3c1c313cd289e5138a249aab12a46aa4a7581d229d258dcc7916352e5e57c8aba96372c6c55d4a29891e28a2619cae918e528a61ac8a289a9715d43d88b6113f93ade2ba87af179227f2615c43f18552c860c78b2098b7316c75b8d4a97e736c45f94a47948e30ca6c0cd070ae53a1e7438d811cf52f9e082810317cd35fe6bf8b970afd36b66d6839f02fd2b3e2bf821d1b3138c673d8e3119262b3a770c1ad15152eee7048ed71bbe397a520c56d1a4229045dd4dab94d200a46cf4b8b93be06dc7274b998a062e6276fc573034a3b7c5a04dfd8aa637f25b4c57b00aa2da2525c1d901da292a5ecc9df13ba2f62690cd21171535e637986f119e635e46d54c21947e014c5854bfd888a05b42ba4ab58ae214ec55a4e4790ee15e463f8c831c8e3522507c1bd14d92c660718b18963734fc57c4de99a8637a265fccbf0af928362b880bf141a054a76ccb131db229b2640cccb0f5d2a2e16b8a8a9dbf15cc76f8d949513065418d82cd151132e62bd821b1971313617d8285189931fe63f8c811926220a706c57909f611d47068c3298cb2bac6324edd81a63b726e8c76d1d013b062b684f107323b02603c57f042a36624f3c9ed13ce301a52ac13f1a6129465288a5516b938de71b856c944328846e88b1a9bdf15fc1868285166d27f63de87d097533a5472f4cf59bbe33d26b0c57b041e0bfc6b04d5d8a82357455b4cbf997e2d0a73ac541091639d2603cb130376301a59cc4b116712fd62928527149d27ce2ba80d313e62fd45d489fd1bdd28365068a0f17f93b7676e8572948f291c6104edf807a15cc0688edd85a62ae2616c11d083e15c2601c9ed13d215c405f8cad180530ae1ba8c2a95b3300c08c85709b7b36c46de4e2792a2355c1498a0097a30a6414e814c9dab15e40eb8ed49cbb15c416485df1bca3972658c05915f932ee2b882c90ae232ec6588b130056333270ac56f00663852586c2f91619292e16182d105812fc65f88a4b17a12c165828e2697a315dc5558bd115b230b251ec1bf147930ae1e884cf18552f6e5ed85769ae300ac6b84edb9b6215045464c098aee06fc6044a61962a29a45808c27836e309a586c30d161939c61fa8e7096470dfc26784c6953715cc54d85a3164537e65588b671bf133d66848cf51a1d2d0e5a1857c9d1b15f42a08e8c9bdf37bc0668a6c93e315bc03389f097bf0454060810096b3350c5ac4ec98ade2b540cf8ec917bd2c3e0eb8b0e983715ec1068c1a9b1f363c5ab88e4995712246554eaf8afe3abc5c74e978afe0a1c18e8e1e9653388c1868b2916b9285e6e58b4e942b285450b82a09a4b2e0c6928c32960b2c145b1cbd10aed373e2b684f106de3b3a752cea50afd33ee5b08cfb0ae933ae6758dce9d233a445b14e279c4e15b256dcadb1d2d389656d8e249d433a842bf4a25944a298260dcc1b0af52ade2a08ab694eb276453a4ebb9d7615e2668ccd10afd28e651c857e96632cc42bf4c4b989615fa76cc0591ac13b5e4f389e31a1d381e4f689e91a1d373e6e7819f0a6e158429d8e06955303141648aa896ef2ddc2b64ed595fa2c726f7ca9b13e637ba58ec579163a168c5f64c3f9696112c0c24d2b993a358a622c373160929862bc854114c127ce54d89f31571306e02c8251183531762bc82d3007a31746224d3d8afe087469e4e6f95fa37fc02c8e6e971304bc0c78b8898ab31545828c2d147e34ac61f4caf825e03a405e8cae9a9f04dc17f8d4e9da70c842af8be4981315dc1008c089a1b31846868e0898b32af423c82449c4b3a5c72c4d6391ce363a5d5cca90af62c4c6b08c191756358a55bc5791b622adc5f58c5d8baa2fca763c1b5162e309a67fc0e30ae5367e5348b171a86367a6b0c57b1ac2307269fc7a31a7e1efc67f4aa58ada0ddc2788b0a953315e427b848b08f230ca548ca9115313a5e5758c730eda3a043d28c571d2e2d8a562c56f197e2b141ab8aa495032a0446d4e9198b63a426a5c7b11a952d3e5a789509a5709b46954d0f8eee1de42b98d0f1d8d3a162af857e96c72bac639876d1d0231945b18e850f36316c62e8e2518b12c6e1808b1a9da3286464e4ecf971a361a766cb51190d36260988d889d830dbc6c34b7996f23b026ffc1fb040237fa765cd091bbe29ba6ffcec51bfd2f1601e8bc49aab14146aa4ec9870a15d2763c12314d929d605b80c914e93b160bb817314d93b0e1598c049d83032c0b14ebf975a3a025bbccc916ee0dd46c34b07870a2c1c2388553098d2a3e5478a6a958b14842918ac495170c2c5454ebd970600f45ef4ba98aea0c3c0698ba897eb15d41878bf49bb7376c4a84ebb806a08045464e5384ea099257bc6f30de202a46798af71ca52d0e61d85f716852f362be850317992d365a685749d7322647154e558d8a15b42b786db1caa34d475b4bdd9b5e2f7275bce0917922b926e4cc631b9131865728c611792382275ac11517412a0646e825915013ace5188b6e9d0f15e443b8bcb1d0d39964348e649c7713c471d4e539ca61bca748cc591d223172566c8e5159937066e08acc9a1b34345d24eb19b66220a6b3cb011acd3aa61118d689c770e4c71d4a39826e2cc25e7c575062205045e74afb9a2229ba6aac4691aa92a1e5438afa979b)) (q (ReplayFast.packedGroup 6 0x2da25afc95116be0a4c5094bb3928624cc5d98ded128615f449986c50ada2ecc73d88bb119e364449b89471a262ee44aa8ca312a6328429a8533174a32726f6ce7b12a237b25d4ce5f116222ec46786dd0ade15ec499879b1c8a32746e08ba91c1e24dc64c8bae98d72c1c5c64a5f83262eda55fcd851c4e2d2c7204c6f8d8a15b42b786db18dd2aa6554857097171b145c5856c974b2e9455f4acb96ae2b2c2bd4de18f362e7c5aa8ed71bc13b8e3cd8d051c662b2c7714d73926615ec4588eff1176322c4678b75143a36947408e0f1b22326446d88dd1a0a326c2708d73150d34363cd86c518ca39ac686856c95ef2ccc5a98d7f1c7615ea565cddd15ce35625a4cb4914dd3c1678288ba975f2ebc6898947159625544a88b9b15ee297c6354ba98dba2ea42b74c8f991e33dc5df4c618dba15bc362856d19da31e446788bb1d0e318462d4ba995ba319c74a8cde9a1b343451a8ba898df34d455f4de19cd633ec7044cb5927232d26ebcd9516812d6e4308abe975f24e465a8d13175e2b2c5ad8dd7150e37846374f09974a2bd25cacb2f17293c1e046808f1c352aa672e8aa8965b36446b18d05165a32725b4c57b042e2da2777ce951c412ea63cd8e091752316a6baceff1d5635d45c98eee9e0b3a1c2bb4efb8abe15fa687c7770ef2363468781271df53c0e2538f029d870b8416f8c529b9725846e54a4f89f60e4c5274caf962a32ba540ce3515020b140ff8ec29b8f13e46e34bb5926622ec4678acd1d02383c56e8c99193a326c7228a871c12359c7358baf1dae2ed2583c4f9094e2c1a620c45718813c0e2a98b229bdb256445d8ded1771375611c8ac584762c7268ac5230a4234545624dd19ba22baa68ac37b1a292a3e4b08bae9d8704847614df585f237d2589c2f905123b4a638c45708b6162a5dccbb918e133ce7358cf31d2131c66388b129a47348c5474ddf81d22982673ceb110d2324c43f8b751cf632546528ce6964711e427b8b229df7097412f85889d0324cc7404dd1975a37426b9cd671aae35ca589cd67150d30ce5748bad18653a0649b8e8099cb321c6768b7519c9372e64d89591b962a1a673cc9b1b4a339c5434dcb975e359a673cce71acd3a064998e811a262ebc6b38a8716b6359664c8d65165e250a64bc9371d0133e64308d4898cf319c4738cf895bb239456e4ca39946255a6dacdb5192d32d66da894a9acb359464b4e819aca252a50ec8d511d5322e4698c8a98f3234c4754adf95be31e2637c98b18dd326e4c68c9a98e326346384d67931a31ba76ec2d31db9275e4eb8d66943f287c50e4a2f8abe15fa51eca3d0af5313e1078c4e989331242bf4a2d945a28ba62bcaef18ad37c61fb8df09a5f34bc577caeb15dd291e5238a6514dd28ce7808a32986730cc74049f396a2322254cca990af13b762ba8edd13e600ec65a4a17942e0f946e54c5f84de3062563c067158d2f5e2b78063014e2f5a519ca33173d3afe639876d1d7e317c5898efa9be30ff46f84d099a12377c6ea4c7f99522fe2652c8c71949379e13a81d71bcd2d361db8b4c994b329463f88d29927231c6458c8711a62d5c4588ee698ff31fc6498aae98c31bcc3788e9507da337a6bccd7918c1357e03282511abd3a1e435887f1d0d37763e28bfd0f852e4e4f689eb172528ce5188a331bb93c064f189e517253bfe4308ee69d7f3afc5754dd59baa343a77ece7d197a29aa672cda5131a3392521ca430af12b2658987b89c5315f42a08e289a2b34545f14ead8ae21d3c6848eac999b2d8c6664c0b97062a746054a539c6222ea61dc57d08f2150461d8a5315912c4e5778bad1cd930262bd85771832302458949df841e278414489de9df71ee477b4be99cf62aba773c8691dcd2f4e7368bd298930c341428c489b1715bc0318d8b17d13b9e7068ee69df329d45304d898aea01a41888d889bd70a2c6f54c198af606fc17c8c1898bb15e40e4827b18b9372e6e58d8507d62d3a77bcb611be52f1e3cd8a24991b21ac43b8aa310fe22ec55788d5191a324447488eb178e231c4674a998a822a62679ccf31a1d313e18482f1189d3bd675b879b1a7d28864348a209de70c7c7724ef190d62eca777cd0f1cd93bb656a845902fd3bae654826909d930460408135182137766ee8577179615e25c9cb930aed3ba675c8c931c553ab67568e6a9dcf3aac7178c93992621fa555c577176e2aaa69ec57f062234f2716ccc7050a3382575caeb1c5a1d946324ee5811206940bf4ee39c12343c7354a2597a637cc72c8b6115292e263a78b890f5d2e2e2b786db1a6a317a748ce6b175a2bd2763c1c516392f165e28ebc958f00f45634a958f5e39aa6f8c527083637c258dc2a90ba20a92574cae91c5a1d947564d8195de39b46c0874e95c32b8458d4b9795be2bcc63c8eb7172d30ce6198a949c5f226c7174aaf91362aba715c89b1c5531fe44c8aae9b6736cc63f4e0d9b6622126a4cd4918fd28866a488849cb31f3c72c4c7598ea1e9a579cc750f512b7e63a8ade9a5f34bc5794af59a5e2bd2577cd2f0f492bae5758aee98e72bac6394ae995d22bba50eca1d14413b6676c857a93e727cc2b94a2f945e38324efc9df1d8d349601d8d2494c32c5c5304dcf8742373a56dcadb1d213a3e2a08e8e989b31342bf4e699cd215f2613c1d5184d2c361078b0c9c03) (q (ReplayFast.packedGroup 6 0x31cc3cd8ded0fb215cc2af856f10c22bc463a857f155a1d3c5758d3f15f2352418f8ef301d603a45848ea105f636640448c53032606340d286dd0ada13c474b89610aee24cc6518d3d04ee2f646eb8e510616019c4f88b6b10ea1ebc51f88b11b062f9c5c18ae914922d443bb8a990eca3bfc6498d0d118e31846488e871751305669e85749c872d8c7214b698afe0c7c17d857b16d206fc1348215180e3c1c70d8c1503be08e41324e5b8ac2396c2b985751bbe15b42af848b0afe0c842bf82fb15ee2aa42b74e5b8ac21f642b68e5b0726377c27d8d3511e2250c2be855f0afe0bec2b989330d8a31cc3cd8ded18ea0c846ee84f11b723a5c70f8961198e0a2c55f82891c3a28a42a0855b0aae38f42598a9f171e0ffc5948e231b86345c765886115e227f436d8c330eca1e8c69f8b8b15f228946a488691c1a3ba468f8d510932126c446887519cd37762af857f064215cc6ee86db0afa377c2b985770abe15ec2a08ba7037e1f6472d857f0ada3a5c70f8b3112c2331c7118ae3018a0b247538d5315aa39a45ce8a4e95c7377c2bb855f0afe396c27d856d072615ec5148b3115c615ec107848b037e08f47168c151ade3baa571c8c710c224cc478857b16ae22cc3628c730f3631d42b9856d1a6a30cc69f8af915c234bc6d98b51190e2dd43a78ae30aee157c2bf8b31061606fc17d8c63041e39446c68ddf09162bdc3d789430afa21a47738ced19ca36947258d571c1e29e47808cfb193237843b28bb29a3f347c5c649fd9b7215b40d28d95168230fc6a18e411ad229bc6108d1f8a5e347a72dc5610ade157c2bf85731cb61ebc1908aa98afe0bec70f8b3305160a241118aa89cb7157c2bf83211cb615cc4fe86c518e61e6c6f687d915f231ec2b781a51bbe157c2bf85771d4e1d3c5748db30ada13c42b781a50afa122c47889430afe3a5c6eb8d131c3e25844588875198e0a2c1448b511b2a314c5a08c3f031a064c0758d431602380c6b48e511c460c2c51f8d8310c221a443f8e7b1ae6231c2538b23148630ec5264e5b8abe15cc2b78ddd8af615fc1908dd7834a15fc70f8ba30516375a5c2c6c50db62e2c7484b1995d630cc3a78b190db5338661d8ce1170a291a68fcd1f17193b167808ec51b053c261ff8d1a96d315ec0df8b6899e71e6c2ba87b116c233ca756c74f0d8a15b47568f0899e733cc7044bdd81c63a9c5908ad517b930c61e98c309ddf39a453749fd8dba15bc3628c730f3631d42b68d3f13fa3bbc6198ddd1cb5377e6ef855f0afe0c847414a5f831a297a6efcddf0abe15fa697c79b0e9e2bac3d185711a5e2b8c69d4ba783262e9a725c57b037e392c02c8c1f04de2d7a6c6c57b0eee1de46c68d0f024e364c60c4ddf8ac204dc2b985790aee0c8417d8ddf018a063c07182c91d3a2c840a68d7113f2393c01d81db005204046df81091519377e2bc85771bbe075c2b983210ab6155c2b68bb907262f2c43b86c518e61e6c63a87d90e9e2bac5708c831a7e2be43d185711496258409b89df0abe0bec69a89430afa24cc69e8e1f043a09d456785750f5e0a241458e5106161ee46fd8d9b1162314c7298b511696064c0c68dbb1c822edc5428d8d059e2fb475d8b6514222a0472f803d118e37cc36d8d270eca3ac477f8c5b19da2a8c64688611769377e2bc8577179621dc3628c730f3631d43ec874f15d62b846418d3f15f21e8c2b885731496258409b89df0abe0c8417d856d177234d44a1857d126623c470e8e1f0512377c4588b5110c238147558abf15961ee469787af0db62ccc657822316b12afe2b6839309e236e455f4acb918e339c6728acb1be534ee6f98d3b1d29377e190855f13be15b45dc85730af215dc70e8e1f05160a244788571072613c46dc855b179621dc3628c730f3631d43ec874f15d62b846418d3f15f21e8c5258961026e0bec69a89430afa24cc1078a3916a6377c728830b0f5e1b6c3dc8af51cb23ac475c886119ce2e6c5a78a831c4d2aa66ca8de893bf15dc2bd81bf1166157c2b9857906420bec5e5856d177234d443b86c518e61e6c63a89df041e318c2b083930c062ccc3ec87af149604dc5548a391c3e25841458dfb11e22fac4638ddf0db630cc3d18d3f15c22be46418b5114621d945c54ddf834a2e8c6ca8ddf168128c6499857b16ae321c5ba87b91166250c2be8e951dfe33b46728da51aae3a045188d4d1bc22a8a74ac79b144a37cc67d8d0897d7388c17d857b041e2ccc2ba8579142213e4120823d1ac2306402a8eeb14c22c5c25a84b7098a29c401d8c371b622faa710c9f91a01318e2bd820f00b2094460e4eef98e61e6c63a8d3f13fa3bbc6194c6798ce318c4588b5715b92ee62b08bb8994715fc18f8ca2977315e42bb855f0afe15cc1908d1295d31e6c36e8ae90f461ee42b786c5177237cc72c8a7f1c423a5457a4caf810a32ba651c57f0ade069409b8ac71a0202140758b409633063c58c4a4b863a292a657c081195e36525dccae90f461b142b687b91be639646ee8f089a2715fc09b856f034a2b1c6ef8b1b9a0202145a04a11848608fc5c74dd78512350c6eb4e4f831e031417d8137162a393c5008a0f941e030c5088b1a9bbf03ac6ef4ac78ade06940408ac694970a1c5254b4f8ada2d54720844d08a62d3a6f6cc7515bd284e0548ac099a304dc6684b6984d2) (ReplayFast.packedGroup 6 0x156c2bb82c911e2380c186894318f22f2c753818f018a06946a08bdb1caa11441e98b731c1a2f947558933189531e62af857f0af62d342598e030eca1b143a88c651ba231cc57985730ae2341c7368adf0fb22be463d8eb31c2e15d45e487af1cae37cc6d980e318f239540d28ea6965f15c42bb82c9165e00ac08c8c5097cb15fc701830d1286388c2b88577059232dc2b68be517b62ffc1e983d1165e2e5443b854118d12f9614e829f17c931e62b6857b1c3a15fc1868e23196e231c47888b10aee15e443a8eff1e0a15042458b51119e299450e8da5152e31e42bf830d1286388c2b683930ae213c41bb85771a5a39845c68b951d6a2a3a63cc86118f1385e2bf812f1c2d2d36759856d0af60e4c2af857f0ae613c41bb8e9b0ae215dc16480e3196e3a9c0c780c515aa067c6a08bdb085e10c45a64de39912378c7154eb38ae615c42af80e30afe08747084c7991623c144678c791b4a3acc64b4e118afe0c7c09b8ea51c222c826c5c7d90d8a1d946e885730ae2341c3a88c651cae37cc4308ef09cc315dc1648b2f13ca356270accb7145615b42788e9f1966365a57dccb7145636a42b684f1089e0ddc2758cb314922bec6cb4cef8af215bc2bb856d034a00f46778e151cc2362c0428ef914d92cb62b78ac713d528de0a2814714c13ace7598a3716593c1643a8f04992f24cc64b4b2f8ada337c71a83d301822f6a759c8b10af636447598b2d90ea2cb42bc4a8f8ada13c45528d21169633326b2c1391585325e64b8d6519362a1c6b38c8b151e2cbc4a18d029c772a7c71d4b819b22294c4674c5b8ada113c72049f59cc627d46428c5a978f21845e34dcb952e372a564cc33159132de2af8cb693eb2d5c4f94c4985f63122506c57105920bec0628a0d13ea28045c08a6c98b72dd462d4c4b96ea2ec262dcc9518b539de7028eab19da324464a8c9b150e359c6458e0f159a233c2b08e630fb239da65bc57d196e3a0a6e5cc991b952e567068eab19da369454b8e671cc6233c6c88e8b1932326c5438d67172a322a65bc321196d39fe18f80e3026e063c73f8c4a976332546768c5b993636945438e0f1916359a56dcadb18b621ac5d84a35946a28ec5834dd198e637442b94a8f92b62a3a645c959151d38364358e0c9937258464d4c6d92c231b275cceb9191538ae7158c8a96a32d446454c879d72321a5e0ce2b190d32267158c8895df2bbc5e04e6d9cda2f02718ce31155d2f1e71888bc9cf739ec45e4d859b0a15c25facbf50add345668a856e98d70f4c6354edd9dba15ca6c0cd81178d37d66fa857e949f293c2b74b85970a15ca783c5b51e0d371e6e3856e9d233a442b949dd93ba275a511ca23143d313e627857e9b0330cc6c04b7b863e334267ccc7b19f1330e57c8ae119f12f866ff8e6f017e054a6a2ca191b1d32ce659856c96932d242bd4a1b8af615342568a1a96072c0c6a28be0970306f45c04cf38d8a1d3c63287b10f3633ca65bc55f0afd2c9e2b980e3031e15bc27e8b27196e30c274cc79b0ae61b1463987651ba21e8c36d8b8b178d32ce1a78cce986730cc2b94a138ade00cc5094d1b87fa154c29385410a06346a595c45708b62caa66dc37b19b52b5e107814715ae2c540e28cb29d8b231c5ab8cec9a5f1d942b9856d0ade34d45c24bc7978e341c6974cb79b5e32da5c9cb931d892c2e2b6837307ce2c2a5cfcd95014536162b68d2116c636145cf837302323a645854c2595de1ee2618cc310add336e1b983d119b52a9e2bd8aa718492eee6ca89eb834a350c0bf4eb799963ada612ce491849363e64f8d8e990b2d5c6424d2d8afa149c6964e8d8ade3a345274cd58ade13e466a49e393c627aa57ac79b0e9e1ebc57a85750ae22eec5724b259b2a2c925fac5210a4631c45fa4d479696112c6a349eb8aea27ac66185c116f5396e72d85731bbe15dc2af857f0ac215c44ed82c9018a0bec09b8ab31806063c0718ad91c9e280467e8c8f141e27e44fb8a6d13f615f46638ec3031206f450a8541033e354c62c8575057a2d0a507c0c505f628045078bc29cb7157c2bf81370abe15fc17d8e5b050a0c846be4ead844a089c6a18ef299e738246798a7f1d59396e2b0855f1cb630542b98ddf0abe15f472d857716d23a5c4b0857f063e1f642a082fb12661b14639879b18ea15b424584f109d6139427385570ab62ab469a8a291b7234f410e8acf1c3e39441858ac30f5e368c14582891b36314c58c8b4b031e06340c98d3f15c239043a78d8315f2324c61d838519e1324e4638c931c8215fc18f8e1f05120a2c2b684f11b7228a4245857d1d2e15046eb8dfb14ca29bc1fe8a511b862d7423a8d1f0a5e295c7608d511b0e31046fc84990972308c6744c939162324c18f8d9b18a62d2c10e856d09e215f40d28ef304ee350c5398bd900ce30841ec83bf07720eec0518ebd145a299453589fd1651324e36d8af51a5e36cc5a88c931b3615b45398b3906de0e045348d431a7237dc71b8e431af5324e4308c9310d23834652818d169615f4185821d09160c7c2a081d71ca6297c1338da7186e15f45c38d11194e296c68f8bf0986f30dc535846f09362ca468f8d50994b21d4532887f1ad639ec7048ca51176391464888cf1b821d947408ecb18cd2ab62af857f0ae615dc72d857d16d20c7c4a1856d0ade06940448c3f0d8a))))) (q (q (q (ReplayFast.packedGroup 6 0x2c32739c53b0ada113c2b7839313b232dc2a084fb18623a3c5e68413082239cc5378b8d18892cde694820f0abe2cdc6638cd2966f34a44ec85790ade15b465b8573166e157c6f782f91d1239342b8844f041e21d447886c518e61b6c69a8c3315e62b7c75b87d915f233e43d7874f167e388c63f830906162f246128df31d62122c2a0855b0aee29943b285571c6239543bb877915da3b2c2128a7b19b62e9c5ea8d8c967f28e46944e31926634a46f7894316ae231c65b8e6717822dd44308e3098ff15b42b7839309f630c465b85410a0631a463f8cdc9c9b34a465b8577037e393459f8aa10aee0b24694856f0ada32dc4ec85730abe37bc0df83930af213ec618848b0a8229940628bdd1dde354a59fcaa10ada32dc4ec85730ade34a42af83930af213ec61885410a063842550cd290abe388c51c4e1194722f741868c68966f15b42b7839313b215e427d848b196e15042b98d29166e34a42b9820f01c6157c7084b378ae2113c2af8a291bde2cdc27184e717f22a8459f8d96966f32dc2af8d291bde0be42bb81bf0ada28a4227848b0a82083c4ec855b0726388c2fb8ac3168a2cdc0a2814705122c546a18d390aae139c6cd8aa11b2e11d45c38b431a4a297468f8c0d16c6315259fcb6708ea2cfc5234cdd8ada15bc1c984fb186232dc2a0820f0aee140c5e68cdd1a5a31a45c68cdb06f635441298ea306b23bf460c4ce18af211e42a08a270aa62d9c6708578985715dc2b68c2b19b6094c60c4e3192662d5c4638e311d8a36947078c971932364464d88cf150e2f1c6b38e451466322a62dcbe911e2387445989f493b327642af857e93b3157c69485750622083c09f85631c053ace2b18a86962708645894a539de2294a694c5731a5215b47598cb713b215d42af8a2b0afe316c6d78e9f14ee158c09b8d1918a6052c4ee4c5b996e3acc4ec8575145615ec2af8c5b0ae634a42b684f10aee333c6598b63153e158c7728e9b1dea15fc5638c271b4205146ca8d9e9b4336844f54ef58af23bd427b88c69deb157c2bf81371d6615ec43087d90d8a31cc3b28dd115e6276477a8af910ea381465b85790a8215d4515856d09e232cc54f8ee51d362d1c478855706ee361c2278a490ab62dcc2b185731a52069462d8cef172e35242af857f116236845098bd702fe335c66f80ef01d203ac3a78ecd17322c046328933189235d45ba8bb0984f0a241108c269763250c5d84da1810a02046804ee58ac615ec65b8eb313b215d4515856d09e232cc54f8ccf16c6157c2bf8c5b0ae634a42bb8089043a31247728ac703ae368451b8a6113c22cb2772c5791dca231c2a98d6d1e062d9c61d8afa9dcb157c2bf81371d6615ec43087d90d8a31cc3b28dd115e6276477a8af910ea381465b85790a8222c45cb8d490ada13c41bb844f149215cc62d8d29034a361c0448a1319be3b342ba855f0afe28ac2b1821d1892250c13b8bd70aae156c5b98cef17921ebc36e8ee519ae03bc3a78b9918ca24cc6ba8ced1922325464d8a871ace322c7078acd119e3c143bb8d09020a2c2c5604f058d8a319443a8dd11cae37cc6858f0499df157c2bf8cef152636a24ecc9d91a522d642b949d98abe15fa5acc311027e157c2b18e0316b2088c4ec8d0099df125c2458cee96b30c4409f8e03044608846ca8b5899df15e413d8ac719dd316e7598d290ada15ec2788377196e0e4c62d8cb31b0e0f041dc83bf154e157c69e8575145639f454f83211c2a2d9c6d48e9b1a223b3c66e8b3d07fa35946214d3d827e0c4469e8e9b0966158c7014ecf8ada0e4c7674d299d6615bc5538d290af63acc2b6844f0ade0e4c2788bf906ee361c1ea83d71966316c2ab8cb70abe39242b7857b1d6615b4227839309e22fe458f855f118e1b1463987651ba22bcc56f87d910c22bc436d8d350e9e2bbc57c8d4906ee361c1ea8c5b196e2d5465985570ae622c42bb819f027e0c4469e88f10ac6180c2ad8e031afe088c1108e3d1a8615e443b8bcb1c0a3aac5a88ebf179239f470a8b67143634444998ecb14de347c62b83fd1ce230b420e8a9b1722034c73b4ebf8d8a31cc3b28dd115e62b7c57886db0ada15bc69a8aef15f23524702857717963aac5a883110ae61ec475f8d0b1cc6233c50e8da5152e328464e8e4516da278c6844e498aea28ac73e855b153e38545b38da91a2229bc68f83fd1ce21074724858b0ac62df42a78e8314b230e2553c55f0afd34a62b6857b06ee13c41c98d8707aa0f5c2ab8cb70abe129c70e8d291a7a15d42ad8c6b083a2a9a73bc9431ced32866b18db519362a1c6b38c8b1d1632d44a18ca11c663b7258fc55f0afe15b42bd84f11d66113c1bb856f163e10541c98d8719662fe462d8557196e180c2ad8d790ac615cc071819f1d3935e62ba8a2b1cfa2a7c70a8b671a2235e45374d298ada0ddc27883931b0e155c65b8e1d1a7a15d42ad8a3518d635e668f83fd1ce13ace2b18eb29e0b15e42bb86c51e0a35e47314ad3996e14342b683770aee29c45698a9f16ce34a42b74eb38abe3acc6638e1e9d67157c2bf85710ae6038c759856f034a3a72759c55f0afe04dc4588eb30ada15ec70e88c70eca1b143a88c651ba231cc57985730ae2341c7368adf0fb22be463d855f0afe2d342598e170aea2f243d78e571be636cc1bb84f101c60e4c5978ecd196e) (ReplayFast.packedGroup 6 0x35125b3c56d1ada15bc5b38cb69a0f32dc6f58efb1a52083c2b689d91ada32242b7855f1bde341c5b388769a0f1f644ec8bc91a521b1436d856d0ade34d4619855f1bd637bc3b28b8b0ac632dc77d820f0ae6341c6408df318e62bcc75b8af90aee35b46448a2b1b52155c6718dfd1c3a22cc77f82f91d122e5c6d988f11796250c7368933089e0e1427c855b0726218468589f512a2254c50b82bf181232a45fc8a4116a92d9e5148b670ada35b465b8a2b1b5215bc27c8efb0aa60e4c2bb854108f228a46188c3b168630f46b78a631dd630ac5374e6d8d8a1b6c2b6856f1a6a37ac4ec8c890ae61d945c58e6d18e630cc5798adf0fb22be463d8563199222cc2ab855f196e140c5b88efb1a520be42bb81bf1ada28ac6d484f907262f245ab820f1bde3a244a18bab19c61ebc43b8e471796309c6fe8ac911e237cc77f89f310c2342c7318c851b4a2a5c64a8c9b1d66359c6458e8b1b1e286451c8c63047a3b5c60e8e5500aa1d3c6bb82f91d1237bc2bb81bf0ade0e1427c8cb70aa615b41c98e1f18c63a7414a8ad51d92279c68e8bbd195a36c46054c819902395a644cc89126632dc6f58efb1a520be42b6856f1a6a1b6c3628c7318662bcc3a88aef15be1f6457c8c7b0ae227641c284f90ab60e4c5e48577041e157c2b186030aae37bc74489430f5e15cc3b280e31a0e389459a8db31c1a362c6718bcb1bfa316c4a889531bb6285c2988be318e213bc6c24ce38ade13e42b68d6d196e154c1c98579144e338c670847916ce299c66a8b2b19b536165208d8499131f642b6856f1a6a1b6c3628c7318662bcc3a88aef15f22b7c63d89d91bd6155c3b285710ae6341c7128db301c6158c2af8cb716e23bec69484f9072615dc5ab820f1bde2cd44a18e0d175615e443b8bcb1bfa399c4788e1d17d232244598e63190a369454b8c9519363acc6b38c8b1d1628646c74bab996e140c2a9856f0ada15046188e29175631a26fec31f1bcd2cd63a885710fb239543d78b3502ae3a72714ccb70a06154c2b7856d0a8211e46188e2918d237f42698bf49757130466d4deb9bd6157c2bf4deb8ac637aa76bc56d089e0e4c2bb8ed71c0e2eaa736cc7318662bcc7368bad15dd331e4f38a6c9bd734a4107855f1bd6331c6694deb9bd6388c2b6856f1a6a1b6c3628c7318662bcc739874f15de2b7c3ec8af918f627645e48d2905f2157c74487af184a37cc6d98577166e379c4788cb71c1e28ac5e58b57118e32cc4598ecd1cfa15b42b78d350db61b146398c3315e639cc3a78aef15be1f6457c8c7b13b22f2469482f90abe3a243d78c251be636cc5ab88c711663b346f583090616388c2bb8b371bce23c46f789431c1e113c0df8bcb041e31fc2b9876510ee2e545d38c631b1a395273ec93316ea39f4478856d0ade34d436d86c518e630cc5798aef15be2be463d82f91d121ebc6128df31b662d5c46388b31d9a24cc5ba8309061615dc0df820f0ae61d947558e55174e318c6c64eab8ada15bc5148eaa9cfb21dc77f8ec51b4a325c73e8d909bd734a42af8a3897572eac5fc8d089ce715b4707844f0aee2cdc6138d2905f206fc107856f0726276465b8a89059215cc071855f1d1239cc6f58b0d198e368c5a28c4f054604e40a38a371c460c2c07980f101ea2c5c6d58a71007605f45b38a9b16220e041b68a9d188e2c145fb8c0e961b39cc49985731a0e1b1436d856d0ade34d46198c7315e61d945c58e6d15be1f6457c8c7b13b22f2469482f90abe3a243d78e571be636cc2bb8b371bce23c40718b0d1c1e2f2c5ab88c71c2a388c5528577059206fc2b68cb70a82031474e8d5315aa39a45ce8a4e954b21dc7588c8716ea32cc4598eff1d8a369464b8e7d1b213856694855f147139f64678e6310c2342a659ccb7145615b4227839309e232cc73e8e15154a2a7c6d484ed1a220edc1de8b3b17193aae70688f116ae231c2b7856d091638ec4598eab1d8a369464b8d91119e398c4308ef09ce715cc2b789d91a520be42af8577166e038c58682c91512383c0df820f1ce628e466981371ca2063c0628b211c7e0c2c14a8bb71ae2279c6648ed917be00a46fa89f9197235840f08dd4999315b4227855707f614ec65b85030ab60e4c278854d1cfa38546dc8cc91a65383e2bb8b37184e34a417c81bf041e276465b857115120b242b980e31c1e331c28185091b462d146278deb028e28dc1858dab00522b4c0bd8c011976317c6e24e0f8ada15bc69a86db0d8a31cc6198af30ea22bbc56f87d915f231ec2b885731a0e1d947128db301c62cdc58689431a520be42bb8bcb16ae231c4ec8bc90abe3a246f387af11e239547068c871c1e1f6469489d9166e15bc2b88b0d128615cc3b2855f0ada34d436d86c518e630cc579875115de2be46838e2505f23a243d78e551c1a28e4184830b1c46231c2bb8bcb15be31ec6d98b57190e379c47880e3151232dc5b88cdd10ee399c5f48ec51b4a2a5c64a8c9b1d66359c6458e8b1b22233c50c8e7a9c1f24cc5ba8d8b17d23b146d28c971c1e364464c88cf1936398c73d8eb31166359c6458a190ada13c465b856f0ab60e4c27d8c310aae285c6c24cdd8ae215b42b78393196e15dc2a08d2d18fe33745e68b4b04de32a45c68dc5199a3482562c1d704ea2b1451e4de783ae379c046808f15ae386a586cd29026e)) (q (ReplayFast.packedGroup 6 0x15bc27c856d0726396c29d8ed1196e28a47478557081a35bc714820f1d5d373e09b8a271bda15bc18f855f1b9e15ec17f8cd1180e15dc2bd8269145e0bfc72d8cb70ae63b4460d823d048609046b08ed5147e150468d8bcd09c63b3a6e7ca2f1cb632dc2b98ed10aee31ac68d8e930af131ae2b7856d072613c46dc8cb71da228d45178e5b0ae613e418f813714de31ac6e78dc71c82354456a8b4b148a3a9c0c384e901de355455a8d22944f3a142b08321145e15b42b785771bda289c2b88a89026e13e41c982ff1da232dc72d85030abe3b24517856d0ade13e41c98ed1196e154c72d85030a8230c470885729d9315e47648577145e15c40c7813705fe30bc757821b1aee2832764c5731d4e069c7648ad51cde2e0c76d8d1c944f37342b085710af6157c513856d0ade387410e83210aee28bc6ec8ed1070a32dc72d8503026e39442b98e7f1d4e0e4c56a819d034e34745e28bb71db5289e190856d0ade38747688385196e154c5178e5b0a0615e42b98a270a8211e427e8cab17ba15742ac8459072228145818d151e112f765ee8e7f164e32fa6f6cdcd118e1b146398a2f0f3631d436d856d0ade34d46198d3f1da232dc72d85031bda15dc6a58bcb15662d5c17f820f1cba0e4c2b08765026e1f6457c8abb1d3236cc1908ee30abe3b4c7578b8f1c46321c4598ecd1d6623c45c68ab305fe083c6a581371da633fc2b94b8d95ea2e5443b854109f62f3457f8d2d037e0a5c5488b8d15aa318c0c38afd16962fc2759cd4b1566157c6fe8576990f28bc3cd86c51cb632dc72e856f1a962acc3b286db0ada34d42bb8ee3041e157c17f81371da631cc63a8c331a7e15843ec8af91d3237b455d8db30ae62d5c5e588c716e238ec43b8eb1190e3acc6a58ab30aee157c6fe4eb391e2342c5f48ec51b4a2a5c64a8c9b1d66359c6458e8b1b22233c73d8cff15ea286267fca2f1cb615dc67f8dd29a1721846854dd3831e0bfc06282c9052a374c6b88cc69abf1d3c1078af515ca0c446af8d089d4b21846854e5d956628bc2bb8137041e0bfc72e8ed2956715dc6a58bcb118e1b146398a2f0f3631d436d856d0ade34d46198d3f1da232dc72d8ded0af622c42af855b072613c45598db90ae61d9409b8b8b0ac21f6457c8abb1d3236cc75288f11c7621dc77f8b510642155c17d8c2718ee33f414a829b052e0a747708b9511b623746828ad11ab238d46ad825907fa37c41fb8ebb17220b3c16b841d1b3a304c5fe81529dc31d3c09b8c7705160bec3ec8ae515ea1ddc3bc8d0906222ccc77081271402281c1118b010326288c6f489ef155533f65178e5b026e31dc14e829705f6231c3628c730f3631d436d856d0ade34d46198d3f0fb22be46f68abb1b663bfc5a883931da215dc67f818f1a62374c67e8d710f5e28fc71a8a6d1d222f6c5ca8a7f1c120f4c6b54e3b826e0c8471d4ea5956615842af8d4b145e396c2b985770af604dc18f8e3b1d2704dc10e831f1ca2309c7498ea506160a2c14a82971b36394c629826714be36741678c05151a041c0828b409c7715b42b783931da213ec6188e3a956715845594dd3826e374a559c55f0ae215dc5178137031e0c842b98ab318a5352e46386c518e628bc3cd8c750db615b42b78d35186634fc7688cb71cb6140c2bb857910ea15046a5839309f615842af8a9118620c843ec81371d322be46618eb11c7615ec4598b5705fe083c6658a3917823abc3d78e23179a34b46978aff1ad62e847048eed172a3c1c4784e3b945e396c29d8cb71d1e10342b68ed10a06157c2458393145215042788e3b1b723a0c5618c689a9715842af8b209c43388c7084b218aee28bc19085710ae6038c5908ab3826e15c40c782c91566388467e4dcb9b4a3a2c6e54ab587e62ad25a9c56106423a9a768ced10abe15fa5e0c8c716ae2f045e58c869da33b4417f85750262157c1908b529da33b442af857e9da315842b985771da215c46a58ceb064215e42ba819f02620c445e78d89140609ec5fd8b2515fa07547634b2582622c947058d4302923aa2675ca2f1cb615d42b9819f026232dc28185410916157c1908a9119d639b40428d009a9721843628c73145e1e6c63a8d4b0fb22be42ba8b610f623b443a78aeb19b237cc51088b11dce396c65b85710eca31946f68c7d1a9215cc098856d0af613c45b885770ade1b6c69a83931b7233cc7788a531bc632f42bc887714322f2c64f8a1d1cca0c7c2af8e189ccb23c470e8da5118e399454b83111b6a278c6848dc9196a322c6368eb30abe359a70cc5750262386265ec56d145e396c29d8575026215cc65b85030a82122c65e855f1d1e0c845148ceb156210345398e3b04c2023c7504ed18aea15cc0cf83211d4d399643b88c710c215d45b087b11be639946b14ee38abe158c2bf83111471358e4638d911ac63b8c7684a2f8ac228ba736c147010205fa517ca2f026e39b46948ba30ae6157c1078b138ac62c4c6fa808513d52f0643a8bc110c2342a736ce6d126632dc6f58efb1a520be42b689d91ada32245158da90d8a31cc36d856f1a6a30cc5798adf17921f642bb8b57041e341c3a78aef15f231ec2af8def12861d942b185571d12338c3d78bcb1bfa30944788e1d1be622cc4308db31dce27cc5ba8b6710ee342c4fa8e6312a2254c6428533057a369467a8c971caa) (ReplayFast.packedGroup 6 0x2d5c5708db31c7622cc76683930a062dc42bb854109f62f346968eff15222bfc6188d6b14de3b1456a8eed14f6061c131819311e236346e5886115b62e025cac57910ee2f2c0eb88f1172938ee741820f16ae28bc17f86c50ada15bc69a86db186631cc3cd8c7518ee396c7108571196e15843ec8ae10ae61d3c6938d811a7e2be46d981370eca157c463839316e215dc2788e3b1b7215e443b8d5f1796075c7588ea511e22f045f485631d8a3abc4a18dcb1b22233c50c8e7a9d071b142b6856f1a6a1b6c6198c73145e1e6c63a8c771c4215c42b087d915c215cc3a78d271b0234fc57c8db3026e1d942af88c70aee15ec4588e3b0af221dc5e581d703b63ac477f88f11d72158c74189431c2e340468582231cc6233c50e8da49c2f231c2af8e210ae215ec71d88770aee15e45e58c7703ae23c4517856d1da204dc72d8cb70ae615bc69a86c50ac21f6436d874f1a4e3604639879b18ea30cc69f8af91d622b846d988b11dfe3ae428185631d06250c2ea81db0eca34041118e171c062bd47118b9511b623746828d591c6a08ec11c8d5b07fa00d45f98c349c4328bc2bb8c771c4215e40ed81d51cf215cc590820f05fe396c0718ed31ba637945304e218ac22c842b68ed10ade0e4c27d8c31196e15042b98a2f0abe396c28181370ac638845984b218ac228bc2bb8c77164215e40ed81d51cf2075c4788bcb10ee15b42bd88b10abe231c3628c730f3631d42b78d350db630cc69f8cb71cb62dc43ec818f15c22be464185730ac634c43d787651d322e2c77f8d0b16a2398c4678a1d1d06250c6b18dca964315842bd8e3b0abe2c8263bcc770abe15fa63bc56118ed29865308b15198931de63b8a95162615ca601ca2f1cb632dc2af8563034a04dc28185790a822a447368b41010a3402589c137041e2e8c2af8b12952b28bc54a8c770aee15cc60181370abe2de45728563145215e41078b311ca20904121830b163a297c0618ba71bfe36da572c8b30fb21b146398a2f0f3631d436d856d0ade34d46198d3f15f2396c2bb8e990eca2b947068ae11b6604dc17f88c717822d5c1078de7041e2d5c2bb87d90d8a31cc517879b18ea1b6c2b6856f1a6a30cc69f8af91cb632dc74c876515ca38345708db31782231c459813705fe29f47688503017e063c5448db702de158c2af8b311d4e3abc711830b15aa250c5c98e8d0af221dc5f08b95158a23c26f3c74f0ac6157c5988e5119963abc18587af1286379c3ec86c518e628bc3cd8c750db615b42b78d35186634fc57c8e5b196e15dc6018e990eca2b947068e0715ce2b6c7178ec512862cc47118b5715c236cc5e088c714fa3b442818b710a823a345488ad51dda38fc0c381931b0621847318c6f119e327456e8f0711e2372a6f3c57910ee2f2c5ca8de711e12de62bb8a950ae6300c2b78c7714fa15b45bc8c6b145e15dc54a813718ee27b44f480bf195a038c0c78a891a9e36dc115822914162a6c0d38dff17dd31ae3a78c6b0aee2de45e587d90d8a31cc517879b18ea1b6c2b6856f1a6a30cc69f8af91cb632dc74c876515ca38345708db3026e0bfc5738e0716e2231c5e08b57041e38ec43b8e6717d23b142b1855f1dc63abc3d7894316b639ec4678dfd11e236446e54c778ac22a542bd8c770ae615dc6018dd11cb215e42af81370ada3bcc70e8ac70ac629d46138bba9ba31f643628c73145e1e6c63a8e5b196e15dc54a857318061d946e88d3f15f22b842bd8c77034a22c45738e0716e2231c72c89e50af221dc7238c5d0f5e2f2c4a18cd91be63bfc5a8855f1de623c42b18ea70e9e31947358e091cce398c4678a1d1ac6372a779c03d145e15dc54a8c03034a04dc65b8e5b0a060c7c77980891d5a2a2c5488c531ca2297c76d4c778ac231da6d2cda5152e325263bc5730ade15ec54a8a7d0aee15b46018c6b0d8a1b6c2b6856f1a6a30cc6398a2f0f3631d43ec8ae11a7e2be472d85730aee2a546018e991b661d941c9857b09e236e409b8b79179622c45738a7d118e38ec43b8eff16a2158c2af8c770abe28bc2b98577152a300c2bd8e3b1cb63a4c5bc4c7791e23a0c4a180c318ee2dbc72d813718ee0a5c14d82950aee309c3ec856d0ade34d436d879b0d8a38247708b85031e29543d74b6f972a236c46e8b6f09b639047678b4b147e2f42635cc6b1c392de62bb85790ae638ec60149e593da27940988b7895cb15b42b78d350db62b9c703879b0d8a38245728b8917092de60d5831100d22de264accb7145e396c5b88c9519362b9c703879b0d8a2a1c17d8d671666322c3d78e8b16b634aa74dc4f1094e3a6a73aca2f196e396c281853b0af239d42b981a50a822a442b18e6d026e157c58d4e858abe30a42bf4a958ac228bc72d8cb7152a3a142b981a51b9a04dc2818e590af20c842af8ef71d0a09ec5178e5b196e15cc01e8577034a373409b8ab71db6071457e806305f6387c14e828b13fe2e7a77bca911cda2c6a5e9cbd31ded39665178e5b196e15cc0d28dcd026e140c2a0855f06422a447368b1a952b3a142b085710ae63734071818f18513bde77b8a951cb1313609b832114513a16742855f0afd3a167428943061a157c09b832118993a167428561064237b45138dcf0abe15b42b78e1d0af615cc09b8577145215e42bd8a39047a090c1208d6119622c72514ca2f05fe))) (q (q (ReplayFast.packedGroup 4 0x2f2c362874f15d631cc3cd8c750fb22b8469f8af91c8e21dc3b28c651162231c5b88b2d1c0e2b9c4f28bd30f5e3ac477f8e6b1d7238247338e63119e28746b18dca965b38742bd8c310ae2157c2b1857718ee158472c85790ae6076c0d281370ada13c45968a2f1cb632dc2b9803d04f615dc63b81d5034a140c2b68a9101d2350c6ae8d95182235a403381c3187e29b47098c20965b39b46804daf9b5e0e4c5964c318ae62d4e70e81a516a5387670e856f186215dc2bc855f0ac631dc0ed81d51cf234d451a8b31047a358402a8d00986315bc69a8a3509f23b4465b85530ada0e4c5178e5b0a06150461885730ac6157c2b08c4d1c2215c270ec56f1a6a28d427c856d072631dc7688a2f1cb615dc70e855f094e075c5bd85571c5215e251ac4f918ee3b445178e5b196e15dc2b6857b09e2387451a84a703ae2c3c2bc83571a362d2269ac6c518e628bc3cd8c750ada15bc69a86db186634fc63b8e5b0aee231c2af8e210e9e158469385730eca04dc3ec8d8115c22be46d98e8305fe2d5c1078e3b11663b342b18ccb1d5e2bd44a18b950d8a31cc517879b18ea15b42b78d350db630cc69f8c771cb638842b88cb70ac21f6457c85730e9e349c6c087651d06083c2af856319962bd4768813705fe3abc4a18b310616388c3d78e51118e) (ReplayFast.packedGroup 3 0x35545a985771c3a158472c857903ae156c2b181d50ae606942ab8137094e13c476885531dbe351c6d68b771d362d1c5a18abd09862adc5bf8e3917312d0e5a18c39153a36f25a9c57116a615ca618cc31041e0bfc70e8c770aee04dc5d18daf0ae215842b981a51cea17540ea827b162e00f46a185630abe3b4c7428a8b1ca22d0471f8a0903262a6c55c8cc103da0b3c12485890126305a6d7c18f1c3a15cc0718561185130c670e8c770aee04dc61885710ac239642bc81db0ac6157c6d782231a0136be2b68a2f026e31dc72d8c310ae232dc2b085730af6387472c85790aee07542b18daf0abe075c4788c5d1286)) (q (ReplayFast.packedGroup 2 0x387670e855f0afd387670e8b530ae615dc63b8c2903aa39b45d18d429cdb158470e8573034a158c73681370abe2c6a614cc291c3a15cc2b08c02985315c40c78e1d0ae6038c2b08c2896a738745a9857318ee30c42bb85611cb215e40ea8a2f146a2b1c6a14a2f8ada28bc72d8cb70a0631dc24b857b1862) (q (ReplayFast.packedGroup 1 0x158409b85731a02380469b4d01826e387403e807f1c02157c6804b538abe15fa700c3210abe15fa70ece1d0abe15fa70ece1d063a04dc70e855f1c01) (ReplayFast.packedGroup 0 0xb531c3a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800080008001000000040000000000000000020008000000820000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800080008001000000040000000000000000020008000000820000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800080008001000000040000000000000000020008000000820000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 59, 87, 101, 174, 204, 219, 235, 251] 0x800080008001000000040000000000000000020008000000820000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ false
    have hv : Q7.OrbitH7.ext p d 109 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
