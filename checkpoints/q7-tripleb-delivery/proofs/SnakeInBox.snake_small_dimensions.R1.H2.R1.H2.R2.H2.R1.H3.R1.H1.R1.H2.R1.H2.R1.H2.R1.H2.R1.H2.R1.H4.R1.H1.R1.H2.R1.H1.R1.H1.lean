import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xde19c27847)) (.fork (leaf 0x1111a5) (leaf 0x1538f6))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x106e06262)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0xd1d9c336)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3183305609011a2284200c) (leaf 0x13a66d4d8)) (leaf 0x1da3ac728cd)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0xb255d2b8)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x11ee36270)) (leaf 0x1e63ac718c3))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0xeadce252)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x1762744d88b) (leaf 0x1546a128e)) (leaf 0x112a23))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee39c5b8a7)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11161b434)) (leaf 0x1c23746a89d))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0xdf5b724c)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x16a2744c895) (leaf 0x145e84506)) (leaf 0x3e87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xc357f23c)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x13d84a)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x1b21642b849) (leaf 0xfadee25c)) (leaf 0x1be33c4784f)) (.fork (.fork (leaf 0x14227c4e899) (leaf 0x164ec2298)) (leaf 0x2102202402803004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(prev h 39 4 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(prev h 0 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 16 6 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 77 [78, 69, 93] (by decide)),(inc h 46 7 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 13 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(up h 74 [76, 78, 90] (by decide)),(prev h 42 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 36, 108] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [111, 71, 39] (by decide))⟩,⟨⟨(up h 80 [79, 78, 76] (by decide)),(inc h 51 5 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1101a7) (leaf 0x15787e))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x10ce12266)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0xd95ab248)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0x14224447889) (leaf 0x140e7a284)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xba56d236)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x126645274)) (leaf 0x1d239c63867))) (.fork (.fork (.fork (leaf 0xb215c23817) (leaf 0x12c828)) (leaf 0x1d633c658c3)) (.fork (.fork (leaf 0x14227c4d897) (leaf 0x15deb4294)) (leaf 0x85))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1ee39c6b8c7)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x11762726c)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0xda1342580d) (leaf 0xe45c124e)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x13225c4a889) (leaf 0x14c691520)) (leaf 0x1ea3946a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xca58d240)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x19226444809) (leaf 0x134e6227c)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x130830)) (leaf 0x1a233c64851)) (.fork (.fork (leaf 0x14e29451883) (leaf 0x14f8ee)) (leaf 0xba1540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(inc h 41 3 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(inc h 33 6 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩,⟨⟨(up h 79 [80, 77, 75] (by decide)),(inc h 49 5 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 29 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 54, 6] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 76 [75, 74, 68] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 7 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 37 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨⟨(up h 81 [82, 83, 65] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xea1cc32863)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x109e0c416)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd5da4246)) (leaf 0x1f62ec5989b)) (.fork (.fork (leaf 0x15e27c4788b) (leaf 0x13d673282)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xb6565234)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x122e3e272)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xeedd63aa)) (leaf 0x1d236464889)) (.fork (.fork (leaf 0x13a2544681d) (leaf 0x1498e2)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1ea3cc5a8b3)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x114621440)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0x12781e)) (leaf 0x1c631c61883)) (.fork (.fork (leaf 0x16e27c4c897) (leaf 0x148e8a512)) (leaf 0x1ea3cc728d5)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xc6d8623e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x13e8cc)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3286308e)) (.fork (.fork (leaf 0x14227c48821) (leaf 0x168eca592)) (leaf 0x14620c11803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩,⟨⟨(up h 71 [69, 79, 87] (by decide)),(inc h 40 3 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 32 6 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 17 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨⟨(up h 78 [74, 70, 14] (by decide)),(pinD h 48 1 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 97 [99, 113, 65] (by decide))⟩,⟨⟨(up h 75 [76, 79, 91] (by decide)),(prev h 43 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 6 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨⟨(up h 80 [79, 72, 16] (by decide)),(prev h 52 6 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1be35c4f897)) (.fork (leaf 0x1722c454889) (leaf 0x2b9))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x134838)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xdc5b1360)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x142e7e4fa)) (leaf 0x2023c4688b1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xbf57723a)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x12a64d276)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x12d8aa)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1be2fc4f88f) (leaf 0x160eba296)) (leaf 0x5b036))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3ac728e3)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11ae2e26e)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xbe14427847) (leaf 0xe75c738c)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x1b22844c889) (leaf 0x14fe9828c)) (leaf 0x1ee3cc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xce595242)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x137e6827e)) (leaf 0x3e8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0xc217c2d857) (leaf 0x1035ff3fc)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0x16a2b4528a3) (leaf 0x176ee62a2)) (leaf 0xee19c1b827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(prev h 41 7 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 34 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 79 [71, 95, 111] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 30 4 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 47] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 76 [80, 68, 108] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 8 5 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 38 6 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 47 [48, 45, 43] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(up h 82 [81, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xf61ac2d84b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe619431843) (leaf 0x108e0a264)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x123896)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x11218d) (leaf 0x13b66f4dc)) (leaf 0x1da3ac668ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0xb4561234)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x1398c2)) (leaf 0x1da39452865))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0xecdd2254)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x1422744d895) (leaf 0x156ea6290)) (leaf 0x1fa3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1de3ac578ab)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x11361f26a)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0xe05b924c)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0x16a2744a815) (leaf 0x1448d8)) (leaf 0x3e87b0f41e638869072)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc4d82302)) (leaf 0x1ea2e45a8a5)) (.fork (.fork (leaf 0x1021f43a83d) (leaf 0x13065927a)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xbe16c2581b) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3284704e)) (.fork (.fork (leaf 0x14227c4e821) (leaf 0x165ec4298)) (leaf 0x3f07c0f01c030040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 25 3 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(bitC h 5 1 2 (by decide)),(prev h 39 6 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(inc h 1 2 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 114 [118, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 78 [77, 80, 74] (by decide)),(inc h 47 5 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(inc h 13 6 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 74 [78, 90, 10] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 5 7 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩,⟨⟨(up h 62 [64, 58, 30] (by decide)),(inc h 36 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 37, 13] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 80 [79, 78, 16] (by decide)),(inc h 51 7 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c05803) (leaf 0x17a2d44e895)) (.fork (leaf 0x1d22a453889) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10de14266)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xdb5af24a)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0x16224446889) (leaf 0x141e7c4f6)) (leaf 0x1fe3bc678af)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xbd5732e4)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x128649276)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xf4de2258)) (leaf 0x1da374688cd)) (.fork (.fork (leaf 0x17e2844f88f) (leaf 0x15eeb6294)) (leaf 0x4f01e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1b235c6a8d3)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x118e2a26c)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe65c5250)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x1422644a889) (leaf 0x14d693524)) (leaf 0x1f23dc798b7)))) (.fork (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x121812)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x19623445883) (leaf 0x136e6627e)) (leaf 0x1f63ac6586b))) (.fork (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x1025fd3f8)) (leaf 0x1e234467851)) (.fork (.fork (leaf 0x1c629c51883) (leaf 0x1508f0)) (leaf 0x13a26c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 21] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 12 3 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(prev h 41 5 (by decide))⟩,(up h 119 [127, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 34 3 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 59, 107] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨⟨(up h 79 [80, 71, 95] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 76 [74, 80, 68] (by decide)),(prev h 44 7 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(inc h 38 4 (by decide))⟩,(up h 117 [125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 23 4 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩,⟨⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023e440879)) (.fork (leaf 0x1ce2dc53827) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10ae0e41a)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x124898)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x13ee76282)) (leaf 0x1fe3bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xb8569236)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x124e42274)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xf0dda256)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15b6af292)) (leaf 0x3f47d0f41d83705e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1da394668c5)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x115623444)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe2dbe37a)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x1ae27c4b893) (leaf 0x149e8c516)) (leaf 0x1f23d4728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xc8589310)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0x13224444809) (leaf 0x133e6027c)) (leaf 0x1f63b4758cb))) (.fork (.fork (.fork (leaf 0xc21742d84d) (leaf 0xff5f725e)) (leaf 0x1a233c66891)) (.fork (.fork (leaf 0x1422744c821) (leaf 0x14e8ec)) (leaf 0x15222414809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(inc h 40 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 33 3 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 48 7 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 75 [73, 79, 107] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(inc h 37 5 (by decide))⟩,(up h 117 [118, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x15e2b45588b) (leaf 0x63e))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x110619430)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xdd5b3364)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x144e82502)) (leaf 0x1f63dc79873)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xc157b2f4)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1021e43a839) (leaf 0x12c651278)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0xb215c2a849) (leaf 0xf8dea25a)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x1626bd296)) (leaf 0x6d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x1f63cc758e3)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x138840)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x19e1442780f) (leaf 0x1298a2)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x13e2744d88b) (leaf 0x1478de)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x122894)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x140850)) (leaf 0x3e8770ec1d63886506a))) (.fork (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x105603262)) (leaf 0x1ae35469893)) (.fork (.fork (leaf 0x1ca2d4548a5) (leaf 0x1528f4)) (leaf 0x1722dc1c837))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(finish h)⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(prev h 42 4 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 60 [58, 64, 28] (by decide)),(inc h 35 4 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 44 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 7, 103] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 77 [78, 79, 69] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xba16c2684b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xce19431823) (leaf 0x132834)) (leaf 0x1ea3746c8d5))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xd2d9e33a)) (leaf 0x1f62f45d89b)) (.fork (.fork (leaf 0x10e18d) (leaf 0x13ae6e4da)) (leaf 0x1fa3b4758cd)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xb355f2bc)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x11fe38270)) (leaf 0x1e63ac71863))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x12a824)) (leaf 0x1d232463889)) (.fork (.fork (leaf 0x17627c4d893) (leaf 0x1488e0)) (leaf 0x2023e4748b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1da3ac568ab)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x111e1c436)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xdfdb824c)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1aa2d44c895) (leaf 0x146685508)) (leaf 0x3e87b0f41e634859072)))) (.fork (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0xc3d802fe)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x12f65727a)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x1b21642b819) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0cf1943184704e)) (.fork (.fork (leaf 0x1822844f89d) (leaf 0x1656c3298)) (leaf 0x2402803004003004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [108, 110, 122] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(prev h 9 7 (by decide))⟩,(up h 93 [94, 77, 125] (by decide))⟩,⟨⟨(bitC h 5 1 0 (by decide)),(prev h 39 5 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(prev h 0 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 31 7 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨⟨(up h 77 [79, 73, 93] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 124 [128, 116, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 13 5 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 74 [76, 90, 106] (by decide)),(prev h 42 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(prev h 5 5 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(inc h 36 3 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 12, 108] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 80 [79, 78, 96] (by decide)),(inc h 51 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x1622a453889) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xea1a432845) (leaf 0x10d613266)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x12581a)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x14167b4f4)) (leaf 0x1de39c678af)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xbc5712e0)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13b846)) (leaf 0x1de39c53867))) (.fork (.fork (.fork (leaf 0xbe15c23817) (leaf 0xf3de0258)) (leaf 0x1d633c6584b)) (.fork (.fork (leaf 0x1be2844f89b) (leaf 0x15e6b5294)) (leaf 0x87))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1da3ac668cb)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x117e2826c)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x1288a0)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1722644b889) (leaf 0x14ce92522)) (leaf 0x1ea3545a875)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xcb58f240)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13f84e)) (leaf 0x1d638c6586b))) (.fork (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x101dfc260)) (leaf 0x1c234467851)) (.fork (.fork (leaf 0x1c629451883) (leaf 0x1706d929e)) (leaf 0xee15c1b817))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(prev h 41 4 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 115 [119, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 35, 11] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩,⟨⟨(up h 79 [80, 77, 111] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(inc h 29 5 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 76 [75, 68, 92] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 117 [113, 101, 53] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩,⟨⟨(up h 81 [82, 65, 113] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [11, 27, 43, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xf61cc35863)) (.fork (leaf 0x16e2bc53827) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xd65a5348)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x19e2bc4788b) (leaf 0x13de744e6)) (leaf 0x1e23bc758e7)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x11b806)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13a844)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x12b8a6)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x3705e09d1342504601c) (leaf 0x15a6ad292)) (leaf 0x2023f47d8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f63cc5d8b3)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x114e22442)) (leaf 0x1c237c6789f))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0xe25bd24e)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0x1ae2dc4c897) (leaf 0x14968b514)) (leaf 0x1ea3cc6a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xc758730c)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13365f27c)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xfedf625e)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x1822844e899) (leaf 0x1696cb594)) (leaf 0x12222408809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 10 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [69, 87, 103] (by decide)),(prev h 40 4 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 33 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 48 5 (by decide))⟩,(up h 126 [125, 128, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [112, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 14 3 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 75 [76, 91, 107] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(prev h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 37 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 80 [78, 76, 96] (by decide)),(prev h 52 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x14227c4e89b)) (.fork (leaf 0x1d22e454889) (leaf 0x2bd))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x10fe18268)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0xdcdb2362)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x144681286)) (leaf 0x1ee3d479873)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xc05792f0)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x13c8c8)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0xf7de825a)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x161ebc296)) (leaf 0x6604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1de3ac738e3)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x11be3026e)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0xbe1442780f) (leaf 0xe7dc838e)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x3605c0a01322584a018) (leaf 0x150e9a28c)) (leaf 0x1ee3cc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xcf597242)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x13866927e)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x131832)) (leaf 0x1ae354698c3)) (.fork (.fork (leaf 0x16a2b4548a5) (leaf 0x1776e75cc)) (leaf 0x1622bc1882f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(inc h 42 3 (by decide))⟩,(up h 121 [122, 123, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 30 6 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 38 7 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 43, 63] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨⟨(up h 82 [84, 86, 90] (by decide)),(prev h 56 7 (by decide))⟩,(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x20238440861)) (.fork (leaf 0x16e2bc538a3) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10960b414)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1021041e839) (leaf 0xd4da2246)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0x19e27c4888f) (leaf 0x13be704de)) (leaf 0x1da3ac5686d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xb5563234)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x121e3c272)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0xeddd4254)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x1422744681d) (leaf 0x157ea8290)) (leaf 0x1f63cc758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1722dc5a8b3)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x113e2043e)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0xe0dba24c)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x13e2644b893) (leaf 0x148689510)) (leaf 0x1f23d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x11f88e)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x13165b27a)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0xfcdf225c)) (leaf 0x378680cf1943184704e)) (.fork (.fork (leaf 0x1822844f891) (leaf 0x14d86a)) (leaf 0x11620c05803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 10 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 71 [72, 79, 103] (by decide)),(prev h 39 7 (by decide))⟩,(up h 118 [117, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(inc h 32 4 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 17 5 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 78 [80, 70, 14] (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [121, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 75 [76, 73, 79] (by decide)),(prev h 43 4 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 36 7 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩,⟨⟨(up h 80 [79, 72, 96] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1ea3545a895)) (.fork (leaf 0x1722a452889) (leaf 0x2b5))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10e615266)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xdbdb035e)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0x16228448889) (leaf 0x14267d4f8)) (leaf 0x2023c4768d1)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x11d80a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x12964b276)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xf5de4258)) (leaf 0x1da3446684d)) (.fork (.fork (leaf 0x1be27c4d897) (leaf 0x14b866)) (leaf 0x5702e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1ee3cc6b8d3)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x1378be)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe6dc6250)) (leaf 0x1ca35462845)) (.fork (.fork (leaf 0x1b22644a889) (leaf 0x1468dc)) (leaf 0x1fe3dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xcd593242)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x13766727e)) (leaf 0x1d632c5586b))) (.fork (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x102dfe3fa)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x16a2a4528a3) (leaf 0x173ee02a0)) (leaf 0x7e0dc17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(prev h 12 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(prev h 41 6 (by decide))⟩,(up h 120 [118, 128, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 34 5 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨⟨(up h 79 [77, 75, 111] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 8 3 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 38 5 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 82 [81, 84, 90] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x2023fc4087f)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1338b6)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xd85a9248)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x11018f) (leaf 0x142854)) (leaf 0x1de3ac738af)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xb956b236)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x125643484)) (leaf 0x1de3a4738a7))) (.fork (.fork (.fork (leaf 0xee17c2c857) (leaf 0xf1ddc256)) (leaf 0x1d6334658c3)) (.fork (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14a8e4)) (leaf 0x3fc7d0f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1be35c678c7)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1368bc)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe3dc024e)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x1ae2dc4f897) (leaf 0x14be9028a)) (leaf 0x1fa3d4728d5)))) (.fork (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x120890)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13466127c)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xffdf83ee)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x1c22844e891) (leaf 0x16ced229c)) (leaf 0xba1340e80d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 11 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(bitC h 6 1 1 (by decide)),(pinD h 41 0 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 33 4 (by decide))⟩,(up h 115 [116, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 75 [79, 91, 107] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 37 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(up h 80 [78, 72, 112] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1da394568a5)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x110e1a432)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12689c)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x1aa2744a893) (leaf 0x145683504)) (leaf 0x1e634c59873)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x11e88c)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x12d653278)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x1b21642b855) (leaf 0x12e82c)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x2f85009f1342584701e) (leaf 0x14c868)) (leaf 0x73066))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xb155b2b4)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x11de34270)) (leaf 0x1e639c718c3))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xe9dcc252)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x13e2744d81b) (leaf 0x15369f28e)) (leaf 0x1ee39c5b877)))) (.fork (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xd159b244)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x15a2744680d) (leaf 0x139e6c280)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x105e04406)) (leaf 0x1e635469893)) (.fork (.fork (leaf 0x16a2b452825) (leaf 0x17aeee2a4)) (leaf 0xda19426845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(up h 74 [73, 78, 106] (by decide)),(prev h 42 5 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(inc h 35 6 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 42, 108] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 50 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 0 3 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 77 [78, 79, 13] (by decide)),(inc h 46 5 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 70 [78, 86, 6] (by decide)),(inc h 39 3 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨⟨(up h 82 [86, 90, 18] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xee19c2b847)) (.fork (leaf 0x16e2a4538a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xce19431843) (leaf 0x107607262)) (leaf 0x1ba35469855))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xd259d338)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x3183304e09011a2284200c) (leaf 0x13ae6e280)) (leaf 0x1da3ac728ad)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xb2d5e2ba)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x11f637270)) (leaf 0x1e63ac718a3))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0xeb5cf252)) (leaf 0x1a232463889)) (.fork (.fork (leaf 0x1762744d81b) (leaf 0x148860)) (leaf 0x2023e47b8f5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1622bc568ab)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x111e1c268)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xdf5b736c)) (leaf 0x1fe2fc5d89f)) (.fork (.fork (leaf 0x1aa2744c895) (leaf 0x146685286)) (leaf 0x3d87a0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xc357f2fc)) (leaf 0x1722d459895)) (.fork (.fork (leaf 0x1f61ec3985b) (leaf 0x13d8ca)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x1b21e42c857) (leaf 0xfb5ef25c)) (leaf 0x1de33c4784f)) (.fork (.fork (leaf 0x14227c4e891) (leaf 0x164ec2582)) (leaf 0x610a212422843084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [105, 110, 42] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(low h 70 [69, 72, 66, 78, 102, 6] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 0 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 31 6 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 124 [123, 122, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 13 4 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨⟨(up h 74 [76, 78, 106] (by decide)),(inc h 42 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(prev h 5 4 (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩,⟨⟨(up h 61 [57, 45, 125] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 60, 108] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩,⟨⟨(up h 80 [79, 78, 72] (by decide)),(prev h 51 5 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3345688d)) (.fork (leaf 0x15229c52889) (leaf 0x1578fe))) (.fork (.fork (leaf 0xea1b434865) (leaf 0x10ce12422)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xd9dac248)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0x16224447889) (leaf 0x14167b284)) (leaf 0x1de3ac678af)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xbbd702de)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x126e46274)) (leaf 0x1ce38c63867))) (.fork (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x12c8a8)) (leaf 0x1d633c6588b)) (.fork (.fork (leaf 0x14227c4d88f) (leaf 0x15deb4566)) (leaf 0x7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x1a233c668cb)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x11762744c)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0xda17426845) (leaf 0x128820)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1422644b889) (leaf 0x14ce9228a)) (leaf 0x1ea3945a875)))) (.fork (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xcad8e240)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x134e624c2)) (leaf 0x1f63ac7186b))) (.fork (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1308b0)) (leaf 0x1c234467891)) (.fork (.fork (leaf 0x15629451883) (leaf 0x16fed829e)) (leaf 0x13a2540e815))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(prev h 26 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 11 7 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 4 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 33 7 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨⟨(up h 79 [80, 77, 71] (by decide)),(prev h 49 5 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 29 4 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 46, 54] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 76 [75, 80, 68] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 7 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 37 7 (by decide))⟩,(up h 117 [113, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩,⟨⟨(up h 81 [82, 85, 65] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0xee1cc33863)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10a60d264)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0xd5da4346)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x13de74282)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xb6d66234)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12363f272)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12b826)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x159eac292)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x114e2226a)) (leaf 0x1c237c6b8cf))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0x12789e)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x1ae27c4c897) (leaf 0x14968b288)) (leaf 0x1ea3cc728b5)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xc758723e)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x132e5e27c)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xfe5f525e)) (leaf 0x1a233c668c9)) (.fork (.fork (leaf 0x1c22844f821) (leaf 0x1696cb29a)) (leaf 0x18620c21803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(inc h 40 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 32 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 48 4 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 75 [76, 79, 107] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 6 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 37 3 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨⟨(up h 80 [79, 112, 16] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1d22c454889) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x1348b8)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0xdcdb224a)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x13625449883) (leaf 0x1438d6)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xbfd782ee)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x13c848)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x3785f09f1342584701e) (leaf 0x1616bb296)) (leaf 0x5d03a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ea3cc728e3)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x11b62f26e)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0x19e14427847) (leaf 0xe7dc8250)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x1b22e44c889) (leaf 0x15069928c)) (leaf 0x1ee3cc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xced96242)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x137e684ce)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x103e003fe)) (leaf 0x1e234466891)) (.fork (.fork (leaf 0x1ca2d4528a3) (leaf 0x1776e72a2)) (leaf 0xde1ac1782b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 30 5 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 35, 103] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 76 [68, 92, 108] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(prev h 38 6 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 23 7 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨⟨(up h 82 [81, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [21, 23, 53, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe619431823) (leaf 0x10960b264)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0xd45a1246)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x13be70280)) (leaf 0x1da3ac6686d)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0xb4d62234)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x12163b272)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xc214426811) (leaf 0xed5d3254)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x1422744a81d) (leaf 0x1576a7290)) (leaf 0x1fe3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1f63ac5d8ab)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x113e2026a)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x19616c2684b) (leaf 0xe05b9370)) (leaf 0x19631461883)) (.fork (.fork (leaf 0x1aa2d44a815) (leaf 0x148689288)) (leaf 0x3e87b0f41e6388690b2)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x130e5a27a)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xfc5f13e0)) (leaf 0x3b8680cf1943184704e)) (.fork (.fork (leaf 0x14227c4c821) (leaf 0x165ec4586)) (leaf 0x7f0fc1f03c0700c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 25 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 10 3 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 39 7 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(inc h 1 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(inc h 32 3 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 78 [80, 74, 14] (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 101] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩,⟨⟨(up h 74 [90, 106, 10] (by decide)),(inc h 43 4 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 36 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨⟨(up h 80 [79, 76, 16] (by decide)),(prev h 51 7 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1ba3544e895)) (.fork (leaf 0x1622a452889) (leaf 0x2b3))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10de14426)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xdbdb024a)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x14267d284)) (leaf 0x1de33c5786f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xbdd742e6)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x128e4a276)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x1ae15c23817) (leaf 0xf55e3258)) (leaf 0x1da3446688d)) (.fork (.fork (leaf 0x13e26c4b88f) (leaf 0x15eeb656a)) (leaf 0x5602c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1ea3cc6a8d3)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x13783e)) (leaf 0x1e63ac728e3))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xe65c5388)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x1722644a889) (leaf 0x14685c)) (leaf 0x1f23dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x121892)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x136e664ca)) (leaf 0x1f63ac5586b))) (.fork (.fork (.fork (leaf 0xba1542681d) (leaf 0x102dfe260)) (leaf 0x1a233c48851)) (.fork (.fork (leaf 0x388590aa14c29051822) (leaf 0x1736df2a0)) (leaf 0x1422741081d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 12 4 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 34 4 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 43 [35, 11, 107] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨⟨(up h 79 [77, 75, 71] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 38 4 (by decide))⟩,(up h 117 [125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023f44087d)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x133836)) (leaf 0x1be35c69857))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xd7da8248)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x13f677282)) (leaf 0x1de3ac738cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb8d6a236)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x125643274)) (leaf 0x1d239c71867))) (.fork (.fork (.fork (leaf 0xbe1642b847) (leaf 0xf15db256)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x3705009d1342504601c) (leaf 0x14a864)) (leaf 0x2023fc7b8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ea3946a8c5)) (leaf 0x1622b45288d)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x13683c)) (leaf 0x1fe37c6789f))) (.fork (.fork (.fork (leaf 0x19a1442684b) (leaf 0xe35bf24e)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x1ae2dc4b893) (leaf 0x1458da)) (leaf 0x1f23d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x120810)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x15224444809) (leaf 0x133e604be)) (leaf 0x1f63b47586b))) (.fork (.fork (.fork (leaf 0xc21742d81d) (leaf 0xff5f73ec)) (leaf 0x1a233c66851)) (.fork (.fork (leaf 0x1822844e891) (leaf 0x16c6d129c)) (leaf 0x19222424809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 107 [105, 111, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 11 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 40 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 2 4 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 33 4 (by decide))⟩,(up h 115 [116, 113, 51] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 35] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 127 [128, 123, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 86 [88, 82, 70] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [103, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(prev h 37 5 (by decide))⟩,(up h 117 [118, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨⟨(up h 80 [78, 72, 96] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x17a2d4568a5)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x110e1a268)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x12681c)) (leaf 0x1822fc5d89f)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x145683286)) (leaf 0x1f63cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x11e80c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x12ce52278)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0xb215c2a819) (leaf 0xf95eb25a)) (leaf 0x1a233c6588f)) (.fork (.fork (leaf 0x3785009f1342584701e) (leaf 0x1626bd578)) (leaf 0x72064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xb0d5a2b2)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x1388c0)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xe95cb252)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x17627c4e89b) (leaf 0x152e9e28e)) (leaf 0x1ee39c6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xd0d9a244)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x1408d0)) (leaf 0x3e8770ec1d6388650aa))) (.fork (.fork (.fork (leaf 0x1021842c851) (leaf 0x105e04262)) (leaf 0x1e6354698c3)) (.fork (.fork (leaf 0x1ca2d4568a5) (leaf 0x17a6ed2a4)) (leaf 0x20230440841))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 35 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(prev h 50 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 0 2 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 77 [78, 79, 93] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨⟨(up h 82 [86, 90, 114] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0xbe16c2784b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x154878))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x1328b4)) (leaf 0x1ea3746a855))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x123816)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x10f18d) (leaf 0x13b66f280)) (leaf 0x1fa3b4758ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x11a804)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x139842)) (leaf 0x1ca38c52865))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12a8a4)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x17627c4d88b) (leaf 0x1566a5290)) (leaf 0x1fa3ec798bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x17e2ec578ab)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x13583a)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0xdfdb836e)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0x1aa2d44e895) (leaf 0x144858)) (leaf 0x3e87b0f41e638859072)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xc4581300)) (leaf 0x1722d452895)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x12fe5827a)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0xf617c2d84b) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3184704e)) (.fork (.fork (leaf 0x1c22844f89d) (leaf 0x1656c3584)) (leaf 0x640a813024043084))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(bitC h 5 1 1 (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 114 [113, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 4 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 13 5 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(prev h 5 6 (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(inc h 36 4 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 45 [47, 37, 61] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩,⟨⟨(up h 80 [79, 78, 112] (by decide)),(prev h 51 6 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c05803) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1722a453889) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x10d613424)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0x12589a)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0x14224446889) (leaf 0x141e7c284)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0xbcd722e2)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x13b8c6)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xf45e1258)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x17e2844f897) (leaf 0x15e6b5568)) (leaf 0x4e01c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1de3ac678cb)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x11862926c)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe5dc4250)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x1b22644b889) (leaf 0x14d69328a)) (leaf 0x1f23dc798d7)))) (.fork (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x13623445883) (leaf 0x13666527e)) (leaf 0x1d638c5586b))) (.fork (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1025fd260)) (leaf 0x1e234467891)) (.fork (.fork (leaf 0x15629c51883) (leaf 0x150870)) (leaf 0xba16c0e81b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 37] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 41 5 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 34 1 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 43 [47, 35, 107] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 79 [80, 75, 95] (by decide)),(prev h 49 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 76 [75, 68, 108] (by decide)),(inc h 44 7 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 38 3 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩,⟨⟨(up h 81 [83, 85, 65] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x2023c440871)) (.fork (leaf 0x1ce2bc53827) (leaf 0x185703604))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x10ae0e264)) (leaf 0x1b235c4b857))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x124818)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19e2bc4f88f) (leaf 0x13e675282)) (leaf 0x1e23bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xb7d68236)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13a8c4)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xf05d9256)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x15aeae292)) (leaf 0x2023f4768dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ba354668c5)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x11562326a)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xe2dbe24e)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x16e27c4b893) (leaf 0x149e8c288)) (leaf 0x1ea3cc6a875)))) (.fork (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xc7d8830e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13365f4bc)) (leaf 0x1de3b47586b))) (.fork (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xfedf63ea)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0x1c22844e899) (leaf 0x14e86c)) (leaf 0x1322240c809))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 11 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 71 [79, 87, 103] (by decide)),(inc h 40 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 48 6 (by decide))⟩,(up h 126 [128, 118, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 14 4 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 75 [73, 79, 91] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(prev h 6 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 37 4 (by decide))⟩,(up h 117 [118, 119, 53] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 80 [78, 76, 112] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1762bc568ab) (leaf 0x2bf))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x110619268)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xd214424809) (leaf 0xdd5b324a)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x144e82286)) (leaf 0x1f63d479873)))) (.fork (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xc0d7a2f2)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x12be50278)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0xf85e925a)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x161ebc576)) (leaf 0x6a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x1ee3cc738e3)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11c63126e)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x129822)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x13e2744d893) (leaf 0x14785e)) (leaf 0x1fe3dc738d7)))) (.fork (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x122814)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x1386694d0)) (leaf 0x3e8770ec1d63885506a))) (.fork (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x1318b2)) (leaf 0x1e635c6a8d3)) (.fork (.fork (leaf 0x1ca2b4548a5) (leaf 0x152874)) (leaf 0xee1cc1b833))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(inc h 35 3 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 50 6 (by decide))⟩,(filled h 41 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 30 7 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 103] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [127, 115, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(prev h 38 7 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 47 [45, 39, 111] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨⟨(up h 82 [84, 86, 114] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xd219c32863)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x1021041c821) (leaf 0xd55a3246)) (leaf 0x1f62fc5d89b)) (.fork (.fork (leaf 0x19e2bc4888f) (leaf 0x141852)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xb5d64234)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12263d272)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0xee5d53a8)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1ba2844e81d) (leaf 0x149862)) (leaf 0x1f63ac5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x17a2ec5a8b3)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11462126a)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0xe0dba372)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0x1ae2644b893) (leaf 0x148e8a288)) (leaf 0x1fa3d4798b5)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xc658523e)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x13e84c)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3286304e)) (.fork (.fork (leaf 0x1c22844f891) (leaf 0x168eca29a)) (leaf 0x12620c09803))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 16, 64] (by decide)),(inc h 10 5 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩,⟨⟨(up h 71 [72, 87, 103] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 32 5 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 78 [80, 110, 14] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [117, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(up h 75 [76, 73, 107] (by decide)),(inc h 43 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(inc h 6 3 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨⟨(up h 80 [79, 72, 112] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1d22a452889) (leaf 0x2b7))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x10e615428)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xdc5b124a)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x142e7e284)) (leaf 0x2023c4768b1)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x11d88a)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x129e4c276)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x12d82a)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x17e27c4b88f) (leaf 0x14b8e6)) (leaf 0x5a034))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1d239c728e3)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11a62d26e)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe6dc638a)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x1722844c889) (leaf 0x14f69728c)) (leaf 0x1fe3dc798b7)))) (.fork (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xcdd94242)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x1376674cc)) (leaf 0x3e8770eb1c43285506a))) (.fork (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1035ff260)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x1ca2a4528a3) (leaf 0x1518f2)) (leaf 0xde19c17827))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 41 7 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 34 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(up h 76 [80, 68, 92] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 8 4 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(prev h 38 5 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 82 [81, 84, 114] (by decide)),(pinD h 56 1 (by decide))⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x17a2b44e88d)) (.fork (leaf 0x10d1a7) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x10c611266)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0x18a15426845) (leaf 0xd8daa248)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x1428d4)) (leaf 0x1de3ac7386f)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xb9d6c236)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x125e44274)) (leaf 0x1de3a473867))) (.fork (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xf25dd256)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x15d6b3294)) (leaf 0x5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de39c678c7)) (leaf 0x1da2b45288d)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x116e2626c)) (leaf 0x202384688a1))) (.fork (.fork (.fork (leaf 0x19a13425845) (leaf 0xe3dc037e)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x16e27c4b817) (leaf 0x14c69128a)) (leaf 0x1fa3d46a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xc9d8c240)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x15226444809) (leaf 0x1346614c0)) (leaf 0x1f63bc7586b))) (.fork (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x1005f93f0)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0x14227448821) (leaf 0x14f86e)) (leaf 0xde13c1780f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(bitC h 18 1 0 (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 11 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 33 5 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩,⟨⟨⟨(up h 43 [44, 47, 107] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(inc h 49 4 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 86 [82, 70, 118] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 29 3 (by decide))⟩,(up h 112 [104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 75 [79, 91, 11] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(inc h 7 3 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 37 6 (by decide))⟩,(up h 117 [119, 125, 53] (by decide))⟩⟩,⟨⟨⟨(up h 46 [45, 42, 14] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1ea3945a8a5)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11161b268)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xdedb624c)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0x1aa2d44a893) (leaf 0x145e84286)) (leaf 0x3e87b0f31c434859072)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xc2d7e23c)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xfe1ec3985b) (leaf 0x12de54278)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x1b21842c857) (leaf 0x12e8ac)) (leaf 0x19e32c4784f)) (.fork (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x14c8e8)) (leaf 0x79072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xb1d5c2b6)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x11e635270)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0xea5cd252)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x1762744d893) (leaf 0x153ea028e)) (leaf 0x1ee35c5b877)))) (.fork (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xd1d9c244)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x13a66d280)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0xd619c32863) (leaf 0x106605262)) (leaf 0x1e635c698c3)) (.fork (.fork (leaf 0x348390560a814a28842024) (leaf 0x153876)) (leaf 0xea1942a845))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 13 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 74 [73, 90, 106] (by decide)),(inc h 42 6 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 61 [63, 57, 45] (by decide)),(inc h 35 7 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 44 [43, 48, 108] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [101, 71, 39] (by decide))⟩,⟨⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 56 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 0 4 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 77 [78, 73, 93] (by decide)),(inc h 46 6 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 39 4 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [34, 42, 50, 58] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xe743d34df7828a35226fac05b099937c610687bd040e08743dd87611be137ce158828e9be3159435b868e9bdf17d42fc8d4a9bdb078c3d34d2d8f6e182c696860e9bd71ee40a38da69bd305fc0c28d4c9bcf30a461c4d9d9b3a2a4a6f2cd9d1521378e6ce8a8e9bc336745464ddf9b3a2a2a6bfcd7f135937766bf89aa9bb735fc4d44dd99afe269a6ebcd7f134935d66ba899e9bab35d44ce4dd39aea266a6e8cd751331373e6ba89969af335e44c14dcd9af226026e5cd7912fd37266bc897c9b8f35e44bd4dc59b2225ca6e1cd7b124137066bd891e9b7f35ec48e4dbd9af6246a6ddcd8711fd36066c088ee9b7336044764d839b0623826bbcd8311bd36364688d8d1aee230a6dbcd8d117d36d63d083fe9b671e9418d4db18f420c0a6d7c7a1060136b60f287b89b5704842b687ba9b5315fc3534da783ba07326d2c4090901368e24283f508d136861e683cf0f95321e6438d489b3f2a942c08aa69b3b2a1c6ab8a889b3726141fe89869b3313ac27684ef09e2353c2f885f30f95365e0f481d09b2b03443d64d938d021a0c6a54c658f6a059c632816e9ae71eac234881f08cd35b647b88f91adf0d243d74d7d86be01943d84d7992ee35544bc4d75932626546b8cd71082a105c3d880bb0f7935c63d680b701721ec420c87bc9aff26846ae89a29b0b0e0c3d94d8b92ca258c49d87eb127936466c8895112c136466c88d8b1af6248c6c489151b0a24146c088f51afe35c46ba8d791afa35bc6b68c37186a22126b6cd6d112535be6b788a09afb35f44554d799af222e26bacd75119135c66b888d89aff35fc4734d8b9af636246c38d811b0624dc49c8927124224444898909120223bc4708d8b1aee35cc46088c3117a22c466588ae9b1723446c588cc9b2335ec6c48d87129a253c49d893d1b1e24cc490891311fe23dc3f188f89b1f24f449d89250fd2249a6c6cd8d115a35444574d8d9ae622c26c5c3ab0f5135ee48b8d5b123136266c38d851205361e6c38d891af635dc6b988d311aa233446088c3117a22c466488ae9b13360c4714d879b0223c26c2cd851b0635fc4724d859b0223ca6c1c8db1ab223726c0c8e91aa623aa6bfcd711af6235a6b8cd751ae2231a6bacd791aea22da6bccd7d1af222a26becd7d1afe30d461988829aff35b44484d7d9ade227a6bdcd711aee23126b8cd751ae222d26bacd791aea229a6bccd791af630cc61888809af735b44474d799ade22726bbcd711ae622ca6b8cd751ae222926bacd751aee30c4617887e9aef35b44464d759ade226a6b9cd71114635cc6ba8c2d185621ea6bacd6d111135ce6b788969ae335c46b98c2f185a21f26b9cd6d111535c644c8d6f8f4622526b6c79f110d35ae004881d001535a6004881b0015359e00488190015359600488170015358e004880d0015358600487fb0015357e00287db000d357600287d9000d356e00287d7000d356600287d5000d355e00087d30005355600087d10005354e00087cf0005354600087cd0005353e3d287a10f8d35363d1879f0f89352e3d087a50f8535263cf87a30f81351e3cd800a9a8b1e5c0054d438f2a002a6a0c785001534fe3c1800a9a7b1cc40054d3b8e5e002a69cc72d001534de32f800a9a6b16440034d338b1e001a698c58d000d34be2c580069a5b16240034d2b8b0e001a694c585000d349e2c180069a4b15540014d238aa6000a690c5510005347e2a780029a3b15340014d1b8a96000a68cc5490015345e21a80069a2b10cc0034d138862001a688c42f000d343e21680069a1b10ac0034d0b8852001a684c427000d341e21280069a0b108c0034d0387d2000a680c3e7000533fe1f2800299fb0f8c0014cfb87c2000a67cc373000d33de1b8800699eb0dbc0034cf386da001a678c36b000d33be1b4800699db0d9c0034ceb86ca001a674c363000d339e1b0800699cb0cd40014ce38666000a670c331000d337e197800699bb0cb40034cdb8656001a66cc329000d335e193800699ab0c940034cd38646001a668c321000d333e18f8006999b0ba40014ccb85ce000a664c2e50005331e00382e30009331600382e10009330e00382df0009330600382dd000932fe00382db000932f600382d9000932ee00182d7000132e600182d5000132de00182d3000132d600182d1000132ce00182cf000132c600182cd000132be1648008995b0b1c0044cab85760022654c2b90011329e0fd8008994b04e40024ca3826e0012650c1350009327e0998004993b044c0004c9b821e002264cc10d0011325e0858008992b031c0024c93818a0012648c0c30009323e0608004991b02fc0024c8b817a0012644c0ab0001321e0548000990b029c0004c8380ea0012640c073000931fe038800498fb01bc0024c7b80da001263cc06b000931de034800498eb019c0024c7380a60002638c051000131be027800098db01340004c6b80960002634c0490009319e023800498cb01140024c6380860012630c0410009317e01f800498bb00f40024c5b8076001262cc02b0001315e014800098ab009c0004c53804a0002628c0230001313e0028021000d3136002801f000d312e002801d000d3126002801b000d311e0028019000d31160028017000d310e0008015000531060008013000530fe0008011000530f6000800f000530ee000800d0005) (ReplayFast.packedGroup 6 0x35d63d784d5107e13426bfc3f3099932266448c9d1a9136363d8840b09da138a7b6cf6d1b1a35fc6ba8dcd132235e46e18dc11b22361c6c48d7b12e625d46c78dc5124e24944b2896311ee23e403e83890f4d371647f89131b8a249c4b2890907421ea26e2c921121e247c49a894912a225726e0cdc1125e37146c589449b8737146c58dc31292257c6c889749b1b3d744dd4f6d937a27326c1cf5d137137366e68d831b02257c7b68dc31295360e4b88d8112a2256a6c0cf6d128e25146c78f6f9b7e24aa7b6cdbf1b8224c26dfcdbf1eda3dbc6c08d831ed636327b7cd6d11f93db67a9890c9ed71ea4465831911993da653c8d6114f53d9e5598d5f15693d965608f6515822b0c0a587b89ecb1ed42cd8ac29ec71ea45bb865d16f13d863d58f610f762f5c3888bd89ec32f5c7668bd89cbf397c5fc8ef117ed397e3dd8e5f17f23c045fb4e5f9cbe1efa6ddcc191ad2306a7afcc211ad6308a6e1cdc1126a370c7a98d89122137066e08f5f1ada36ea7afcf53121d35b647b87af11f235b470e87a69ebb26bc3d984591361367e5538d9f0f7a04c45524f5b81da1ec27acc7af0ea63d5e1fd84cc9eab1ec4209853d09cd3d4e4838d7d12113d464b1896507be0f646a74f4f9a9e356c6a64f4d8252054408a4f4b881211fa7a4c5610b713d1e322863f0f953d167808735052d3d0e27784ed1c153cde6ab81431e6d3d062f387ca9e7f17142e7830d1e76353c2ef87ca9e7b173c2e48d29061a353a79dc5dd1e5d3ce638b86ff0de93cde08c81149e6b1bdc43386f09e67134c3d74f3187f6134a757c7a703ca07747578e029e5f178c6a74f2d8e061bd2795cef51e3d3ca63db87af068a133478b873d19f21832793c37905de0baa792c5fd067a0cda791c5970e021bd2790c7bd0402093411d4f1f8b4a39aa78ecbbd04a22efa670c7ad08fa3c546708d4e99ef1eec348885b0d2533b63d48ced19ee0ed278dcf1309ee391a78cc6090f6d3c5e26587ae9e2b1eb47658d0708f93c4e27d84ff1c153c460c781891a993c3e3d68547081a3b2a786c7b101ea03b40308d4d01fe03e43e44f0b946228cc28187ae9e132d1c5a48e970c761eda783c7bf0e7e21ac3a34f0581ee1ec2781c6f110921be2780c2a31de21eea77fc2950f7d3bf63df87710cea1cfa77dc12f046d3be6336866f1a953bde23287aa9deb165c3dc81e30f693bce22287b29de31d8c3d74eef8f520edc6748c8f8786353a651c7b502de31943dd8231045a328c6478d4c9ddb149c3d54eeb87361e9a774c5a10b46352a773c24904963532772c21b04323522771c65d0f5133a63d483b719d20eca770c60b0f6d3b7e150820705313b7634687ba9db71c24381870d0f7604740b34ed987b60f743e54ed78d721ad435986b71a9e0f541eb87ca9dab2ef435d8bbe9da718dc31e8d4e9da318dc319863d1a9e12543e54ecf8e0216743784ecd84f21c2c3da4ecb88f61eb2764c7bd024e0924763c2410fde08ea762ca31020a28ca761c33d07293b0625084a50f953afe16187b89d7b2ffc15b8c009cbf2fdc5fc8e5f0eae1eda75dc4130f793aae13e8eaa9d7314b428b4eb78fda035a75ac6bd0d821f2a759ce4f0e7d3ac633c86771a953abe1a187b69d5b279c4fd4eab825e05f2754c35109c93a9e41383bc9d4b1ecc21b851e9d47184c3db4ea18afe1c9471a4e9f840239ea74ec7ad1c9a1fbc7094e518d52217c3564d019a02394274dcbe71aca2fa271ccced1c713a6610382969d2f2d1c0de8b489d2b2ef45df86c50d8e353a749cd4f0ac2184a748c7690ede391a747c43b0de935f66be87a89d1b2c6c5974e6388761c8c2cb8e629d172e0c6b18b849d131c8c37d4e7f980639fa743c1cb0f713a16106828e9d0713a43d84e81840e0a426b3cd67181939fe6b38c0a9ccf399c3db4e7d8d6a1acc3e54e7b85420a5a73cc6ab0f7933fe6928cfe9cef1e9c296837b072d39d63d5852d1ce939ce0918e729ceb110c6864e738ad61eea686c7ab08ca34342314e7186ee0cda737c2a1052539b61fb8d4e9cd707343dc4e69895a0faa733c1950ffe065a732c43b0e46398e37a88790de539865de824d177d397e5fb82a517f1359e6038d6718113976384859708861bca72dc4c1097e352a727c6011c9d396628c88550a3d395e3d4854106f60eca722ce450f4d395621d87b30a5a15041bd878f0a31394e16186f308861eca728ccfb08c5393e2ff8d4a9c9b036c3d64e4b99ea343c6a74e4983961ee2723c5d50bae1f2a722c395106a0e4a721c5810f7939060e787b89c7f1eac231884308c133fe67f8d4a9c7b1d9c3b687ca9c7715e42e24e399a6a353a71bca3101fa28ca71ac5c710c61712719c5670ea21a32718c7b30f1a110c28e4dfd9bfa1eda717c23d100608fa716c70908761c8c715c5970de538a625e87be9c471eac29684431c45389e14987be9c4b156c2d84e238f560bec38484629c43050409d8d489c3f353c70585730b99387602e834b0f6d37de0a68df69c371eac17c848908d5386605a82369c2f1eb4207847a9c2b35541f8843f07d5384e06a87ac9c2313d47054e0f8b92217c2e64e0d8cfa19fc6a54e0b8bb2174c6a74e098b4a1c6c2e24e078f6a0be42ec85b49c0b080414c4e0387321e9a700c20d1bff0abc1474dfb8c4e37ea6fecd2d0c1e37ee3158d4e9bf3)) (q (ReplayFast.packedGroup 6 0x36da6bbcb751aed36e65b98db89d172dc47458f6316f93a2e7458b88a17f2cd485ecb2121772c4485ccafd1f572b9c6cfcf6515a537265518dc89ba32a846e84dd3953e374a7b3ca9b1bb53d966ef8f651ece2a646cf8aa89ecf3d9c55b4f659eca2b126ceca691b3937965338de49bc729946f14f6994c237826efd0b71bbe3da452f8fab14dd3da67b48a7ca16f292485aca352167287c858ca09215f27e47b5c9e51b8f274c6e7cf5d1381375e4b48f529ebb3d847ae8dd71b9e26244b38dc69ebb3d744d94f6192aa36ee494893e9b7b22f46de4f5f917636f26f3cde71ebe36ec60f4f5f9ebe309a6f3cde71ec236ec60e4f619ebe309274dce9b17ca3d845ee4e9b9d362fb26dbcdb717c63d845ed4db79d362faa6bbcd771ec62e026bbce8b171936e66dc8f6316fd36e67458b8a9adb35b47b18b7a9adb3a2c5c34dc99b9235b46cf8ab09adb3d9c55f4dc99eca2b326e8cdd11b92367c5574dc99ece2af26e8cf651595374e6e98dd11b3e2ab26e8cf671575374e7b28ac89bb7376c6e98d9f1555374e7b38ab89bb73d945634d9d9b3a376c7d58a769bb73da45424de59bca376c7d58a749bb73da45414de39bc6376c7d58a729bb73da45404de19bc2376c7d58a709bb73da453f4dd99bb2376c6e5898d1ba537667ae89b69ea73d4c6ec8dd11b92262a7a9cf5d136936f66de8f531ada36e46bb8db71ed542b617e8d810f4d42ae5b68dad16d542a632e87a89e8313ac27784f109da3cfc2ba8d4f061a172479d8f409e9313ac3da84ef09e213b46a78f471e913c9e7bc8ee91a960c4c7934ed18c763b42853c7bf055a0a3a7d2cb4716923c247d250a59aa60ce419b4f4b8f5a12147a54e2b8e1238aa7cdc7bd055a3e6a771cee303a13d366ab8f4c9e4b354c1bb8f249d331efc1508e989cdf39bc3df50a39aa23c9a76bcd5300c6015276cc6b30d6a3b6476b50a19aae04641018114a13f354c02c8054a13b195c3d44ec38f4e0dfc761509b8cba3a1a84ccd531ce1394e1608e529b47368c3d54e019c021efa84bc1b1100606ca84ac7a7072e20ac6fc50938f5e135441684d2a1230d146ad84ff0c720dd2847c2930f7d340668087aa9cb339643d9508d88fa1eb2845c4830f59422614787bea10f0a5c3df5085846e1ef2841c4e70f61420626887aea0ff133c3d7507d89aa1eba83dc4e50f6141e627087b0a0ef12043d6507588d61eaa839c1910f6d41c66ab8556a0df3594399506d8d1e1eea835c6af0f7941a66af8592a0cf1a9c3de50658d5a1ef2831c1d50f7141860e987b8a0bf07443dc505d872a1e9a82dc3930f4d41661cb87a6a0af146c3d950558a2e1eca829cd5b06e9414630887b6a09f18343db504d9ae21e9420e504b9aae0452824c60f0f6d358e6b18660a08f16e43da50458b6e1ed2821c1930f6d41060ca87b6a07f06643db503d9ac607f281dc1970f6d40e66a98054a06f02343d3503581221e9a819c1670f6940c66a8802ca05f035c3d6502d82ca1ed2815c22b0f7540a611787baa04f08e43de502584821ef2811c23f0f79408611e87bca03f034c3d6501d9ae21e9420d501b9aaa0faa80cc0f10f61405e07987b0a02b03bc3d850139ac20442808c0f50f61403e0b687b4a01b05a43da500b8d221eea804c6930f75401e23087aaa00b11a43d5500388c61eaa800c6950f753ffe2d887b49ffb35a43cc4ffb8b6a1ed27fcc7430f7d3fde3a387be9ad735ac3ce4ff58e7e1efa7f9c51d0f653fc626687ae9fdf1a2c3dd4fed8e921efa7f5c7450f7d3fa63a087be9fcf0a443df4fe587721ea27f1cd53066d3f861de87a89fbf0ecc3d44fdd87761ea27edc3b50f513f6628f87b29faf0edc3d44fd58a321eca7e9c5150f653dbe6b582ca9fa31eec3878ef11db9360601987b505fe1eaa6e5cdcb1b0225b44b78d8b1fa236044b68d8b12c625944b783c912a6255c4a08f6f124a36144934fd18f4e25444ab89411ede24944938fcf80f61ee26c0c9511b013f363d98517108e146a7e5c7bd05661ef405a8d909f931e9c29483471c053f1e3d680c90162365273bc7a705f639da7e2c9e1091a278a719ce330f7536963d684851b493f0e31886390f953f0638e8fbf8dee21943774f6b9ed6233a6c0cd8112b5397e72f8bfc9f7b397c5fd4d6d9ada23ea7a9cf5312153eee3d783451f6d3ee62d987b49f6f1ebc27784d09a731c5c37c8d390b953ed65ef871f17c13ece57c818715f53ec651884f314653ebe5a3862d169132863da8167194205a27d6cd5f1a993eae5368f7514d53ea651f8a41146228cc51287f914393e9e57c85db15f53e9631987ca9f47137c3d84fa18f72072c3f381d49f3f150428a4f9d8e4e0a043de4f9b825e09027ccc0b5047d3e5e3da816f0fba05aa7cac7b101ea3d6c11f8c791dcd3e4e18c87a89f231c0c79a4f8f8f6a0d143248f8d9c163d246a74f8b81b21eb27c4c53d0f593e1e3a7874d0f953e160e8880503953e0e3918ee90ddd3e0631486250f953dfe2fb8dff9bfe1efa7bec34706961e9c04987dd011d3dee1598f5a9ef310fc2238d4a9eef1e441824f758f6615143d44f7383ee1ea47b8c35d076537163d684131d95363e3da8cd719be16ba6bdc45508ae352a6c4c7bb040e09cc1164d8784761ef26c8c2871df537066a882ea9b87114c2258d4a9af31ed42cb87010b71) (ReplayFast.packedGroup 6 0x7145a4518b8bb2462a83bc7ad0812419468a9076a3eb1ef46c38801204547ce3d583f5093e40128f8cba1176547be6c18dd4a39f1eb46e28413239d47b65038a0e99e31a048f44ed3968e3b4c5a44cf999f233c4824507ba0f634247d151eb8e121bc2679cea319e63b828f4c55b20e1479e14487aca3cb05540a78d48a3c7172442e85caa3c30c342e44e638e12398a8efc7bd175e39848748bb5178a466a8eeca951ce62a5a8edcb6b22022db28ecca951b562a5a8ccc2472331475e2b38696a3ab28c427e8a32a3a71eec335870107f238ca8e8cfeb10f23fe28e7ccd320ed47368548e0f061a1ea28d0d0e121f2438c5b190e51b7246828dcc4eb237147068e087bca397353c7c685612393208c82251c7a152172418b87a8a29b1ec4276914c9af31ed42b38d78a38b25944b1809b238702846a651c1825a3b1a8dfcd111e6546f677c8f22a377353c6fd85730c4546e627887caa36f2cfc5a951b580ae40e28d9cb5316c546c654a9153152d46be66b8ccf1fb546b67058d4f0ae6173a8d5c1df1cd546a62b18ffaa34f400c66c9004a34b1bfc38387caa3471c746e251a1a1d22e5c8cd8ba5233f2ed45e2519d97be0a245f0519ba1e23d8c6b38fbd1b0639fc6ea5199848a1f228cbc4ef1a9d46168c287bca32b1ee482f88071cd546465078a24a317462c42e9190a3271ed417c918ea3230c3c39185caa31f1c248c6cfb910ae3fea8c5c30f0e4617228c4c33f1fc53a8618b8ea0a30f13bc83d5185848a09ec811518389de0d5483d51818f52195c3d4835d062e3f7a8bfcedd1a2240028bec7b1080e13b4841517b9a2e342c84151799bfe1ef2749c7b71bfa37ec1a28e92a2ef0bdc1e18eeaa2eb37ec6a7856120a145ce3dd87010cc645728b8c7a907820d4c7f2516f8f6e159c3b08ee0a2db1ed417d870f1ffd45ae1ac8fe2a2d31e9c32382fb0f4e0d1c299905ca2cf4594138829b0f9145963dd856707f63f428b1cd4f1a6634ac7f74ef18eca3bc43db51619fe233c4799515f8bd217943e5515d8f76447c8985123a2461ec2757c0e901d636526f6cded03c60f04757515b8a4e3a928acd08905621ec28abc07700f235228aac527228614828a9cdab023e1eda797cf2f09fa14048a94f2f89f2140428184fd1e5e1f2a8a9c5e71a9d405e66e9006a03340643f69016a2a301dc03c9108a29f039c07290fea29b102c841514b814a028c3e4514985e237028a3c44d0892352a8a2c53b0a8639f2670cce91fae337c88f4e519ca21ef2693c5c50b92349c6705143888210f46a5514188b6117476e513f85e6370289ec6850f7e44ee10b867b0f7944e622787230ddd403680687fd201d44de6758cf51fc944d63d383430782380a899cd4f1c1615d42e751318f7640048048563225f0fe46a74d2fa01234bc76e512d87f241fa895c6670cd2352a894c55d20e1449e22185209f1b3e343da51258f6e0d148408cf920913bce3d585271de63f62891c35109de4486741884120f5447e35b86b91a9d44763d58ef31d71446e6b787a6a2333dd482b4f058f6240443f28f049d6f1eb475b8e12a22f110c38186faa063051c03c9030a22b041c08487c8a227045c8255111825a412a74fce9f0f7d443e3df82b12112443607380e51a91442e08d904aa21308541098d48a20f110c3848f34a20b0a8414c4ec79d8e1ef2778cef1054a1eea7c8c4431f2140c601780cb2061440e1c28fe2a20307bc32487b6a1ff055c0ac8d48a1fb19c43398d4aa1f715e48384dab9b5615a43da50f996a62d5474b8b3b163a2c9a87bc7b3086e149c7f950f5973e2ec26b6cb9316de35b2879cb4b16b9430e5918b3c9ebb2c8c59b50af95fe2c4a7b2cf6515d142ce56a8ae89ecf2b545774f699ed23d9a85bca371495378651b8a509bbf3dac5104ddb9416288285aca0b144d371e6e389faa177270c4ed4dd79bae275285ec9c313a942fe85c90bf169942e685c90bd167142e685c90bb164942e67d590b916293eae6cf8fab1601367e7b28d9f15d53d967b290b51bb6377c54e4f659eca2b5a85ad0b51bc242dc53150b5a16242d452650b1a16242cc51c50b19ed642c45114f6b9ed642bc5064f6b9b8e3dac4fe4dc79b9e371c4f44dcf9bae373c4eb4dd79bae3d744e24f4f831e17842f581891e9d397e3d9844d0a820e1c28a4e69889219a46aa840f07e639a2738c6010676354c25b83591ce135a629a8d690c8a1c4c3af87989b771e042004f618f2610826dfc7930639372e6e58dbe9ea7372c4ab8f531ec225aa6ebcdcb1bae36ec4ac50c1a182397a74dce9b218543c686090c2a1df2eec5e550ed97722f2a875cbbb179143a65dc8bc8a1cf2e645d550e597322ea2871cb671aed43865a28b58a1bf2d0c5ac50dd968a2d5a86dcb4316ad436658d8b30a1af2bd458550d595ee2c2a869caf7161943466e48ae09b3b295c6ce50cf94b23672866ca2f1485432e5168a42a19328bc5224dcd9406285a7b6cf6d13e536fe4ab8dd69b97372c6df892c9b9724a44a14de79822379a6eacc0f1bcd37766088c149b07303c60a50c7a18e27727b6d0c71eda277a6eccdd9138d431e8638d831bba37546e58dcd131d431e6ec89caa18b37644e44de79826379a6b3cc051acd397e5fa8e5ea1872fcc72f4fbd97e23ef274dcbd51d3543065e98e9a9b6f2f446db4f63979e))) (q (q (ReplayFast.packedGroup 6 0x4c168cc8099013e3b9a811c7b114363ec471bca25147549de3d582fb24ed3b167628e370f91327e8428c9f2045489608b813b24493ea65208fa91436289276fc2b11dbd4c0e1079110a6030bbc6e052ff84aa1f2297ec43921454bee51892a514654be61fe87aaa5ef2d4c5e292f596c62ed46dc92f3a56a2e92978c7bd04fe4212977c7bd04fe408a976c2570d761ef2975c5271fe136ae3ba874aa2a7454c6d587b4a0871edc81f87e120854b9665a8cb125ca1eca974c53f1f454b8697087baa23714a41a3905c9c3b387488d52e7a49e35646a652e58a4e450c82a52e389621d543a552e1a0da20f480052df9ab207046a652dd8166421296dc7551fe141c62be9070a5b3458492752d78e121bea91fc701247d4b4e96987b29eb33d643d752d5886e4012969c53d21ed3d662588f58a5a31ee41608deaa59f2b945818b051f4e2b4485952cda446418a647c3c1191d4b2e3da811d04e640ca964c7a91fae20bc7ee52c7825a444a962c7ab07f61c0c801509f80c6427a740c7bf05423a02961c7a706fa380a960c9511b954afe1c38441062644fa95ec7ad0e4a385c90f8e349fa31eec2ae8fd0a34335746a74ebf9d7e3fca935c7b924d62024941520d8c86193c3e54fb58f6e3a8c827519ba3363ed4906519b8f763ed45db90ef24f6466a8cec37b1fb142ae7da90ab233a2c2458c8b032341477e7da91dea5773ed48cd50c19f6a4302871d0ab21c535b68ce90ab1ad93a2e8558e8aa18b366c8624f69a3b23da26e9d1d91ba542c66cd8dbd216229426e8d1d91ba143468ec90d09bb3366c6ec50c79b36431a6cfcd9b23b236f46cf4f659b7a366c8ec8f649bbf366c6de8ddea17336f48ec8d9b21713eae6de8d9b23b23eac5894dd79b7a366c6eb52b99b7a366c8588a4a9b8f366c6de8dc69b9f366c6de8dce9b97366c6de8dca9ed7366c6de8f6b144d373692a8dcca1e33ed48784e9b9f6a3a6a6dbcfb51b6d3d8e7da8f62a1cf467487350e5a33a43926dcd0ab1b7135de8558b691aed4ade8ce8b94a56b46745cb4e7386fe0e046a54dab9b5639cc3db52b386fe0e046c9529d8a524a72958c7b31cbe15042278d4b070a3f4a7cfcf9f0f654abe05a9010a55b1edc6a592972557156c77052a986f2114c8a452a79f52281450752a58a0213f46a752a3825e06b2950c7af094e13bc6ba529f8f7a353c88f85751cf14a762a0844f0a414a6e3258ffc9c8704c472151e98af647a294cd04f10ae412294bc5fb0bfa352a94ac27f0166365290bc751242d4a4e80f87f31c994a4657c8f4f15f54a3e37186e720a94a363da802f20194a2e18b87250b894a2625e8e309c3b38743d75287828605246a452858f7e12f43ba8ff4a5071ee40ef81d0a5031e3489c4e678f6e077c7334f859f0a1ee293fc9650792258a7a9c7b7163e3a5c7a9527da23e40227afd0fd1ebe352a93dcbc5178e3b545d78bb2a4f31eac17792778a66400a93acbbd249e2efa939cdbd1b36373c7568dc71f8a2742938c18103061f22937c0b51f15396e3d98fd51fe60e1c72d526d9f662bb45678ad8a4d71ee40ef81d2a4d33ed45db920b21de3a6c7b192679ace3ef473f9256a0f341e44268fa2a4cb16542cc8d4aa4c71ee48319195029e455a930c2c30f7e1e343d9525f8b2e1bd292ec6bb04b21ef292dc7b9028e476e0f181cca3bb1c0437c51b18a4e1eba7afc7bb0ea23db62af8edca4ab366c4de92551ed946765c7913d1721366e3d58d9b0f5d3ed67da87bd17c246749164dbd8f5636f48568f5ea3b347643db91b123ba1ed2855cb6d16d6496485591db0f69496691187a6a4af305c6f352559bb2431a8bad1750f6d494e3de812f04fa42126c8cd910f7949463df82ad1d3d493e36a86d31a9d4936144827f0de5492e23880e1006e3a72924c5cb1e2a382a90ed21d20c9491e3dd83f90aba3b72671cce31996352a922c12f03e606d28d1d1a30f5938566a58eb1082238528c1d1830f61490e3ba877f210d46ae8d587b8a4833f946688fdea47f1eec3da8d4f2262158c69990469adf35bc1a3903aa2ef1e9c1e182f722ee48f64149058a30f1ec41a89186a2ef45dc3d34ea390563a8a91dcd311a56413a896d22b105244b291cc7a91a9e0c3477752378f5a1c8c18b8dc31a4d48d60f990a91c16473489952338f761ebc65f8cc307f244c468b8f32a46309fc137522f8f4e14cc17d8e44a38f07cc39191c6a45b1c8c3d6512d8f5e13b4896522b8f5e13b41fc8f329c7f1eac38783fb1c7d48a639183170b89489e7dc8d2b1ffd343e7f88d0f21014896095904aa447488c32881ed0f69488e32687b6a443337c66d905aa43f15ec6a5521d9a52419a90dc7b902a648660f98fa0a3531ed470591a91a9d472e3da8e0b2395468658b8b2d167e468290bc6651ff147268e490469f3b3e742e45215855e0a626d1c7ab090a0fd46d1882320e946d602f91b4a42733ac67a8fdaa42312146a7520f833a066c763520d976e43bc8cd920b978a2f1c7308bad176548262ac9070a40f0fec34b4ce799de339c7ed520593c203844f14e2f8f7a02bc1258e2ea4073f144e890bca4031ebc27783451b1547fe3d7853109d6424a7a9cb2716762d3a6c5c7af20fe20ec8404ea98f62382c7a18ea89b97372c6c58f52a3fb2b6457651fb93c2127c4f151f9977a1b545df51f7968e) (ReplayFast.packedGroup 6 0x39e44309064a343070431b91a09f9b1ecc2948fcca7bb1ecc2588fcc9e232be47888afaa7b74bec9c1cde31476293a97fcaf925fe2bea648cc911a9937967c981790b8931fe8398c7f207d4f563db834727a9378e9b18de29b3b4d8c8668a2b1b3a28fc8688a5321ae379474692b721b62bc48718b0721d22c649c192ba9ed34d8c7b453d9a6c63792867d363219d4f5e9b18d9c9b3f4d8c6cf4f65a6c63d927d5d3631f554f563db87551dc146868d08d4c9f3b09f47ce53d3975a1ef46e48bb5233643bc5d092bb173a3b545e253d18f72165c3da81dd1e3d31ce6978d171a9d31be6378c731eb54f3e05a8242a79b06d463d81aca7970dec2948520a6f732ec65b87ad062e4dea9e4c66f2665495e5938b4121c2438c87490f11ace495c73f8fbd1ec62f145da92f326824f1e5a990f9278b3ebc59951ed947e3ea47d891eca78719bc7c853c1a6261e3484353bf8f5e3d0c84953bda3ee3b4c6ac8ee6a7771ed47058f8d05f246329dcd2ed24ba3532952d2a50f5d4ede4f084a313c54ed68ea87ae9e2b1eb418b85411e294ece57c85eb15f54ec651e8a051bb54ebe5cd8ba0a5cf49749735323a34e4c8c8025181a302151c3d450f597822f0c76a8b9d21e941d683a882320094be697c87aea2eb33046629174a75b1ebc19f84b71fe14b9e97692e6a7570d647ef53758f6e189c9ba52f18f7a02d497853a9a3ce1c6c9c550a5869e42929d2d3a50f794e9e0428083201d4e96143938aa18f3bc41508ff69d9b3b343dd87030f554dc63d39371103e44d29b1ca5d26c6296a873d0e7218e4e8c4ec50c7a18e27ba9d1c9e113c627443fa89cea3cf479c9d0c71b0f794e7e1c09148a73b0b048d5539b8f760fec2b393999fde21bc76e539787960f446a753958f4e4e4e1bd87a8a61b113c986524186ba49029c8c4a7096212cc3d887bf055e0b04742538f8f56149c962538d8f6a09cc08c9032a7171ef41578e18a0db1eec836885920114e2625987aea70f0e141c38d4a9fc70cf47f15385a60e39aa633c6f9108a1bba6c8c7bd1b220a1c097880f204d31963da81dd023a319262ecc5d18ce407a9c1cb2b178a2cfc5da938196a64d04979537f8f7207cc9b94dad9b5a1ed29b9c7b9027a4dca9bec7791ad54dee3d68dc31d9537163d683171b89449e3c6853f06f6449a9bcc37b0a414dde5a78b511f5e2ccc7ae53758aca3ed2851ccb521454dce0ee9062a6e34dc43d34dc58f5a151c6e2537186860f04775536f978236da851cf7921454db63db8e97163e3d9c5848b1916562cfc5a9934125e62ed45e28e9b1ace47bc73f8fbd1b6e2f045d98ba126523d4c58b8b031f664b3a864c53f1fa544ee3de82ad22763642866d0cd219228c45198a29143a1fe450d536b8f761d4c76e53698f5e1d4c8b04cefa0b233bc82e4dd39cb23f5495ad3130f7d33861c283871b25459e7e79054995b32b48b351458f5245146704f959f2a1ef26bbcd77256943966bb90e49bc7378c6e950e7a18e27c295ad2b521cd372695a8ba69d173a2c5a58b609ba337448ec8dc915c54d9e6e88adea56f374456e4e8b9d164ada6dccb651b714d9674b87b71da6126424a8fa4a3cf1cac8f353638f5614dc3d753618966110c2939054a66f32fc99b5189996e46227afcf5f0f754a761bd929ca0ef41dc3de5125a24a1eba6d5c5f71b5536a66d487bca33b1ecc2a0919ca5134a243d951e98b2a47a29afc7b903e604f4830529581924a52896d12d0f5d33c62ce8cf0a39b07cc8e6535d86f614ec1e28fd6a6b709cc76687ab08863cd28add15b0f65456625887bf0966129c8ac5103895e0cfc8814e7b8cea1efc331867b1cf61eea7ccc7bd055e3e62954c59f2551385665d8e149d47051410792c6a5fb0c4497e52ff8bc23c442f591a09e3b2ef45df8f1d25fd4a6694c87b6a5274a4c3d64d319a561edc6988ea3247546368c687b4a6b3080c0968f36a6af12b41f8843d2035403680687b49e034c4c78087371dfd42ee86290baa0f341e43d84fed8ee23fb2913c709244d3ffe2b387011ffd4d5613b82750f914d4e3aa8feaa6a31dd47f5534f841e08446a4534d89623fa29a5c2f720894d26772904aa68f159c3b08614a68b0fc47f85343841a1ef290bc7bf0bee1dc490b534196c636e299fc3171d954cf689e86751fcd4cde99b87baa6770bec8569032a67317dc3df5337a23e0fe483653358f560bbc962533387e6406a954c3112551422e90e8d4ea46f1eb491b9228a1330cf484c51d1a3a21efa91bc579246d3ff63af8ffc99bb3374668908a9b571d542558daaa66338546a5532f8412082c6a453098f5e4c247f8530b8f561eec98592c5088e3be26c2d30b0f75385665b8cb3095238527e7cfcf1b0a1e9a8b6c56722d93c0e77c8f02a1c7438c872532d9daa1ef2995cb4f26534adc5af8e8aa64f1b2c5df5019a0321ec2908c48924214c9629f8520a64734546a75321989a312c8e287a724fe1ea293dc7bb17362e845db90ef21e2359c92b8e7f1f7a49ec7b1531f8a7e1ea298ec75d1ff946ce59f91b31b714c6e57d8af9031a4c667d387b4a62f2be44058afaa1e743cc6b65315862e1722989c2c30f714c4622a86790ddd4c3e2bf8e08a61b1ecc7e988371fe53bc677887ae9b531c6c6d4530b87f61c0c76e51899bde4622984c84d1e2d4c1e0a5859b0f69)) (q (ReplayFast.packedGroup 6 0x2d3ca6054c596664a4496f94b3960e436ca1c90e3165643a459f94b2a9873ab450854c1a6524f4aa5fc541267d52f67568ddaa3432d1c5a491f7234142be85992ff215d52ee56d8aeca34318f48d054b9960650fc5935077a39e41daa5bcb33145247b452993d9256e289451d90d515e2293c5838de328722b6486c94b595da42aaa59d2f725754c3629e930c9ea3357c7a854ada5e62fbca5654b1a7062b62a57ca4f1bc552b65da8bc521173d8c933504b8252412a655c2a9195606d28eec66323b941de83b908aa95743a4979919fa33e4aeaa54c25b04ba35327c6ce0b1f19529e17b8fb8a94b198ca52871b10964772a52c71b1e45528e89e94a19e461eeaa4fcdfb235a353c705885d0ac241a2a4ec1cd0f714ee65de93b9177d526e9f39160a3df2ca459d937723de2d3aa4cc4112665525e9c38d4b06263702a4ac6750f1a4b5e22192d6a907159c3809482a927524c3dd4f1b87da101480d4f139e263c6aa49c76122e536fe6df8306a923149c3d7548f8ebe52363ad87caa9174e1c7cf54899a96521e1ac91029f3f15047cf884f1fa952162b387010ec23b7291bc7a90f5a48dc18b865727554b8e33a878d0ee24b8aa41c3f90d2d520685990aea0e3156c838547fa006338c984547d8bc24d8aa3dc62b253151e63da81e3206551de2b28696a69b1efc3aa934ca8eb3ba4a1a4fbda7ea1efa7abc7af0ec23d5a822ca31208a28ca892d1251a9d42e63d9878d088612c482a53fda7fa42e45998faf21e543d65d68ba321ea2ecc7de547395f2457c57d547185ea0f0c84a52098ae24822793cf271a954b5e2cb92d6a24f12f48934f279aa23c9a7decbc71f7951be2ba85e10b8d51b627c87caa8d71ecc9f38fcca8d3323c84a54678ace3c627f1c4bb1fc551963b587caa8c7518c3d751178cc6445aa31c76128bd5186a0787baa8bf0fec984545d8f56122417a8ef6a8b74e2482a4e5190823942a2cccd71c0535fe1a387611afd36a66d487bca8af488c7355455889610349e44fe386b63f8aa29c37b0f5143ee2af90faa2df0d1c8b75451a08a3532a27c7b30f1a3f32a26c7b30f1a3e7aa25c7010b2e1bea6b5c6591ad539466608cc51ca148e6660923899e733cc705536f978a2ecc9b79266a5bf2d1c5a491f725be3b4aa03c7bb0aca501aa24c55f1dc134a66949362a88f124c24d8d4ea88b20c47f04e518f7a447c8358e510aea102c6a752379dd248da85fcc8f1c0536a63bd8da89b37102c7284f8da31a0bdc7c64dbd9ab6353a91bc7ad062e195c674923699f334b467c8d4e9fcb3f946a752ad896a12dc9564f659eca42ba8eccb47037e2d226b6c6bf0d861f2aa1bc7bd286e352a9b1c5cb104e173a8a4c3132291504e2f08d4ea75f1efc14d82a7210d47be74b8b1c9cff13bc27691b90bbe353a7decdb71d363ef46b38e7f23dd43d63de8bad176643d28efcfbd1cfd495e14d829d0f913af675e9256a7a73af49e9519b9d7a37248cd91df275d4db675e8b0f26d94ff658793fd28264d8c6b691d91b7a366c85f8b5c9b3b2c3c75e8d9ca4f73af493d54439d7a466a934cebd24d142ae5878ebd215549cea0993fd24e5510675e91dea5773af495d50af961e42ba858d3fd282642c286ccb0f21b13a365878e8c9ecb4ff4a098f649bbf4ff4a098ddea1732c3ca0993fd26c642e26ebd3fd1bad4ae69fe94132571371e9fe94131b8d373e9fe8dce9b974ff46e54eada8263ab27b5d41327fa3daa6e6d4131b994956a099255140628626b3cebd1acd39fe75e8e7ea87f2c3c58b543da8262802a1dd41313fd50e65878b189d13113c380878d0cd6165c744516f8c8e45ba7f2c5752266209c2e54ea79d4e3f92a1bceb10822419aa1ac65706261712708c7bf05360aa48435221a44237ec6a78d2b20a13c6e78d8e111c8d50ce3df90870fee3f9aa18c37b191e0e7a6fecd0f1bf950be69694189c9734b4725519789da465a7d5c6572451367ea098b0f27fa367c85794231f55499e75e8e9b24cd4ee69dc8d5b249d50b69f3915a9ac335843e4542b85664bc2693c31719d2349a846c7ad062e1c8c8464de19bc2378aa14cd711d95509e380866b0de13dbe0fc8f6ea84b44f47589084a8474c5c5724ebd9d7a508c3de8bff0efa300275ecebd0f61508e5ff82b518013ea65158fa8a843380c4108df8a83f0dec3d451bf9a2e46fa822c4f302061ec26c7c7b51b1e337c4329044a83b3f3c3d48f2b06f61e9a725c4c71f92417466b8e4aa8374c4c82a54199fe2392c840541799f63fc2a0ac7b70ac24fdaa09c9f5271227da953c7b1143a28a495354118f7e0a847f3540f8f7e0ac49f44e818f7e0b0474053e98f7e4fa4844540d823a4cbc6289032a8174bcc5da4e6f8f7e0ac47374e8f8e123a3aa04c44f1f81501e3dd86b7200136263dd811d1b1142de85b8f68a15b42b43d54c8d991a325478254058f761adc97054039462040451954018f724184404905ea7ff488c83152c1a5824ff64928fcf124d4ec65088a2527614e269c487b2a7f70ac414a53f9a56e2bc29fbc7b70c8e0d1c78c53f58542081c74087f7210d4fce16087b8a7e316742cf8d4aa7df35249f6c06303594fae3dd870120014fa64088efea7cf12b42578d4aa7cb1ee4160937ea7c71c7433186f4a5bb1ef4884812f25b94f8628083411e2d406e22a901aa7bf) (ReplayFast.packedGroup 6 0x50e2a80d32921c25402ac2c7bf04020ab471355839f4e2b42a5ac7b5159e3e9c56c8b07287252d2a5bcae514361ec43da8acf296d56068fe90aaaaff1eb43d887bd0826473c832cfa320ca420aabecae51f4e5202832cceb20c939fe2ee8e7ea94344f4a504d619692070c6b0519983b64662abdccbd1da5528e9f494a32111528610094a0aaf3078c9af5023941e408a7d5c5791f554e065ce87bb21ba2d048719380a43b39cc7e65065a0ca48748bd8d4ea7ab191c9ea4de78f0e14ac7f94d679ace379aa20cb2716814e069c094409c8b1e9c72282f71fc955de8748b2725762d0497b4f0fa71212c4844556baad61ebaab6ce0b2ad946067788755286545f63d8853d094e45f29d5c7ad0f520c5c32b93ab23023c3c9c34ea18cae3a82abac76128f54a2e2bf865725154eae2a08449228e4e1c9d55573862a4e7aab8ce0b1fc951ee1a2947a99db33b46739298a267382c899830d1c1d55be9b38af0aadb0c3c2e5556b868e14a4687517d8f62101c276917caad320cc741551fa1c6547aab3cbef23355596253919721254c261a38529261142d685a94ecaac70394700529f81ce38026eac4a7232e135a6c1cd831ba939463de8e51253d55863d984a70a7a3f629f6c2b127d945f6741883322f9557e81194aea72f25949cb8962aabb123c24887caaab71e9c32382f1223555664098fe69aff1ebc25685291afd555e33690faaaab14a48ce55539b9642f2aa8caf12a9f2c1ca1e514b92ca452c4b1554d8cde12e41f784032035552e25393caaa930ab484453b3a99650fc9d990b325f642daaa3cb4116a555163d685411f560c5c2bc8ecb1a06522aa27c4b12566513a86cc7a91f9e3e7a986c4a72619414641690509fc70dfc7f14dd1977a4b9c5df544793c2511c4f1508b9b9249ec5da8e61178a43bc8454e878f7207cc7434e4b8f6e131472552dd987e30ec96e51278a5a449a78dc679095a3c6a8a4c59906f24522867d0cf1ba14f5e9eb8dd0a1a3433c8684ddda7ae43426b3cd671bb9360e6b38d82a87350e486c5543a8722cb2a1ed4391655439e873943ca7b329549ec543b93da50eaaa0c2b50f7a1df415b87b0a81b50343da5221a4421eda777ceef0f7d432686487b29f1b3e343da548ba9161ecaa7dd4fb0f7154fe9c49054a347115c8d15531aa621ee29d8d3b10f65369e6d387b8aa1f543c3dc550baa161ecaa7bd4f70f6551c6a3887a69f3f3e7c3d954958e36525287dc5f521f550aea1587bca7eb4fd43df53fba7f61efa8baccc722e94e769ce87b8a14732c4851533799864cdaa9ec1bb056607cc030812f036d46266589188a9a7534c3d954998cd25262a7ad4f50f6551562549454a2df45bc3db5421a8421e9a9efd3df0f79363e66b8d8ea57f166495f5295a52a1eb2678c5fb19e14d769ae87a89b6b4be46da51efa3de3d4a7b4d2f324f5530686e90e329815466a8c8f68aa671ee490c81552a655476758951ca3471eb418a853d234553065938b4116a6430ca605029a0521eeaa9dc44f276154e629e94f4aa6f1044974553587e65482a75c96512c653ac8e25533829e3222a98c1df23294c7e98f94f4aa5f194c3e54d6d9ada2efa974c7b106ba4ba2a96c5eb1a9d54ae07280e7250d4c76325931ca5734ae47b455298a5e149473e54a9a9522ef2a93ca47295d549629e9523894e14826f1cf5b18f240429d8c53d094e3f4aa76d4ed276148de3d687a90a8248da858d0b11bc5446e88d87a6a9ef129ca7b55218f761c042b38edc9ddf0a84a1954758afe51d2a22c7a9191e5114777546d946228cc785946caa3f4d04a55cbad0f7a1eec5cd8ed52955467e874919eaa3b4fc48388d4aaa374cbca194ead9d5a42d2a8cca052571545e33187baaa2b1ec43bd835d0a8e104c83c54e1a9c2533aa89cdb926524bcc5d094429ac347646b08fa4aa233afc41c941aa87f2c14a1f54e18e02115422b93f129c1534e1bd853f29a5543e09e9218aa1b3bb47f9550b86f63e7aa84c5a32a0f16849f355058d121a1ca635125a5e65102a76d4ed1475540687c93412a014ab63d78d2d255a343c89255038f72077483055019aee466a8edd1db0f714dee3d6854726f535764b289631aba4712a7fc53b29e953f677882a11dc153ee8f29218a193129c86454f98a5239cca0d50c9a70e4322881c357220550be77882a1285d53d6a7a9056a9ef14a4a6994f590963f62a79ceb11f7d53c63aa87bea9df1df43b993e8a96f3e9ca5b54ed9f622872a75cd5f272d51f62ba947c9e5f28c47978a32a9d328c4519945182025142897d12f19ed32263df940f221e039c644529f998e3304662929e99fb33f47f852cf9b922ed2815c37b0f5136ce7c98db2a93312a4a4c5029a0522044815541395f22bec9d99412a8b3516482e5317a87e4c5c96754e795da532aa72d31f1f9e3f4aa71cfcf1fa5538677c94c6a6f710349bd54df968e2d24a6ec1bf03861f22a5acae51f4e52d2a6dc9d1019e273a694cd331a51536604e9304a9af1ee40f191512939535652993d8a9a7129c2949056a9a327aca1d54cf8de621c43774dc39df2370c37b54cd84b24a42a65cb03287d476e09e91da9abb35749cb54c9a21e1ec290cd2190f714c1e98387b89f1b191c7c654c78dea212c37c51dd8e02198c8ee884b0de952962cb94a4a95352a45df54c1a682)))) (q (q (q (ReplayFast.packedGroup 6 0x4dbe3de8bad1daa4dbab1fd63f0f5d536636f85c8a60b4c14a6c80971dcd591e3d5964587e249dab21c7b703be01648394ffb90423feab20cd4d01c235cab1fc3411f6d4e7e2cf8d7b273d51d638d9474ab17562c3d9563d8f6614a49f39596ac5758ac3de563ba2a640eab1cc0312059317e7c58c5f1b2958de7ea884f1fa536666cc86f2a74344f410382012742497ab19d6330f7d58d638187aaa14304b485055b3ab661eaab19d35110e64a127fcc4b10ea63fe29b4c7af09621ebc1fd852726d14d269a48d489eb338747ac56318e36394ab17c3fb0ea64022b16d5990f6558ae09293a4a3d7110c8f55629978a2ed497993412c4f3a5c5a955e5abca1ebab12c7b7022e40ea964c7a9270e4b22b11cef10ea650ca7e6c7b306f63f32b10c4510f65587e721857f035d58760cd8b46ac370b043dc50f78f6612c487b56199ed652bab0bcb5126515856070901eac2738748d88ff0a5b74b6c3d7536b87f64daa651cc7f194558467aa87bcac1f45848df8d4e99af335c3df4d9990ea1bc27afcf5f0bda36628f6ca0f254e28ac8f6545f8f5e14cca2f560d891a03743d6560b9f9e3922b04d0a920bd36b63248daca9db3ba4a4b53cd83e604bc9e64c979f260c5c64b4f6ba58243144ec94d114223daca7687aeac0f1ef4096820f285558165e296039ec6499a6d1c7ab086e368ab00c7030de157fe70e8059253135866b08b46abfb499487d54b595ca4d9ca5a534b8bb24d2aafdccc105ee50c26b6cd6d177957e63d386471d8555f6567957ca4cf3a6c93391df2b32360aadfd13d0402548292cc1e924b148164f089e30f563f143d692052b7d4b2e3da81dd259557de3dc915703be39aaafac5970e3656eaaf3d5e70f7157ce0d895e1a1521712ae2d2f32b8956ee2bf86570b89422e5d7908b0f794e6e6b88e43210957a6af481530f715746ae887ba9ebf46e42f78d9899af0abc71355e9abd21efc3d7852719ae42e272dd1432b3537c63d3864705f6416a66bc7a92bd21efc3d7852719ae0e1441c8df10bf6450c72d4df199c24d327bdc7b1016a3deaaf8c2fb1ded57a63dc95e90f5e129c3d884b1271257c4160940ea75b156c8e4551d9bde5472ae2cbb521e957a666b84432bd21e9c29695c4992f325c6ca5293815a4a4aaf8c7a90f5e149c3dd876107f657c49d68df1088210f43818f5e9be31ebcaf88cd72b35548e29f9522abe31ee43df87bb0f5e1d841fd8527058257c489e820d0432086c6f887bd27361ed4add87a7068e3d5c38195e0abe31ebc29391591eae0d1c90c87a6a8d3469c73655e186f61eec3b083fb1dba57842af946905de4f9a8a0c55f228150163dd8565280957be03195a8abdb1eec38186632bc157ae74690daabd31ee41609218ab7707ccadd517b9a2e55a48bd55e7a2ae39aaaf2c33f1ead578e29383fb200957863dd83f70d7233daaefc1091edd57761a28dd499af335c3dc55db85e64632aecc7bb0f5e518c1fd8761068a33dc697932299af335c3c687beabaf1d5474955d58a763e02ae9c7af2712572a66bccd70f5145b63da864722da1ed266bc78d19ae081c3dd87032b32486c3d38cd702a608343de852d1d0e3f3ca3882070f7607cc831922326e244f473687610f5d57463b0939aab9f157c6c254c99bda42a483155b98f5e0fd48028d1321253d3665f95cd87ea559266bc1532b32335c14195cd0f5e3d3490d8e871f9e45a43da827304de032cadc94c8ab9b56643dd921b0f4e14b43d791592b970d1c7ab4e6d8f76447c80494071cd949e693c8d4aab934c8c8044c97992e40baa34c7a70a5a51a29cdc7bb0e1e4e6a88bcee9222d3fae3df84b10eaa3faaae1c2b32b85571e7ee88391fb5570e09793ce99af110c66b87a8ab8314b4ae04cd799ae570c3df959b0f5d5716a299054a6f314b49bc55c399ae1e343df53518f7e12f49a852ef8f7a02d497755c19ce64152adfc0dd1a994d4e3df84b126a5335e66b81530f7149c607c9270ab7b35346f4803502f956ae25387b0ab77455c0f181d699af1ebc29391530f720b040f992191d0e418c3d38fcf24460d1c8b48fc920ba1ed466b95bb227a083410387bd0f761ea43b08ded2b5556ee3dc81f320c6058c3d783470a4e0a0c8ac826f1eae3bcc88e87a901961eec29f878d023253229a2c4ad268941467498dfb20a156e6253853f1de552266f79488ab6f129c29f8fd8ab3f032cacf51c9a3921ed2adac5271d7d56ce4de9202ab6314e47f9529381ba4a4a993d327177956be3dd83f70d72402a7b4cb29173647bc59d932916aa4d048728f68ab5b1ef41569252ab57447c9704f6f85563dba760cec120dd56a63d882af016a3d6a957c7b1055e4abaad3d3e720a956965078e379c6e52ba901d0bb29a2480ca1d4f718a7e3dc2ad1c2b11c4d4b763de82ad25b956860658d48ab3f03246a4559d807240c2acdc4b10a4e565a8e6c5d9239942d65028a0f216a1ebaaccd3130f1a1efa7f5cfeb10ee3fa2acbd05510723fca984d3090f5d565651d93d8ab274cbc3dd5591a27a1bba6d9d06b108239e2a9bc7b10ef654daaa8d2b72aa136fe6df8db2a96b2bc4a5a558f997e0fe46ea558d8e02165ca6350598f4e0bdc1e19058a96b2ccca5a555b8f4e0e04aad558b86f653da890d1210f6152de50794b6ab134d047d78b52a7ef21a49fb5587960e) (ReplayFast.packedGroup 6 0x483482c4fd78f523f5c7ee8d7d190d3a1674287beac5f1eec3d787530f561c0cb4585272c5d5b4e19d8f78a267165c89956999be61efa707c30d1c1d317e3d880b518be4abcad48c792d315b4629494209ff734cc7fd56cbad961eb2b67c6e30dce552a6f0cde10f555b363c687be99ab33542e7507b8f6214fc1ae907aa25b129c89656cb850e3652b64c7ab05f6401aa13c78d284d5b1e3df82af21114c7624f87aa9a87158c6a754378ef63f8ca1b5529aa5239f489a8d4326394776983813d23b95b161309032ac83590470956c39f26479c23c8d94a003400441f900aac9f1ea42bb964ea9331154a4c4d6b8eee150c38c8d6aad2b5a543df4c6d8f6e1ed408e8811281a31b483956c19dd25a1a648cc911e095afea0194ea9f5b500c7d692fa9c4b191c712533fa67e1eb2a10c34128415af61a08d4ea4ef1eac8a1870f07f649da702c2a11c093d4699091fb1ea248126e3c2732461452622b9148a2d71a0c6c98e4f22d53fb615082b105314b360f992ccac8f1eac21e96469c1b38347f64de185f6400a85ac7bd222208948e05203a4e628146ed92c1240642d43d78de11b8e411497d8d5f24094d169a287aead7707cc83156b985e23ffa7cac7b1016a3e528eed1dd0f695ade3878fee9a131ebc29395e4a11735dc8454d059a0a3422932cd4b24ca55ca91fd23f0f753ae63d984431d715ad635d906c9a13342479956b399d23f5c66f8d4eabdf57bc3d856b187f659f2b57c7b30886566a9d9caed29964ecc57d56a3a95e28ec82296a29cb7396c3d956ad976a43acb02536f976a4dba6d0c30d1b42571ab55c2c10f71500685494009ee31ea432b8f70ad5315043d456a7a65e3524825c119209538161568e049f471ecc29493e7283533ae38d87230f7a1eb40968e189d0b0ab47425083a10633ac7d14df18f4e45a42998347106a37c2b52d5970f515a8e7d892fb0f623564a018d4cad431eec3318d849c9b0d1482950718cee41c27f2d123229a3aa47f24f8b8f5a3e2c3ef8e4c99031ecc221853f2b6b129cada54918f664e24a48959698ef31dc64090149b7b47ec6de920498bb1eb414280b518b94c9625e9324ad3f110c3d94db39b661ef2b4ec71b1dd21bd2811c7af140a408ab4dd389096237fa657c7b1081a14f48cb9568ad2b19acb4a4ca98f5e1d541a39080993332646548caf0f915a6664880af1a993de63d587bb07f61c0cb458f792b913aee3d89541055a3aec83c5697ad2e1efa8c1d1831c155a5e87e96958ea63fdab49d18323594d4677882a126a15a466c987bea6d71c3c9b5568f9ae24f229cacfcf0f7252740ef93949c1f176470751e18bb24782b46c2c12c455a2e3dd83fb0e0634baa8bc7bf0542080466b4ecd9d9a366437d82732a2d3706176830b1b8158be9b483fb264658bab44d5e90f554aee6259290aa3f2e6c5a090e12c4e547ab14cb271682438487190e92c524aeab43c6752d0b1c6c3775683827a4c3a7fac2351b294dae9b587ba9fdb1dc47f688511fe94ecea6593b30bc22be2b40d3292cff3a5c5a7513f888244faaabc5a12aad55663df95591dfd59f63d59143200559ee29e8ea4acf31e346c991eaacef12c42949118a7df0acc9f75675abd21eaa70bc7ad062e1c9470b526f8f5a09fc9374ffb8f6a3fec82352cb8f6a051c965567386f61ea2b38d0ad1bf14fd63df82c127e959be3df929726993bf63df8e4f1df949ce93987aaacdb331466193970f5159ae1bd83430c8e0f04b34c2fb0a5a0e7a7b5ce0b1c1d42c687389bd1bb136be8568dae9b631e9c6c08db0aa8b55143d95469a8d21eaa725c4c91c955766aec87aaa0a341443db4dc79b8e42c2a76cd7b29d9371e6e38f6aac33371cb0c55fb997e57eaadcd5b90f555706ae087b2aadb32fcab655a3ab461efaac7ccc72b1d5596ab287aea43b48743d9531f9f9e4c7aa41c76129053fa63df82c1211159662589658ac8b32ecb225475996251d29cfccb1273d3d668d88f58ac5f58bc3dd534ba6961ed28bdcd0b22f5570e14395c2ab37566c3d95293a5261eb27b8cf710f51528610694a0aae71134ab95555aaaa1eca94fd29f0f7d558eab187bea8f751ec3db5549aa921efa6f3cde70f654f569ea87b6aaeb55d43db544fa89e1ecaaa5c53f2a9554eea9d87b2a61b4c343d950718bea41c2971c5f725c53fde3df8ff710da3fa2b1bd6370f6555a63d895692105571eae387a8ab2f565c3d954e3ab32538a7f1c5f91fc5521e2fc94869dc749647715203a4061eaa7f6cfed0f7d3ace65a8cbb0f7e1dc47594c49989231149024c4b989e312c90256678f6612c42949596accb1ef4adf8f98a42733a490985050a224202b31cad10b5a2b3ab30c43b1e59321e7ba853f1eb544963dd8b9d224938668f3871b0f7a0acc70c544b8e36512a62cc7bd05663b2264ecc9d18b2321ab2fc7bb0cca1d4c8ae4f45aa823d12b2ec7b30a4e456482a4c919f16317c648565b8e0639b2b27cc8f2c9d59663c6929ca04b1ef481287f1204139d63d5870905f639d2b2bcd7b1a964fc49c3913ea6df1eec5cd936eac8b1eac7bc87092c8931d62518ef698fb31f463a901498f7320c63d9014acab195c3d456538b56382c2d48ceeaca3454c839564f8c3218747ee536f97424dbab26c7a9191e353c1a98fdcac9712c43a98ff6ac931eac296933b2005)) (q (ReplayFast.packedGroup 6 0x49cc50852c1a58242ea862d2c12189372e6e590baa0ef41dc3de575f8e1e5d7a620cc41269d317e62f87aca427339c9094e4b898e392a888cc4122215b9eb7387a6a79712b49e55707ae0e1efa706ce0d0f7d435686a87b89b8f07fc6e355b5ab6a1eca710ce212d4d50b6a1687b2995f12b465755cbab961ebaa33d4670f6d3bee77d87bcae235c443d4534ba6961ed29c6c157271937ce6f987beabbf0a2caef4e259c4a1ed2b25d64b0f7d412e09d904aa6d74dac3dd544b8cc6512a75dc2b11d753fe67fc87beaadb32f4ab64c7798ee1eca852c5f92149348e69187b29d4f3a9c3d4523da47a1e9ab86d70d0f7d35ae3c58d6aa0e316748385475996651d29cfccb5273d32de65b9644a2f745ec3d855738b3255ca952ccbf254956ce96095b3258243148738a15148e5d3c9eb94d5140a47b2781d3f11e055d8625784ad27e15d7e1fd911f0ace1d8434b575d889e542ab58c7ab0a4e5ac2992c78d19c24c92b89d0cd2e255d6e2cb9280aeb353549eb5713ae264f5ababc7231e45428e2d190a2adbb5b743d657559b964312ba9c7bb1df23e42ba8c78d0cd63e42851c31321453eb605a8d90a76f1ec450d8fb12dc531268228c49276e3eb2ba7d255142a4332ba6ce4f25095d2e3d9958b8a7e562aba4d4751dd21c6c75886eeae8f57a43d55745abde4422ba1c7ad08925d0a67ec7af2cce0d1c2948cfca223442488857438f5a385e2a08e16a58749649615227a99650fc9488c4b2a314b6e3d7834725b5396e3d5873b0bfa17ec3d48e5b0f5d55f6abe87b4a24b25941e98962a3672e7486e90e323664492677c7ab0f6a1e9c6778e75244e353a63bc5272171317698287ad0f62042405a8c5d18ee3b9a83ad0750f55328e3dd87b50f6e047465151eba3d61ed28d8d1b10f555d0678d8d4aaaf355e43dc573f875a0eac2e250ff8f724e748a790fea40f50243da5739a4b2417a9bbd0c326ed344689e86752d3147a63d984572ccd48b63d991472aa937166e287aca7534ea49164d2388861e34acd54678ec2519a935c7b903e649aab5fcb331ea54ed66c090029edb1eec3b08f6cae3b5c743df4efb855a3bea95cd0b725724ed4b5f567f963e1edc861967ea1f7199c87d8d2323d1335666a85c4adcf1ed417b8d8f20b536f63d7834528c533be3d382fb19dd448e3d884a70a7e448a976cbbd177e1b4c9768dbd0f554c5e98b94ca9dbf586c76f573d8f5e5cf43d985270f555cf6b9e96e70f655cf6b9e8f570f555cee3c587891e255cf63d78761028e1ed437183452e7a1ecc3c587892e763c4c7058f331a22520ab9dc2c50dd21b7c36d973b2e7a1ecc3d78761028e1ed42b386e32e72481c3d5573d8f665b9eb9d87af04d605640ab84a72dce1ec2b9dc78d0f655ce60a387b50ace411c3d783450ec209ac0ac815702a646fcb7387b10f524c7c7718f3ca0ff1ebc83f8ff10a563c4ab9bc213041252aab9ac529068e50c2621cc43187630fc3df8ee52dcd5cce33687af1df242ce9f38d08a87f532ca1f942321653dbe0848f6ea79711249e557318f7a04ac9d256338f7e1804b19572f8cc63cb287fc15721fe455c02c8ed6a697191c9a5572d8d6641bab95c7711ff15ca63a99558a4f72e6c5d0927b2b32510a775c147058209baad6ce430af650aa9a1d3432b5948f691e8eeaae4f4e24aaa87aeacfb1eac65a8cb10e1e0bccb3e57259f9e3f4a952ccc725495c8e5a3863316913cc63d785331e615c868f3827f299d4d4e3df85f726a55c7e2fb8fe6ae3b0834b6356ada5e65ab29b7cbad21d24dbab8dc7bb1cde1eda7ffcfff0f695c663358f34ae2f3bc482457158f5a273c7e296f6ae2747b4a6a4c7398e633dab88c3c70caa3f72b6bd6d70f7952fea5f87acae1f1ee492c9194ae1b3bfc40a8e26ae0f44346ff534f84fe4d3c09682429edf0a2c7b750a78f7e084c85350d583be579ab42c7bf2ab23f9c3de913d040e5a12869d0d321aa508c57853f3a7e65c1ab85ca0523d950de2cb87bd0afe41c4a1b57099fc654726e2c7251b895c1e8549022a17b4b0485e570586ba195c1df5703816a5b2ab80c529068e1d84ac74e3ba90e3ba471d56ff9e8a48aab7ec59723593dae9838f6b0f6952ce95b90d715e23a34a5956fb8f76158c35b9000adf33d0c89055a5943a281452395a4a0471ee487f8fa0aa4f549c8869022adef2764a6856f58f724a1cb79c1e32bcd5bc652394d4a00340043dd56efa27a39ac1358723298d37ce1608df2addb56646cb5203a4062b62aefc2bf2bbd4e669cc87ba9edb1eec3338f6ca71b1ed40f1938ca67f1efc16093e8a333079c8cc5025862e196c3948e34add71ebcb7587b31f9e1ea43d68079204a12c4227944c9c77195c71d9488a04b1eb42a087bd056607fc3df96e70582055c09693032866089422790251b0e479c6b8933eadd71ecc7e780790f7a07fcb0396e70f5e1eac29390b8add31ecc2a08ea4adcf1efc160910d1be5489e3da82fb244d5b963d9853f29e94b763de828725b95b8e5148a3eadc31b2436787caabe31c24af84c8395ca3e9ca734c7998f2320c0d856df93c2278c24b849d0f955b76391933ea3bb054c8ee56c18f1a5b026ded3b71b795b066bd96c0a5ff4bfca655239997a48e2b6dc347073d48e665f9238ada3323cb6856d982a64b327fac2331fe95b5e88f8db2adab) (ReplayFast.packedGroup 6 0x5adc3dd55ff8a4e4afc9a28d4a9d4b3f3c7524da38f56149c6d14d1d8f5e12c496d502d8f6612c4aaa53058f521ebc69187aa99471ed43dd87b70542077465156d1ada21e9a66ad0b718925462635cadb1ecd371e0a680cb1b8d590e3dc814703c6590a9bbd3772cfd40863de902710264082b21c7b90582579a920c53f24815ca67789728a79f09fc9e75621819a58843d65319977a1b445df51ef966647ba788cf1126314a163df85ff25094326ac39423287144761bd911ca9ff0dec29294fea12f01dc8d54ed7a5825c544df4e7783c639daa81d5030f715d8e4e7976298b7553ca1e9423a8462bb2631cc6318b6407a768cb1d0c0e2c7a69dc7af0f6e0d1c3aa82f705e24ab2ac4d0e32156467c599958925e54dc63d3837b26e136263d487bd0f660acc7d687ad089e07fc9298d710a825b7297cd2f907f61eec1508d88a7471eac3878de0a9a3364c9404c679dd2319a8f5d307027a47aa960d2c129a250ec9d190bcaee31ecc2278f9ea36b050ca95930703c64a1c8ab8d53236a5dc43de82af0f665a7c93087af1a7602d43d48ed1227a3b5c32b909721924c1ca95813d028e4a1c0a19157236a5dc43de82af0f665a7c69d80b524c20afc15e81c7148e2d6c3d48ed11dae425c89e8a050f5e2f340f19643230a1eac2938c811a46544450e8bef211e545c4a88ef1053631acbaa90e7163a3bc425687bd1cc2195c89e95b3055e2b9498d90d71d1a335477884ad1dce088c98282250062062c81e902d0c5a4afc9f38def1a3a57fc7da903499ab3b1c7cc8e4323ce5c8492685cf19aa50d45ce96631bde5dac8f68a0f29aa28949fc954f29fa532c5768ad9270628cc97d84c3247531ae92b91151eb64abc6358c99193603f404a8f7d1e2e00c40b0815d25f20fec81450c98f7619bc3368ef92e4243249c394970626327c7cc9637215a3f5c7ba8c87071a4abc6358c95238640d2814cee72051425e22187aa9daf3b44a9592870286455cbb887b32d3e071c69d87a90f7a427c0318ed7212e3874a8684430f555436a9587bd016a0abc0318c87227a1ebc15e82bf24c2354cb1b8ce1070e423c77c8ef10f764614a8684a727ce57bc0838d251a3a53748274ed18f663b4422187aa9da31ecc0a3969f24c23b449ad8d452ee21ef41578d3b016a461498391392a564a1c0a19157057a1ea43d791b503c61bbc79a91e71f323b9c12380311dda5444258908f044a1eac384902d18d231840c59115203d3b460a387b32d3e49843dd8f910f5535163d981472d3e4984bb887bd04021eec7c887aaa9fb2c743db8baf1d7934ee3d7969f038e051c93087b32ee21ef4943952b0286455c09e93070f5a1c8c89c844f299e1bcc3dd96430f521eb422787231aa615047cf94bf1e2a55148468ce1070e340c9f68d3b2b0a545c6a580631dae390c7788d251a3a425c70e9229209e53f432d8d451da15a7eb4f87aaa42b28143d79383295e3ec450e94bcad3f1eccbb887bd028e54acb4f97510f76080490a87af1de2149c2588e310f5e1ecc25897710f7a4a1ca95814322ae3dd476b8e1d18d6362c26c95a90f5a15043d4569f8f5e078c0a19157028e1ecc09e97710f7a0abca959089227a4fa43dd8f9120be42a43c493072d3e3cb439187ad0e061c5c3908eff1de24a1c6c2968b1de21eec1fd90090a4e479c6a98fdf0f7a02d415791b5197e32f497390271c8637d428585110f520c34b5985cc9beb3ccc6fa8d4120721ea46be8da09fbf583c25687a91fbe0c4c6a5855f213e1eda7efd60f0a22142c9098fdf1a9e35f468b976520713cb69f490890f7644f47965771a60e051cbb887bb0e365b043d555a39de21d4c77f56c1ad3e5cbabb8c7b3250e052409e81470e3654ac0a191571aa64c1c3d584432ee232cc65a96c12b465dc465a8147250e354c65996c12a56071ca0755a3ab4651d43d455a3a7da0ac40318ed71912390c3d78e1d2b32394c377913d2b463bc4bba97770f5e149c65a8cb308861ea480c8313070e53b47048dd308be195432d853b1e2e140c8d257778f5a522c3d457758f5e129cada84d91b155dce25392d2aee3051c3d592870e36354ca9593071d625dc463356438f6e04741509642aee349843c6940eaedf56e48b094779a9e447ca3b4e778062403263ac2f918e948369068e76aedb1ea44a8927f1bad5dae4de8dcaaa0707cc09e9502aed326f493954b78f621ebc5028fb1296d475e38791d6a4231edc3b0904ea5470ab495156b18f561c3cb5852eba10e1ebc77883fb25d5578eaf187aa9f873f0c9085767a69e4a9abb2ce1d1e2d38de85e94bc9ed352047b456b185e65ac273fce7f232d517e3d783470ec2517a7d6cfad0f793f4e2278fd29ff355041578ff8abfb57f46a54c4b95a21ed4aa7943d25222bb4625940315b2530c71b4dcb9b965344a1d93a32aa55d8ebaa89d928765c544df9552a7ef4fdc3db53d78f761eac9c78d8522df0bcc77c53f78ace1d849fb916eae273734b8957599bb64d3c86692a72eb154a6a9487a6a47f48fc3da4cfd99fa1eca7cacf950f7950f6584943caa872c24aa15439961250e2869cb072a854d9e9b390d2ae9f4d9c57952b7a56e434ab22d2b715e54f6651e93d8a95f28f4a5750b1a162284ab53d0b1142949568589254a1cf439c509534fa1ce28526edd0e724a949ce9398ddaa177))) (q (q (ReplayFast.packedGroup 6 0x4152711c7ab07f6388aa73cae529cd3c963d587a91a461efc29487b91b221edc3da87a90a7e1ec4792844326fe0ec469183a9061a254438194570e364fd433182b1143a11dc4e897552ed628145078a2517de4954b5390cd15a25d9c868853b0a862b9458f8b5b1eea3e4c4de95532b2a4adc9fc8e8d26b614a43dc87b52056110c9bf8d230e364fd4331870307f63ae43c486e91e7e59241368ca0ac931ed40a386630e060fec0ee85292c920984650535b979a5cbc98385bb0b422bec523954f26b62b6457694cb164e547c05a8c6f1fea4bacb1183412da54dbe9a0932925e64dba79fc6630e36331c662968b0aea1d6479f4ca1ad1a583c804564988861c0caf192930a524b14856866307f6592465091532d42402cb11932304ca356cb2053f58f6a077415093f5281e50ccb9780e72a560884a069384a8af1edc3dc87b117de11dc92a97552ed65a9c8668ad12ece434450e87b526fe2b948158b1f16b63dd42948f930f7a2ebca2b9251016a2f345cd974518de3a74af191f3148e037494894d521ae4fe47468f9308ee3dd474e89d12ed628145078a2515a21ed458f89bd2bc647ccaa98c4b26b647f423b8f751f263a7492591f301ba4ee49488d44ae8b1ec40a181492a565d148874c6f8f620ac46d38c6f18ae442496397069e4b1ea46c887ab12a25d5429f847713a25dacbb38a1d0f6249fc7928b9d0f764954b5390cd15a243443db87b526fe2b943dc81dd163e2d6c8e182a1037606e49028e111a464942708cbad1a462fbc9fd93f52866291c07380e52a565bc45028bcd04125bd46d3940d256e283c49d821f1d1a28946eb89bd177a48546304f259a461efa6c8c3470f5220e41d48d910c8e59a43d54d918a523644ae587aaa22f1c6c88b4d918f520ebc6c88f250f562b443d489512eaa14fc23b89d12ed65d9c3dd87b90f623dd46c885430a7620e41d485290f6a0c341a392552d4e43348688e111c0642546648db5281e5bc4911952b20c607cc57293f9143a28145078a25256e291c5f7864b0c8235b493f893b1bae2e745ad935b15b2432457696711de21d6c3028ed123024b9ca398b492a9e081c5d694cb21ba2f34a2056718f720d1c3d488390a520ea47ba8d910a7e0ebc4a8847713a25d54bb5976724aa5a9c8668ad121a2384470192230f621ed43dd85430a760c3484a9671199236d4a07952b20c607cc5728a47143a28145078a2524fe24ec6eb935b15b22bb4b7892b727f2432475c84430e3640345f7864b0c8235b41588b9d16b63e4c7f8956b268a116c22f8ed313c626f4a8c92272a86437487190990e362b9429f87b10f761ee45028a4717de2e7456887b5143a14ec2a18b5b13a24a54374943d175a51f458e90e925f6353c5938d9f21222d049bb9473278e36e499493fd2b8942665e690990dc239eca3e8b1d25f6353c6cf909129821f2c8af869b20dd42665e6969d0dea4264a4385bb0c062ccc57d8b1d167e520459393c726ee544a792c7bf0f1a3c947f585fb1af6599a6dac7550a524b6cab58db50eaa1e3467e4db59a4636bc6da8dbb061138463d882b10f722e743dd8ad10f6a0d1c5ad85292a1e078c5728e111a461eaa708cbef281e039c07296f12a565bd495b93f920c6527461e935904123cdc08c81f103ea022c04080892b262eb470894331dde06940d3938d28f24204ab58b1d179a4d541118e8d01fa2ef480a901319165312973c2ad0402421a6c8c3471b22191c3d48839075259a43d54d919b2214a4ae587aa9fbf355ca444fc79a461efa6c8cd910a7e1ea26c8c9bd1bb21eac7c984770f7a1ed43dd9295179a1ee49ac8ad116b6274492a87b1143a02d41598d9115ca1ea493f830d12a2554c6e596a72ece43348688fc70f7e2fbc928940f04020394b788b1d148e28140739181256e4fe450796f52ad63a34512893b1da6312c9ad927327022b649d98b269f8f1ea4221878d2ccd4a563dc93591eea4a546e38d490f521eac691853f253e1ec2751c7b104fe02d41598ea31f8d318658f8ad915da597cb149317244e47eca8c54578f6214a43de960704fe02d41598fc72746515c3da565fae9e316a9b4c7bb0e1e4da4b2f4eed940a46449ad5457a8ae37ac3db54578f72051c92d94571f914a5e3df92971fd53516a659628a7b320248a78feca5ef43a497b5595943a28943d8959527b2312450294bca6b748546249382ac531edc58f9628a09f1c5c37f86f2a96308347519706a7474e8c3d551d5a27a588aa55cbef15a22e6c3db8e97163e1ec450e976729aa281495b93f9141e3a3451290db21c652ac9a08b53167e312c62d91d529614e8e1fd93a2a9bb1c6c98856db99a2333cb6d4d2595f62b94aa855ef8f7e0ab41069086aa1b333c6fc564b8f7e1994b2551c38f6e0474150903ea92f1edc08e82a120e540a6983871b0ddd564e3b095932301568693990b715a21ed4a4092bb1b3d3656b0d90629f8f1eb43d88fc71b2a31bcad05603a902500c8228f10a87b0b047de526daa9e49b4a1e52f7a5ee580a7beca2524295ab65d790d329fa2cfc74b96ac99372cfcb56d0dd16a6438c9a096ac9d173d74745508b830e4032745cb55169e3a2c6dc908aabaf575c3db4ec98f7a0804764523ba76e281c8f64fb58f1a1efc15693c0ac8b2b64b2256db8a525b6aac4c2a128655106a209588ad6f) (ReplayFast.packedGroup 6 0xabc3db8e9f2112556489e8ef10f52209c3dd85290f5657241fd8341226e3c5ab4fd69f2bcd57263dd87ab08861c0c1fd968b2b914b862948f2529e94d2e9a5855b1ce539f673e837b0f5139f69d182ad1cfa4b849c484b1095a12bc9f4904d0f75535e10a969f29ad4b86792852929e95b1627e83f51e2d39f63dc87b7274639f49c484a7272238143d887bb294a5b1273ece7d06f61ea273ecf250a5253d2b62d3a3055e12c43db8e9f27125a6c25784ad0f6a07743dd95591de244f43d587032d420fec80492790d3e346cb6253a3a7460dec3d453a39e4a4e8c3d884a70a5253d29d1cf250a524e8c73e92e10f7139f679285291cfa1efc258878d20ad39f69d18e7d27f6191cb6d83470f7a3c9429496430f720ac4688911b0f520c4ca7a84b127ce45649f48c431dfe355c2ad826b0f76524c77890d527d6519c66183c11c723a9a88dc5292c86191c88d87a9226a524c76f940f1cb634ea9d1cf250a524e8ca3287aaa74739f43de85291e4a590ca5287bb281e12c4a7a52e1858259a497054658886374a9fdd3fb06f61ea2b95c7bf0cca393cb9553fba7f61efc2588f250a5253d29fdd3fb06f61ea26d9c7b1094e1ef438d8663293236cca32921ea7f74fec3d88f2529ed4fee3db8e7d0f7a0ac49fd93a30f7658843dc82c10f520c4c41396c9271212c4257915927ce568c621912b0432157499b871b226609acafb96d0ad933c9429494f49d5b3ab490a56218f724fec16093a30a5239f43dd96210f525b641418f93062e5b2475b53a3a7f61edc79285292c863b7a9fdcf250a524fec6e984430f554fee3db87bd1cfa52943dd82a10a523c94b2193fb096253d2b10d62127455b66b6c87b8ad931eec73e87bd0a521eac17d870f07f65b24803931d2d7a158c35b96fb23aa3fbab5ec5292d7a50c2a12d43f164d45363d8877b22995a563c69694a52b4e242589410ada33314b68566989621efa73ecf250a5239f4257837f29e939f673e837b0f5139f62948f251cfa374c22187aa9efb28747be4e7d9e4a39f481594f69cfb40ac3d88e7d0f6e1ef479285292c8659a429484b129e959a6a0787bb29ea12b48265441937a42ea826c7ab0e060fec7b692789cef1ed409e81851ced36bebaa97670f5626f485d9594a9675d9cbac94d529654b86acc90569ea33d443d54e7d9cfa0dfc2578f250a5253d273ece7d20563c94a7b536f98b64dba7a8c9bd1ea139f673e837b0f51425625684551d7d39f679285291cfa3c9429490951ba6110c3d550958a523c943d8964305621ef438d87b90f6a077473d90950a520a843d893fb096253d284ad09529ea12c4b6291589cfb1efc25894f4ad8b1eecad187b50a521eac2218d85258a3cb48a990ad028e5b1284acee9095a53d2b21d38929e9596e3dd86632cb551963de8e51232e44841ab87a89db33b6491e54e78b7a170ca735227a7ce0c4c3d452d58f5611c496a4f259e4a4e2425384b10f62489ca3287b90f7e08341608dfea8cb489c79284a709621efc3d885070a164e243de94650f720b04a07944b0f755c3610c90d4a8cb1ef49138f2509621efc25387b10a1212b49c484770a521ed4a32834705625c3477887b9058237cca078c43227a08643dd87a90a8614ec1d4830d06264f9c2bd855f266e590c70190950c82192c73e92e11b5e0c1c38d8f61209a39e2a32cf2509621efc25392270f624e243db8edf0f761ef428584af095a445c3d5536fa57658a2b2fcb330f7a1eec76a8a0517362c7c90a94bd15b2597c9d98b3f2d7e43e49b74f51aaa63d44630d64118c1351e6a39464ac8328947fa52279e4a12c425387b10a12142c2579389244e1ea41d4964128821edc1a386472cd21eaab20cf250a1612c43df9389094e489c3d487b1016a0ac45238bef0a0e12bc256895108ee2744bb58ee92c820c4c3dd8b9d1cc2545c5ad92950b860a1c09794250ddd4a565729099aeaa5d64bb394d515a24adc58e8e8d140a2f3450e87ab137a554c7768ad92cbe4aeca7e8eb118cd489e3de8f250a0e142c25784ad1dd21c6c3778eb106261ea2a20d5172c821eea94dc0771c4146968d2929a9dfb115477e4ed189b231baa79c71b29e5509e2cb9426ace337bc2ad90509f73190c2ea8fb89b6b1c6c75886faabaf1edc2fb95d6aca3400477896509c23455ca98551b8f7e0a84a8d4d459f9e4152925c7011df21bc2814c14720515d366c9974c9a4b16f42e18d24a3e728148f654e795f6539a74ec75928e55d16983952b1e5950365cd8bef143a2b44aa78b3f16a64d04979927b265228147768b4f15b22cec95d8b26ac831eac38183fb1f224f0c3369278ada704741508c7ea4db55bc9364ff5a706312490a4eed943a3bb43d852bb95a24aea62dcad92cbd312e50e87b115a24fe46258c5b23f6485456c4c6f840246048404ca19bae530a633c71b18cd3d46a618f5121754aee95d93b323f652f295dcad10f6a2bb49d994cb257652f2667c3132911334e6698ccf1ded59267de968d201234bcb07535b8f76081c3da8273028e328a7bed4c31ef95436a618eaca4f31eac8a1927899a33344a86500799a6333c8035457aaae52226c8d4872a393eb63de82b31f593c963d488391e4a566475c87aa9e4b3c947118d910f6e3c943d488390a7e1eec3d585290e12110c3d88d230f7e0ac415093a12782)) (q (ReplayFast.packedGroup 6 0x286c57283fb0e064b544e890bd0f5249cc7d390d70f56149c221938f1992165ca9f878b0f1252945d787bd104e1c0cb8c8bef179a1e9c3dc8db316b636044e883fb234e26f49c4893d1a6a0ab43db8b1f1d3e46ac0ef92831d1a2e6c0cf895125123be48de8d2f1e723bc4821904102be3874567907d254234948dc92752c52449490194e6a4e72b9456893f9256e1e9c3dc87b503c62b443d584430e065c645f78bcd0a4e36cc5ad8fb115ca4e3c664893d137a4b049c4949d1e563e144a881430292067c52396e52a4e2d1c1c283a315b2281477c896515da432495d9273298e550c85b85bd0e36437457d87bd29022ca45a08b53268235dc8cd93292cfe4ddc96295d8a513149c9c483852dc947be3d387b10f56149c6d98443271e332438183fb234e38149c491ef0f5214fc80287b7235609ac7f992890dbe1b8c6e487bd293239428f7c7a70f621eac29387b91b662d6c49e90c5137a4b049a793b71bb6433470296f1219e3ec450d83fb0e064b544e890bd08864e3c6c08cc9234e4e24b8c87a9104e14fc8f78d3512a22ccc3db8e97218a4b049a793b71bb64334b7890cf15ca3e9c86b8b1f1d1a436ca5287bd24a22e6c8718baf0f6214fc5f78bcd1f62286c9c48a471fb20e141d191bd12ca42ecaaf956f2a9e2cfc5a9934125e65afc8cf94e725da589c56d51ef88861c0cb8c8bef179a1e9c3dc8f2b16662d6c572893d2582149c9c487b515a2078c9fc92b7293a291c7ec8951028605241c283a32a4e3be44b28a0515b2531c93992bb15da43242de871b216e550c57d9481167e47bca8050058f56149c1fd87b91b661ea492d87b51e561c0c2219005234e1d847a3973d0dbe1b8ca4e91d71a2a34a47c78dd49e8f1eac22185272712565aa9fd53f070a492a69ad4a50f7a0ab422187032e321e9c2938db31e560fec3b095bf25d65cccab2909323fe4efc70e96011e72475c36687890f1634d43e58f471e92358c1e981e3206937261569251210e3bc478b56bf97de1edcb5f93291b9249ec9e956279bbe291c85b527ba4a249eab85d34f2e165bc2a13c7b5284e2fbc5e68b1f0f6e2ebc49e87a7164e58a45a09627177a2efc8fc90e12682439492e86d329d6559c97d8dd7265252f4b3f90b72af9559e5e694272acd5c663c697189aa71a5c90fd1e720ff09347cc55779d1a316c86e90e32aed5416a1387610b2e1c043de82ad04024b9c1138f991d8e479c9268e43237a54143c59363067e41fab6bd7331b094b1e3dc81e3258d465e6ae8dd6ad2741ecb4952c781ce0394a959493258e5bd2962d2511639427e96e94fa9c0b38143d4909f0f56149c22192c51992465c3d584430a4e0fec38191a70cc61d84253976ea32f348c3d887ab0a4e0fec38186630ec2503cae48f6d068a4f9c7f8537d8f164df2728ce51232e14fc253912322425b5c1ab921ea13f1ea4702909f0f6a1e9c3de87ab1aa61ec469194d78f72535caa44d538f56110c29392c519921e9c6a985271b66496cba84d538f4e129c3b082ad1aa64fa477c8f16a2071ee40f1969e9aa7354c8818e5b214e552410a96f4ae5b1c5437e972c9c0b381418687a8a48349043d44e059c0a3b543d3909f0f6a1edc0f58b1f2b6624f486287ab137a149c1fd92c10f722d6cad58dbf2b561edc3dc87a7213e1ed47c990311bd61ea403b8ee50f56348cb4c4dbf979a1c0c22192d5271e27446648dbf0e365d44b978bef0b424e142dd85bf27ce25447e7807700f236cc57d8ae5148e53d4a8d8a1d2ece435c1d48b9b29aa3a344b28c612ebe2eb2ad5c7b70f56149c70287a70f6256ac3d887b70f56149c84f87b51b6637aaad5c6630e0636cc8d593070e36531a9b7ca1d1dda2b649b752b9927a42f43d394bd257131864de90bd25821eac56887b521763182702ce050f5136fe6648dbf1b6138163de8e050f7a427c3da87a70f725ca415690890f56149c1fd8d232b9255248b094d72b55381670287b6aebf5b1ca49c7b904260854b4f509fa13e1ef4a4994a49e5351045124db3894e4c7aa49d493061a1ea2a49d4931b66159c3b0909f0f7a1eac29383fb2ba23b7ca0786651e525d7aa49d493061a1ea2a49c7a90f4e427c6d9921b0f62129c3de91230a7e524ca77871b0b2e3f92a49d4930f793fa6895975e9b6736cc3dc5369ab4635426d9cdb30f6e427c3de87ab0a4e1c3c1fd90072cfa0ac476f93689b67427c3de87b10f520c4c18691230a7e447c6d95369ab461eac38783fb26d24e647f4855d227a4f9c69753fb8f564e3c69783fb1fa233249f3509fa13e1ee2697c7ab0a4e1c3c1fd900720da34bcb075089a27a19ac844504d867e4a643138dd4a4f31eac293967d2e654a6619f85f925313c5e3d5852707f64584ae4549baaae333a84fc2ad213e4c149f4509fa13e19ac3d584432c5d35468368d2f2c1d427e3d395492ab244f484f9549227a0ab4ad184a70f56149c1fd91612b91427e3d8909f0f6e45943d5509faa92454410a913d2ab2429c15695a3213e35246a887ab0a4e0fecae48fd1293544de89b837b0f5144de9708f2529ed4b86970837b0f514b8697093a3226e3c5c10087bb0ec249e278bd2e1096214a479287b12c865a62775c27f04e63baa93cc4af095a14a43d584430e060fec96293352bc649e48a0cef9228144de97084b10a523c943d896432746) (ReplayFast.packedGroup 6 0x522aae6c527197e331cae653bf8f56342c3df87bd055a1ec49df94b7277e3a5c5728a4714361ec47d890c51bb6432c6de8acf1bba1ed47d390d70f56110c2938baf0f7a129c6858bef0f7e2f3459983fb16b61ea464096e52b164afc92883850f4e24f48de8b9b1df21c8c4a889d12ed64d3c9db94d527f2561c86d90e3290a2c7caa78b3f16a64d04b5f92f32996467c5768bbd177e4bb456c82570da6557c6ae8ca0a96f1eec74f8c810f514efe68587bf148e286c3d88fb1218a376c8658dbd159e37743d587bd175e2fbc5e693bf0f762e7473087a919022d6c50290e71f2652da9dfc7b70f5636f43da87090b2e110c29387b1094e0fec2b38e070f52565c95f878b2e66424c9df8f391e9136f63d887ab1a161efc3de82ad1b7a1eec7a68e9f19021ea27a6c7b11e9a562c3d44f4d963a1edc3de8dbd0f761ee49ac8d0b0f7e080415687b1218a291c3d58527094e2fbc5e68b330f4e4c7c0f195b316b61ea44a88c8127d252747c28a050292439c9db94d5241e46ccbb59526a3674d9cb2991b2a41f149c3de8b471692483c31b8f4d277936f63d88dbd2b161ea26dec7b10f56342c3df8dbd19021ea26dec7a72b661eac29387b1094e4c7c49e8d0b28c61edc74b8b1f16b61c0c8628a47175e1ef47d88a1b15ca2fbc5e68b331e5649445cd87a912a25b945028385070e439c77c93b7298e535439189d11f26283caaf93672ca63a3459f90db16a6438c9a096bf25e631348cf90b7177a2efc97682570da6465ca5e5463894e149cae587bf28c632043d454638a4e1c0c22183fb0f4e4ed425387b903c64c7c9b58f2b1f0a42a43d496e52b2e0e141c3878b0f123be479c87a90a4e129c98f87610e060fec22194631b7a424c9158e1d237240d479d83d30b9a571c26d93c92592157c2b793230d2d4bde5028a0ea343468497b565395ca55bcb4b5605988a58ec87793b92c09342e3c687a92d5e1eaa833c5cb20d6419c6859652abe754ac651561fac3e57cab24c3c1069a571a708c78d0886566aa92c44f2a493c4685b8c4d95b62bb498b51b39d1a46ca7b2d5831ec956c629195b0989f311c6278d5c99d7080c67552a594664a945184c4f989e3134788563b997a32fca094c47998a331ca094c45988a311c7884e67833e4bba7acc7b703be3d64733963aa5df1ee49418077204538ce3878e330f794a663db8dfb253138ce8eb8e33049a07fc977536b9c0a1eac3d48d230f7d58ee7ac963b26d55a5eaa7958318b558ce3df84b12c665a5ab4ac7bf09625a52b25c7bf0ee6592a9b7cad1163e28149b74fe98ec2149c1fd8d0922c23fa2bb7c7ab07f61d848d393892edd47be87d87b49f2726f49605073851a3d648394e059c0a4e243d387ab0a4e0fec3818443234e3e4c8f795e90f6e38443d58f9323de57a43db85270f4e36cca984e118f6203943d494911a461b8c3dc8e11043259228f7cf931c0a1e9c8f780e701ca53ea8f7c7a91f2638149c487b123de1e9c3d587b10a4e1ee46d995310f6e110c9c78d8119921c0c1fd91a70b8234d28f7c7a70f56149c6d991db0f693e4e3d587030886149c1fd91a71c0a4e243d38f9323de039c07297190f5252444138d230f121e2c37486df0dc61ee48a790311e7a1edcb869648ae331eac22187032e3238148f787f70a4e0fec96a8ae521c22f343d48f61294a1ef49c78cc92a421edc74f8b9b218a26f4960934f148e2814b898fa721ae2c7c74687a7175e2d6c5f791ed2de2274485e91a7258e37244a88acf143a3bb456c8c5b15da532ca1392ed2c515486a5287bd08860fec3b094872e6654848eb95bf243e46f27b0c7ab08862d6c3dc8bef137a4b04862934f140a47b4b788a472e26039c4e890bd0f4e4e3c66487030a4e0fec8d393890f6a2b446d8952b256e0c1c7b0951f0f56110c9c78cc90e06149c1fd91a70ec2526cb9995b921265dbc9e484dd2039547e3db8b1f23563a3403c8db32a3628747768ad918b64aec59392c72a3d438670291ef01ca039c3d587030886149c1fd91a727121e9c7c990e10f5252444138d230f121e2c37486df0dc61ee48a790311e7a1edcb2482192bed3cf63d583fb0ec256e484991d722c23c4c79e50318f721eac221938f1b021ed40f190312d3e3b949c696231e2d438670289bd258243149a791ef140a47b4b788a472e262b943d5852707f61c0c96a89d1217a110c9c78cc9234e4e243d38bcd2e322fbc3d4949116b64384a528fa70f7a2ebc86b8dc9143a3bb4ab795872a0a1edc58f92c724a2553c4a88acf17362b64a5a8aed25da532ca1350e18f722d6c5f78b33140a291c07287f70f561c0c221852707f6469c9c487b515a2078ca95969f27f24adca4e8db3143a3bb456c8aed21924aecaa18b3f21c243e49a08d772d7e5cdc3b097332ede4f0485a8f16aa0b5294221870307f6149c3b095052e6635426e4d1ef294a1ef405a87ab088638143d487b9104e1c0cb8c80e70f4e4e3c6c08cc90a4e0fec8d3938901d25b946d98d35070a1edc77c91bd2356372464e96c2a3df1eac22187030a4e0fec8d38e0527121e9c3d88db323de49cc3d488270a7e54fc3da85972d2640143d856938f6e46ac13595971a461b7c37196932a82490c7a28e9927f554fe3d385271b66496a939d1ef0f621eac29390c5137a4b049a793b71bb6433470296f1219e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4f9c774855d298e2b4439192b727f227447468dd721b64dbc8718bbd23f25334a064f3187f653d47f88f312c1e3dd46b78d59255e06e4a2850379a163d4c3db92c7277d3d4e3d58d0b0f7e3d4c81b97110f520deca3157119a161efc7a99313206e0d1c3d584430a4e291c9df82b10f7a02d43dc8b5b057e0af43d48c81214652441bd8a1d1f46374c2d089511eea3c942a18c870a76413cbaa92af1afa5c44bb5948f2eb25d9ca6a913f291e3c2c8d2946ca27f44fc9df87bd016a2ebc3d584430a4e291c68587bf05622fbc5e68b331cc208048c295172b0a2814b628b1d1da2283ca6f8b9d144a4b7a89fc7bb0cda3e42a31d3130886149c6e9941b1e4a12b42578ee918ce4c0475852dfa706326aa6fd4df01f24b7a81bcd0b0f7e3d4c98987ab0886149c52393bf05622b945f78bcd0f4e24f4ad990c5206e1eec9e18f91227a198c33687bd28c602d450e8b5b0f525444a489387291612bc9f392271ba62744774913f12a23dd464394cf2e422b446f18f931c32327c7cc92052ece068464689bd29aa2d1c8e296191bbe4adc9fc91a0a06f4314ad98d0b0f7e3d4c98987ab0886149c52393bf15ca2fbc5e68b33206e1c6c7158ad10f722d6cb188f531a161efc3d58c810f5158c650e87a912a25444a4884ad095e445c6338ee91d622e7489e86771e3e58c482794b7070e39bca768a0513a2374c58e845d0a8614ec4de89e31f263e9485e92b929865d9c7be8adb189a5654ab7936721922c9c9b290db24d140de49e90c50f4e56cc68587bf1ea64c4c3d584430a4e291c9df82b117de2f3459987bd175e3b2405a8e61040246143dc8b5b057e0af40f18a0521ce40dc68587bf1ea61eac64087a8a06f28743d49511292212b42578e6f2b0a3ba458e829b1da225448a58b9d2ed647cc50794d5144a40dc7e78dcf016a1e9c15891d929be4454786809d255e00c464c4dcf99363fd44de8dcea06f24f43de931329222544bb58b1d143a28145ad82b1016a39847648a4715ca374cbb88f7513a2378c6eb92051dda4d9cb298e8d29fa31344de92b899374d9cb298e8d1935326664c90369da31ef41009721044e3e627a9c7ab1ea63b443dd87610a4e1ea485195cb095e4f9c77c95ceacbb110cb2e913d1f213b467a983471a161efc81593bf226e1eac2218527148e0ac45728bef179a2ccc768871b0f722d6c9f4974527120394073945b2b9628143c58789173a37343d4958b24fe5c9ca7f8a1d13a242c48668d6d143a1efc15887b927d22814072938916b62b945f78b33040249449ac9181163a5bcc6878951127637c4a388ed32eaa5dac6eb8ad12eb236bc77692b715b2594c74692bb167e436c59390f924d135b65d68d6d0f720d1c29381e32de63e84a4e8c3d04123cdc85480892b26390c2e285c7268a343c71a8ee9201a59242f0952c9adb24ec6f89471218a2b446ee8f932ece535495b93f912a2375c7768ad915da4aec8649543167e437c87c90e326824bcc8cf8d6d1d2a19049b85269a1c62cec9a08b4f25e64ca49344ed19ea60d1c68587bf20561eac2218527148e4efc1588bef179a2ccc3de820124a22c74502965d27821ee45ad8ef127d24d64b4d92eb2a560394b218ed11a1e5bcc50e87a912a224eca38927f2ed65c9cbaa8ed32eb25d9c50789d129aa28946eb8ff523653d4e3d584430a4e291c9df8ae51a162fbc5e68b330f4e24f4ad990c51ea61eec5cd83fb0e061d849b593b529ae1c6cae895ed2e5e198c76a93991eda501456887a912a22d6c98385a31dea3e4467b9153272e418ca4e93e70f161e2435a900f283a42a498f976b2dd253d450e976713a214eca6a8dd728e6457c95b93f92882561c2e38a250d423fd45d69580a9af3d4c3dd87610f561c0c1fd87a70886149c68587bf277e0ac43de87a90f72078ca6b9493271254ac07294912bce527461e911123823f3c8a98d852dae3fbc3708dc125b13d4e86287a72b661eac2218527148e342c3df93bf05622b945f78bcd16663d4c38d87a912a21ee40f193e92e8a4e2407280e7140a5bd44de8b5b20c652748738c3d26b2082479b92c103ea07c47e7931f2a3650ccb0e91ed2dd2287458e94d513a242f4776965326ce2cfc74690df16a64d046bb93d326522d3c59d8b27189a4ae44f089e301c6037c92b4f538f4e342c3df93bf05621ef43dc81e327d24d64072969ead5b4d04b5f54c5a54a500ca6252c78f7e4b1ca6b5365943a2b945998f7d297a2b649d98aed2a862cfc87c52fb95ca353c97d84ff216e4d928d0cbaf16662b6486490db23422e6c3dd8b33216e4ecc5188a33254a500c822850125223744b564f69889e1c8ca6751a19736438c56c8aed16663134aa18b3f23423da2872cb9b16662c7cb298b3f16a643945d787bb15ca31347a98b271b722cec9798e8b176a5814a404e8baca62cfc74551a197361eec622963b27724682ab8ca3114664a942809570a4d32e849344f1f88861c1c3c48d98a77f4efc3d887ab1c2a149c38d84a71e3e1ed42cb8709298e19dc3d4937da70e5b9278fc7b11e3e562c3d44f1f8f62129c9df87ab0a4e38542218d0b0f7e1ee43d381e3263e3c7c64087a89e3f1c6c3d884a71e3e3e143d490a90a7e565cb72937d0f124e1c7a0857b2e7e4482934d2692626510a9b2d47329015576aae9364a96f537422791390cee) (ReplayFast.packedGroup 6 0x7ccb4e87a906f649fca3193131c06342c3df87a905621eac22187091be21edca5287bf0f760a849d093c09c071ed4568813d1f0a4dfc83187b7163a36b46f6834728e2380c74a8e2107f61c0c33187611cda51dca078cc727125062710c9d1218a3e4cbac976729aa4adc7468fb30f7e28745f78b330f762e74a0780e501ce590c5028e211eea00e462b89512e06375cbb48bad1dda2b64ba790ab1ece531485b5463ae461eac91387ab08861e9c68587bf0f520deca4887bb28c6503ab4ed58b0f515c8e3d59723277e1ec42938db32af21ed422187091c2a129c3d4937d197219dcb4e57238f621e9cac587a8ada31e9c1bd8cc32da143e659990f8a0331ee40f082bd20c54a6e3dc929b2af1570e77395c298f3018463c90189d9f19b476750f9a1f2434c59f54239666437c86d8b3f1d2e2c7462d50d3a1a6508caa14f099e125c8caae534b8f6a191c9a59458ad7f1efc15e829d25cd3d4e3da95d10f6d4efe68587bf277e0ac47a987b50b2e1eac22187092d7e3664989871b298e44f4a528a051b9a39ec3db93c11de2456433b8679173a2d6c7d38acf0a4e291c5728bef179a431487390cd1bba435c3d492bf26fa3ac419f8d8b2e763e4c8c993632ece55c4351869929aa56945d68bbf29695afe3d58f530f6a1c242cb8443277e342c3df96bf2626441c89e8c9f05f61ea485194912c7a19b4712971a993f3d4c3da87ab1a161efcb5f93131c5a274492a93bf0562441c89e87bd016a1c242cb8443249a327c7158721209e2ebc5678527148e2fbc5e68b330f4e24f48628f93269e43346ee87a9257e565ca4884af094e492cbb387bb173a53544a887b91cc238bc8c28e6f057e0af48e287b7163a375c6b48eed16b6358464d56bfad7e3d4c3da8d0b0f7a1efc9df87ab226e4e7c3d4903718de1edc9288e230f7531be3da82fb0e12165c71293e722db1ed417d87090b2e149c8b68347231a1eecb9d8c6ead7f1ef47a987b50b2e3e9c56787ab0886149c5238d0b0f7e4efc1588ae5179a1e9c49e87a9257e2d6cb5f8d0b0f7e4efc3d58f530f522d6c86287bd175e291c1588bef179a381c3dd8b9d1d9249447308b1d140a52cc5e68d0b17de1eac2938f53175e24f43d493bf0f6a2d6c3de87b91c0e2e743df82b10f763b247309251163a110c38493a122b22814b518fcf218a439c973829d016a46148c093af1bb61e9c2cb8fa7159e291c5728b331f62573490093bb1c165ce48e381f5241e25444e8914b1b3a375c4ec943b141d52ce4a8976b29655afe3db9251140a1eec4a896bf13a21c8c2a08f2d237a0e14b2156bf8f7a1edc9288b9b1d2e2ccc58f90c51bb6439c8668ddd21ae3a3486d90e30f762ebc5f78f9323da283ca6a93f92a9e2cfc5a993412d7e4bcca65919f15da2ef45df92ed15b2095c36991971d5952ce50e8ae50f6a3e9c5678ddb21ce43346ee90d7166647b4a5956a395ca1ed47d38a47159e43146ed90e7219a377486b8b332dca28747c997672967283ca5994d5144a2d1c5a494b50c6e5a8a703c7bf0f6a4afc384859707f61d842b395bf1c0e4564a8250378886441ca48913d2d313d4e3d593bf1a161efc7a987b7206e4c4cb9087a90886149cacb9491095a12bc88b8c670f7644f473757219a161efc81b93131ea61edc3d584430a4e4efc3de97210f52565ca4890a3095e545cba952278cc63e42b90d3bf0f7a02d468587bf206e4c4c7a987b71d2e2c7c3d584430a4e291c1588bef179a2ccc3d3893d2b6643143d49597292212b425784a72a2e3ba450e87bb12a23e447b49721227a19b44e88c9f1f324e1c9139657140a374c568976b21ce47b47ba94d51bc6323495b9205238a3a344de90db2572586487250379a161efc7a987b71d2e2c7c3d584430a4e291c9df82b115ca2fbc5e68b33140a373481b871b1cf61ee45ad81dd2e8a4e5483187a912a242a4baa90e7219a52ac89b90a32b1649fc9ae8a1d28c21e2c3c48c4b0a4e1edc3df82b11cf6110c3dc871b2e8a4e54a308a1d03ba1ea493f89512eaa369c5ad8b1f17de2f341508e9f27d2525c9e08bad01ce5c9c043932f13a224ec6288dd72ed63b6c7768daf2eb2497c9b38ad127ea31b47468b9d043e2ef47a84c4b8f762e6cb9794a51daa168456893e71bba55544e8976b2ece283ca6a8a25256e3a3486d90e31896375c49d92c7175a326ca5993831e1651caa55d0370f56110c7a987b71a161efc9df82b10f721c6cba289512eaa1ea46d3939516b63a5c58f8527148e2b945f78bcd16661e9c49e95b3258e36cc03c8077175a546c3dd8b9b2e5e529476a85a10b462b449f396e913a25daca5594b3189e375a625ca1d140a283c5128ad10f6e3a5c58f8ae516663bb46258ad9167e4aec5a996aca8c3110c7c8945b28c140de6858f530f6e3a5c58f87ab0886291c5728bef179a2ccc3de8baf24a21eec5cd90370f4e24ec81590c52cba2d6c3c587890f52562c93f89512ed65d64bb394d51e624e24b9394ff13a2375c776956f26ce326c7468bbd177e4c9c8fc931921b61b4c647947321c64834a064f31948e1ef481b893b218a1e9c9df8f530f6e342c3df87ab24a21eec81587a92b161ee44a8976b2ece5354bac927f214607745ad965d0e060fec5cd8baf1d2e2c7c29382b115ca2fbc5e68b331e0242246c290092d16454c79884ad095e)) (q (ReplayFast.packedGroup 6 0x149c7de87b1094e314e98f925a9dd71efc9df82c10f715aae3de87ab0f7e3ef49df87b52d563bac62987bb2ba20fec38787b70f72310c0ef92ef21fe01e403b81c91dca4564b1193992c26454c9a4903a98a71ed42cb89512ed63ef43d587bd1dd61ea43df93bf040e5aac1588e990f6e1ee4b4e918118a645643da95e9257e310ca0780e727e6149c38d86e3239a46fc7e78385226652741a291011b1657fcb9d93aca39b1eac2938eeb0f7e4efc10387bd2d561ea43dc915916b60ac43da8e990f6e57a495f8fbd2d3a3e848e68fe9173a2ccc58e8fa715ca291c5678a051b9a2544baa90e7219a377486b8e8d23da53549fc954f167e437c87191812df228746298c43281e039c9f98bad17de1c6ca7a928f0f161e24ab8853b2b4a2b6464190f9164e4d0459d92f3176a43bc8df8ed322662d3c662966b068a59b4994893d1b1643d4bb490f325f63d728dfc7bd0e363c6c8df8d051a1e39e419f95ad1a955be63da91590a4e57347dd96f898a71eac77596ab0f52503c22194909dd71efc9df82c10f715aae3da87bd0f561ea470a8fbd0f7e4efcb55921aadf31ee47d0871b246938563d8853f094e149c38d8e152dca165c9be857b2e7e5be49b154b195b2320ab4ec7bf229e503ab20c2c10f714d260cd93489f7b3ef43d48d230f5551062e9856f0b953e4e7c98dd7288259027dec7b90f4e14a49df87bf05821ea41bd8fbd041a4564b4e87ab2dd2110c7ec8f750a7e1ec494f94b1041a4d64acf8eeaa9631eecae587b71bd652c46298ea2ad3b4efc3dc87bf05823ef43d387a906f61ed4b4e91690f555a763db92511c461eea7dec7bd1f7a1eec76a8b9b0f724efc523969d1c8a051c49d90c50f5225447c9976729aa1efc3d882b12eb228743d393a3175a49fc1bd82c117de2d6c2948b330cc61eac1fd870319ee1edc58f93e51d2e07745729063140a42a4507935d144a436c38d87bb0e06198cb688597226617242d395aea1b72b4495b93f91d1a436c87190e924721504b2f89d118924e0c4de976915b233549b6565f8f7a1eec76a8bad17361edc74b8b33163e4314bac976729aa4adc74690db21c643a457293f9143a28145078a250e364efc2a0854313a2375c77697692cbe2b64374878926da172479f8f2ea4731eec3319643299248e4ad1927c9e5f3cbc85b4cf78f760fec3d387a906f614a43b0947119ee39b49b894c90c82150c29d9528a9931ea43dc94c919d1501e3dd8761280e447c8974fbd948e5a7449d90c50f5225447c9976729aa5d6450e87b1175a1ef43d3927f06f61ee49df87bf05822fbc5ad85291666081ca078fbd2cea4564a198a052c861edc58e8ad129fe3bc45078543068e5d1cab592b7144a3fc48408ae51d1a1c6c9fc9769295e2b64a1193b321f22c9c9a08b3b1aee1eac1fd8d0b28e22e7437487891da64bcc5a78bb5265243bc5d090f524162ecc87992671eba36dc97d8bc11a522efa722c7a90f621ef43d387b90f6a59d43dd8e230f6959d6b6887a7277e1efc1608529040e3ef48ac94330f6e3bc4b3a83470c8e55ac705871b0b2e3912b4ec7a92b161e9a6dac4430e1236d278cc5651e31342e9df82070582456475c53bf8f564efc68587bf2d3a1ee40f98f531a161efc9df87ab2e465a743dc81f30886149c38e93ed0e3a1efc3dc81f30886149c25384132ac24b4c29e8db32626365cabc8e49250650743da91dd0f6e1c2474787bb227a54ccae693bb21063d1490053ed8f621ea49f685412626374c84a948b1f9e19dcabc9206a7db3e84a9991dd0f753d4e3de8f53050e04bc3d893ed27163eb484f913d0f764c4c7c8569dae461eac22193bf1a161efc3d3969d0f4e5c8c3d58443277e342c3df871d0f7207cc96e87b10f520ac4bae97270a820dec72a8f0127d21e2c3c48f2d1a225a843dd93070db2346c1fd9063285a40249118ccd1db15a763de969d025e0ab43d88fad1f961eec89e83fb0e061ee40f987a9035a5d74b93854106f639546be878b0f123c049708e571fc25a2c8048655078a5b8464752ddab161ea2b91c7ab08864efc68587bf2e461ef409792dd1ea61ec47d68fcb0f7644f438187b903e64fb484f93131e694b7668587bf2e461ef415693bf025e0a1c96e87a72d3a1ec47d68fcb016a084c81092450f76388c3d352458f6a1ee40f993cd248a04f49f78cab194a4064ade8039049e324c80f817d194e44527a9c7ab0a4e4efc68587bf094e1ee40f98db32af21ed47a987bb07f61ea4b728c81070a0e1c9418ef9290a1eda7a9c7bf0f721ef409782ad03e606b43d48c81213e31c49f4569dab161ea2b91ca4713a21eac22193bf1a161efc5e6972305625a743d48f530f7207cc63c8d0b0f7e4efc3d587a90886149c3849761262654cca5287ba98f31ed4568950f2b6655e498989511f9e5244baa963718f23dd4bb5976729aa4adc91387bf0f6a2544baa976b2ece53543dc957900ee01e4a8782bd262604f40f18ad12bbe2d6c50e82b117de1eec5ce8e7725364cbc4de94a9016228147378e272aa63c143db8b1d05363bb47468ad918b649c4806808900fe24f44b1976919aa3d9c98b8ebd2b862eb2938d2711bd15d86acb97611b313d4e22185270f7e129c29f96e50f7256d47e781f32a1e54cc9418f52ad3b5c8c52387ab0a4e4efc68587bf179a1e9c49d87b916b6) (ReplayFast.packedGroup 6 0x1edc0f192952c26525a695c7b92c661edcb4687ab07f6149c3da81e30f523ef43de827f055e5a6c221938b1f321c0cb098f33234e578c8b08e43292e493c68996511fde353c69586e51c664894ace910d211138ce32b85cca26f44dc9b54ff98f7a3ef42fb83fb0ec23fe471951afa34e4584adc8d4eac671ee47de963305825a52b19d633235e57a43d551af9f7a1ec48d7963326a6129c3d492171cfa54dc8f752178f7a3ef43d891af2c664d4c3d486570a7e0d743b087ab242e149c1fd92411f9e0dec1c3936b1fb6405c3dc81e3028e39aa80bc7b50e1e405caee8f730f623ef4aa694569ee7165c70f53538f7e1dd49a956338f621edcb198f730f5158ce3dc87b7235e1ec42538fbd2c661decb258e7d2caa1ea47b8912320f63f3cb048f6b273958ce8d787b11f7a1ea4b1987bd242e1edab19d63306260e1c7b85217841a3ef43d487b10a7e46bc25387b90f56149c90b9307028e1ed48c1837b070a4dacb7f91431fe5460e3d585270f5214fc2539056adff1ea432b87b10a7e129c2bc85cd1e865bfc6ba8ce71c15485e29384a70886459c9ce51af8f62129c3dc8fbd058a46bc3d49537242e1ec43d487b9058a3dcc3dc81df1f7a1ec48d7877b094e1ea483d953722460b1432b91831f7a1ec43d491af0cae1dec253907b25d2448c8c386a522661ed28c1d3d91ee23f3c1c38deb270a5c14b9552178f6e485c73e91ef8f523dc47e7938724b647ba8a6c7b10ef645348c151af8f720b143d891af0f523dcc3db95e90f553dce3dc81df0a7e054c7de91ab20c63f3cac5936b1ee546be3dc82c50f621ea48d791870f6a165c3c68fbd0f720b143d486570f7a461c3df820d20f146be920837b26d646bc3dc81e3028e0b147e78e6aa35f1ed42cb87b70f6a1ec43d4853f094e3ef438091af22f61b8ca4151af8f52195c3d8835d0a7e1edcae391af0f6a1d849098e1ea35f337c8d7918ca4831edc3b087a90a7e3ef41ae86571ee24904753936b07160e341c797012e6a37ec78c51878f623ef43dc82c5230e3f3c6f551879ee24dac2949695028e129c98f939ca0f31ec429f87ab07f6149c2538fbd2dfe5c1483c9186ae0b1ed43d5870f07f6149c7de9705200e381417d91a8ae0b14fc70f91a7202e144cb8255dd998a5772b7fc7b12dfe41ea73ece7d1c093b7e76f824f238941e67a291609c2740bc7098d711eea41e280bc7ab05f2405a62fc7bd22125cc46a457038f625c0c62f803922195946b289008ab4347ecad04d378f5234dc79d83532b8d5a0e3d4853b228a351c835560983ba369cb049682a3130dfc8c44eada9863ea4a6a90d3140a3ab2869cfa715ca4fe4ac38baf0f7639845ce8bef15b2320c86996291f5e55dc9288b1cab1356243df50438eaa55aa885c6631e2d3f9629f8fe4a603110498055f78e12365690093ba9f7b1eac7de8d230f513b7e8e282532295586eb0d8edea79f07fc159812704924f3a9ecd3a326d53b7e3db81df040e0a8476f93d901ca3654afb910b0236066c8214eeba4aa433450290b0ad5737649609766aaa32b3c3da8ae51f4e55427decfbd2d563bac8b287b721424b1c3d596ab22ca1edc85092510f760fec9df87bf2bde3bc47759563055a3ef43da87b921fe455c3dd80b5187a581c62086632d6942863df93bf05821ee28b2d6ab1dd64efc3df87ab0f52459485093bf1bee1eec3b083fb0f7e08342938e012d36424c8b084430e0652448d386e318e545963d487ab277e1efcb5587b5257e5904af79165277e1efcb5587a90f5657a43da96411dd64a7cab18e012bde02d41568fbd0f72408cb4e84432922567c61e8c41044a4c0aacfc1f103ea02d410682ad04fe567c2cb86e30dbe48c41118cad1f324f3c64b81a52c3d45968b297330f7537de6e38df6a1430b043dc561f8336587a6fbc7bf041a558c94f8df72e0d3bae77590a10f62129c3d585271f7a4efc98f925a9dd71ed485093bf2d563ef477587b724a21eec3d487b92436077c3d884a7277e5aac85095ef1de21eac29387bf24560fec8b08e0b0886562c7028597263e565ca0094d89dd71eac9df95e90f621efcb5582ad21420834ae695ef1de2149c2538fbb04fe1ea477587b51c161ec425385272dca385437186df0dd2464c9b18d4f1c8615bc84293871ae20fc480d4eeb8f621ea43d58527094e110cacb50a1a77e1efc16087b89bef37dc85056ab8f561efc7de93bf2d563bac3dd91bf18a60ac4af287b703d61ee40a38c432d3e3e8410c911322b24bac0cd8e1d2c49579662991bf0f563bac3dd83fb2d56149c3df8fbd277e1d843dc925b18863f3c03c807722ae3b946ab91592bca45843dd8761251e3de2629c7b10f56129c8df96ab0a4e3ef49df931f24b546fe3df93bf05821ee2775d6ab0f7a1eac29387bf1f7a4efc10382731dd61ea48df8c5305623a643db96890f72496c0a3940f18863f3c03b915722b2110c38d94f526c24fcc9c68f3702325ba47ba86db0dd236047218f972b723bdc9b18de525263d3a629d1bf2d564efc3d585271f7a1ec42538c52a37f4efc3df82c10f714bbea74818b1d893bae3df93bf040e5aac3de87ab0a4e3ef477592ef05623a643db96890f524afc3dc925b028e503c6218fcf22ae45648c0871b0b2e4a3c7d093611e6e46fc91a8e43068a4d8cb9d8d8aa5df3bacb5593bf0f56))) (q (q (ReplayFast.packedGroup 6 0x3f3c85c97318f7a01e48a897312e0d5d468a287ab0a4e129c98f9530a28b34ac3d58443271e1c0c1fd85271f7a5a543dc9145227a3e4493087892ea2529438d8e7d2e5e33342d093e7213a1d847ec807700f21ea4997865719ea51a27eccd2b2ea21eac221871b2e5e1ee48a2913d1f224984a5293070f6a078ca4e509d8b421eac221938f199a4f9c98387b503c615fc38d913d0e06578c1fd85272d2a1edc9e8909d00ee01e47e791510b8e4cbc7ec8d371a7a5a0c80096510bca454c9d357519a561eac8a2913d1f221ee493087030a4e0fec22191a71f7a5a543de8213042a0804ba887612b7e57243da95dd22061ec2ba8cfbd1a565a548a287bd102608043dc91510f5644f47c88b5b24c25d445f78ae5137a37646ed87030886578c29383fb234e2f343db8b1f03be4f448d596ef0dea27448f3937d292628143da8acf21ce59f47d390cd258242f48f690d121ae3a349b48acf0f6a2c7c3de82011736084c5d780e7221a5bc464e8a4718aa55447578eb71dda038456c93b919054da69b48fd11dfd4df63d88d2b1f7a5a548a2913d0f7a08043dc87b703be129c78b937d2a9a1eac7c8926122a2417c854870327a246ac10a85270f5214fc94387b52e0a591c950936b19cd4df63dc8fbd1a565a543db87bd0f56451489e8f9124c21ec425391510e06077c9e8905f2356080410a83fb0886578c9be85790f5214fc94387b51c4644a42ae936b201638cc68a861f1d514df63d587b1094e149c9be87a89fa33f449f352878f6e3bc40ef928700b2067c82051458f5634acba887030a4e110c9c78fbd2d2a1ee48a292270cc61c6c93087892e5e39f466685a1266215fc38d86630e060fec29393d1213a3f3c6d985c70f6234dcac4962320114cc63db93310f625dbcb4c51458f5634acba88443271e3ef4b4a914522ae555c8ff93c32e6647fc8ab91450f5634ac38184431f7a555c9e184a70ec21eac1fd85271a12424ca3f84d922a95cceb9984af27ce3ba466594cf27521ef405a82af27123ef42938ce31ba63dd40d58f5a99c74e24b4c57338f5634ac9e18f911f7a555c221938f0a4e3d5cb998ce325c94cc63b086630f561c0c29383fb0886469c99895dd067e563ca3b51ff9a561eacba891450f7249848ff93892d3147fe7de87b91a5645148ab969524c244dc8ff87ab0e06110caf183fb1aa632cc337901b1a0e11b480e841f1eee1d843de87ab0e06149c1fd8443234e4e3c7de96952b963c5c6d88f23243e475a6a9cfbd1a5645148ab8d530dba1b843d5870308861d8429383fb2e6646bc2b994350f51354e3b087bd0f56110c38183fb0a4e3ef4b4a8d09235e3c5c77485651aa61bd28ffc78b0f121eac22187030a4e0fec8d384a723fe0fec36e86e123c639fc84951ffa3fe406c26e9092a3ff1eac293870307f6110c8d384a71a12424c8ff8ee909e2559479c952ea2af3ef469596950f7a451415780b50f565d443818443271e149c3dc87b722ae3ccc7c893c30cda4bac6899389095e4f9c7748ccb1ca6374c9d48f7503563d6a689cfbd2d2a1eac22185272a221ea2975c5272d364baa799cfbd2d2a1eac38184432bc6149c1fd91a724c244dcac496232d363c5c8b08f330dba1b84689916323c5455e3de87ab1a565d448a28fbd2d2a0abc221938f0a4e129c8ab8f91278619b4975941b1d7e338c26c8d74a5d70abcb6392eb19c6516a8a2c7ab0a4e34ac22187b1228a4f0c7c8866d0f52548e9c39522a28b1ec43d587b924c21e243c591450f52517c7de8657290e1eac293870307f6110c8d387612bba4dacb0d8ee92ac9586e32b866f2a9a353c2b285730d2e34cc71988670b8d55962539565212615cc73f85cca28b1ec43de8fbd2d2a1edc1569156ac531ed456794b0a2af34ac3dc926103be1eac29384a7263e417c85493d10f161e24ba8870307f6110c8d3938f210e4bac74f8ef107223c5c799936b0dba39fc2e44d2b8f7234ac7de82c12d2934ae90d8d2b2d2a3ef29ecd1e1235934ae7de87a91a561ee410c821b041a1ef49ec857f22ae1c6cb195157a2ae496c3da4c83990658a269bc7a90cae1ae469b9144ac67195c71a4d2b9a561ea4b198fbd0f56149c1fd967d2c361d84a4395e90cae43f489590fb0afe475cafe927726ae4dac34e8e34a1fb3ef4a4387ab0a4e0fecb3e90fd0f7a09fc7de94870ec21eac29383fb2cfa59947fc824d1df2475a7fccfbd0f56159ca4387610a4e0fecb3e870f1df23b7287ec7bf21fa3fe2b0dcfbd2d2a1ee4b19961b1a861ee43db8d2b0f56149c1fd967d1f7a5cac6a187b91a561eac29383fb2cfa1c3cb19968d273215749f3910aae571efcb9586651aaa399c7ac4d438f7258cc3d587bd04fe350c88296951f7944163db95890f7a077c1578f99220a08a48394d438f7234acb198fbd2d2a1ef49c887ab0e1e0fec293968d1e6645842219075234e344c6a187bd04fe0fecb468f9925b25ada695cfbd2d2a34ac258963327125a62695cfbd1a565a249da857f1cfa1eac29387a90cae1c6c2e284430dd2565a67ac7a9068a0d4c26b8cf52b8d4ed6b1993b5271212c4b4c53b59a561d843d583fb0f721ed40a387032c661ef413f8f9903c6149c22193b520663fbc8d750338f6a09cc11490329fdf15943698fee9a573ef4b4a913722b21ee43da96332d1a1eac69583fb2216) (ReplayFast.packedGroup 6 0x3ef48e194871f5a149ca8884ad1dd2580458e8bef143a291c1608bcd15ca39845ad8b9d0e123e9c7168e2b249a27449d48f990356069c0d18c5d2ed6321c7bd92a72eb2374c083911529aa435c7e7837b233240f4746893d20c23e4c0ad9653159e52c4a7e4c598f6a078cad98ad1140a1ef405a82af08864c4ca4889512eaa439c69587bb1f5a3ba458e96af17de291c5e685271f7a195c5728e61173a26f46e592a729aa4adc7468c591c8606ac9148c8713a2374c1c3909898b328743de80b5055e25446e58a0f144a5d5487392a729aa2b4458e8fad15ca080462c91851cc24e2c7638223044a4aec3da92ef2c7253a295dd3832ca62b64a7e8aed2576532caa9931b188a536c7864e118886149c7de87a923b634ac3dd8fad0cae2b943de820118b21ee415791c316b64604b4d8a051c2201e47e796eb22ce291c6918951221e5ba45e6951b1f6a5d5467591c126b242d44e890e704961ed4567916d260e3bac8e28fa728f6478449e8ddd2ed6375c86b91ad23f63ab2708d1db0f721ef43d48e1123b63cac7de91c30f521ef4a4392bf2cf22b3c8ed8d2b0f763eb47d38ae50f7a0abc3d48fbd238608049928d23148e28146e690c521ce43346ee90d727d2039c0728709143a5a6c22185270cae2d6c4de95b92d564b04a6a8a0f144a50ac72181a72452408c4e88bcd217a3bb4869542b8f763eb432b87bd016a0abc100942b27523c845e691e1293e434c66293da9c231ed47089226a8f7521c1a2947b0bea57fa992c2010f725a6c8c084430a4e195c157931f264a4804ae6922727d2464c3da8d9529223304b7696fd034e4ea2b3cc7b903c6489c73581472cf13ff63c4852b0e0a3ff26cac7b50b2e129c38495cd1b29476e3d884a70f5214fc7de835d0f56149c22191db0f6a41d469587bb238654dc3de82010e124c946d98c810b2e0ab49738ef12402464c70593bb0ac2189c2b990692202093482f81a71d8d41d63d587b107ea13b483a8d071d05464e3da85972326353aa9bc7b50e12110c29387b106ba14fc25394871ad654dc89090712a4636449f887891ebd476e3d887ab0a4e36cc3d48c8123b61ec43d585271b661ea46408fbd06ba14fc25391c3290e195c6d58d6b2a6e1c6c8908ee924b63c7c7a04dab95ca36ac4de89511b9656cc3dc81e31f7a470c3d487b10f564c945f785271b6637646408fb114363ebc5ad8d2b0f761ef41008e9f163a496ca4e93e926b23b24b5f905f179a0524b858a0503ea069ca939367148e562c76396531d1a24f476f93812ed23c445934dab8f72078c7de87a90f621eac2938db3190206a482f53258886149c3c693251b55576ea279280a327382c8c94f5f9ebe576aa4fce0b293e334c8f151c39a563ef48e190870f521eec3dc87b70f6a1eac2218fe50f6258043de935b217212b42579749027a4d6c3da871b1dd2319c766913d19453f9625390b8a10f34ac84387bb0f6e470c3d487ab0f72149c22187091fca1ec4b0087bd2d5e50f4bb05601854208049574fe58886129ca728c812a61421e8e187b70f7234ac3dd8fbd0b2e421c38d87a91c1e1eac38d8443292a50f47154e0f8cae383c3d884a70ef63f92957d6af2922335a94acce12501421e8e187ab0f7a110c69587bb04021edc1509087252a1eac64087a8a10f421cb5787a8a10f1ec466b94910f514a563db87ab0886470c2938d2b0f761ef410092952b2e1ea28e1c7b924c234ac3dd87b703be3ef43d585272a36417c8e187ab0e12149c3c6884b0f72498469587bb0f6e0a840ef8fbd2742562494a90870f624c7c0d4905ea3871ed40cf91c2aa371e34930807700f236cca8d87b0ac571c7422786f6a173149c2219596a277149c2219760a44f078ca49d4931cd654ac6ff51458f1a599ab3ece8d21b94bfe97f8b269a5734acb3e87ab1f7a5a548a29313244d45168a2913b1a565294b3e513baa1e1ed2b3ecfbd2d2a59f498991450f7a0a1c3d587030886578c293913b0f620abc05a90b9227a19b43378f992c561ea4a48948b270e4abc6e950b9a2761ec47de8d2b2d2a59f498990b90ec245143de82870f56110c9c7870307f6149cb008ccd0f5241fca88513b9f7a5a54b3e87ab19021ea2b3ec7bd2cfa02d47de9695228a44ecb98967d21721d848a287bd050e34ac3d58443271e1c0c1fd8fbd2d2a5804666907f0f723ef469596950f561c0c29383fb0886469c8a287bd050e42e4ba8967d2e621ea4a4891eb0ec21ef41fd95bf1efe59928f5c7b503c647ac89b8761271e36048b38cf51c8141fe9f3855f1dba1a5c100907eae631e34b984cf58f7a0a1c3d585271f7a42a467a95c9040240340b8938aaccb1d841fd96652aea493c8eb57319f7a5a543de967d055e42e43b09145050e1eac1fd87b92e6246540f187b52b7e59947879433044e49e478b567da1721ec43dc9751228a1ef41438fbd0f56149c38183fb0886469c3b084a7263e1ef4b4a919503c61ed4adf967d0ace413477c93d70d2e09347cd50b98f6e42e43d887b91f7a5a543de9145192a45447e54c958f6e1ee47de8d2b2d2a5d4498981df228a1eac22183fb0a4e32542578e7d03e6418264ad5110f514abe7ba8de3255e32546a680352c2939f63d5813d23d61ed4b3e8ef8a1733ef4b4a97510f5632043d45751aea21ec43dc8fbd2d2a45143d585272a62)) (q (ReplayFast.packedGroup 6 0x129c74087b7068e14a47c68fb71de23f9ab8bc7b50f4e1ebc3db8647068e1ec4253877b2e2e36327c6c7b51c163e3436b91e2a89751ac82882072a913f8e3d38e810f6e3f8c3d787b52ab63892828c7b30f6a1eec828944b28d63a143de50518f5a1ed4a9287a70f5e51ac3d9915d0b2e414438d92652e3a383c3d45265a74657d43d45051a8d63a143de51758f6e0d1c32391750f6245f46578fe320a2156c932546baa4a1ecc8ae87af0f6a1e9ca3593e9281e0ab43d887bd286e4e8c3d691a318c950de3de871b0afe1ec425393e92a82165c3d38529273e478c71a9437229a186c3db93512d0a4cf428690670df151ae3d387b30f6a1ebc71187baaa4b1ecc3d787a71f7a1eb4227950b0f513196294940918ca5492a25c44f28955c5e7f386210c2e5c5a8aec7b30f5e4574a3594d30f6a4d1c3d3929d0a524b8c3de820119e2514c9ee4cf1a5c612c43d693a50f52390c6788d8ea68f1ebca3587a70f6a191c8ae8e5b068e1eec9a387b30a5233743da87bb0ace1e9c323834723a65b9c6fd4cdd8f5e1e9c8ae87b30a523ef43d6941f27b933ee67d8cdca53b3ef43d696590f5145763d387b50f5e1ecca35955b22ba14a494e907127ce363c3d4529d8f5e1ed4a3587a729a61eccaad929d22ba14a432383470f7a0abc100908f1de20a8477087b50f4e1ebca3587b32ab617e42fa8d7b2c7a1ea2770cee10ab64f9c6fe95fb0f5138963da87ab05f632dc3848e251a95363ea438d7b2b2d45767de87ad089e542c3d4529d8f724a743de87b528d61eec2b387af0ec21ecc3d385290c8e0d1c38096e70cc64574b6887a8a53b1e9c3da87af29a61ecc3dd929d28d61ea41bd94871b1d4a7694e82c11c014126a479048a9a71ec43d787a729a61ea26c7c7b50ace1d843d38647068e1c046c796b91dba45fc1f98dfb27e218547ff82f11bdd51aea3587b89b1f1ed43d382f71b1e48f2672cce519fd51ae3d487a728d61ebc3d98d992ccd32c63dd87a72db20ac48bb95a322b951ae3d787b528d61edc74087b30f4e388c3dd56819af6552aa35d46b0f6548be9f8833b245d4a767de87ad253a1ea2a35c7af28d65a043d491450f4d5a0622187aa9b33110c3d5546b8f6e1e9c3da87af28d61edc3d387b50f5e14a43d58e23196e0bec22187090f763664221954b0f5136663d895170f7a4e8c6cc939f0b3a4fc49f394f91ce60cec6a29680a8d71eb498687b128d61eeca8b87bd281244f4737546b889e3b3c380852928d632c41c0939f0b3e538423a8fd4a8d7113c29493e728d63fcc90e837f0cde4ccc2398dc2a53b1c0494e93cb255212bc7815681ae1e4172925c5972aae3f8c6bd924aac57198cb1550c3a1865a026c8ce972a8d366e3de86b91b3541963d887bd0a7a104c3929064ad731ed4323866d0cde352c9f896b8a36b110c38387891e69497e384925eaed324ec4a89768a9db05cc806513b8f1a12fc22a9054a31f1ed417d918e9ebb115c77e4e258f6a167471250e7a1ce376a813d027101e42127e0ceb11f8138de4e78e370f595db649d976d0f4d367e2cb8f68a5232b94a6a93f92d2e553c9c192a5252138de3d589bd1f8a38da626cc4d164d337e66f8df89ecb2b947b28d9e9a4f1eb469387a8a15f4bcc8768ed5175d4cb6730932cac2f4cacb0b91f7215e3d72632c37f1d613b5e8628ed69d6f0d7475b53d98cae4f62a54cbbd2952087c6324db59a561eca8e1d40b179a470a708d0a9250552b63de87bb1cc22e745d794ad16663ebc86e95471c214c2e4de92c09ec72f347b14d858f761d842b38d84a2df2e6c8f84d858f5636148b7930a9c23438c9a08b9d0f761ef45d78e611c21424e8ef8d66a95b437c59d90e3256a52b28edcb3b2c7652e26e5c9bd1b9552b687493412959470e8788bc52386360a708d2f32959470e7b191dea70b43b49798e611759384e5d08e12a1d72b9486b9583256d3fc667f8ff0a5e74bcc8754e13a5e62eda95acb4116a9437e59f90dea19b2cfc5aa4ddb9bb6433292ad255219943c65f790f09d372fbc74d51df97de477a731ce2d1cc64ad2b81c2872e054d2e9a587a6abe757cc3da4eb79d6e384a77ec84b1df934ee4108d3aa31312bc8c45145a28a1eca85cd0b90f6556c625395b0acf759ec3d94fb99f721ed2b69d6d30f6d4b9e97387be98eb31d43d556b199625ac29e5c54127954c061c09300ab9b57343d7543da87a1efaa7fd4ff0f655dcebb987b2a4c349849c2526da4da594aaf8d5f10f5534ae69587bf0f52348c3d54d2b8f7234ac3dd8fbd23861ea470891db26260b048498db50f721ea470891db26260b0489d87aa9b6b1ed40f1813d0f5642e425694870e3615fc6da867729d9476e8e18fbd1c224b8c8ed87b91a561eec15893e901ca46d470891c31f7a4b8c8ed8d2b0f7654cc3d48d910f5546d63da91b52de63e8410481a71e6d53b6a438ee90cae1ed4a768ccf1b02422c2e8525f8e36497a89dc7092275424e7de948728ea3ac43d58db5a17212b46334d918a4e41c4a4394750e3615fc2cb8d911b6a4f9c9b183f12e76424a708c7ab0f72476c3de8d2b0f7608047de91c30f52521c5ad85270886384498982c1057a0afc6409511255e58042568c590f7a476c69587bb0f721ea470893132d5e281405a8c81055e110ca4889512eaa439c15e82bf04024614957829b2296) (ReplayFast.packedGroup 6 0x34647c3553d997e1efc3d987af0f4e1ea4a9e96cf2cb21eb2b67c7a90f7e3ef4738878d2d9e4a12a9ec7af0f661ea43d38cbf0f7e59643da953d0f4e1ea46f187af0f6632fc3df96d10f761e343d887bf096214a41bd87ad223244743da87ab257e0bec7de86571ce24de43d68fbd0f621efc21e8e4f1c1a1ef413f93cea6f34de479294950f561c2493785971a195256a4a87bc9a1b343463a8e1eaa7b54f465f87b30f4e1ea43df91270f554a169429680aa7b32fc3df87b30f5e1e9c3da87a92a7a5964aad87a7068e1efc3aa837b09621eb43c68fbd22d63fdaa9ec7a70f661ea465f87bf0f5e59643d787b3197e54f43df87ad1f7a12c43c687bd0cea3acc3d387a91ce235ecb33553d9bc61ebc3d987b70f4e1ea41bd87b10f7232fc3df84b10f761eb405a81ff0506054c0f9953d2b8600d47558c69205e407c7ba8ef29bc7378c3d987af1f7a32fc3df87b51d121eb26f1c7b3197e5a543d753cf8f5a0acc05a93cf1bc6324265fccbf2d321ebc3d9915d1b524c4c3d391590f1a5044a9287b69b535a646d48cbf0f66457498987af227a1e344258f89281e45f27c4d40f1f1136a665f96990f5e1ecc8ae87b50f5a36a47f38fbd0f4e4c4c3c694110f6e556c83893e72a493f9e6d487bd0f664574989878d2a915496a928fe69b5332fc8ae93130f661e343d796990f5a44f4100940f0f7a3ef43d8840b1b5132fe3da87a70f5e5a643d9915d262632fc3da87bb0f5e5a641fc915d227a529410687bd0d7241b478095411b360ac43d84cbf8f76330c65f878d1fce3bc48b987bd2d8e44b2a52d13d0f6a1eec3d387af2d321ecc294915d26261c04a5287bd2e52491c91993e722921ea2896d12d0f615a663dc87b322ba1e34b4c55d78f4e1edcaeb83470c8e5162b4cd15d2d324c4ca0787b12afe5a643da915d0f661ebc7f182070f4e14a49898fbd22b21eb474087370e7639647f687b727aa34ec1a386472ab64b6cafc855b20b6417495691471a96143c67d4e819f7a1eb4989820722b21e9c2948e81281e4cfc7428fe70f6e1ec4aa087bd1de20d1c323955b1f764c2429e8f551d761c9467287ad0f7a104c29e837f0a26473c83b8cff19f13396a2c8e4b19ca419272cc7ad0f4e14a43d8853d28a6113c72c5699a2ba1ecc3c696990f6a1ebc8ae93130f6655fcb398e012db21ef43d387a91d421eb49d195f4adb31ecc3da87a70f5e4574abf94532d321ea4b6887a926261eec3d38e010f7a0ac46f996d91e0244f48bb8cb1223e21649f55673a60a1ebc3d98fbd22ba5a641588f012afe4c4c6f99673227a1eb43da87a70a521ea4b6894210dd2529c13591c727fd59ce3d996730f4d5a663d887a90f4e5d2c3d7557f8f664574989878d2afe503cb4c53d9ada24f6282cc7a70a521ed482c87ab196e48bc6775699aafe1ecc8ae878d26261eecb4c913d0cc645e2b4cc7b50f5e45743d9957f2d321e9c3dd884b26263894a5297570f7a1eb41579729016a1ea43da85970f761c043d387af0f665b4432b913107860c347eb4e2586f61ea2b4cc7bb10961e349898fbd2d321eb489e9756aaff1ebc3d887a72e961ea27c4c7b11f7a3e24abf4ec38f6a1e9c3d582fb0a52191caad8ec31c493e063db8f81209155fe3d884a71f7a4fa4aa082ad0f7a1eb438e957ea2631eec3da91311a9e158c7fd54a78f6a1eec38094a7247d3aee75d93e8a2bb4c148ae55c18f5612c43d387b5220e32dc22186812b81575e3db86472bad50863d385d31c16323ca10515da2ba1ee2a92cef12ad545763d9915d0f5e1ed43d3952528960b042cb90512ae6367c391918b089e4c3489c87bb2b221ec4a6e87bd2a2e335c95587b699af14a4a8b8cd70f6e3bc41a3864725323a4cb388ff0a0a31ecc3da87a71cea4142a6ec5972272113cab994dd1f8219dc257921ca557191c1a382012a2e335c778956b095a4f9c6f792aaa0a31e9c3da87af22ba1ecca9287ad20a23974b198e5d0f4e1ed43d787b328960b043d6971f20a254948ae90a52a2e1ed4a9287a70f5e4fdc58e83471cba1ecca2582c10f5a5c7c828915d16b64314985934f0b2e2f345238529040247cc66b94d51de255447d394dd2a3a4d2c94c4fa795ca1ed47d38a47159e43144e8930b269e376c6ee90d71d1a281450787a7295a2c9cb148ff50f6a165c29484a72c7e382c8c787aa9feb2874512976d1fea1eaab19c7b72a2e1ef49d1857f0e3658cc3d450a58b2e1ef49d194dd0e3641c4a8e91e327ce39cc8528e0a9cbb1ed43d9944b05823974ac387b720a20a84ac24e5d8f7a1c6c72e87aaab0f1ed48ae8fa715ca512c5238acf218a1eb4985934f1bb6377486b87af276e53549fc95870f4e1ec43d982c12e3e41445e6952524962d6cb8487bd25ee2c741509584a5ef5544a568b272c524bdcaaf57098b2e5374b84571f8a520e0422b939f1e4a374a828c7af0f661eec3d38e230f69492e3d3955b2495512e3da859728961ecca9290510f5e5c7ca07917cae3f54948ae971f0f7a15fca2587b50e4a55b43d987a728d6414474087b70f5e556c103940f22e959c63db84ad2ce24f9ab8fd46b20a2081caa451758f6e37ec8ba8def2e3e32bc7789414a8971ed42cb87b328961ef4a92946b20a23a041038f8d281e5c5a7c6d051281e54948ae944b0f4e1ebc3d687b3274651ac82882070f62)))) (q (q (q (ReplayFast.packedGroup 6 0x5db499a87af1b5e433c7b28e9f148e287479487b10f761ef472d8a052ed252bc9b393131cc22e745ad8baf2a2e1edc58e8faf1be24cd43dd94f90f623eb43d64df195ca594cb3e90e321d243c46b391df21be502c9a0954729f228743d887a70f5249fc4a8893b0f5626f46f88cd51f51396e3d48d230f553a7e49d90c50f4e1ea493f89511b964d3ca7c92a71bb61eb44e8976d266a1ebc6d790cf1eca1ef43dd82011cc22e745ad8a1d1e521ec45d78e9f0f6e2c747d78e5b140a5da432b87b306f614a452394af26ce410c9c4964329fe150c79294bb0f5a53e47d687b0a977594ca5d967d21c643a48788d8323be437ca0593412a8e52e4b1d8c47230255acb265043a9f24cd43d887bb281e396e99a87bb0f5e3a7c3db87b90f5a1ea47b287a71ce2396c3aa87b306f61e3429484b1208659dc68e8ca92bae392c32592590c824e948f4913b29fe415c6c78d931dd23c942bc874b1a7238f29d2c7a90f4e0dec7b287bd040253e43d887ad016a0abc8838287027a4e947398f9518c653b274fcf650f7a53e43d882af0f523a7c69187aaa66b1eb499a87af1f7a1eca99ac7a70f661ebc294933527124a94a7c893b0f4e1ea493f8951148e1eb450e8f291eca4cd45029769295e1ebc3d9852906f6590c7928543271253fc3dc8c5f297649b49c487a70a520d1c7ab87aaa4db49b49e187aaa4db1ecc3d7933518be2b9449d90c50f4e1ea493f89511b964d3ca7c92a7148e53543d68a1d1e523d943d88a052ed252bc58f926d26021ef415787b91d3e2e6c88381dd2a56418c32b975926ce14a41bd96431e4a4e4c5ad80b5175e4cb4871974f23f232f41e18dd11fba31f463d8d7d2082405414f81f503e203ec78e52a58f6e0d1c7ab87aaa9771ea432b8ae50f4e14a41bd94bb23fa42dc56892a51e165b442cb91e32daa387aba7d74f21d242dc8788a3114664a946c1850128264bd262fd10729f21ec43dc8f652a561e9c3d685292726039c07287a906f61ef405a8e7318be4c4c01c96cb1b4d5d3eba79697265a438c87490f11b06477c86f940b26823644a5c958328494cd698087b30f4e1ebc29487a906f63d943de87ab266a110c8088f7529ea374c25684af1df2195c79391712ab21eda808c7ab26021ebc3d987b90f7a53e43d887ad016a3d9415787a90f4e4044ad48d7d278646243d583fb0a524224ad193e12ab146263db91891afe3c9a980c7af0f52348c3d556cb98ae5b2a739d3610f553ca66e58f28a9f31ea43d3974b0f5d3e463de8f65041a55243d793892a854cb674b967ca5eb52e48ef8d9125e94b3e50291eca85f0ab49f492e7271250ba77ed4b921d2551c77e51c3a1d2470aaa7d74f2a9e46dc9a08d77297652e459d932b259e43b4878932d1b053a6e87193411d35424e96790ed21e2359c996d1df21be4cb47b152f5a5ea437a74dd40b25e63a6c86f9092aa871ea43d387b3089e55527d4cad12976509277ed0f12682360ca0590df23bd42be59d92b52682502c85790f11b06477c86f8f631ba23bf48f850438f5e12c48215097a12e1ee27b1cbc71ec53a6e5e28e9aa1bf2f147b1574f95b65d3a878cbcd21e143065e690c0a87350e486f4e8d9d1a437a86ed43921b9530ea618fa8a87f50fcaa14d8f9b1e1ecab81d7030f595a7e3dc81e32d3d36be6e58daea27744ec3d955b1ab621ecab58ccb52d6143ae86790eaae535354b8990eaaab35564b9482a12b914f0e16087b308864c4c9e18f910cda53e473984af27ce58dc7748f25260151263db8761289153de3d387b30a7a40aca7b55398f4e1ecc25385291f7a40aca9c87ac9ecb3d943d755a195ca56827b2c7ab0f7e348c3d456039dd24c02a8ccae52a32580c7b255a1ab423d928fccbbd177e47e4369964c9e4f555c79353358f5614cc99a4fc3890e122c7e153ef825e07cc9f75335888e4cd2883d1070f661e9c73a87b4a20f441ca0f87af0f661ed4aa585970e364f643d45107a20e4b3496b87f70f6a1e9c3d987bd0f5e14a49c4943d0f56388c76195c108861eec3db8e9f2a221ea2a1ec7a70f661ebc96687b50f72388c76187bb0f6e4c14a1e53939eea4e4cb2152d78f4e1ebc3d992d70f7e59643d452d78f4e441c9c487b30f5e1efc3c687ab25ae3ae2966c7af0f4e1ec4ba587a8ab831ecc3d7878d2b81478e2cb85d70e2e478aa0fc7a90f5e1ecc7de91070f5a1e9c294837b0a82590aafbc7b50b2e57daa01d40327053bf68fb932aaa97552c3d7910727121eccacc87ab21721ea2aa5c7b32a96113c3d387af0a52441c9c4919d0f51552e3d987af220e1e9c3dc954b1dfa039c07291e5283e1ea496690589dfb1ec43d487af2e961e9aaa5c7ad0f4e1ecc3d78fbd2a961ec4b4a87bb0f7e1e3488393890f5245148f48efd1f5945be3d387a924fe5da2996d32d22dd441e3da87af0f66441ca9e8cbf0f4e1efc7de87ad289e5d6a883ccbf0f7e54f43da87a70f5e1ecc883944f2eb5441e3d687af197e1ecc3df84b10f1a1ed43d38529220e4acc9cf87a7197e1ecc3d787bf220e1a046bd8e710f514e7e2908f25273e364c73887a8a20f1ed465f953d0f661efc3c691070f55552e3d487bf0f1a552c738845508ae5d3296bc7ad1f7a4b5c3d587bf096214a471852d78a1a143c3da87ab05f61efc25885292566165c38492d72be23fdc7dc87170e42) (ReplayFast.packedGroup 6 0x541c3d987ab08861e9cacc96371e4a1ecc3d395991d7212bc25684432c061eccacc87a70a523d9482a86771f45415638d90552a121bbaa83d5071d624dfc88355079eca53dc2bf871b21461ec43dc8eb1220e07745238b5b0f661e9c3d494750cae541c4e88e7124be1ecca7b90a30f5239c4a8389d11eca1c6c3d887b9220e3ac40ee8a4716b63b54331958d2aae2c7c3d589bd08865cbc8da930727a243145cd9589044231b292fc7bb173a56243d589bd227a080422191b524be4e8ca6785c5261e1b64b6987a90cae3d9498787ab28ea1e9c1bd871b0a5238eca388f1b26ae3404b2690ad28dd5b4e58f96d329524312a37d46f20194316572893b218a25443d387a924fe372cbb394d51f26439c875965315a247f49968f6529ee1ecc6b58a1d0f62438c5029769188e36449a092f321e2360c8ef90df1c2654648614e718f4e0dec7b2871b0a5212c4738913b29ea3ba479295baaaaf3d94a3a94872aad533e7b2871b0f4e533c2d0963caa0f3d94a3a87a70a52113c8ce95072515428e3d687b30f4e1ea48838eb121460decbb8959926fd428e3d994f71eca1e9c3d4837b246d3ac63d38eb12e961ea2758c7a71d621ea485187aaa1cf28148734eb1a9ee1ecc7b287b70f4e14a43d494871d624dd4acc8d8f29ee3d943d99599290e319c3d54d8f997612b46c753758f523d943d987b729ee521c7589375266e35fc3d38f650f6614a43d4837b095a53d479294f71e3646ecb2787b71eea32ec6c7878929fe521c9168d6b220e1ee4698813d0f624b8c1a3871b1d0e503c82592c30c3e44341e38c8f18ae3ad46af970320d535fe6bf8b9d266e441c6988fb326ea291c86289510f4e1ea46e5976729aa5d643d987b729ee521c7b28d6b0f7204f450e87b125c63ebc1a38b1d16b614a46f7951d15a24adc7b781f3281e4b0cb5d901927120f0c1e083c7078a076492c8a051d2a50bc6fe916f23222eb4a4794af1aca316c762967d216e438c6358efca3771e9c3d985290f520dec25694f51e4a3dd43db94f71976363c3c494ff290e48b47b28f1b1ad6441c3dc8d31027a1ec497183470e3615fc32b8e87281e412c96196bb221a0f0c1e083c7191e0e9c92c8c571d6a46eca1792211f024f7c3b585d11ae21b647c58ec10f553e4e50e87b11f261eaa6bfc7a70f661edc6bf87b7220e34c43d994f70f52521c6f794491b5a5aea99bd3750f4e1ea47b287b30f6e53dc3d892e30f5a113cb93940ea6eb1e9c3d994f70f6e1eec6bf9374a3872e6cb3e91c2a6eb1edc3dd87611eca1ea4a438eb10f4e0dec6b583470a5237bc6a593752892157c32593372422323c6fd8df919a2336466d94452e5a575266fc6771f0534c63d994f70f6e1ec43d387a906f63d94a3a94870a521c6caab87bb246e3ac469887a70f520dec7b29475290e195c29483470e3615fc66f92371d6235ac2fa8def1af64f9c78d963d29ea53fc3c48f250b8e59342ee8d330bbe351ca4794170d6134c669895bb27463c9410094f5095a5a6cacc8c670f5534c67b287a70f520dec91b85290f6e0d1c38d857f0cae337ca4394751ad63ba42d08f1b08aa12b4b1e94f529fe1e2479285c72c9a177469885df2919555e3d395571afe352a91bc7a92e8648da66fccd10b8e336c66f54498f4e0dec3db83470a523d943b094492e8234b2a67d4cf2b225a1c9c25659ae863ba2a7bc7b31f7a1eb43d394f70f7e59643d454f78f4e1ecc7de87ad089e53dcacc950b0f5153de3d98fbd0f5a53dc3d882b10f4e424caed844f1eca1c743d497271e5a1eaa849c7b31f7a1eb422787a70b42168c9f395550f5135de6bb9092a677441c3d381dd2675470e87191c2aa33546462495a0988f52e46268afb188e3cba99dc13d26754e16ac487baa127424c9c287baa84b31aca125385973a4e12825c2092095596e3dd87612cb54f163dd8663280d437686e93c528714b0e88387b9027a3a1c96196baa38746dc9a091c2aaf755ec6619616a70b384c9c290f11b4a359a85fd6df0c72511a626cae5189955ee58e87b7265655ecb0bcae52c2d34b63d38d2d217d442688495489b4b477c86f8f631cc22eb48f856bbad761ee27a5cf4b104a36928e1c7bb17363b548e156bb827a5aea7b2cf651bb653e416087b8a9f31ee43d487a71bb63d94a7c87bd041a550c3d9837b0f620abc3d692f11c864c4c88381dd028e1ebc3d585331e1e348ca7a90b92e3a3c9436f86e920c6317caf055438f721ef46ed87af0f664e44aa153139eca376c98982c10f714c4e3d993130f6e1ef47b28ddb041a53e43d887a9220e1e9c7c887a70f7a53e43d88ddb1eca08343db93130f661ee43d5852d2ba637ca7c8c7bb0f5e0d1c2948f911b8e1ecc3de8f651bb60834a7c87b1055e3c3caa14dc78f5a371c3d597072302428c9a28fde9f231ecc9898ddb1f7a3e443d653138f5e1eac69187a8a05b1c8c78a5343a68635c4b6e4ddb9bb640b422787b2a05b1ebc7b287a71bb61ea481693132a1540b63d787b30f4e376c3d49555095e12b4a7c8f650f7a40b43d89727055e1c8c7748f2d0f5542be6359425167540b63d787a71bb640b43d452ffa5fe42baa38c7a70a6651c26edc7ad0f5e376c7b287af0f521e9c74f93130f660dec95393610f55376e7de87b2a54f24ec86287a70f5249fc4a88dcb269e53e49538ddb13a2)) (q (ReplayFast.packedGroup 6 0x14f492895b50f5547f69c18b1d23fa316c86690dd21e14a063d9878d25021a049585455a8aa1ecc227853d094e1eac9c7915b199642ca74bc7b31a561eb422790b9260e2ebc3de8deb0f62129c7d88a1b0f6a56cc5688a470f6e2c7c3dc8b5b028e1ea44a88fab2e965d8cbb58b33127a4edc74b94d5256e57ac8748e9715a21ecc3da95b3148e34ac4e7976b276e535495b95eb2ec62b943d88fb114361eb47b4962d0f1a49445028b9b2322438c9c191fd18b643b46eb93212cda4bfa874c7bb173a398487190e9140a46449c18c5b236e4d04a0590df2182360c8ef929528993f165238a0521624edca6a87b31ed21e2c3c4878d2c5a1ec4a2a8723089e2b9429e84a71f62286c3d589bd1f8a149c8ad870307f659846ec90bd2dee5434a5e95e30cda42dc243947f1d3a553a85ccdeb0f621ed43dc81e30f521eac3d984a70a4e42e498f96a49bd71ed46f596372c5a543ab1bc7b31a561ed46f587ad0f52150422796371f9e55e26f5cdeb0f6634ac3d695470e3a113c3da87b92d0e1efc3d4974319be58b473593072a560ac479687aa9cd71ecc69587ad1bd6551c3d4974319be58b42a0871d089e1ed43dc81e31cd6418c7e790a9241216842d1942d0f55337e3d98541089e58dca45838519bd5a1e3d98d2b0f5a113c3c696870f525dc41c29658aa8f551c3df87ab1a461ea2aa3c7bd0f6637ac3da95471aae58b43c696430f55355eaa387b31a561eb42278f9f0f51590e15787b31a561eb422787232c86355c2d0969f01ca3cb2b21c7b30a4e34ac3d6844f0e461ea42a09643285a168c79655478f7a1ed43dc81e31f9e551c815962d292540aeaa387b31a56273c3d4837b20563b5c1c383851f9e1ef45d787ad1bd6113c3da87b903c63a6cad98ad1148e1eac4de8fc521725dcca4890bd29863df425693e7143a5354b2292b712a24504a8b8a05163a4ae462d8c6b21ba313471d813d20c21ecc69587ad03e638ea626cb5b15a21ed4599935f189945063d587bb0ec24e3c38191412bc538ee39183171c75551e3d48d230f5559f6b3e954721e3438c9a090e9281643c486f8d669bd73a6c3da87b31a561eb46f58feb089e385c6f587b31a561eb438e844f0f6a3a6c7f587b9028e078c160906321521ea42a097710dd2543c6934e178f7e12c4a2687a89fd71ee40a381e30f6634ac3d68fcf1cd658b416087bf1fd617f42fd87a9270e451c70b4deb8f6634ac3d6844f1bd64b1c6f587b31a561eb422787b90f6a051c0f182c120c642a43d485412ee21b7c37493431a4d4b1e3df84b1289a1ea26f5c7b90f6a051c0f18fcf1cd61ee416087bf0f56348c3d44d67a3be360e6c1962d1acd3a6e3da8e9b1bd658b4a874deb8f6634ac3d687b50f52113c7cf8fcf2af15a96b168e6a9d371ed43db81eb163e2b443d98d2b148e3a6cb52962d1bd61e343df87b916b64b1cb5287b31a561eb4b168e9b0f6a1edc6d3930725161ea26d3c7b31a56369c7e79236a58f2ccc74b92c705621ea44a88bad140a4854bb1976b23da5ca450e91912ca6470c9f4958901ca54ac10495e69bd75a94b1687b50f6e1ecc3dc8deb00ee01e4acd87bf1dca456486c559b8f1a1ecab52c7b31a561eb474d87250f6a1edcb52844f0f72566c3df8e692c6a3b343d985a10b464f9c3d98d2b0f5a113c8d84ecd9d9a5644af98e6eac6b1ecc69587ad2c6a58aa734ce9b2d4a1ecc69587ad089e1eec7348f690cc63e0c2d084af25621ea2acdc7b31a561eb4227959aad4b1edc3da87b31a561eb4b5292d10f7d5a963d98d2b0f5a1ea42a090f70f553a6e3db87b50f661ef474d962d0f1a4b1a86cc7b50f6634ac3d68deb1f9e1ea42a0915b0f553a6e3de87b70f6634ac3d68e9b089e4364a8b93892361436686c87ab0f6634ac3d687bb1ed216842d193e721721ea286cce9b0f7e1ed43db87b31a561eb4968c7b325a2113c86c559b8f56566c3d451b18f6646c4b524e9b8f52348c3d553aba27a19acaa44fab8f5a1c8c3d48fab2755411e98a8ee3208d48263d687a90a82349a6f7cdef241142ce8598d4a9d1b2c7462d90cd1d1a3a6a866cb1d18b647f458e87b7236e43348ed8ed2a1db46dc9a0940b21da43c46c191df21be3d8c97691f1265652f48574f4b8f5a10ec38e8f4a9c7f1eec1fd8e3f0e1e0be46a850afa16e42ba7dec7af0f663ef43d695390f7e1e34a9c87bf0f4e3f343d45653a9aa594a7e6c7b309623f32b29d65328064a42a9cd107214654e49f287b70f720b04b5d8dad028e07ccb0592b51eca1e9c3d783470f6614a4a2c919d227a081c3d48ded0db6501a8cec7af0f663ef43d687b921460b048ce87a8a4ab5a9c92a502ba6165a9abb5d76b2d4d54e6a9c87af1f7a1ecaa9cd2b50f661e34a9c519d8f4e14a48ac844f233954e695a87af214654e437586e90db61ec43d487af0f4e14a43dc910721460b048158f650f5a1c940a38541062e5c9ca078d27299242a483181dd24b21edc7e483c327894ad63d992b51f7a1eba95ac7b30f4e1ebc3d6902b2ee21ea290ac7ad089e3712a86d50d2429313658e8c4d16764ad4abd93411aed55ee58e957aa1471ebc3d387b321461efc3c68f6529ee12c47ae86750ee21ee488392e30f6e0774b4a87bb218e047481f85291a8a40a40cf9060a1471e9c851974b0f51428e3d987a721460dec3d450a3a146) (ReplayFast.packedGroup 6 0x3f3c92d8deb257e0fc49c3855b1b46150418b8cf31dc65ce46768e0b238d423669587ad1bd640943d98fcf18ee1edc2ad84370a820c5c3918ffd0e124234914904724925104b9f8fc3074a5cec7265181a2b21ecc69587ad1de213248c08f452bde5842a16c3fb0f761ecc69587ad086e15048ad95b72712503c3d853879a561eb43d98541270e50b2ac4c20d040e57443de4c778f6634ac3d687ab0a4e31dcac48d2b0f5a1eac3d984370a4e31dcab087b12cfa5d2c79a8c3b1f623b9413590969f631eac79a8c770f6634ac3d6852722b23ec2ac4d6692dd21ea2b3ec7b30f56149c69587ad1bd659f473187230b2e3a3c89e95890f7636142578d0898ef1ea43d98fcf2e9631dc3d58f3523564c1c3dc8d2b0f5a10dc6f58387070a20e418b8e11257a1ef492887bb237a5c749c887b31a561eb43d584370a4e565c6f587bb0e1e578c2438da30e463be43c58789262a38fc7548d3f1c8d46f669587ad1bd61c8c8de4f358f7234ac3d68deb0582398a63bc7ab1f8e1ea2732d67d0f5a34ac3d7567dacfa1eac7168deb0f5d59f6b3e87bb0f6e3994150962d0f56428c3d9844318ee1c2479a93a128661ec4ad987ae9e6b59f43dd87b72c5a49443de4c779bd61eba732d6cd0f6559f6b3e87ad1a561ebab3ec7ab2cfa399463b87ae9ccb59f4732962d21aa1eac381843b1e6939963d587b72cfa1c0c8518fcf23564c1c732567dacfa47243d887b31fe658b48a087ab0f5e149c15897570f523c3cb7457578f661eac3d791411bd6110c89e9756a3931ecc3d591410a7a47249c4967d22b61eba8e4c7b70f663fcc3dc90a303be58b48a087ab08861c0c8e48fcf24c24f8c39187bd275659828e4c7b322821eac22187af0a4e5582b3ec7b31fe61ee43db90a303be45043d58fcf24c21c8cb30866d0cde4e1c3d44ff3a2821ecc3d787ab08861c0c6f596b12bc6149c76793e71fe611bc2cb86f2a2831eb469587aeaa8b34acaa24e3f8f5e38fc3d54cb5996a32e48a0502d8f5a113c8164ffd8c8a3ff2787cf0f0f6545668ac87b29d533aa46f54c3b98761ee26c2cd851bd55ceeb9d8dea990332047e357399f9e5ce287bd0f70f7d3c4e7898dea9b6b36d4ba54da39b4637aab58d6b11bd531de63b87beaba357446f55151a2a23ef27a1cf431bd556de3d985272b6d42c650290b09bd737acba54f659eca1efa982d3052cf93f4e7e987be9ccb39943df571da60a5c72746d3051d1944269829108ab134c14ac455efa60a57ba973d30525cd5d6ebad87bea4a34c149284dffa60a37fab17d62f0f7d55269829548a9474c14a515533a60a54ca644d3051911503e982940ea8674c14a194e899d121efa670cce10f7d443e982910ea11f4c148474f858d021efab6fc5fd0f7d42fe2fd87bea1ab19ac3df4c3d8d061efa61dcc3b187a056486a52538f5a0c5c391902d1c16494aa23d447217e18d4b6f50bfa88e42fa854d0a91f0934ae695974a99e71ed467991c89ecb1dcc7b28f5d0f5a34ac3d74fd38f661e347e954478c5e18c4a234f5d8f66113c7ae5253a4a63b2a7aec7af1eba58b49d887731eca37ac3d988530f52397c1c294d10f520c5c3d9853d0f5e214c6f387731eca37ac7ae962d2b623a4469595410b2e1c8cb6e826904ce494aa68c59729a1494e6b8925327353d763d78f5d0f521ecc29e88531bce1ee43b98f651a5637acbb9878d2a761c8ca7295b11cbe33849bd8e912cde471c94187b69ebb1dcc7b285971bd55dce3b98f650e721ebc6da87aaa737172c9cd8eca9b6b36d4bb987ac9a5734ac3d94fbd8f5e5d2e3d3974b0f520dec3d9574b8f665d2c3df84b11eca3ef43d387a91eba4512ba5cfbd2e963d94b449236ae971e9c3d4974b0f52428c3dc93a3041a0b04add969b1e495d2eba587b0a7471e9c9d187a92b773d94b44871b1f7a56ec3d385292d123ef48518f6528ea1ba437685a12b4d3c963d387b30a523c94a7a56898f665a243d394532bd25dc43d45689a1461eb4b4490a326fe4f948835689ad121edaaf4d62d2bd21e9c1a087ab0a661ea41e092c2abd3428c37586e90dc61b6caf490a30dd61b8c36d87a70f5614ccb16937f1eca441c97c9003234e35cc6f090ad0f724dcc96587a92cb64d6aaf4c7b70f521e9c3d585331f7a3d94af487ad1e965174aaa92fd0f66353c2568def27cd57a685195e90f654d6e85690a32596441c0ee937f25f204fc7de8f6526b6447c80490011de2454c99d8c7f201e098c130825f1bd205d4b118f452c1a1ec4a8a8eb6a6ff1efc7de8f65220e1e9c9bf8f651f7a1efc97187b2a6ff1edc9bf95032c5a1ecc29484b11eba3512b8ec7b9058246ac8a7971c9f635ba43d44deb9bd61ecc69587b51f621ec43d6844f0a7a129c3dc813d03c64864a71935e9f6337ac3d887b31a563ec490a87a8ab671ecc69592150f513ec657287b31bd61ec42538fb114361ed4ad98ad11a561eb452387bd175e42e4983844f0e463a5c3dc8b5b028e1ea44a88fab26f63c54bb1976b16664edca6a92b727f24a0456887b32b66291c69589cf12a25dac9db94d5256e1ec43d48fab16661eb429e844f211a3da4b16878d0f121e2c78495eb0f6634ac3d887ad24a21ecc227853d094e1eac9c7945522b634246659140abd72c74af58fc4a5031eec5ce8e61250228148c891fd0f761efc3d98d2b0f5a))) (q (q (ReplayFast.packedGroup 5 0x47763d491dd0f563f1c3d751dd8f561ebc79a91dd0f6254cc85151dda3ba1eac3d79597221236d28eec7b923ba1ef485891e5137a37643d593890f624b049a7923b1436439cb7890cf0a7e2d6c5238baf088647dc6ad8e6521461ebc50295cd1a56565c8228527190256dc8c894130f5a38dc09e8ea5070a0e1c9c190b7159e54c49b3964518d650fc58e94b9237a4c128f2c0e501ce1ebc8f29596a16347743de8b5b0f72291c1008baf137a37643d591f7216247743de82012e1e5522858c7b1143a0abc3d78a052162423c6958deb2b2e4114b7182a12e2a04f4a6a8b1d2e2646445679383256e316c71b90b7284a4c147cf962d1bfd5c3e3d58c810f5d4426851962d243130fe3de8c3f042a44226d6d0a3243205540f987bd1cca36b4b87926300ee4544884d109190a3bea99cce6526725b346959669269a521c3d68e5f2d213e7e69587ad089e3e7c1c38ef92b2e50241138ecf23ea522c9f3968e9df334ac77c87aca3bb37143d68d2b0f5d50266e287ad1a561eba6e2c7af0f66113c3dc95971bd61ea46e287b10e3a502498391dd02aa053c3dd8c892c5a3efc9888677291550263d787b3089e565c6f587a92146502490c86790cee58b4a4551dda3ba1ecaa99d5332b2e1ebaa9acd2b0f5d502685192192c5a50243d94dc58f66113c3d78d2b1b8a1ea277cc7b3089e5dc41c383851bd639943dd8ecf0ec23be4a9a948aab2f1ea43d9959718ee590469587ad0a8258b487b87aaae8734ac3d687b32cd2397cba1929698ef34ac4e78c770f6e565c98596a724aa58b452387b30f5a37ac5728e631b3e1c8c2cb844f1ffa26fc3dd8b9d0de63efca85893d0f520c5c2a08f9f205a5b74aa28b5b070a0e1c6818b3329e6352c3de8baf288234849678e61272e40949b1922924925cfca6a90eb1e26598c1d2834520a63a344a894472c31542eacb962d0f6634ac3d6844f2a161ea2982c7bb173a398498255978f521eac69587ad2b2e1c8c3d9844f297e150418b87b91bd6165c7168e8f257e44f46819159270e456c6908fcf1c6a42a484655979bd6165c3dc8d2b0f5a1ecc3d48541062e31dc3db8deb0f5610dc29392bf2b2e56248ac96e91f9e0e146d18dc52ba24af43d8909b229e503a6d1cc771a561eb43d587b31b461edc29384371bd650b470d974b2b2e1ea4ac487b922b25ba47e7925b0a820c5c3de82ad2bde3bc48b08e0b24a6472c7718f9cab2f1ea47e387aaa85b1eac3d48fc70f7234ac3d687ab2e961ecc3d4942d1f9e496c63b87b71bd64afc1f893870a4e10dcac491592b2e460468f908ca30331dc3db87b90f5656248c08d2b0f5a5d2c3d987a9285a) (ReplayFast.packedGroup 4 0x34ac3d6853d1cca5d2c3d987b12b2e53c43db8d2b0f5a14f471497252e96565cb16921aae4b49ac22797249ccb3994b668fd31e0e33843d454f1ae96565c3d987b902a61ec469587ad0f5253c4b6f90bf2432451cb169339291553c6a788e291eca474299cce291eca5b3461e8f06ae975d2c3d74d5b9ab64ce2ba1cd5b2e855b366ad96cc987b356c61e4f859ab63e12badcd5b2eb53a266ad8e889ecb356c7b24fd39ab63f4a670cd5b19c147466ad91d09e0f356c78354f19ab653c2b6fcd5b2dbd38a66ad8e28a17f356c85f5669acd2356e3dc87af1ab643546cf813d221243547de8d9f1a561eb43d497711f9e55e26cfcd9f0f763ef43d594090f621ebc79a9532a8131eac6cf87bb1ab61ecca0487bd21aa39940f987af2b9a34ac2538f350a4e1eb4b3d92e72e723bc4afb4d9f9ab61ecc3da94090f7a0ab486a81f3025e39943d78d2b1b3e1eb4b16884b22121c8c0a7817b02aa5284a518dad187e443c6a4908522b235e43d88c711ae23d0cb54956925454356acb87ae9ab70b047de87af2436565a6cfcd2b1b3e37aa813d0270f7947768ee87bb1ab643543d584432c5d356e6ad87bd1b8a54d43d64d9f9b3e1eb26adcd5b0f720ab49e695970f5d356e3d791dd0f761eac2218d5b1cca32d429396b10ec257243d4866f2911)) (q (ReplayFast.packedGroup 2 0x5d2c6e28d892d9a34ac3d6844f0f5239dcbad8cbb187a522c3d74d5b9c5237146c487a91ab61ebaa14ce290f7a0acc3d694291b0d37163d987af2e9634ac3d68dc52e861edc3d485412cd249ac7e78fd2ae871ea4b6697429a5734ac3d754298e4650a265dccbb19723e147c14e298f5e1ecc3d88e291eca) (q (ReplayFast.packedGroup 1 0x36248ee87bd1cee3b9c6ad96cd1a561eb422787a90a8204bc15983170e465b74a1495911ae2080c10293070b2e3bd481393ef02ee4a3273bce290f72) (ReplayFast.packedGroup 0 0x1ebcacb8e290f7634ac3d687b31d1237ac3d74e298f6638a43dc974b1b8a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80004008000000000000000000000000000008400000410100040000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80004008000000000000000000000000000008400000410100040000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004008000000000000000000000000000008400000410100040000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [30, 44, 52, 58, 82, 87, 207, 218, 235] 0x80004008000000000000000000000000000008400000410100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
