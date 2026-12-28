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
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x118a0a0c141027612da434c4bd106e15cc2e6405d80ba0d2c3db47eb829a1faa429c7ab05f212242354851816a08da207c7ad081e11ea426c4e107e210fc1f540d581aa1eb227ac4f5106d19fe2e4885f0b9919f633e867f097120de2ec85d3097920962d2871b0b8920763da82f90bb216d240dc20105310e661cc87a69033083440bc2af051d1fee31387fa901b10b430787fb8c5612f21cec39d0f4d1fae0a284b680b7016c26647e985620a3a3f1c5f50bf212e23edc1e30f4d10b63db860b085a183a3ecc7b9028e16aa0bfc17f030a12ea3ebcc29187116362c68a928fab163454847d38b1a2a3a3e8c58d15191f3e2c68a8a8b1316244d647cd8b1226aa3e3c58913511f162c489a68f8716244d240b98172267a3e0c0b913391e8e05c899a8f4302e44cc479f8172265a05dc0bb13051e6e05d89808f2b02ec4bf4785817625f23c1c0bb12f51dfe2c289728edb1a9449047678d4a247a3a4c6a512391cb6352891a8daf16a447f461b8c3623ba32fc61b11d9188631088e08c2f188446f458f91a21cb42c788c28be71cb445f43ff8f420ffa18dc7a506350c0e3d0830286031e84180456d83ca1ee2090c1210ada1eea2f8c57f0d4d16ae0ee81cc879f12141fa8468879b0f341e787ca80eb01d425b4591954a1604553458d950e0004544458b930a0ff44c3446789d613b427784f1097a17c42f987ca883307a40e840d181a21eb220bc6810d0612e201fc7b502ce00fc0b744158f5611a440f846686bf23dc47c834986921eba032c35f00ca1ec205dc97709c225e205cc993132a02de05b8415082e1ec405d87bc816f1eb405b80b90f6210643de45899342152c4d1438387061eca2c3c96512c624ec3f5893c8b0b16144a889608b0b1d242c586a512461a7c48a865f120a186c47a86170b1216342c885ab0b0e161461b8c35110916162c288928b0f161c45045ab8b5622aa2c8c591117116362c688c88b13162446c46178c2e239a2c5c6a50d3e16a430d8621126e24e449389211222244c484890111de238436b858f0b16230446188bd11620b7445746d791a21b5c46647498d4a1a7c2d4894d129e24ec49e87311266248448988ff11ee1f8c47c4731927a24ec49287e9124d1cb639688ad097e22ba396c58b11611b5e1d587a88d4b245c2a489188d3f16a432f89028b531a7c35285a90b1e162c46988d5119a230446188bd11620b6c45746a58c42238a34fc61b11e1197e32f86210c2e239232fc61b11e5188646d84e311b9186e47484c111d5185e2c485a911ad16262c68589118d16362c8858d116d16462d58591115116ae2d58617186a30cc44146178b0a22422d5c587113d16a62c4858f118916262c68589116916362c8858d114d16462c885a9186630c444045a98b0a223a2c8c5871139163e2c4858b116516262c68589114916362c6858f186230bc43f458f8b0a22322c6c5871135162e2c488a30b1616346168c2b10f516362c288888b17161c44b45898b12162c6178c2d10f9162e2c2888a8b1322642c3c7a3112916163cf88868b07002440e800a8ae3002440d800a8ab3002440c800a8aab002440b800a8aa70024406800a8aa300243fd800a8a9f00143ed80068a9700143ec80068a9300143eb800689c700143ea8006800300043e9800289c300043e88002898300043e78002897f00043e68002897b1e943d087c689771e8c3cf87c489731e843d287c2896f1e7c3d187c0896b1e6c00544ab8f2a002a254c785001511fe3c1800a88e71cc400544398cbe002a21ac591000d10ce2c7800688631634003442f8b16001a216c589000d10ae2c380068853161400344278b06001a212c5550005108e2a9800287d3154400143e78a9e000a1f2c54900150f8e21a800687c310cc00343dd8862001a1edc42f000d0f5e216800687ab10ac00343738852001a1b8c427000d0dbe212800686db108c003436b87d2000a1b4c3e700050d9e1f2800286cb0f8c001436387c2000a1b0c373000d0d3e1b8800686730dbc003433586da001a199c36b000d0cc61b48006865f0d9c003432d86ca001a195c363000d0ca61b08006864f0cd400143238666000a190c331000d0c7e1978006862b0cb4003430f8656001a173c329000d0b96193800685c70c8c00342e18642001a16fc31f000d0b76173800285b70b9400142d9800e0b8c00242d7800e0b8400242d5800e0b7c00242d3800e0b7400242d1800e0b6c00242cf800e0b6400242cd80060b5c00042c780060b5400042bb80060b4c00041fb80060b4400041cf80060b3c000417380060b340004171858e002209cc2bb001104de0fd8008826b04e40024113826e0012085c1350009031608980008187042c00440c1818a001205ec0c3000902ae0608004815302f400240a78156000203ac0a9000101c6053800080df01d4002406d80e20012035c06f0009019e036800480a701ac002405180ce0012027c0530001013602880008097013c0004049809a0002022c04b0001010e0248004807f0114002403b807e0012015c02b000100a60148000804f009c0004025804a0002011c023000100860028021000d007e002801f000d0076002801d000d006e002801b000d005e0028017000d005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (q (ReplayFast.packedGroup 6 0x18e43e549098e3a233e37b88650ddd232e46588ce8eaf1d5c5fe48fb8eae2fea1afc35f11f50f7e1ef890a91ff1ebc1a288fe8b6716cc3da48ff8f5e13bc268471f97be1c7c5f048fd95f2061c57d48f9946213cc51948f7968e18b45a4410b8f6a059c0858168902f153c25d480594da151453547e7947e29045188a33144a1fe450e45db95f2176c57d479b8c661f2a26fc4df0f61072e3dc81cb0fce0752393c5410a290a0639382810f791e46097824082df02d411f416b8f6a05bc3ee816a86330c643d4477f8e0625823b3c7b5068a19243a7c837130a12f206cc0d90f591d3629e87ac8e631d3c3a687ca8daf074440281ca8c531c8c47686ee8c4b18a431287ca8d4b205c3df443f887e111c25c43058f220c122a2c7b30a8a1ea20fbc1f70f521a7e1ae83b28b531eb4209847a8b13115422b84b8845b1eec1038273045908ee11d87bc8b0b0a1c47a42eb897e0baa1d0c453089612e21c4c7b50b2e1c042dc40bb8f5e135441f84d081730fcc26640a7814e031425b407d8f3623f42c480b90c36264405d87670dae16142d4869f0d4a25cc4ba87310742249c492896512c623dc47c807d07121e9a1d0c8ff12261dfc493896512120e843d4477f9242243c48f8935129225444ae46d78dae24bc3bf858712891d9e3bf85870ece25244af858512e923f622c89ba8f3726f44e6474988b226e230dc79b11fa1d244af861b0ece252a47ec971119b1d244a8895a8e93186c4a389450e6218862c7892a8c37163c36b89308b1f1d2446688fd0c361884465858e91fb0d7c47e48cd87be2432465c7a911960c64466499f94f2154453d499d9566153c55a499b9582266c5608ac302961ee24cdc7b50b362b0a4ccc7a916ee19745bc47118f5626643dd8bd70e222f624cccbd704f22f623abc75717f21d8c5fb47578f761d5c5fc82a317ed1d5e3ab87be922330642b88c1a8edb30842c18c228ecf1b5c49a876d07be1a7c48846d78ece26641af86d693330f7c487435f91ee1ebc47c835f00ba1e9a22cc9af0f6611644d84591954e16443de81311549265e07687b0932b1ebc3a9899387f61332483c7b1082614f427343df920e019448443d992c625941ef83d90979261e25e8549097505460948151022926162b085b88c7f191431f87ca8e6b0a8c39a8296930713bc276883692ef00040a189769303179c3e5497f8b8a173c186897b097a177c3e5497d8b9e1724214830d097925ee2ee85e292f31c5c37f86f492ef046408a49618dee219c37848d389a61eba0f2c7a703ca077446983988bc7178c25e494f8e061bd24a6c8f10b4924e63db87af068a133249bc37905de0baa499c5fd067a0cda491c5970e021bd248ec7bd0402093411d45a58b4a228a128cbbd04a22efa190c7ad08fa246c19084bc90b71eec348885b0d250d3e3d4832f069e0ed227bc4fb09ee223a304c6090f6d132e26587ae92371eb423d836f08f913ee27d84ff106d24660c781890975245e3d68547081a11ea48aca311466140c3d74905968e2d240de863b0f6d21ae3df873f10d61d1a07bc0f70f610a8e15187630f75240e14a87be92031efc3b886750e7d23d6097823691e719b433784b888cb11943d548f18b2e1ee40f187b4888b11143d947638ec61eba118c7a9076e0cac089c3c3097902ae3da816f007e1eec118822d022602ac25d48ef8a4e1eaa1cdc39b0f4d23b62d085a3097123ae124824b097523a610d8219096d239e32e87a886571ea41db832b0765182e30587b691cb0a8410382988d1b1a343dd470d8e121c0c38687bb023a059a471cbbd0d762efa470c6370c7a12f2385c7010b3a1bc213cc2790e161ed223dc47b0f59237e3de812704921fbe12087ef0475041651881051465129619e83948943128425287ca91bb0b0c3dc489d97fe0adc600475797ee2fe444e87570f6d236e20987bc919309f446448d98a5a145a360c7ed01ad1af635e86c10f95235e44a873e91ab19e433b84b891a70d0c3db48d193ce27ea464c12f02f9231e1a884e4918b209c1de48c38f6610dc28f46138c261eda460c57f0e4a218a44bc2011155217e3d680db0fde0352354c6a910be1ab21b4c369112d1dbe5f3855517d11b1e1038296837b2d1c0de8b488d8b2ef45df86c50d8e12f23b4c7690ede223a45fc43b0de9019603287a891732c6c59748a188761c8c2cb88a0916f2e0c2a98b84916b1c8c37d48af980622ba459c20d051d13a627487b09163081c14845598ab23032457c55918151ffe3ff87b6915b1ad435987ca91570a8414b46ab8d561ef21b3c42506cd22a63d3852d06f60e5a2b5c7ab0a5a22a2091c1230ad522a622183d48ad715ac3dd43d58f5611941ea8462914f0ddc19b48a587ee12f2451c1cd0f711ffe0ca87ff032d228637a88790de5227e5de824d177d22765fb82a517f115666038559181122563008894911b22343d3489b85861bcc44cc4430f65225e1b18462912b17fc25c40db81b61eb2449c33907ae12f2448c1cb0f71223e2ea85d70f9522361ca8835072516062c087bc90871eac231884308c10d9e1b384b8911715e42e24889946203f451948638b8e218c2e248878ace1d4434648858f661e34221851c901b20343db48838e1210ec39188818b2e1bca43dc7ab0a5a110c43d487f85261efa43ec55b0b6121ee3d582fb0e12) (ReplayFast.packedGroup 6 0x2b54574493f95aa2bba402c80512d1244651b8a4a919728dc52848bd8f26288245dca0b1441229e5058a268f071e0c4fd47d79386276a0c7c18f13a91f3e4e189d48f9b1f0c4c58b4c8f871f0c4c48b388f871f0c4c28b248f871e144c08b148f0b185c4ba8b008c2f16444b98aea8b23164430b87850f9e2a722c8c59115ad185e3e1861712ce298a3e1c79f12aa29323cfc79f127e28e23cfc7931222288a3c9c793119628323c9c783117a27f23c1c4590f8627a222cc18f0f3e275a0c7c78308b227120c4c18f0bc217ac0c489868a2b1ecc2268541070e14523c0c601067613041ac88a688031e0420044218f26108218ec7930639163e2c787cc87bf163c4ab83df117625aa3c1c58f0f061f5c4ac475793221d5a388c7111331271e4c8899893832eec5e549bb97722f2a4dccbbb179126de5dc8bc8936b2e645d549b397322ea24d8cb670fa526be5a28b58935b2d0c5ac49ab968a2d5a4d4cb4316ad269e58d8b30934b2bd458549a395ee2c2a4d0caf71619267e3e28ae08b1b295c2c6499d94b216324c7ca2f1485250e5168a42925b28bc52249299406285a03ec07d13e51f364ab87828b1f1f342c7892c8f9b24a44a1476d98221db23e0cc0f0ed91d266088c148c43303c60a461b8c36277203ec61b00fa277a2f9c5f3138d186e4ce87490f9a1f04310861b131d26762f989ca933717cc4e4476d98261db22accc050ab11d5e5fa875693332fcc3ab48fb97e223ea388cbd50e2126465e987108fab2f443ea498d979e1f523e9cb750fa51f465b987d0916f2dc445b899916f922de45b8b8893172cd44c4cb21130b2c444c0cafd12eb2b9c4b9c59115a51f1655187c48f472a843d147a1953e1e824b4ca9b0f0916463e7896912e62a642c88aa892e7267455b496993362b122c6ca690b191cb6533872c8cbf299432f480594c2185a3e7c9670f9e25a452f880514dd25a64cf8a7c92cf29244aaca35127f287c488ca09119727e445ec9e50f87274c3cfc45913811e0e4b483de88b322ec22c87c30f3e26244b3878288b311644d948bb92aa1f5e494893e86bf22f41af476f91760d7a3b6c76f0eda244460f476d8eda309a3b7c7d70ede244460e476f8eda3092388c76f17ca1c445ee476f8ede2fb23eac7d517c61c445ed47d58ede2faa3e9c7d313322e023e9c8b717191f463e8899916fd1f4645b8b8a8f8f1f1c4cc8b7a8f8f22dc5c347c58f8a1f1c2c88ab08f8f267455f47c593362b323d1c7a30f8a164455747c5933a2af23d1c99b15951e863d087a30b222ab23d1c99d15751e864cd8ac88f0b1e143d0859115551e864ce8ab88f0b266c563458d8b1a1e144028a768f0b267c542472d8faa1cb44028a748e5b267c541465f8fa6197c4028a728cbf267c54046178fa2185c4028a708c2f267c53f45f38be61f1c310898d0f4517ce22c89b687bf0f7c3e287a10f0a262a1efc45913690d7e39683df06be197c30b85f311950bf617e80330f4d25c65b6856d16d525be27584ef09e213b44bf8575097a0c342e4897b130125b627587b509de13c427684bd0c7e261249bc43f11da12e41898936851f1efc156828e8f372d1c5a489050f351e463de82ad0f2124ce47381d082a300040a8437789820ddc49946c78f7e0a84363495f897e24da02ac4c100c6015208ac0010232080c08a489b8cae1ea2252c7a706fe129232ec65d112120b626088a690330b0444d43cf879e1eaa26ac8190f7d0e5e3d3839710560e72269c7af09aa20b42694375868a152427f863906e90da61b487aa88fb11f43d6448389061eb24aec28f0f7d0a5e14b87be846f08dc3de44e789ce1ec2268c4d10f5d133e26787ae92b713543d744e589ca1ec2240c4810f5911ae23587aa832306443db45578002155a399c5550e65254e34787ba8d5f1abc3de45938a9e164a353c6a70f791ab635687bc83ab07543dc494b83a61ee24a4c1d10f710e561ca87a687270e4c3d34947872e1e9a28dc51b0f65145e28b87b2928b15241ba46118c221eda4a0c60d0f6d24d600081148c1f183c3db46618aa619822dcc5b90f6916de2db87b48327064c3db4195832a1eda0ccc1990f6d065e0cb87b69263130402a409181221e9a0b3c1670f6900b625f802c81af035c3d6423984721ef2120c2410f7924be11f87bc925708f43de40d381a61eb220dc0b70f4a106a1f5c4e107d503c607887b081e703cc3d840ef81de1ec2088c5510221248607a87b082db05b43da416982d21ed2348c6910f751a4e34987ba88c311843d5446988d21eaa231c4630f551a5634a87ba8b6316c43da479d8ae21e622dac5b50f691d0e3a187be8e8f1d1c3df45838b061e7239fc73f0f7d147628e87b2899b13343d7468b8d161eea3a2c7450f7d1d063a087be85230a443df43b987721ea219bc4c1066d0ef61de87a8919b0ecc3d443bb87761ea21dac3b50f51147e28f87b2876f0edc3d447958a2a1eca165c58305950bfe3dd870f0ec61a32019c0330f6a0bfc3d546218f2a23344b6896f0b0e2484466896d0b0e258c4b2896f0792254c4ab89410c4224941c1892692431e9c4a8895712821884492892700f701ec3dc48478f66145c423851a923f1ef415987bd016a1612489c7a70a520d1c1cc490f8f5a032405880d091531e9c17d88a8921b278424689e2910f221c3dd490b8c62))) (q (q (ReplayFast.packedGroup 6 0x2d406c41d38f72077c0e94b318e3e2edc55e89c10e222634597c55911f622bc5884b258b2a166425c4b238f720754403814f0bcd0b0e1618b218f7e2c6e3c687b2961b165c37a4a9f8d7609643de4a9d8f72051c0e6c1e303992a5638086f894d3149c3d7407d8b1626f4586807c8edf2e3c3428b908b171eac2c587ae8e3f1c7c3de8be114d22b5a1afc7ab06be0bf43b74a7b953a1edc53d8a950f6925c65b68b6b162a25c454f87b4962b07b43d34b11982e1db2586c5f30c352c2e3de812f04fa08da2c2c5850f792c063df82ad112d1b5636a86d309790a26144827f0de500de23880e1006e217a57fc5cb123620da353c6a70d590c8e19182dd09712bf609781f30369213625c88d5082221321aac3550f612bde53a87b894af0ee417088cc94731eec3da84bd13d2158c21985b890571e9c1e182f7105620a6414894686a31ec41a88a56905728e43d346139056184a57ac431085625024f2cad510522792577c7ad0e460c5c1d0832095d707cc4738837152227ca574c7bb0f5e0b4416a83f913d20f8c4694ae784fe09ba570c7a70a660bec4464a8983e61c8c5444ad78e461eb24f2c7af09da279256ac7af09da0fe446948438f561c3c1fd884295a71c8c18b85c48ca316cc21585b087af13341eb84d08c9b04ac49a41ed8c9a19440f687b48c9b19343db4acd863e0c3c1c94acb8af612e2353c4290d4d2b263dc8153158f07cc0e54a738f6a20dc53984bc951b1ed441b8a8c94db2c5c5968b3f14d92b16332874295172a2c2dc428185021722242c2af05310f3e3d5848507ea0f3c411846a95870cb419c83b49583121425e419d833a066c3b14abf976e27045338abd978a2f1c44f8bad17652aee1fd869686530cc419483b49573278407089e2918f24344e887ce8a631ebc27783450b1d13ae3d7853109d6134a41dcb2716762d3a2c7c7af099e20ec26845878f6220dc4c188c687bf163c2c383de956f2b645764ab593c2127c4f14481977a1b545df41c5968e07145a444098f5a102435683e1090120063de823b100224ba559c7ab07ea127c2344ab197422eca557c6210f812a4e3d685a908262a4a556ca07141d23865a388e116910cce1b083330c1d1396272837109bd2aae38486f0866b184c19a860a9553156c2ab4aa785121eb2552c155029e12da551c5c910ba172a550c30d0b91228638488a0952f1ef45d7889f136e2ed45e28a66952b2a540918a96953f2dac0f78b6c953b2a540908a969537159c34b4a99946213f451948798e8a21e43a14a9385c61202548c8e70cfe2a3e18687a894db26bc4ba89b116c626cc3e88a6c950313ac5404a87950e1ef2546c4bd0e9e1584545c8230b6d2a2647385c9062e1ea2052c7b109da02921c4c7b50ace0e2204dc96512c6026c050c0a109752a1e0968762950b0f6c4694a8391e6248a311c4bd0ff615cc3114a8189e21f2a53fcb3f16a529f65a98b6294f72a5408f8a9694f30b9416f83b494ef20dc25e85730b9d29d60ef88a294e7158c2da4a7188c60b9c2344a6f8dfe1c1c3e54a6d936e2e5c5338ba514d72ed45e24a6997be0a245f04a67938e26342ac88fb0c4222bc3e04a6589de12f213dc27b0f79201e3dc8949100e228a531ca0f144929863da82f90e12297e2d988570b69296619f833691830c5c4604a5789de139213dc24504f624ba1aac4ef06aa1392526c7a90cae1ea41ae8317119929263d8840709da139a522c3e306e6139a521c6a50f7928e617b83c3073528de3dd87010cc6275251ac7b505f61c3c2d84a2f86b20cda516c7a70c8e0bec3d383470a660e52138ca2304e20a6c3e44a238f76159c1fd82fe8ecb12f4219842b0d150a963b282a50f6d2886266833311a517a62f485e50f9527563dd89cd13d11f6e4ea87b081d703a407580d083cb1f6c0f183c103c91fb629388c28bcf01dc03c84b6823f048408f87b68bc7178c27e85010bcd178e27c85010a0613f42f187ca8bcf179c25e40f3862a1182078c0f10fda03ca50fc07700f2261a50bc0e701ca19ca052c40b09cd028e05280a30f91283617882ea889b113422484b8941714ec2a188ac8d530cac1db831f1399109e35487bc864317142e4842706412826220843d097127f622d845d0d1927ee17982ea8d0b1a143df8217842e19ec3de47fd889e1c8c377416982d21ff40b649f98f4e0d0c1e0839893e712f441b85750b9d27a63dd86950d26158c4f3c3f9097910be349842f0d1927961fc84ce93bf199c33484b893bb15742ab49db888614823a7c74f0f69275e3db834509a20d8430744458f56149c222851e93ab0d4427789d389d2210427249cd8d6e1ae425e49cb8f56111446c434986921e9a3f2c5450a3503de3d889210fca03da360c7ad0d820352016c14700f200b24e4c10702121f224e2c1171269270e0968934912f225c3df49998f7e2646158895d1317039c07284b69313046c49a4987842a084c25b498588861c244b047ef85420a623b1c7ef0f790a963b182a50f751dfe221877e805b00bc065802c93030e1419b41ef83de19243db467382ae056425b46718ce219cc25c45698af2155a090c1210ad21ed24bacb5316aa06f459d8b1d164d25ce3d984370a4e14724b5cb9f17611f1e5c98b6f0f8d25a65a58b5c92cf2c8c59e495996462cda4abcaff162516462c88ae892ab) (ReplayFast.packedGroup 6 0x211637c88450ddd30263de8585050e04bc4078238807f1ed40ee811d007d301e5958bc5167e2ed4602cb5316c62e92601c7b903e62d922b6c56d0f692d963dc813d16c91de63bc858287431eb41d0847a8b531eb418b85a893b71e3429f837b13b52ff61bd8520974f2d3c5a888f7166625625bfc56514cd257e0fd895e96cb07740ea4ae395c61e9a2d4c7ad0a8e16a2571c34307820e6a4c7cbc10fa9257e21f895e925b1edc0de8b1f127e2c2458c8b2b167e2d4c5b18ba5176a2f143888559155e22bc47d87d517822ecc5d08ac110762c5c58188fd17151fe64c7892d146228cc5148a1d0ff2286a56fc7bb0ea61a32505c7af0ea62882198c94706620e524dac8dd0f7d26ce1c28387082d09c603d851682e305c413846a98f52282c35447d38fa626d23d0c7d31365197e32f87a093e3186c4f849b596fe26d23e2cb7f174d1e8e3d18a7b0f8a2b8a56ec7a315bd2a9e3d18adc8fa32d943e84499837a1edc4708499092a1e6a395c72b154d14de3d585370f5d2fee2218be58a4e145a554c2d117c9166e15d859a8b030dec2c0440988121ef24ebc9d70f5d04862fb81208be317c43de49718f6615044b845958b2a2aa2562c7b903e604f44a54a9181922b124f2c9e50f5d26060f98a9091570dec29d83c5076d1fb63f687b290af0cfc4c0467b8cea1efc331867b11561eea0b7c7bd055e05ba1c1c2cd070505160a2820f170909562f089190bd62a5a128cbbd177e094412a47f390ae1eda309c7f30f5910c621587b70862184c57a4a5f94be1ed25fcc203025a25da3ebc3f1087a0faa0b4c1690f690a8e46e82a30e6e240a328c99b0fad09de384865084eb09dc13a87c897ef1d543a24bf58eea1d12108c20f042212da5f9c8e912692fc61f884cc97db08343de47518f7e17dc3b8875096c72d8c3e84beb862e11ea5f2cbe50f752fa617d82fd02cd2f9e2fb87be97cb27341fc895297c70fcc1f54be18d4e12f2577c7ad15de2b4a416c33d105921e643c87be95df15e457744838ebe1e7218ac31505c2120a090c7550241082e104820b096d213652c87ba87070aec0e7884c80f701ec1c187a6946b159c51a49b1936226ca5efc8e30f792d7e5a78ac197022d7c45b46cb8d962efa078c0f10f6112262448ac097bb14fc2904bdb87c212f25ecc01f003a026c3d383c90f512d0e3dd8b9b17422edc4e089c70ab22c4445788fb168626325ebc53f0f511d763ae879c94fb2cfc53e87d097ab176c3da480b95f2202c57d496992d21f1a5e9c3170b912f4622a86790ddd2f3e2bf8824854b0a943d745f18e3617c252cc3fb0e061a322cdc7e314b1052e0a5859b0f692f2e3d88a1b11f229065128a3a91131eac17d8b3c820b041444487c88c9b045c09d864c8fcf29043f38a1b1449239615888e49793083c4e1425584aa1f225baca3116ea28ca1fec3fd0f552eee5a98bc517732d8c5da87d1174b2dfc5d24bb18f7a09fc11b4bab8f7a09fc49747e184ae1aec3de474b8a4e1332090c7750e95047e08f81210f69064e3db81990fc2064a5ccc1fb02e62e643d94ba98a7e137a41ec83d0f750d2629483470729017602e8348973f1b5427184ba9733149c5048516972f1d543a5483d92a620f434a4b9589c6070425d40b3816608da2bec7550999155e2be85569727288436a4b918e121bea51cc70114712e365c687b2971f10dc2344b8d8a7a25ca5c5cae516062c142ed8ad112a92e260f681d482270f040894b878f6a04741398166905f1ea41db882f07752e1609689c497071eac1fd870308c522c63df82a111610df63d3837d07312da64a883de96270e1c220831313f52afe3d68725081e2b2c4314a978a9612f2536c8dd0a39074e3dc81d310120742327c6430c9e1f2a533c7b70c26250238fca670e3e2afa533c7bb0e3e2edc4e08b4314cd25c61bd851e8edf1c7c4b8876f16122c645818a6c94a31c7c54b4a4b8e3e299a3abc71f0ead26c64b889b08f8f1dbc4b887c6916f25c445b499b8b16266a402ca7b10091e8653d87a08f3f162c1af879f14a11e8e53d87a2933f29ec4cf45f38b1617ca30dc58b0c35185e2c58a7b06be185a2c8c35f0b1629ec2c848bd8b160d7c45e47c386be29ec2c587c28f0b0d7c2c58a7b0f0a2c4a0c7c35f0b16063a513c35f0b161e7c52547838b160d7c3c143df8b160d7c1ef47938b160d7c3c98a26925301f449449c78e3e271a388c71f0e211f5638f87d4931b1c7c4c649b58ede26d24d9c76f13651f464b887d08fa725c45b487d297031dbc5ca4b7f8ede2e5a091c37f070212e2090c12102461eda5bec37f0702105a2c0c5290b012dee3d985150a82113c25c83850f291c9e39387b296f302d44904b778fce28145074b758a0213f425e4b73825e06b25b8c7af09de02ea5b7c7bd097a27342ba86aa8b0315042278520826304c42c04aa98af62aa242bc94110ae183a5b6c5fb0bfa12e2562c27f016603423a8c75115891fce06987f301b52dae57c818915f52d9e37186e70a2d00be3da802f02d12d6618b87250b89017602e87ae96af050c0a484b6969b1efc3ba873e83a31ee40ef81d0968b1e343fe47ff8f6e077c3ff46d78dae1ee21e4c9650792258a41dc7b7163e06f441d4b43978a2f1c4718baf17652cf6299846296732ef436a8bbe966f0d7c2c5845911a21e0c48689d0966b)) (q (ReplayFast.packedGroup 6 0x159c3808ca2880b32bc3dd43ed87da10141f544f589f613d2657c761146d0c7618e8306995b1d7c655c75b0f9532a619e8726994f12e41acc35910ad32962b387010ec21a32577c7a90f5a2bbc18b865715c52e5e33a878d0ee22e5a651c3f90d2d32864aa89568aaf156c2ab4c9f88c60c8c2664c9d8bc22c3a315c62b0fe5326e3da81e302cd32662b28696992f1efc3aa8740992b23b45664c4d989a1efa5d1ca31020628ca4ebc9d7097929463d9878d0f87110c28b45378a6e1f0c59988f712d1208e5d68ba310462ecc5284c9395f217a457d42f585ea0f0c1cb4937926e12e25c8c597172124de25f893694a32f1c5284c918aea17842e34c8f8ed61f2a646c7af0ec2264a213c841084d3216172839881730d1c3b080b88be317c43de444b83da228a1adc44b081a30b219bc35b066d15a62af8568908f1ecc3c688468cb31ecc3c687268b0719642c1442785a60b5c2134335866a20da4c7cbc51766263c5974b95968e2d240e28b9511c131563dd856518a931de2af860a885310a4587483190620ef2213c7bd139a1abc2138575081612f2577c8ed15dd31c608983988be31dec2f84c378816109a5cfc54909792bbe3d683170cae0cac5774333885a0ccc25e4b5d98e212f2361cc8512ad1afe35f86c30f952c3e2e588270b9d2abe2f084bc854f1efc14d82a7052d29ee0de8b1c89df13bc2768a810bbe12f2528c7d50e2223ec63c8c77155d208e3de8bad1766208a4fbc8fb18ed24b614d829d0f911f3644e8c368e3f22743e2871f14a22e7a3e3c89d161e24b229bcb0f124a27dc29b87c714f60d7c2c587cd16b91636587889d0b192d0e44e8b429917227438f4b31913a2cc23b7cb0f113a1dba644c9f7166f249459b4c87913a2942525c89d1495255e58789568f3f24944fb879e934f2c3c4d348b9961e22e2642c92513ee1642641c92513ee22f23e1cb0f13ee249429b87c2831f24940c74c81924a27dc5134c7f924a27dc3c143df924a0f7a63ec9f711a131ee4fb8793924a1e4a50cc9f71251280e4fb807d80fa280c50c4c79913a156263bc89d115d2c5e5878b1698eb27dc5004c7393ee27fa58ccb0f163122d622787010f1a19ac2cb88b498e315d44f988270b95231646283b8959b195c18985c48c231efc14d82a9052d13de56687fb097a10ac30844f589ee13d44474c6f8f7e0a5c3fb829098db0dec089839e901b0f5c4064c6b885a3182449c42d112529962768a6498d3195c569478593ee185e58789250c2e255c5ff8784965f22743888b2e983f307c2a486d498cf0acc52d4321862e0cac190447d8f5a0c5c391847c9197232c32f4c01816e11ea165c7010cd61bc20fcc1f905952ffe4058ae4913b227463387bd17fe1df4600489d913a1ec2633cbff056a30023f3ca2b0fcd2a161cc8821073913ce1f18a84820713cc08187b098cb01ec3d4894d06f61e9a449c4c712260e54172889298c7237428b4c61899a224c2684c5f86c613325bbc7b1143a28a45bb4c5d8f7e0a841484c5b8f7e0ac462048b18f7e0b044584c418f7e31044ae4c59823a082c011816698af2e945da48bf8e1222fa484c44f121131563dd86b70d2908b63dd811d04592446488880485fb0bf43d54c538f761adc41e4c51946204045194b698f72252c4048948924f2da4492c92500f6249a5d8ca11144a2ec214ac2b10529313e5538af0989b0a8410388b10fee0a5a625c2c10f7131262ce859f0971311e25b8c4580c606b2621c7bb0e021a52620c811120530fe3dc82c1180502ce3de8987025e02ca61ec5010682132a1f5c45507d5218635588610d59211e3d98529108d246657c891915f5301e5ba872d8cbe28ec527425595f2095457d40bd817a12ea0bcc31902f21712036c19100da0662140c7b7068e0a0232fc5370cbd163629b87f91456163451f899f14a6269439688b9154e26a457889b1160e26dc58c8c071495201629b8804987714dc396499d8a6e267261cc5370b19185e29b86168b2314dc2c847858a6e1e12140c7b70eaa182a13ec27d050130de5d687bd0f8a2ed438f89c11742292c5ce88e3178930d63dc85970f6a07742d2404f885e0f8c25e404b8096013c4cb4c33816a090a618c1b500ce06b2617c37b0a5214821d0c2cd05761eb418b83a0985b19bc5f14c2b96a625d4614c8f716652ab651f87e711f22ab2613c66f0efd309646e878d052d308e3d7898309a530860e288e109c623aa3a7c7b5106e1d3c17c8a5e983f1f8454f84ba983b278425189e297b72a643d7491b8f5a0c5c2a0891a97872be42f58afa976328f450288ba973f2e6c5d04b7f953e2dfa526ca7117b611a24b5ca4d0a8e1ea2411cbc11786238c5ce896a88d711ac411846887fb0ff43d74b7f8fc22e7a571c359119929763db862716fd296e3de80b5176127c6395871b181902164f887bc81070214041816c93e30a1c60649ef854a0a843a3481f8f4e2b8c40f89f88a6f297429b8a5a8c3727c430d87f513b1186e30d89ee8feb27844f189d10fea273a395c72b18371c6c3de4c198702283260bc2c115ed21be3dd83fb0ace0f46345886f0d190f2e1e583d1097930563d38c1386f61ea252bc35d14ad30463d585271705303e3da82730232059a606c7bd055e21424a9c7bb12a62164349433d870a0e1c25c4337867a0cda605c14b1145) (ReplayFast.packedGroup 6 0xac443f40b38f7a0ab40594d37819612da064c0c9096d34d601c802c9a67149c69749818bb22602687ca05141e343c3d74d3191ba21de3c687be8e8b1d1443b87409a5f145c41c851c9a2334443d74d2d94761df2695c20b0f7531d634286ee90831abc42086aa88231ec43bd8410863b2a9c63a431b863a0c6a5f0caf117c134a616883f90f81349e3808597198d251e3d382f70786251a5f0cb3317c10d263d383810691328e1bd8ca293a7274c3d84a4f941e293a692cb6311ee2d4a691cb07134d339e56089af19cd34862ed8ad097c31ed456785db15b22c1c4d38be0949f2b9450d87b10f6a2b3c5274d1f956e1dba68ec7ad0f621ef42098a930d4f137c35384e69a372b942ed8ca08d4f0cb435344ef8bba13ba658c685196132ce6208cb312b932c61008cb0980b078c5624bcb941e2f2a3c3c57918d11ab65ce87bb13562d044d88c048d4f1ab43538a4509790a0632382808edb1e1c295851c8e931d243b64c87964e2d02602cc05190d22363d3888d05ee2d72571c9b7164e292c5a08bba949329243d7496b854a1d5463744078f6214f420349178f5a1ea418b865715c625ac48b833c9183195c4604b598afe195c5ac4ae38a821124226833d15c5346641b8b5c8c570d14315434f869e0ca43f949f3906e27cc186867e9a2f2b745784a49868e14a41eb44078f62101c2768a48906720cc2744cf3936233ca68acbef0e3d344e53284d29a230d1c29484cc9a1f229c5774d0d81ca13525b7c0e709a91f0653284d68c4318843e044278f7a109c5b74d0b8f6614f428f4c4585623112524c4e910662922248cbcb03690f2e4b283cb12c5123e24784910f950d263d3864705e20d22684c813052102e63d785290171341e33685689a0b14a44b84c7987be1f3a63acaf108072c1c59540a392ca028c4b143ef8cde0fbc20183ea98e72c0c5828bc312aa2dd44884c3b96822d4a423cb7d108d0cde1bf833693b72ef45bf8bbe91271ee40f98890898b1edc26288928167004400680b2933b14b44ed43ed8cf20fb23d1c99d0f4530e661c87a2933f26744cf4b199872267a3a4cc790e91188663c8620934f2c644d34b2d96322cb2595cb191655295630d8c748efb295461d42b793da31ca15ac2b50f7a1df415b87b098b331643da44f789ee1eda67accf50f7d32a665487b299c7338c3dc4cff99fe1ee25d8cbb10f6516ae2d587b88d131a243dc4ca3999e1eca17ac2f50f4d319e38d8ca28ad317d42b44c1798ce1ef214ac2950f7d2f8e60b87b892bf05cc4af4aa985aa2aa20dbc1bb056607cc030812f036d166e0b9859a8cd319a45f14cdf99be1eca542ca850f4d218643087bc962716645894a9195221eb2455c8ab0f510ffe1fe83fe94f729ec41d4cc1935626c46604ced99da2012680c7b9158e05546804cf191aa33c2660cb2716822d4c4b38cc09753113c5d8441188222ea2681c3f319ed335e4b2896319ae026a680c14f014d33fe0ef880699fb2f5c66f46538ca61f2a35fc6bf177d2ea63d8835d175117ae2f584bc99f703940738b568ebb192c3ae4c8199022012297c52f0a4a22b212dc25b177933e652381b499b3265c0298920976314f43ca4aef99b22ec23cfc7ad0f521504577465f8f3e197a1a4c3490f4d33de3dd87010ace1a3267ac2a118dd32562bf8c9490631ea40898831046133ce5b18a6b975a1ef43dd8b9b11c629aa12ec9b704b933c66248557097133be1058c6e98fb31f44534ced940a32022a3c7b10ef60d742a3841309bd318e3e88ac1174a2e846454b1794da20e46314b05960a2c5a344c13d158d1a1e3448687198d33ae5d28c8699b3336451d4ce792ea2d8c67349d7885a0f5c4eb4ce98f7207744a54ce78fa61c7a665cccb0f710e863d685470741152e4b289630a96026a672c53b19bd338e5528ac699c314a40918c6290af0d5c42b4c6b854a0a846354cdf99be146a667c529199e337e425851e99bb1d543df4cdb8efa1dcc6204a4f8bb6293a66cc8f91439335e2a783ca993b15d464e45e39462178c51940a78f7e316c4cc80e7014d2dbe16c82d305ae2dba1b2c365099932163e28bb486370c6418d4aaf95f22bec5e18aae971732141ca480b962e202c5c54cd595da2c0a669cbd7081b01ec3ca43a1881a0e825f0cae50bb62f82214c433085133463dc81e3143e228a529ca531875333e294851a999b27ac63948718de621c43774b0396062c5a665c13d0399152e2a583ca999326643d84ac7958e1ee20a5c14b0f71331e37a884b0df12a563808663152a212c37a4cb58b2e32d212dc25b177d33065b18b4f198133165998b6b172a24d658389a9163226c459589b7167e24d2661cc7d1421330656087cc997f15045f54cbd98fa22ea65dcadb15d932e65818b17164d10265498408949f2ccc5148aad14a630ec5538a251476268c5788a4f160e197c58c8ad9134e2f86576876e926b2eec52543d98a9e0f62154c72d15b106d6527865e825304a449a4139855204e40da4a958cc62a52204c40917c129ae4db8ba504bb29ac525425b84b6097425d4cb785ee16ca65ac663196a1c6c4258a94996b1c6c4914cb38d0a32c649187ba90bb1fec53b84bd106e21742b08592983f2ef460f8bbe94f72ca459d8ba714f62d3a5f1c41117c532be19e84b906260baa651c6750f1a2e462218b9089f7)))) (q (q (q (ReplayFast.packedGroup 6 0x1e3420b8aaa988f0acc6234dbf82a21eaa207c7ad062e1c942074b358f5a09fc59a45b58f6a16d42dc4b878f6a051c5c34dbd85fa0e726ddc7bf1b730b046264db78f7e2db464b49018f7e22544804c8999121eaa6d0c2d705aa0f2c3d4434386f60d0c32383c11b2b0bec296839e8cff20dc33f4d7b94aa359e4de85f286030bf418043038f4e00cc1814d579af61eaa262c4c9098931ee6b387aa8cbf31ec32f4c7f8b12365263dcc7f18f5352e6a587aa9aa335443d94d399a721efa694c2d91a51344e68987ae99fb01ec67e44fb8ec213ea699c7bf05822572251c2cd094532560b98c94983305cc60c499594d22652522cda10f750dce1b98a449a1b0a1c6ab4d059a661eca056c0ad0f591a7e34f87a8996308346584c2f9a0a1eca5b7cb6f0f7d2ea668687be8c5718ac3db476d8eda1eca140c2810f6d211e42387b2972f14fc617486d97521eca2abc5f50aad1d1e2fb8b968e831efc3a3886d0e8120ce3d8883309cd35666ac87a89a5f34bc3d94db59a62103219bc5f9066d0d662fc8358926707a44994d3b9a761eaa46bc1fb059a1efc3b888d68037006c00b8ab8803b008400e8ab895871ef458a816e8a0b0cac561850509a136ce21d894e99d7151429f899690a31eec5ce8cea818b1cac38d87bd0566214203ac7bd0566237a015c0c5005601d26d3c7bb0cca1d4c4ea4735856a1cd25f2c7b317c902f606c803b01791fc638188a48c33044c30c45818f1a1602120c7bd04821fc4495456b8f561c2417d856a931f1eec5cd898e89471eac21f87091b4d01ae251846480a301ac02880ee80cf01bc03380ee8c3b047c0c846198c3218741dd498f9742263a6d8c7a9022612f41a983ba9b5f1d4c3a34dad8f5614b45f48462931f1ef45d688e3131d36ae36f85c89b531eac6d3c3f1111116d641085b49b4b12ec07084149833167c2c48c18992b1c6c64a4ca399461eca6d1c7b30a5234ba6a2c11f032d00ee06c803b01a117b62f686f298371a14103820118362c32439c8730f7d0456096811497eb35143d5487397ea21cc5a647438ea61d0a505c7af07f6149c5054bf397e612da4cac05d132936861fd87530d25367e69887b29557110c5554d9d978a2ed45d28b631b3706f45a94d6f9ade1eba08bc7b7022e065a417c7a9067a20ba6ccc2a50ea631ba0d7c1310afe06ba6cbc19b168d2b7e02e8a69099915f62be87ae955b0fec56f40ab80da02aa43ac9070f7917be51084f3097917b643a86f088cf17bc2f684669457283c5bb8a2b1559264e3d785331325123624680dd0f59192647389488adb19242b64d9591da32ba618c1f3025e30c2061c319062e030a63dc927133627646668a1118f62bbe57787ae841f1ef4096820f182d364e5e28d91931a353a1e7c7ab086e0f3a6c7c7030de12c96592856897c32b9456e8be08d7f1afc5de4d8d8f4e191c2524d1b959e346a6a7c711165e27dc6988620962b1a141008cf683d307a458a4ab993c2278c3d5890d0f5a2ae46a74b878f6a07745c34a758f72179c53a4d8b8b2e1c6c6c24d719ae21ee26c4c1b11b0f239c2e24d53974a354a6c2c57f0cae17126b1c0b7026208da0a8c1511a99184e6b187ba8bdf2a042f7846682a3184c3df87af0a4e05445284d83941234ca6bfc7a70c8e0bec1c941518f52184c3df87af0a4e05441c288391afe17ec6c0ca090a3935fe4d98c969afb0bec2324d738ab62a2a678c7e319e1354e5da88228c2705442218d730f4e14b46a940c381860342056c0ad0c2535ee53888a493fb157c4fe4c538f7615946294d7980c634fa6bbc7bb0e06198c1fb4d75917226a26b9c7b905822b1a522c3e3106629126b8c5e7114535be19f8c8c9adb149c1fd846887ef1eec1fb86b910b535ae1a287c082a305443dc4d6985e6297a6b3c7bb0f5e32341fd8761068a216c2178a4c82a3054443b4d658a7618920a8c1510f5128d63da8647146a1ed20a8c78d02a2081c3dd87031a622b243d3815102a608343de852d112601ec17a82070f7607cc0ea81ed103e1a1445287610f5d358e3b0886e9ac3079447381d49a971ebc1fa846907ba134a664c2d102c70fd4689415182a634c40b182831ac21ebc0a88ac9112601ec51687b504e609bc0658d4b1991358669887bb15921e9c6afc52d1abb1ebc1a38c8c914b1eec4e6869318aa22926adca4d0d25030e06180d690df1eec387886e8e8b1efc3aa87449aaf0acc6ab4d59877620e41da4d57825e30ca0b1c44302c61ea26a8c52d1aa1058e0b18d559a661eba6a9cc130a2d2ff62968bfc82c7058c43b4bf58f7e2fd25d5c7bd016a2eaa6a8c1230a2d353e06e84ba97ef1efc5fb416382c635360a987b8855712ec0bf803502f9058e3d78527023e1ee416081f3158e224c0ea87a700f607b41a38a2d12260e543da82e502c61a1410682070f7a1eec3d4876103ca0aaa0b1c7b903e607540b187af068e149c141826f191a11144e587a901961eec29f878d023233226a5c53f0889329e3f18ca69a9314fc28f40c981960322545ca8b0f69351e2938a6c9a8b26f469d45398a721472309c0dd0c251b2e3658bbc9a871eec1fb86b90d2135063de82ad16150aae4e6883c83f30aac0fc44a189421cca69fc7b1055e02d44cb4b798f620abc5bc4d3d941e290652081b49a77194466688c7056d1a7e29f869e9a73) (ReplayFast.packedGroup 6 0xcc65ce89ab136229f442842778f561ed43d383310ad609dc25e446b88d61eaa055c7bb0f6a1edc08e80aa94d329a43d54c0587da12e21d6cc050f710eae1d683ab0b8919ce3dc8be3142e19ca71bc9090f6938d60f48948974f259c5d34e338f66115c6d14ad78f66113461745a98b521eb24f8c9f115ad3416221878d1a09074e3dc81f303a537be599883a9b8f00cc23148f5855a23d2640c911190216565ed8dee8ad32c7c3db89671b8d108e3338569084616525cfc7af068a3232198c7a705f60cc23edc7b10a7e1f6a3f0cbbd177e1b4c3f08b9f0f55202e4058b0291cb312c47249918f5e26443d988ee93232644718cc8d0f552aee3c5878909e926463d78761028e1ed437183450f661e2c3c4899109ea20dc46983db09f5264616286e90dbe1b6c58d87b30f5e1d840a387b50ace1b8c4c88abb0f5526460a387b50ace16e43d783450ec209ac0ac815702a613cc4c887b10f5233f4499897c899f1ebc26784cd0a5613d2717c213041229aa716c529068e31b200ac015001a00443df88e913212c16479837095e32c0c5828bff12a921ce0848af082571ef409580848c031efc30088729c57198c4a7467382ae19cc2f38e2980b20152359c6b30e65389e3b887429c4b1d4c6844e2397362e845a18d31191509be0a382c104dd3506098857b182d2fb65f68d409c4330bc3d74dc58f5607ec0b9870f05e6371270fcb470c662d225fbc7bf0bee2fda6f2cba51bc9263e5d689b7131d387633589609c371eb44e7890d1c1538665158a52809f013c42d4df59bea1ef265fccbf0f59090e3dc81e9100d08464c586a4825b09fc108812d04852bc614581f893471efc109828e934326844d18bff15e138566258e149c2f281451545a98e4a16a270ac8e719f11f3e49387ce877f0d7432b83be9c2702d43ae4d298a520d1c3b08d2897d70d644768bea9c231cd456a4e0f8b2e29da33fc14b0cfe1ed249acaa7134a2bc445c89349c1b260c4e94d3d943a28145238d3c99f31ee433981ca979733e44c58bca9c1727646664e098f722d5c703c1e31ae138165238a528c3318643dd4e038d0a228c1358723198d1fa616087e89c0334c420c465f8cbe2b621e8c3d10f75303e3da81e3181d37fe3df82c118811ca618b865b0e52218a120cdff0f6601ec3d487ad00f20904227865897d7195c4458ca684831eb42a087bd056607fc3df89910582055c0968bc918de0894227824104761cac05b8bea9bff1ecc03d80790f7a07fc10789910f5e1eac2938a509bfb1ecc2a088c293231efc160899084ef1ed417d8276947f1ecc29f8cde81671ef414380b2945328a451f4d7d8e1235f26fdcae50bb633526fcc72317d51dde0a987769be31e346f84b9f983a2e7a6f8c5891be137de12a8b02952b044c54a423582a634ea119c233046937d64e688409be7193c4a34ddb8f520edc1dd806519d522ce45987be948b1eec3d787530f561c0c18585271489369619d843e93e7165c4f94d0f8fd21efa01dc7b1016a00ec5bc8d3f00a6376a54ac529150916d621985b48ebb1d743d646e78dc61b9c5cb483f9a1e1eaa272c7b10a7e0d74272475d850e0342165c78d059514be2b184bc895714bc45689f909561d723bbc14b027a2a5238ccda501a911e618c872b08f2034230cc695107e1a422bbc7a90aee1862334c4550cd1160e3bb85430e32160a6ebcdd70f7d01263db87b5023a204462c8049032137c64768dce817b02f407b4def98a2335a40bcc51102e2dd243ec64710f92fae5f587ac950b0d0454248898f56282438783fb1111206e150881a87b32f6455a83d9157136a61398ae6945f1a0c20b8895145d0a6615082b1053134ee0f98b888e7f1eac21e8da88cfb19f439f4d0f85f6118a465c7bd13860894543465f9912281445d89271a76343c3d788cb0cbe2e8c5ba854f15712fc65f887ae9bdb07cc0ea4a95952a1ed26f5c70f0d150dc63d785271add0db61b68370947328e43dd48d98f66110c46c46bb8d76254a1b8c37111a535e66bc87b09bd30fec6e24de78f6631ce2218d0494772bb45818c7315f5138e0da8a3b1746138a6c1cd830f6537965da89b91b25263e5da898e879b0c341e68d5896d3239c5b4469f8f52195c34f4de38a821ea26f0c20b096e04a608c812890370ab440d4d7f8e361c8c3de87ad025a0312459c2ad1165139e273832d09bd20d63d38a2d0a660d1c41a8d7e96bb34bc3d444e391f22dd43d884e318a212ea3efc7bb0cc621322abc3451289036e33b8556814b1f6c052858716b903663d680d90fbe036a6efc7b3088614fc6a34d558f6635525cfcab5173e2ae2420c8410f79377638d88ed0de92f2e3d78a051795375e3358dd69bb702f405784ba887f1eac3dd83fb0e060c2c21f8d5a91b71ec415a82ad11b6137a6ecc7bf0ce2375e3a9874086ab0d5453b4dd5882e1efa556c70f1559374e05b8c2c954301ec3dc88a303be30522ecc5d9154137461608d9886171eec1fd8703085d0bb6176830b05d5291650583fb149a29126cec01d16d533ce5cd8b41135e366c6794a4b964e2d044d789b1136e36745254dcf8cea373638d86ee9b9704f45e74235846a0342556caad0f751cfe3b8873e98e72c0c63985e115f137265608dc7837a2d3a683c5a11a0d34263df8d09120537163d58a0908c5370e29e88c29b83)) (q (ReplayFast.packedGroup 6 0x32243568ad914762c9a74bc7a908862a463c68da2828b1ee45fc85451522032c25b87a90f56390429f8b6f0f6103463d8827f016a0acc0a280d09d2b2c7c56c8aed1b4e292c4058d83156a33b2225c7b10a521ef4107827f016a0acc0688a6b08961ed26d3caf31611282e3dd870f1416369a749ca0514c63a32225c44b0fb21eda225c7b9028e2a74225891296db1efc5b687449d232c0c52548099012285c14c4e8f943a28943d88d2d0efa006c5028cbc9d1b0f34739c01b0e59292e3db8b1f14952a661068145042129ae73987aa85532fbc5688b9b0f6e06f458f87b1143a397c5298a05154e313c50788b9144a26a44d88a6b16c62d4c59f801d16122a641544e7387f639ca745cafb15ca0c72744c7bf055a083414b4e8785be0e7209dc7bf0cca04ea742c7b7023a0a840cc4e838f6e047415081909b9b052c6e64d2b8ec234ac4b54d379912244456887b5194236743c2490f98960752068c7ad0f62243c068804b1a6d3a066508c511746246273fcb3f1bcb26ac5a989b116c6379246fc7bd0402237a503c817140e28aa692c78d0f7e0ab46124a3d95b228f2643cc871a4937ae6f587ba9cfb149c5898bf10971230e03d88c2879f1eac29383ce9cf71ea43d78e799c821eaa055c7b50f761edc15081dd01552a5654a87a69a8f244400d8cec829b2b6c49f40cb829a032c6a34ba7974e15a2495c7bd0472204c4954a578a7e295a712c2a51c4930ce13f8c328da32ef43688bbe969b2ccc53d491992322f522ffc7bf0bfe2d32672cd2317fe269a4e5c37b139514961bd852519c922a60f188a899d333a43dc4e59939e3962584c40316122ffe5ff8aec8c0f2c743038b1e9cef1ebc3db83470eaa0bdc4eb4d2593621dbc12e8b331a4a2e9240fc7a706f6207a73ac7a90f7a1ecc1598c1d0f5a113c0ff8b0b016e15046fc422d87fa0fec3dd82a1045939ce3d5870f107d39ae20b8b44908b23b44224ccd8a0a333415b87f58fea1f3a477c7b3089e1c9a242c7b3090a12a622187aa890b1ecc02d87a90f5e23bc58b405b80b61eaa1e6ca050f5e1cb472888f9143a32f202dc7b31cd61ef40a38cfb00b6390c3dd8201090a1ebc1528527110a1ecc73587bd16ae33ec0a185e70a8a015402e80450b1e136469f87ad1bc5016e3d781e30286179c0a387b31cd61ef41578cfb12ba1a1462087bb0efe25244738789029622644a787030e2e1c8448182a516ae0c2c15287bb07f61a4c29385ef11a6016c25489310f5201941e6494f988225743dd8685129d39ae0a581471cd639c63dd871b1ce21eaa3a9c2a50ea6240a738c8991c5539ae3d98b57029204f40a3871b19f6050c2f384c102961eac2218e69039e07ec6f88e6b1cdf39a40fd814716ae13040e78df119f6071c62d4e6b9cd639b660c87a89cd73114158806300aa029c098805d1a62206437786851a720a947358e6d0f5e149c0fd81cf08861ea40788313070e31fc412851f0a07117c32a865b0a76132c2818a6e9cdb1eb465487a89cd71ebc60784d90b1d39a60a387ab16ae1c6c2608cfb0296235442282c30f1a316a733cd4b1442326625e89cd193122a6018816880d70be4035464f8c9e22a2732c7a912a20f240c74e63937a3972674c1f3027a33a2730c9bd1911293e3d887af140a23e45274a9b8e1e2a6a6b6c7b70ec225025b9c2ad16e50bce3d5870f05e51d2e14b87af054a0fec3a5490b9ada1eaa244c90b0911397e6f08b769bd31f3c65e42f385e637a2277c4ef14c9264e3d783470ec2264a60ecc1d0f792c9622787948e870ad4157874294832c9425c401d95a21ed42018b0916d62bb400e8c5115b2330c5204e5d87be333415b8e5b8fea31e272cce4513b20adc70d8e57937e31e272ac7bb0f5630444268e5385e623ca724ca191c312cb66d78de116571fe45bb8e48895712ac3d34a3994721ed21b2c3650f652c265848b2a960f2c2459649a79612269a56ecb071659268656e89a095e72b745794aa7954e268251ecaa715e51df651e877c9ca328f40da4d7b9af6284a727cd7b1429280e6bd8a0294ab29545094de194aa28526d7ca551405322664488ba9b5332245084505924e19421efc3df0ca1102620487bc825b1c3c7274013802604b201dc03b0f59131e1948504898b131c26249c38026270a108c2110f7d19f633e87be9a8f07fc6d44c0f9a8e1eca0a0c1411bc123d647a87bc82af055c60747e98fd21efa43ec87d0f6904ee6d787be825304ec0944aad955a1eea46dc2b111b51d0e3a187be9c8334143d948c5918a1ea22c1c78b0b05036e2ce80da9833073c64a44a383f6306215dc2bb09450dce1b987b097eb249c5fa89271336295450a8a471c8230e661c8a531c2d393e1fd89cd0ace1d8434b4de98f56149c6f44e4d8f1a26cc5ee4e198ff23862725c597168939265298c389c33386461c4e478e46248a4afc5a312bd37e66fc87ac9c8b0f7c4cd4e438f1a19ac3bf495f8626257a60ec0b51811205e3d88a1b11f228a200dcba30036307440b4e41940638fe50a87f89c7b22545a64e3b8f66328e29f8ca29c7335e44c344498f5a112471c43658f5e368c1a3852906c9270e4c389c29c731eb4207c541081d0df60f4837c9b072c0c5788b6b003a33b22bec7af068e15f268dc7ab0e7617f42fd87a91b061eba53ecd1b0f6921464b283d312c5) (ReplayFast.packedGroup 6 0x1ec43de871b0cc619a442087591595240663e83cc846b08d43dc48a995e22c9a43dc78d1bad217e16b8a94908b26f46d441858f6a04f40c288a8905b391472f87ab137a36a474747f19cbe2cb4529893486ef1eac4de83768fbf1154536475b8f76198c3f847598f7a109c53289d306ae1ea2025c5bd0b86012a238c7ab08e22e3a399c21914e91c6659987bd0f76238c5028b9b163e0f3465e81bb95b2369c51d8b3f1bde25d40dd437798f20ddc34dc6431d2912d625a8c8e8c87289474645d588aa240226cc4d907b10b2e2cb82ca8b67190c2ea85b28c3b1c6c46a86fa8c231864152861c8c0f179c67f46058f7e0a8467746038e0223cc37845ef828e37322bac4171c7914de2de85c31d15012e57d804a88bf1d64649445b829633ec4a7444b97362fbc50e8ad108062cfc5a98b63174a388c5608a0508022d3c56c8b3b06ea2c9a217c11d054201b2200ca1d1d261ec21bacad106e90ffe56c8da6803b28743d88ad1189e00745848ab5079a2b621ecc20112d613421d8c18f19850ebe38d884486ef330c1ec8da886eb0dd451d8ab519790dd656887b515da28ec5818d9d19790d961898ca685c70b8c16f8464861331346e8869304eb10bc2f7426d8f76081c3da8273028e02aa132ccc318f908ce1708e8683db0b8c16f8460828b341c653411186b233c2040c7bd0566307201bc7a9107200dc69888d90f5500de01b810b01021edc01b87a9107214fc3dd87ab0a521c2422187b11c821efc15882a11836309428b410b8f560fec43d404b95ca335201bc7ab0f5239043df85290f7202043db87b50f5214fc3d881110886300c1d88e4107520c344a88703006e1c6c06e86630562287423b89d11c8a398c5028a0f144a2fbc5018e4f0ff22b4472f899f0a76150c5728b1f16b6151418c89bd18f23a3c5538c4f1172012c29487b90f6a304c2218c031c821c6c06e86630e060fec46c87890dd206e4085826d0289042e3da81470cc61c0c1fd81dd0a52042c130814480972f34715814b0b76168457d8a4708063a3456c8aed16062c9c67980b5009608cc3a58d99068236920ddcb6315822e944c741b98cc61c6c16c82d7061615d43ac897e828b37442f786928217110c381890b015a14a45c182fd0cc60fec6d6810b023e1f7c3488d99149a09942a4871881bb1ed40ee82a11b76316c6378e2b01ce33ec1108c59181500de3db87b90f622fbc23b8a031c8a398c72787f915a2397c4cf8a1d0f6a300c5728c13163e2d6c2a2852906321ef45d7844b160202d45e68b9b028a012c42f890b1566291c06e8b6b14a6269462788b9063211dc2a2885f13a2398c5028a0f144a2b443da8b1f137a242c5598c79003a3a3455b84770a8a0c6442f80371566037460f8b6b1d2105163d88143029233ec71c899880971ec415885ab009600a44c38b85042104463d480810f562544722853f08ee27447318e5f143a1ec41e48c09173a1eec5018e4f0ff22b444cf87b70f6a300c57287b903ba2c7c5ad8e85054206ec0dc8ab9022239045804111975a39045f782951b7631bc52380e701ca33ec7028a05179a082470485ab18b22a9c507893b043e22e4512818f137a2ef41e68e9481030d1c3d4883907520204045c6471b2902062948e990f520ebc5eb81110f562b443d489511c8a14fc23b89d11cc6397c3dd87b90f6215145eb85430a7620e41d485290f6a0c341a38a031c9e1fe44cf808107320e5c16d808b18b638140f68cfb03aa07cc5728c4f143a28145078a25154e291c5f7864b0c821afc1e4893b031e2e745ad8e8d15b233945768145054a1d6c302860712d63a746498b490806081c5d68b0313562f3464341458f720d1c3d488390a520ea42a28bd70a7e0ebc4a8847713a239147318e5f1406393c3fc8ad1133e02041cc81ed0f621ed43dd85430a760c341cb8dbd05b6022c62d8cfb03aa07cc5728a47143a28145078a25079224ec0c78e8d15b22bb47028aa7189e339446c84430e3605a45f7864b0c821afc1588b9d16b60c642668a4917e2116c22f88e113c626f46768d83160e26ac4d882750e362b9429f87b10f761ee45028a4717de2e7456887b5143a14ec2a18b5b13a205143748db9175a327458e89b716ea12f4593878506ea2d045d38c9318561f4456085371aa509d65e682750dc219ec64e8b1d16ea12f43c2837519821f2c2f4869b0e6509d65e68ddd0dea20b41ac85bb0c062ccc57d8b1d167e32845938c2b174e318a088c7bf0f1a0ddc3a285fb015316246d1408b8eaa14a42be8a4901161d543c683648117390418083ff08020c22040c7b105621ee45ce87bb15a21ed41a38b5b0a521a240f18ae51cf22fbc62d80e701ca381467d8e09154e313c0ea88a3001e2fe41048977023207c40fa808b010202246958bad0c2231bc67a81a5034e055c64d84d114922c745e68275044622e407e8bbd01de04440548cc49d3b0ab4100829697af0d1c5eb86470f5220e41d48d959b2a1eaa5ebcbd71d3714a474ccd5d0f553a5e0008ca6981339043df4bd797ae26f42f987ab063211dc3de87b50f7605145e687b917f22b445ad89d114061ec450e80b50566302457287a907920c344a88c791cba393c72f87f9133e3a5c3df8bef1602316c10080e51c0a2c745238a0501ce25ac5538c4f141e382452488b9144a24ec470801d1d1a))) (q (q (ReplayFast.packedGroup 6 0x2c042018951159e2e6c56c8be115da1f8458182ca86af1ee45ad8bef1666281452380e50fee1eac38184430a4e0fec53887b515a2078c67d805b189e2a9c4518cfd143a100456c8aed19ca0dd45838b3f135e25d45b187d3153e38bc3b08b051cce30944658a6c86ab32d4221870307f6149c3b084cf160a09d2074c04b196a1ef405a87ab088602943d487b9104e1c0c55980e70f4e304401982db0a4e0fec53880e9147e33f431f83850f6e23cc5418af715c600ac23c404b8f56110c381852707f629c43d387b119fa0d5c02587a9104e14fc1d187b50b2e0d5423487b086ab1edc57b826b1a5e390436f86e306aa0ad439a86c717ad0e8e3d3852702bf33f454e404b86ae1ec43d585271ace26f46668de1102e36bc3fc80a51c0a1e8c50d8ae507f61c0c23889d10f9e1ea41d185db134a1eac293844318220b6c2cb86610f161e2465a8baf0f7a209c3818ab317de2f343d387b919fa2d6c01989d107f629c44de893d0c7e0ab43db8b1f112e2bdc0ef81d111722e6c0cf89510cd223cc5418bd712f20a940c9819502be0174567895b16e214dc5408b391496214432f804a87472b945688c4f154e1e9c3dc87b503c62b443d584430e062acc5f78bcd0a4e33f45ad88f915ca304416d893d137a3334451894d0dae25440a18149033e291c51f8bcb168e0e141d18ad9140a23cc4b28aed19ca0dd46448cc7160e24442de871b13562bec3de8ca116522d045a98b630fa61c7c5608569174e1a6c63d46698a4e0e1451f43578f4e1ec43d5852719fa110c60882db0e060fec53887670f5214fc23487b715ee09ac28e88850dbe1b8c57187bd0cd20d5a3b3c7a70f621eac29387b919fa2d6c49e8d67137a33346f088171b5e1fe40528e050f4623e450d83fb0e0611c44e887cf0886304401982db14e22acc3d488270a7e1d9c31f895116661edc0de8d67199a378440b8daf0ff238143d18ae50bb6269458f88b9135232d43de8b01173626c45d787b10a7e2fbc5e688f91436291c28f838507462a0c4b28da90922345c2018b3f16a62d8c5d28a9f04ba012c3f08acb15b51d9e221870315662fbc5e687a70f7225345998b5b15ca24f466685270f6a2b440f18c4f154e228c523851f12a2050c0a4838507462f2c4798965140a2b646638c8906ea2bb467285bd0e3624445838afb19422cfc5a68ce688d31eac29383fb0f7233f43d48a9d0f6a2534381844308d229c43b086cd13221b7c37188a315360f8421487670f811b363d58c728cc3145c1c286028c7f32d43de82ad08861c0c55987a70a4e33f44a683fb0ec22c543a58b051a26134c2758c2300ba363c4bc8a9b0d9a1e243c584350f9618fc4b6866107a6078c0484ae3855a2c0414b82a514d92a7e5f787b71bde2b043e28a9f0f992b2e6418a4712212a7e5808e2294fb378470b8e0485971ed41658bef179a2c7c3db8baf127a1e9c5938a4b1682366c5de8bbf090226bc5b187a1153e1b4c66b8acb16ea063c5608cbd0ad2244453e4acb979a0b2c68a4ab38f1a3872532c69714af1cac4bfc24d02dd1a1e45c83ff135626c457144cf85961d842cb87010f7a0ab41008e9d044e05bc3b1872b051204c454186870f162c3c19f84ce90af2c1442647798f72078c3bc481b8a96063a1aac4e506a91de607380e519f624e438acb851c111a6e5808b1c863702cc67140a5863602943d584430a4e0fec3818a710cc61d8473344278f161de21abc42714ca14fc3ed89d31bea0d5c56540a58f520c6c05287b50f4e1ef43d5869b0f62390437ec7b912fe0a3a34dc7ab0886149c5c182db0f4e1a6c2938cfd153a390a34dc7a70ec20ab434d8c4111e629b2359c7b903c6016a34dc4c110ae346c4d1828f042a38222dfc7150dfa1aca18dc31b151d16ee52b87a88637206c47187a7014a1ed43db81eb163e2fd449e8d670f5626f429383fb199a1ee45ad8c59063631643db87b90f4e02943da8319005a1f643d4807711d21eac7208d0e86372f34381844308e230444e8831b0e36390c7158bef181616ec2df895100f601dc03c8cfd15f62b945238cdf0c0a287472f89a507522e6c52988b912ca1a6c5598bac98b31edc3d5852710361e9c3d88c590f621edc3d58527014a1ed467e87d898b3198c3818cfd15ee052c38d8cc6952b24f43e787a7197a320234dc9bd0f9e33343d58ad10f6a36a434d431b85b60c6c181481b8f7a206c3de8a949037206c3db4ab38d4a24e63dc8213042a016a052cab30f7a029465a4759908a2892052ca8f014a1d643b08ab30f7a1eac29383fb0c26239462d8665127204b2052ca8f0f521e9c559875915921ec43de87db0a7e316466d871b0b2e029262cc4050f7930764ef812c8eb31d643dc4a0b8ea609d23acc7590f6e2acc3de87ab0a4e1c3c1fd81ed05622394505475995661ef43d887a906260c343ed853f139a1d62505c7530f56282c699868517af1eac293870f07f607b413a4b8f8d0a19ac4ae45f9867e17e431387c096131eac2938dc5160917e619f85f90fe50d96683836495670ab454a8e7b18812a5654a866b0f56110c522427592a609d254ac28f0d0a0ab43a98a6d8f56149c1fd898f144109be13f827304dd27f647989fc80b7016c6b8498f8f761eac221870307f60c2c6ad497f842a016c6684935982600dc66748418f7e199444a8e268eb3) (ReplayFast.packedGroup 6 0x228c3c587890d6a05b463288e719fa398c6fe8cdf143a397c4e8853b14a6063c64985e9154e313c4228d230b8e28943508e8d175a347a071c0df0f761d843d5870307f61e9c22185270cbe1efc1d882b10f7a1ea43dc81e30dfa24e467d80e51aaa35c4451800f13862a1c03d811f109a215c34586e105da2e4a06fcd670f4e2fd43d584430a4e291c32f87bf07620ac45728bef179a2ccc3b3871b0f5225443dc81e31882116c07280e7140a38244de8b5b03aa228c52a800f17f208244bb8ccd03ea07c403d8cfd0c0a31bc6cb8a2b1bfa287458e8a5313a21f3c200866913422cfc45c89ad16a62d8c3e987cd15822d3c59d8b270c022a544f089e301c6037c49647678f4e197c3df83b105621ef43dc81e318822fe4072805a8e672d8c54f471f97b6314466244ff8f7e1de437e448f95ca12f45ba84ff1222123a2d2c44f0e4621c22a5ca3114662f6c2808d1889232e84248442788861c1c3c485ec87630ec43d887ab0706149c38d84270f6a165c3848cc70cee136e3d48499867a28fa213c7b10d861ec41d887ab0a4e0e0c221865f0f7e1ee43d381e319fa136c38d87b10b4a1b5c3d488e70a7e34bc51f84270f120cf44b7857b0756274a248cb3111ba322a247cc9319410f4e247849882c7149c16882d902c50ec63d5865f0f7e1ef415687b10e3e1ccc38f81bd15ca291c50d87b111f2359c6d7894307a62b3c58c87b50bb626943d584430a4e2ebc3de865f17de1efc5e68b3307f62d6c3d48ddf147e328c5898b01070a1e9c49e8a83173623cc391895113a2398c6f0881714a6313c69189a91362329458f8403167e2d4c5b18a9f174a2c0c12e8aed177a2efc3f08ad904ae1b4c248854b07611cce3dd87328e3f197c3df8a4714361ec447c8d671b5e250c1e98acf16321eac3de8baf17de2f3438f87bb173a227c3d48ddf16b6281452a80e9149d1c7e3db87ab07a61ed438485970886149c3d883fb0ace20743d48d2f16261e2c58284d3184625e44b643d38f621eac32f87bf0f7a0ab41e987bb0e3e1cce44b84da8e3f1ec43618b1d0f6e1ef41e987bb0f722fe432f87bf04020ab43d88d67148e1eac2938bef179a2ccc3d38cfd03c62fd45ad87a912a2377c62088a30dae28140a48a55102e294c0ce83311cc62f2a198c9a10cd20cc20cec5270f7a2d1c5a4819d0c6e332461043d38f620f4c361cca30f510f4e3d887ab0cbe1efc26d87a717ea1eac29387b119fa24f432f83d30f6e06f458f8b5b0e06359c5238baf0f7a23e450d8ae517de2f34599894d16022e6c3d48951147e28141c2838714aa23cc40b8cc714a61c8c4e880e9141e12444d0866911722cfc4d48b5313622d8c54f8ba50c0209744888bbd177e1f8412b86d3103632f21e9c5271aba1efc1e984db9bbe1ea21e9c5270e06110c1fd87a71b8e1ee40f18cfd099e253436b88e70f5228fc6978385070e1e2c3c488f312f21ea42938cfd0ec21c0c1fd8443191a2e7c2698ad500ba2a04048897b07a617346ac84db185a20bc2af856f149a1a5a334cae50cc3345c234465f8f1a18fe3d48de70f5506be0d78d88869b0f041a68d588c0f2444300cadb15da202a198c8b9066114e669086c28a47148c29c401f8b82007c2a54021840635fa00fc021003e24622e0c2d705b22aba2dec19f0ad111c63db81df132a1ffc23845698f72074403b8cf88a6f1c3c3de8a9b110e09340ff8baa899f012c23cc7ab0f523022238c9951a8a2ab2234c4031a420ffa1d1c6011bb10d963df887a82771efc3b9813a86af1d8429383fb06e2288460e42cb8f560fec3b08a711ccd0a3621187b481d326f466640a5851a26540c8404b814a1e9c3d5852707f61c0c2218a71009603a40a887b705961eac02580e902a21edc29387a7061333f467f42cb8f6203943d48d551c821b8c3dc860704320c22074c04b014a1e9c07480e701ca338a074c7a900961ec407487a70f561ec429387b919fa33fc3db8443182200cc16d870307f629c42e0863e81d31e9c3d5852719fa332c3da404b8f561c0c221852707f629c405287a70632012c07380e507461eac22187031566029402587f70a4e0fec2388ae506ae2f343d48365196a1ef460882db08d21edc44b8b9b1ace26f46668de1148e281472485db134a2c7c45c87a7175e2d6c5f78a2b1c0a27443e78a710ef203a44a88acf143a100456c83ff15da2c0c16587e1149511a665a87bd08860fec3b08359160a33dc54d8b1514ae2a0a1b2c7ab08862d6c3dc8bef137a33346b38de1140a28ac7028a471c92039c4e887cf0f4e304416d87030a4e0fec53887b515a20c0c67d8aa7060e108423487ab0886304416d87030a4e0fec538876106ca2c146a584d31cce30b426e841a88d31edc58f8af7117201e467e8605143a100456c83ff06ea2c9c3bc8cf286af029402580e501ce1eac38184430a4e0fec53887a706320d5c1d1c7a91aaa209c72087890f161ba436f86e30f72285c1d184690f6e0c2439944698f560fec3b08d4b09a62a6c51084f512f90e8e3dc87ab0886304401987b503c600b402d88e902ae36645364357814a26f46668d671bc2012c5028a2b1c0a291c7248ae50f56149c1fd870308e227443e7844318220b6c53887a7179a2acc5f787a91aaa2d6c1ab8cb50bb61ef45d789a501d228742008d171a460d543db8b1f0ef2)) (q (ReplayFast.packedGroup 6 0x1ea41ec865f0f7e00743d587a90886149c697844b91ba340465a87ba87b31ed434488dd1aa90b661ba8a470f56149c00e865f0f7e2f343d3893b0f722d6c0f986c30f520dec1e483b111ba0b6432f83d38f7e1ea415887ab08861c2441a87b7196a1efc3dd82a11836309216cc7b515a204f436b8c0303aa1edc58e856d03ca0d1c17a83990d8a0f4c1fd87030cc61d8464c82d918c10f4e4e88d6701d22cb472f8a53154e22e447e87bf143a2fbc59987bb173a316c07280e719be28140a08545007200a44a88e13031e39845d6840115b22bcc3b7893f0e3e24421d8c7ab08860dde3d48d5486eb1eac1ba801d0f62149c67e83ad0f6a110c38483830f52126416386771bb90dd63d883558f4e1b0a1a6c7a706f60b5442f42a796660a9a0f0c7b903c20af40ea42b791d63432154c66d0e150a9e4ba819d167d0a7659989ad13522cfc0de8b1d07fd067656e8bff160d021e4828e1f07a5008e3df82bd053a3a7200ec65f0f7e0ec4158801d0f6a165c3d584430e12008c2f688dd0e36331c3428cb5140a286433d87b7184a0a9433b8679173a2d6c2ed8acf0a4e291c5728bef179a359c52a87f9163226943d48b130932235419f858f157603a45308b0f1cbe152c351869914a634f45d68bbf17c1008e3d5865f0f7e0d34043801d0f6a197c3de87bf07621eac3d4802301ba037e3db8b0102161eea06ec7b505f61c242cb8527146a0d1c52f87bb15760f62043c7bd003a1ed42ed8acf0f56110c2938a470cbe2b945e687a7127a1ea45898b5b0552197c3df83b10f5600743d48b5b1ace1ef45d78a4705622fbc5e680870f762e7446f8b01113e2c7450280dd179a197c5f787ab0a4e00745d7893d0f520ec43da8b5b0f7a1ee40438b9d0f7e0ac43dd88df113e2c0458e84430e12306c50280df00f6359c52a8e9d053a02d413d896b054e36bc3d385970bb62b3c5238ae5166623e40b185310e9e20dc71a8a8903ea06744a889d1014616340c789d9056e283a06ec9511cc60372154c7b7160228143dd895105522744391854115060e1466f42a98f7a1edc5808b9b037a2ccc58f8d671b5e29543fc8b19134a22e44d489b10f762ebc5f780e91456283c5298c4f08062cfc5a98b63153e2e94581825d15da2ef45df87e115b2095c369881b1201037650e8ae50f6a176c5678daf14aa1fe458c89a5166628ac06e40df95ca1ed42ed8a47159e359c6d78a550ff22c644d28b33147e28740748e5f01bb283c3f88a53144a2d1c5a48be10c6e138a043c7bf0f6a2c4c38485970ace20741aa40238886355200ec7ab0cbe1efc00e834c803f198c3bf401d8cbe1efc06f87b7037a2c7c3d584430a4e291c1d882b115ca2fbc5e68b33140a2864225871b0f722d6c0ee845b154207543d4895111ce391452a87f9003e24d465183c9115628743e1878b0f12007429387b70f7e0ac433d84430f721c6c22d8aa10f8628740ee87a90792254472285ab16b62c7c5f78bcd0542225c6208e83184a2eb40738e21010e082c4e8893b0046063c731870d080220b45968b0d13422b4406e804911722e7410f8bbd06ed00763dd8b9b196a238c5688b19185e27447318e5f141e294c5128aa7117226a44d8801d031e24ec27f8bad01c61fc439689151925007e22587ab0886037c3db865f0f7e0ec415887b90e36116c4a88e450f5216ac5508b5b037a2c7c2938a4715ca2fbc5e68b330f4e24f45fa84ff19fa01e403b8bad0c0a1eec5cd8cb511c62b446fe89d11cc60aa43f8801f031d007650e8a05141e289456887b7037a2c7c5728b330802007456c8b3f06ea2d4c399444b8cbe037c3db81bd163e1eac2218a4715ca2fbc5e68b330f7a2ebc58087bb173613643d3893b1826359c5fd8b5b0f161e243d48ca3079225447318b2d1cbe294c710852513a2063c2008d171342038c45c8bbd177e1b2c24086d113521b4c0898c931362193c22544d98cbe037c3db84ff0761037e32f87bf01be12463d5834d8886149c198c7a9162d038e4d08669117239fa06fc7ab01be038c3dd85271ab9038e06f83470cbe1efc60983b1126a1eac2218527148e0ac45728bef179a2ccc071871b0f722d6c620845b01ca039c28b8d5d140a1e2c3c48b9d14321ea465183c91c42149450e89d11af61fe41988a1d0f7e0ac43dc8c41140a03945ad8ae517de2ccc1008b0117f225ac58e8e0707ae254449d883505ea23847228e63031e2b44596882d08022a9c56c866911720dd459f89a9164e25d41764331975a0cc43dc83470a4e078c70381cb1146003c104897711ce022469581310b8a171c5f883d710c623b40b4834d0bc217aa198c93b106a0bd46b38ad1163203a472f8a53154e313c4a8818f08022b64576837519ca2c1c59f89ad12ea26c45b18ba504ba1afc3628641103d0bb64d88b3b16c62d3c5d28ac10921038e06f83470cbe1efc60987ab0886149c52383b105622fbc5e68b330f7a08045808b1d140a2f9461287b916b60a946208bf90e9633ec0728cdf09b20f5c7038a1d0f52254449d82f50792398c7108e4511c22cb472f8a0f13a2294c512818f1d1a0cc206fc7ab0886149c52383b115ca197c5f78bcd16661e9c49e8bf51ace037c3dd8b9b07f61c0c3b084cf1b8e038c38d86131aee38ac33188e307a2314c56887a912a22d6c0a588f10efe216c08f83cb03aa) (ReplayFast.packedGroup 6 0x2d415680250f7233e41aa84431aaa030c0078013044a2f22061c1f103ea02d410682ad04fe03242cb86e30dbe2b9c111817102de30cc06181a5022d04665118b050f7502b606580ac822f066c0d740ad8f7e08345d48b6f015a084208ac115099a057a08ac7b5099a007402d8025022a1edc58087bb0f521ee456481df0f62007402d84cd1d120a943d585270f7e2b541fd8a21106e110c651804b0b2e33f46978b691b5504563d5801d02a21ec43df805b055a133410681631d120a9429388ff04fe1ea408a87b5106e1ec42938a3f07061b8c36f86e914c22c3c25e81310ade08dc19e80b707e20faa08ac7a90d9902b63f5811480b71eac3df8025003a065c05687bb099a072415881190f6e07ac3dc8147002a016c0e58219138a1d2c0cd805d022d04660e484cd0f5602b43dd83fb032e149c012801d0ec21ee454e801500f6179c0008d6f14421eec3b08b67087d02b60cb87bd0f56149c3df8025003a081c139829d0f5213340e482b10d8e1edc6df87b9153a051c00a807b00ee179c221871b19be2fec70a815712ee04646fe85450db61ba4019813102d6352c2328b0f02f202b40c4429d8f7e007410381970f7a1eac2938025099a072415886c70f6e36fc3d48b130f722a740a3801500f6179c4b5871b0b2e2d9c0e58bfb12ee0cfc5758131068a2c3c55d858e839313340cb815f803a1eac29380250f62057a0cbc7bd0f561efc012801d0f6a126426682a70f76184c1fd870f0f6e1ee400a81df0ad219cc03c8077039223a46cc83d115be047c14e8196854f1ed42cb89511cc600943d587bd099a1ea43df801d040e126415886c70f6e1ee41aa896b07621ed40a88b13002a316c0738e150a4e1c6c37182a7067e01ec1c289f311460d140f7858f1cfa2aec6b942a78f56149c26687bf003a081c3de84990f521ee45ad82b10f6a1b1c3db8151162600941aa81cb13020d5c5ce8b33163a176c5728a47159e281450c89511c8a29543fc8b19134a22e45158a53189e100c59f89ad136225ac20c8a1d0762005462d80e71c2a2eb45f7871b19be2d9c3c587890a9614ec69e8ad91bf60a9c5938b6316762e945da89c1067e23844f98b4f05ae0d0c1a28da1158224f42c788231cc225a42478958867f1ef438d83ed09e60db41eb86ab067e350425c44198f6a149c0b188ff083113363df801d189512663da87bd0f561ea41c180250f7e00746258ac888331ee40e5871b15d50e0e3d8853f0a4e1c6c1c18a3f0b2e12642bd83ab1c1a2c3a1aac7bf142e316a14ec19b17e50096012826f8f5239e2074c5d30ade172a068c0e9031e211432140258f721e9c294801d0f7e0b043d4837b053a0d543d58dfd0886147c2a2853f0f622dbc012820d17f2032413740258f7635743db87d9153200940684355803a1ee43df82c1053a1e9c3d4837b0f6a037c51687aa853b1ef414e87bb11c62e6c3dc801d148e0d5420c81471276359c3d4895101d2397c52987bf0f622cb450e87a7126a2eb41e4837b05822fbc5ad85291666198c3d5870308521edc58f8c3f037a077457281d5140a239c50788ab144a1334268c71b0f761c0c331834d0b2e27cc2e485a71a8513365688aa7189e22e44d489b1136e337c2a084cd13a2006c39689bd1cc22b646a387c6899b1ef43dd88e3175a2e6c3db81bd16662c7c6b38b2d1cbe294c55388b9135226c44db8ae5189e28745028a0f144a1c6c00e85410a8627440c784011cc21c640dccad90dd21e243e385c9037212ae2f1891088531eec1fd87a70f520dec294876105ea216c452881f05b219042a1853b09550b663d487b91ac20caa14eca4706aa24ec6b387a912a203a472f8a53165a28743d88bad0f7a1e9c1e4837b0f7200743df82c117de2d6c2948b33040e313416c8c6f140a337c3db8b1d15a214941528a0f0a860d1c6df8a49154e289426684d115ca22e438d8c4f1cc2394456c829d14760a9c5938b6316761f4c3d583fb11b20bd45ce86e90f1223845d28b4f176a2b044e08ba110462af45d989691a9e25643ea848f178210a45df44198f521ec43de87a70f721ed416c83d98f76042c3da42d9869a1e9c00e87bf058214a41038c4d18de1edc1528dbf068e191c52488370e36165c446417d88861c2430e41378aca182200ec7ab003a197c3df817d0f7207cc16c865f0f7e00743d5813702fa1ee40f984430a4e1c741ec871d0f7e1ee40f984430a4e104c6858b8d0a7a33f446e8419075a22440e88c650f6a1ddc3db8709117e1eec3428d0102c61d3c27387350a610f663d887a90636150446e851f0fbe32a41bac07b0cee0eb471b431b839634043bb87ba85b31ef41ba82ab850e04bc3d88c45181a020418d86850f7623743bf417d826e1eac22187a70f52388209bc7ab0886007432f87bf05b21ef4097813706ea04e63d88081123e1eec34287030f7207cc622831b11ba258209bc65f0f7e0b643de82ad003a04bc14380b30f4e1b0c060c7b10102247c05a82131256030409ac7bb02161e9a060c7b50f7207cc6188afd027a311c09c813503c20aac01c824f0182034c0be813713910dd63d58527003a197c3df87b903e633f41d687b506ea1eec1fd87a9147e377c1c2838703a223cc65287b686eb1efc3dc87bd025e0ab40f981ad0f52377c18d804d18810b663d58443003a197c3df837505b2))))) (q (q (q (q (ReplayFast.packedGroup 6 0x134a0b5c7ab0a4e1c0c1fd844314e20dc426984eb11da13c40b589790ca5066e00980a506ca1ef407987ab1c86110c60887b90f6e07243bf8c270cda066c00983650921066e293819a8393004c3d587030886242c29383fb14e20b0c0618cf51b3229b451088d30dba1b841ee87651545066e157874b0646145a079c7ab0a4e029422187b101e6309c3bf866d0f5205e619e8bdc81e71ec43d587b905861e243c580f30f52264c009865706b21eac293870307f6110c5388761035e133c0bc88ed02d505e632b866f07de12f42b285730d2e10cc0a288670b8d05ae68984d30ae613bc2e640f38f621ef400983650f6e0ab405287b90586077c3d5852719fa25244738c350f161e24721870307f6110c5388c11052e1d2c44b82a5072229b446984cf0dba13bc2e440a58f72029400980f2814b2b2405281c88277176453b40a580261ea405287b90432086c10687bd018602b62bf813b0e3602b209dc5e7153a1ed208dcdfb149502ee3d486570d7205e435440ad8cae218a052c16b0f5202ec00987ab0a4e0fec6e280a50ec20d640a88657015a277c211857f1536290444487d7099e1a7443140ad80260d643d5852707f6371405687bd04fe004c1ac87610f56149c1fd8dc51586046c12688f31535046e00987ab0ace0d643b0852707f6371438788f30d1902b63df86710275029600983650f7202ec05680a50f721edc0b587ab0a4e0fec6e28013033602943dc80bb1ba2046a0cdc7bf1082199427085bd08e102963dc80bb0f561ef413f819b014a07261b28012814b1edc67a87bd03be0abc0b787ef045202920cdc7b902d602ec00983650f561c3c1fd85271ba2234c510844308d629c41ee852f0f7a09fc1fd8dd102de2e4c6f5416b80260d94009816b1b7e066c2bf819d0f56149c3d486570e36171422186e91a5d06963d4834506a6135c19c8d58833705ac3b087ab07f61ee43da81470e0602ec3de827f02de078c29384431b8e06940cd8136834b1ed4139822902cd066e2b286d30d1505ae009836501861ee43da80bb1ba21eac0b583fb0236078c56f8e8282d71ee405d87b71ba21eac1fd85270f6a078c3d480130f7a09fc1578443181a05bc3818adf11a629c44858a2102623a0c36a83dd03261a2c25e842b0dca05143268d3513162e3a0a2c6570b9904ee3de80130bee0fec3b087430a6d04de5388a211a9612f205dc7b9002602ec079c2c106c902ee09d8dbf00261ec40cd813b02d61ea405d819d0822083a05dc7bd00261ec40cd813b02d61ea432b853f06ba1d843d580bb0a4e0fec09b807b06f60e1c26783b5153a1ed438780f3035e06943d8801307de05120d2c59710d105ae3df877517ed04ee3d887b7027607243d4413b8f721edc0cd87b1002606943bd813b033a226c3d4869f0fb6139403d816b0cfe2f8a0d2c19b0f62004c3d481a50f7a02ec3db41a587460c4c1c3869e8177083400987a90f6214fc0cd87b90f56149c124814b028e1ed40d2837b070a133c05d8d80834b1eac29387a90a7e146a05dc7a90cae1ec429f85790b9a260c0d280bb065220da124c527088609c45f1419b8f621ee400982c503361ea420882490f621ea43dc82c503921ee40ef80130f62066c3bd87a909ca10443ed82c50cae030c34f807b070e1f64605804b108109263db8751033a083e3d4869f00f60cf454e828c83371ee416287b103361ea40e481f78f6e36fa0e4c7b903be14fc0a9801315ee075403d8ca3099e07da0cdc7b9058a1ec43d4820f03921ed42cb878d00261ee416287a90cae1ef40e487bf041a066a107c13706f6133c10787b903c6051c162807b1145083e3da85970f6e1ed43d887a90a7e004c380820f06e61b8c27d420f8f52195c3d8835d0a7e1edc6ac820f0f6a1d842638868841f0c7c53c8a5e826f1edc3b087a90a7e004c1ae86570d3e16ec46284cf07160e341c78d291c5a1fec09b41c98f62004c3dc82c5039201ec3ec41c98d3e133c2948365028e33f45f1419b8f6214fc3d583fb0a4e004c0d2804b03360d42025c7b50f561c3c1fd8527002607240f6804b05f629ca0e4c53f10d229c40798513077d06be16b8d6a834b1ec470884e4833b24d40254115822a093c04d419b8e6a288206ac0d701aa02dc2a284de81e71eac17c80f2832f1ef44c3812b096d00ee3d88e13007600e44c541938c221a4a0c4cab51a6d05e63d4843912f60d4c6ac41718f5214ec35484b50d5d05ae0ee85ab0c92372a0afc37f0b35055e66187e714a6049c5028900824f176c5728c4f1a462ebc3dd889f173a2fbc56c8dfb033a292c47b86870d35046e3318a6c82331c2408bc5310e9d004e3d580131c821ea208ac09b04a6028a056cc4b015903260ff82b3024e092461940c3926a133a056c7b703be081c15088e5101203944878a751312046c0cd819280b7280c3fc804f940a35ea012c5f3199a397a00ecacf0f6a2b942ed831c8027009402d8115009e1edc26684ff0f56016c02787b7099a2c043dd83fb003a1efc74482a5022a2ea415680250f6a1ee433985e70f7602d4007820f0026198c35d404f80b6045400e87bf0f561ea40618c4b003a02b43dd876107f6149c2698a2108861c0c6aa8a710dc6013a061c7a90f5600743df805b0f6a2c4c6258e89023200743df805b0f521eac0a887b5189604545b78ba91d12) (ReplayFast.packedGroup 6 0x8623c87a9004223743664021833a004c010874700461ee402587bb0562310407281110042067400987470046012c3dd8d010f5200943d541118f6a121406ece07039608240d3897680b71c6c58640258a4e0d6460c871b0afe165c088817d161e0fc455d84d280431eac3d4852708862c5c221852700261ea4011804b0f76020432b8ae50f7a080403a87b9055e06745ad896b140a009403c807b048209c45238e4112a226646fe8bcd02e234947228021150e2fe446589d114aa092c3da8acf01ba052c02d809b0bb604842ec893d1632398c0c789a514ee2ad40ab402580461ee43de87a9028a008c4a68013033a1ea43de83591626066c567802300961eec04085db15ca1ef415787a90026067408a8e41148e281450c8d6714aa1fe458c89a51882039c0728709143a110c293865716b626f46a58025199a294c5078a2502f204c40d38ad319f227445e687cf0802049a0bcc7bb0102195c3de80b5055e080460b89f1123a2f342ec81a9024e0b5c60341458f6a34140a2412186b20d1431585f51cf9045610087b912d6110c293865719fa04842988163028a05e43da81151aaa0b4c7008e0f034e27c20cdc7b903c6051445181471b81045e3c4852b0e0a120a08ac7b50b2e1c240b1811680471ec43d4853f00260d743d585270886008c3da819b00961eec0ce81150f7a0804384812119fa377c2cb82ad1d3a0a942988179106e1d3c2b086270ae6164c0f7824d1292069c3b1419b8f561ec41fa84ed08d60dbc27441798f6a165c0e484bc822b1ed438484430a4e1ec41ae853f06b2160c20889d301b605e40888c490f1206ba011c7b10f56149c67e87a91bbe332c3d887ab0a4e33f43d48ddf00260d7429f819d06b2195c011858308221c6c4e988ed153a109c4b7402395ca066c4de89511cba2fd43dc81e3002606743d487b10f5604845f7852719fa17cc6ef88f9143623dc5ad804b0f761ef41008897163a2a744518c4117f2237c0118949179a052453e8a0503ea069c5e589a1148e328c3b18669117224f408a86ad1cc2181c593419b8f72078c00987a90f621eac2938cfd1bbe066a090c4430a4e1e347268120839320dc53041af88ce35a20d4c83710ba0b8c551419d833a0ec20d2c9b3168906763dc82c300961eec3db81df00261eac29381711292064c3d587090a4e1e3442587b90586012c3dd87b70542077c0098c1b19ea0a5c3d88cfd033706a44a441938f6a067c74241718f1a0b0c03b807919fa05ae30287b0828b078c09bc9390257228c67d86a4814b22e44d540839bee2c9a025c0a501061eac00983650096046e46e801e8097012c06180a5196a020a061c6890f69020e0098365010623741d840838f56110c1bb878d00260d943de808301861d8402582870f560fec3dc80bb100e078c3da8b15158631bc1138b0914d9020e06187b10f72020c02587bd050e004c3d585270e060fec2218a710ec233f43de8365100e078c3da8b151b8a159c2fc88f31caa1a5c126879081871edc00983650922020e04187b10f72004c1b2804b0f56149c67f807b14a202ee3de8079143e04ac108408380961eac2938308809702943d584430e060fec293801306ca1ee406186850efe0b0c3c4804b196a1c6c0ce8e2b01061d8405d807700f21ea41058657034a355a05dc0a500961eac221871b1c561ee406186850efe0b0c65a814b0f6a0732041c7ab0886052c3da81e30afe1c6c342870312160fec29383650f6e30d444d807700f201ec50f85c70416147c05d847302e218640c985e5023e020a025c0a50f56030c342877f0f720b0c381852707f6110c538801306ca1ef410982150402012c3b08b15131e1ed40d786b30f61012e00980a506ca030c3de881304021ee450f87ab0d0a1dfc5ad82c31c862fbc57289bd0be636bc38184431216149c1fd8a71179a1edc58f81df186a2bdc70186f513a21cac0258939140a1ed45678a550bb61fe466687cf1456267c4d288b914162b3c3da8b1f0f7a08045cd8213175e039c4c58e050056291c013801d01d61b0420080f381c22b6460f811a80971ec4052801306ca030c34287bd04021ee43db81df14da04dc1f787ab0efe0b0c50f894911ce1c0c61a8af7042a149c3d4853f01e61ed4025873f16e2133c19441378f72004c05283650f6e1ef43d580c30d0a1dfc16187b1143e1c0c0ef8c3512922bdc100821507f6110c48581370af21ea429f80f30f6a042c4ee855d099e1a440a283e10c3e161a09bc7ab0f62149c26d40f38f6e0a940ef8b5700b2067c0ca40c38f56029472187030a4e110c00983650f72030c00f86630e360b0c3c48e2b033a03cc2bf871b0cc61c0c1fd8527186a226c03d8cfd0b8e1ec405d8cf51b321a4a079c7b70595030e0cd80c30f560294613877f0026341c2218c110a4e323458283231731030e00987b9014a03cc0cd82c3018605ac3d587030886242c1fd8137039e19bc1f5836f08da106c20f83050ec21ef43d587030a4e0fec2218a711822004c1b28d5d14da0c0c4918a57153504de00980a501e6066c0e486dd0dc21eac38184430ec2149c1fd8b05026e15cc56687a883931d843de87ab08861c0c1fd852700260d941b8813714da23b42b28a650de905ae3c587890f56110c381852707f629c40b583fb0dba1b8455184ef09a505ae0b583eb09ba)) (q (ReplayFast.packedGroup 6 0x1ebc03587a70f7202a41eb80e701ca2a9460987a91a7609da054c7ad0f4e1ecc3d7801301521ec41b287bb0f7e1e343d481631c6605e404040c98f4e1ea41e48322817b087c124406b8f6a1ebc3d980bd00d605c43d387bf00261eb406440bd82e21efc03587b50f4e1ebc3d980bd0193211c72540bd8f5a1ebc0b887b30f7e1e343da87a70a5202f45be80d70f4e05c43d987af0f7e02f434085890191035e29080370946105c064c7810f5102f63da817100d61ecc3df878d130a1eaa054c7a90f7e1e345cb878108aa115c2ba40238f5a004c01187ab0f7e14a444240238a1a143c3da87ab05f61efc2948b7d0b2e1c245c880230e82051438b872107ca1cc2035c1710f7e1ecc3d787a70f5201ac05485810f5902a63d487bf00261e043c686e701ad01ae3d787b30f521e9c0b887bf0b021ed405487a70f5203243d787b302e21efc1a687bb0f1a1ec43df852906f61eb43f289cb0f6a1eac58982fb0026195c3c0806b0f5a004c3d887bf087a225433e87bd04fe02f2035cbfd006e06dc3d58709166a165c03541b798ce1ef2035c3d500d621a2054c0a902e21ecc3d387a90f7e26743d540d78bfe0d5a054c1710f7e1ecc3d787a70f6a1ea4054858106921e9c1a387bf0eaa0dec3d6878d002628bc3a040a98f4e1ecc3d481710f7e1ebc2c087af0f6605c406b87bf0f5a004c3c687bd0cea235c3d387a90f0202a206bc0c90f5e1ecc3db87a70f520dec3d887b90f761eb405a81ff0506054c0f981b7056e00d4464804301ae034c2a28444819303243d987af002605c43df87b5116a1eb2064c7b302e20d943d740bd8f5a0acc05a80c919b202f20b8c28102e21ecc1b9832702e20a6414087b306e623743d786850f1a212c1998c5b080d0cce62d83b485330a040b887b306e60a64193c7a711ba1e3462e87b706c60a4214cc28106e623743d9878d0f5e05c43d686850402316c3de80130f62102c2f842818f6a1e9c3d781710f660dcc46e82810f6a1eec3d7817107f20dcc3428299062b08343de86b912a60a8c15a834305770ac43d842818f760b54168878d05220a9451b87bd0d4a0a0214cc6850f6a1eec3d387af02e21ecc294837311ba1c0465a87bd1c4a2ba2140c9e50f6105c63dc87b306e61e341b983a311ba316c3d882bb07461ed41b987b30f5e0cdc10387a70a52237400987ad064e1cdc39d83eb05321edc1408171068e191c1a4857d1b1a156c1c9839513ae113425c850f06290c9e00987ad11ba081c3d385291162316c6ff88b305221edc3d882b50f7a0a941a38647069223fc688853d120e0e4439283270f5a1ef4209853d06fe144c549840906ce0cca193cb8b098a0c9c19f43eb8f5a1e9c29487b10a7a304c227851e87470dcc3d9878d07ae1ed43d7837311ba1ecc15d83a309aa0fac3de87a70f5223043d689351b150fae3d987b50f4e1ebc1b982bb18260f5c1aec7a9069a1ea446e87bb0f4e13543de82b10fd208d4151868510560d744e6885918850e8e73d87af0f66004c1b983d705620a8c15d838b91ba1fa41f586850f5a1ed43d385290f520d341c586e9074609ac5448b8887d71ecc60a433b8f521e9c71d87ae85771ecc1b988dd0f1a0f5c62d83ea82770d3409d42778f4e14a43da89470f560aec19d827687d70f5c3d983730f1a23743dd83eb07df1a143318a4287d71ed43d783730f660f5c1f583b18f4e1eec42588dd182632d472387bd0f5a0abc71280b50f521ed42cb87bb0e021e9c3d787b3069a195c1d883c3061a376a1f5c7bb10961e3446e801307c3343c3d683dd8d0a391a1ebc7af0f621e9c1dfce3b0f510ed63d880130e9a0ed2184c7b50f4e1eac17d85290c8e0d24252830886ef1edc3128376876b004c62082b5055a1ef43d6871d1a390ec63dd87b513d212f42b185b487471ed43dd8701196e28e21c8c8db18810e3e3d587a70f6a261415d84430d0235421c5c7a70ba620dc0898a8486c70a9452443378f4e22c43db83370f5e1ed41a48308862b0d8c18a43098f6a1eac17d82bb0e120c2425c438386b216246974377995a183a193c32706cd0dce3d487a70f5e0dbe3d9836d8952368a1aec7bb0f4e08d4158882b0ea627521abc589172d0cee624833b15c10d564b38dc886a306f461d43438f7a1ae461b433f8f621ef429e84130e4a1a9a194c4430e0e1e244b0405b8e12016a191c93b12a23982190c78d08aa145a18ec45702f10c263da859d10f90c1652a81a8860708e440782368597273c16587ac85e724ec73287a685c7165c2d242d795ca294c627846908061cb45ed8b6a85971eac4de890d1bd10b163008b26854f0c7c1ce429d95ca14e43c242978f5a0c843d4428d83de26ec4718bae843f227c5ef40d586ba035209dc657027500fe5de825b043e00fa129c0210f6508a662b8bcd0451093e47381d0849b2f344c6424997362ac2120cb3b178632e2114c19d178a18844c6819a839b2e840e6420f95ca26946908aa683df2e944dc41cd974a2eda0e5cb4116a9072659f89ac835f2cfc5aa41a99b5e1fe20cecbef138d066e5f789f682fb220c45089b480770a1c01d40d58d8203520bcc84b0ba905c64108e7682c72a443d941579b861eca0a2c5b30f69049e21787b682433a743df406b80d61eaa08ac17305e504460b187ae809714943d940258586302a011cd7d0f55) (ReplayFast.packedGroup 6 0x1edc00982cd067e1e24025835915ae00e41f6858300461ee413b813d0f621d1c1a3871b0afe195c4498c5b025207d4028898b07860f041e38113074e07a401486bd0c460e4427b837710c21dac2e880b70db2036425087aa81a328743d880d10f5502e63d387b30f6e02e43db802304ee1ecc00987a906b21f8c0d4856d00a10a9e3d387b300261edc3dd80b9054d032e5cd80a501950a9e3db87bb0ec200e43d4835911aa1e9c1bd8583068e14a43f184b914ba06a4119c55f0c962aa46b681130ff60e7411982e7061e20c42df8d64853f19dc31442778f66004c3db87a70f520dec01c871b05020a7c3d387a906f600e460c83590cae14a41a3871b0afe09dc14088d50b0617d43f1858907da368c66f804b0f1200dc2e38db10bba10cc2ef84b5195a317c358429f853e361449a429f80721e9c3d4837b050214a43db83470e3615fc32b827706b2160c47683ed08aa368c66f804b0f1200dc2e38db10bba10c42ef8caa853b1e9c68380b909710a063d484490f3d09de11985c7061e0a9a0d4c7a706f61edc1a3852900721d8414c8c050351094622488ec8453008c3d381dd0451032e4d880ca831309dc00d8188849332e40f88afb0b8212aa114c13d17d1087e0a688a88253082409442118f761d843ad41ff86ae30a41b141f580461ee409e889306fa0142065ca7f16c6032a0f8cae5058906a63d3842d18e105c64c3828e80a301443dc40cb8f762e6c471822880a304f46f640398502014462587b90f521e9c028828106761ef410683a30f660dec3d882af0f5a296c09880cb004607740a387af0f5614cc7208cdf1bce135401b86df0dd2075401c8d8681970a040288c4b0f6639ec3db87bd05020144106833b0f621ea401187a701961e9c3db87b30f56357a065c7bb0f5e0d1c294801302e21eb406587ab042225ac4af8bf11d2d004e3d98013032f0e8c3d641958e46246a07dcbed016e37e2028c05101f6057e22787b281f71ebc3d380510f5230ba06bc14d11522cea041c08301ad019e3d3853305e901463d687af00ce0a043d787a90f4e014446e836e80a324ec6b387a70f520f244a88e631bc20cec5bb81a90f5a274417980510f5e0cdc3d182810f7a1eec100889f173a2d6c50e83b50f622ebc07d87b7163a23dc0af8a050646195c3d9837b0a52291c72889a119be012c2a18037032a1eb419d80810f61065633481ff014a26c44db819d0c42066c1bf8c5716c630ec65c8bc30b8225ac5248db082bf1ebc3d9878d0f521e9c1b640fb85021ef419d87b1055e1ea444b8e7880a31eb402887af00cf004c3d940518f4e1ecc3d7852906e60cec49d87a70f520f244a88a470f5a28741da828102be28141918e510f5e1ecc294837b19be00dc2a1804b0f7200e40ff80510f4e3a6a028c051053a1eaa028c7b30f5e057c01c8ae51276359c3d387a9079225447318de106762ddc5238a530f5a28741da82810f6228141918e51163e198473d87bd055e1ee444b8b9b0046077467d81d50cae2cb44d0852906f6337c01b824916b602d45d783951362065c10f82cf0786276c1dd805100ce01940ca80ef053e07d40f880fb04a10dce3db83471c6107fe3d4865715ca1e9c294837b19762adc4888ad117b624541a6859703fe37cc434419786e626dc488819d146228cc5ed86210a022abc1c1403980460cec3d887b9050233ec3d387ad0a52092407380e50f520dec3de80b507aa065c46e803907ae16aa1b9c37308d20e544d889b7033a18840cd837f18ae2d8c1a88cb91a4222a20afc7b30f4e1ebc29487a906f6057c2a28cde82bf1eac73d87af0f661ee43de833b0f621eb405a8281055e1ea43d389211a7e019414e815f07cb1eac1fd8529171e1d4c61e830882bf1edc0af80b902750f5e014875c87ab2fec3d543b59cc61d621d1c7af02e10e560de80a4870732e40cd835107050e460908c6a851b32e44db8c3b051908a64db8228871f0dcc2018a7f16c61f4c65d8cb916762d7c64289bb033a188405ec19b06fe02f4126438397720dfa0b8c7a90f4e1ecc0b8428d833a2d8c3108c5706fe066a06bcb3b03962d8c62b828d033a18840cd837f049a276c06b8ab0849b2f1c126437f978a09321b9cadb15e506765e6819c86cf2f343ab4363934e07221abc9a713550d0e5788b06867f0e0c3d9403b80761eb219bce6310590c8619087b28667148c3d9411583f60452198c7a3041d0c9e5298e49041d0c266848e250542263a14ec2c10f66110c46e8c270efe19b467042998f6e1d8463b428188f21eba0c4cae5031109de5728ced1d020a720c4c1890539087e5de8bbf09021b4c6d8413b9a0e24da054c48709161222035c12f03e6311a011c0230f661e9c2b587b48047008c0db87af0f661ed405485970e3604ec3d4402380d60f5c01187f70f6a1e9c3d987bd0f5e14a413b87ab02160c2410f84430f761edc44b833084ef1e9c3d987af07ae1ed43dc810b06121eec3db8e7b1b7509262a28c1319bd008e3d387af0f66008c3df85810f51008e3d387b30f5e1efc3c687ab0046236210fc7b30f5e1e341c741ff8b2e175c38b8aa2836f1ea43d787b300261eb40bcc7a702e314a41bd81638a82337a08cc7b50b2e04620a2cc510e59035e0e28b5e815302a43d787b31a6218fa054c7b30152113c3d387af0a5225c43d440a98f66))) (q (q (ReplayFast.packedGroup 6 0x1eb452387bd175e04dc0a5844f0e46020c3dc8b5b028e1ea44a881790742246c72c805b1666205c5298aa7189e049c56887b317ea291c01089cf12a2016c40b8a53154e1ec43d4817916661eb429e844f08fa16946cf878d0f121e2c04380290f6600843d887ad16021ecc227853d0f56304406887ed06e20b741204029963a35d401441278f762e7444f8127140a298c0c487bb0f7e1ecc01087ad0a7a2c0460787aa83131cb458e8ab707fe03640ff8208824f1ecc3c68b450d022dea068c35b0f66113c29e87ab18221fb416e812681071ecc01087ad089e04dc0a58baf0f7a032c3d888f914361ed45fa8ad1148e1edc58f87b916b6051c3d4895102f238ec72c805b166624f440b81bd14a62a9c6ba8189037a2b443d987b517ea291c01089cf00b6205c5298aa71aea396457287b111f2286c3d685a51b3e1e345808a051736298c4d8872d156e0ffc068818f17b2368404141898f762e7444f89b1136e2814531872d07fe29fc5b18c5706fe0d9c0cf819b034a1962014ca47140a35ec40b8a530f6616943c587890f1a367c3d8835b0e46113c572853d11f2286c3d589bd121a149c3f6870307f636cc2f987cf1c1600a465e890b0cda24442438c9f08be0e3a09bc0cb0f621ed43dc81e30f521eac3d985271bce33f40c440cb81961ecc01087ad026e1c7422787b50f7209443df87a9089209bc6cf8197051b052c67d82b104ef253c3d541978f6600843d680cb026e1ea4224826f1b3e15043da87b903c6228c03d819684df1ecc2a0844f0f2a32a4132c385053d09463d980210f5a113c3c68dcf0f5223bc0b1c38504a104de23c81370f561ecc29380210f5a1ea40b141378f7a1ed43dc81e300f609bc31f8d9f026d09063d587bb0ec2304438189fd121508860528c3b041326c45b189b718ae06741bf82088197032c3da87b300421eb41108265089e090411087b300421eb438e844f0f6a032c13287b9028e078c16081d511ce1ea42a088ef04eb1ba4344829684cb1ee40a381e30f6600843d6807b1146367c16087bf0e8a17f42fd87a9067a113420742218f6600843d6844f0442090411087b300421eb422787b90f6a051c0f182c103aa239c3d4854111de03ee36f86e901f60a5a120c7bf0cb21ea2110c7b90f6a051c0f1807b11461ee416084788413066c0cfc6211b3e1d22065c7b50196067c0eccd9f0d11067e3d980210f5a1ed43d4844f0e4e066603d83ac8313367c45140cb8f6a1edc0f58b1f15a21ecc0108a47033e06246cf81990f1a1efc3dc8b5b019606243d980210f5a367c0cf87b50f6e07640f0c14b16b21ea20ecc7b3004206be2d5807b0501032e59981bd09fe0ac43d48951175a281401b8e5900b628ac1938067943a298c03380cb188233d40728cfb041235c20ccc1891b3e1edc0cc41a992e61eaa0cfc7b70f6a1ecc3de81891b3e1e3427f41998f6a1ecc01087ad0fb201ec3d48541032f1fb43d541898f6600843d6844f0f6629a45ae41798f5a1c8c3d48787122d05165e989330b71049e1b884b881b32c741ff8ab7163a1edc53f81af04822382068ca7f16c6315c4dd819d0c42066c1bf824d0fc22ac45af8cbd01a1035e3dd83fb10861c3c17c827481a3244406b406794a619a40a282d680b7398c727403f91de1ea201bc7ad089e16a2014c2650799004e3d787a70f6600a43df878d0072004c18e86750ee21ee401187470f6e07741b287bb13de04740cc852904e217bc0cf894a80531e9c1df87b30f4e304c01487ab0f661e9c69888d8805300dc0148c03004500de01c80130afe1c6c06c87b10f7200a401181dd148e2d6c3d987a70f52195c0bc89d1006e00fc3d9801301b21ea401b817913a200e438d87b10f72008c01481dd148e2d6c47186631a4e06a458f87ab137a110c7158329029630d40688049973633d41108048807f1eec5ce8cf50f5626f434284430652016c49a81970b8a2f3c36c803f0f52195c01c8bcf0f5630643d3837b0e3614a45f5806707da1f5c1b48db105fa062201fcb1f024e00fc0684189992205a2068cae51276359c4a887a70f520f247318e5f14a6034401d83310cd22b4455b83950072004c3d98583143a1ec44d88a05064609241a88b6303de0674310819b06fe07340c48354806f1e9c1bd80390e3614a43c0832119be23b401b8d84835300e460c83590539065e3d38da281b31eb43d987a70f52008c01480d906f623bc094cd31180503663d98013007203263d387a906f60a02014c7a7077e1e9c01480b98f52257c3d5403b940a0c12014c0130f6600e43db87a70a521ea41ac88d5005234c401d801300721ecc698835900970ebc3d5403b859a0cfa014c7a900721ecc3db801306b22354153819701721e9c01c87b30a521ea41bd8cdf006e004c1f680d90aee1edc2a282cd067e1e24025835915ae160c01187b904ee04f43d88747068e1c6c4498c5b025207d430f898b078e044c01486bd0a9e00ec35740b981722e740cb802304ee23f41538a471ace25443d387a91cc6397c5298b2d0f661edc00983590072160c3dc813d143a1ec43a388f7068e2c745ad85290fc633c45688aa710e607cc0fa805103c20f0c1e083c7078a07640f48a050d8a0e4440680c914c62eb46568e510aaa0ffc08280a5122226c40a6828c81b31e9c3d985290f520dec66f80370a8a) (ReplayFast.packedGroup 6 0x14fc5ad8a47175e110c0e28549004a004c3d78a050222049c0118ba30a4e0a9c1318a63155e1eb4165813d11860e141c3872d12222b3c67f89a1147a05341a18b1d19720c7401440cb81ca039c3d78aa50045013e0a287bd16b61ee45238201175e26f42f987ab038a013c0a287bd0402090c108404f8f62287415787af140a013c0c481270042008c5d18a290542386c09e8a53163a39245318acf0e5a2a9c1ff82cb1222087c01480cb1b3e08b2121c7ab054e1eba110c01300e3367c56340118f7a004410a807082e3004c563815503e61ef4012856d04862c8c03b826900e305c403888f483eb00945f38877024e325c1ac87ad0a2a3752065c1270f5a113c0658023028a089c15488011952374a065c12701961eb20a2c2f901af1ebc3d9844f0f72008c01087a901ae1ec438e8145029607dc0aa814f0f7607d46cf88cf17a219dc65441458f5e1ecc227802300421ea40098145158e19e433b8d9f195107de3bb87b283a307dc0d4c0230f5d05160098137958e367c48487b281af1ecc22787af024e03462d487a881971ecc22788ef070e0e1401080250f760aa43b088f31a0632a2011c7a90f66008c09387ad0a82367c0d440a9824e1eb43d9851508922db2014c7bb173a227c11040238f521eac09387ad00461c8c3d9844f197e150418b87b90042165c44188bf06d6093c3f683e900f6218c09b80a8804700842cb87b9024e1eb43d987a90a820c5c01487b700421eac21b8527162611e46fe807b070a008c2d4826f157e1ec432e8a1703a1008e01481270f5a1eac3d9829d0f6e149c21b802101a2214c01184790f52035c3dc8dfd00f62a742a083170f7a0ab412f82a5144220dc0658a8d126609f2068c7ab0f5230243dc81270f5a1eac01187b30f52094403d8a9d07e2093c29384371a5e03441f380a881a300a43db87b90f56035c16281270f5a008c3d987a904a201ec54e802107e2093c2ad829d0a820c5c0688933053e0d3c41b8a888153049c3d680210e521ecc03d80290f6e156c21b8541062e1c8c08b870908fa2b4c0a28aff01d20eac05483a5056a155a162c7b3024e1eb415284c912d61cd412f887484a31ecc09387ad0a821fb2127c1270f5a1ecc2a0833d0fd9035e106820704de1ef2014c7b3024e1eb43d58527060a1ea43d9807b004611e43d581b715ee052c09387ad086e00841c3838510720c5c1278abf0f7a09443dd831d00521ecc09387ad0f5610dc2938d2f00421eec387890b090e0a7439188f30f161e245e980d7058a11fc447431d824e1eb40108723150506de3dc81270f5a0084041c2c102f9009617c80250f56220c1874025804a1eec3db8b210542367c3d580130f66110c1878709063a306c0db87b101061eba18ec0250f761edc6cf82510f790c3e01087ae804b00943d982f90f561ebc29383058f5237f2012c7b3060a1ee43db801303be0be43d5807b004a1c8c6d9866d0cde0cf43d4430585f21ecc3d787ab08861c0c010890b0a4e1474237888085f31eb4173c1270f5d035e3d780d70f550b5e0fd82c70481045e3228116858b161c01042b595760082153cddf18110a7e03d8e34810f021c011429d879e0082138c115004109be309802084d3287c036426793060082131c7b30a4e3522010c021004500e601c87be844339ec11040d581aa1efa014ce7b005105c673d817084bf39ec74441219cf60482129ce4b0f7d094673d8b00845b39ec3524229948a1efa108ce7b051d082673d8cb283ef39ec68041f59cf6029a0e8ce7b18b506de73d8c6e834b22d43df419f93661efa0cbce7b1331062673d887e82f31a043df41758bfa1efa0b6c5fb0f7d054633587be827f1a0c3df40cb8f5a0c5c3918195106e032a09bc8e70dad049e129802281a31ed419a8a8a80731dcc01c80d10f5a094c3d740d58f661e3459240d18f66113c06840cb819611ea068c7af01a2367c5d88773007200843d987a90a2a0e1406a87a9062e1ecc29e87af0eda1dcc01c802101a2367c199876904a60ad42cb87231bf209a413380ca81ab165c73540cb816e2c2c06540d18f5e03543d487b30a7a1db43dc87730072094c01080d10f1a21b43918cd3066614544d983a10ed236dc54481d10f6d03563b980390b2e0082068c77300721ce43d780870f55032e2e58d6308f5021e1298b8d0f5901b63d780238f4e008c01fc7a906f61eca011c7b3036e00fc01c8023050100fe3d389350f5200e4011871b036e36143d3852900261ba4376851680471ecc01187a7182601b401f402380261eb40fb8013010e30fc011406d9b3e01b43d383410f5614cc3d483c103e901b600986eb0196004c37586e30db61e9c3d585331b3e021c01c8023045a118c5388415107e0bf43dc8b65170e1ea4108806c81971edc3d487a70f56032c3d68c2e8197004c0a887b280db0bf40098b8700460774043822d027e06dc01c826d139a1a4c30c82a5023e08a4036816d04c6098412f817f02ea366439a848d0f62151c06a4087836e00e401187a7010e00e40db87bf0e8e1eca043c7b7180633a46cf87b30a520c7413840298f720b0457b8a1709a9008606587b300421ed401487b10f5a113c29e87b9027a078c5638db5158900a606587b10f660084014805a81071ecc010805b806e1ea2014cae50f66032c3d888f914361ed45fa8ad10042)) (q (ReplayFast.packedGroup 6 0x15e423d836b04a50aee3d4807b04a108ee4f0823b13c5097e3e28b43176a227c5e289c104bd08c62cc83790461085e30d8216842327b4108425384a61eca14fc29f0f65094612887b28573129c3d940d785ca035a15acba516850ace159880481eb03d43dd422b84562012122ca311466245412242218442229a159ca0504550a9e33187ba84f309e44384205846e08143cd42798e02115422b8c4904f10a7e1bd8250853b168c149c5a103e909f615282a10c15040e46a88ce820328c45198101020503fe4f3885a81eb03d440880fe84f323cc6634271968e2d240dfc1bf03861f22067c9d1019e273a137c09d013109a64f5821084b309645b5426784422842131c221117507065a38b49038a070212ac95504aa255a0e0c63d0381097e4c68b2e84a70cf4128c541049f213c049424b8f6612c2122c4f90f95090e0898396847f159c30441278cc6049a081c103097508f638085970df5017e169805e8477124c24d84bc845f08bc4ab4237968e06fc5a44231862628320e8c89d03a107f60fe8b36845f24940fe8590845b24940fe88bc845724940fe8a26845324940fe878282f324940bc422183fa234210fc1fd0f2508760fe892880fb07f403e421783fa2802108c1fd13fd08260fe8616840b15443e442038d0a235411b40d78f6a035c18f88650b6d07f64fa802281531efc15880a8805f00bc01c80f68047008c3d941f5895a074e25784b88383070431b8a97097507465938b41135e26c44db89c70ab22c4445788fb131a2f145da8ba516c630aa0dbc2790f7606ce38187aa804712cc3d740198032008c06941a98f7a0ab410b8584810f021c04989b4834b06945a58b60834b22dc5c0419f84e609e43d5844312c104fe25887bf0966129c09f41778b3e05da0cbc5670e0216c20c6c7ab05de2e0a0bbc31102ed06263d587bb14b22e0c22388f2818f23cc063409f95f62be40c68bd48133054c04c809f11d5001611b8005125d060e17782ea83031ee416087d882f71eec2ae82fe82f3162c1af845882ef0de42298a0c82eb192c3ce4171939a1a4a0b6c7ab05de2cf20b2c18103061f220abc55f0d1902be3dd83f90aba1a3202fc7a9097a0c34118405780be015a034c7bd015e092c0344153848e054a02bc0571261054e12287c882a31a341ed8694828b1ea41e08353077104fe4ae82ba82670cb419c83b8824f110c38186fa824314d42b886450e261d7c3cc40bf8c7602fa08cc709110102a605487be822306c440181b2810f021c3d940b7816e1e9420e410f8aa607f2046c08d0f4d04360b287b481ff08ac3dd40f5845e1eea049c5190f65023e1a3834b0f4e024c3ee808e81db0acc4cb40d78f6a0b9418f85ae81ab1edc3d7834509961cf41b0860c81971ec407a80ed00c212ec07f80f90f91031e37888490df102fe31b86330c7a12f424a87ca80d70cbc03540a985420a4a043c51910a901ce3d4854106f60eca036c43b0f6614b42a0837b0f1e1462035c435097901a611e8803047d013e10687bd040e08743dd87610aca1adc347400b8f2e002a026c72f0015000e2a68002800f0c94003404785d2000a004c2c90011010615c8008800b04cc002403d821e002201dc10d001100e60638004805f02fc002402980e60012012c0690009008e0238004804301040024019807a0012009c0050032001a008c7af004600443dd82e70f5a1ecc088830e80231ecc01087b900da00ec73a80130f7a00944758011028a0b9c3d6844f0f52150409782b3062e1c8c6fc803918ea02dc10182050296165c478802900d605dc017402580421ee4036803b1cea051417387ad089e1ea40c28119004a04fc6544011804200ec73a87a900221eba01cc0210f7a0acc3d68039047500ee3d987af00da0b9c3d680d700761edc3d4854103a601ec06a403b8f52051405440398e463002012c2cd058e048431440218f5e1ecc3d88039024e1eb429e802500da1ecc3d8802300421edc09387ad0a7a00ec03680231b3e2b2201dc1d3089e1032012c025028a035402780cb0f51008603680230f661ee40a987b1024e1eb43d4804d00760084563844d1b3e0544654404d809a00e404341518072051409f804e802300440fa40a9802202a20a2c01110ed04fe008813e824300440bc41198022094a088c011034900e6008803881ab004406a40cb8022067a043c01110f1013e008886a809b004466e403b802205d2010c16d00231ee43d7803b0352004409e8221035201b400881270f5a1ea44778198802300443dd806d0f5600843d887af036e0742010c7ab00221eec01d87b3028a1ef40d4802503e61ebc0888127036e149c3d6815702420a7c1528118802300ec3d987b5028a1ef415681a903e604bc01287af024e00843d68d9f10960884391814f02f60554658820902e200440cb84b7046e0e243d8804d016e099c6f1883316e500ee160806d0f5e2b240114021824e00ec010402986061ef2009c0130f7600a40a887ab088608a2014c0290f7a051201dc2e30f5900a601487b9055a30c40d440298f5e004c3dd87ab0886152401282d70a4e09c43b0898f0f5219bc65340138f52004c3d58c090f5d004e3d587af036e00a43d881d1002500a601487ab0f5e008c110808680531ee40a287bd009e032c4de85f30f561ec46668de1140e286c01d8e050f46) (ReplayFast.packedGroup 6 0x33ec0a581e316ae179c2608057023a1ef415787b300520b0c3d7800b016a1ea401086850086195c254805d029633ec09e814716ae050c2f38057023a1ef415787b30052002c05a82c3057e0af40e38a4716b61ea4010804309521a1450287af179a078c02c827b0f56149c15c824b143a2fbc43f827312a20a9414d803d1c8a085c58e82a5095a1ef444f86570d0a04241578ae5013e269445c8007054a12b44758223012e0894018818b021e04343168b1303ea1f8c00182e714ce0242003c76302de04c4395827f0512173c0038acd173a09bc3f183531456283c5298a25189e100c0268b0315da2b643968a3316ea130c57a403d925a27244cb8b79008a002401e80fd012a023c265803102c205741fe83fb00a901763dd866f0cda23cc13f82b9067a32bc189800502de093c17e8ddb0a8a33ac1c68b79008a00e4050809080ab23ac07a4043804233ec5ab81430bce04743d98029038e002c3d487bd1c52018c02a811100ba12a467d87bd016a0abc0318ceb0d0a1ebc15e82bf0586130412789b3070e21fc47982a50f7609ec25381f51af2041c2128003037e2502010c7b309521ecc0a38029058602fc0cf81cf023a1ef4157800b016a09ec0a587fd19f62d5c0a185e7057a1ebc02b81e30dde2584395816f11d6091c01884b110fe08943d58709021a010c010818b1392034a05fc1470f6600a416180be839f1ecc0a38029058604743de8201017f1eec3bf87aa809b2c743db8baf03a1002e3d78029038e051c16187b3023a1ef45ab8cfb0286179c09e814b0f5a1c8c3fe844f10e21bcc3dd80590f521eb42278723098215041288cbf123608a423e89b3070e0dac622804d03b609cc25c806300aa04c415284250006044402e8ad3128209f432d800b017d00a601487aa829328143d7872d1ca223e450e826280531ecc17787af03c6050c2f381470f6604f408e87bd055e33ec4ae868518821eec3bf894911ce052c44c894f0e461eb43818903054a2d5c426830b054a1eec1fd86930a4e1cac26081490f7a02d4157805705a20b3c5bf82390262142c28887a9061a00a42e64149895a1ea40a483130972157c71487b6829314442858303119a12f403283e3068624c208ec14b028e39c43d98b57029204f40a3871b19f6050c2f384c102961eac2218e69039e07ec6f88e6f1cda3114158806300aa029c09887af00ba34c440c86ef0d0a34e4152811d06ae1ebc29381fb039e110c3d480f106260e1c63f8825010e140a1abc7ad04a61ea208ec7af094d01663db811d054201621a9c9bd067d0d3e4de81fc86970cdc5bb434380ba132a15acca105690cfe1ef82690422396a19dce4513b208440fc8e56843b087470c4339864a0cdc59542c5858a285203ec2c500f9085e10b8a12866f085c50a4325842e01f20fec1fd11750c8e0fe8a10863f0c943d3423f847e1eda145c31f0f51079e14581e6847b198c11e431d86461e9a102c31d0f7d04264938205124e266c10b8a15148e042461c40c79892031a19ac4af095a3122199c44f053d0cbe3dd88f30efd042603e8e3e804b3254476871b11aa1bba00cc0970f5a1ec408480b500320094475432d95561ed2195c4ad09710c9e34286751a1d08fe3b0823e82af1eec3b08156845724441158594800f001c2e243258f6a0bdc06b8392864720a41cd427f8e5609fc43843218f7602a43db4197832e1ed20fcc7ad139e24340fc431f878e19541dd431d9206205443f41b1895e23b40d843118f76158c35b861883f3276413441e7857e07e20abc7bb0cce055a0a9c1e702a506c632b888b03a501be36486cf0f95014e029806f03610c3e4f089e3092e12743e5405f859e017a153c347073d017e168805e800f001c2e742858f560bec2304261893e1eaa0b3c26102cd097e1a084bc8463115c11840ef85e2065a020c7d304bd00a619583b7063e12f2012c025005203ba00cc7ad050a02d400c403b804612c435240098076010400487c884e71efc150820105c906de0db85ed0df609cc153404f809e1eaa182c44113f507f60fe87aa858b085c6b34229858a1eca0dac2290369093e12787b286070cac288426f95a216b4567423d8e3608f20c8c7b3027d02662c484b918920cf44fd4097813209bc04b88ea80b31edc0ef805903210bfe3d981f4810b02143de42f980620432102c2050f550bbe3d784b0824b1c6c40c4085824a021210fc4510f6506d610f81b485d72d4456040e181c2034a172c2e50f7d0ba603d8890843f249c4cd89d904d2284410f8aee85cf017402c87f28387070c5a3425f975e097c3de404f809e3532172c2af10fd013e02782438f7e075e3d7824a81db1ec405a80ec809f1ee43d784a70f6212c4011804f0582316a027c7a90f5e12c43dc87bf0f761ebc3b083fb05820b94342820d0432086c02787bd10de1ed40eb87a70e06090a172c7af027d090e1bd87bb0ec20fec34683f70abe090c17781f483af07cc0eb41f9821207e216bc55f109905b60b684b884871e9c2968242824f23b409342d38f7e12c20b2c0f902c90b3625387b083af179c0f181d6840b26f410242b596522e6c53d8b3b15822d545b187a1056908163288269118e08420edc7bf04020ab443f41c39692070c102415383b6054a165c2cf11c10b2601184b112b90b1e3d784ac858b1eb42a08c69062e)))) (q (q (q (ReplayFast.packedGroup 6 0x7d447982d682af0644342877e80d71eac22182050f760fec381806b0e3638ac0ab85a303e901ae3d3824b0f7e05243de806b0045081612587bf0292080e1588c41004503563df80d500d5025650e8ae5166602441318ad914762bb45838b3f12e9023e5d78b3315b233944d4809517361eec5998911147628c45198bdb18a22e8c2808b6b13b6023a04acb9b13622b645768b330c022c1c59f8095056901065cd8b33163e19a459f8b530f422ebc3dd8ae50c0220ec59387d116762e940208bb504063282020c669167e010204acb9b0f76004c5e18c1f01290286050844f0ffa070633b8252812b070404a420380262f0c4e08c1f1b2507f667d80aa802f34841174013802e004c48c402d805a04320cfcad1163e28140cf41ed937a002a016c02d004503563dc81e301ce039467d81d30e2900b601681ed0f56149c2218b8305b6129c12587b10f560fec3818c5b02ae07d2035c7b900d60a3a014c7b903c600a2016c1ed0f5607f416687b70f721e9c06a87b5063200b43ec807711d2092c68741fd8886304416d871b03f738ac149419f943a03f456c819e83f324f43e787a704c608aa0f6c7bd01aa1ed43d387b904960a3c03582cc83a71ee41098215005103560e987bd01aa32d2096c1c71449035654782cd03da159c3b081d30f7a1eac29383fb0c26239462d866501aa04b20f6c2cd0f6e074c3de87ab0a4e0fec6e282b111ca1d4c3d5870f07f60f442ae81f483a71ee415681d303ae31020e9c2ef0f4e0a3c6848685094e1ec40e987b714461eaa0e9c28f143e08543428d09134638a425b84bf0f560fec0bdc17b03e9047e15c811d9826015408f81d304021eec3b0811c83a712c40c3c7b10267008c687411d895e12b429487ab08861c0c1fd8b83031a242c08e89fc823f12c402b87b10046015415787b7112e25746848685054a1ea441387bb0a521eac4c783fb068204cc2654029805235c2035c2150052334202ec4fd07ea132a02acc13059a061c02a81670f7101561698187023e0154323805d068e1ef402b80230f720ac419381d30f520c4c25881f5027e310400a89030002156c13587bb080a0a9453a8c43047e0b541e0806b1189074e29480230c8e1ea44fc8405039f316c0eb418780ae14a40c3811f0f7a008c65a87bb18b612c20b3c2c105a501561698c1300aa05263d882b880ab1edc08f87bd0562059c0e787bb00aa1ee416087a90626209c01184b1095e04fc0fa8753002a277c10c855d15521c6c4f9826b14ea217a05fc221029101563dc81670582073c294811f0f7601543d4823505060c6418b80bf0d81073e0b387b7004623920b3c0570a52061c3db87bd023e32d43dd82a10046059a02ac05514d502fe3dd811f0f7a14a43d582fb0e1e0fec14281ed04c2073c2b186b7062202fc34541cf8a52097c63641bf804612c462e411f895e304c2948057023e061a048ca1d0121047e15c87b1023e1edc3de80230962316c3dd84ad037d071e4de8322837f1eac38183fb02ae04720ddce4506961eac4de832301e9047e257811f0571067e1ff819e823f304c16980570a52047c0c3c0870951047e3d8802305621ef438d87b90f6a077433d811f05421ec40b3c2950961047e0c384b1027e1eec3a987b50a521eac221884d1706253c08f82fd028e059a0c3c8ed0959022e0fa818680af008c25384b10f62022c02b87b90f7e02de10682c10d49015e04584a709621efc3d885070a16008c3de80570f720b0462d823d0f75015e3de808b09621efc25387b10a1212b401184770a521ed40dd83470562081415287b905821fa462d80150d0a08643dd87a90a8614ec1d4830d062607d42bd855f1552015c1cc83970c82192c456883d06020c1c38d8421016e1aaa0ddc4b10f7e129c04587b100461edc47287bb0f7a142c25784ad02221eaa0cfc143149505d659987bd0f76238c5028b9b163e052413181ba82bb2894069408b8962129c3d885090a1612bc011819f0f520ea40ae81750f6e0d1c045415d8a1612c43df8023094e067c3d487b1016a0ac45238bef0a0e12bc256895108ee27441a988ed02ba0c4c3dd8b9d113e09cc5ad81bf0b860a1c09782030ddd06fe57281a59c8a0ce41a58a5315a22a9c58e88b9140a2f3450e87ab137a31e407e8ad91b4e050c02688d5075d067e3de85070a1612bc25688ed0e361bbc46a818786261ea20bac27302ba1eea0a0c077028105b6537817482071c6c081416197362fbc50e8ad108062cfc5a98b63174a388c5608a0501fa2d3c56c8b3b02862c9a0aec7ab0e060fec3bf8c270cda047207eca1d01fa1ec20a1cad1028628ec55a826282872b443da8aed14762c0c6ce8262824f0c4c0e9409184ce024208ec7ab141205b2088c71b024d043612587be81fb281453180d2812b26dc04a40f5943a28943d88d2d0efa006c502826281a7052473940cd8e2e1bfc37940bf8d0a3662050c71b17a1017617082df00b9025e0fe891115a21ed46508d9d041102565dd8d90812328940a4408f975e2b740268b3f037a3792020c9590081018e0c3816880832d545a781a50fa2010202ec529054d0166488801b0565015e3dc814703c61ee41608d7080ab033410f87ac808b01dc57b4043801607e44df403d939e0cea010c14b027a0cb2005c50504d208443fa40078f66113c12840038286) (ReplayFast.packedGroup 6 0x110c293871d094e1ec43d4831b0a82237404384ad04a60dd2018c7bd094e0aaa017c0090f56001412587bf0f4e00c43de82b9025e0ab43d88081123e1eec34283fb0e061ee40f987a9035a0ccc011854106f601b4032878b0f120a8c08e8073077a0c2c3498655078a01bc08940098f56110c002824b0f7e00243de812f005e129c09c402f84961efc00487bd055a0014097828701660ae40604009948e27443d58443000a092c3df8bcd02920ac401884a70f7207cc004824b0f7e00143d584430e12014c22540098f6a2b443448109075a23744a8807b0046391412780090a8a0d4c1a58a53154e007c3df87b512a239141a9834b14a61ee41d6807700f21a2415e88dd027a078c56881e716b628741588bef0f762e740c2802f041626f412d80b1140a02a443f8c7901ee1edc58e829b01fa22e456c83ff00ba05a4044807f127a258c1a78059127e202c0e882b7175901760b2817e80a70cd42f6403182921eac293800504961efc3d387b903e61ea41bd803111ba014c12583d280a71ed409e8c0303aa1edc0f282f500a61c0c3318761114a0232029c7bb011900c60a487ab003e1eac3d3824b0f7e1ea41bd80230f76023c62d402f8f7205041d6400980c2014c078400584961efc00487b50b2e1eac2218709000a17b446e871b198e1a1409f40058f5600243da87090b2e052412587bf005e23744c28685000a0bec3d4895f00460bfc336887d0641001600487b50f56092c3df802f11ba220c4e8807d02920ac44c286850f7a02d4384859708860a2400281190e4203345d78acf148e2fbc5e68b330f4e24f46b381ed066e1fe458c87a91626008c25784a70c060d2c3dd8b9d14a625443dc889f00d209ec05482bf057a026c3db8b1d031e048407e8b5b0386038a017c02f00121ed412587bd0f7e1eac08f84a301be1ed417d87090b2e21f40fa402f80121ed42cb85db159e1eac2218a4704961efc0a482b115ca2f343d3893d0f522d6c018824b0f5600243da87bd005e1efc3dd84430e12306c09f4031940a254401889d10e46253c01140318f7a1edc5808b9b037a2ccc58f8d67064a085c3fc8b19134a22e44d489b10f762ebc5f781ed1456283c5298c4f08062cfc5a98b63153e2e94581825d15da2ef45df87e115b2095c369881b017d00be3df87b507f61d8458a813e80131eac0a4824b0f7e00243db803111ba00bc01184ad095e04441d787bb00831a14054402f84961efc01888dd00121edc3d581490f7a00bc3d4802312be12bc139832e805f05243de80b504961efc01888dd00121edc0de8b1f0f56110c2938a4705622fbc5e68b330f4e24f40848d670f52008c25684af094e09cc4768a1d0f7625443bf85a504fe1a1433689d1000a05bc19e808b013228140438ad106a6085c515854514a633640178aa71572026c45c89bd135207e40da80408063092c3d58443029200c438d87a900ba257c035808d8f7e080a035c7bb03f5017601887ab088600243db824b0f7e052415887b90e36116c2d587a700f201dc30287bb1c560a72018c023148e1ef4018893b1ace1e9c0a480090f6e092c3df87ab16021eec3d482b912a20d4c1a58a5306720f244af8b5b02ae1c0c1fd8b9b175e06f458f82b115ca2fbc5e68b3305462e3c4268693095a12bc0fa88ed0aba331c5688723154e313c4e888b9031e26a40cf89b1177a120412c81608063092c00487b701aa0522004c7ab04961efc035800900621ea41bd808e8063092c3df806b11ba00241a387ab0886149c523814905621ef405a87b916b60afc15e87a90572257c011837b143a0bfc04385a112a2151402b854319d614ec0668e4516f201941458353195a0ce41a58a53006232b448a816d048900c604a81490f7a02d45d787ab0886149c523824b0f7e0ac45f78bcd1666227c100827b04e6076c502805d163a08145078031173a289404640958f7619b43bf408f91ba110c293808700ae12b425788ed075e060c46a408d8e5a038a018c27101f22e52004c24b0f7e01ac46e87ab0886149c523814905622b945f78bcd0f4e24f40848d6700121eec613877f0d0a198c33687bd094e02d450e8b5b0f52008c19e8253095e07d4045808713a223b418289510a8a33ac438827f15a233640f680c5000a05bc55c834b034200bc4de8a53168e026c0da822d154e313c04740099ace042412587bf00d623743d584430a4e291c0a48ae517de2f3459980090e36046456887b916b60ae450e87a912a2008c25684af02220ebc47688d5173a1a1433b8427024a03340508387015231fc50289d1010e2c7422e85430a7626f44f181ed0f361f3c0fc82670696024456d860101ea345c4d08ce5164e02544d482ec801324f46b387a70212092c3df806b11ba1eac2218527148e05241588bef179a2ccc3de8baf11be02d444f820104f61ee45ad82bf057a078c5028217057228743d48023095a12bc05481db11da2c7414d820512a2028c5ce83531c2e283c5298a25011a01ec06980b50f4e0ac411b82711392032c04e8b7900620022069c0e301a626f40bc408d927a1ef446e802312a20d4c58e8a1d140a2d6c15880b5113e237c5238ae5010e001c2a289d119b2063c55c80fd134219a445c804d0c0226f40fc400980120232102c7bd040209fc113816e80d71eac03582050f761d843d4895f095e)) (q (ReplayFast.packedGroup 6 0x1c243dd84a70f6209cc3de80550bda128c2ce81f480831eb415c87b1008e1eec13987bd12120102023c44f055214a40fa81730702128c2cf827908ea024a021c701095a05dc25780c6803f198c00f40398f6a191c336866f097231240774035927625441a74033842e007200bcae5002e0822016cb5f05d6071412a89588057359c02140278f761d842b387ab109a394c0c4402583361d22010c9bb03de227c5d6401d864a1fe200cc07d0ff100565f78710802707f43da4009870200b2001c10d0f7200243dd80050f52004c00188dd0582009400a87b90026000c46e82c1003a1eaa00ac7b503c604f43d584ad095e1c6c2bf80190cee009a001c00509620b343dc80090f760ac462080e50006004c010800509620b3400487bb1a021ea400a40038f6a000c06e4027895e23b432b87b518fe049c01980630ba10076384801c804b00142578c1911aa1eac00cc4ad075d005606d8c1903e9004e3d587b9059a1ef400487bb04021ea42578b5b004a0b0415e82bf0572009c01a84ad00261ef416680090f761ee43d4802511ba092c50280b505720abc221802312a2391410b82bd057e080413d80270536028c00284af0102149c25688ed006a2c745f78a1d148e0b045e68ae5113e2d6c5ce87090bb6220c08c828913a227c40b781ab034e068c00c835319d603b45bb8339010e041c4e48a53134a01ec1bd8153021e22e449e894b00ba056c3348acf00be0132009c7b503c604245688a050f7a02d4157844311ba008c4a88e45042e00243dd808111da2c741258bef148e2f3429380050cae2b9444f8b9d137a0cfc5bb8a53154e22e4009813103562b4c67589d1010e0e1c0d24013943a1ef405a82af12a20cfc5078a251c8a085c5bb8a5315a22c740408ae5040201d413d889f181a1d8c111822500261ed400a82f90201004e396866915b201345768143160631e404f8013019e032a012c2cd00121eec3de8201007500860048005004200ac3d487bb0f721edc3da87ab0886129c3d880350f7a09b425684af004a04f413687b50e3623b41d781b70d0a02aa01ac2a10402009a015c0210f6e1ee400487bb00560b343d5871b0886319c6dc8118804f092c013402b8f7a00243dd82010f6e0a8415c824b0f62009e172802280431ee416180090f761edc0ef8005004225240c987ab0e12212c3dc82c300121eec3db8c1b037d00863c682c300ee01e4253816a803f1c7422786f6803b110c029400b83a604aa004c009003a1eac169811b0016030c0048cb5003b0b4c00f88dd00161ef414387ab0e06110c485852705721ec415780b5003a1a14336866f02de02143d4802304a60cf40108086803b0ae43d8800905a6007c46e801d0ec2002c3de82870f56110c608870307f6009a00fc7bd059a02d4169800b0352007c166801d0ec2002c3de828700121eac2218c110e060fec16980279b1e011c0fa855f0d1a1a5c100897e803f1e3416987bd059a0abc00e876100161eac1fd87b90176201c0f187b5162a0b2200ec2b90f621ee416987bd0016007450f891e803b1edc3dc800905a6007446e81df00161eac1fd8527095e007c0f9894a8043151466c8b79007212ec01a80e0803f1eac09e80210f6a3714479401d894e1ec43dc82d3001633fc12580ba801700243d584431822002c38d8e2b008e0a4a005c0090f56007c342877f0f720b0c1fd82d30f7a084c10a800b0ec22c543da84a700521ec2005c00905a6007c3de881304021ee450f87ab0d0a1dfc5ad82c31c862fbc57289bd0be60c9438184431216149c1fd8a71179a1edc58f81df186a2bdc70186f513a21cac16681d3140a1ed456782171b8a176c3fc800b0f9e28ac4cf89a51172018456787b5163e1ef41008b9b04262ebc073898b1c0a00ac5238027003a03ac36080fd01e501860bd8902803f1eac0048e430f72018400f82c3094e061a030c00500120b4c3de82cd055e02d43d587030886304429387b9094e01843bf8c270cda00ec01184af03ea23b416e8819010e27c42a281ab132d0186161803a80131ee40b38ac905a600143d480610f72086410d820d0f7a0024056406189620524099402f956a025a016c44103050016002824a801301540164005800a1efc0048c4b059a1354011400980c200243df802f000a1ee454e8068802b04040c5810480131ef43d587bf005e00143da82cd00c2002430987b70f720054339806980f201dc032c8e9027d01863df80051895017e56c8dfa805f00bc125405d83da063c0e3815c805f1ee400287bf058200bc106813e805f1ef400487bb11c62e6c3dc8005148e0ae401781471276359c3d4895103da0d2c52987bf0f620ac419c8a1d0f4e01545d683c906f60b045f78b5b0a522ccc33187ab07f61c0c21487b7163e30fc0de81dd15ca075450288e7141e22ac51284d115a22a9c62788b9135226c44db805d0a82017c4e8801b0e5a26f41a78ad900b21f1a02fc7bd0f76238c5d68b9b0f6e06f45998b1f1ace0ce41a58a53154e22e44d489b1136e2b946278a1d140a283c512871b000a15042a189d1031e03f41a78175037101763dd866300460b6402f875302e100c63dd876118aa273407f40098f720022017c7a70f720f64004c0050f7e0b04103813e800b1eac002824b0f7e00bc3dc81f30062092c3df80050f56002401787b903e6) (ReplayFast.packedGroup 6 0x1ecc00187ad00621c943da87b7005e113c3dc824b0f7e00cc00f801d036e31d400980a8803f1ecc00187ad0366007a019c031005e1ecc00187ad089e1eec25686630c5212ba018c7b70f6a1ecc3de80311b3e1e3406a40318f7a1edc125803104e6008a018c02f0f66000c3d687bb0b4a0a72017c24b0f7e1ed43db87b300061eb43d98181089e0aea010c7ad0f52150414b4015963a0ffc06c8069002900163d7810d0072005c0108c3f0f6e1ee416080510ada051c0f982e9000a00243d387af068e1ecc2948b8b005e1a1410387a903ca1b6c018402f8f5e1ecc3dc8017058204fa00cc2c5003100b60f682c4804b0d4c162402180de00143d9878d000a1ebc00b82b90dd61ba436d87b10f521ebc3d385290f7200e400b82c1182600243d68725028e150418b802318b60a5c16c88e703aa07740f487b712260f0c01640058f66008400287ae80431ecc3d387af00a5006e58e81f11676072c0108b630035008658e8020802f1ebc3d982d305721ecc3d38c130096005c3d987ab08861e9c698824f00ae1ecc3d384af095a110c02687b31a620024012867705fd009638d829d0ddd005e00b802f180600e200bc02500961ec401787b30f4e12c401987b3004a1ea4258805d13a2002438d87b10f7200e401781dd148e2d6c47186631a4e010458f87ab137a110c7158329029630d400b804880671eec67a820100aa1ea40048c190e3606c4256401795ca24ec6b389510f4e1ea41e483530696294c0218033066219a45688ab7072a002401287b30b0628743d889b1140a00d4124835116c607bc0ce862103360dfc0e6801706a901060048c19095e010202ec00918320a4c5ac404b8f5a1ecc3d387a9007200bc025837b000e04a2025c7b3004a0024064402f85721e9c01780b880672814019402f8f66002425788d5005e12b400487b31a6212bc0254043943a1ec402e87aa805f00bc3d987b109620232017c7b3004a0b1c3db87bb0ec200243d484af11aa1e9c1bd8583068e14a43f184b914ba00bc11940419a0e0b1c25c402f8f4e1edc1a38299065500963d982d30f4e1ecc00287ad089e00946988042804b1ecc00287ad05721ec4158801d0496113c004871d004609da00ec7b30539006e3e9801c802f005c00d802e803b00943dd8b9d003900b63dd86630061008602082d5005900760e68021033a00743a44059861e18e411d4041963a1edc5af82cb005b2b94016401d83360dfc126889f175a2ac2004c2430012312c0048243008e1ef410687b30f620abc3d782c8801300240af87af04861e9c00487a9003a237414f401d8f5e1ecc00484af095a011c12187bd03ae1ec401182af0e4623b413b40098f5a1ebc02087af0f6612cc49d8d670f4e1ea41e4895106a60cdc0238b77003a274417980090f5e01843d1824300e6291c50e806d0f621eec3de824b140a00d472889a111ba227c5ce8b5b175e09cc3db8b1d11ee016400487bb008e1ec404087ac80b32b9433480a5136226dc0ce874903360dfc62b8b631876011c50e87b10f4e1ea41e4895112761eac4de883500b201aa039c023008e00243d887bb039d00263d6800900df1ebc020c0050f65002601181d70f661e9c3d785290f520dec12187bd0f56010422180090a8a021c25684af11e6195c09d814506121eda004c7ab03ae1ebc3d987b90f7a011c3d887ad016a090c15787a90f4e248400483e50f6e12bc163813a80db0d4c096401593622d8c00a4025990a26ec0ce87490179005662b81ef002a0dfc012406b95a232ec4544045808a1ee200acbc5002901a645c81c880c7099c3f3406186a606ea02fca53043a083a004c2c10f66110c46e8c270efe19b409184af03ea093c4768057001100be572802e809b23b4004401795ca0acc7408016805f00bc00b40418f5614cc223818c8073008c3d787b305a601043d9803911ba1ebc3c68c5b059901063da87af00821ecc01c88dd00be1ed43dd87af00820fe401c8685009a0c5202fc2d505a21e3414882a5146e1ef435282cc809b1a143da87bb0f4e1ebc02087b3007223743808cb50f7a389405781f504621ea2020c7b90082013401c87b30f5e081c46e813e809b00e43d9878d009a1ed43d7803911ba1ecc020805f09aa01843de87a70f5223043d680551b1501863d987b50f4e1ebc01c8041182601341ae405f83ae1ebc3d980050072013415882a3071601063d9803911ba1e340268c5b009a1ecc01c878d11ba1eec1f787b50f5e00e43d9804d07621eec425878d11ba00141f040398f661ebc25887a70f6a1ebc3d980410692017c01c80db03e900e63d787b500821e9c02687b3069200e402f8647068e1ef4157820110fe0a9415080610f6a1ebc02087b3069217d417f40618c16156c0fa405f800a014e3d6844f00870a7c3d440398f7200e43de87b500821eec2b387af0ec21ecc3d385290c8e0d1c380831f0cc627541a687a880731e9c3da87af009a1ecc3dd804300821ea41bd84af0071010e02180b6809b1ec4023c7af057100e63da85670ec21e9c32383470e02011c01c868d02a20fcc3fd8c490c2a065c17887e2808301043dc40478f6a1e9c17b80d7063901060eb87af0f6a01043db88b10f6604d2020c0410f65010e00287ad00861ea2020c7af04961edc3d387b50f5e01043db87a70f6a1ebc3d5810b0886))) (q (q (ReplayFast.packedGroup 5 0xc3d68001001605f43918597117e1a140108027095d003e3dc80030f5a0004041400b80161eac4418034801700b43dd87b716420a846cf87ab002e1ecc22180350e12007c60d800f0f62002c3d7401f805a1eec3db8d9f003e1ef201ac0010f5d00b612180470f6200d46cf87af056200b43d987ab0f5e00cc000844307b900d63d987af00531eac221800100520aa40fa40338f5a000c3d74031800608a2017c7ad089e0652016c2c90f65003600687b8804f009c000402b89ea0002014c1150001008e30980018002001200ac1d7002900860eb8cf4803f075c580401d83ae340200dc1d7014d003e0eb8c6e801b0034007815914e9004e009801b0c6a0c3a00dc01300b1000e0018004802718bc318823a8007000c3d940098f5e00163d3803f0f660b4c002801b0012004c140401b8292005c3dc801b041a0b0401d401b8f4e01543d4800900261c6c0028d85002600140048c190525004e3d980170026005c0868c3f0071004e02787b6800300040a4400b8f66000c02d40018f6a00040ec87b300061ed400087ad003d000601787b300061eb4000871d089e1ed43dc800b0f7e1ea422480131b3e0a343d980030f5a00bc00087a90892004c6cf871d089e1ed43dc81e31146075403d88e700420072009c7b30a82113c127825304c9002e3d980030f5a113c3c68dcf0f52001c0b14001821a1ef43d9802f0f6a002c6cf878d00021eaa005c00b0f66000c3d6844f04a21ea2000c2af0f66000c3d6844f0e46004c00085a1005203944a740138f66000c3d6844f0e46008c17f85a3129d002e3de87b50f72078c03d824b0026367c005401384961ecc00189cf0f520dec016802b070e0e1403d87bd175e1eb4017844f0f6a1ee40f1801302122b4452387ab137a243415c80230f9e018c04884ad03ea28745298a3d154e25441208273140a2c740fc83ff029a07fc00d8031027a252c3d980030f5a07cc018401b96b62b443da8b33158a006a018c723062e06c2017c7b305a600c43d980030f5a1c7422787b5005e1ee40a381e30582075447387a90a82001c13a402f8f7200ba018c7b305a600c43d980030f5a113c3dc87b5028e078c16081d511ce1ea42a0800701f500c63dc87b5005f051c0f1807b114600963dc82c10219004e3da801303b21ecc00187ad0f6a007e3d4844f04a20662009c7b50f6e07ac58f8ad10f66000c52380310026367c00f878d0f7e1ee45ad802500261ecc00187ad1b3e00c43da87b703c21ecc00181ae804b2ccc0de80d505621ea44a88bad140a00dc01e80251456017c033401f8026367c3da87b70f661ee43ec807700f22c6c3df80648027) (ReplayFast.packedGroup 3 0x4e00287ae801b005c09b400b8f66113c3d7800301a1001600580250006273c00287b7001607b416280191b3e291c3d987ad00022b940be82e30e46165c2278117137e1eec5ce86f3119e003449e87a9062e1504128802f1bf200c45ad8385070e0dac599810309721ef45d780e907d2385c44f83cb0e522c3c5698aff0756294c198802b04de0e941a28945002a254400981b4801b002c6cf87b30006014a005c7ab00061eb400587230002165c45f86850321002e00287b70f5604340c8820d040e008c3de40058f660b4c3d582b90f62002c002800f001a007c474826b0089007e3d5800f0321002e3d987ab0a4e)) (q (ReplayFast.packedGroup 2 0x52000c0050f661ed400087bd0f5e000c01487ad1b3e212c3918cb10321001616080090f5e2b24002400b802e01c2000c0330f5e1ecc22787b9000a00043d4800b0f621c74006814b03ee05540a787bb0036367c4678bd1038100363d787b3089e001400087a9002e003456386790cee367c1294015803a) (ReplayFast.packedGroup 1 0xc7af021a1ee43d780050026000409e800b0026002400080030f5a1ea40038198800300043dd80090f56011c3d887af001e))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 8, ReplayFast.get4 done.1 0] = [0x80004008000000400000000000000000000008400000410100040000000, 0x80004008000000800000000000000000000008400000410100040000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x80004008000000400000000000000000000008400000410100040000000, 0x80004008000000800000000000000000000008400000410100040000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 8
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004008000000400000000000000000000008400000410100040000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x80004008000000400000000000000000000008400000410100040000000 (by simp)
  refine peel_all [30, 44, 52, 58, 82, 87, 178, 207, 218, 235] 0x80004008000000400000000000000000000008400000410100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80004008000000800000000000000000000008400000410100040000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x80004008000000800000000000000000000008400000410100040000000 (by simp)
  refine peel_all [30, 44, 52, 58, 82, 87, 179, 207, 218, 235] 0x80004008000000800000000000000000000008400000410100040000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 15 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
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
    exact (j4.mp hpred)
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
  · change Q7.OrbitH7.ext p d 41 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 40) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 40 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 89 ≠ false
    have hv : Q7.OrbitH7.ext p d 89 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 24) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ false
    have hv : Q7.OrbitH7.ext p d 117 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 24 ∧ (z i).1 ≠ (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 (by simp only [e0, iff_true, iff_false])
