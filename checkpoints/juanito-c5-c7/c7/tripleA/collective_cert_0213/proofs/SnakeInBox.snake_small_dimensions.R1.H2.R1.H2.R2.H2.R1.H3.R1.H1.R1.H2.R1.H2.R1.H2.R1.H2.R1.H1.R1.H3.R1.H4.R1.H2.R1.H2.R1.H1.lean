import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x13623c4688b) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x12c828)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x120810)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x11fe38270)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xb0d5a2b2)) (leaf 0x13a26c4988b)) (.fork (.fork (leaf 0xba15429815) (leaf 0x1328b4)) (leaf 0x1fa3846e89d))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xdd5b3364)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x13f84e)) (leaf 0x1f23a46c8b9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xf21a42c849)) (.fork (leaf 0x1a62cc4d893) (leaf 0x15787e))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xfc5f125c)) (leaf 0x1ea35469895))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xd4da2246)) (leaf 0x3603c0600b115c2b048030)) (.fork (.fork (leaf 0x108a0f) (leaf 0x12a64d276)) (leaf 0x1e23a468871)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xbbd702de)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x1358ba)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xe7dc838e)) (leaf 0x1ce32463847)) (.fork (.fork (leaf 0x11621441803) (leaf 0x14c69128a)) (leaf 0x4007f8fa1ec3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 0 2 (by decide))⟩,(up h 77 [78, 73, 69] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 12 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 124 [116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 21 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 10 4 (by decide))⟩,(low h 88 [87, 86, 96, 72, 120, 24] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 34 7 (by decide))⟩,(up h 120 [116, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 3 3 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(inc h 44 5 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1a624c29813)) (.fork (leaf 0x13e2444780f) (leaf 0x151872))) (.fork (.fork (leaf 0x10c145) (leaf 0xf75e725a)) (leaf 0x1c234466851))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x122814)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x125e44486)) (leaf 0x1fe3bc6786f)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0x11b806)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x10ce12266)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xe1dbc24e)) (leaf 0x1fe2fc5b8af)) (.fork (.fork (leaf 0x10a17b) (leaf 0x1428d4)) (leaf 0x1fa3ec7a8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fa3745e89d)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x102dfe260)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x10b12b) (leaf 0xd95ab248)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12fe584ae)) (leaf 0x1fe3dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x11e88c)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x118e2a26c)) (leaf 0x1e23a454869))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xeddd43a6)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x18e23c44887) (leaf 0x156ea6290)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 71 [72, 79, 7] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 33 5 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 26 4 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 14 2 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩,⟨⟨(bitC h 60 0 4 (by decide)),(pinD h 41 1 (by decide))⟩,(up h 126 [125, 122, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 5 (by decide)),(inc h 11 6 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [120, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 17 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 67 [68, 71, 99] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x105103) (leaf 0xd212414809)) (.fork (leaf 0x19a24446885) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xca13424845) (leaf 0xf4de23c2)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x121812)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x12363f272)) (leaf 0x1fe3c4778eb)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xb3d60234)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x10a60d264)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xdfdb824c)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x13a66d280)) (leaf 0x1fe3f47d8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1e23bc3886f)) (.fork (leaf 0x13a2644a885) (leaf 0x2b9))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xff5f725e)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x124898)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e220438851) (leaf 0x12ce524a2)) (leaf 0x1fe3e47b8e7)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d01e03806c0900a) (leaf 0xbe57523a)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x114e2226a)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xeb5cf252)) (leaf 0x1d234464849)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x14785e)) (leaf 0x2023f47c8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 2 (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 19 5 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 32 7 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 1 1 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 25 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(cycle h [55, 56, 119, 120] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 22 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 56 [64, 40, 120] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [14, 15, 9, 5, 45, 77] (by decide)),(inc h 4 1 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 28 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0x15229c14827)) (.fork (leaf 0x1a625c4a893) (leaf 0x154878))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xf95eb25a)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xd259d338)) (leaf 0x10d1ab)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x128649276)) (leaf 0x1e23bc748d1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xb9d6c2d6)) (leaf 0x17a2744a88d)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x134838)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xe55c3250)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x1021f43c841) (leaf 0x146685286)) (leaf 0x4007e8fa1e83b06e07c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1c2364688c9)) (leaf 0x111197)) (.fork (.fork (leaf 0xe214424811) (leaf 0x105e04262)) (leaf 0x1be36c6989b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xdb5af35c)) (leaf 0x1ee2e45b8b3)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x13e8cc)) (leaf 0x1f23dc6c8b9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xc4581300)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x11c63126e)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0xf05d93b0)) (leaf 0x1181cb)) (.fork (.fork (leaf 0x19222443885) (leaf 0x15eeb6294)) (leaf 0xf3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 20 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 9 6 (by decide))⟩,(bitC h 20 1 0 (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 34 3 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(prev h 2 6 (by decide))⟩,(up h 78 [74, 70, 94] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 15 2 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 64 [62, 60, 32] (by decide)),(inc h 42 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,(bitC h 10 1 2 (by decide))⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 24 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 12 3 (by decide))⟩,(up h 91 [92, 89, 123] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(prev h 5 6 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 30 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 18 3 (by decide))⟩,(bitC h 36 1 5 (by decide))⟩,⟨⟨(up h 68 [67, 66, 100] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x5a09406805)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xf3de03be)) (leaf 0x1a233c6388f))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xca58d240)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x12163b272)) (leaf 0x3d83c0768ea1c83305606c)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xb2d5e2ba)) (leaf 0x1b62ec4e89b)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x10960b264)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xdedb624c)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x137e6827e)) (leaf 0x4007c8f61e83a05c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1b634c2d853)) (.fork (leaf 0x13225449885) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x10c14b) (leaf 0x12f8ae)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xd5da4246)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x12be5049e)) (leaf 0x1fa3e47a8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0xbd5732e4)) (leaf 0x3403005089e13826048020)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x113e2026a)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xe95cb252)) (leaf 0x1151c7)) (.fork (.fork (leaf 0x3043085109211421841802) (leaf 0x1468dc)) (leaf 0x2023fc7e8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(prev h 19 3 (by decide))⟩,(up h 103 [104, 99, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 7 4 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 32 3 (by decide))⟩,(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 0 6 (by decide))⟩,(up h 77 [78, 93, 109] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(inc h 25 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 13 3 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 5 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 10 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(prev h 35 3 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(prev h 3 6 (by decide))⟩,(low h 80 [79, 78, 76, 72, 96, 16] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 28 4 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 16 3 (by decide))⟩,(bitC h 34 1 4 (by decide))⟩,⟨⟨(low h 65 [67, 69, 73, 81, 97, 1] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x14226410819)) (.fork (leaf 0x14224447889) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xf85e925a)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xd159b244)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x126e4648a)) (leaf 0x114a27)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xb8569236)) (leaf 0x17a2744d88d)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x10de14266)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xe3dc024e)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x143856)) (leaf 0x1fa3d4768bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1fa3b45e8ad)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1318b2)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x12581a)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x130e5a4b2)) (leaf 0x1f23dc7a8d9)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xc357f2fc)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x11a62d26e)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x12b826)) (leaf 0x3943a8670cc1963084504a)) (.fork (.fork (leaf 0x18e25c47887) (leaf 0x15b6af55c)) (leaf 0x64048))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 33 7 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(inc h 2 3 (by decide))⟩,(up h 78 [77, 70, 94] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 26 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 14 6 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 126 [122, 118, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 5 4 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 30 3 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 101 [102, 103, 97, 117, 69, 37] (by decide))⟩,⟨⟨(up h 67 [71, 75, 99] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x12223c0880f)) (.fork (leaf 0x19a2b44e88d) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xf5de43c6)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xcdd94242)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x124e42274)) (leaf 0x1fe3c47786f)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xb55632c4)) (leaf 0x10f19b)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x1338b6)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xe0dba24c)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x102a03) (leaf 0x13e6754e8)) (leaf 0x1fa3ec5d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x19a31446885)) (.fork (leaf 0x1aa2644a885) (leaf 0x63e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x1308b0)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0xd85a9248)) (leaf 0x16e2cc51833)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x12de544a6)) (leaf 0x1f23dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xc057923a)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x116e2626c)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xecdd2254)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x153ea053e)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 19 7 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(inc h 8 4 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 33 3 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 1 4 (by decide))⟩,(bitC h 12 1 1 (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(finish h)⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [91, 81, 25] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 4 5 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 17 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x1021fc2083f)) (.fork (leaf 0x1a626c4b893) (leaf 0x1558fa))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xfadee25c)) (leaf 0x1ea3646a8d3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x123896)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12964b276)) (leaf 0x1e23bc58871)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xbad6e238)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0x10215d) (leaf 0x110e1a268)) (leaf 0x1da394718a5))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xe6dc6250)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x14968b288)) (leaf 0x1fe3dc778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x2023fc7e8fb)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x106e06262)) (leaf 0x1fa3846e8db))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xdc5b1360)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x13466127c)) (leaf 0x1f23d474879)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xc6d8630a)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x11de34466)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xf15db3b4)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0x13222442809) (leaf 0x1626bd296)) (leaf 0x670ae13c24045086))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 21 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 34 5 (by decide))⟩,(up h 120 [119, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 3 1 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 27 5 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(inc h 43 6 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(cycle h [125, 126, 127, 128] (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 24 6 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 12 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 37 6 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(prev h 6 4 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(prev h 31 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 18 5 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(inc h 50 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x9211404805)) (.fork (leaf 0x19623c45883) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xf35df258)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xc958b240)) (leaf 0x1722c4548a7)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x139842)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xb1d5c2b6)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x108e0a264)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x12689c)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x136e6627e)) (leaf 0x4007c8f61d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1aa34c2a853)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x158880))) (.fork (.fork (leaf 0x1961ac2580b) (leaf 0xfcdf23e2)) (leaf 0x1be3646b8d3))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xd55a3246)) (leaf 0x1101b1)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x13c848)) (leaf 0x400788ee1d83a0680b0)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xbc5712e0)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x11361f26a)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x1298a2)) (leaf 0x10d1c7)) (.fork (.fork (leaf 0x12621441803) (leaf 0x14d69328a)) (leaf 0x4007f8fa1ec3b86f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(inc h 19 2 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 7 2 (by decide))⟩,(up h 84 [83, 88, 92] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(prev h 0 4 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 25 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 38 4 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(up h 37 [53, 5, 101] (by decide)),(prev h 21 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 10 5 (by decide))⟩,(bitC h 23 1 1 (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 35 0 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(prev h 3 4 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 28 3 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 34 1 0 (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 44 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x13a2540e815)) (.fork (leaf 0x15e23c4380f) (leaf 0x152874))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xf7de825a)) (leaf 0x1c234464891))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xd0599244)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x126645488)) (leaf 0x3dc3c0778ea1cc3385706e)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xb7567236)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x10d613266)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xe2dbe24e)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xfe1ec3b83f) (leaf 0x14267d284)) (leaf 0x1fa3ec5e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1e23a4588a9)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x103e00260)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xd9dac248)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x1306594b0)) (leaf 0x112a23)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xc257d23c)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x1378be)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xee5d53a8)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x14e23c43883) (leaf 0x157ea8290)) (leaf 0x43))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 71 [67, 87, 7] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 9 2 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(prev h 33 6 (by decide))⟩,(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(inc h 2 1 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 26 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 14 4 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 63 [61, 59, 31] (by decide)),(inc h 41 6 (by decide))⟩,(up h 126 [125, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(prev h 36 5 (by decide))⟩,(conC h 8 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 5 2 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 67 [65, 71, 83] (by decide)),(inc h 47 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x109103) (leaf 0xba1340e80d)) (.fork (leaf 0x19a27446885) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xf55e33c4)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0xccd92242)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x13a8c4)) (leaf 0x1fe3c4778cf)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xb45612c0)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xf216424819) (leaf 0x10ae0e41a)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xe05b924c)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x2f43e83f07c0f61c83503a) (leaf 0x13b66f280)) (leaf 0x1fe3f47d87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x15229444885)) (.fork (leaf 0x1aa2744c895) (leaf 0x2bd))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1005f925e)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0xd7da8248)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x12d6534a4)) (leaf 0x1fe3e47b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x10811b) (leaf 0xbf57723a)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x13683c)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x12a8a4)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x15369f28e)) (leaf 0x2023e4788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 4 (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 19 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 8 2 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(prev h 1 2 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 25 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 53, 29, 125] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 22 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(inc h 11 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 3 (by decide)),(inc h 4 3 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [124, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xe21b41882d)) (.fork (leaf 0x1a625449883) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x12e8ac)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xd2d9e33a)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x128e4a276)) (leaf 0x1e23bc688b1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x11c808)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0x2b83703e0600ba1682a01c) (leaf 0x10fe18268)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xe5dc4386)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1021e438841) (leaf 0x1448d8)) (leaf 0x1fe3ec778df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1c2374688cd)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x106605262)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xdbdb035e)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x133e6027c)) (leaf 0x1f23d4748d9)))) (.fork (.fork (.fork (.fork (leaf 0x820840c811) (leaf 0xc5d84306)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x11d633270)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xf0dda3b2)) (leaf 0x1da344668cb)) (.fork (.fork (leaf 0x15226444885) (leaf 0x14b8e6)) (leaf 0x7f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(prev h 9 7 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(inc h 34 4 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 62, 14, 110] (by decide)),(inc h 27 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 15 3 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 64 [60, 56, 32] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 24 5 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(prev h 12 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 37 5 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 8, 32] (by decide)),(prev h 6 2 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 31 2 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 18 4 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0xb21240c809)) (.fork (leaf 0x19a2744688b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xf45e13c0)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xcb58f240)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x12263d272)) (leaf 0x10f1ed)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x11a804)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x109e0c264)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xdf5b724c)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x140850)) (leaf 0x4007c8f61e83a06c0b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1ce38c33863)) (.fork (leaf 0x13a25449885) (leaf 0x2b5))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xfe5f525e)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xd65a5246)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1e21c436851) (leaf 0x12c6514a0)) (leaf 0x1fa3e47a875)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x11d80a)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xea19431825) (leaf 0x11462126a)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xea5cd252)) (leaf 0x1d2344648c5)) (.fork (.fork (leaf 0x12a22442883) (leaf 0x15069928c)) (leaf 0x2023fc7c8e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(prev h 19 4 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 7 6 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(inc h 32 5 (by decide))⟩,(bitC h 53 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 25 5 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 22 3 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 10 7 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 56 [54, 40, 120] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 28 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [98, 104, 116] (by decide))⟩,⟨⟨(up h 66 [65, 68, 74] (by decide)),(inc h 45 6 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1422741081d)) (.fork (leaf 0x1a22c44888f) (leaf 0x1538f6))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xf8dea25a)) (leaf 0x10e1d1))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xd1d9c336)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1da1c43682d) (leaf 0x13b8c6)) (leaf 0x1e23bc768b1)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xb8d6a2d2)) (leaf 0x17a2844e88d)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10e615266)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x128820)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1021fc38841) (leaf 0x145683286)) (leaf 0x1fa3d45e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x1fe3dc5f8b7)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xe214426849) (leaf 0x105603262)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xdadae24a)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x108175) (leaf 0x13165b4b4)) (leaf 0x1f23dc748d9)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0xc3d802fe)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x11b62f26e)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xefdd8256)) (leaf 0x10d1cb)) (.fork (.fork (leaf 0x3185309611021c41006) (leaf 0x14a8e4)) (leaf 0x70060))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 20 6 (by decide))⟩,(bitC h 39 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 54 [56, 22, 118] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 2 4 (by decide))⟩,(up h 78 [80, 70, 94] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 7 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 64 [63, 56, 32] (by decide)),(inc h 42 5 (by decide))⟩,(up h 126 [122, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 12 2 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(prev h 5 5 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 30 5 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 18 2 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩,⟨⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 47 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x15e23c1780f)) (.fork (leaf 0x10e18d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0x12d8aa)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xced96242)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x125643274)) (leaf 0x1fe3bc7586f)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xb65652c8)) (leaf 0x11419b)) (.fork (.fork (leaf 0x2b03603c0600b21582a048) (leaf 0x10c611266)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x12781e)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x10617b) (leaf 0x13f6774ec)) (leaf 0x110a1f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1722dc4c897)) (leaf 0x1aa2744a885)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x101dfc260)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0xd8daa248)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x13d8ca)) (leaf 0x1f23dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xc157b2f4)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x117e2826c)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xed5d3254)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x3105209411822042882) (leaf 0x1546a1540)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 8 6 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 1 6 (by decide))⟩,(bitC h 12 1 3 (by decide))⟩,⟨⟨(low h 44 [43, 42, 48, 36, 60, 108] (by decide)),(inc h 26 3 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(bitC h 60 0 2 (by decide)),(prev h 40 7 (by decide))⟩,(conC h 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,(up h 74 [78, 66, 106] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 23 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(inc h 11 5 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 4 7 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x19231c24847)) (.fork (leaf 0x1a62cc4b893) (leaf 0x15687c))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xfb5ef25c)) (leaf 0x1ea354698c5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xd45a1246)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x129e4c276)) (leaf 0x1e23b468871)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xbb56f2dc)) (leaf 0x1be27c4d88f)) (.fork (.fork (leaf 0x10915d) (leaf 0x111e1c268)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xe75c738c)) (leaf 0x1aa31442845)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x14585a)) (leaf 0x4007f8f61dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x119882)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x107607262)) (leaf 0x1fa3846e8d5))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xdcdb2362)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf21dc3a859) (leaf 0x134e6227c)) (leaf 0x1f23d46c879)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xc7d8830e)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x11ee36270)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0xf1ddc3b6)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x15222442809) (leaf 0x14c8e8)) (leaf 0x790da1ac35061092))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 21 4 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 10 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(inc h 34 6 (by decide))⟩,(up h 120 [118, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 3 2 (by decide))⟩,(up h 79 [77, 71, 111] (by decide))⟩,⟨⟨(bitC h 45 0 4 (by decide)),(inc h 27 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 15 6 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 44 0 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(pinD h 0 1 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 24 7 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 60 [59, 58, 44] (by decide)),(inc h 37 7 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 6 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 18 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(pinD h 51 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x10a20c02803)) (.fork (leaf 0x13623c45883) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1021041f821) (leaf 0x12c8a8)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x120890)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x11fe3846e)) (leaf 0x1fa3b47286d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xb155b2b4)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0xea15429845) (leaf 0x108609264)) (leaf 0x1fa3846e85d))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0x12681c)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x13f8ce)) (leaf 0x4007c8f41d03605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x19a32c2684b)) (.fork (leaf 0x1a62cc49883) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xfcdf225c)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xd4da2342)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x12a64d498)) (leaf 0x1e234458871)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xbc571238)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x112e1e26a)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x129822)) (leaf 0x38c3986b0ce18e30843046)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x14ce9228a)) (leaf 0x4007f8fa1ec3b85f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 31 7 (by decide))⟩,(up h 118 [114, 126, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 0 3 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 25 2 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 21 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(prev h 10 4 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(prev h 34 7 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 3 4 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 28 2 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(inc h 44 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1322540c815)) (.fork (leaf 0x15e2444780f) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xf75e73cc)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x122894)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x126645274)) (leaf 0x1fe3bc5786f)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x11b886)) (leaf 0x17a2844e89b)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x10ce12422)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xe25bd24e)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0x1fe2043f87b) (leaf 0x141e7c284)) (leaf 0x1fa3ec768bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1722dc548a7)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1035ff260)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xd95ab354)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x13065927a)) (leaf 0x1fe3dc5b877)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xc1d7c23c)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x13783e)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0xee5d5254)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x12e23c43883) (leaf 0x1576a7290)) (leaf 0x60040))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(prev h 20 3 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 78 [77, 80, 94] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(prev h 26 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 14 3 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 63 [64, 61, 127] (by decide)),(inc h 41 5 (by decide))⟩,(up h 126 [125, 118, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 11 6 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 5 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 67 [65, 71, 75] (by decide)),(inc h 47 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x11e22c0780b)) (.fork (leaf 0x15a27446885) (leaf 0x14f86e))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xf55e3258)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x121892)) (leaf 0x1d22e4588a9)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13a844)) (leaf 0x1fe3c4778e7)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xb4561234)) (leaf 0x1b62ec4d88b)) (.fork (.fork (leaf 0xb215424819) (leaf 0x10ae0e264)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xdfdb836e)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x2f43e83f07c0f61c82d03a) (leaf 0x13ae6e280)) (leaf 0x1fe3f47d8bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x13225444885)) (.fork (leaf 0x16a2744c895) (leaf 0x2bb))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xffdf825e)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xd75a7248)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x12d653278)) (leaf 0x1fe3e47b8d7)))) (.fork (.fork (.fork (.fork (leaf 0x10111b) (leaf 0xbed7623a)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x11562326a)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x12a824)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x1478de)) (leaf 0x2023f4788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 84 [88, 92, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(inc h 1 2 (by decide))⟩,(up h 77 [69, 93, 109] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 25 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 45, 29, 125] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 22 6 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 11 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 0 (by decide)),(inc h 4 2 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [126, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xe21a418829)) (.fork (leaf 0x1a626c4a893) (leaf 0x1548f8))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xf95eb3d4)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xd2d9e244)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x128649490)) (leaf 0x1e23bc74871)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xba56d2d8)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x10f617268)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xe5dc4250)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x1021f438841) (leaf 0x144858)) (leaf 0x1fe3ec7b8df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1f23a46c8c9)) (leaf 0x115197)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x105e04406)) (leaf 0x1b634c6589b))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xdbdb024a)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x13365f27c)) (leaf 0x1f23dc6c879)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xc4d82302)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x1388c0)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0xf0dda256)) (leaf 0x1a2334658c5)) (.fork (.fork (leaf 0x15224444885) (leaf 0x14b866)) (leaf 0x7c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 20 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(inc h 9 7 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(prev h 34 3 (by decide))⟩,(up h 120 [119, 116, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(prev h 2 7 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 27 2 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 64 [62, 56, 32] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,(bitC h 10 1 4 (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(prev h 24 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 5 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 18 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨⟨(up h 68 [66, 72, 84] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x11e21c07807)) (.fork (leaf 0x13a23445885) (leaf 0x14e86c))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xf45e1258)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xcad8e240)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x121e3c272)) (leaf 0x10e1ed)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xb355f2bc)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x10960b414)) (leaf 0x1fa3744e85d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xdedb636a)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x13866927e)) (leaf 0x4007c8f61e83a06c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ca38c32863)) (.fork (leaf 0x16a2644a893) (leaf 0x2b3))) (.fork (.fork (leaf 0xda14426845) (leaf 0xfddf425e)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xd5da4346)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1e22043886d) (leaf 0x12c651278)) (leaf 0x1fa3e47a8b5)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0xbdd742e6)) (leaf 0x1101a1)) (.fork (.fork (leaf 0xea19431845) (leaf 0x113e2043e)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xe9dcc252)) (leaf 0x1b2324638c5)) (.fork (.fork (leaf 0x10f183) (leaf 0x14fe9828c)) (leaf 0x2023fc7c8f1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(inc h 19 4 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 7 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(inc h 32 4 (by decide))⟩,(bitC h 53 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(prev h 0 7 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(prev h 25 4 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(prev h 13 3 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 38 7 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 22 2 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(prev h 10 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 56 [54, 64, 120] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(prev h 3 7 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 28 4 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [99, 98, 108] (by decide))⟩,⟨⟨(bitC h 0 1 1 (by decide)),(inc h 45 5 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1622844888f) (leaf 0x153876))) (.fork (.fork (leaf 0xce12423807) (leaf 0xf85e93d0)) (leaf 0x3a03c0688ce19832048050))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xd1d9c244)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x13b846)) (leaf 0x1161ef)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xb85692d0)) (leaf 0x17a2844e895)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x10de14426)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xe45c124e)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1021fc3c841) (leaf 0x1438d6)) (leaf 0x1fa3d46e8bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x1f23dc5c8b7)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x104e02262)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x12589a)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x13165b27a)) (leaf 0x1f23dc7a8b9)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xc3d8023c)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x11ae2e26e)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x12b8a6)) (leaf 0x3943a86d0ce19832c6108a)) (.fork (.fork (leaf 0x18e29c47887) (leaf 0x14a864)) (leaf 0x6604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 20 5 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(pinD h 34 0 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(prev h 2 3 (by decide))⟩,(up h 78 [80, 74, 94] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 26 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 14 7 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 126 [122, 110, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 5 5 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 30 4 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨⟨(up h 67 [71, 83, 99] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x13e23c0f80f)) (.fork (leaf 0x3183305609c1202344500c) (leaf 0x1508f0))) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x12d82a)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xce595242)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x124e42482)) (leaf 0x1fe3bc758cf)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xb5d642c6)) (leaf 0x11219b)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x10be10266)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0xe0dba372)) (leaf 0x1fa2f45689d)) (.fork (.fork (leaf 0x104a07) (leaf 0x13ee764ea)) (leaf 0x10ea1b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1722d44c895)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1015fb260)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x10612b) (leaf 0xd85a9350)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x13d84a)) (leaf 0x1f23dc6b8b7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xc0d7a2f2)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x11762726c)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xecdd23a2)) (leaf 0x3a06c0d019231862088)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x1546a128e)) (leaf 0x54028))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 70 [69, 72, 78, 86, 102, 6] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 8 5 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 1 5 (by decide))⟩,(bitC h 12 1 2 (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 26 2 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(prev h 40 6 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [74, 76, 90, 92] (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 23 2 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 2 (by decide)),(prev h 11 4 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 4 6 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 17 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 68] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 46 7 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xa213424845)) (.fork (leaf 0x1a625c49883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xfadee3da)) (leaf 0x1ba35469895))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xd3da0246)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x12964b494)) (leaf 0x1e23b474871)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xbb56f238)) (leaf 0x17e27c4d88f)) (.fork (.fork (leaf 0x10815d) (leaf 0x11161b268)) (leaf 0x1ca38c628a5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe75c7250)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x149e8c288)) (leaf 0x1fe3bc6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x119802)) (leaf 0x1b22e44c819)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x106e0640a)) (leaf 0x1c23746d89d))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xdcdb224a)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x106a0b) (leaf 0x1346614c0)) (leaf 0x1f23d46c8b9)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xc758730c)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xd219424829) (leaf 0x11e635270)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0xf1ddc256)) (leaf 0x1da3446688d)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x14c868)) (leaf 0x3905a0ac15021012))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 21 3 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 10 2 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(prev h 34 5 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 3 2 (by decide))⟩,(up h 79 [77, 71, 95] (by decide))⟩,⟨⟨(bitC h 45 0 3 (by decide)),(inc h 27 6 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 76 [92, 108, 12] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 24 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 12 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(prev h 37 6 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 6 5 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(pinD h 51 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x11221404805)) (.fork (leaf 0x19626c4788b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xf3de0258)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xc9d8c240)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0x1d21c434829) (leaf 0x120e3a272)) (leaf 0x1fa3b46686d)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xb255d2b8)) (leaf 0x1b62744d88b)) (.fork (.fork (leaf 0xb215c29847) (leaf 0x108e0a412)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xde5b524c)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x13766727e)) (leaf 0x4007c8f61e83605c078))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1ae34c2b853)) (.fork (leaf 0x13a2644a893) (leaf 0x158900))) (.fork (.fork (leaf 0x2943283505a09c12c2100a) (leaf 0x12f82e)) (leaf 0x1ee3646b8d3))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xd55a3344)) (leaf 0x1161b1)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x13c8c8)) (leaf 0x1fa3e47a8e5)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xbcd722e2)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0xd219431825) (leaf 0x11361f43c)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xe8dca252)) (leaf 0x1101c7)) (.fork (.fork (leaf 0x14621441803) (leaf 0x14685c)) (leaf 0x2023fc7e8f9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 19 3 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(inc h 7 3 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 52 [56, 20, 116] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(prev h 0 5 (by decide))⟩,(up h 77 [78, 69, 109] (by decide))⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 25 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 13 2 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 38 5 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(low h 37 [39, 33, 45, 53, 5, 101] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 10 5 (by decide))⟩,(bitC h 23 1 4 (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 3 5 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 28 3 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 16 2 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x13225c0c817)) (.fork (leaf 0x1a22444788d) (leaf 0x1528f4))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xf7de83ce)) (leaf 0x1c234464851))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xd0d9a244)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x126e46274)) (leaf 0x10d1ef)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c815) (leaf 0xb7d68236)) (leaf 0x17a2744d895)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x10d613424)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xe35bf24e)) (leaf 0x37c3005f8ba16c2b84f03e)) (.fork (.fork (leaf 0x1fe1fc3783f) (leaf 0x142e7e284)) (leaf 0x2023f4768bd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1f23a45c8a9)) (leaf 0x16e25c49887)) (.fork (.fork (leaf 0xe214427849) (leaf 0x131832)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xd9dac356)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x130e5a27a)) (leaf 0x1f23dc7a8e9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xc2d7e23c)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x119e2c26e)) (leaf 0x1f23a454869))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xeedd63aa)) (leaf 0x3943a86d0ce1963084504a)) (.fork (.fork (leaf 0x18e23c43883) (leaf 0x15aeae55a)) (leaf 0xc3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(prev h 20 4 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 9 3 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 33 7 (by decide))⟩,(bitC h 54 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 44] (by decide)),(inc h 2 2 (by decide))⟩,(up h 78 [77, 74, 94] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 26 5 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 14 5 (by decide))⟩,(low h 95 [96, 93, 91, 87, 79, 31] (by decide))⟩,⟨⟨(up h 63 [55, 31, 127] (by decide)),(inc h 41 7 (by decide))⟩,(up h 126 [128, 118, 94] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩,(up h 75 [73, 67, 91] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(prev h 11 7 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 5 3 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 17 7 (by decide))⟩,(low h 101 [103, 97, 109, 117, 69, 37] (by decide))⟩,⟨⟨(up h 67 [65, 71, 99] (by decide)),(prev h 48 6 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b103) (leaf 0xda1341680d)) (.fork (leaf 0x13a2344280d) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xf5de4258)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xcd593242)) (leaf 0x1d22e454829)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x124641274)) (leaf 0x1fe3c4778af)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xb4d622c2)) (leaf 0x3343684f09c1362484501a)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x133836)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xe05b9370)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0x2f43e83f07c0f61c83505a) (leaf 0x13be704de)) (leaf 0x1fa3ec758bb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x19231444885)) (.fork (leaf 0x16a2644a885) (leaf 0x2bf))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x130830)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xd7da834e)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x12de54278)) (leaf 0x1fe3e47b877)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0xbfd7823a)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x11662526c)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xec5d1254)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x153ea028e)) (leaf 0x42004))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 5 (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 8 3 (by decide))⟩,(up h 84 [92, 116, 20] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 33 2 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 1 3 (by decide))⟩,(low h 77 [78, 79, 73, 69, 109, 13] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(pinD h 26 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(low h 61 [62, 63, 57, 53, 45, 125] (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 11 3 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(inc h 4 4 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 17 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1021c420831)) (.fork (leaf 0x1a62cc4a893) (leaf 0x15587a))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xfa5ed25c)) (leaf 0x1b634c49853))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x123816)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x128e4a492)) (leaf 0x1e23bc68871)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x11c888)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x2b83703e0600ba1682a04c) (leaf 0x110619268)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xe65c5250)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x2022043c841) (leaf 0x148e8a288)) (leaf 0x1fe3ec6f8bf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x2023fc708df)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x106605408)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xdc5b124a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x133e604be)) (leaf 0x1f23d4748b9)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xc6585308)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x11de34270)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xf15db256)) (leaf 0x1da344668c5)) (.fork (.fork (leaf 0x19226444885) (leaf 0x161ebc296)) (leaf 0x2702e03c04005006))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(cycle h [24, 32, 56, 64] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 21 2 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(pinD h 10 0 (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(prev h 34 4 (by decide))⟩,(up h 120 [119, 104, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(low h 46 [45, 48, 42, 38, 62, 110] (by decide)),(inc h 27 4 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 64 [60, 32, 128] (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(cycle h [111, 112, 127, 128] (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 24 5 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 12 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(prev h 37 5 (by decide))⟩,(up h 124 [122, 116, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(prev h 6 3 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 18 5 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨⟨(up h 68 [66, 76, 100] (by decide)),(inc h 50 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x103103) (leaf 0x1322240c809)) (.fork (leaf 0x13a24446885) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xf4de2258)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xcbd90240)) (leaf 0x1722c4548a5)) (.fork (.fork (leaf 0x10c169) (leaf 0x122e3e272)) (leaf 0x1161ed)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x11a884)) (leaf 0x17626c4988b)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x109e0c416)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xdf5b736c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x1408d0)) (leaf 0x1fe3f47d8eb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1d638c35863)) (.fork (leaf 0x16a25449885) (leaf 0x2b7))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xfedf625e)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xd65a5348)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1e220438869) (leaf 0x12ce52278)) (leaf 0x1fa3d45a875)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x11d88a)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x114621440)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xeadce252)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x18a25446885) (leaf 0x150e9a28c)) (leaf 0x2023fc788e1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 1 (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 19 5 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 7 7 (by decide))⟩,(up h 84 [82, 88, 92] (by decide))⟩,⟨⟨(bitC h 51 0 5 (by decide)),(inc h 32 6 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 77 [73, 69, 93] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 25 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(inc h 22 4 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 10 7 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 56 [52, 64, 120] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 28 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 66 [70, 74, 98] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1c628c31823)) (.fork (leaf 0x340580a012223044010) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xf8dea3d2)) (leaf 0x1151d1))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xd259d244)) (leaf 0x3543a85d0ae1582ac4502a)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x127e48276)) (leaf 0x1e23bc76871)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xb956b2d4)) (leaf 0x1ba2f45089d)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10e615428)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x1288a0)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x2022043f871) (leaf 0x145e84286)) (leaf 0x1fa3b45e87d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b10d) (leaf 0x1fa3ec5e8bb)) (leaf 0x32c3584f09812e24843016)) (.fork (.fork (leaf 0xe214426811) (leaf 0x105603404)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xdb5af24a)) (leaf 0x1722dc59897)) (.fork (.fork (leaf 0x10a175) (leaf 0x13e84c)) (leaf 0x1f23dc748b9)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xc458123c)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x11be3026e)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xf05d9256)) (leaf 0x1131cb)) (.fork (.fork (leaf 0x15222443885) (leaf 0x15e6b5294)) (leaf 0x73))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 20 6 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 9 6 (by decide))⟩,(low h 85 [86, 87, 93, 69, 117, 21] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 34 2 (by decide))⟩,(up h 120 [119, 118, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 2 5 (by decide))⟩,(up h 78 [80, 94, 110] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 26 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 64 [63, 56, 128] (by decide)),(inc h 42 6 (by decide))⟩,(up h 126 [118, 94, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 5 (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,(low h 75 [76, 73, 79, 67, 107, 11] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(prev h 24 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩,⟨⟨(bitC h 57 0 4 (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [123, 116, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(inc h 5 6 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 30 6 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x19e23c2780f)) (.fork (leaf 0x10f18d) (leaf 0x173ee05be))) (.fork (.fork (leaf 0x107145) (leaf 0xf6de625a)) (leaf 0x1c234466891))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xcf597242)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x125e44274)) (leaf 0x1fe3bc7386f)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xb6d662ca)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x109159) (leaf 0x10c611420)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x12789e)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0x10817b) (leaf 0x142854)) (leaf 0x1fa3ec7a8dd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1c23745089d)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1025fd260)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0x10a12b) (leaf 0xd8daa352)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12fe5827a)) (leaf 0x1fe3dc738b7)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x11e80c)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x11862926c)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xeddd4254)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x148860)) (leaf 0x5b036))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 20 2 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 8 7 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 1 7 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(bitC h 43 0 4 (by decide)),(prev h 26 3 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(bitC h 60 0 3 (by decide)),(pinD h 41 0 (by decide))⟩,(up h 126 [125, 122, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(cycle h [78, 80, 110, 112] (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 23 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 4 (by decide)),(prev h 11 5 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xe21a428849)) (.fork (leaf 0x1a626c49883) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xfbdf025c)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xd45a1340)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x129e4c496)) (leaf 0x1e23b458871)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xbbd70238)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0x10aa13) (leaf 0x13583a)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xe7dc8250)) (leaf 0x1ca31442845)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x1458da)) (leaf 0x4007f8fa1dc3785f07e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xb0559232)) (leaf 0x1b627c4e89b)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x10760740c)) (leaf 0x1fa3846e8cd))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xdd5b324a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x134e624c2)) (leaf 0x1f23d45c879)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xc8589310)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x11f637270)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0xf25dd3b8)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x1656c3298)) (leaf 0x3906a0cc19021022))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 21 5 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 10 3 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(prev h 34 6 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 3 3 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 28 0 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 15 7 (by decide))⟩,(up h 98 [114, 66, 34] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 0 1 (by decide))⟩,(up h 77 [78, 79, 109] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(prev h 24 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(prev h 37 7 (by decide))⟩,(up h 124 [122, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 6 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(prev h 18 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 51 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x26fc6f089c11352377c4ca897b1bb2239c47c8ddd121224644964de1935e26b441489509bbf26bc4d68983105a26126eecdc71b9631bc6e289af135a25ec4be896912d625744a38dd911ce23e448489191252248449180d9093e1f626ecc96b12d226bc4d688df11c2036c25087d89bab367c6ea89aa9b3f26746cf899e9bab37546e78dd31332266c4c189851bb224ac4a58c6312f6376e4b4882b12d5318e63189609bb326144c18921104a248a6e9cdcf1ba624c26e7cdcf1b8a246a6e7cdcf18de242a6e7cdcb1b9e23ea6eacdc71ba9372e6e38dcb11d1371e6e38dc911a9371e6e38dd71b8622fc46088b5116e229c449888d100e223a6eacdd51b96373c6e98dc518de2604631896112fe25ac4b488e911f6242c48d8931129624ac49689211246246448488f911ce237c47080dd094a1f62631cdd31b8e37246e58dcf18de37146e68c631ba224bc45f894911aa258c474894511f624ac485891a9ba7374c6e2891c9ba7374c637890c9ba7373c6e988fc9b9f372c6e788ec9b97372c6e488d69b97371c6e588c49b8f375c6e388a89baf22846cc88a29ba337444a84dd59baa37146378dd31b9e37246e5896512ce25446e6894918c624bc48e890d11fa23b446b88c31ba322d440788b698c725444908823124537364a88937104e24e26eacdd51b9e374c6e28c6f1b92371c4a6894f126e24e46e688d711da23f4486891d125e24c4490891b121623ec47488d518c622a445f809d1169318e4508c63114537366e58dc71186231445b88a919d6228a6eacdd51b8a31bc6e98dcf1b92372c6e38dc3126624d4490891d121a23f447588ed11be235c46188c5116a22ac00c888d1125373e6e48dcf11b137264668d9b119d37566e28dd5123d37164888da5122537566378dd5121d31be4808d9d120537566e98dd511fd374e6e98dcf11de23c446f88d9119a31bc4674dd59baa374c4794dd59baa371446e4dd59baa37244654dd59baa37344594dd59baa374444f4dd598ae31544454dd39b8a373c46d4dc59b9237144644dc99b9a37244584dcd9ba2373444e4dd198aa314c4444dcf9b8a372c4634dc59b9237144574dc99b9a372444d4dcd98a631444434dcb9b8a371c4564dc59b92371444c4dc998a2313c4424dc79b8a370c44b4dc5989e31344414dc3989a312c4404dc198461fbc6104db59b6a2c426dfcdb5161d36f66da8b0c9b7736d45854db99b6a2c226dbcb071b6b1f945824db38012213c0054db1801221340054daf8012212c0054dad800a21240034dab800a211c0034da9800a21140034da7801220bc0054da5800a20840034da38002207c0014da1800220740014d9f8002206c0014d9d800220640014d9b8002204c0014d998002202c0014d978fe21f9c4004d958fde1f943ff4d938fce1fc43fe4d918fca1fbc3fd4d8f8de2002a6c6c6ef0015362e376800a9b131bac0054d878dd2002a6c2c6c10015360e35f800a9b031aec0054d7f8d72002a6bec6b7001535ee35a800a9af31acc0054d778d62002a6bac00b0d5e00226b9c00b0d5a00226b8c673000d35be33880069adb19bc0034d6b8c9e001a6b4c64d000d359e32580069acb19240034d638c8e001a6b0c645000d357e32080069abb18fc0034d5b8c7a001a6acc63b000d355e31c80069aab001c31b80049aa7001c31a80049aa3001c31980049a9f001c31880049a9b183c0014d4b8c1a000a6a4c60b0005351e30480029a8b181c0014d438a72000a6a0c537000534fe29a80029a7b14cc0014d3b89ba002a69cc4db001534de26c800a9a6b135c0054d3389aa002a698c4d3001534be268800a9a5b133c0054d2b899a002a694c4bd0005349e25d80029a4b12e40014d23896e000a690c443000d347e22080069a3b10fc0034d1b887a001a68cc43b000d345e21c80069a2b10dc0034d13886a001a688c433000d343e21880069a1b10b40014d0b8856000a684c4290005341e21380029a0b000c21280009a07000c21180009a03000c210800099ff101c0014cfd880a000a67dc403000533e6200800299ef0fac0014cf587d2000a679c3e7000533c61f2800299df0f8c0014ced87c2000a675c3df000533a618e800899cf0c6c0044ce586320022671c3170011338618a800899bf0c4c0044cdd8622002266dc2e500113366171800899af0b840044cd585be0022669c2dd0011334616d8008999f0b640044ccd85ae0022665c2d5001133261698008998f0b3c0044cc5859a0022661c2cb001133061648008997f0b1c0044cbd858a002265dc0090586002a65cc0090582002a65bc2ab000932d6154800499670a9c0024cb1854a0012657c2a3000932b6150800499570a2c0024ca985120012653c28700093296142800499470a0c0024ca18502001264fc27f0009327613e8004993709ec0024c99800a09e40034c97800a09dc0034c95800a09d40034c9384c20002648c25f0001323e12e8000991b05e40004c8b82ee0002644c1010011321e07f8008990b03f40044c8381f60022640c0f9001131fe077800098fb03b40004c7b81d6000263cc079000931de03b800498eb01d40024c7380e60012638c053000131be028800098db013c0004c6b809a0002634c04b0001319e024800098cb00a40004c63804e0002630c0250001317e011800098bb00840004c5b803e) (ReplayFast.packedGroup 6 0x3d7e3ef857d10ba15d27aec1a70fb93d6e02f810502d93d663f686151eaf1a443524f558fba01ec7324f538fe6199473f87869ea304a408e8d949e9f1f740c381a69e9b177c2f187f89e9707d43f14f4980ce03827a3c0c91d9e36427a2c7ed0d4a35843504f438212381a707c7e90fae16d46518e0f1bfe3d0610f834106d931b63f5825318da096a79fc123024e1fda79ec7d707b6215c1e94f319e621d8c3ef4f3b8fb201840714f3984a61faa79bc1331b293cd63ca83910fe93cce3c487f29e6339fc1b987f29e5f039c3ec4f2d8f061fca795c1bb0fbd3ca637086db1e4f0e1c3f94f2583ba1f826f8c10b1be13c8e3ed8111022a1f5c790c3f50a313c7e10982529e3b19643288d9299bf05b40ba8c8519be365278dc7f30db21e0a78cc0e10fb13c5e194816c9e2b379c23c8ea1015d3c4e0f881e303e61fd43f087930f853c4611987e89e1f1c4c3888d969e1b06e43ef4f0b8e3a1c7c6cb4f0983d2082a749c4ed1d253c1e311862706a53c163f686a110ee1aa2781c7d7082a16b41e84f0184da0d4a77fc10d09d21f6a77ec17f064e0ecc1a94efb8fb6060c183813c9df31fcc3a587d10f053bde3368ef585321fa26fdc7f30f9a37ea779c7e90b5a0fec37186190ba53bae7758bac9dd33ba45fb4ef19dd62eba777ceeb17613bb67748bf89dd72ea46d58baa9dd32fcc6d88bf49dcf1f6c7008833027d3aee75d8bc09dcb3aec5e14ee39d762f12770c74b0e9a3b7e0d187dc9dbb1f8c1db817f04153b6e0bf820a9db31f6c0bd8e009daf36bc1684ed5866e0cc46ca4ed3837e1f7a768c37b03313b3e24580cd0fc13b3637186e70fd209b411c87e89d9718643504ec9892212546c94ec78fd208dc41f823a9d8b08dc3f44ec385260a3c6c84e0b8fc21f7c2aa8e0a9d8313e409887de9d7f0544190816e9d7b19e433e8d929d772ef46d68bbe9d731f6c1fa84e10a453ade1b38eb58e9e1f72733c5291ccd337666e8ce702e53ace18586e10fb53ac63c387f29d5f1f5c042811100353ab61c186e70f053aae3a486850c853aa63e087f49d4f1f3433287869d3f36bc37c8e9e9d4b33546ca4ea3882a17f2750c03707fa1f5a746c6531d193a7e2dc86bc9d330c246bcc03f02753a1e74381eb03c607a46bc817f1d313a363fa87c70cb63a3274ec70706561faa74dccdf19c60d6a74cc5990fb203cc1024e9781e6081274acd691b25398e3468d929af31fd43e3874b0fbe1d5410182011af20ed43c3878910e61fa43f687f50f8e1d2c3ef87550cce199432d86531cc61f043468d930a9615ec23480b5016200d401f87d70fb6139c73585990fb1398e3ef87910f1e364c2a5857d0af611a4058803f0fb6398c749c4f71b2d35e63fa87c70e961f7c3aa8d790fb61b4c1da87889af31fd43e3874b0fbe1d546bc86d3076a1e22748c4690af53a3e3fa87b10d321f026bcc7f50f8e1d2c3aa83b50f0e1e2443986d51af21fa43f6865b0ca639bc01f8de7027606842b6854b1d1b364c3468e8b8f221f02744c6c90da6365a743c5810fc6078c3ef4e8587b21f5a741c7ed0d1a19ec3534e818c4e1fb273fc75d0eae1f7c1bc87f49cfb18643f54e7b8102068a73cc6a30fd939de08c816c9ceb05cc739c14b1ce305446ca4e6f8cce199432f80af1cdb00fc3f44e6b9bce02042b64e6980ce1faa733c52d029a365c6d88d949ccb06943ee4e638fbe13b42a4857c9cc3188c6fa828d0fd1397e11e87e89cbb1fb43f986650f9a1e1c3a987ed0896116c6ac8d930d1a1a9a72dc7e30306082a72ccc4918b1368e6d18b8a9caf368c5c44e559b462e1a729cda3170936866d08a549ca336845294e4f9b422942726cda1149d392e6d08a4c9c9336845254dd59baa279a6eccdd9139d391e6ec89cc9c8b37644e54e439bb22722720cdd9138d367e6cf89a89c7f367c4d34e3d9b3e269271dcd9f134538e66cf89a09ba7374c4cb4e379ba626526e7cdcf12f138d66e789769b97372c4a14e339b9625026f4cde9124d38c66f489249b8b371448b4e2f9b8a2452637cc6f120d38b663789049b8f371c47b4de39bc62392715cde311c537266e488d29c5337244684dd79bae229a713cdd71149370e6e188949c4b370c4494e23989621fa710c7e70bd5387e3f385e89c3b1f9c2f34e1b8fce170a70cc7e70791385e3f783969c2b1fbc1ca4e138fde0e4a708c7e5048d383e3f2821c9c1b1f9410d4e0b8fde065a704c7e5001935666ac86771b25381e0d487dc9c0b06f43ef4e0383c606f2700c1430fb537fe3f787f30e9a0daa6fec7f30b0e37ee3aa87849bf308243f14df789e213ec6cb4df58fd2187431487eb042608ca6f9c74b0e9a06926f8c17b02d937be048802f017137b619a833b1b2937ae3ee80810349368e5c08da3170536865238da11491318e533819314d1374e6e7897d1ba6318a6f2c09701321f7c6c8846d1b52364a6e7cdcb1b9e37926e9cdcf1ba6252a6e5cde91b9624a26e7cdcb1b9e24b26f4c9211246379e04187d908be021c3eb4de5928e25744af8dcd1281372e6e58dc51231372e6e58c6f1211372e6e38dcb11f1371e6f18dc711cd378e46f88e11bbb01a43ec841700ca1f5a6eacdd91baa27426ecc9c31b4e27126eacdd51ba6373c4df89ad1bc237644b08949129624dc495809b124137666cf8dd51b8e372c6378dcf1b8a)) (q (ReplayFast.packedGroup 6 0x389c71188909f8f3cd47e34dc99fea1fa272ec85b1cb933ee67d8dc89fdf114c7f74fe783d23f9a800c6fd20013c8e0848f229d5736a47554f439e861f72784cf090fc5434e6ee841a9d4f3a9c3f94df58c4637d2868cf950619433e6ee806aa19b06943ee4e0f9986383a865c1e10fc143260ed87e0a18f163c3f050c584ae1faa861c2350fd143061c287f2a17f1ef43fa50bd82821f6a85dc13b0fb542e62bb87dea16f1e143f950b58f161fca859c56d0fb942c62ba87dea15f15fc3ef50ad8afa1f7a855c5790fbd42a635287eca14f1aac3f650a58d4e1fb26cdcd9b0811428e30187eaa14336b433a509f8bfe1faa84ecda709bd426e6d284449bcb023c6f250999b621b0a84bc5d50fd136666cc83eca12b07643f0509387521fd2848c5d90fd1423e6d786bca11b0f4c3eb4d9d9b3a01c2845c20d0fc5422610587e2a10f14843ed508587121fca841c38d0fe5420610287e2a0ff08243f1507d8a361f6a83dc5230fb541e628c87daa0ef14743ed5075896a1f62839c3db0fad41c61eb87d6a0df147c3ed506d81ca1f62835c2550fd541a612d87eaa0cf09643f5506581c61f62831c6a10fd9418600e87d6a0bf006c3eb505d9b3a10ba82dc5d70fd141662e987e89b0b363c6c24e6782ae399a82bc17f064605b282ac18d0aaa1f7a829c7ed0d0237843505051822205b265fc17102da05440a58cbf1b29413e2fe87eaa09b1b5c3658d96a097023404a8d90a09336a4321504783c607c43f087930fe93eb60f185950fc13f9638a87170ff136166c28fe49cff39fc7d650458fb60bfc09d4dd79bae22f2821cdd711753f567ea8a5aa0833f5452e503f9faa297a81ecab1156940ee5588ab6a0732ac4559503795aa2b6281acad515b540ce56a8ad69fa73f4c57450319fa62baa817cfd315cd3f467e88ba29f9f3f3c5e54fcd9f9a2fba7e5cfcb17fd3f267e48c06a05b3f54530502b9faa298a814cab11571409e5588abaa04b2ac455e502395aa2b72810cad515bd407e56a8ae0a03b3f4c576501b9fa62bba80ccfd11749405e7e88ba6a02b3f3c5e650139f9e2f3a808cfcd17e1403e7e58c00a01b3f24604500b9faa2992804cfd315e13f167e28c3a9bb337644f14fc39f8630a27d5cfab185d401e6ec89e49bab37544ff4e698e0239a273fc3711cfe1fca802c7f30cca161c3c350039bba019c02f87eb0fae16b433f85fca0031bfc37d8e6902d93ffe1df83bb0ff13ff601f80410ba53fee3ed80b70362050a7fcc0f70fda21c43408f1d1fc71fb43e48fe29cef139c27187d700be39da6b1c4e70fad35863fa8d611ac61f027fbc38b0fe53fd633187ec9fe71f746f58081035a02d27f8c3850fe53fbe3ee8de708a23f5c0d14fed81123642701ce030fbd3fae0e38f5c9fd3078c1054fe783c607ac3fa87df0eaa1f027f2cd311b2d3f8e34686a49fc3195475e4fdf874a1fd47128f8a9fbb1f6c2c18f209e630e943fa8f311c4a1f027edc4830912364a7ecc4eb1d3d38de0c78e369faf04443eb4e3782063d726e9c3d50fad38960f985a50fbd370e3ef8d971d26155c2be4d9f87ea0fe43ed81091b3d378626282049dfb188430e8efc9d671b6c75987db1b3f05ec09d4f698fb23da407280c71b2137263eb848f19f2364c1eb8d5d07b5378e0c381930fbe16143aa8ddf9d2615f26e8cdd112b137566ea8dd99bb2377c6e58de91b8a31bc6e38de31b92375c45d88b51b3e26ec4d68e33013e24da6efcddf1b9e367c4dd8de112b1377e6cf89bd1c7e26ec6ef89909ba337446e68e3312b537466e88dd7117637246f18dc718de37146f48dcd1279375e6eb8dc31c4621f443d8e25111a200c4474d9f9b3e374c71a896b12d238dc4c1882b13093f5652b8f7314b13f4e7e987e10fc62b940f58ae29fa73f4c3fa8ae50b3e2b8a7e9cae51e962b8a7e8cb9f1b522e827e7cfcf0fd61fb433f8bc89f9f3f3c3ec8bc905622f1a7e7cbc90d162f1a7e6cbeb1b5e2fb27e5cbfd1f2a2fea7e4cc031b6630127e2cc3718723f147e3c7990fc13f1661c8f35186d3f0e6128fc30fe63adc6134fc3984a1d346134fab985630b47d58fad9e621fd27d5cfab1f5a1fca7e0c18703493efe2248d929f7b1f64033808101c13eee09681250fed3ee658985af16293d4617a8f509f6f00cc09d4fb58af61f7a7d9c2070fc53ec66d68d929f5f15340ca87de9f5b30ac1b88c2c9dab041408b8ed49f5730ac73f8c2c9f53077c3f04f9381023e4a7d3c11f02361fda7d2c22b0fed3e8e090812f1b293e860be810902e53e7e0bf832702e53e367c687f49f3b274c08a89d499930d5c66483529f3705d440b81729f3327a427c89ea9f2f13d43fc4f639ec605ca7cac301060a1fcc37287e89f2700fc0574f9187a21f5a7c7c1e903c607ac3fa87df1f1b1d547c24f8b8fea3cc47c24f89846a201472f4eb38dba3acc3f94f879b92378a7bcc7d900be3de27c2c7c30fe93aae2db8eaa9f071f740c38f429f031f740848f5c9eff2c4c2dd8b149edb2cac5968225045e1fda7b8cf711ed93df623084631b253dee0b7883502e93de60458f189eef1f143fa4f758ea63ac27b9c1810fc53dc63f588590c093dbe3fa87bf10da1f127b6c6010fd53dae3df87f49ed31f6403e80bf01c93d9e1ab835319c233246ca4f658c461a827b1c80902e13d8637386db06b5) (q (ReplayFast.packedGroup 6 0x44b6363912ca25f0624703512d8da2365a895c1891eb93efe22c8fbea247448c3f951298c221fe2846c5bb2119449e17382f11b293eee60a8f0b1825447e6ee806700be3e442d687eaa02b365c78790149e371fcc3358f1aa02b1d447c24fcf85f60bbc6ca4fcb982a1c646094dd79dda375c71d8e4513ba3f2c7208a0b1c5a39347248e4713be27dc5088dd91c7e27f4509900f145a39447178fcf1452393c53d8a77202a2a445468a89204a409c814903b1b724084804903718de447a74fc6cd1d3d447e6df8dbd1b762c8c58f8b1d167a2ce459a8b53169e2d2c8058b6916ca447a7d3cfa71f763652892cd831f09448e3a886c7216d44862d687e89c532cfc59d8e2916a62d3c5b38b63223f40cc88ecfd3172a2e4c711903f17c64042652cca51b2132166428d9505d633541ad511b99a6365288cc0390fad445e3ed803f060642ea88ac7e307664202889c59702e1444614b86670fe5443e7838dc784e61fa286ac7eb0cfe18848274e9b9d360c7c0b94fc98fb613ac7ee5031a0622d82771cb19166136de58c8b369dd73bac6db502fa05e36da81dca85207540e654290389fab3f545365015a02a29ca774cee91441406e5038a209c5b281c513501d93b227ba721ce4313e939064ec89f49ba337447204e399c723902818d031203a38b480d8eeb9dd63b967728ee31f9f3f3c80ad0152027404c774cee91ddb3bb4721ce431f9737447e54cfb892633ea6e8cdd11f913fa67f487e29baf375c86a5043a086371a820d0432081372e8218dcaa21b410c86a5031a08640c280ed043203938b68218e2ca037410c80d4eeba0863baa772d0431dc93b8e8218ee29f9f410c7e75015a0864052809d04320253ba68218ee89ddb410c7764e43a086390a7e5d0431f953f268218fc89f0f410c7c3500da08640326e8d0431ba1442e2d585f0a2131a5c2e451078d2e18ba882c69708e5440e39485eea2031d9423850ff8f3a126287ec79d083d43ee3ce870ca1f31e741e550f783fa092287ac1fd061d43ce0fe8220a1e30afc15e50ef857e0a7a876c2bf01ad43ae15f8014a1d30d040ae50e78682011a872c3410025438e1a0806ca1c30dec00850df8736003a86ec79b0e4d436e3cd85eca1b31e6c2e250d78f3614c26e7c39901a5372e6e58dcea1ab372c4b94e339c6625ca820ce3320813e1e7c3896ea01b40344b74dc79b8e25ba820cdc712e937466e38dd09f8b3f1461f4fab98323eaa815cc19205540468088c10a02f405c8204e23a02e2f6a6d1cb6d1b45402e5b6900a9c532dac8054e2b96862d5a637cb4116ad407e5a18b589b6b36d45944db99b722c9a812d025203d3bc6778901e9c5f29fc5494dc594fa2a4a718ca7f152937a653e8a949b4328c46d0500f94663682725ca331c9537566ea8a189c7f375450b4e359c6a38fa6e7cdcf201d392671a900e9f0f3e1c4aa4dc79b8e2552806cdc7201940b66208c429c4f22347134dc1911a37027e6cfcd181d406680c902ca08340645ee503fa0322f5a7e8cfd117a940b67e88bd89b8f371c49e4dcb9b8e372a7c3cdc71f0d3f1661a8fc49f57307c7d5502b983a3eaa808cbe52021405e5cb90169b472dfc6d1500b96fa368a72bcb7b1cad40ce5bc8e569cab2ddc72a4fd396ea3952729cb731ca540c68188b48a03b40745995031a03a2cba716ce2d163540767168b169b6b2c0c6da4db9960236d26dfcaff1b7d36f657e8dbc9b772bec6dd501ba03636e26dbcaf71b7138b67168db6a03738b457c501f95a6407a810cad12041408e5679022a0132b348115035959640d281bcac920693bae7759036a05f2b1481b4e2d9c5a40ba775ce2d158d409655790249de32ab481250279556409a777caa9204d40a655390289d772a94814503b954640ea81ecaa120753b96772903ca0732a7481e4e2d9c5a40e2772ca9f1c5b38b45414ee3950e38b67168a6a9f9f38b45374da194863682725ca451b4139465208e509c9f28fc7274e4d947a393280ad0151c953f5651c8e4a9c5b38b47ea5015947638b67168a1ea027288c716ce2d14093ba65048e2d9c5a27b2776c9f11c5b38b44eb4e439c5a276a723c9b91c8d39164db8e449f973f2c7214e419366390a716ce2d1c813f2e71689b49c7f264c71f500f932238fa71ec98f1c7938ee4c68e3c9f933f2471d4e39931238ea716ce2d1c713f264c58e2d9c5a25b26e8ce2d12e1372e6e58dd09c6738cc6e84e2d9c5a254a806c9571c5b38b449d4f879c5a24fa6ebcdd71f0d410e8218f869cb3311472c4fc3988e3962713c87b1c4d370643e8e269f573eac6e08fc2a02340448064fcd9f9a3f22808d011201d3f367e68fcaa02340447764fcd9f9a3ba2808cbe920213f365f38fcca02f405c8095019a03240527e8cfd11f9d405e80b8ee2a03340647724fd19fa23aea80bd0171775406680c8bb89fa33f445db5017a02e3bba80cd0191de13f467e88eeaa02f2e7480b5019973640627e8cb991fa136de57a8db6a03f407c8045021a042406a811d023203940d681a9030a06f40dc7e9502fa05e2b0c8195039953640e26d0cda120153946728902a9c9f393c8164e4d9c9a40fa725ce4b20813f567ea8a371c9139064d88e409c73261c71c4dc79b8e37a2716ce2d1c61371e6e38dc49c5b38b47174dc79b8e31ba716ce2d11ea38ac45c8e289c4f) (ReplayFast.packedGroup 6 0x3e3283ec6e30d921b4c36d8f950fbe1fd43aa80f301e203d43f6865b20fa46cc2d291c1a3423a328d9c7d90b2a1f843f686530cb61664340817f0fd23bdc3ef87f50eaa46ec8c287b1065a46cc37a8d9718da1f5c01a8085022241447b180b31c0e01540a38193215611a40498e630fee42a47bb833d04d60d62636c7ed0ca6196c3ec86810fbe1fd43aa8415234a3a347318d9309c216842d190a90c3e184c2fb85f51ffe42848c984a707de0f728d9c7e90fbe1fd43aa87eb1e3e09b41ac91b31eee37b419f833d0422456c6369197805e1fda8d9c7f51cc61a4434991b2a30b1fb43ec86810fbe1e3c3c88d971b26155c6e19185215616843db8d191a1e119c85490751bba341c8cb86130fd60ca4757817109c2054c84e507d8fb21a0437187e90da61fd43aa850b0a0613cc27a8e930f1e46743d8832d0dea361c78f8f8d1ede168c8d78e629ac716443f050b38fb21f742a58e6b1e32017c3eb84e7089e42ca8c3d1870fc539ae735807f1ac5421e3ed908710aa41f28dfc1530a5d46f66ee90749d5f1f5c01a821300c63aba8ddc7e1031e052c7d451b98de61bdc74951a78fb61eac3d091a722be46de3f187f30fbe1fd43aa90b70db605fc37187e90d923e543a587dd22fe1d243a387ed20c642948b182730d1e1a443499177236603cc040908b1be616942ad90aca3671f7c3fa87550fae1f648da841523661fac2d083291f1a370c38e8358a36b1f6422687df234a41d42d28d17217146ce3eb844d1bba1054205840f0fd61fe41948f1707de0ee479c8115042a374a8bbc7f50fda429434986910fe61f7c3aa90b70db61b8c3f4906304e61d248b187e302fe3e543a587dd22fe1d1c285850309e613d427691af01e602048458df30b4a156c7c691771f6a3c2c68c8359227646c619487eaa35f1f5c3ec91ab235b102c20787f8a3571f5c3ec844d20ea347483951a9916a375a8d3c7f318623f0c61e915f205a466c7e2513d89da3c3a8c0ce252115466e3fa87690fc61d2c8bf87d70f421eac3d487470e9a1f7c3ed87ed0cbe1fa40bf919b1f1a3aa4746869b22fa468685c8d1b215945f63ee84ed1d263c2c7878db31b1a3dc4194826d06b2459c1798d9502063d746448172a3371f8c3d487ab0f421d2c3ee817f0fda197c5a387e90ca62f7c3fa8ef717661da43ba917f0fae3e746068a810e921d1c3ef87db135e28d457989511c4a16842ce85a321161f8456080f301e203d48c787d91306466c8be91a1234a364c7318fe317a63ddc1398d4b1a1a1cd45c68c1b0a82151c883862b230241d48508de70bc23b843fc811507de41da8c0c7d71efe1f6c3ef8f99140246048c9848d094e42ac67a846b19de0fbc4b48b2d126e37048398e85116e13842fc8fbb16de44f28d2c7d9230a468e2269074a3431fa43ed8ddd082a1fac194826d1e2e05c408a8103022605440a7814720ee365475082e9233f3e94861519b8fb21fd42ce87e10b422f7c3f687db09ea3a4c6d9919d2336364c7318fe31eee09cc39b8d8d0e3a42848c9848d0c3e43243f5814b06520d648b382f31b29466e2b989390fea1f6c2768fbb09ea260c3ec859d0fc2463c56085a30b421f5c6068f99140226bc51a844d2336306c815918d081e0fcc83a88b7090a34744b490c91b8241cc0a781470a023db482e869b04e6187c5e98b8d0fd62dc48c88dd6a33b1fd4348871b1eed46368c687d8a33713b427a87d90fea168c2d08f0f1ede1a6c34887450a7e46368c691990ff145fe3a587dd010a45fa8ccc7d9089a102c83a515f8fc605fc1d68f0921021f8407985950fb1465e2328d170ff2465c8af87eaa317462c3f151978fb2343c23390750ff2377420587d7006a084c75751958fc21f747ae8fa91ce3040c0898e70a2e71fac5b8919122e5464e23f84870ff146168c09184a3232c4c10a8b14a31f28740a98a1aa31b349c24087f8a31705fc8c4c3ad2111461e0bf83ad1f65461668b90aaa3073ccc74686d30d92370a8c0cfdb0fc2064c68f8f25091a364a8bfc1111dc145e668a9178a2fb1d2c3ee87db210e41f477f88551dc245ee04287d69f2f13cc7cb51778fda379c3ef87f30fea1d546fd8eb10da61b243a587490fba45dc7548df31cc6156c8bccd0f1f6935a63ef875b1ad242e28bbc79f0f1e370c8b151759a2e3ed28b9cb1d20662cec5ca8b4f1c462d8c80891719fa62f8c5c9903ea2df084476b4c7b9c063cac62f8c7b0fed45b629685291b2d3bfe77f81150fb945ae6bd8f2ca2d319943f64f899f121fa278fc7eb04da3c7a8b3c2e904da0d628b2c7ed1cc6450a8b1c7ed1cc642928b0c1d31eb9457e3ec840d20ea12042438d92a2bb39f43f4515b8fd209b478851598892116473187eca2af02a476f5155916a010445b4faf94ce3ebc5345153982a37b46095143a2861fb279bc9eb025627a27d2c2231f4932963f490c31e22089c6524e638d1e398a760cec11e6d45466d38f0aa29f02a47034ea582063a948a6ccd11b293a960818ea51c09452e0518f2a9e3f1fac0318f1ea29325ac0628968a28f2cb41168b2aa28b3cac66c8ed2a287429443a8e789e3f3c7c3f551419ed2431a696cd2d1a5642b289fcd2f1d093a5668b8e94a27b375c815513b8fae374c42c9072a27306cc89bc7551f6944d6749907ca2671fa41fb85ad20b144c683681d52199)))) (q (q (ReplayFast.packedGroup 6 0x45ec78c4d718fc6422c0f185950fc13f961f983ef1fc946de3f987db0b0a16248db87e2a3873ffc84e51b781e61f643a687df0fba16543f08fad030e37cc8ca91c5813645128d3c7f30fc6469c0bd91c50fba46dc8458e870b221f828dbc7dd01e616643ec51c58fc6469c0bd91c5211646dc8e181e30fc21fb408487f30b2a16443ec8f7901021f5c7378f191c0e3cb403381ab035a3e543f591cf1de642f2835c7f50fe61d4c6b08eb09f9f1f6404090011e321ec4033867f0fd5470e8d391c5236e1f8c0bd908b210220e43fa81090fe61f7c3aa8eb11e663e5443987e9007e470c85d51b78fc605ec84581090fe63b8404087d9236e078c2ca87e0a36f04243f987e31dc202043ec817b2116420443087f310721fd43ef875502123b8404087d91bce45fc3eb874d0e963d743a48e2502f641f43f690750b2a1e843f08fe7032645d47314e918ab63a428e2d1a70fc603cc3ec91c5236e471e0f185950fc146de3f191b701e61f643f6810902f61fcc84483ad238e445c3f4865f1e5a3e5485d80a50b3216547c187e0a36f03cc3ec81090fe61d343a58f4f0b2a1f828e2c7e301e61f643f68681234e04240bd87f3238a080c8db8fcf222e1fa432f8f2d20c63e5430c91b11e0d3f3e3f191a7238a05ec08491b72385467e74381c31e85470e3ef87f322be1fd43aa8eb123863cca89cc7f51db307a43f051b78fc61f7c07987d90fda1a043f9874d0e961d248bf8ee11eba1f5c6f380a520fa41d42ca87a122be46dc3f08fe70fea3b640f581931cc6345c89c507d9bba105478b87eaa36f1fcc8bf87d70e8e1d2c3a687df0fc603cc3ec87ed0d0216543d487a122be1f847c78fe70fea46dc0f581930eaa197c34d90ad22fa1fa28e2c7df0fc61fb48d3810902f61fcc84491c5075a1fd43aa8eb11e66197c3f4907d222d3afe8dd87e10fd2042475f919f00b2205c0b98151028e3f3c0a28c870fee3e9c6328cc31d89321e3f4826321863c441118cc31ce947163f1817b21121f7c07987d90fda1a0408487f30e9a1d2c3a48ee11eba379c05291c51db242ec6438f9520d635c43f4865f1bf60eb43fa4d71999e1f6417d8fcf19be377483a85950fc2054485990c8a38b04243f987e31dc202940538de722fe1f5c3a4817b21121f7c07987d90fda1a041d687f50eaa47143f5841520ea1ea43d091b70ca6197c3f48303028a20c48d28e631b2642a46b88621213e16ec78851c58fc605ec84480f301e203d43f981091dc2029c05283ad0e9a1f643f686810b2a1e848cf865f236d467e08487e123761fa475f8059102e05cc0a881471f9e05148b78fa71cea098c8cf4ebf82da05d475f832f029e051c8e28d94a3471fb432f8f64a38b1fa47e78fa52186092c76251a78fc6469c8e291a30fba3ce40f185910fc13ce63f1817f2115468e8e291a31e721f640408f1900ce1fac33f87eca2f7019c8e587ea9e73468c34087eca34747143f191a70fb61fcc8d187f51e721f647bc80810fae41b478c8c6900ce016c3f5817f2116411c0f18e2503de07b43f091cb0f6239a437d86f50e0e16443f6917b1f2a1b243718d970fd2369c6f790630c420d648e781ad0122381c3fb811323a30ce41998d94a39f02d440680b6a39b025414780b49bdf3e540f681ef1dee1db46f78f130fee0cf41338358a2f71fb43f087db0fe63cb4799906b1dee196c3a880af016a365c75081ad22f641dc6998d311d933b2486351cb81021d343a58df31fe606b477b80b7101a3bcc3f64f398fc63ce40f185950fc13ce63f1817f2115468e3f191a703e2462a835c7ed0fe6194c85b8d67214947168d387db0fc603cc3ec8e6b238a471c2cc87dca38f1fd43f187ed01e61f6434087f30b3216543f081e3030e46ec7928fa902a2471c7ca86db0dc61fa40bf91c90fae41ac8d18eb11d06429473f8d670eaa3f6c7958da908ba02547a39074a3471f647ca91c90fae41ac3fa87ed0d02196c329876d1fb61e448d1506b882a46c483551a3a3921f5c3fa87ed0fb21a043d8832d20d63f6c7f1868d091a09cc7bb907506b2379c6f681131c0d3f6e3ec8d931fb6468a835cddd082a05b43f5811304da36541ac906b1e72334466a8cb5041e412c0e051c9810a0444703517b9dfe13848bd8e06a38f051c0a781510fea1f8c3f680f501e21fcc7968f331dee197c73f87550fd238147958c7b0136027c70381131b2a3e946678267218547168d387e303e2462a735c7e30fda03cc3ec86810fb61fcc3a6874b1cd647147ca87750dc6418c3f482730fd21f7407987d901ea03c42ca87e11f5a061c7328fa9232a029c052814f028e467a8e2c7f50fe61d2c3a687ed238a42dc6fd8e7f0fba03cc3ec85950fc23eb40c38e6501363caa8e2c7ed0cbe1fa43298ef70fea45fc3eb874b0fba1d243a680f30fb21a0407a80f10b2a1f847d681871cca3ea48ca8de7014a053c0a38fa505d23b1c861827310763f8c3f58fdb082a41d2735c7e303e2462a7edcfdb0fc2364c0c384851e4942ce24684851b25469e3ed87f30fc61f7c8d3915f0fea1d547588f330da61b248e187dd0b3216443ec87e101e642cc3f6865b0ca63af47318d9321521e443d88f771b0e365c2a48e6b20da3c640628067214217d43f551c38fc605fc36486d30fbe1fd43aa907d211616943f68e8d1b861e3c74791b39b0e) (q (ReplayFast.packedGroup 6 0x1f8c3f680670fd619fc040817f01ee422c84088390fea38943f98755223e1d343a38df322f607143f087930aaa1ea47c68ea9215a1a7c34e917d1de5447e3f987f50eaa3ac47998ef71d1a1a7436486d3016a3aa40db8e498f1e370a63ecc1b186230f47e187e302fe422c8408839205a3f14081811322a640ac3ec80811e32058c50d816918163de43eb80670fd63dfc5b7805b20da31f43fa8e2517be1fb47ce87db0fe62bcc3ef8a99208e078c0f6917b1c921b8c88f51cd8fc605fc3ed80f7146a1fcc2c2908b0fbe471c3f1817f21161fcc3ed85850fbe07b40f781f303c6411c84088390fda2a642c487dd10ce2bcc3ec8f7901021f5c78c917b00ce1fac88f8d6b9c0e06b48e780b51dee3bca88fc7ed0fb21f740408f1900ce1fac33f87b1065a302c37a8e691ef21f5c7bf8b6f00b637746188c3d1f8640b47e287f51f3a2f7c60d87db0fe60454081811302c6454c50d902b1c920fec32f86190b5a447c2ed90b51de6429c8388d6b0ea247343468d131b26365c6d48d3b1a724502724c7dd0fb2020478c906d18d226143f087f5150228043ed89ad0fe61fa48e791cd035a06d45338deb13d2392424884951ed236a464b8d92a34f469c8db8cb31f9e47548d485990fb946a62cc87e30fe605ec84587ed0d02468c0bd85952352161463d51d59f9e16648ea51a98fda1a048d44e9596762d3c5b49033172a388c8088be3207e2e4c7e98b6316ca2d745ad8b4b047e2cd46c88b2d04622caa8eacfcf10c247526b7cd6f1d2947563ee87e31f9e1fcc8ea87df0b0a46a28ecc4fd1b2d46a6084817b2346445c3f44c7998fa31e48d451d78b5a413a8eac1e30b2a1f827e7c7e302f61fcc3ec80f32102422c41c87f520621f7c2c087dd021202048368ee11c0e07143f087931f9e1fb28d4cc8b191207e47058ed103f540c63ec80f303c61f842c887d90fba04240408f791e32381c3eb8067035a1fac8e780b5016e1fa477b86d90c3640662d68ffc99671f8c8db817b234e1fcc65987ed0d0240643ef886b0b0a16043ee8109222e1fa432f8e3320c61fac74083291e2e018c02c8fa11bba019c02e915f0fea165481887e12116051c07891a923a70bd41758e74a353445c85e90bb06b2317405287f71dbe32447079068a0631fb434087f30cbe418c85287dd02121654741868f0fc2467c0e18de71eba41d43a690b50b9a173c8248e851a3a364a80cc7e302f64064845918b01e603c407a87f5206216643ee50318b2a15847edc7e1030e3c9408487ed0d023e0c7a791c91bce029c052874d0fae41f483a848d191e36ac7ed865b20923aac2d88ebf0fd540660f185950fc132ce3f1817b0fb203cc84587ed19661f7c2c285810fba042404091171e321fa403387eb0cfe38ca659c7d901e6078c3f08cb30b221f7264bce630ea63aa2659c7ed0fb204240408f1900ce1fac33f8e330ac21fa4703909f835a473a8dbd1a70fe61f8c3ed8a010b1216143ef8a99236e427c0bf87dd0fc61f640798f790fae020478c80670fd63dfc5b7805700b641b44c28f9d150226bc51a8c310fe63f0c5798c3d2102422c41c904703c607bc0f687f5205a1f847e28ccf18361fb45ef867f0f620cb46058e051c661fa48e781b5035a27a45338deb1c0e040c089816322a6286c724902a9c671fb430c865f20c5392655f8dd912d6392472389df13fa284c4fb8a0f145e394453c8a911dde40846df8b231c7e403c6e28ef11b7228a47278a75151a3aec8048dbd163e2cfc80f8097127238cc71d8e4513ba27cc5058a251c9a29c4544903d206e36ec58e8b3b16aa402c04887f7011a25443f48b471eda099c5a78b35171a2da45a5903316ca2e547e98b931966325c64e80cf176602bc06a90171d42439480888b71c122f8c71390192062394c5c84cb3812e24e4048808d0fe625448258dff19660db45e890e51c12389c6f78ef7101a2ed48d44def92a22ecc0578dd71e733a8445b4e058fda1f64040906d092212546608da90cb63da48e68ef299831fb48b286531b25333e3f180f32116411c03387eb0df61ec433f87eca13f46dc3f991a70fb6161443385890fc605fc43087df0fc6471c845909f23161fd42ca8e038fda1f7c8e387dd0fe61f848dd8c7b030e197c7d490b5214a418c0a88e7f0f6618647408f2b1c061ec43f5809b0656381c0898ea51b2a333c1ac509f8fe61f8c84591a30b2a31ee07a80f101e61f7c3ee87e12376061c7928fa92392053c0a381510fae465463d909f1b2a044c1b48cc3197a3304703816d1bce029c052809b1bba3b14795907519563d1a84fc7e90fbe45147d28091013e02843fb909f2186333c6658e04a13f1fb4134826320c63d147f187eb0cb610547ed4c8f8fda12142468f471b52364c849c65322c531ee3ee87df0fc2061c8e487d71f5205440a3814f1e4a46ec0798c7b2126381c6f3809b20ea45146ee84151b2a05b419787eaa1271f7c0c3811321263654050914498f71fd43f087dd0fbe061c7d48151028e053c79291bb0fd203340648ec32126381c044809b1e8e0ddc79550938fea1f7c0c387e901ea03c40898ea51b2a0dd48a28fa51c06424c63d809f199e323c86151958fba1f7c3f08187232a471473251b7a36e05fc3f14d71881e41728dbc7f3234e45fc3eb87db0b0a1f7c2c487dd236e422c6b887d90102) (ReplayFast.packedGroup 6 0x3bcc3f582ad102a0abc0b88f2f209631c405f8495016a02dc6c88d93194e357484b905920e2351c6798e1b0b8e43e487d87091aea36cc70c815918b6057c8758e089a171f8c0f781ed15021fb43418bdf0fb203cc4d689850fe62bcc4a891cf035a024404b808d1cca24e464f8dff20960db46d68cb1055a43944b48f2f0fd62dbc02d80571efe3db43fb8e0904ce389c5c68dd7168e38cc6858d230992125c87f84ca98ff3bdc63f8c9f1fe543be63c87e10fda1a0c3ec80810fe6431c82a8e65193e37fc1b790ed21de43c463f8f2d0a2234ec15b904b102a473c05a81711e5e0a746388c99019d34ee6d682ad1b261fac6ae86f520e234ec6cb4c7f9dee196c05a8d931b5a412a688cabf0fc2302c3fa87ed18be2f7c3f1817f146a03cc4d68e2514021f6c3f98af31f0a3aa48e68ef70cbe3a3434d80b5015e1fa45a38d111a2a344c6878c79171e31fc01e896b1b8224e47338d85143605c44f590b1102a015c0f687eb16de3db47bf8deea39b47343f94c799a22345486351898fc6060c8c450938fda346c22e909298d73d1c2428dab1b2532366b78d1f216140663ac8f329f473cb443590b4a2eb347c8ba4fb7821e3eda63ecd931c9316c48244ec3807e3b0c0574d6580b201743fb4d9d84de00ec6ce4c5f97a21a545e94efb805a3bec62f80b69f273b0c7c94d2d8aae34b285cc7df1d261fcc85690b90aa615446c98d971aca3ace36490b6a063398c75451cd9d62219c85a507f8fc6422c41b907e9bf31f8c0798df9106e422a8d3d1a70b2e1f8c0bf91a7239a422c079859b0fb147368d3859b239944f671287f4a39b1f8c3ee87d901e602048368f1902d6381c0e285930fc1469e3f987e3234e03dc8e6817b211644f474385910fc144f63f191a701ee47340bd9081211644f43f987dd021240c43a68ee11eba02043ec8eb303860d2c0b94fb19f6236428ecc4ff23b13ace2ca87e0a0631f8c3f991cd234e44f43ee8e6d01ee05ec840908b107240c475987ec98cf372c72389df221a38ec72289dd13f2283c5148e4f14ea2a3475d90091b7a2c7c59c8b3b1eda2c746338dbb1c4e40dc7c3903d1c722a247208a71141628947264eb38fba1fcc3fa87df0eaa042484f4e6d82121b647368eb2a063078c81885950fc144f63f1817b01ee422c84088390fea38943f987ed227a1f7c3aa8e490e963a1c2c087e11d621e4c34e8ea89c931fcc3f180f702f6420484588390fea1f7c3aa87ed1c4a1f740848e490e9a1d1c8bf8ee11eba1f5c04087d90b2a1f840c981c302e60c8c194831f068e1fac63e8777215a14347d190bc98fb1fcc63e91170fd2197c80c90ba98fb1fcc3fa87df0eaa16146fd8c7d0d3a378c3c78ea89c931f7408487f30fc603dc0bd9081211620e43fa87df0eaa1fb4712909f1f2a392488b90bd21761fa46468041007600b401987d718d631e4692907d0f261e3c3f0912d0956079c78187eb06523e840e18f5d1c1e3ef48be8f169f7b1fac1328359192241a2781cf030fad31e63ee810902f61f6463c81751f7a39f48014c6b8fc61f74084817b1f2a42ec019802d0076010407b908b217a323488b87e9210220e41968fa102da31ac6ee8c790b2a1f840f3919f0fee379c7bc87a31f1d3de63eb8f951b0e0cf4896835904ca1fac781c5ad227e3c0a63cc7dd02121fd471287d9010241b4703919f18f1392628b8e48a13f1fcc85a8f330cbe161488b87e8a27b078c3f0859102f603dc3ee8109227a1f640408e0703563c6484f8f791f2a42f289ec1e30b2a1f827bcc7dd02121f647bc909f00ce02043eb91170fd639bc70387e91ff6406630c9018a13f1f7408487d91ef2019c04087d70fd639bc703909f1de547363f1817f239a1f8c8d380f721161fcc3f18e870b221f828e6d1cd0fc6469c07b8ccf227a05fc8454d6b8fb6161474990869adb2d7411f8b5a9fcb1f6c36d85852372421a696c3c32139346e226845d1b25349625787b0a2fb01643fb513d8fc644f40f485950fc144f63f187db0fe61b6c3fa8e25227a1f7c2c287551e6642dc3a3874922fe1f5c8be8d250f221e3c74990ad2172346c6b28d929a4b1fd43ef87550fb6161471286db1fce3e3c6b08d250e221c4c7878e931b8634b485690b920ee364c69d8d371ade3f946b6840b1b3545f62ca87e0a27b1f8c0f185950fc1333e3f18ccf02fe422a667c7e302fe1f743ec808120da1f8c3ed87f30db6420441c87f51c4a333c3ef85850eaa3ccc85b87471dc237cc77b8115038a02bc3f08ea10f2641dc89e8f8c999f1f743ec80811e323de43eb87f322f6333a8e6c7e3234e03dc0bf91cd21161fcc3ee87e31d0e16443f051cda34e1f8c0bf80f70fe6422c8e68e870b221f828e6c7e302fe469c07b908b210220e43fa8e250fda47343ed87f3223e217c8be91c71c921d343a3874922fe3d7463e87d70386378c0c781730f1e0c8c6b5517da34e1f8c3f6885f02fe03dc845908110721fd471287f30222040c08987d7238e39243a3874918fa1e846b5c7f30fbe1d54712817f1fce3e3c34f869d1cc637b46fd86e30d921fa46e18db31b0e36346ca8f710652459a63ec5950fc139263f987f50fbe1d547588f331d1a1a7436486d31c923aa288fc7e30fda05fc07b908b239a1f6c51a87f30fb23de404087d720da3c6403387eb223e1f7c63e8d6aa23f))) (q (ReplayFast.packedGroup 6 0x3b2263fc7ed23071fd471287f30d061ec4823878f0fbe1d548c14d118fda21a43d487a30fc61fd471287db0fe634440f18f8f1fce1f7c6c387b9230716148c191cc9a231f8c3ec8e9d02fe43bc3eb8bdf1f3a28d43fa8c5f010203cc6188c3d1f8640b47e28e250fb61fcc57987e1157e164485c81ed03de344463f91cd1a761d543a88753022a040c0898a991b161bec37b87eb22da20540b84d8ba2a61fcc3ed87d90fc603cc74e817f0fae34ec6c581ef03da2f7c3fa8c5f186230f47e1902d1f8a38945798c1b1af931fe74e8c0b0fb202043f98ef70ca631fc05a8ff31b4a06b404a8c9f1c0e364465882ad1e5e1fac0b186fb1436306c78a4d118fc61f6c3fa8e250fc242e40f687d91d3a05fc8778d110b221f5c04080f30fe6341c60d873f0e761bec800873d0e5e3f943f5810302263dac7c582ad102a0abc0b88f2f209631c48e780b5016e1fa477b8ea11e1a416482a85b1218e124473150b98fea1fcc3ef87550b0a3e3475491cd1e66361c346865b0da642e2683ca1d0d061f842c88abf0fc61f640bf90ef0fae2f7c7ce8a350fea317c605808101e630c461e8fc3205a3f1471287db0fe62bcc0f681ef1e2a2ed48e68d3b1cfe1d543a9810302262a648a9902b1a0e319c0b187e91de63cbc3f58cb118e20abc82580b71e1a41548638491092a31f2786c7eb0fae1f6c3f483fb1cca3c346ff8ce918ba0db413790e700893c567ce87d901021fcc77b865f176602d43f481ad036e381c54c81030226319c8a9902aa1df017c8284d118fc21f8c0bf8e9d0fb2020407987f51c4a1f6c3f987d71a221cfc39d86fb0dee400439e872f1fca1fac0898f6b0fbe0ab440a82af209605c48e780b5016e399c3f48ef71d4231e482c85b11cc534463eb87e10b222afc3f18bdf02fe3e743fa8c5f1d3a1f6404080f3186230f47e1902d1f8a38943ed87f315e6306c68887550ea21d4c3ef8a9903da07bc8778d8b1e2a34ec08a81030226454c6bed02b1a0e399c293816302ae14ac36987011afa3cbc6ca87eb1962351c157904a9a8f1f8c0bf87d901e61f6c8e780b70fd23a8484b90591a8e3a043128ccd19e633dc838906f21a6150487e8544999b1fd43fc86931ed637b439283590e5633348848e1a9a0f2ed43eb8a3518161f643ed87f3143605c463388151de61faa78acd8b0fb2020477b8c7f016a3fcc6d281ad012a327c7038d91022a32c478a8f2f1a6239a46cb50ef8fc61fcc3fa8c31187a3f0c8168fc50fc2164460d8d110eaa1f7c0f781ed15321d4c3a88e7f0fae2afc5ef817f1f3a28d462f8e9d18161f6404080f31c4a1f6c5798a1d18f231fc5da8d3b022a040c08991532056319c3f48ef30dc60fec3f582ad102a0abc0b88f2f209631c405a90ef079e425c82c8d471d02341c6748e6520aa062c8638d9119f2329c869841d21fa43642a28e1b1a0a33dc2a0906ea1df1f6404087e301e61f7c3f582ad055e412c05b80b5102a3cbc0bf8e9d02e231c45b887d70fb62bcc6058a351f3a2f7c55f8a9903da07bc50e8bb50206044c60d8c31187a3f0c8168fc522a640ac63387e907f61fcc37181150fea389463c87e121de35cc6be909720b241c46a38cf31d0233a473290550316431c6c88cfb194e386c2e390f91c32316c704801721c243d40ad90d119720562868cd9519c643441ac4ce99bfe383c1b690c521d233a40ac50ef957e2a645408a3514021f8c3ec80f3135a26143ed8f391b96391c8038f9d13be27f45098a1d145a39444a887df055a0abc8258937208238ec72289dd13f2283c5148e4f14f62a4477790211c7e403c7178ef115e636fc6da8081016a205479787d71d3a302c5ef81ed03de2ed40818113183630c461e8fc3205a3f148a9902b18ce1fa41fd87f30dc62d1408a87f51c4a31e43f090ef20de3bac4f48f0d13e641540c58a0b14d2431c6c88a2514ea12546538e4d151a364c5958a711d7635746378a8920122c5482c9071207a36f45918e811a6a40dc58f8b3d171a365c6dd8b531b662c748058e951b293bae6fb8db31d81319e5408a01135a26143ed8f391b96391c8038e3f13be27f4509900f145a39447178ef10fae1f644a891cf012e02340d681b5012224e45338e6513d2410453c8c9f1bfe38ec548904b06da39147778cb1055a43944ee902112d23cbc3f58b6f13e636fc02d80571efe282c6da8f6d0fee38245918c67144a2cf41338e2716aa393480f8b8d1dd6402c538911d15122c74685d03d206e36ea69dc16d1c0e20540d687eb239e3bca877cc1b0fae30c461e8fc3205a3f143f187f51c4a040c089915321de40aa688ce9d0fb202043f180f30fea38943ed87f3239a3bdc74680b51a2a343c63c8d110da639a43808f331e5e1fac2c28cb1055e412c3ef4d118fc61f6407980810fe61f6c8e68ef7016a1fd47128f850fae2a047ce89851b0a42c40d68e070206044c8a98d1120553ce679c88b4a23b36dc5a88b6920663b8c5a68b6522393c563ed8ef70ee21db478a9076a1df2afc3f0832d18161f8c3f68f9d146a1f6404080f314021f6c3f98a1d18f231fc5da90ef0dc6145428487e9116e27ac8e781ad1cca327c8258d3b218e33ec68550ef8fe61f8c3ec80f301021fb463c8c7f176a28740f781ed157e1f841968c0b02fe3e7451a8a010fb643bc79685110a0a22dc67d89eb1a16) (q (ReplayFast.packedGroup 6 0x64c8529163215642b434786930d22469423385a1235935d63f191bb01e616543ec51958e961d348ca51bb9b3641fa718c2e906b13a5e3ed87e31b36469c6be8e970f6231fc71887d90b3616648dd8e0322be1fd28c2c93708d224e2701c7ed01e203dc3f087f30f1e380c2c28755239a3ccc329865b0cbe1b4c3648f250fd23a4c0c3817f2309380e3ec8d7d02fe380a8ddcd9b20fd38c66cd8df89d2f3a5c6cd918a98f703dc3ec8d7d0fe605fc63d4d0b9512342a74bc8690fc605fc51a91a71afa1fd46cd8df90fb216543f0918f14023e746ec87db1e72260c6e587e31d2e03dc4d78e4713be27f45098a2d1ca238fc6d08c6314f238c43f680f501e22b046188c3d1f8640b47e287f315e616643d18a811522409470185851f321d544fb91cd141e3bdc32d8a291766393c53a8a8d204e40846df8db51e4a3ccc32f81930322061c7ca86db0da61b243f48b47152e306c75d8e9d2012302c6de8b251c56378c2d185a1237605cc0b6814702a6053c0e88ddd1eda25a459e910d16a638ec72289dd13e6282c5128e4d14e22a2481e90371b762c8459c8b4f16d2368c6ba8fb1194202148da87d69f631fd43aa85851d2642ac3f6865f0fd2196c3298ef70fb216646be8edf193e46d43eb8035016602642348fb09aeb1fd43f68c5f17be35d46c38d890dea3eec7b78b5d20561a6c5c79172a36b3a743f6865b0ca61fd43aa85850f463a4c6cb90ab236a31b4270909d1b261c246778dad0e1e3644882809908dd46ee74e87ed0cbe1fa432d86531dee1fd43aa87a323761f64088811502261f5c86b8db31b0e1bd48ce8d951ede1fac8b38cd30d1a398c13690c31cbe346c7508215235e0ee46e950d782221f5c08981151d3a1fb432f87e90cb61fd43aa85850f4646ec3f08e931b2e42ac63687eb0e1209b4385835921ae37b47b78e631ade34b48cc91be9bc71fd48d98de29e4b1f843ec8d7d1f523c940a78cb121e2328403d82b50572373c0688c6b891a31aa878cd7d1cca381c64f8113056a43c46ff4e0381ee16543f98c7b23461b8c7014e97a0fe366e6cd87e303d21f8441c85950fc61f640bf8e9698ff21bc3d84d9b8fe61f8c6cd87dd1d0e16443f04d9ba34e366c63f8f790b36467c04287d70fe61fd43f18d7d0f523eb43ef87550b2a1f843a5874d1c4a05ec0848f5d031e070c0c9817302ea377440b87e302f61f7c191831f0fda365417591d70fd200fc88b81450b0a20c4856519f8fe61d2c3a681091dbd460e0bd81091eba070c19681729ef31fcc3f191a71afa1fd463f85950fc23a1c54081e503ce471c3ef87551582366c8aa8c31187a3f0c8168fc515e625440c187ed17be317c7bc8c0d23061ec42cd8a030f1e28d48cf8f9d0212463c4c19117213e1fa45a28f950da239b432f912d1f6e42ec85e8c1b176a369c3eb8041005a476483e89eb1df6379c03d809d1e0624dc3f58b7106523c5c7d08059049e09446b281c9171a0d645898c9312d2335419e8b2b026a305409b902b21be382471380a5135a375a77dc1090fe63a1c6be8ffb1dbe0c8c1948c9f1bfe0acc878d0f106dd3de63f18d9b18fe1fb464d87a31ef141c61ac90710e463ffa851c7d70d1e346c79e83c31c92398a7bcce9d03061fd42ca87e103ca079c3f991c70fbe1d547128f8d10d21cbc7fd8fa10212379c042814f222e05b484f87e91bba3e5485d8041007600b47bc87f698ff366c3f987d9010231fc0848ee098ff1fb43ec80810fc603cc6cd87f5234e1fcc7378c7f2146411c3c987df0eaa42d43f187d901e6366c3f08f950fe63a1c04091a703063bec7db8d9d2005475e3f5861923ad400e3ec808102123d0c88b81c50fd23cbc80188151cf9467e0c180811ff604248cf8329222e3dec3f587e90c32400a6cec1831f2a07940f387f31d0e1f6404080f31d3a1cec7fd87050fd60ab440a8f2f1b3a071405e80c10fee433476182651c1e0d6464890c49ff7467c7d050a38fb202043f987e301e639bc7128d7d0f6221a40bd81091d3a445c7d090ef02da1fa48cf87d71bba037c40a8e690fc21fac2c886f50c3216b470390a721464154348868d0d1e1a4c7fd87df0eaa427c7ca86c7217642f48b6804123b2431c82d90b119fe33d468b8497093a126c88191011c3a11bc6568de49ff706ac7fd90bd1f2a3ff263fc0810fe603cc73787f518fe47343aa87df03c61f84434859102f6042474e8d3b21de1f5a6bec6830fd9366e6cd87ec9b1746848b14d9ba34e1f6c76491830f421fcc8d387db0fc6344476491830e921d1c3458fad0fbe16143fa87550b2a1f846188c3d1f8640b47e28e251f1a3f9c2cd8d4d0d26398c8bf87d7234213cc27a8e931b0a36348bb84c3094612b43fc83bd1b3545de3f987db0fbe16148cd9176a3071f8c8c187ec9d9334443ed87a919353a460c58f5499371f8c3fa8e250fe6471c3ef87550b0a473479986d30d9246cc6e18e8d0fd946ce3fa878f236534463ed8d1119361fb28bdc7930f1e378c3f04c9b8fb202043f987e318fe37cc3a480f30fea389464d87df0eaa16148bd8e911cc61e847544e919d221f7a8bdc7f30b0a473c05a87e91dee472e3718dfa99371f6404087e31be63b843a487470e961d34079904703c63fcc0c6818b0fc2326c2c9817f22fe044c3eb91cb22f61fac79782ad065236440b88dab1cce) (ReplayFast.packedGroup 6 0x42a47a28fe3228636bc0f581e903ca21940c287e9052a0bf439c91730f423f648ce87d6a2871f647d687eb0c3a1f642ca87e103d21fd40f581e50b321f7c0c287e9052a1a0417e873922e644e43d98e93238233bc86087d706c6467608891c90386063c7b18f7b063e0d3402a8d951f4a3e22717d1b50fc61f6c0c28a35234e280468b89831e72372c8d280f7135e391c8038e3f0fb203d407883b521123eb43ef8f991bca27ec71d8a131c8a403c4f089f7141e28bc72885990b2a1f7454087e11f3a38bc8c78c6313ba28a453c89f31c9e282c3f487e3030a0ed417e8d8b0fd61f643f690891f5a2a5c3ef8a35052a2d1c579915f0b3216543fa8a810fc22b047128a91231e079463190251dde28948ce8a75204239343108a8d1b7e29c41a983551d7636d45448323063e402481e8dbd206e2c946dd8e2b1642450c6e78103031e052c8e48f7b0fae377427585b91961373e3fa8d951bda33448df8f2721e31b4c8564cb18206063c7038f5d2392379c75b8f910a2a423a6c5c26d06520d4a8a1c7d90b2a1f840f287f51c4a3f0c81685990fda3eb43ef87e905fa0ed460d8c0d030a0a545a387eb16de4674310835306aa0c8c18f9151182a45cc3c787910f423a4c8df91430f66362c3eb91c91f12063c88d4d8b8fda450c3478621171a1f845d987d90d0230f420a8f7f163a346c83a8d8b186643047938fc506ca33448158d951cda063c0a58b5d212a17cc8248c6a9b171f7c2c28eab1b1546fe34d90bf1cfe1dcc793519d8fd61fa417e82950fb21fb434090a91e8a3f8c88287d7082a33bc82785070a0216dc86bd1ab1cc544163f482fd052a04448e48035010a3a6c0e1818f1dbe3dec1b18ddd00aa36548278fa5042e3b12677c7eb0fbe1f6420a8d1b209e41d42db8e631ade347c85790b10b0a3c0673f8f26a36b345c3ec91b50b321f728dac7e3030a469c8da83b5211146d63f181850fd246948d38203236a1bdc38087030fd60bf478051b58fc6345c3ec91b50fea07a42ca87e0a36b345c3ec85990fc6345c3ed91a5234e1fa410191b50fbe061414a87d91d3a1cfc17e8de306b547063ef85852381378e1d38e250f4616543f0917322a20d8c0898ff11bc63d728b9cf8b1f1e3c9a8dad1c70fb139b63f68bdf1cd946b65c78e81171945468a88deca34b46248d34e23967e2d4c59d8b4f16d2368c6068b6f1ee238a48198b5b172a388c8088be3207e2e4c7e98b6516962cd48a38f6d048a3652856c5850eaa1d1c3c6516f865e45ba8cdcb2d107a2caa6b8c4c31ae145de5898219162945c659a8e23169640445b291709bcb44344b58969091a3792636c96b091625a2775c9eb1dd627a27d8ca1d1cce286a77bcf950db63fc28b7c2f706c6044c8b74e6d98be38a2851c937012e24e26f2c9512082379449b4d6796ba210c5ad4d399cc642a26f2c9512082443449c89691d9e37928e1d13f0fb61b7c3fa8ddd00c61f5c270917f20ee1cb48e18f851ed634e46b3868d1a363cf289fc7f51b2e3c3c3af8f84a25b053c02c8170a13f37041e28e269c07475c3f64e6b962616d458a4fdba18620ec7624e0d8fd61f5c2dd8e0ca0af1f740848ede9a2f1f8c0799189234d432636286cf1b2d37de4f58df713d1474e7318f6a99432cb41148b2aa3131f8c1da817f2101358e0f18d629bcb11a46f24f259b820f1c713517f8fb641bc4319078a32b338c6ca51bb9e5e2054836507ba0f6219483b4c7b9afa19fc3408f490fd5470e3fa872d0a7e14ec7b58f850d221a4c2b8875f2386365a6bac2ad055e364289cc7970f1e44e26cdc869010203cc78c80e90b2a1f840e4817f02e1469e8d387dd0fc6366c07985990fb1366e6cd907ea32f00f48cb4cc78fd2099c1ac91d11926331c72f51a79b36469c6ba8c7b23761f8c07987d901ea03c407b87f30e921d2c3a685950b361f848ca810922fe3c947708f4f0326064405280a70fc605ec84481090fc246243fa8ca121760d1c8e94ca18fe61d543f685851942472e32f91ca99431f843ec8ca11bce35f4084817b0fae41f483a8c6b2192053c3f48ebf06061fac1598145057620c487190ab219e345c0b6905719be33041a48dad194946ee6cd907e98f71f8c63d80f30fb2469c6be8d9b1aea46ec2cd85991fb61ec408487e302f61fb407987d91afa39ac07b87f323121fd470187550f1e1e4488b909f0fd23e5432f912d21763edc83190a500821f5c2e6868f20fa346c89f90a29fb735d43f18c7b01e61f642cd810902f616643f691a71afa366c73580f501e203dc8dd87f323123a743fa816d0eaa3f6c6ee909f1f2a39b477b9063214a3a0c8e6868f222e42ec7db87e900821f5c2e68d1b20923a1483a8d1d22c53bde6bb87d90b36042474e816d1bba1f847d081530fea1e8c2cc87ed0fe63bdc3c0865b0cbe3c943f48193032200fc88b8ebf0d9214346f187eb0b461bd47d88d97010a31b43eb4c7b9b3641fa8ddcd751b36469c3f191bb1cd61f7c3f081870fda03cc3ec80f11afa1fcc2cd859918f63e0c79291c90cbe379c82485b10fad39ae3f180f30b2a1f628ddcd750fc6366c0bd908a9d2f2d741208b5a9aeb366c8c58d75186230f47e1902d1f8a1fcc8d38d7d1b361f8c74b91bb01ee03cc8ca87f50eaa1f6c2c287e10fda1f6407887490e961e842cd917f1cd63c943eb91772336))))) (q (q (q (ReplayFast.packedGroup 6 0xfec10187ed0d02418c7a28fe30536197c7fc8d1b1b6a1fac5b891ad1fee3fc46bf8ccb05e23bfc73a4db58fae1f642d684151d0a347483a50af8fc607fc07b8a010fb642bc37f913f0fae3c246da513f8fda1f64340862320c6196485487db07f61bec3f586f30dfe1bdc3d18595238e1f843ef81e903d63a4c89f87f523861384731817102a634b2857c7e303fe1f6474e90af0fae3c242cc87dc9b6b1f642cc87dc9e133d8c3ec8f1d8b3216548e481c30fc142be3ec90af0b321f7274accc906ae0bc48ca50afa2e22d1474e87e3040607fc3ec87ed0d0203dc857829b014e418c30c8e811e0e1fac664837f20a21f643f68681214a0fec2cc859522be3b7c3f087f51dfe32fc741868f1bba346c6f1d1ab1f2216c48b150af946a260c79c8dcb135e391c8038e3f1f3a277c4fe8a13201e0fec7358e9d0fb21fb434087e31f862bcc3d185990b2a457c8e38a810fc22b043fa902d0fbe2a5c0f58c63231e3e646f28dc5145a27dc71d8ef11ca2283c7228db914f228a44ee8a911c9e27cc7778a75141640845468a251b7e3aec7268b23201229c47158dbd15122c7c81e8b3f206e2d4c6dd8b1d16762d3c5b48da3215e1fac5b89051235a38dc6f18e9520c642a47f18d7f1e3a1ee4280850f23413a567408f0706ae0bc46f64de383d63e2c7c78ff69aff1f643f6868120c63f8c32f8f1d1fe246ac1738ddd197d46b674e90510fb2471c3ef85950fc216645d983fb06ca0d8c8d68eff1afe39d41738de306b546b660d87d90fda1a048d688711d023c1c8528e8319921a3c65f8d1b1bba46ac7c885b11b2546b63f68c5f235a1f643408bdf187a418c7f1865f1e3a30cc6d291ab1d2a3f12828c06320a13a566058ddd20fa05c4081815122a6365474a902aa15f1f7c1fd87d90fda1a0430c85ad0dea1c0420a906321523d147f18e930cb23c7468d90751a3a35bc68f83dd0a1e42ba717cd170fb2166c68b87d91c5e16643ee4cf999f21fe2717d1a71db61f8c8d28d170fb207fc1018e2f1e1216543f04e2f9a2e1f8c8d280f70fb238bc10181ff1b6a46d48d380f501e236c477b87d7022202142cc8ede9def1f8c3f487d90fda1a042ca87e11f5a1f7c3ed82951dee1fd471287ed05fa3fc43aa8eaf0e6e3e3c8df913921593abe3fa87ed20c642a43a2877d0f6a3a3a6d8c7d90fda1a043fa85950fc63eb43f081e51c4a1fa414a8eb70f62166489c8db10fae3abc01a91c902221fac0e181750c3a3d8c6ee834d209e0bf410b8f109b631fd43ec87ed0d023adc3d887910b2a36c43f04f298f6a42a26d8c3630fea1f7c3f482950fb21fb434087db05fa36c4194826d225a0d7c4288f290e8a46fc7ec90ad8fb642b46b54f2986be1fa479490c919a2369c6308e749b631f7c3f687d90fd6187420a90a91e8a33bc82785b91d2536d651a8a011a2e260c3ed8f391b961f8c8d280f7135e391c8038e3f1f3a277c4fe8a13201e38bc8da91a70fd20a545a387d90fda1a0407a80f115e60ed40bf82fd1db6362c7d687eb0fbe2a5c7cc8de50b3216548af89f71c762a043f08ac1141e39148c78c6303d607945178a2913ba37147288e4f13e63bc453c8a7514162a445468a251dde3aec7269021201229c46df8dbd151236d4592903d1c5640dc6dd8b211b623fc41c78e37223609cc88287d7082a435288dc35306aa0c8c18f914ca1ab1f7c3fa87550fda09cc86a90630f1e1df47474db18fb203dc3f48295076a0bf40bf8d8b0fd616543f081e503d616643f686811f5a03d40788eb706ca0d8c3d891391b621f5c01a910523920444310818f1d360d5488d90c29b631fd43ec87ed0d021ec43c88c5f1f8640b43f087e905fa362c3f5829517662d1c5ef8c3d1efe105458e8db118663c9c7e28cbb1c46040c0c7814b02ea42548e48e0718d2379c05290cf20ea01bc7a390f3195638347634e239b16306c8a98d9520560c7c71183529977306c65d8cd122a60d548158e2384e62e3c7114db18fd20bf46c587eb082a1fd43ef87ed0d021f6c3aa90d506a60d546d8831f1b2a369c7448d6b09d616e48474db18fd610543fa87e905fa0a543408db1197232ec19d8cd3217e3e248618e5f0d1e3a842dd8d1b1d0a413c7c88d2f1b9e365a86ac7df0fea1d543f587ed04e6435483185b91d264702717ce2f22be1fd2895c103225538be8d38d170fb646943f491710fb21e8c2ca87e11c5e3b6e3f183b51db538be3f487e3052a080c71281e905fa1cbc8b951718fc60ed40bf908922e2457c3fa517182fe0ed417e8d8b0fd61c043ec8e9d06b60a542cc91c70fba378c3ef51b5a34e1f8c0c291b5076a4222736cb3f16a6402c3f68c5f17be39b2652c0a5194939b659d8e6d169e2d745ad8b69048240cc6ca8b95228e45c28dacd170fb246d42cc87dca36b345c3ed87e3234a03dc8da82031c5e469c07a80f12285426684c8d96a2871f8c3ec8865030a1fa42ca87e122863abc8ce84eb03d607a40f287e9052a0bf439c826d065245cc1af912d0f42423c2df915b1cbe324c8cb519d8fb216543f087ed0d023eb43f4916f03d21fd40f581e50fbe061414a87ed05fa1d0c39c826d0652418c854917306be44b489c87b31d2647048608fd99e4e334473a810318c3067c8e887f7232e430c63080b2a2871f8c3ec85950fc207a43fa85990fda1a043f5861d20c6) (q (ReplayFast.packedGroup 6 0x322e3d483b50fe638943f686650b1a35dc74e87eb00ce05b4089817103c61f847339047191644f40818e151cee43bc3eb83f5075a1fd47968ead1ac6471c83586e31cca46ec78c87e9031a31c4156826d218e0d6467d8495092245448e88ce31f7e364c7b5815920921a440b085bd21ee43147088d891c421c2486d870a9913422c37a83b50fe61fb433287db0b1a35dc1d687f5227a32243ef8dfb8eaa37ec74990051ebe3a242ac8df2991344f43ed83b5075a411c3d487f30b1a1fb43328f2d1d5a41ac8384e159c4a0ecc1da87f30b1a1fb433283ad0e9a3ab484587f31c4a16343f686650e9a3cb437187e90fea3a9c3aa87df0ea63a748778d77227a078c0f69047238e1f8483887eb2376019c136816d02e23c641ac8cc5020631c46718e67055e37fc0ac90e906d941c63eb83f50fda199474e87f50dea3a242708e6f1aaa35443469165214e3dac25f84c70c2618842fb85fb20e139be3eb8fbf1d5644ec1e18d929a2304248004c9b9e6621cc7584e779dfe39dc76f4ec9831a157c732516b8206381a89ecf4b227935de6bb916a9de7473c05a86671de5389643487af1c493fee2c28dfa9c4b38943f983b5210138967129080a21f1fb488790629c4b1ea41da83ad1c4a1f8474e80811a2e37e40e68ffb0fb63b2464d906c9c4b3a7487787d70fda1fd43d187a90102164468b8df9039e38946888e6f02123e8466e8e0702da322c70a8c891cd2015c1cf90e902b245b43a89125216934463fa8e251a2e073c2c885950fda1e8c3d480810fb6344485c8ccf1b3641b40f7911f00ce015c65b87eb1c2638cc70283a10fd243b48e7808d019d345e68b87d90b36469a72dc3ab03d2396a8d3cd170fb2469c2cc87dca34b0c840a88170a34f345c8d391a51c5e46247808edb0fb216543f087e303d21fd407b87ed0d0232fc2cc817b05fe45c43eb8d0f1f6e377482851718fc607a43fa80f70fb21fb43408cbf021205ec83e917120a20ca48228173014a070c7034f019a2e1f8c8d391a51c5e462476d817b0fd20a5418487d90b2a1f843f680f501e203dc1018fad03d207ac3fa8f0102121fa401f8309028a0a543ec85950fc216643f686811d321f5c78e8d0f010a3e8402a909b06460c7c7d38d9504ce3afa74cc1090fd23a6401f8309028a20c414a87e10fda3a6c76283290fd618746774e9b82121fa401f8309028a3a6414a87e11d3642c46424f0183d21fd40f5868d0f223f9c7808ea8a1630c8c3f48d8b02123a6c3ec907d007e051441887e1216241d4677827306aa430c66a8c9319be36547d38165031e032c84a4cef8fda42a47a28ceea1631f7c6f38d1b0166381c2368761032642c2642c10902e632140e183631eb945c63f584151c053b160b681731bba070c7ae83631cea336c8618ec50c5209343f585bb209d38be68b87d90b36345c3ec8e2f0b321f72717c7e31c5e45c468b91a5234e3b6c3ec820302121fb434080f702f616642ca87e123060d8c78386230dfe468c8298173190e39d414d81c31e4e3d0c66c80a502893c1e2cc85950fc2460c1b181eb03d21e8c3f6817b05fe3a747d0835b1e0e052c6f69053053645ca717d189234d321e17c82ed1ce93afe11190c2a2e3469c3f48295234a00fc18487e302f6345c3ec85990b2a1f743f081091d3205148c480f101ea45c437d86ff0fd644b40b9916f1d7e05448c18c871f4d469668b87d9234e46947178f390b361f647ac85990fb93d667ac915f0fe93d663f180f70fb21fb43408f59197f1fb4854887121493d663f18edb0fb216643f685950fc21f6c0ff82031f5a38948288ddd1a1e1f5c20a87eb1eb2188c31383291e0e332465f4f598fb603dc3ec87ed0d023d6434987df0fae103c2058f9720c60a6c32f8ff9227e1f643eb84150fd6102c20787db07f612c46ee87df0b2a1f848ba907d06523bfc0b88eb720de054c696904ca2eb46843ec87ed0d02418c3eb83fb0fbe3d64289850f1d6e45d46968d371a7a46ba75bc7d90fda1a04831829b0fae0fec2ca87e10f1e1ec41948eb71afd45d68d087df22ea34842b78dd32132172c6a08d990ff145d63ef90b1235e34646a090989a1f044478e8174a1331f5c6e985b30b964262828c7d90fda1a047d687df1c4a080c0ff85950fc203dc828829b0cbe19647fc913f1a1e218c8bc917520e9378e68f8fb4a0a31fb4347868d0fb2418c31186190c4e1fac194905106a633243eb82f11cea0fec68d8eff1bc5343e3ec8d0f191a41d289fce7f0f6644fc7fb4d0f9bce11346878d150fae42c408887b31dbe44fe75b87b09e73345c3ec859b1e71426e0c781071c0d3ce67178d17234a469c79c8edaa35f1f5c3ec91ab235e12a41dc846721353ce63ec8f390b321f7279cc7e303fe03dc79c86ff227e3c243eb4f398fb61f8c07b81ff1d3a3c243eb83fb1cd645c45a28a351402260c79c8dcb135e391c8038e3f1f3a277c4fe8a13201e42bc10187d90fda3f0c57985990b2a457c8e38a810fc22b043fa902d0fbe2a5c631918f1f3237946e28a2d13ee38ec7788e51141e39146dc8a79145227745488e4f13e63bbc53a8a0b20422a345128dbf1d763934591900914e238ac6de8a89163e40f459f903716a636ec58e8b3b169e2da46d18db51d023c1c6648f9505e239d477f917e9b6b1f642ca87e101ee07fc74e8f090fae) (ReplayFast.packedGroup 6 0x1fb43408f659eca1fb26d0c7ed20c636848874eab9ce63ea67d48cb72195353e5a3919b16893b2684581cb02e534c618490ba9f271fd43ef91370eaa35bc7544c758102473c63a8f9298e731ac0f190ca995302dc6548c729a5734ac6984dd99bb22852742cdd91425372e6e58e849d4b03dc3f15093889a424a662ccc51d49391e72387e29a2319946884e699f2a39a273dce7b0fb93ac675887f29a5f34bc764512fa25e1f72895d12b0fb938de71b87dca39347243ee507d882641f285ed0bd0fb5354643487b0a37746ec3ec4f259e4a1f5a76ecedd0fe61fac6a88d4f0fda166432d87dd02221f5c68d8eaa9dbb3b743f586870fc616643ee81110fae10542db87ed1dfa1ebc827507ba0f61f6a77ec6190fd20bf477e4edd9dba16643ee4edd8fd63b7437d868702221f5c20a85b7209e18743f64f919f8e1ec276ec6871aa2353c3f18eff02fe1fb476e85990fba0424089811102061f6c3eb84151a3616dc7c883f507f6345c3f48fc719e641243d8865b1d3a1fcc1da8d29229a34d2679cd2f0e921fcc1da8f3e9dbb1f8c3e487d10fea1fcc2ca87e103d23b72676cced19e644ea771cb4b169a3b8c5a34ea38df6186c7514e3f9c7e37146e58e851bb2284c5168e5114f22a448128db9221a38ec722912113f2283c5148e4f14ea2a3481390211b7e2c8c7158f871c7239045058a251c9a29c45449029201236f458f8e29163a36ec81b903d20762a6454b8fd51f32428c7744fb9a2ee3ee43f54d798fb604246bc50b99d0e1fca75acd2f1d69401680287f2a24b299c82a8a68995302bc65480b6a0971f7c0c3904a9dc72d148cd8ee29c43395c80b8b931cab3f4c72a8d6716bd384618187da9d631d4c32b8eb0a26f44dc3ef4ea38fd616b47514dd59a5e3752639cc731b2143de69487f29e7f1fcc14a8f3e99c7282c5068a011e6e407280ac7f50f964052899c7d901e644ca7a3c96b12d231b47a387e09d9f25ac76789689f9b2f847e68c16a3a33914890504ba0963caa694c2fd1a51404650e85251435405e5ca9017207e4042756cead165941ae22a8d929d5b17045954e778ca6196c6c94d338fba043c699519181e646e28bbd17723221f5a808cbe3202140c63fa8793206138566f68f8a9bf73fd432f8f269f5f299c5348faf0a9e1f827d1cfa30fe5368630c8da099171f443f64f4d89e613d47a68e929d833b044f44ef98fe61b8c77c4e47a08e42226d0c3250fd5375e6f38eff0ad23b7a74ac7f30dc619ac7964c819e2e05c46408e949cdb3a741a94e698ba209cc7884f218fb616347904de58fba04446994e6b9cd637926c1cd831cd239b288ece691b064472714ce691b0638a28aad1551b0639ac7348dd69dcb45547358ee4a02739ac8aa90129ddb45547358eec9c7f38fc6d0500f9c7e403a725ce3f1c95410e7359042a08339ac8204f879cd63e1a806ce6b2019390e7358e429c8345547204dd19cd637426e5cdcb1c8d4436735910ca02f360c80b501da2aa4072808ce6920213f367348fcca07f360c81f4fd19b063f42774ce6b22aa3ba2890d15513b93a168aa89de9bb337644fe4d339a661f727afce931ebd3a5674a8352a3af1fac20a91d69d971fb433f8eca9a5f1d341b387f2a29b33848a64f3f85fa3fc2899c08120d9358e2f085dd0ff141c639b8ded1a693a9e3ee83611eb938d66ee841902d9376e5ae85e516b53c7e3f180f3222946c68d88f1e9bab379c2b59056a0ab064c82a87e09c7f376471f8a03140237544f4883113d5372e7358dcb130a260c6ed8e349acf2dbc6b38b709b072ecc6c187e9176a44443f64d8397663fd45da4e69981a3a746054dd99bb245564e98eff13a939ae45b8e6b0fd245543ed83ff116939ae45b8043116937564fd8dd49c6b443471a5191a32239ac3f44d29852a3c9a700c7db07ea139483c50bda17a20447004fb1a31e3ec43f04e678ea642da802c755200946e6644808118f61fb267cc841210532260bf8c889d733a4c75c4d5b9626085c58a4d1984e6418a839d0731f2234646ad8e629a67022c76f505f8fae084c82f512f820644ba8cac495218d3326664919506ad34d61ab883f06b5322664490809c4b1fa417e8d8aa21f443c1a94d118cd2198486082fd0fd132266448d111c49405680a87f49c4b322437e8e249a6334c469a4e259c4a0ed43f94d359a6a34cc277907319f2431a800c96b092225a2712cc890dfe1bec3f5806702e238943ed900102221f5c1fa81131dfe1bcc37b858d0db63c8c83b853f0a761cb48dc87df211620e489e81e31e26411c3fa8f6b0fc21d443a98e671b2e34cc27790c719f634a43fc86910fd9322643487a91c4a0ed41d687ed1d3a3224877810902da39a403387eb0dea360c3f986650fea3a9c79687530eaa3e543d187df230241c485e908b1ac606ac0408e069b07019c3f587d702121fcc332858b0b1a161c84587df1b061d343bb8f5d226606ac18190bc9b071fcc2c387df0b1a019c3f587d700ae016c6ee81090cca360c3b7911722671fa430c91329b0707bc823913d0fae04243f986650fea42d47898ea91f2a360c346868f1b3e42f46cb8fbf1e7e39bc19e8d2f06b23a141339120991321a46444d778fea46848184c89810238943ed8e9d21de322484583b50fe638943f686650b1a35dc1d687f5227a322c3ef91b31bf5))) (q (ReplayFast.packedGroup 6 0x3bd432f8fdaa233406c88c8ed8a30f461c80e5119a23240ba896c7db02fa42e407987e2a17316443f187e1076a42e484551138fda398c75e8cbe9e3738e478d4e5b9cb640ba88ccfd520713c6e817901d1cb7396c81c4efd9c7638f44c28c6d98da410a65ace3920393f4e6f3845710b61f5c7e987eb00c232d43f985670fda199477e87d51e363cb43f486db0fb6042c88c4efd996a1fcc6f384531fa6115c3eb87e30fda19942b3885b08b6112c3e88f2d0fd61fcc03087ed0fa2165c2c88efd0fc20ca40bf810b020a045c889912d1c8e1f6c0a38ef921da084c1369167075a43146488cd30fea3b34832803100563c0265ac44b08a63f4c22b87e30fda116c42d8edb196a33cc3fa8e630aba158c833913d0b223c643f081e3199235647b586791c52469c398873520f133ce0f485910fc13c666f387eb0fae1fb478c8ea519e635f47f08e7899e71fb47318e2922c632fc17f8cf30fd200e46fa4f198fda1f5c0308de71e3246ec6be8e290c460bfc3f48213007241847308c771ae9419e65a8edb0fc644f422b87d71fa61fac030885b08b6112c1da855d20ce1fd43f68e630b2e164470287e102fe0ca4082811703c646948938d9519920d6c19d8f6a996b1f8c76d87ed20ce1f243fa506783d216443f04f3b8cf21e443d851a788f211d48b15065a0ca3cbc6be91a69cf31fb473187d70fd601847528e791e763a0431182ff0fd2084c01c9067196a364276ad01b1b763f547d39039167640bc76a4faf9f4e2cec76a4d0b9d7e342c7d34fd38fc605fc7e94f0181761fda7e9c7e301e63f4c3f183b321013ee63fa87c92061474e67986651e4d3b565aa8ed99b6e2d447718e2196d2368c7105149a292364a6accd590fbd384670887e89bef28947168a1d143640742968df6a2cb36f47db500f943a45b450d511da23a36dc6a78b51201d3ece7268ebea30f410c71c4f5b9b763e9a723ce731b2a0c7c0b84e5d8646365281ace2d1c9a3afc544903d204636f47db90171f4e36ec81b9035157e40e48c78e5ba0363f526f8c7f3076a1f8a7e9c5910fc61f843f68fd31be21f443e487f31cb61fd26f8c5970fc605fc22b87d700be3f4c6f88e9d1cba391c89e90889fa73f4c72e87ed0cfe116c22587e302fe16442b384570fae216c3ed8f5b230e391c89e80f31f65356e3f687911ab645928c3c7e10fc61f243fa81e92315391e72e87ed0cfe16443f085670aba216c22d844b0f621f8c0bf8e4719921fd40f480f3230d33263ef87911ab13d6e3f687e30b2e05fc02f85910fc23a743d387a3222605b47ad8151022e33246ca8e811db23b548e987f5227a398c7d98ea521513b6669a835b0fd20b9c74a51d3822e3b546f691d30fe939763f6867f08ae1f5c02f85910fc21f8c2b3885b08a6116c2258de7076a0eb43f987f50fa2199472e8e631d623a948538d931e5e1e4406287b10bea42826accd931efa35627e9c7ed0fa63f4a6acc7611f693f4e7e984570fae114c22d844b00be356476c87f49a531fcc36d8d289db3164476c87e2a23f447c7dc8f011f5e38fa771cfb91dc5474678091d09b07447c6c1511d9f72447c88e51559e023ee488f91549dcb3ebc7808ee4a0273c048094eed9e023bb2721cf011c8537467808dd09c733c0471c4db79f7236da6dccfb91b713f567d78fd49c97392c7d78dc49bd33ebc7258de89d7f3ebc5384fa79f722c7284dd11f172137666ec8a2c9b97372c4fc4f1d9bb228ba74ccfaf14e941467d78a789f6f3ee458f4d0f9f722c8a8b8d11f17253dfe88f8b94a2ef372c4fb4d598fda18746f38e291ab235f47528f189f9b2d3c59a900f96d2403a67cccf91fed45264b591491f9935663f6861d1a72356432a91649fa71f8c0bf80f3211538a67318d3908ee429a69cc7ed0f9e34e26c8c7ed0fae398c8b28e790fd637d47308213052236427f6c07b1fd9405e88f8b3f16762d545b390331b46405c7148b931a9e3f4a79bc1091ce93a160c38deaa0231fb45ef8c5f1c413b0676089eaa01f2d2c710d11f1c4144960338170a09304248244e2196ca38828b4c3ab22d242da6efcddf0fbd3f6e7ed87e89c97376472591250fc2403c8088a34a24b37648c78e4a9bb3372c6ec89f7224a1f7c7428f37140144966e58dd913ee3a147cc8a029f5f3ebc89287dc9f733ee43f491771efe1faa725ca2d1c95372e6e58f01935e3a944d64d5b8caa364a7bfcf7f1ab61f5a6c8d06118ee3642717cc6b20e9469e7529162a1db3e5436d8d8aa36335f433f91b09c0b018c77e4fcd892a1f828cdcb3f16a62d545a2919b16713f4638d87f8a07f40fc7e88be31f99447e5c78e8117193be63f687e90cbe162477c4d9ba27a411c7544ccf9cfe1d54793509d9a3a4272774ceff0aca3b7a8b5c18f22d5457617e832922b93d267a487d8a3431fcc36d8ffb9ff61fca6b4cd692342364a7e9cb351fa62d445b14ef59fea3bd282fc6530fd9446688c905ea24318748314e4583c6422a89dc7ed0f9a4592694c7f30fa2371e3328f2ca12b1f846359094a253099c3fb4c9b99361fca80cc7f30d924062684c6db1e6542461938d34a22f1f6c0be91169e9707dc7a587df0b4a1fd2698c7db007234c284bc7e90b5a425c8488d0907e244a2740ce811b8d41260338f1699e719a43f64efd82fe3c5a822c7db03064112887c7ed0fa6) (q (ReplayFast.packedGroup 6 0x39ec2c68df10db635f41d5883922d21da40408f1d1ee641b26bece7b0db63ad43ee87e30fbe37943eb83f5153216345798a811c9637c47e18d7d0fea40b47e587470e9203cc74280810fc22afc7708d2f20ae1e4c7788eff1e46044c5008e011b7205fc83b853f0a763ec47758a351e3a37648bb913d1ca2283c8288a291522393c7778e9920422a346df8ebb1a1e40246de8fb7167e407c1d983b506961ce461e8c311cce1fb45ef8f131ed63f148a48c5f0ea21a4c7318691221a3eb484f8d2b130a3e1c80a8e3b1c7247447208ce3203a37dc80d8e4d1faa3afc81c8a89205e40f481b8ed51b763eac7d38b3b1b6e2d545a88b6920663dfc81f87eb16de376c771503f8fc244948dd916d0922431a700c53d1c01426e2c987e09cf73ad43ee87db021239ea8b8cdbf1a1d38865a58e20a13f427c3eb4e539d2e405a6b3c7ed0cc213048874da39be20eb43fa90050fd93c863ed86db1e4145264b490012291403665a901a9b9b407471c8f879f0e37348064e498cb23922805d00b1b46359c5b34d6d8fd62dc46b65185a30a364c49b846d127137c61d78df10fe939565128fb29dc736dc7718b5116ca2d7c72a8e5322e2426c81f4faf967e36ec80f8fae9af71fcc3698d7b1e653d2e3ed86db1ad5392633e8e489afb1f8c1da8d7c9aeb36ac6ba4d7d9afa37c47a587f31cee1f7c3f6866522f2401289bc7dd2116399489e9055226d39de73b8f731e9644b43f9858d1afa37c43f18fd30fba379c69483ad07661fb4332912f1d2a3ac43f491b10fae112422c90491f7d44be3f987ed0cca3f4c6f387dd225e3dcc2c68eb51abe1d1c6978dd51dc237cc7f78de51bae061c3eb8449216e1b8c6cd87e8a16f1fb43eb84491cc61f843c988531fa61f7408987f30cca379c8978f731cce42dc83b8fbf1d7a1d4469f9163214e3a9425f84c71d0241fc796913d0a823dac2a18ded1b0a352c86e90c70e4a33ec24a8db30ff246ec7978d9519ee1fac0b48e31212d34a63f18f4b1cee44b46be8df10fe61b6c7e987dd0b1a379c3f68d291d6a357c6f98de5030e1f5c3f084490f2638a2733c7f30cae399a714cf730fe61fb43328e63216e1d4c75e8e2922c61cd4752908b227a07c47b54f2d9fa61f743f987ed0cca379c7968df3030e164c3f04e779e961fcc73b86650fd939de8968e770fbe1fcc6be87551be245e48e64e779e961fcc73b86650fd939de7a58fd31bce1f743f1912f225a1fcc2c68d7d1be241b436d86e30fd20eb41d988370fda46c43eb844908b2366c7588e7720933af479d91631d4a46e26cdc7ed1cc63e543b38ee11be6366c08981870fc21e4c7bb8ded20fe4124752913b0fd546c63ee811123623b8470381870fc21e4c63f8d511d3a43ba836c7f31e5a3c8c77051798fc63d2c6af912d1afa1f7c6f890f11fa61f746f38df322f244f46fc4d7d8fc60eb43fa4ed58fc22afc80790371da93c76079908a9caf3e5437190490fd13d2e7a587f3076a1f8a78dd0431e3542e63c786f30f6132be37a87011b2d3d2e2598f4b0fc603cc65790b90fba395c6f891b91e3a379c68b8fc70f6235f483681cd20fd3d2e3f180f321721f7472b8df11e3a44b46f38eb51abe1d1c6f98e8522f23d2c83f51798fbe16143aa8df122f645e43f68e63075a3aa285cc7e301e620dc85c4e138dc6197c3c64caf87661f8a78ec7e31e3a0ed43f94f1d8fc60ed478e87e11cae1e4c3f180f31a2e0e8c25985910fba32bc709839d1da20e7c87491b91f8640b45408593146a30f45798985157e25448968de718623f1463c8c1b106e41fc8c087ed17be317c6458eb51abe1d1c6f98dd51dc237946418a0102261f5c8a98e0b2056428c0d681af1de62a643f58efd065240c43b5912298f33c743f08e570f261f8c0798d17074612cc2c887dd195e384c1ce8ed1073e43a48dc8593225a379c41b907f0696460487787ed0fae322c75a8d5f0e8e37cc7708c831c1606b48918ef30ed61fac7dc8f13224a31e4389916c9c171f843ef8e0b0eaa36947dc51238fba43bc3eb80f30fc206b40f68ff31de6473c77a87eb0fd246ec892912322da339c6388158995f32bc65b91329e3b0ecc3f14efd9dfa47446e58a0f1e3a39448288a911dde40846df8d0f1c963bc46dc8d13200237046e88eed1c86338c7168a2b1c9a393c75f8e99151e2a2475d903d201240dc6de8dbb1f6e3e9c59f8b3b203e2d5476c902f20723f5480d9013143a286c0ab8ec09cef1fcc6c98e771ee937c63e38df0a2d745ac3ee4f718dbe0fec8bf4f4d9e9a3dc272bc7f5075a1f8a819d0331cae359c5b1504984da0ca41ac51218cfe4482896c7e307661f8c1da912c99171f8c68b80f31f8e31ec3d8512da25a1f8c3ed8de70fe6322c259904910d2164c3f09131075a1fd43f6866518ea3ad46af87ab0f4234cc3eb84491cc6458c7f38ea520fd31d63f98de70966164c3f091310fda1fd48028f830fbd44c63ee87e31a2e03cc7e391311afa32bc6a88eb51be634cc0ea8c750fae46ec79787e91bba380a898c7e301e644c483681d501860734703908b027202bc64e8ca8a0931f8c3f98c8b225a1f743ed8de71baa05ec1d690490fea1fb43f5867f2322199480287df1f061f8463f8e9d191243bc75287d722b242928c8c7e31a2e46447c850ed9c7647426b6cd6d202d3bf68208efc9df3) (ReplayFast.packedGroup 6 0x35da8e3c7d90fbe078c2ca87e0a22b3b9c1008203107237c43ec8c1b076a1fb45ef91151f5a1f7a88ac7d91f5a44f488a8d170fe61f648e3874b0e921d1c6b48feb8fba16543f081091fd535a654b87f51a2e3f1c3f987551d521a348c28f8d15021f743ec8c5f205a30c461e8fc512a22bcc4c187db140216147cc8d6909da36147dd8a1d0b3616548158a350fc22b0482880892396392a8e3c6811f8e1fcc3fa913d238e31b46a885950fbe3a748d985990fc21d5476487dd02123c6a773c8390fea0804101913d1be21f6475a8ee7222a0ed46d187f30fda345c3aa91c70d023f1c7c2859518da35442cc8d870fc23a743ee81cb1f423c6e3ed8585203247346bd8f479b863a32684c7f30b0a3422636c8610f613b9e3ef91c70fb1394e3f58b711ca53e0e3ee87db02123e0c0528ee69ea338848154ee79f423b9c85d81511ea138b682090ed13e6282c5128e2d231e32d463687e09c432cf459a8b531c41353e5a88b4f1a9e2cd27b2c7ed0cb23d92639cc730fc1461e88690ed1c8228a472789f3141628947d98a8f1d7640a454b8a8b1faa428c8c34e5b8fc22b048c78e5a9e2f04440318f16a0d7111c8354e4ba08243b47208a291c9e2a3475d900922ca27cc5058a251f662a2481e90371eb62cec6ec8a911dde40848b88e4b204a36e459f901f2336402c6508ed91e8e3c6a635cc6b12d132e61788cb9224d3ed682a8fb4a193411c3ec4dd19ce63e6a751c7eb0d123a8a7bdcddd08323dea811c45d1c91466e59f919aa30f461c80d4e3da2ee28a47278a8d1d7641048218e3d13e6282c5128fb3151240f48119165206e3d6c59d8c5f0f76398c60a909f1ba144a613891289d97444414a8ecaa01b184c854503ba07a40ec54c8fd51f324032698c7db021634c283dc7db09ea0fbc83d4e0d9946383275cc7db0b063ae48644cb999723d026e8d02b1ba244627e1c7c71bf939660e98172a05b40b472c4f41863e39d274fc7471d3d38366618e0d1e8237fa72cce591be23f0a6e4d1111b91414673281c720fd3f067e087dc9e0b3a0478250478fc603cc3f1904702fe420282ed1531b2a394c81550c9a1921f6a7a6c7eb0fb63d341f9905ca26b09b41af50c9a19244d26e3c7f30b1a371a765cecb0fd1372674090629e4f446c7935111a222372280ecded1f093dee7398f7a9ca30d740b383549bb337647284dcb9b962842720cdcb141d45de8bb8a0e9c7338e47204dd19ba24072728ce5120a1393e7278e989c7b38f48e84da19eca36826adc8791ab533160ce8cc49ee33dc43ed4e578db6395a878c7c721e13f36740862a9ee73dcc2a04da3876a368a67cccf90fe54176208905c99431fa45a38ca11f9939565448a0b1ca936fe7258dd91ca2414454890251b72372c5078a291c9e3a645469027204236fc6878ebb201236f47db8b3f203e2d4c8058cb9228e3b0459c89f3169e282c5b49011144a2d2c7268d0b16693c967928dcca08f1f8c82383ad0fe9411e3f1817f208e1f743f191b9010244ac6f88f1f19161fb28dcc0f31be246e2823c7e3076a1f8c07987ed22561f8c1d987dd1be240143ef8837211646e482387b1010231ea8cdcb5323362d1a895d12b0fe60ed43f14f4d8fd63d348434e7b9dfe042483b512b8fc60eb43ee87e322563ad40408e6520aa39ec6f887f51d0a1f7c2c287550e8e1d241d98df91a2e44f47e381c71bbe3e347c98d8f218d3a1675a87e3225603cc7428ef51fe605fc78e4e85a2563ad43ee8e850fc21fd473d87e3010239946f287d71d221e4c0798df11e260ed441b8df91d661fb489e81ad1de616543f583291e9235d46974f139e261dfc618876b22563ad43ee8e85157e1f848518df11f8640b43fa87e30102415c5008e6520aa3b7c08181131bca1f5c079895115e639ec5408c1b076620dc6fc9153187a1fb45ef913d208e06b40d587470e923f1462f8fb9239e3bcc4f48fb1205616542c99001213e1fa45a287eb16e2261451a915506523ab481f4f138fda44ac75a87dd1d0a1f843fa8e7b0fc602047328de50fae1e4c0798df10e921d1c3b59055106e0d2c6fc85950b26460478981ad1f721c4c779903f0fd544ae73d87e3075a44ac3f688370e92163475a80f30fea1d543f187dd1be2422c89e8e8b010239940d791369d171fd42308f7d1cc63a2a6efd055035e377a895ce7b0b1a2bcc3f18eb51502392c3ee8df11f861f7c54c8de522561f5c1fa8d7d18360eb41d983b5106e1fd48168c3d18621fb45ef8c5f1f8a1d1c3a486651d6603cc74280811bd63c743f08abf1dc2415c63d8ee9035644f4823900f1de2044c84d8a011f5a27a46ec8db922a628d44c2917720563944507905114522a447278eef1d3240845468dbf1d76343c8048dbd1f6e2cfc80f8e670ece40c47898d531aaa400484f9151221a3e1c72b8e3b1c721fac5b791d11c82338c80e8e6f206a376c7444e679502392c55f8ef11b721f848078dd91ca241445488eef204236fc6878a0122ee283c5148e4f1d322a3475d90091b7a3edc59f901f0fda1fd462f8bdf0fae1f746f88e6720da41dc8a48d3f221a38ec8e889f3141628947268ebf151240f476a901d1c723e1c7928dc11c4e427c6cb8cf10782458c73184bf098e3f447b54d2f8fc21d243a38d2f2376426c892903f22da46546c94eb38ea23aca6bec7e30fba)))) (q (q (ReplayFast.packedGroup 6 0x44f40f187df1f8640142c38f951d6a1e843a48f7d08fa46f46cf8fd69bfb1f648c587f50fda13043e487f30cca3a0c43090a50d1e41ac6df85990fba1f8c6fe8f951ea63ad43bb87491ace1f7c7be847d2116367c7eb91569acf1f646df90c90fc2359c7224f53a1921f843ec85990fba36fc3f6918b0fea1f2480287df1c8a061c6fe8f530fb6042485a4f538fe6219c7a9914aa16b1f642cc87dd0fda462c3fa87c9200a1f7c86487e11b7e39140c3914e9bfb1fb43ec84c123161fd43e488610fe619948528dbf0b3243243f0901b1bfa42d43ef8e451ace31b46e38e9d1f05359e2cc87dd21921f840c380a91be53b266df87ed23161fd43e487d90b321f7443090c90fc2406c76484c11ace3eb433287eb214a418c78b873d0e6e1d0c3a087d71ba23b6c7e187df030e42d46368eb51f023d3c77f8f20a16b1fb48c587f50f921e843d990b49ba31fb43ec84c123161fd43e488610cca429486487e10fc6078c7c787df0f421ecc2c3878c9acf1f647648d670fd21fb4260918b0fea1f2443087e30fe63b6c1da913d1ba21e8c7e387910f1e43dc85f87371e5143de3f187d90fe6359c3f483b521ed42fe3f190c90fc21f642cc87dd1db6078c3ef913d1ace1fa417e83b50fda13048c587f50f9239fc85f8d391a2244848b78d189a731f648c587f50fda1a3c8358e7f0fc643243f085990fba406c76d81e30fbe44f46b387e905fa0ed48c484c11b7e21841b2836306fa346432e869b1efa34e479b8cd919ae33447bd91350fd6413c0888d311c6a160c6f19074a09f1fac3ef87d90fae367c20a91ab20ea413c77f8d1f1b023d7c85e4f7b869a02ac8614f378fb21f847398f37063e0ca46ca87eb0206063c7bd909520e93cde7398f371cea3d8c0b887db1dfe1f5c6ee83f5235534663ec8d670fd21fb42608dbf23161fd43e485990fba218486487e1203644848318d190fd61d0c3a08f1706521f5c1af8fc919a23cda6e8c7f31ba23e2c3f982fd0fda130467c91d31d6a418c39e8c6c9ba31fb4260872f0e6e31b48318eb51a213b266df87ed23161fd43e487d90b321f7443090c90fc2406c3f18d171e6a3b246e88db323123b6c17383b51d4a078c0e381cb0fbe47243eb91c71faa1fa4751910f1bf60ca47cd8fdf1f423bfc39c8f709fab0ed414a8d791e7e43dc6678fdf0e5e3f528e3c7e31b660ed486487e10fda462c3fa87c91a2e3cd46df87d90b32471c7654db3a03643243f087d90b3221843f6918b0fea1f246df8d171d92374479a87dd0fc61fcc8e38ecb069e0d2c1a88db302e63d8c7d08eff0fae1f6c7a586db0de61c4485c8f8f0e92422c7528f5723463ea40c387df234216147b78f8d20f61a6c3498e630b421d1429f918c9f533ad43ee90c91be63ea47aa80a7194936ce80d90c90fc21f642cc87ed23161fd43e48dbf1a2e3cd43f991c71d960d441a788611d9237443ee87e3028e053c0e981cb21163a9407a80f123461fa47d28d791b6637cc6368d090df645143f580a1013e3f6a6d9c0a7014a430a764c7dd02260c8c76481731d4a074c0e58f5d1c0e422476d8cbd1986029c05283510fe6468c7884dd1a1921f843f6918b0fea1f2468b8f351b7e1f642cc87dd203639cc6e887f3238e3b2c1a58f371cea3bfc0818d951b663d2e3ed901b1b7e43243f087d90b321fb48c587f50f921fcc68b8f35238e3b2c1a581711bba3d8c3eb87dd10c21f8c7a58c6d1a121cf439787df1f1e061c72290cb1d4a418c7f18f450cb6424c7ff4f4ba03636fc86487e10fb216643f6918b0fea1f2468b8f35238e3b2c1a581711bba3d8c3eb87dd0fc6218475a8df10e92422c7528f4b030e3f048658de7011238ba7a5c7f51eae1fb43ef87550b0a3a4c7a5907b1aee14ec29f87431ca53b2e68b8f350fc642247f481c71f1e1f7c8e4872f0e661ce438887d718da35ac75a8fea9ba343243f087ed23161fd43e48d171e6a1f642cc87e31b7e218480d91891db60ed4752913d03c6071c3ef91c90fae37443f58ea30df63b2c89087e918da1df417e8eb5218137468e487d71ce63cd43fa87ed0fba1f641948dd11e6e05c477f81031bba3654670901718da3ad47328de720ea44d43f48f650c463cf468e8d38a26b0bf489a50178e5e1cfc7c68f8b1ee243dc3f44d098fe61d546844e459c8a1f8a72ace391caa40ea729c5a3231a34e27abc7ed0c2e3d5a8bbcac10fc2463c8bb8a291c9e2a3475d900922ca2cec6ec8a911dde40848b8919b1bd240946dc8b3f203e402c79a8b710fd6394c80b8d6d223a385c5ae8b5b1cb60e7c1218cb521ca410c7c389371272389c0498e08a2c345847cd4fad8fda130433291209b7f05fc3f14ecf94021f6c3f0918f15823b3c88690ed1b7e3aaa8c5d0c90fc21f8c0f4918a9dcf43243f0901b0fc6381c0e9817f1f35471e3a386f718d93ae63ee811306c63b7a7e4c7db07ea3f2475c4fffa16641d28b7d16f0fd538967128edca37b1f747ae905503863e4c8de8174a19316542c890c8a037166c2cb90c89fab3ad468483610f6140e66a78ed91c4240bc81c8fd52036287450d815502923db2635cc6b12d53c2e78587211ffd37c63f68df11a2e3f1c3ec911510721fd48e38ee7227a3eb42cc8feb0fb635a46c28f0f0e8e0ed43f94d859be23e341da87f29ad31fd46f884ed076a1fcc3a487550b0a) (q (ReplayFast.packedGroup 6 0x1f8c7528de11be241fa8b1c3291a2e1fb43f191631e0a46ac7b38ddd076a37c47238ffb238a422a8c0c7d90b321f743f18dfd203643243f087ed23161fd43e48d171e6a31b475a8e371bce25447648c1b187a36fc62f902d17be2bcc5608a35231e37646f48a81152240946dc8861130644f48c08edb21123a9407a80f10fe630c43a487471f8a3ba404d80a5010a0224053893718d6410482190ed1c72372c5148e4f151a409c81091711c661fac5b89161022604240cd91530fb628048158e55141640dc5128f5b1f662a24814900922ca466c59f8b3b203e3b6482e8d6d201640bc8a28fed1f3236ac6508ee5213e444a719c7d7126e44f43f08f350fba1f6451a8e33082a41d47388d27021233747ae834903a63e82693c7f50eaa1f5c3ec841520ea38cc5ef87ed13061f843ed8d270b0a187c1f98d712152398c6b791ab1a3e3bfc2808f4f215539c63ee87e10fbe061c7a78c73228a39c266ec7e91c6e1f7408483031eba3374861814503a6336c72e8fa09a4f349c56087e1231e37645408a91208243b463590431c72372c5148e4f151a409c81091711bd240946dc8b471c561fa43eb87dd1c6e1fd462f87db14023e6472a9187206e40247ad91651676353c8cd8f51152e392c71e902b09c23eea7a8c7dd0fc2061c7a78c730226051c0a791531eda3d4271ec7f50b423764548904121da410c71c8dcb1452393c5469027204245c46f490251b722d1c71587d7082a317c7258e3d20563dbc609915306860d147858113211a3b5a774d18b205a30f480d87d90b321f743f1913d1db630c47e290c90fc21fb43fa87c91bfa345c79a8c6d0fe61d246df91811d4a3ad471b8de712a23b2460d8c5f17be2bcc5608a35231e37646f48a81152240946dc8861130647247328fc11dbe415c77487d7032207543ef8a9702261f6c50089691cd63e642d08eef22a643b44f99187204240ac505900922e228948b28fb323362cfc544901f207a40dc7ad8b3b1a9e45dc76c900d1c66105472d8b4720ea32d47109043165a46146768fe30c3e464a6f3d0c90fc21fb48c587f50f9237f468b8f350fb216643ee87e31d9236fc430901b1bce129c25591c90fae113422e91631cc642a465f8d61227a3b6c3f99093214235146c48f3b1d6a37543b4877b0e8e37cc3ba8fc11dd21f6c7bb90550fbe350c6c68d6b0b463a4c6868f73215641dc2a38ceb220e358c7e64d898fb2129c86487e10fda462c3fa87c91bfa345c79a8861203616646df87dd0fc6379c8e487d7089a117473184ab1ac244f476d87f3212642848168c3d18623f148548e81197e25ac8b589511d92306c62f8bdf1502260c8c78a351d3a17d46c487eb1dce3bfc089810922a640ac6ca83591bda33847b78cc51f821f7a6caca010fb62dc43f58d450fc644f45a387e90fae2b045798f9505d236546728e97223e37041e68cfd1c3e436c885862d0b523f346808d031a1a45fc2d34d618fb221843f6918b0fea1f24255901b21921f842cc8dbf1bfa345c3ee87e31bce47243eb844d08ba398c65f87e921523a048b1916b094e3cd46b08ea91a3639fc6d690a11ed60bcc17482fd1b2a1fcc18f8ce51fce1d543b487df209631b47e08c9f194617d48344f6b8fda462c3fa87c921921f846fe8d171e6a1f6480d85991b7e379c8e487d7089a11747318ea91cfe218425591631ac2346c8888f6b1e763ad43b490849ed71f6425390c90fc21fb48c587f50f9237f468b8f3510c2406c2cc8dbf0fba379c8e487d7089a117473184ab22c6358468d90a11ed642a4740916b1d923a742fa83590fd637b40898ee6a3933cd43ee811123923b7c0e98eb502e63a746364dfd9d9236fc8c587f50fda1f642cc87dd21921f843f184c11bfa0ed476d8fe9227a1f7c7f78e831a22444432e86550cc20d8c3f482fd1b16333c3f58e8f0f22356c8358cd09d1f1fd43e48e8f1f0a3a7438091511a6933463f68e8319a21a6c8c590c90fc21f642cc87dd1b7e1f8c6fe83b51fd21f7c80d8edb227a1fd43e4865d222219843f482fd199e3a2c8e98ec91b1634441b18365098221843d18fc70f1e3cdc66c904f08f63ed48e44cd18fc61f642cc87dd1bfa0ed474187ed0cc21fa417e91d323161fd488890c90fc236fc7f487df199e34441b183650cba406c76d913d09823b243e4886121523aa47408fc706aa334479b500d8fda1a448064e839fde43243f087d90b321f746df87e31bfa0ed47f487df20363b6c89e91890fda1304764918b0fea1f2443090631d023a0c05680a90156453c8b59045197239b47938c6d21e245ea741c7d923161fd43f684c10f923a0c43090a50d1e41ac7f790c90fc216643ee8dbf0fc637f41da8fe90fbe3b2408881090fae1f6c2c183f508fa3df48118e249fdf43243f087d90b321f746df87e31bfa0ed47f487df20363b6c3f684c11d92462c3fa87c910c23ad46888fef1c6e42948318e81237a446c7ca8d491971446e88d90829a931a4c6a484c11dfe044408487d70fb63f742c183f51a1a11f473d8f97081641ca8ded18b0fea1fb43ec84c10f923a0c80d87e30b321f7475a8fef0f421f7c89e8dbf10c243243f085870eaa1de43a48d77237a3df40848f2308fa141c3ed4dfd8fda1f642608dbf23161fd43e485990fba218486487e120361f8c3f98665214a3a0c347906b1bfa) (ReplayFast.packedGroup 6 0x3c407a87ed0fea317c3e48bdf1bd240946dc8f2b0eaa3e642c291cd1c5a326c32d8fb30fd22d1c6358d7b151238ac8219187028e053c81d90091eda40dc8b28b391eb6466c8054f2b8fb216643ee907d02121f6c8e4819b022637f46df8ec92102026c63687a90fda462c3fa87c921921f8479591451cfe39cc8e6865b1af541f66fe87d90b321f748e480850fae36fc76487e32102029c052809b011231b43d48e9d1d4a03c407a8de70fda462c3fa87c91a2e218486487e1203641f40b99075028e053c0a981d303963d7476d87f31cea36bc65e8cc32176445c7958ed31cfe473432f87e91d8e3c446329128a22f1fcc3f687c90eaa161488b8c9b1e6640643f4915b1cd21fac7f186f5195e330474984e10aae427273ac7f302e6053c0a3816d1cea37fc8a2836d0eaa438c8678edf0b0a473464d8f330fd23e547d28ef89dbf1f6c17590baa22f1fcc811865b0fd2473488b51c998da3a743ec85990fba37f43f6918b0fea1f2468b8dbf21921f8480d91c91dbe396470351c98fda1f6480d90c90fc216648c587f50f9236fc6fe8d170fba1f8c8e487d718da1ea48869023168e1fa46d4916b1d3a3b2460d8c3d205a2a044c18a3515e6044c0848edd22a61f6c1368f67076a44543f98c311f82196c7e28e59239a40ac73f87550fbe2a64767904aa21b406c86487e10fb216643f6918b0fea1f246df8dfd1a2e1f743f191c90fae45ac6368e9d1d9242047528951183630f462f902d17be2a044308983231e2b0451a8af3221a1fcc61983b51db63ae47e28fe91ece071c0e5915320561f7c54b8e811cca381c7a1817121523f8c1b28eff0fb628046ee8e63230a3e648d583fb1c95443680d87d90b3243243f087dd0fc637f48b58c6d1d3a1fb48c587f50f92345c79a8ec91b7e3f0472c8e07022644341da8edb070244461ad8ded1f1d443680d87d90b3243243f087dd0fc637f48b58dbf0fda462c3fa87c91a2e31b474e8fc11cb2381c08991531e8628043ed91c90f523b2484080f101ea306c61e8c5f205a2f7c5408983146a2bcc6188fc5205635ec0a38151029e39cc0eb8969221a1d542c291cd19363ccc88887e91f2a3e9466391971fb63834763510d95821f848c78dd9152244348768e411452393c5469027204245c44a88de9204a36e43ef8a9921463b0475d90432012395465a9165206e396c7d74d7b98da3a746df8ec91bfa1f643f190811d4a379c3f6918b0fea1f2443090c90fc2406c0b88ddd20ea35ec3ef81e318e6432c64a8c8e9af7379c3ec88611b7e3b246fe87e321023a9480d8c6d1d3a05c46ee90750f521fb48c587f50f9243243f087550b0a47346bd901920be42cc865913d03c646cc7a34e59833a39627e0d01b21921f843ec85990fda462c3fa87c91b7e37f468b87dd0fc647248b58c6d0f523b2484080f101ea254460d8c3d18be40b45ef8af3158228d48c78dd91bd22a0454890251b72260c7328fc11dbe415c0c881c703aa1f7c54b81130fb6280476d89691cd61d5477791531f32161461890ed204227cc8c38c9b20323f148b88a0b20121fa45a3902b144a45947158fb323362a2481e90371eb645dc59d8caf1e4a40e2636cde721921f843f6918b0fea1f246fe8d171e6a1f642cc87dd1b7e218480d8c6d1d6a46047828e39239239947e090570fae41540e387df0fb63b6c3f987490eaa3e342c28ea91a9a35dc7c986931cc641d48cc840f1f2d38e63f68dbf1bfa1f642cc87e321921f848c587f50f92345c79a8c6d1e0a3ad471b8ec9210221840538e390e92355c3f99063076a3a048608ff722ba0bc48a683569c7337f46df8ec90fb216643ee87e32102026c49b80890fda43243f0918b0fea1f2468b8f3518da3c1480d8eb51c6e254460d8c3d18be40b45ef8af3158228d48c78dd91bd22a0454890251b7221844c18c6b221a43b48218e391b9628a47278a8d204e40848b88df121123fa40e38feb0fbe2a5c7ae87db14023aec0898f991caa40248a98cb5206e459472d8f5b23362cfc59d901f1db240ac7e28c3118661df47c790631bda3a04728915d06ad37c66fe87d90b321f7404287d70fda36fc3f190c90fc2462c3fa87c91a2e3cd46368f0523023ad46f3886120360ed43f98df120aa061c0cd81d30fbe458483e817323ae41d41a387e91f2616146bc4df1a31640b461e87e3076a30c47e287f31bfa43243f087ed0fea1f2468b8f350fb231b46f88af31582406c51a918f1bb216645408a9113061f740448c6b221a43b44a88dbf1d92420404d8937208638e46e58a291c9e2a34813902122e202143eb8eb51c6e306c62f8bdf1bd240946dc88611eba044c08491530fb628048158e55141640dc5128f5b1f662a24814900922ca466c59f8b3b203e402c8eb83fb2039402e8058d4f0fc21fa45a38ca11c423fb48a38eaaa03b406c8c587ed0fea1f246df90c90fc237f468b8f350fb231b42cc87dd1d6a38dc8c08f5d022604243ed901d15e62b0451a918f1bb22a045488983011231ac88690ed12a23b24840809b126e410c71c8dcb1452393c5469027204245c46f490251b7228045058a251f662a24814900922ca2cfc80f8e55206e3d6c77f80851e0a21846c19162a03b1d9c80e8e569b071f5c3fa87ed0fb2197c3b487e9168e3a346c191ab082a2dc2840c7e320fe44548404f058fb2))) (q (ReplayFast.packedGroup 4 0x16643ee886121921f843f183b31fd237843ef8755211244f47c78f951b421fa46bc8d090b0a47348488f3320323a3438e86d31b8536863f6865f1b413e567ca8fa31e66197c2c28e1098bf36fc3f6918b0fea317c3e4902d17be1f642cc8a810fba260c80d90c90fc2463c5608a3515e61f8c61e8ec9183637f44a88d171e6a420463687a923920214044809b0fae24dc83e8103022604240cd91530fb6280474e8ea51db630c46ec8fc503c6072c81587df152e35ec7cc90231c953b6e3f183b51db60bf47f48fe71f1e1fa43ef87b90b0a384a752ce9d20361f642cc87dd20fa04243ed91c9033e044c0818eff1bfa02143eb8dbf1d921f8c84080a718da1ea47528de721921f843f6918b0fea1f2468b8f3510c21fcc1da8edb05fa0b9c7fb87e91c8e3cc472483fb1bba435a74ec7d90b321f748e4907d033e36fc7648dfd0fc642040538e9d0fe60ed48604e9d8fb216643ee907d0226040c6368e9d21921f843f6918b0fea1f246fe8d171e6a3b246df87e3222a3b6c6ec5115a22a44426ecc7d90b321f7480d907d0206044c8a98ec91836462c8168c3d18623f148158af321922b0451a87e1231e37645408a91130637f44a88dbf0fc642048e4809b126e41048768109140239045148e4f151a409c81091710fb6066c0448c6d0f52) (q (ReplayFast.packedGroup 3 0x1f743f983b106c21fb46df8de121921f847f487df211244f480d8fa11d4e3bfc08887d71ee2044c3ed83271c6e1ebc3d687f50f9221848eb9023197e0fec73191ab1bba32047238dc905ce3fc27b8c7ed0fea1f247b88f8b19f23fdc3f48ff5221d3dc639c8f711e7e1fa27cacc5f0f5e1eb43d28dbf0fda462c3fa87c90fb216643ee886121921f8480d87e31f2a0ec41b08fe91bc2422471b87df1fce3e3c3aa8693064e3e843ed85851c261fa47538eff0222044c3eb8ded20e242447b091350e721fac74f8f4c9d4f3a9c0e18f9e9f430c9c3ee81091f42070c7534f9598be1eb43d28dbf0fda462c3fa87c90fb2) (ReplayFast.packedGroup 2 0xf950fc603cc86487e11f2a411c3f191891d0e41fa8c4c7f31f2a1f8c07991889f2b1f8c3ec85990fba3e543f98dbf18be0ec4844913d21921f847f487df20360d8471b87ed1bc21e948c587f50f923e847538eff0222044c3eb8f7123ae1fa467c8e152121475e3f187d92316317c3d28f950b32))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000001200000000000000000020001000000001100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000001200000000000000000020001000000001100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000001200000000000000000020001000000001100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 60, 96, 113, 189, 192, 253] 0x2000000000000001200000000000000000020001000000001100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j1.mp hpred)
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
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 96 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
