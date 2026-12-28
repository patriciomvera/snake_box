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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xb8569236)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xce12423807) (leaf 0x10d613266)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xe3dc024e)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1021c428831) (leaf 0x142854)) (leaf 0x4007e8fa1e83b06e07c)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xd159b244)) (leaf 0x1d22c4548a5)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x125643274)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0xf8dea25a)) (leaf 0x1be3446788f)) (.fork (.fork (leaf 0x12621c42883) (leaf 0x1706d929e)) (leaf 0x1021c420831))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xc357f2fc)) (leaf 0x1c22844c891)) (.fork (.fork (leaf 0xe214426811) (leaf 0x118e2a26c)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xefdd8256)) (leaf 0x1aa31442845)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x148860)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x12581a)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x13065927a)) (leaf 0x1181f7))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x131832)) (leaf 0x1f23646b899)) (.fork (.fork (leaf 0x15226444885) (leaf 0x18c711620)) (leaf 0x1fe3dc5f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(inc h 2 3 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 26 5 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 56 [64, 40, 24] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 9 4 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩,⟨⟨(up h 65 [66, 67, 73] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [24, 32, 56, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 5 4 (by decide))⟩,(up h 80 [76, 72, 112] (by decide))⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 18 2 (by decide))⟩,(up h 98 [106, 66, 34] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 36 5 (by decide))⟩,(bitC h 58 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨⟨(up h 68 [66, 76, 84] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0xbd5732e4)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11361f26a)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xe95cb252)) (leaf 0x1822fc5e8a1)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x1458da)) (leaf 0x2023f47c8c1)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xd5da4246)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x13c848)) (leaf 0x1fa3d45a875))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x12f82e)) (leaf 0x1b634c49853)) (.fork (.fork (leaf 0x14a25446885) (leaf 0x17e6f52a6)) (leaf 0x1021fc3c877))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xca58d240)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x11f637270)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf45e13c0)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x1fe2043f877) (leaf 0x1626bd296)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xdedb624c)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x13f84e)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x108e0a412)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x13a2344280d) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(prev h 3 6 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 28 3 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 10 6 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [126, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨⟨(up h 66 [70, 74, 82] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [59, 60, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 7 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 31 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 19 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 63 [64, 59, 127] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(inc h 13 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(prev h 25 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xbad6e238)) (leaf 0x16e2644b817)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x10fe18268)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xe6dc6250)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x145e84286)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0x123896)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x128e4a276)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xfb5ef25c)) (leaf 0x1c234466851)) (.fork (.fork (leaf 0x14621441803) (leaf 0x1776e72a2)) (leaf 0x1b634c2d853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xc6d8630a)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x11c63126e)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf1ddc3b6)) (leaf 0x1d236464849)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x15b6af55c)) (leaf 0x9211404805)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xdc5b1360)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x13365f27c)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x106605408)) (leaf 0x1f23846c899)) (.fork (.fork (leaf 0x13623c4688b) (leaf 0x2bb)) (leaf 0x2023fc7c8f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(inc h 3 1 (by decide))⟩,(up h 75 [76, 91, 11] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 27 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(inc h 42 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 34 4 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩,⟨⟨(up h 65 [66, 81, 1] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(prev h 6 4 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 18 6 (by decide))⟩,(up h 100 [108, 116, 36] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(prev h 48 7 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(prev h 12 5 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 37 4 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(prev h 24 5 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩,⟨⟨(up h 69 [70, 71, 77] (by decide)),(start h 5 (by decide))⟩,(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9204404805) (leaf 0xc057923a)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x11562326a)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xecdd2254)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x106a0b) (leaf 0x150e9a28c)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xd85a9248)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x12d6534a4)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x130830)) (leaf 0x1ee3646b8d3)) (.fork (.fork (leaf 0x2904a08c11021441004) (leaf 0x1857032aa)) (leaf 0x1822f45089d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xcdd94242)) (leaf 0x1131a7)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x12263d272)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x12d8aa)) (leaf 0x1da3446688d)) (.fork (.fork (leaf 0x1021fc3c871) (leaf 0x1696cb29a)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xe0dba24c)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x13a66d280)) (leaf 0x2023f4768bd))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x10ae0e41a)) (leaf 0x1fa3846e85d)) (.fork (leaf 0x1a626c4b893) (leaf 0xb55632c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 36] (by decide)),(inc h 4 5 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(inc h 28 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 45 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 11 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [78, 80, 94, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 8 4 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 32 5 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩,⟨⟨(up h 64 [63, 60, 56] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(inc h 13 7 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 39 4 (by decide))⟩,(up h 126 [128, 118, 94] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(prev h 25 7 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xb9d6c2d6)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xd212423845) (leaf 0x10e615266)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xe55c3250)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x142e7e284)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0xd259d338)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x13b846)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12e8ac)) (leaf 0x1c2344678c9)) (.fork (.fork (leaf 0x14622c42883) (leaf 0x173ee02a0)) (leaf 0xe21a428849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xc4581300)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x11a62d26e)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xf0dda3b2)) (leaf 0x1131c7)) (.fork (.fork (leaf 0xfe1ec3583b) (leaf 0x1576a754c)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xdb5af35c)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x13165b27a)) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x105603404)) (leaf 0x1f23646a899)) (.fork (.fork (leaf 0x1922a44c889) (leaf 0x2b3)) (leaf 0x1f23a46c8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 2 6 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 36 [35, 34, 52] (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 41 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(prev h 9 6 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩,⟨⟨(up h 65 [66, 69, 81] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [36, 40, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 5 6 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 18 4 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩,⟨⟨(up h 61 [63, 53, 29] (by decide)),(prev h 47 6 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 12 3 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 36 7 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 24 3 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨⟨(up h 68 [76, 84, 100] (by decide)),(start h 1 (by decide))⟩,(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xbe57523a)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11462126a)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xeb5cf252)) (leaf 0x1822f4588a1)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x14685c)) (leaf 0x54028)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x124898)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x12c6514a0)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xfedf625e)) (leaf 0x1aa34c62895)) (.fork (.fork (leaf 0x3105209411821441004) (leaf 0x181efc2a8)) (leaf 0x19231444885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x121812)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x139842)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xf55e33c4)) (leaf 0x1da334658c5)) (.fork (.fork (leaf 0x1fe1fc3d83f) (leaf 0x165ec4298)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0xdfdb824c)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x137e6827e)) (leaf 0x1fe3ec758db))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x109e0c416)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x340580a012223044010) (leaf 0xb3d60234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(inc h 4 1 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 28 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 16 7 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 35 4 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩,⟨⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 19 6 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩,⟨⟨(up h 63 [61, 31, 127] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(inc h 13 5 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 25 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0xbbd702de)) (leaf 0x16e25c43817)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x111e1c268)) (leaf 0x1c237c688a1))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0xe7dc838e)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x148e8a288)) (leaf 0x2023fc7e8c1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xd4da2246)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xea19431825) (leaf 0x129e4c276)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0xfc5f125c)) (leaf 0x3a03c0688ce19832048050)) (.fork (.fork (leaf 0x18a25442883) (leaf 0x17aeee2a4)) (leaf 0x1021e438869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x120810)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11de34466)) (leaf 0x1f23a454869))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xf35df258)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0x15eeb6294)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xdd5b3364)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0x13466127c)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x10760740c)) (leaf 0x1f236464859)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(prev h 3 3 (by decide))⟩,(up h 75 [67, 91, 11] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 27 7 (by decide))⟩,(up h 112 [111, 104, 80] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(prev h 15 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 43 5 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 34 6 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(inc h 21 6 (by decide))⟩,(low h 104 [103, 102, 100, 120, 72, 40] (by decide))⟩,⟨⟨(up h 66 [65, 74, 98] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [52, 56, 60, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 31 3 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 19 2 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 12 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 37 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(prev h 24 7 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x11e88c)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xe21442784d) (leaf 0x116e2626c)) (leaf 0x1ea3b4728e3))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xee5d5254)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x153ea028e)) (leaf 0x70060)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xd95ab248)) (leaf 0x16e2cc49833)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x13d8ca)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1025fd260)) (leaf 0x1ee35c69897)) (.fork (.fork (leaf 0x18e25c47887) (leaf 0x15787e)) (leaf 0x1f23a45c8a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x122814)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x13a8c4)) (leaf 0x3d83c0768ea1c83305606c))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1021f438841) (leaf 0x16ced229c)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xe1dbc24e)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0x1021c436851) (leaf 0x13be704de)) (leaf 0x1fa3d45e87d))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x10c611266)) (leaf 0x1c237c6d89f)) (.fork (leaf 0x1a62cc49883) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 29 3 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 47 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 11 6 (by decide))⟩,(up h 89 [91, 73, 25] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [84, 92, 116, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 64 [62, 56, 32] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 14 2 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 56 [54, 64, 40] (by decide)),(prev h 39 7 (by decide))⟩,(up h 126 [122, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xb8d6a2d2)) (leaf 0x114195)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x10de14266)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x128820)) (leaf 0x1fa3045e8ad)) (.fork (.fork (leaf 0x1e220438831) (leaf 0x141e7c284)) (leaf 0x1fe3ec778df)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xd1d9c336)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x126645274)) (leaf 0x1fe3bc758cf))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xf95eb25a)) (leaf 0x1de33c6588f)) (.fork (.fork (leaf 0x10e21441803) (leaf 0x1508f0)) (leaf 0xa213424845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xc3d802fe)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x1378be)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xf05d93b0)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x156ea6290)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xdadae24a)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x130e5a27a)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x104e02262)) (leaf 0x1f23846c8d5)) (.fork (.fork (leaf 0x1922a444885) (leaf 0x18ff182b0)) (leaf 0x1fa3ec5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(prev h 2 4 (by decide))⟩,(bitC h 9 1 3 (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 26 6 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩,⟨⟨(up h 56 [64, 24, 120] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(prev h 9 5 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(inc h 33 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨⟨(up h 65 [66, 67, 1] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 5 5 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(prev h 18 3 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(inc h 47 5 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(inc h 12 2 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 36 6 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩,⟨⟨(up h 68 [66, 84, 100] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [93, 94, 125, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x11d80a)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0xba1442684b) (leaf 0x113e2026a)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xea5cd252)) (leaf 0x1822f45c8b1)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x14ce9228a)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xd65a5246)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x12be50278)) (leaf 0x1181f5))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xfddf425e)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x14a25442805) (leaf 0x1548f8)) (leaf 0x13225444885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xcb58f240)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x11fe38270)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xf4de23c2)) (leaf 0x3943a86d0ce19832c6108a)) (.fork (.fork (leaf 0x1021fc2f83f) (leaf 0x14c8e8)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xdf5b724c)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x136e6627e)) (leaf 0x1fa3ec758db))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x10960b414)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x11e22c4380f) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 38 [37, 40, 46] (by decide)),(inc h 28 4 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [94, 92, 88] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 44 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(inc h 10 7 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 35 3 (by decide))⟩,(bitC h 57 1 5 (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 22 2 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 66 [74, 82, 2] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [66, 68, 74, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(inc h 7 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 31 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(prev h 19 5 (by decide))⟩,(low h 101 [102, 103, 97, 109, 117, 69] (by decide))⟩,⟨⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 13 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(inc h 38 4 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(prev h 25 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 71 [69, 67, 7] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xbb56f2dc)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x110e1a268)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0xe75c738c)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x144858)) (leaf 0x2023fc7e8f9)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xd45a1246)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x12964b276)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x16e0dc19817) (leaf 0xfbdf025c)) (leaf 0x1c234464891)) (.fork (.fork (leaf 0x12a23442883) (leaf 0x1528f4)) (leaf 0x1ce38c33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xc7d8830e)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11d633270)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12c828)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x1021f43a85d) (leaf 0x14a8e4)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xdcdb2362)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x133e6027c)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x106e0640a)) (leaf 0x1c23644c859)) (.fork (.fork (leaf 0x13623c45883) (leaf 0x2bf)) (leaf 0x119882))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(prev h 3 2 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 27 5 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 10 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 34 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 91] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩,⟨⟨(up h 66 [65, 70, 74] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 31 2 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(up h 62 [64, 58, 46] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(prev h 12 6 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 37 5 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 24 6 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩,⟨⟨(up h 69 [71, 65, 77] (by decide)),(start h 7 (by decide))⟩,(pinD h 0 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xc157b2f4)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x13683c)) (leaf 0x1ea3a4728e3))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xed5d3254)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x1478de)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xd8daa248)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x12de544a6)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x1015fb260)) (leaf 0x1be35c69897)) (.fork (.fork (leaf 0x12e23c43883) (leaf 0x1887092ac)) (leaf 0x1822e4588a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xced96242)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12363f272)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xf75e725a)) (leaf 0x1da3346284d)) (.fork (.fork (leaf 0x2022043f871) (leaf 0x14e8ec)) (leaf 0x14226410819)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x12781e)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x13b66f280)) (leaf 0x1fa3d46e8bd))) (.fork (.fork (.fork (leaf 0x18a13422805) (leaf 0x1338b6)) (leaf 0x1fa3744e85d)) (.fork (leaf 0x1a62cc4b893) (leaf 0xb65652c8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(prev h 4 7 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(pinD h 46 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 11 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 23 2 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨⟨(up h 67 [65, 71, 75] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [84, 88, 92, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 8 6 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 20 3 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨⟨(up h 64 [63, 56, 128] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 39 6 (by decide))⟩,(up h 126 [122, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x11c808)) (leaf 0x16e2644b887)) (.fork (.fork (leaf 0xd216424845) (leaf 0x134838)) (leaf 0x1c237c4f85f))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xe5dc4386)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x1438d6)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xd2d9e33a)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x128649276)) (leaf 0x3dc3c0778ea1cc3385706e))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xfadee25c)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x14624c42883) (leaf 0x151872)) (leaf 0x1aa34c2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xc5d84306)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11b62f26e)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xf15db3b4)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x157ea854e)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xdbdb035e)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x13e84c)) (leaf 0x1f23d46c8b9))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x105e04406)) (leaf 0x1c236464899)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x2b7)) (leaf 0x1c237c6e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 75 [76, 67, 91] (by decide))⟩,⟨⟨(up h 36 [34, 44, 52] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 15 3 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(prev h 9 7 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(inc h 34 3 (by decide))⟩,(low h 119 [120, 117, 115, 103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 65 [66, 73, 81] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 6 2 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(prev h 18 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(prev h 47 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 12 4 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 24 4 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(start h 3 (by decide))⟩,(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0xbf57723a)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x114e2226a)) (leaf 0x1d639471863))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x12a8a4)) (leaf 0x1822f450841)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x14fe9828c)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xd7da8248)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12ce524a2)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xffdf825e)) (leaf 0x3d06e0d81aa3104a054)) (.fork (.fork (leaf 0x3105208c11021441004) (leaf 0x1558fa)) (leaf 0x1d232454889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xccd92242)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12163b272)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xf5de43c6)) (leaf 0x1da3346584d)) (.fork (.fork (leaf 0x1021fc3e879) (leaf 0x14d8ea)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xe05b924c)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x140850)) (leaf 0x1fa3ec768bd))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x10a60d418)) (leaf 0x1fa3846e8cd)) (.fork (leaf 0x1a625449883) (leaf 0xb45612c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 4 3 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 28 6 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(inc h 11 3 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 35 5 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 22 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 8 2 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(prev h 19 7 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩,⟨⟨(up h 64 [63, 62, 60] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 13 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 126 [125, 118, 94] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 25 6 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xbc5712e0)) (leaf 0x1b22644b819)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1358ba)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x1298a2)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x105175) (leaf 0x149e8c288)) (leaf 0x2023fc7c8c1)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xd55a3246)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12a64d276)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x16e1dc1b817) (leaf 0xfcdf225c)) (leaf 0x1b635469853)) (.fork (.fork (leaf 0x18a25444885) (leaf 0x1538f6)) (leaf 0x1021fc3886f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xc958b240)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x11ee36270)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xf3de03be)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x1fe2043f87b) (leaf 0x14b8e6)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x12689c)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x134e6227c)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x108609264)) (leaf 0x1181d9)) (.fork (leaf 0x19a23445885) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [75, 108, 12] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(pinD h 16 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(bitC h 57 0 2 (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(inc h 10 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 34 7 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 27 [11, 59, 91] (by decide)),(inc h 21 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨⟨(up h 66 [68, 74, 98] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [55, 56, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 7 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 31 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(prev h 19 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 63 [64, 61, 127] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 37 7 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(inc h 25 2 (by decide))⟩,(bitC h 43 1 5 (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xc257d23c)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xe214426849) (leaf 0x117e2826c)) (leaf 0x1ee3a4738e3))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0x12b826)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x1546a128e)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xd9dac248)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x12fe5827a)) (leaf 0x3ec3e07b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1035ff260)) (leaf 0x1f23846c8d7)) (.fork (.fork (leaf 0x15226444887) (leaf 0x18bf102ae)) (leaf 0x1fa3b45e8ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xd0599244)) (leaf 0x1d22e4548a7)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x124e42274)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0xf85e925a)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x3004004087e0f81e030040) (leaf 0x14f8ee)) (leaf 0x15229c14827)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xe2dbe24e)) (leaf 0x1fa3045e8bb)) (.fork (.fork (leaf 0x1021c434831) (leaf 0x13ee764ea)) (leaf 0x1fa3b45e87d))) (.fork (.fork (.fork (leaf 0xae12423807) (leaf 0x10ce12266)) (leaf 0x1c237c6b8cf)) (.fork (leaf 0x13225449885) (leaf 0xb7567236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 5 2 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 29 5 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(inc h 46 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 11 7 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 36 4 (by decide))⟩,(low h 123 [124, 121, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩,⟨⟨(up h 68 [67, 76, 84] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [86, 94, 118, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 9 2 (by decide))⟩,(up h 84 [83, 92, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 33 3 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(low h 64 [63, 62, 60, 48, 32, 128] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩,⟨⟨(up h 56 [52, 64, 24] (by decide)),(prev h 40 6 (by decide))⟩,(up h 126 [118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 26 4 (by decide))⟩,(up h 111 [112, 107, 103] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xb85692d0)) (leaf 0x3283505a09c13025449014)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x10d613424)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xe45c124e)) (leaf 0x1fa3045e8b5)) (.fork (.fork (leaf 0x1e220438851) (leaf 0x1428d4)) (leaf 0x1fe3ec7b8df)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0xd1d9c244)) (leaf 0x1622a452829)) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0x125e44274)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0xf8dea3d2)) (leaf 0x1de3446788f)) (.fork (.fork (leaf 0x14621c42883) (leaf 0x1706d95b0)) (leaf 0x7e0ec1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xc3d8023c)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0xe214424811) (leaf 0x13783e)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xf05d9256)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x1488e0)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x12589a)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x1306594b0)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1318b2)) (leaf 0x1c23646a8c9)) (.fork (.fork (leaf 0x13222442809) (leaf 0x158900)) (leaf 0x1822fc5e8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 2 3 (by decide))⟩,(low h 74 [73, 76, 78, 90, 106, 10] (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 26 5 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩,⟨⟨(up h 56 [64, 40, 120] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(inc h 9 5 (by decide))⟩,(up h 84 [82, 88, 20] (by decide))⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(prev h 20 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨⟨(up h 65 [66, 67, 81] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(inc h 5 5 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 18 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(pinD h 47 1 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(prev h 36 5 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩,⟨⟨(up h 68 [66, 76, 4] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [93, 94, 95, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xbdd742e6)) (leaf 0x13225444819)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x11361f43c)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xe9dcc252)) (leaf 0x1822fc5e841)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x14c69128a)) (leaf 0x2023e4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xd5da4346)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x13c8c8)) (leaf 0x3e83e07a8f21c83505a074))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x12f8ae)) (leaf 0x1b235469895)) (.fork (.fork (leaf 0x18a2944a885) (leaf 0x154878)) (leaf 0x2023fc4087f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xcad8e240)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x11f63746c)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xf4de2258)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x1fe2043f86f) (leaf 0x14c868)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xdedb636a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x13f8ce)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x18220420821) (leaf 0x10960b264)) (leaf 0x1be36c6989b)) (.fork (leaf 0x15e2444780f) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(prev h 3 7 (by decide))⟩,(up h 76 [74, 68, 12] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(prev h 28 3 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(prev h 10 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(pinD h 35 1 (by decide))⟩,(low h 122 [121, 124, 114, 106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨⟨(up h 66 [74, 82, 98] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 7 5 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(prev h 31 6 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 19 5 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 63 [64, 55, 127] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(prev h 13 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(up h 32 [16, 64, 96] (by decide)),(inc h 25 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0xbb56f238)) (leaf 0x16e25c49887)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x110619268)) (leaf 0x1c237c6e8d9))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xe75c7250)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x146685286)) (leaf 0x4007f8fa1ec3b86f0be)))) (.fork (.fork (.fork (.fork (leaf 0x109117) (leaf 0xd3da0246)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x128e4a492)) (leaf 0x1e23b474871))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0xfb5ef3dc)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x12a22442883) (leaf 0x152874)) (leaf 0x1ca38c32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xc758730c)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0xea15429845) (leaf 0x138840)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xf25dd3b8)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x1021f43a86d) (leaf 0x14a864)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xdcdb224a)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x13365f4bc)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x106e06262)) (leaf 0x1f23846c859)) (.fork (.fork (leaf 0x19623c4688b) (leaf 0x2bd)) (leaf 0x119802))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(inc h 3 2 (by decide))⟩,(up h 75 [73, 67, 91] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 27 4 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 42 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 4 (by decide)),(inc h 10 2 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 34 4 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 66 [65, 68, 74] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(prev h 6 5 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 18 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 62 [64, 58, 54] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 12 6 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 37 4 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 24 6 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩,⟨⟨(up h 69 [70, 71, 101] (by decide)),(start h 6 (by decide))⟩,(pinD h 0 0 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xc0d7a2f2)) (leaf 0x1ba2744a81d)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x115623444)) (leaf 0x1da3a4728e3))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xecdd23a2)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x14785e)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xd85a9350)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12de54278)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1308b0)) (leaf 0x1ee37c6b8d3)) (.fork (.fork (leaf 0x12e23c44887) (leaf 0x15687c)) (leaf 0x1722dc548a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xce595242)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0xba16c2984b) (leaf 0x122e3e272)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xf6de625a)) (leaf 0x1da3446684d)) (.fork (.fork (leaf 0x1021fc38841) (leaf 0x14e86c)) (leaf 0x16e25c1b817)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xe0dba372)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x108a0f) (leaf 0x13ae6e280)) (leaf 0x1fa3d4768bd))) (.fork (.fork (.fork (leaf 0xaa13422805) (leaf 0x133836)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x1a625c49883) (leaf 0xb5d642c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(prev h 4 6 (by decide))⟩,(up h 78 [74, 110, 14] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 28 7 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 17 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(pinD h 46 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(prev h 11 4 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [83, 84, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 8 5 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 20 2 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨⟨(up h 64 [63, 56, 32] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(prev h 13 7 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 39 5 (by decide))⟩,(up h 126 [122, 118, 94] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xba56d2d8)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0xa212423809) (leaf 0x10e615428)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xe5dc4250)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x143856)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xd2d9e244)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x1be1fc2f84f) (leaf 0x13b8c6)) (leaf 0x1fe3bc5786f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xfa5ed25c)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0x11621441803) (leaf 0x173ee05be)) (leaf 0x19a32c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xc4d82302)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11ae2e26e)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xf15db256)) (leaf 0x1a232462849)) (.fork (.fork (leaf 0xfe1ec2d83b) (leaf 0x157ea8290)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xdbdb024a)) (leaf 0x17e2dc53837)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13165b4b4)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x105e04262)) (leaf 0x1f23846c8c9)) (.fork (.fork (leaf 0x15226444809) (leaf 0x2b5)) (leaf 0x1c2374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 2 7 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 9 7 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 47 [39, 63, 111] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 21 2 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 65 [66, 69, 1] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(inc h 18 5 (by decide))⟩,(up h 100 [98, 104, 36] (by decide))⟩,⟨⟨(up h 61 [63, 45, 29] (by decide)),(inc h 47 7 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 12 4 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(prev h 36 7 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 24 4 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(start h 2 (by decide))⟩,(cycle h [102, 104, 110, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xbed7623a)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x114621440)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x12a824)) (leaf 0x1822f458841)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x1468dc)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xd75a7248)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x12ce52278)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xff5f725e)) (leaf 0x1ea35469895)) (.fork (.fork (leaf 0x3105209411021441004) (leaf 0x15587a)) (leaf 0x19a31446885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x121892)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xf216424819) (leaf 0x120e3a272)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf5de4258)) (leaf 0x1da3346588d)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x14d86a)) (leaf 0x420740c815)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xdfdb836e)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x13866927e)) (leaf 0x1fa3ec7a8bd))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x10a60d264)) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1a625c4a893) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(inc h 4 2 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(prev h 28 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 11 2 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(inc h 35 5 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(inc h 22 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(prev h 13 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 38 7 (by decide))⟩,(up h 126 [125, 122, 94] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0xbc571238)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x13583a)) (leaf 0x1c23746c8a1))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x129822)) (leaf 0x1171bf)) (.fork (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0x14968b288)) (leaf 0x2023fc7c8e1)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c817) (leaf 0xd4da2342)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x129e4c496)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x16e0dc13817) (leaf 0xfc5f13e0)) (leaf 0x1131d1)) (.fork (.fork (leaf 0x12a23444885) (leaf 0x153876)) (leaf 0x1021f43886d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x120890)) (leaf 0x1ca2a452825)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x11e635270)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xf3de0258)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x14b866)) (leaf 0xd212414809)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12681c)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x1346614c0)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1328b4)) (leaf 0x3b03e06c8d61a83204c058)) (.fork (leaf 0x13a23445885) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(inc h 3 4 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 112 [110, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 16 0 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩,⟨⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 44] (by decide)),(prev h 10 4 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(prev h 34 6 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 91] (by decide)),(prev h 21 6 (by decide))⟩,(bitC h 39 1 3 (by decide))⟩,⟨⟨(up h 66 [68, 70, 74] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [54, 56, 62, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [84, 114, 18] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 31 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(inc h 19 3 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 37 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 108 [107, 106, 100, 124, 76, 44] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xc1d7c23c)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xe214427849) (leaf 0x11762726c)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0xeedd63aa)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x153ea053e)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd95ab354)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0xd219424829) (leaf 0x12f65727a)) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x102dfe260)) (leaf 0x1c23646b8c9)) (.fork (.fork (leaf 0x15222443885) (leaf 0x1578fe)) (leaf 0x1822f4588ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x122894)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x124641274)) (leaf 0x1131ed))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0xf7de83ce)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1021e438841) (leaf 0x14f86e)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xe25bd24e)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0x1e22043886d) (leaf 0x13e6754e8)) (leaf 0x1fa3b46e8bd))) (.fork (.fork (.fork (leaf 0x18e13c24847) (leaf 0x10c611420)) (leaf 0x1c237c6d85f)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x11b886))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(inc h 5 1 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 29 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 46 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 11 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 36 3 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 23 5 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩,⟨⟨(up h 68 [67, 66, 84] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [86, 88, 94, 96] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(inc h 33 2 (by decide))⟩,(bitC h 53 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(prev h 20 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 64 [60, 56, 32] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 56 [54, 64, 120] (by decide)),(prev h 40 5 (by decide))⟩,(up h 126 [118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 26 3 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xb956b2d4)) (leaf 0x117195)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x10de14426)) (leaf 0x1c237c6785f))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1288a0)) (leaf 0x1fa3045e89d)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x14267d284)) (leaf 0x1fe3dc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xd259d244)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x126e46274)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xf95eb3d4)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x12622c42883) (leaf 0x1736df2a0)) (leaf 0x19231c24847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xc458123c)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x119e2c26e)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xf0dda256)) (leaf 0x38c3986b0ce19031c61086)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x1576a7290)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xdb5af24a)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x130e5a4b2)) (leaf 0x1f23dc748d9))) (.fork (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x105603262)) (leaf 0x1c23646a899)) (.fork (.fork (leaf 0x15222442809) (leaf 0x18ff1862e)) (leaf 0x1c2364688c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(prev h 2 5 (by decide))⟩,(bitC h 9 1 5 (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 26 6 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 41 6 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 9 6 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 33 7 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(prev h 20 7 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(up h 65 [66, 69, 73] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(inc h 5 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(inc h 18 4 (by decide))⟩,(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 47 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 12 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 36 6 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨⟨(up h 68 [66, 84, 4] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x11d88a)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xba13425845) (leaf 0x113e2043e)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xeadce252)) (leaf 0x1822f45c841)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x14d69328a)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xd65a5348)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x12c651278)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xfe5f525e)) (leaf 0x1ea354698c5)) (.fork (.fork (leaf 0x3105209411822042804) (leaf 0x1816fb2a8)) (leaf 0x15229444885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0xcbd90240)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xb215424819) (leaf 0x11fe3846e)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xf55e3258)) (leaf 0x1131cb)) (.fork (.fork (leaf 0x1fe2043f83f) (leaf 0x1656c3298)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xdf5b736c)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x13766727e)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x109e0c264)) (leaf 0x1fa3846e8db)) (.fork (leaf 0x19e27c4780f) (leaf 0x11a884))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 38 [37, 34, 46] (by decide)),(prev h 28 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 16 6 (by decide))⟩,(up h 96 [94, 92, 32] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 44 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(prev h 10 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(inc h 35 4 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩,⟨⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(inc h 7 7 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(prev h 31 7 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 36 1 3 (by decide))⟩,⟨⟨(up h 63 [64, 31, 127] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 13 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xbbd70238)) (leaf 0x16e27c4b817)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11161b268)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x1448d8)) (leaf 0x2023fc7e8e1)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xd45a1340)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xea19431845) (leaf 0x12964b494)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0xfbdf03de)) (leaf 0x1c234464851)) (.fork (.fork (leaf 0x14a25442883) (leaf 0x17a6ed2a4)) (leaf 0x1d638c35863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xc8589310)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11de34270)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x12c8a8)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x1fa2043e875) (leaf 0x15e6b5294)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xdd5b324a)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x133e604be)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x107607262)) (leaf 0x1f236464899)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x63e)) (leaf 0xb0559232))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 3 3 (by decide))⟩,(up h 75 [79, 91, 11] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 27 6 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [127, 126, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 10 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 34 5 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩,⟨⟨(up h 66 [65, 74, 82] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 62 [64, 58, 126] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(inc h 12 7 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(prev h 37 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 24 7 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(finish h)⟩,(inc h 0 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x11e80c)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x11662526c)) (leaf 0x1d2394718a5))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xeddd4254)) (leaf 0x1aa32462885)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x15369f28e)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xd8daa352)) (leaf 0x16e2cc51893)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x13d84a)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x101dfc260)) (leaf 0x1ae34c63897)) (.fork (.fork (leaf 0x14e25c47887) (leaf 0x188f0a2ac)) (leaf 0x1e23a4588a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xcf597242)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x13a844)) (leaf 0x1fa3b46686d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xf75e73cc)) (leaf 0x1da3344684d)) (.fork (.fork (leaf 0x1021f43c871) (leaf 0x16c6d129c)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x12789e)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x13be70280)) (leaf 0x1fa3d46e87d))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x10be10266)) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1a626c49883) (leaf 0xb6d662ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 29 2 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 11 5 (by decide))⟩,(up h 89 [91, 81, 73] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩,⟨⟨(up h 67 [71, 75, 83] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 8 7 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [126, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 20 3 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨⟨(up h 64 [62, 60, 56] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 39 7 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 26 2 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x11c888)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x10f617268)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0xe65c5250)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x145683286)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x123816)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x10aa13) (leaf 0x128649490)) (leaf 0x1131ef))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xfadee3da)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0x12621441803) (leaf 0x176ee62a2)) (leaf 0x1ae34c2b853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xc6585308)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xba15429845) (leaf 0x11be3026e)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf1ddc256)) (leaf 0x1d234464849)) (.fork (.fork (leaf 0xf61ac2d83b) (leaf 0x15aeae55a)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xdc5b124a)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x13e8cc)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x106605262)) (leaf 0x1c236464859)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x2b9)) (leaf 0x2023fc708df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 27 2 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 42 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(prev h 34 3 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 21 3 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(up h 65 [66, 73, 1] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 6 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 18 6 (by decide))⟩,(up h 100 [104, 116, 36] (by decide))⟩,⟨⟨(up h 61 [53, 45, 29] (by decide)),(prev h 48 6 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(inc h 12 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(pinD h 37 1 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(inc h 24 5 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(start h 4 (by decide))⟩,(cycle h [111, 112, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xbfd7823a)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x114e22442)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xec5d1254)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x15069928c)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xd7da834e)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x12d653278)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1005f925e)) (leaf 0x1be3646b8d3)) (.fork (.fork (leaf 0x3104a08c11021441004) (leaf 0x184f022aa)) (leaf 0x1722dc4c897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xcd593242)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x121e3c272)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x12d82a)) (leaf 0x1da344668c5)) (.fork (.fork (leaf 0x1021fc3e871) (leaf 0x168eca29a)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xe05b9370)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1408d0)) (leaf 0x1fa3ec6e8bd))) (.fork (.fork (.fork (leaf 0xca12422805) (leaf 0x10ae0e264)) (leaf 0x1fa3846e89d)) (.fork (leaf 0x1a62cc4a893) (leaf 0xb4d622c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 4 4 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(prev h 28 6 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 17 2 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(prev h 11 3 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 35 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 22 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [75, 76, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 8 3 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩,⟨⟨(up h 64 [63, 62, 56] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(prev h 13 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 126 [125, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 50, 2] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0xbcd722e2)) (leaf 0x1422644a819)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x112e1e26a)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xe8dca252)) (leaf 0x1822fc5e8b1)) (.fork (.fork (leaf 0x108175) (leaf 0x14585a)) (leaf 0x2023f47c8e1)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0xd55a3344)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x12a64d498)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xfcdf23e2)) (leaf 0x1aa34c49853)) (.fork (.fork (leaf 0x12a22442805) (leaf 0x17def42a6)) (leaf 0x1021f43c875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0xc9d8c240)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x11ee3646a)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf45e1258)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1021fc3b85f) (leaf 0x161ebc296)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xde5b524c)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x134e624c2)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x108e0a264)) (leaf 0x1be36c698cb)) (.fork (leaf 0x19a24446885) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [74, 80, 12] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 28 2 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 16 2 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [126, 124, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(prev h 10 5 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 34 7 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 21 7 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨⟨(up h 66 [68, 74, 2] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [58, 60, 62, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(inc h 7 3 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 31 5 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 19 4 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 63 [64, 59, 47] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(inc h 13 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(prev h 37 7 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xc2d7e23c)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xa213424811) (leaf 0x11862926c)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x12b8a6)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x1546a1540)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd9dac356)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x12fe584ae)) (leaf 0x1141f7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x103e00260)) (leaf 0x1c23646b899)) (.fork (.fork (leaf 0x15224444885) (leaf 0x18c7112ae)) (leaf 0x1f23dc5c8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xd0d9a244)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x124e42482)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0xf85e93d0)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x106181) (leaf 0x16fed829e)) (leaf 0xe21b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xe35bf24e)) (leaf 0x1fa2f45d89d)) (.fork (.fork (leaf 0x1e220438869) (leaf 0x13f6774ec)) (leaf 0x1fa3745e87d))) (.fork (.fork (.fork (leaf 0x18e15c24847) (leaf 0x10ce12422)) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1aa2644a885) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 29 6 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(prev h 46 7 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(prev h 11 7 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(prev h 36 4 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩,⟨⟨(up h 68 [66, 72, 84] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [91, 92, 123, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 9 3 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(prev h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(bitC h 63 0 2 (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [22, 24, 54, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨⟨(up h 56 [52, 64, 120] (by decide)),(prev h 40 7 (by decide))⟩,(up h 126 [110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 99] (by decide)),(prev h 26 4 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x21e443d8d3580e21c9c20080750e4934ce44f88b5116e316c44c4d199a32344c4384d199a322fbc4304d199a2a34644284d159a62345441f4d31906e20e4695c05d0e4e0f8402c87249a4734a469189289a53246c679891c9a47348c6908d1d122e24146978d2911722284451888f1106025443c4d299a4a348c68a8d1917de347468989171a5e24644808d2d11da234c694883f10a234ac4308871110934be48389050eea22a2696c907120a236c3bc88dc9a57345468c8bef1a26241c48288d311aa230446188b5113e34a441f885110c221c4440887910f602fc21587269a53230c4608907120a20dc41c80c1085a1c9a691cd251a46240a692c8f519d623da691cd231a3a348447888f311b62374692888311462fa44698d2791821ddc4614be997d222e2692c8dd11b621e43b7887a9a43347469088889a3b347468988729a3b34745f788629a3b346468e88529a4734546914d199a2a34644204d159a2a345c4164d159a2a347c68888171032203440787ff0fd61f943a987e69a47348c68c8d1d1a42344c5f788d917d222e446b88c311822104429886310e622244518883110a21e443d887110c2214441f88371072030c217872697d3348468a8d171a3234745f78d1318b62fa468d8887102e228441688bb10822274429888310c621ca690cd211a2621d2690cd2117de2192690cd1d1a42215268ecd191a3a211268ccd191a2e20ba68ccd151a32207268acd1f1a2a200268fc7f919ca1fea68dcd1b1151348e6918d1317de348468e8d171a3222f445f88a918b622845f4888710ea219442a8845105e206c68dc80d0eb2203a5f4c8a910f21db443d4c5b9152223c3b888909a47348c68e8d211a262fbc68b8d15114a229c447889118b620bc422885510ca21d4443888910f221cc4318853108220b45f48801102e025c4064be98ff22fa43fd4c5b9a32345440d881d101e200462d87fa9a47348c6898bef1a42347468b8d191a2a3444445888d10f221d443288551086211441b882f10362074406880300221f943f54d1d9a2e34744184d17904a339c4134d239a26348c43b4d1390d233c44354d2397de348c4334bef90b233a442d4d239a42348c42b4d219a4234744238849106e20c44128bef104d348e6918d211095348e6918d131069348e6918d171045348e6918d1b1015348e6918d1f0fed348e5ea8bd30fc534866898d1d1065344e68b8d131041345e68d8d171011346e68f8d1b0fe9347e5e98bd10fc134766898d19103d344e68b8d13100d345e68d8d170fe5346e5e88bcf0fbd34666898d151009344e68b8d130fe1345e5e78bcd0fb934566898d110fdd344e5e68bcb0fb534465e58bc90fb134366868b909a1f2e3c686c73b171934066808a749a1734045394d099a0229c2683cd0114dd34166808a6c9a0729ac680c73114d133fe0048797001533f60048795001533ee0048793001533e60028791000d33de002878f000d33d6002878d000d33ce004877b001533c60028769000d33be0008767000533b60008765000533ae0008763000533a600087610005339e000875d0005339600087550005338e39e87330e99338639d87310e95337e399873d0e913376398873b0e8d336e332800a99b3198c0054cd78cc2002a66ac65f0015334e32e800a99a3196c0054ccf8c7e002a666c63d0015332e31c800a999318dc0054cc78c6a002a662c6330015330e005863100113306005862f001132fe005862d001132f6005862b001132ee2f18006997317840034cb78bbe001a65ac5b9000d32ce2db8006996316d40034caf8b66001a656c5b1000d32ae2d78006995316ac0034ca78b52001a652c5a7000d328e2d280069943168c0034c9f800e16840024c9d800e167c0024c9b800e16740024c998b0a000a64bc583000532562c08002992712840014c9188a2002a647c44f00153236226800a9917112c0054c898892002a643c4470015321621b8002990710d40014c8187f2001a63fc3f7000d31f61fa800698f70fcc0034c7987e2001a63bc3ef000d31d61f6800698e70fac0034c7180060f9c0004c6f80060f940004c6d80060f8c0004c6b87ae000a634c3d50005319e1e9800298cb0f440014c63879e000a630c3b90005317e1db800298bb0ed40014c5b8766000a62cc2cf0011315e166800898ab0b2c0044c5385920022628c2ab0011313e1548008989b0a9c0044c4b854a0022624c2a30011311e1508008988b0a7c0044c4385360022620c299001130fe14b8008987b0a540044c3b80120a4c0054c3980120a440054c3784f6001261ac279000930ce13b8004986309d40024c2f84e60012616c271000930ae12f8004985309740024c2784b60012612c2590009308e12b80049843094c0024c1f84a2001260ec24f0009306e1268004983300141258006982f00141248006982b00141238006982708d40004c1184660002607c231000130360ae80009817056c0004c0981ca0022603c0e30011301607080089807037c0044c0181ba00225ffc0d300012ff6034800497f7019c0024bf980ca00125fbc06300092fd6030800497e7012c0004bf1809200025f7c04700012fb6022800097d700b40004be9805600025f3c02900012f96013800097c700940004be1804600025efc02100012f7600f800097b700740004bd98036) (q (ReplayFast.packedGroup 6 0x2d947618b629df72dac67f8b6c9bef2eac5d68df71df31b9c3974df7975a399c5d54ee197263b8439f8df717293b865c9869d17293b765cd8b9d1dba397e72f87409dbb3b74770873e9def0ff466f4ed780b63b5a77ac10702021d0a779ca770a6a29e2778ca89151615142a187449ddf00cc0904eed810202143a14eeb9d263962774c4dd0e593b9e1e287249dcb33e466f4ee3896205e43964ee197360c945ce4edf97762efa76ecb9b1b6e2e7276dc1bf0e5d3afe0378ebe9db303f407c87429daf0b740a94ed584021d0a769c72901d60c4c74281229da303fc0848ce09d9f05240c28e489d9b059407581549d9703cc02981569d93223c20888909d8f24f4233893e9d8b118c3a24ec385820b1439f86570e693b063a28463077a125a75fc03f014d3af61d387249d771d0472f8eb69d73345c6984ea38e4e014c7514eb78e1e1d026f1c53b1bc53ad6395816b1ce93ace53b853f14f13ac65448a8b03f608143a14e978a661c9274ece9d1d2d3abe3978175016e0702756c7271c92032c03c8e889d5710242078cde9d531aac3894ea782a21dfc0ab4ea59a56016c74b4ea380ee3922750c7110e813a7e3548dec9d3b1cdc3d5857e9d37127409b872e9d331d0438587c10e213a5e2bd87369d2b1c2c3a04e7b8f6214ba73fce7f1cf53a4e28585130e5e05ac3964e918e5a137c3d784d69d1f06343954da19b420cfc6ee4e8d8e72162430286229d171ca41e4865509193a2605b80bb19b93a1e39f85d11b6e1b52742c10301f63382741c72b02d60632740c5570abe1d1273fc1d30a1a1cba73ec1d91cf714543964e7980b6031a73bc6a719c539d60758d569ce706f43974e718e4e03243b580ca9cdf1c941d887a90751397e72f86b90e5939b611487369cd731446704e69822a3382733c6e3069a1d02732c73f0ca236dc36b4d5584561cda5facbf50ea23552731ce5f0646398636b873e9cbf36dc194873e97eb1c945fa8bfb0029397606787269cb71b3c39f4e5983461cb272bc1bd0e5d395639480f301ee1c941e0848c9ca71d0438e86ab0a261c3a6d0c30b1b421cfa728c1e90451393e2e185bb19bd39360a78157180a314c6704e4b8e7e193c3674e49818e1c9a723c2d7029d391669a84211bae029a721c20f0e6939060d0872c9c7f1a1c3448ce29b8f11746e34e3d8e72187c3e786269c7703bc22b87289c73176471bc26f0e6938d60cf872c9a931cfc38d8d489c671cd429983c50caa162c2a94e2b9c562c3a714ce2916bd38c67158b109c5f38ac5894e2d9c522d82715cb0b19ee2c32714cb5b19fa2d726fecdfd1645389e6fe8b249c4b37f45934e2396f60bb45be4e219bca12b46a74e1f8e7e1c843678e1d8d361a7470dc1870e55386667d829c9c2f0b9416f8ce09c2b069c3964e138e560c240c34e11866205f2707c58b0c3d383639a82130f120852705c2130e693826133826319b9352e39f87211a95356e397872d096a356a703c46702161cb2702c13505a60542701c157035e355a700c5e70bd6337a6ffc72b02d6355a6fecb1f19f22c826fdc729078237e622a84969bef0c446fac6a10e5537ce27e81350e5d369e24d8da69be3140c27e818b1bdf05ac3974ded8daa1cfa6f5c72500e603cc0094de9868619643674de78c06337a6f2c167095e1ca26f1c6990be616b26f0c70d0e81377e02987249bbb1b4c3e886ce9bb71c6c2e886d49bab33ec3368dd49bb3312c6704dd7806e0f1c3924dc18b7a37026eac53d0c75374e39482c71ba300fc0904dc18e821c542e28dc09b9f19dc16c8736996332c46e6cc7319bd372e6588cde9b9317dc66f4dc788ca338a6e2c41509b9370e3a087010c261c326e0ccdf0bee36fe36f870c9b7b190c3258ce29b770ebc3924db98b2e1ce26dbc6b30d5a1cb419787409b6b01bc0c34db380e6029a6d8c6210e7136be0aa8dad825e04d46704dab8ba617442e580a7007e1cd26d4c05b0e6d369e24e813119c633f46704da583161caa6d1c2170e69368634f83170e55367e5e38bd69b3b2f145eb4d399a722baa6cdcd3915d1366669c8ae69b2f34e45724be997d226ba6cacbe91359364e5f489aa9b232fa44d44d8f97d2269a6c6cbe91349348e691893a9a5334a44934d8b9a5224926c4cd291245361e69489209b0b34a448f4d259a4a24026c1cd2511fd360669288fc9aff349447d4d7d9a4a23e2690cd2111dd35ee69088ec9a3b34744684d799a3a233a68ccd19113535de68c88989a6f34dc43f4d759a6e21f2689cd1310dd35ce689886c97df2fbc42f4d7197de217268acd15109d34c6698883c9adf34c441d4d179a2e20aa6b6cd171051347e68f87fe9ad7347c3fe4d119a221fb26b4cd110fd5359e5e487d69acb1cf435e4d638e7a1aea6b0c73d0d45357e39985649abb1ccc2a34d5b8e7605ea6acc7390c3e188465187cd19bd355e0c7872a9aab005c3924d53834a1cb26a8c1c50349353e09287289a9b1cec39f869d0635352e34d86ce9a931aac3684d47811601bc13280aa9a8b117c2348ce29a8707a41074d418d361a740c54d3f810a00bc0584d3d85c60bac6704d3b8e5601bc0c54d3995c233bc5714be9934233b44d14d219a3a23546908be89a670234047872d19ba106c67a8cde9a3b346468e8d329a43347469088a29a3334dc68c88809a3b346468e88849a6f) (ReplayFast.packedGroup 6 0x38ac7b04f5994423d826b8cd711eb138ae6b88a229e9f282c7a74e3194123d3a7a8ca071ea138be5028f509ea7280c7a94dfd94023d4a7b2c9ff1ec93d9e4fe8f649c4f389c7b34f6393f23d9a6b8cd711ec5389e4fd8d719ae22772712c9e11ae335c44e24f019ae227225f4c99d17d13cfe4cf8be89b2b266c6ca4f3d933236526c9c9971b2538a64ca8d929b23264c6c84d8f93223642716ce2d1b1d3c1e4c68d8e9ae335c47834e2d931e35c66b889729dfb25dc6b8cd7112b13ce64ae8d719ae2250277dc9451ae335c44974d879ae224ca6c5c9111b1536264878d889e6f3cdc6c34d859216361a6b8cd711b093cde6b8890c9b0723ac6c14ee191d2360a6c0c8e71b0135fe4728d809e5f3cbc6bf4d7d91c235fa6b8cd711af93cbe4718d719ae2231268dcd711191346668c8d1a9aef35dc68d4d719ae222aa76ec8af1ae335c44494eb99ae2225a68fcd1f1d713db67b68eb89b3b2f0c6ce4d6b8fa635aa796c7d51ad534366868f2c9a1f343c76e4d0d9a1a3cba687cd0f1dc13cee79d8f369dff3bfc77d4f3b9e763ce277fceff1df93cee79d8e2c9dff3bfc7144f3b96a23cea77fcb4f1dfd3d067a08f3c9e873d0c79f4f039e063c027a0cf411c493d0e7a18e269e073c0c6fe4f419e822c727a1cf4316353c0e7818b189e833d047174f439e8638c2781cf031c553d0657f8f409e872bf47a14f0395f63c0a681ca551a053d267a48f329e973d2c7a24f4d9e9a3d1a7afcf5f1eb53d867b08f049eb33d6450f8f5c9ec727dc7b14be997d23cd26cacd951ea9364e6c98f569b2336447b44d8f9b1e3daa783cf07131636326c2c9091b0935f646f8d7c9a2b345469b4d719ae235d268acd151a2535c66b88d729a2b34545f74d719ae221346b788111ad935ae6b58d670fd1399e7338ef89b3f2f046cf8bbd17762ee46ce87a3178532b62818cac9e2f064478b4df9807e37e26eac6471ba93cae79587289e3b19c478e4f0b9e161ca272ac0eb1ca936867618da09bc733d46f14e759cea1caa6edcddb0e7d3f7e69a84029fbb33c40354cef99de08da7edc1c10e5d3f660dd872e99db33b42514ceb99d610e27ebc4f70e5d3f5611787369fa7084439a4fd18e121d027e7c1230e513f3609087289f9713643964fc98da21cfa7e3c6d90e7d3f16270872c9f87137c3964fc189b61cb27dfc6230e713ef631487389f77189439c4fb999ce0f627dbc57d0e6d3ed667c85e49f6733cc2294fb199e20fea699c07f1a653ebe67b82609f5b06e43974fab86d61d027d4ccfb0c753e9e0c4872a9ac736dc6b14fa599d2017a7d1c4950e513e861a3873e9bbb377439f4f9f891e1ca27cec4970e513e6e24687289f3312443944f9787621c927cac3ad0e493e4e24987289f2303343934f8f845a1cda7c6ccf504a935966db8d649f1703243934f898c3e1ce27c3c0130e493e1667483e89f07154c39a4da78272369a7c0c171096a1cb27bfc0f3029d3df62bc87369ef719343228ce29ef301f40458cdc9eef33d42d64d438e6a09ac11e80351a853dd60e281c90e5e1b843a04e5f8cfe1a043a24db79b6e397a7b9c729057e04827b8ccfd05593dbe676815e9a3f347c40a4f6d9a3e204a783cf0713693dae78389b69ed33c1c4dc4f67941a28427b2ca0d14253d8e5068a0e9ec328d451c4f5f946a28ea7aeca35146d3c167828a489eb73c145254f599e0a291a781cf0316093c067808b2c9dff3bfc5ab4efd9dfa2d9a77dcefb16dd3b867708b969dbb3b745cf4df79bee2eba7abcf0713753d5678389bc9ea7283450a4f51941a285a7a7ca0d14313d3651a8a3c9e9728d451f4f49946a29027a3cf0514993d167828a4e9e873c0c5834f419e062c2279fcf01165d3cf67808b309e773bfc5ac4f399dfa2da279bcefb16e13cd678389be9e673c145284f319bee2ec2694cd2912713cbe7708b989e5b3b745d04d239a46254a795c2b30206048a6d4c6751b513ca66158c23015536de1928db70e7d3c9e099804d1d4d37e601a80431bf21c92792c73f0ba213b436a4f2385de0bc46704f21985a0a2466e4f1f9a56016c02987370e4a14cc2f685789e3b19cc3378da9029d3c6e1c483830e893c6601f80410aa53c5e397808b032e3c5674481bc995b1cac393850509fa3b2c39780f300a606240d780ce9e131ce438b8f0899571d046558cad0e193c4e2e78738990f1ca42478c8709193c4639486511e1f12b42464ddf9bbe053a786cdc719c611542484d519aa21cb2785c6cd0d921232784c5f70c45375622d8dd49af711646ea4e8f82e63a3a690c0f30e493a3e0738e8e9ad30eac3924d118396145c3964d2f8e5a338c6e384b709bd349610c821d0e85345e1e083c30e5203ac0b181209a6305ac0bb872d09d61aac696cdc709bd346e68d88b09a47348c694cd291a5a346469b8d1317de34546988d171a3e204c4068d25122624146bb8099111d34b66968d1d1a4a244c69788b09a5b349448a8d83122634b44744d1b9a36316c6bb88b29a37346c68f88131a2e34c468a8bef1a2634dc62d88949a3f347c6888d670faa1f4c6b487e50e9e1f9a692cd251a4235e446188c11af6236c3bb88dc9e0f26c46f289b29e0b291473f8a429e072c0467a8b029e033c0439b87390bda2caa780cf010e4e2cac1418b289e032cac2fa8b289dff2d4c67d8b549dfb))) (q (ReplayFast.packedGroup 6 0x401e28d90071ac536ce39490651f3e1c946eb8db2a10b1b7467150838e7e1d0439686ab1bda39846e086170c86192c6f090818dba34ba768c93f1da224f263cca9715562b1c7b48af51fd634dc5a38d7315e63d5c5608ac315722adc553821f152233745458207151132ee65d8c789acf00fc6b38fcca0ff11ac671507d8a663df278cc5331e3141ee39c858b0b963e2283cccdd1ef205bc72c4c3f987e3382692c085010234947bc4f2396fa3c8c5bd4dc58972371283bc1c509fe1cba83aceb50e5d41ce1b98740a0e30b9c1708ce0a0df02ac3ab80aea0db022c13180aaa0d737b43818fbaa0d301cc0798d56a0cf00bc3a150658e523e8c3d38f9ea0c71c9401a81e900ae37aa830c72f02e604bc76d505f8cce19ac6e3505d85ae1cda63ecfcb18fa3f0a750c7410c0a1a14750505b94ee07ac53c505992e204dc4b74c7798ee4162762c4611d8941666398ee8a0af3d5c5a38af31ae541563938e891f21414e2858e930e5e074c6a950519c2e34f47294e1983ce386271dce3b01ee1caa665cccb1cb5413e0f28f8ca0731cdc11e9038a09b0ac411e8306a0971ce46e49030a0931ce46e48fbaa08f027c70d5045901a01044074ee393823b8c4e1504396fa34f45bd504195722adc81a85590e8940c68188738a07f24fc082893c9c7f1c94695805b1d7a14fc39b4ed583f23b52734c1531ede01343a14dc98bfe3722703ce071cd133ce6798e3ea07b027c6ab503b813a396281cc73700ae394281bc8c3017a230281acab90ac62ada819ca8b04062a2270acc7518ee3eca627c09d1cb2313c70a50319f761f2c6d84e519ca21cda600cc011cd1372e6448dba98f331e46e54c8b99163f2a817c7251ad21eac7cb502d8d563ba2815c16d1aad3bd66f686ab0e593bde1ff8ef699db14c47d44e5f855e0adc6705029966640a459a4c8f96fa38fc5bd4f019a56016c0298f00a04303ac0a74e2d9cb633346f64f019d7a14cc39b50298c2240a2615cc2b1c293f8e39483c11e21359e15d82b519c13cde5be868316f5347e77d8d1f1afe362449a8f371b0a257c6c38d8f1ace362c49b894b12ca34a46c1895112ce3b844c08f3d1fc63c044be8e2913aa274471689eb13ce278c7a38f511ea6402c7ae8f451e663d847f28f051a0a341c5428a8315022a6454a8a91155e2aac5538f6b158e2b0c8104c8d991a0e2464783831e36397c6764bdf82562f7c3a14ed99db23bd467050298c1e337a813cab90aba2ada811ca9b152e3fa481150258d4e3982811caaf15562b1456090219ed2407e7ab8af515e63fac6b98b471a6d406680c8728a03b0f743a2501b8252338280cce851f9d38866f287291c421d6c7e750178e5200fc1618fcc9e531cfc79482651f4140566d88caf1ab1404e13685d30e7d40461228734a01f2a9455f500d954a2aea7b2ca7d151935c66b88a929a0729f45494e2b9c56340a7accf591a0538967128f64a017277c7b24f639c4a3d8a68ac9df1ec53c1e78389c69c5b38b44e64f399e7225d27f7c95b12e9361e4ad897a9dfb24c44a14d8592622522797cf2f1b0935f66be8d849e6b3cd46b8cd711eb73d6c715ce2b1c4f389c712ce251e033c04716ce2d1dfa3ce679c8efb9df63cdc6c34cad8a0e32b279bcf371e5f346c7974d1f9a3e3fba7b6cf6d1a2935de7b68d769a333db468c50099eda3fba79acf6d1e6935c67b68d709eb73db47ad4e2b9eda38aa713cf6d1c4d38967b68e249e033db47804e2d9eda38b277ecf6d1df93ce67b68f389df73db477d4d879eda361a79bcf6d1e6d3cbe7b68f2e9d733db475c4edd9eda3b7268dcf6d1a35401e28e86c0a00b147435250038a3a1772800c6910d1d3ffe348859a9ffb1a442b34ffb8d2215227fcc69108e13fde348867a9feb0a3c0494ff385e604f27f8c2f302313476198831c9a33346468e4fef9a32232a6bbcd771fdd3ae675c88c69dbb3b744634d159a2a231a7f7cd151199346e68a8d1a9e633cc45db4d0d970634327f6cb811a1935d65c18d7497df2e046ba4f3b9e762de269bcd3716f13d067a08bee9fd73d0459e4d8d9b1a2cf269ccacb1a713dae5658f6a9fd32b247b54fe7953e2aca7f2ca9d15653d2654f8ab49a0334045434f5d9eba2a1a7a7cf4f1e913d1e7a78f469c6338c47a34fe393b227ba7f0c9d713dd3be64eb89f097d326145f44ee1930e2fa279fc9871e7d348e691896c9b07348c4b54d799af2360a68ecd1d1dc1359e6bc8ee09d733ae44564d159a2a22b276ecd151db935b65dc8bbe9ad71f946b54d6f8fce35aa796c7e51e59344e3f38f2c9dff3bfc5bb4f439e86344a5f7cf43167d35ce7a18b389e073c0c59b4d139e062cea68acd151129346668a8d189d73345475c4f3197523cc26fbcba71bed34365c58d0c9aeb2e246864d0f970e343a79dcb4d1e7534de5a58f3a9e832be47a04d8d95ee3d0269ccadf1a713dae56e8d389b372b6c6cd4f6995b2366a6cccad71b313d5e56a8d989b2f2b4c6cb4f5595a2365a79acf35151d35c66b88a7e9e6b35c453d4d0194ce34027aeca651a01342e5318d0a9e0b29846854d0994be3422682ca5d1a11341e52d8d069eb73d6c6824d0394ae34126b8cd711a053d6e6b88a589e9328cc7a44f4794623d227a5ca2f1e953d165168f4a9e9b28ac7a64f3394523d327afca271ebd3d865128f5e9c57) (q (ReplayFast.packedGroup 6 0x365e7aa8d9721e2403282ed05d2071348e69a84bf21c13e060bb8f810e5d360e6948d8312ae2554691893d0efa24fa68cd0e91a32237446d8d271af143c656690f1159d44ae58a912b0e6a2c5c8098738a2572c547898b16a2532dd46e78b729a5334a4822c92b1c7624b2874c80f21d21cd48228729079a2032874c80f00862032691c94f1a4535e68048d78a0b7416c8748734a24f334474a51259f9e1d6c6a750fba0b243ec39751238d523f22890c6ab1e49332e665806f217a1ce288bc16f222d447e7a18f3b168e2d245a190931e05394611e8e510e6d447653b81f114f144666e391189e2b3c54397511b89a6446684e8d529ca301547284bed9c922fb47c8511780fa396288ac69d0e52321c6eb80a71c720d0472d4ccb83c2332a851cf2d071635aa64fcf971d7a31ec6528dc89b4f01dc70d4d2180b60f0469083c90e6a0f046d34faf84163eba6d3c72500ee369a7f9cc291fa5369e1e583c11f0f1c940f48f86a057039c8154f8f9a8a3e8a6aacd550f0a3e3a83bc56b0ad23e5283acf9518ea3af2889c73908863e227bac72908aa3f8a78ec6b519c542fe6b48c630e89332e6659111217e0dec39f50bf999642fc3948f1d01e61c9471d84f51fc5332e3de86f3217e0dec1b987391b9e332c7bf80eb029e016c39b8f750e7e17443a08ddb1cb61aa43558ec30dda1cb429191131f9a140c27e80a120e93dd6279873e9b9714cc6e54ccb8f7a332a688c74118fa423a665c06f217e1ca46e78f7f0e4a0f041bd873f09ea1ce42e883730e82332c2218fbb0bee17fc77b84291be21cb43558eab0d323c92665d0bf06f2373c7bf872507820dec39f84f50e7217441b987410d3a376c7438de90d521aac3968ccb08863eec2fb8ef709fa10a4397877102d63962665c73f217e13d439c85d10d3a396c32a87350e82376c355872d0d52373c7bf8ccb1a2207140e38f7520ee1cbc8898737218a016c11e814f02a639241838c4101ce2fc462a8da704fe353409d8ff3063d444e39283c10e7217446e787410cd236f422a9113193e326c2fb904b1f7a3a5421d84410b0e16442b785712145444e3928ef71bc640bc1c68cdea22303ac78e4e699c72029a60ece610f9237b2679c0e71aad344673e8d10999733146654e33a0de02ac2e98e32a17f1ef485f4ef589d6352273cc2811cf142fe85f837b0e7d42fe379806f06f60dcc3a0873909fa1cbc293852d0a0614ac29181df217e36ac75a8ef4a17f1cbc0378507217e140c39c87411b9e1bb4379872919e642346ee8de91f1236dc35586930caa1cb439a816b1be241bc1228d571aa631040408085060e039c606907120ce1d0c0288fa499e71ca40378e390b96029c6eb8cf31e3a38ec7884cf38e6a01bc71c80a701561cbc85f8dcf19e61cdc02d90c51c9244347238153221e06bc07a81b519c20ac460e4cf38e6a00f401787291bae38e43a08dcf00de19a433a8d311aae369471d8c4101ce3e747cd8d451b8e3b0c363872d18263adc0408cf320ce04ac734510f85a604d40a9510d825e039c0ab510b8e723efc3e38fbaa1a71ca48698fa29f6704dc7d9510988b214f47d450798e5a0a2414290789fd704440d450f595362abc7b5873921262d0454b90f515562ae455b8ac704423da46708af520663faa882c64b2209441e5be8cf316f543d639c8b4121e9350e39a82bd1a8533ce6798d3ca20b13ac35586970db5440e81787369c330b6c70c510195161e1c54450ff94ee07d453c505793823e044e14feb95223fac5538d371586415a87ec93f213a24f287dc9711b4e25ba702c1511c0a04bc67050f996662cd487bc289050a337270cc2b9061a03d470c50f5a126408a879c88f011a2242859c03d216543c655c878b156d35ee3238d7aa1df04cc0278152a1db3cb41c78d6aa1d702f472e4ebb8cfa3aea874ca770a7229e2873cfd30f0a382a872c7391b92393c7de50e395722adc111821b0e85438639580eb1c3542e601f90b8a1bf06b472e50dd8c82191c67150db927e351449e50d9951607fc54450d799ee3a2286ac3810e89434e3d68f9ca1a316347be50cf882a34ca866cf2d072235aa865c225044e368a864ce892189431e3948f930f663e6a862ce5d0ebe3e42861c7291f3a3e6c3238dc6a1833e743db8f98a17f013405c8e5ca17b42842f685ef1cf21cda85dc3c51bae1cd485cc26b014d42de13e827f19b942d66e08738a16708fc7d24c439f360e747d44c1d8e6a1cbc76d8e57025e04ac0998143186602d405b8c1320ce02b45f3874304863e925f3c08717ce337460e8e0ca0cf00f48334c138e6a08ec18390711826310c6d150b1996e17ec55c8b33204542be55c8221156d42b67bc80aaa157223c20a8890a137278c84d50a98e5a3de472c832d19b9429e3e28700a14b273c4f350a3860e3e543458f1aa0fb1cdc2c5907ca14317c439c509f8dc21b74698872e9b8b37143964f7f80a63dfa84ecd4519fe381a84dcf6721333d84683501f9a062ab45638f691eca2aa4561901ea11b423439f50978d5e39827e3ce5b0f7e3f1a777c0f11ddd425629b8f76a1272ccc3058b34a123382475f4fb3896e3eca847cdc91bc142366f687b91f8d344668887409dcb106c7728cdca0ff11b483f508b8e5213ac6e39064a1132ae410f8ab6a10f1ca432884eb20be41927d9c38d1f65) (ReplayFast.packedGroup 6 0x2a545558ac71ed234dc5798f5715862a9c5488a811a0e3d8481fcf67201627cc783903f1dfa3fba873d0e70e693cfe6948f3f22ae1cbc77090a51311455e69490591e7d34a668c8d291296455c3969013207e25528abcd191a52252c8098ec712ad3b8e77191570e553bce779873521fe3acc39b4f3f93023cfa8d3c4b709c5330e6618cc10e52371c86051a58e7217fc6ac4d199a32468e4839165120946866bb8d7f1b02236c81b8f6ca23b16fc66f4eb39d664474392519fa1b23ac40598cdca33b4594824505da14217b482e519b8bda1c02896c73f0b9644b28aecf69158245728ccd1331e61465e6578cde99b7336c66c8eb69b172ccc6f38b349ef71ca47bd8d8a99db1ca47bd8f9919da371a8cacd9320b225e2880ca9b155e2ac455091011529450e6b98f03168e450a8c9c7390b9a383a8a6c72709fa1cbc02d916e9b332b0455e8d9b1b3245328c8caef1b722bb28c7c58b0e69387e7e48e1f099238ec7d14cf382e633ca77acef50e7d302639c871f1f7945f639f84e922f9413e133827f209d39367268c090e5614040aa4e4d82e6302439784f902a930f6622814f187a39327f1c72909e23f8a71bca911eae2ab45604f8f9f1e1ca2789cf131c6d46362c68f88a3171ce438d904aa3131cfc39185d11cb539a68b284271bae39a2742c72d1aa63a147038fa2983b307439f50978e7e190c84b4bf7986a309c5fb51879cc213247d14e398156396471c9150a30b37940b1852ea3071cd48c0c72902ca405a8bfd06d0e6945f639f86ab0e3a37b273ec1d31cfa1cb428b8740a2f71c1c818511ba2361324396501189d21ac47e44db99b724042723c05b1c8d45e601f80a89aab175439c4c538e6e314c62c8d54a2ef0dc43a051759db630dc7ed51739546440455050219bca12a4256872900b640828b8c16501d6391a8b7c7271d5a42dc13f806d219145b672e81b702a53a5e01f87351bae00cc74b8ebca2531ca41e28f109fc73f8c8944f1999ae3782848c06f20de2fe484851258e52353c8928fcf0e6a3b0c2e58f18a2d71b0c686c4791f853bfe77f8d0c9a5334a44b450139a52259a68ccd19202545a6447889121e6433c39651678bfa18043a2516581b610fc393511b9b6e446a5f3c07b17cd414e28990529acf359c3944e21895a3882874cec321d136d66da872a9e773cec39f502ba0561caa7bac4f31ee93a3e747872aa1770f0485d4e3f80a638fa834d0690e553f8e2798fe2a2631b94898511f8d3a447a892d1250e51458e3de8700a18b431439350cda19a1c928b0cfc909a23e628afc6ab0db543068608728a2bb3d5c8a6512d8e46396a6c4ce670e01453e5538aa9229e2a8a6c1cd831fc234648098d2912ce260479e89d313d63d1c7ae90091afe3624896894d12c625f471489cf13ce3d447a28f05150a3f9c75c8d7d1b0a257c4bc8d8f1396278c7a98f331a0a2a0c8118a811a0e3d847b3900b13ea27cc7838ec721e63ce28adc6751f51379e2fd8de69de743fc77987369beb2b3c2ba8acc9ba31ca40758dd09a4f349c6fa51598e7e19542788e5aa243448439f4eef9dde1ca28abc9c11f02270a864d0c90e4d45563a0879d1f5530960538c25015d44ee396816b2275373665a8dcd1f89454e3ce8306a2a336dc19b8deca29f2a848808f64a29b2bcc69b4c8b8e5a1aac645902ca297366c69b8af322933d5c6cc90f11579451e6108cdc9e771aa42e08deca05b40b43964d239a4e348a5fbcbf719b93d064af896112aa40fc77e4cb59f8632d47e24fe99fd22b147b48af515823d5c5798f41157a3d545788f431e762d045a351459a1e450e5a291419dfe2dfa89fc88f00fe224289ecd89225944ee7bc8e58a14b25c424c896ea0af3d147a58a1d1bfa415c8524d3795ea3d046b98d369a870f041e48d430e4944e68798f6ca0b716f42e28cdea1ff43fc82d8724a26f3d047a18d37968e34da847c7410dc2423a771c9c113863b8c259872e9f8f3f1c39f4fc18e5a3f143e08fc09aeb2d1c6ba8b451dfd44d623084631d02371a899cb851c462fba898c5e90ab63ed2897ce071279362e6e38f9897d334d471d84bd1c35347e39f86550bae396a62acd351c7612f46ab4c05980a3152874c54f048a390a65bccb71f79447e761833f1cb544a60538dd71e21369e39580f31b4d44ae8959129223d43d6895912921e9407e894912b203d408e894912b204542c68959129216131e6895912918f14116822912b21d244a468f4f43a2563d0a79ad04521d23cd27add04521d23d6a713d04521d2389a77dd04521d23bea6c1cd8317d13b866c18ee09e7f360c79f4f6da1d23db26bbd0e91aed3ae68748eb89dbb43a476e4d1ba1d2346a6c2d0451b093cbe8748f2e9a3334646c55009a1d240226b8d04521d235c2712d04521d238927a0d12b1e813cee8948f3a9dfb411477e4d37a25234da77fd1291dfd36368958d8c9ae744ac6b94f03a2563c0a79cd0e9208a3ce27b1d04521d23d8a715d0e9208a38aa896d0451269404e82289369a5334a44a84da79b4e1caa6bcc4f11e21383e39c85ed1c1d349e34e83110e7d35466db83351f91375e6eb80410e5135166e38d451aa140e639285f70bfe3bdc7cb8ebd085214ec63d8dc89bb31d043558fd098ab31546ec501b825a406a806cab90ac22ada65bccb71f6d3e9612180311f49)))) (q (q (ReplayFast.packedGroup 6 0xf141939093168238ec095813314a63adc550915f13ea1394289852f094a12ac8518ef11152173477b8429212a3aaa851c88f0ee62242778cf3f1a3234a477991a31dc6260479e89d313d640246bf913d129a258c4be8e29139e279c7a88f451e0a2a144a3895f12f2363c4e589e31ea63ccc6828a8322023f847a38d011fce1c947b68d7d1dfa3fbc783900b1ec2341c5408a9715562b1c69c914b154e2a446818ef11eb2428c713512fa25e24fa75bcf3f1a3234a47798ee3234613f450e850313b614144c4872f20b2260479e89d313d6255428388dd201235fc89e894d12c625f471489cf13ce3d447a28a531e0a2a1439c874121262e140979043174a1bf45d986f11b3a35b47988bef16823f847a38d011b5a33f4394872b0df61bb48269033180a34f454c893d20a63a5475b8f49128e17dc2ff860512be25e46c789cb13c63d4c7998d0515062a548808ee113ea35947b386bf1ec23fdc7fc8ffd1a0e2a045488aad158e34e48a5914f1eb234547838fef1dfa35f466a84ef2271335639c8cd50b9a44e645491389abf45942218d4722dd33568c88b410e5214bc7078f89094a2b3c2a78f691f3234dc5798f5715822ae466a8d5f0cf231bc660846e9dc3130426990d31f3214a42a785511c79350e68c8d291e7e3bcc77191a3064e1ce41b8874121262d047f089811e7a274c4f58f47201235fc89e894d12c625f471489cf13ce3d447a28d010e4a1cd4551904d20660dec6028d3d1fca294c49e90531d2a3adc78289470bee17fc542895f153225e45578d8f1396278c7a98f331a0a2a0c54a8aab158e34e48a58aa715222a046838f611ece402c4fa8f0709aa13047f788911dfa35f47b68edd11523cb46b584431a863bdc1c784290b8e372274cd1a31a3234a479f8ee31de6141480984fd0e5e04bc39c85030e56016c0a780f506e21d048498b8520861bc437986ed01d61ca487f8ba50dfa2ecc6ce8d6d1e622fbc5a08a1d13b63f844c4905913023cf44e989eb1e8e255428388dd206e40246bf913d129a258c4be8e29139e279c7a88f451a0236b439689f31d8e37f44a38f3312be342c4bc8a851b1e272c4f18f671ec234245418a9b1e923a6439a8aa320662abc1bd8a9514a62aac6838ac7150234e4633ca9122bb2a9c8a54e998a061cac282805b029e03ac394872d1d8e27cc27e872f202604bc07a8df31cbe0dc43a08b8520861bc437986ed01e643fc5d286fd176636746b68f3117de36b44aa8e3b20b240dc095813313b6262437d85071d322a846fa8a5322bd37d606c8cca9d333cfc6948d191de63b8c8d1919109fa287428189db0a0a2624397905912aa141c46e90091afe44f44a6896312fa38a44e789e713e637f479987290e5a3b1c4a3895f12f2363c4e589e31ece3d846848a8313023cf44e989eb1ea23d146858a8522023f847a38d0115363d245a0873920862e143788d9d0dfa2ecc37d86ed047a4134819915306f634f454a87411ada294c74c90930a263cc468385f70c0a182475b8bef15022a445568ac71a72452c8a78f591a2a3c1c7f78efd1afa37d48ae872909ca1ce455c908918ce3b848b485cd20e9319e3928729078a16542a5854f1f323b146338c6b1f293b86889916920eb22a47b64df58e4a1ca41e284e50e721bc45678df50ae615dc334867520ea3af46e38e4f202a14a4869514ba322452a8afcf3f234634646948ee31de6464450e89811e7a274c4f588dd0e5e40dc8048d7f227a25344b1897d1c52273c4f38f511e8a37f47998d0b150a251c4af89791b1e272c4f18f671ec234245418a9b1a0e2a0454b8ab10e72424c7f08f471a023d245a08aab158e34e48af830718922a245488ee0a2bf3cfc8d18d191a523b8c7798a1d13023cf44e989eb11ba1cbc81b90091afe44f44a6896312fa38a44e789e71ea23d146fe8f331a162a144a3895f12f2363c4e589e31ece3d846848a831536341c5408a9715621ce48498fe11e8e34047a48b411b7208e4120915f0b9a22a4852888f1122020c759c0890e85457e79f91a31a3234a47718ef3143a260479e89d313d623743979037201235fc89e894d12c625f471489cf13ce3d447a28dfd1e66342c542894712be25e46c789cb13c63d9c7b08d0915062a6c6838a81152e2ac439c90931fc23d1c6808f4916823e248898fbd22ca22a42fb916f214a30648b450ff8e7236b409784f121fe1cb4828904d06e21cd43a085cb0caa457a87fc72b02d60cf469d501380b6054a6cbc0eb1c8d403e8078d96a14b34648d18ee31de646444a5896312fa38a44e789e71bfa35dc6bf913d128e257c4bc8d8f1396278c7b38f4d1a0a2a0c3978a1d206e3d847b68d071afa2a0477e8a971fde2aac7838ac71a2a34e47ac8d031dc32a9c8a5cac322953666397817522af1cbc05b8e569d833b04394503f9a323cfc6948ee31de646444c08f3d13a627ac77c8f471eba255c4a6896312fa38a44e789e71ea23d147828a851fce36144af89791b1e272c4f18f531e6634145418a9b155e1ca481f8f611a0e2a0454b8aab158e34e48ab8a9121e22a9c6cc503f9dc640fa696cd2d0e59455e68c8d291e7e46447798ee31fc2260479e89d313d63d1c7ae8fe512ae25344b1897d1c52273c4f38f511e8a3c145428a99155e3dac3948d8512be25e46c789cb13c63d4c7998d051506) (q (ReplayFast.packedGroup 6 0x140c395873f0e421cb427487291a6a10c427e85050e5e39d40758f8102ca460461e8e470e6a1c9439b8c1d0b9644b432485330bda162c6db86ab224a41ec7de91650a423fc46958f1f196e373c3348ecd20fe06c46e68cf518893fc67018e5c9c23140c3958d230e51356e78985cb21cd31163a081750356308e87b915498332adc69b51a99fde46a48ae4c2b9cfe142c78a8c2b1832022c08d913b184602a26b3c7450c0a3eea605cc751e5940168028406a2af39fc0ef852e9caf1cbc0e88e5722ae02ec8544c79987631e46704e4d9852439a80ac739202a1cfa710cde50a4a447c7e64bf98e7e1cb42748bf90e5203ac6f2851f1c4239346e8815517ca302c6028d671d86311409a8e611ab636dc355817f030238447f88ff503ba045c0ed84d11f56309c04851459e0645146fb501587fa13cc221901497fb2ff48ab51b79d7235f28dac12b1edd405680a8deca35346a47ac51b3a04e34da6a7c88f1dcb22440478ee4987b014c39480ed006638dc61e8d4e9c6f1ca40198e369c97392c39f51b18b26431472e87370cde3c7a74ac7411b923a52720cdcf22a538d671a87831c8146be39c8dc91c02442a8d6d0a517dd3f463558c1c9d2b1d0474a8fd10dbe1adc66f4db184ca09a474451a5a34a36c2772c88f112242ac89f8ee4a35743e46788d8a9dc735f4771513980a644e28d4cf071a293b8e7ac8efd1dc63452629cc5319c142be2f386df0e0146767c58e5d21424672728ce510e6d30ee5678737187642bc7918ffca0eb36e48a94ee19dc2452a660d0411a6d467e39c85d12315426e6af909b1a852fce54d8aaf152e2aac5638f6b1a6e452c55b8aa717e6467c548508f8e821c5c8474d7595862af47ab8f551a8a397c6b98f031ae931be6108e42a27303a40978ea699ab06b47c54ffd9a6e2fba6b7c7251a2635bc006800f0e8545766818aad229e2b1c69c914aa28b2d1c8a25199a3323b7a8b9cdfd1ea627d44f18ec71abe3bf46c38d8ea03f407c6819173155a45727fccedd1af935966838ee1954e350c5484ef19ec2428e6838d42a2bf36b475b80e91d4d3ade6d68ce105a2054a7f0c0b51cb9360e6c38d8f1abe278c7b38f4d1a0a446469b8d431a0e3d847af8a1b1a2a4164771cfef1e0d468e029814ea23b1ce436f911d20953bfe77f8e2322813bce39f8651231146468c88ef323463b8c6c1514f9de6453a89ed1a322793fa68c88fe8a1eb464487a501f9de6464480f5023a322408a858d191216131e68c88c78a08b468c779919120893cd677191a31de63cd27adcee323463d6a713cee32346389a77dd1a31df53cbe8d18f2e9afb468c6be4d019de634027b2cef31ec935c677191a31ae1340e7798d029c4b3b8c8d18e249b1b46446c64f39a3463ce27b1d1a31dc63d8a715cee3234638aa7aecef31eb93c1e7718f069e7f3cfc7718fe09df33b8c79f8ef89abf3b8c4e54d439de62a0272fd19115e134a669489809a3334644a64d099a52260a70bcee3139d434e77189d2a2333bcc54151159de62a126a2d19115e5381e8c88af49eeb34644a54bf595562a448aecac722b9465e65c919697f71c945fd8bf49c6f03b47e64d37a3222a6c54b8ab1158a3da469c8d3720462bcc8b98e369b5f03ac6d74f9382d6330e395806f1aad45668ac85cb0e7d3c3e7878728a10f05ac69d4f8f9cf614bc8b28e78985730ac6a94e4b8b96392a6fac6f10a0a1bcc283850309fa404c395872f00b604cc6f9812b029e38ec07580f501e636b43928df520423e3c396908719861cfa7c7c72f0e5640847c787410cce33f43358ce30e5205ac7c984ef1eea37ec39f8e07064e3514829852f08861ce27c9c72f0e5605ac8108f8f0e82199c67e866b19c61ca40378d3b1f26417c7039115064e446472081ad011601f4869511580de1ca439f84f10ca24454732916501b2414c2974f93a0421ca47c9873f09e219448324f938e5e01bc8108cc3064e0c3c74c81ad1f1609f47bc86931f260cec6eb80a89d3301bc397816b1aa6396489d8f17186202ec7c54f8f8e563e3c1908cc30e5a05ac0e88e5900de34ec045807d061e3a24869d0b71f15330e3338cfd0cd6338c394905f09ca330c86990650e6a3b0c0378dd704d642ec8738d0b81ae035476a4dfb8e5213bc6fd4f8f8cd6199c394873f09e219448438e651f1e1cb40b581d11aa537d627e872f0a0a404c281872b00b6053c07a8dad01d61ca46f9812f143a276c37e8bb30a0e1bb437986f11bea1cfc685872d20a2413439a91590b961ce2685d1a31a3234a479f8ee31de62e8c39f9013025e016c0a780f520862e147f0898920b2260479e89d313d63d1c075895511ba40dc8048d7f227a25344b1897d1c52273c4f38f511e8a34046d687291b3a44bc4a3895f12f2363c4e589e31ea63ccc6858a851d321cd4551904d20663f9c70b905115321d046b689f5155e3cc47b38f611a122a0c54a8aab158e34e472f8a531a0e2a045488aa717de43fe39c8b412126452a72fc1e319953a6602d814f01d61ca439f91590b961ce26fac5030e561bc46fa8505202637cc281872b00b6053c07a80eb0e523a6489784fd0e5e04bc72f83710e821ce437d86f10dda262428388dd13b6287481b905901e625546d68b8520861bcc39290ff174a1bf45d98d9d1ada3cc45f78d431abe442c30485ff0bee) (ReplayFast.packedGroup 6 0x38a470b89e71ea23d147829115128e257c4bc8d8f1abe278c7a98f331a0a446454d8aaf1e7e3d1c7ae8fe71a6a2ff485280531d462ccc59a8e5d183e02dc7904f439b6e1d0469a816b03a2134c8378c55186e01f47ce8e091bae029a868c74106e6294c27e8a1d0a06276c28289891da2416481b9009086223746bf913d1a32258c4be8e291c2e279c7088ec7128e257c4bc8d8f1abe278c7a98f331a0a446479f8d291e7a434c4f58f471eba3d447a28f05222a3f9c5a088a91a6a421c7f989f31ece3d846838d4317fa223c44890ab227e44a4047912d193633d48a690cf20aa30665668c2f18312ff650e8f3f1a523cf486989eb1e8e3d748048d7f227a34644b1897d1c52385c4f38f511e8a3c1488a8fe7128e257c4bc8d8f1abe278c7a98f331a0a446454d8aaf1ece3d846838d43152e2aac5638d391b3642946059137166632746b5836506b62ff489650e9a0b2276c46e90370e8222a469a872d13ea05ac87981d1210e41b46619069222e30dc66e8c4119ea43f46054e1f8e820dcc529836f09fa287428189db0a0a26241ba8ed120b234a479e90d313d640dc804843111ba35fc89e8d1912aa258c4be8e291c2e279c7a88f451e0a445479f8f471eba367476f8bb306e22e8c7988d4b22662d0482288a91c2234d46938ca90dea421c39689f31d8e37f44a38f3312be34144bc91191b1e2a6c6af8f4913c63d9c7b08d071a862a5c5588e1f0caa1cd45519129214a302c8d580351fe607b4133916521d23e22894c88f112242ac89f8ee5083644b466f904f0e6e2b348d94c0b943a3cfc6948f3d21a627ac7a38f5d201235fc89e8d1912c625f47148e1713ce3d447a28f05222a37f47998d0522322a6c7a4894712be25e46c78d5f13c63d9c7b08d071a862a5c5588aab158e34e46cd90a5226e302c6c54e1f8e820dd4768904506de140c693908713e61cb437986f50d2e10c46ce8edf17660dc45d18f311a9644cc5a083731c2213c44548d351f923e0c8b28e1f0a5d3e0e52984fd143a140c4ed8505131241646948f3d21a627ac81b900911ba35fc89e8d1912aa258c4be8e291c2e279c7a88f451e0a44546fe8f331a0a446454d8ec7128e257c4bc8d8f1abe278c7b38f611a0e350c54b8ab11e7e3d1c7ae8f491fe61c9483284c909a214bc448843d088a3db46be8efd1fde3c1c68a8f5922ba2ccc59a86190512453439b8ddfa26a3a727f9c0f3195a3e9a864c735047a413c86482631fe602b2656c0531cba06bc7534d4b8e820dd46ce8edf06de2ecc1b88ba31e622d041b98a531da2411470884f1206e4024328830505f6352c72d8fc913b6349c6548f3f210e1cb44f98ec71eea416469484310dea13f428286f311ba28744c48d7f1c62348c79e913d1eba2554869894712c6257c4f5897d232a25e47178e171b1e3d144f38d5f1e0a37f44f191151e663d9c6828f612232341c54d8d431e922a5c5588cad1f46419471d8dde995b294c27e8a1d0a0a26247639009086223746bf913d128e25544af89791b1e357c4f18f671ec2341c6a184f1115234d426484d10a5e22448b28f6d195a35f43928efd1fde3c1c68a8f591a062ab45638d9b1a723e0c8948e3b07420e8c72390d10e6d44a64aa88a91eda35f477e8fef1e0e34547ac90091afe44f44a3895f12f2363c6af89e31ece3d846838d431a06453c56191491a8a381c3928d351e2244a41cd839d07262a8c79691371e6a403c72f8f43168e3bfc5a28f03166a46ac30c904f1ef93e0e32884f10e6a164c89483c507463e0a82fc66f20be3e7c39b4c27895a19442788d350e5a30f40b58e6303a2421c6618c551aa641a46208fa31e224274392839d1f0f19ac7d44f9f9f4641947cf8e3b0e4a375c02a8f869b53373c67d86751b521cdc0a9904d1b594116281872aa00f401c28c4ed189fa1cba7b9c23d1cd9366e7b48d9b21e22b0283fc41900fe41048968d36986b379407991a29f2308f416b8306a26f381c79a8d7115522b0c8a4900f1a8a397c89b50f995362a5c55890f8986f30b48aa8c3718623e42616cc2d186a3e428c6c5ed2319445e88b872c9c6f45943e1852ea07f34d485084330bda1cdc02d8e031f1543e639b904f21f138462828e11207e38dc3a0907f0a061cac3948d3501d6355c7498c3d0e5a139c39c8443230a365c39b9193202e1cd271bc3711c2141fe70883770a061cac39480eb230241fa7fac737159e438c69b507fa0fe384481f85030e561ca469a850521c20cf45d284fd0e5e39d40b9830d0672416407590371312287421888dd1b3a2ecc45489db12ae1cd45508ff51ada3cc439c8b4121260dec0b28d972086294c71b8f731f9e1cdc56687250bda162c8888b8517de46dc78f907d1d4e3adc7f883951be6314404c8f2d1da22a244479044a36f40246bf913d20b226243948dcf0cea19a46d78cfd18a2338c54491b6a22305946cb87370b1603ac17d91111e3e053a7fac3711c2141fe70883710e8132de6a790a4a07f1c648bb51b7a19a46dc81f4c7986963c5287ccacf1ed63c8c5f7873721f231e2708c5030e5234d461e8e10a24b3cc476f5089a11234da7e8c73f09d23f4283ccb33166a362c1b2835f19ea41e2896d0f919ea362a8a2cfe9157a44cc7aa8f311cbe367c76f8f43176a424c8a24c1d9cce455261ec4fd1d6a1cba708c7391c22))) (q (ReplayFast.packedGroup 6 0x1cdc5668ecf1dff27cc7b38eff1ec242ac683905b1b16350c8d94ecf82d607446618e33027e3b3c03e9175183e33728afd1ab214932de4548c1520da46ac4f98cb69be71cd401a80f300a63c9c753812b1fc237cc8d182f705f20b547e9915f1f4a3b526f9c12b0e6a0bf418081691fa6390c76a81ef1b593f8606a8fe099f71d041ba8ed11c221cb4867816b03a233ec3258c551cc63a1409a905f86923b6a613c36f0a0a140c2e587351e260dcc1b88e1109e20dd469a865105fe0c1417d8303184e39848d1872520be36ac075803f1d9a438406b80d51e4e3f4c7218df3025604bc76a8c3ea0bf34d482f9065099214bc30d861d0e021a5466b8dc708b2310a685c74106e6294c1b784fd143a140c4ed8f3f0a0a26241ba8ed120b234a479e90d313d63d1c7ae9037201210c446e8d7f227a34646a585cb15461cd47898ca11b3a3b7c5d9837117463cc45a090451152384469a8d270d2e1bd43798d23210e255439689f312c63b1c717897d128e3d14714895f1e0a385c4bc911513ce363c7f38dfd1abe3ccc4f18d051ece44647b08a9b1a0e2abc6a18f0b22664344851912901ae035401a80f300a642947938ea716662cd48d5812b051607b43a1801917c63832785c6c905fe0c1417d91a30e4a422c78587370b1a3a7466c86949e17349c2e587351c8e016c87790131c7603d40738eb702563c2c6eb90c91a16356a8d1c0f323452f962e587351e2636ac0759179058600fc76680d701aa3c9c1838127025608ec5f287429e9728743a08ed120b234a479e90d31eea40dc8048d7f227a251c4b2897d1c52385c4f68ef91152433475c8d7d1dfa25844bc8d8f1abe27a47a88f4f1eba278c7a98f4b1e0a44547f387251c2211547f78f0720163d34682911915362abc7b08d071a862a5c83f8e2717fa3d644f9915d02d607446c58fb31db538966948f3d21a63dd48048d7f227a251c4b2897d1c52385c4f688a91d7235f477e896112f2363c6af89e91ea23d1478291151fde3c1c4f28f531e66341488c8d371a86341c7b08f671c4a43cc4f951b985ae391c02d904d01ea039c75b4c2f8e5a05ac8438e5719863b6c6b7cc1f028639226a5c74106ea367476f836f17660dc45d18f3116820dcc529879d1da2411470884f1206e40244548d4b1bca12b425384a5095644cc4c490591a523cf48698ef9185a2554218850309fa14a446e89db143a35fc4f58f47227a3d7468c896312fa38a470b89e71ea23d1478291151ade396c8ac8de90c9611e439a8aa31f2224fc7f390cf0e6e2b344a385ed2062257c7c489791b72363c8a98d5f1b9e0b544f187011ea6399c7998d0522322a6c5578c1713e63d9c7b08d071a862a5c555907f17fa429407980531d96457c5998f27025640cc145828d0c1a2a445538fe9208233943a18fa581ae3e9283fc88f112242ac20b907e982f05ac0e88c17198535be3a0836f1c220dd427890451da20dc46a58c2d0a06276c21888dd0a5213f44aa8d9d1dbe2ecc5d18f31095a44cc4548d2719521bd48438f890e5a27cc6dc8d6f0caa30ba6b7ce110e820dd476890870e5a3b1c4f9837314a62874253898920b234a479e90d313b627ac81b90091afe44f468c896312fa38a470b89e71ea23d1478291151b3a3b7c1b78bb306e22e8c79884ad22662d0439a8aa31b4e428a617ce111d8e25542539059131212b46f28b4106e6294c3ce8371206e0dd470787371c8e0b5c8098e3b01e603d41838dad0e4a0ac41e28aa122c222445fe4c2d8912348c72d4c17828a3b6a851cd291e7a434c4f58ef91c5e3d3c7ae8f7512c625f47148e1713ce37f48048d7f227a251c4af89791b1e357c4f18f671e9a341488c8a9b1e9222a469a8a1d18163d8485191289c3f2b348068fe89a971d041b7879d06e20dd476890451c2213c469a8d4b0862140c2828e1f1a46059407591591bd2423481f8f270e6a36dc01f81272122459406b80d522ae3e247dd8db9060e373c16a82d10e023b64733828b1f55424601f8e7502e603ac79381650e821e747f8909120de30940288c17186e30b45f2905503aa075c0d58743185e3b3411d8cef05aa0b44874ced519c1387e3a0837314a60dbc27e8a1d0a06276c79f850513120dd476890591a523cf486989eb1e8e3d7481b9009086223746bf913d1a32367476f8bb306e22e8c7988d4b22662d048228e1109e222a44aa896312fa38a470b89e71ea23d1478291151c3e396c8ac908d0c961cd45518fe721d2459406b80d50a5e433c76384cd0992133c4a3889113e6257c5fe8dfd12f203cc029905d1e66363c7938ea71f7634146af812b2232278c7588a9b1ece2a545578f61155642946838ac71b362ccc6a18d39226e0a2c6b7839f074a3e72867c7411da241644ed90371152384439689f502d643cc8438cc320d2310487e8bfca1d31d041b98a5309fa287428189db1e7e14144c48ed120b234a479e90d313d63d1c7ae9037201210c446e8d7f227a34644aa896312fa38a470b89e71ea23d1478291151fce36dc5a088a91c2234d48748ec7128e257c4bc8d8f1abe278c7a98f331a0a44648688f4313e63d9c7b08d071a863bfc4478891215644fc26284d1099a023c896914d0e6e2b3469b8ab7204e37348678cf5185e415277fca1d20b234a479e90d313d640dc80488dd1afe44f468c896312fa) (q (ReplayFast.packedGroup 6 0x3f8c6be8efd1fde3c1c68a8f591a062a9c56191491a8a35cc5a39141168a3c0c72f900f1eca2a2c86c914d159a3d5455e8ab9204e44d466f8cb31f953f8e7b68eb922d243348988ce2a1d739747ec8141028e0c1a66cd08b1f92336482d861d1f6a3a948754c279da21c6468585030e56348c69390870e5a1aac70884f11a6a19446138fc9068a2fa46d38fe30e49309e39c8ed10e32342c281872b1a46349c843872d0d2e34d47854d75817204cc7ed4f638caa172c36d50b586ee3b446858e1106ae42d428190870e5542d6278872d0a261aac63b86f922fa0dbc85a4d659ec2359286dd03321b23adc6d68e89009a070c758c1cd1d61360e7f78f0712f2363c6af89e520163d34682911915362abc5628f691c0e360c86d51278dd2449a86dcbef16fa2fbc5bd8c8f0d0e433486d8f631c563d7c6838d43152e340c5558aa71ae946b687e91ac9a1713f4397506b827244ba787c4ad1e1e430c76186530e5a1cd4135906f03263e8279cc73f1e723c1c8058f611a0e350c54b915d1eb2345471389f512aa1aac2448e6099471ce439f8e9f20b6328c83550058e5603d41898e1a990f1cac6d383551d4539de73b873e9d3f1cfc66f905b1d3d39de7308e770e7e396c6d58e69190d463e39c8f1304d6463c7de4d61995235848028fde9da31d0476883710e7d31e66eb80a91ef2022c63c4cf399e61caa854c653078a431a88bc72b0e5a05ac0e890871cb2354c88b830f1e2e0d2c8544d4b8c8e43746e38df8a08b1cac0b581d1210e351c19d830f015631e47bc4ef9943a34a479e90d313d638bc7a28f05222a2a6c5578ef91e8e3d747f388a920fe4292726ce4d01593b4639c8e1109e21d041ba8d9d1dbe3b4469a904506e20dbc1b9879d17462ecc5298b411e62352c6508f130b961cd455184310a0613f428288dd131237cc6858de5095a129425591b922661cdc5668c2712aa46cc6d54c278e4a28744ed8f3f0e820dd476890591a523cf486989eb1e8e3d7481b90091afe44f468c88a91c2234d44b1897d1c52385c4f38f511e8a3c1488a8fe7184e44248678ec7212e251c4af89791b1e357c4f18f531e66341488c8a9b155e3dac60589f302d643cc0e890872056330c7b68c411afa3bf47f78f0720163d846838d43152e2aac563905f20662a44553914b1fd22ccc59a8ab9201a0d6c30691351e96338a82fcdad20be3382605ca1d201235fc89e8d1912c625f47148e1713ce251c4af89791b1e357c4f18f531e66341488c8f3f1a523cf486989eb1e8e3d747a88f451e0a44547f388a918163d9c778907e9c671cd43a0816b03a240ac0538cc31c6634fc01e8c4100fa02040cd819d186e337460f8e4917da05340a18edb1ede0d243a18ce10562304a884c64b0cea4422613ca1d13b61d0476890591a523cf486989eb206e40246bf913d1a32258c4be8e291c2e279c7a88f451e0a44547088d270d2e421c86789f31d8e428a685c7410a0a140c6a585cb0e6a3c4c3ce8ed1208a34d46858c2719f636ac0b291b381d60b0c01f8e7517ca035c06a8f27024e05cc17c82d505a23b647e981f919c133ee3a083751b3a3b7c1b78bb306e22e8c7988ed1208a352c6858c27226634d478985cb086214146f9837314a613f450e850313b63cfc4c490591a523cf486989eb1e8e3d7481b900911ba35fc89e8d1915461cd46508b410f3a384427888a912aa258c67d897d1d8e38a44a38e1712be279c4bc8f511b1e3d146af8f0513c644547a98fe71e66341488c91b323721cdc56685ed21a24594297850f0a223edc4f98f671c8a302a7dbcacd0e6e287479f874106ea3b4482c8d291e7a434c4f58f471eba172c5519037201235fc89e8d1912aa258c4be8e291c2e279c7a88f451e0a44547f38e111d8e1c94650816b099e132c62a8e611f3a0efc1dd839b073a0e4c8208f2d1c4a2ccc59a835b0c0e18547a587451f6e157c6de50d18e820dd476890450f3a352c2e587351a16309c1b78505236646e4566873706e6294c27e8a1d0a06276c4c49059206e402421888dd1afe44f468c895512c625f47148e1713ce38442788b411546367476f8bb306e22e8c798913319f63b1c4a3895f12f2363c6af89e31ea63ccc68291191e7e34a479e90d313d63d1c7ae8f511e8a3c1488a8fe71a6a3c4c6f98725194222a48688f431dfd39167b090ab1a0e416c6c58d432047409c8114f438e6e17b42e587351e2613c40b58f4318aa39147308f9d0c96132c6e3852f0cd2187421e84451bbd46ce3a0837314a60dbc27e8a1d0a06276c282898906ea3b4482c8d291e7a434c4f59037201210c446e8d7f227a34644aa896312fa38a470b89e71ea23d1478291151c2213c48228b411a96172c5518d0b1b3a3b7c5d9837117463cc4613913319f63b1c69a8f131be61cd465088a905fa0c040b481612366459406a91570a5e43a44f990a31816223c04c8c6f1dc943a639a8d3502d6421c81584cb19863154620813f1f3a3b6c7ed8dd7069202e48748fd2a367352c2e58aa30e820dcc52984fd143a140c4ed850513123b4482c8d291e7a434c4f59037201210c446e8d7f227a34644b1897d1c52385c4f38f511e8a3c1488a8e111d8e251c4af89791b1e357c4f18f531e66341488c8a9b155e3cfc7a38f5d1fce34d48228f131be61c9439a8ca1168222a48688cb7229a) (ReplayFast.packedGroup 6 0x395c82f8e591aa6099c6108c51013238327c3c4f10ca212b47888e611f4614bc8ab839d1f0e446a7fdcc270e723b4438c8e1109e2459427e88dd1a16140c3958d351a4e32a4843872d0d56144c63b852f1fbe372428286f50dd6379425684ab080a3eec8858ffb1ffe3c4c6918df312aa40a2613c739216a309c70884f11da21c6468585030e5634d485e8f150e5a1aac2898f630e6a3fdc19e8da51b4e41bc7c08725205a023c8a687372212427c6c68d309fef3844768871909e2309c78a872d0d563d8c5518a53216a13f450e850313b614144c48d0b20b234a479e90d313d627cc7178f451e0a445481b900911ba35fc89e8d191d8e251c4b2897d1c52385c4f38dfd1e66341488c8a9b155e144c63b8d350e5642f48498bb311522e8c8be90971cc232847898dab0b7a370482d86510c963f7c6e4895506ce0d7471190af0dbe2e142028ea912be37cc5a08dcf1fee3fec66889790e4a19e48128d2d1a62363c8138455219a32447398d5f158a3ae405e89e31afa3ed47b38efd0aaa15b483b8f611fde2b341dd8d071e0e46447b48d5d1a8634545f78e0715162a5c7ac8f311eca2a445558d9f154e2b045da9149201e37dc6a28e5f2286343a78acd35216a3b4438c8d0b0a061cac85e8c271c22421c19e91590e6a41b48a687371e2a1b746c6c6690e013c567088f15095a2e1428f8ed12126294c85a84fd143a140c4ed8f3f0a0a262438c8d0b20b234a479e90d313d63d1c7ae8c270e56421c19e9159154640dc80488dd1afe44f468c8d351d6a25544b1897d115243cc7b68d7d1b0a3d048ca8e1713ce3d447a28f05222a3f9c39a906d229a2b348b98f331a0a446454d8aaf1ed625e46c78d5f13c605ac66180f520d21c9439b910921fa3bf47f78f0720163d846838d43152e2aac5638d9b1c0e3634883906f011a2e8c2788bb3204a43347138f591a062a9c56191491a8a3cd4355917d0332371c6b791a706ba3702812cce31b7a409278aced12126294c85a84fd143a140c4ed8f3f0a0a262438c8d0b20b234a479e90d313d63d1c7ae8c271c221cac843833d22b22a8c81b900911ba35fc89e8d191a6a3ad44aa896312fa22a48798f6d1afa36147a091951c2e279c7a88f451e0a44547f3873520da453456691731e66341488c8a9b155e3dac4bc8d8f1abe278c0b58cc301ea41a43928737221243f477e8fef1e0e402c7b08d071a862a5c5558ac71b36381c6c6910720de2e8c85e84f117663c5429790a30e02399c36e8d6f1cee06643288dbd13ea2e148668d71154e2b0c8a48d451e69428e70884f11da21c6469a90b50a0a342c281872b217a309c843833d22b22a8c39a906d229a1cdc5668f150a5e424c52984fd143a276c79f898920b234a479e90d313d63d1c7ae9037201223746bf913d1a323ad44aa896312fa22a48798f6d1afa36147a091951c2e279c7a88f451e0a44547f391731e66341488c8a9b155e3dac4bc8d8f1abe278c0b58cc301ea41a4392910921fa3bf47f78f0720163d846838d43152e2aac5638d9b1c0e36348838ba318aa2ecc8518669170a39dc6de90cd1c4e3d646818aa7158645246a28f3522fa371c7348f9c9e6b416450e88dd13b61cac81b87191b3a27d479a900f1cbe44ac5f78f311ada0d9c1ae8c2e9e2b294c85a84fd143a140c4ed850513123b4438c8d0b20b234a479e90d313d640dc80488dd1afe44f468c8d351d6a25544b1897d115243cc7b68d7d1b0a3d048ca8e1713ce3d447a28f05222a38448b98f331a0a446454d8aaf12f2363c6af89e30e5605ac66180f520d21c94613910921fa3bf47f78f0720163d846838d43152e2aac5638f3f1e8e3d747f38f6b220e421c19e8ba309e22ecc6ce85131e2a27d4733835d1a2a1c046b68f590cde3cc46818b8517de2a9c87f4f159cfa144c6b7808b1c7135be76d8d6f1e29428e328866b0cce39da613c8dd1c2213c47688d0b0a061cac69a8d271952421c39686ab0a2631dc7ef84051ff63ffc6138de5095a129c2558ff31a46255429484fd0dea1bac39c902994a6262476887191a1640dc8048d7f227a346470885030e56421c3968ec7128e259482c897d1c5227cc4ed8d091e7a434c4f58e2f20ae3c1488a8e1713ce37f44af89791b1e357c4f18f671e9a341488c8a9b143a3d846838d43152e2ac45c286ab09e2144c63b9029216a2ecc6e48ea91bc20d8c1b88e2317462d04824910b1f7e416c2de8735154636e464b91b921462aac2cc8acd17de2b1c6cd90271e62381c5608d9f1eae2ed46a28df71ae6343c5a39141168a3c0c72f8f55157a2a9c5488a8b199e35742318c611f95309e76887191a16140c3958d27210e1cb43558e1109e2144c63b8ca90dd61ce46e48c2706e23782613cba31a6a3b4438c8d0b216a384427885030e56349c843872d0a0a144c29786f50dd61bcc6138ff30e4a2e1452984fd143a27cc4ed9037201223746bf913d1a323b1c4a389651a12262479e90d313d638bc7a28f05222a41644be8e291c2e279c6fe8f331a0a446454d8d2312aa257c4bc8d8f1abe278c7b38f611a0e350c54b8ab119521aac63b8fdf080a3ffc8148697176622a46e48445087a3aa46f0836706ba0d8c7118b4119b23b0c32a86430d921cd45518fbd21462aac6dc8c9722662b1c6cd85991e62381c6cf8bb51bee343c87580bb017a))))) (q (q (q (ReplayFast.packedGroup 6 0x3fbc77e8efb127e24f487e8f2d1ad611f45f0839922b63fd26b9ced10e32342c281872b1c223e1c39f8c271a6a37fc843879f06660cec7ef843109fa400c272830f1d320734620902b1152367481b8ba514a6276c8798e3b17662d0439c909320b203cc75a895511ba287428289891a52468489e8d1912c625f46ca90d313d63cfc7a38f5d1c52385c4f38f511e8a3c1488a8f6d1afa36147a091731e66341488c8a9b1e9227d488b89791b1e357c4f18f671ec2341c6a18a971562410c6b68f310f6a1c9406a80d722ca0c1417d8eb702a633f461c81ad026e44bc7c58efd1fde3c1c68a8f591a06453c8ae8aad158645247f68ac71b3635147038d73168e45045a28f031cbe2f74337858d1af61c047df8e3d0dba1c146508ce30d2a372423e8e1497bb1cdc567827d1eaa3de455e80a91c6a2f74871500394a6140c4ed8ed10e32342c7088f870e7e309c39590870f3e0cec7ef90591a5222a487991a1227a346469a8eb512aa258c4be8d9521a627ac79f8dff09fa28747a38f5d0a0a26247148e1713ce3d447a28f05222a40dc7b6843111ba35f46c28f4122e63ccc682911915363d244bc8d8f1abe278c079902b0e72424c5a09165176631040b58ba51b3a400c060805b02861cdc5668fdb1f5a17b41b491571cce35b425687011e622e1433a904321fa2fbc77e8fef1e0e402c7b08d071a862a5c69b8ab1156e457462b8f5919c2389c67e90cd17b1400e529850313b63b4438c8d0b1c223e1c39f8c270e56421c3cf833306763f7c82c8d29115243cc8d0913d1a3234d475a895512c625f46ca90d313d63cfc6ff84fd143a3d1c7ae8505131238a470b89e71ea23d147829115206e3db421888dd1afa36147a091731e66341488c8a9b1e9225e46c78d5f13c603cc392902b0e72424c5a080d501ae45945d9830f188238ec0b58ba51b3a400c6f284ad170a0dc48218eb71ada33f461c8f31225e2fbc77e8fef1e0e402c7b08d071a862a5c558915d1eb2345471389f5219a3cb46b583931a4a2f648cd8e670dba33b439a8aa321b62aac5488ac7154e34e487f4bd98cd219d46714d8982a63b6c6e78d889a4b1cdc56782d7202634dc0958ab71fea34945ec80a8a0071c6429791570a263a62655d13b22ea050c74c4fdf8e56421c1878d351bfe42b42188d479a8e3a240b590551cba30c40a184fd1f59309e5298f87174a1cfc76887191a1640dc6ce88a91c2234d46938ca9184e459439c8b41212612ec39589db210e369470d872d13e605cc7498ec709ca14bc7ba90e1086212b425380f312aa23745c2898912c60ddc1b8879920b203d4684897d176635b48218f3d1c521bd43758f3117de434c4f58e2f20ae3c1488a8c751fbe41246e484071e2632ac88590030bb5309e2188ca91a4e294c7c38ba50e7e3b4438c8d0b206e40246ce88a91c2234d446e8d7f227a3464281872b13b6421c6d28e1b0e5a27cc0b98e931d8e13944a389651a1214144c490591a46369c07a8f3d12fa255439290d31c5227ac71790571e0a445461384ad094a2e141bb83710f32410c5d98d6d1e521ce45a08f31212642f45f786f318ea35847ef8e95197e32f42028d3d20021a3464c8c971d4a45bc74e4c75a01235fc89e8d19128e25946848f3d21a627ac79f89f31c5e3d3c7ae897d1c52385c4f38dfd12be25e46c78d5f13c63d9c7a68d0522322a6c7a4872d0e7e31d48558c771e5a38ac7138db71ebe3e84683826b1a861cd454b910122b9309e69a8f870e7e140c3958e111a4e3b4438c8d0b1b4a3a4c843872d09ca369c39290bb1a462fa4863852f0dea1bcc7618cc71e5235848a68c770e6e36dc7d0826b1b62463c39c87351cba186478f4f8788623e1c61380d9216a140c3958ed10e32332c7088e3906f61cb435584f10a2631dc38c873922fa42bc82d4e39984e077c7c380d9216a140c3958ed10e32332c6858d35210e05ac19e8cc31c721aac2898fd122fa1cd4836873906e6370c73386e11add38e6281872b184e3b4438c8d0b1c2205ac661908709e2077c7c380d9216a332c69a8e3901161ce485e8701214e399c6b74f87984e140c3958ed11a16384469a8d2719521a5c6a090870e5a144c7fdc72d09d61aac38c909f18ee1ce46e483731bc1309e2188e1109e23b4438c85030e5642d469a8c2722ca1ce47fd8f870e5a1aac2898c770a5e12b42528ea9067a0dc46d28dc11f02343436d4ea98a261aac39c84f10e3245f484b8ca10b7a416c6e08fdf1b92380485786df1e120d8c2028ea9192e4004668868c9f0f38447688719216a13c4613850513123fec39c916509fa23745298d0b0a061cac4ed8bb3115234d4843816b067a355c62a915918823ad4815906912aa1c947c38b851c1a1aac2898e610a5e192c23c8de519621b7c36e8ca3204a31cc8d34cb189e21aac730864b1d8645f465085130e72456439a905123721cdc2f687011b9e19a418390251b723efc7848dc91962469a706d043143a40dc8048d7f227a43cc7b68d7d1b0a3d0468c896512fe465470b89e722e63ccc682911920b225e46c78d5f13c63cfc6848d9521a627b47a38f5d15463d447a28f05222a3f9c19e8ba30e72424c5a080d501ae1c646ce89f51ece3d846838d431c1a2fbc7988d6d06c2395a706ca9b155e429449f893d21fa044c08791091fe9395e39a836706ba) (q (ReplayFast.packedGroup 6 0x3cfc7178f4f1eba3dd481b900911ba35fc89e894712ca25f47148e1713ce37f47998d0522322a6c7a4895f12f2363c6af89e31ece3d846838d43152e2ac48ae8f591a2a3c1c7f78efd1afa3db44478891227e023c7448cdd1f1609f460c4c7593b6262482c8d291e7a434c4f58f3f13e638bc7a78f5d0e563dd481b90091afe44f44a3896512fa38a482b8f05222a385c4f38dfd1e66341488c8a9b1e921ce48498b4122ca34d4679872d1c3643846d380f512aa1c948218eb712be2fbc4bc8c751b1e357c4f18f671ec2341c6a18a97156245747ac8d151e0e3fbc77e8d7d1eda3ae444788911e5a35ac04d8099082e106c20c838b1f4238043a28c4d0c0a3a347e98db91f7d380e7ef8bb314a631044f9850313b6384476887190e5a144c27285051312342c82c8d291e7a434c4f58e2f0e563b1c7ba9037201223746bf913d128e25944be8e2920ae3c1488a8e1713ce37f479f8f4f1eba34d47c3873f19e6309c5d28d9d1152380c695805300b6013402887250e6e2b347be8b8506e21e646b6873916823cc484990bd216e12942558be906660cec18680a70156410c5ed8bef12aa257c4bc8d8f1abe278c7b38f4d1a0a446454d8f4909fa28747b08d071a862a5c69b8ab122ba3d6468a8f071fde3bf46be8f6d231f224420b841920812fa669a8739217a424c5a0873f0e561c9485d8acd0e6e27cc4ed8d291e7a434c4f58e2f0e5a3b1c7ba896512fa38a482b8f05222a385c4f38dfd1e7e3d3c7ae8be91b4a386c8708f8101ea2554821895f17de25e46c78d5f13c63d9c7a68d0522322a6c7a4918f01563e846db8ee91f86317c20b846508ba41045ec8d37214e350c50e9098a31f1ce439b872504d6463c39a86090c0a41f429986690cea3e5478d8f7aa16f34d47088ed10e323104396851309ca141468585030e563e1c39f8739217a424c5a08799170a1c9485d8acd0e6e294c4f989db131241646948f3d21a627ac7178ec71eea40dc8048d7f227a251c4b2897d1c52415c78291151c2e279c6fe8f3f1e9e3d74679852f088a10f427e8a1d1e66341488c8a9b1e9242dc199833b061a029c055904317de2f6c4aa90c318aa0e5c22c84551f023cb4712900d1e3a34b25edcbdb0e6e1cac679872d2172059473a811d0e6a3e0483e8dcf0cd219d47668daf1b8e04ac7e080830e8641c41838c0f1ee1430e6948f3d21a627ac79f8e2f1e9e3d747638f7512ca25f47148e1713ce37f47998d0522322a6c7a489551f3a257c2318461218542de4ed8d291e7a434c4f58f3f1c5e3d3c7ae872b1d8e3dd44b2897d1c52415c78291151c2e279c6fe8f331a0a446454d8f491a6a2fa470d90e101ea25547ce904312be118c2308bef218725e48208d8f213634da7becd351f0e1cfc70890bb0e6e3b4438c8c410e5a139461384ad0cde1ce485e858d20fa400c7be8735074642e48614d4b9a961cd2701cfdf1766294c62089f30a06276c7088ed10e321cb428984e50a0a262468590591a523cf486989eb1c5e1cac7638f75206e402446e8d7f227a251c4b2897d1c52415c78291151c2e279c6fe8f3f1e9e3d7469a8f870e7e33cc6138ba51b3a22a47248e5d214202ec05b8db1014e02ac6eb8e0312aa257c1b8879912f235b439c8b411b1e3cc48498d5f13c63d9c7a68d0522322a6c7a48e99170a42dc6f28ff101e603d48218bef1a660c3c66e808f185222445448f6d152a35f45588efd1fde3c1c68a8f5f1a0e350c8ae8f59143a429c6e7916c9a67424c4f989db131241646948f3d21a627ac717872b1eea40246bf913d128e25944be8e2920ae3c1488a8d351b4a3e8463a8f81035e36dc0a98ee91b9e42bc69950b794a6276c2728505131234a479e90d313d63cfc7178f4f1eba1cac7638f75201235fc89e894712ca25f471490571e0a445470b89e71bfa25544af89791b1e357c4f18f671e9a341488c8a9b1e921cfc454852f088a10f427e8a1d1ec2341c6a18a97156242dc187830d19ba410c0478bef112245747b68ee2a16f1cac69a8be91c363ca47ce80f5216e118c23090430e6e2b348208ffc9d33392485084e50e3212b418290031fe238ec8614e038e5603ac08f8e02a0071b7433387009fbf3e1c1bb873e9883140c4ed8f3f1f0e1cfc3958ed10e32342c6138a53174a40dc6ce88a91c2234d48798dff210e05ac8d08f6d1c761e7c199833b188244f45d98d191fbe035c06a87391682424c82c8eb5205603cc694895512c625f46ca90d313d610c427e850511ba28744c48d7d1e8e38a46c28f411eba385c4bc89e71b1e3d448b98d5f1e8a3ccc4f18f051a0a445488c8a9b1e92400c27289f5222e3d9c6b68f611e62341c6a190431d32030402d81431f5a1cdc7ed8e670bda07343808be10cde2e145f74e999a6a3b4438c8d0b0a061cac7c3873f1bfe421c6208e11184e1e7c199833b1fbe40ac4548d9d206e2e9452989db21e638ec5d98b410e72424c82c80f31d6a255421888dd09fa287428289891a52468489e8d1912c625f46ca90d313d63cfc7a38f5d1c52385c4f38f511e8a3c1488a8f6d1afa36147a091731e66341488c8a9b1e92400c27289f5222e25e46c78d5f13c63d9c7b08d071a86410c6b68f3101aa035c1878e99039a2f845f78b85060a0bec6b98153214233525f0ca9b152e2ac47b68d7d0e4a45747ac8d151e0e) (ReplayFast.packedGroup 6 0x279c6fe8f331a0a446454d8f491d921e9427791650a5e25544af89791b1e357c4f18f671ec2341c6a18a97156245747ac8d151e0e3fbc77e8d7d1dba3cb482383971a4e3e74264908c9d17294c79f8d291e7a434c4f58f471eba38bc7a28f05222a2a6c7a484ef1c76395407a80eb01ce3e74745864b12aa371c39a8aa312be33fc557897919c2363c8198d5f152a278c5558f67158e3d8469c8d071dc135963d2872f09de459429787391a6a3ad46b284cf09963c947ce8d271c76411a6b2cd350e7e14143978eb50e5605ac1fe873907fe362c3a08ba31b3a3b7c5d98f31226626245a089db13ea40f45298a1d1e7e1cbc82c8d291e7a434c4f58f471eba34644aa896312fa38a470b89e71ea23d1478291151bfa3ccc682911915363d240b584ef1c76395407a80e71d16192c87e905f0e6a2a8c4a39033155e257c54a89791556363c5638d5f1a72278c6b2914a98471cbc3a083751bf539063a083751c223e1c2778c851c6e141439787251bf73e1c281872b01e6384469a9047014a349c6fd4d659ece3592620c74118821ce2642c74106e23212860cdff1d6a132c71d90c099731cac19e86511caa386a657c33d1b4d321639c8ba30e820dd46ce8edf09fa1cbc1b78bb31e62237481b90091afe44f468c8f870a06287439f8e1109de294c4ed8f3f1a6a110c2e88c4122662d046428ec71d92251c4b28d09195e379425384a50956262482c90bd1e7a25f48898fbb21a638a46dc8c9513d6385c7a389e71eba3d447a28f05222a437c39283fd07fe362c8b38edd1afa3bf4616c4a720b226246f285030e561cfc2778a5313b630b44aa895f12f2363c6af89e31ea63ccc682911915363d247f78f0720163d846838d43152e2ac48ae8f591a2a27cc0b590871972447c72051678e4a3cb46b5838507161d148b385f91ded437e39580531d46437c7654ea38e561d047f9805301e63a8c6938e5d1d4e307c74380b7036a308a657c74109fa2e8c1ba8d9d1dbe1cbc1b78bb31e623e1c6209133190a32bc70884ef088614bc2828d6313e61cfc2e88d35217a444c7dd8c950a1e14448ab8ec716821e7450e8a5318da1c941fe83ff1bce3b046938e87183a1c02760c5030e563b04674c0eb1b693b0639283ff07fa362c28189db1e7e237481b90091afe44f468c894712ca34244c48f3d21a627ac7a38f5d20b225f47148e1713ce3d447a28f05222a37f47998d0522322a6c7a48ec90e5634d44aa895f12f2363c6af89e31ece3d846838d43152e2ac48ae8f591a2a3c1c7f78efd1afa3b747968d6b072e0e2c7458ec10e6a2a8c674858f0e6e2b3c86291b9209e02ec0b08bf298db140c3958d3501e632b48344dfb9a3e37ca657ca53143a3e1c28189db1e7e23743979037201235fc89e8d191c223b1c4a389651a120dd428289891e7a434c4f58f471eba41644be8e291c2e279c7a88f451e0a44542778443188214bc6b189f31bfa3ccc682911915363d2439f85d11a6a42f48898db91f762d043ce8dcf0de6347c8468de91c5a2a8c65784c9060e05944aa895f12f2363c6af89e31ece3d846838d431bf61c947c385031a6a108c7ce8e3b195a41a26fdcef71bf642c45ec8ace9ac7140c39584cf1e4a349c8434c858e823e1c281872b09fa1cbc1b78c410f3a0dd439f85d10886384469a872d02d6321485e8fbb1972401e7c3873f0ba21d041ba85030e5631048898db90e5a38446f2879d09de373c183911f210d3216281872f0e5a1cac0b5873f0ba2110c2778d350a5e42f48898fbb190a32e639f872b1a6a355c6a080f30e0242343928cb9195e3bda642cc85192a36e4282872d187a1cbc3a081d10e7e174439584ef0de6347c743908d1c5a1cd465790071ac631b464986bf1ffe16645ec8dfb0e4a3fcc02980f31d46307c72e8ea717f63c840da8faa98833e1c39f85d106ea384427785030e5634d432884ad1cb6349c72a8e1a9f0f3e1c39f837b188136c61358db123621cd2620c431188227cc28189db1c223b4438c872d0a26139428289891a1641646948f3d21a627ac7178d351f0e1cfc3958cf31d8e3dd46138a53174a40dc8048d9d115223746bf913d128e25944be8e2920ae3c1488a8fdf1766380c8b2852f09fa1ce45a084ad094a12ac50e9093170a0dc43cc8d6d1e6231d4695805300b61cdc566903f06760c3c186904317de463c4aa8483090e11ec73a81751f023f0465a8c731b9a45e439a91af1942383a6e6c72d1f861ad47e087390bda1c9420b808f19ba33e46e68ca1194e3eec7ca86050e063c6c5ec8700a31f34a479e90d313d63cfc7178f4f1eba3dd48048d7f227a251c4b2897d1c52385c4f38dfd1e66341488c8a9b1e92257c8c7503f93b634a479e90d313d63cfc7178f4f1eba1cac7ba90091afe44f44a3896512fa38a482b8f05222a385c4f38dfd1e66341488c8a9b1e92386c87080f512aa410c4af8bef231f25e46c78d5f13c63d9c7b08d071a862a5c69b8ab122ba3d6468a8f071fde3bf46be8f6d231e223a63ac739212637945a0916513e6276c4c490591a523cf486989eb1c5e1cac3968ec71eea40dc80488dd1afe44f44a3896512fa38a482b8f05222a34d439f8cf318ea0c3c186904317de44fc4aa847b1cea03ac7c0903f029e3f047e18cb51b9e31cc857870119be1c0c6508fbaa27f34a479e90d313d6))) (q (ReplayFast.packedGroup 6 0x34d439584f51a4e32a46d3872507fa350439c872507fa1cfc2e891231c02110c82451238e7e17048914e559f0e1cfc72a85d10e7139567088e550e5a1cfc62086ab0e3244148464e9fa0662a4272acf870e7e39542e887389cab3e1c2818d350e563214708873f09ea310438c8e550caa1cd41b983790f021ce470e872507fa0ffc6a08f3b1d3e458e70090af209245946654d418e721b0c6a0816b0e5e142c8474e1d8e5603cc82e8e1d1aae05ac39786e1214e458c6e78f7e9cab1cfc72d8e551c3944166428ca91c2231043968719220a140c3958d351a82144c7fd4c41990a0dcc3a04c859f0e140c7088c850e3210c462091a51bca129c39c844320961cb467b8e470e6e17b4657872507fa0ffc2129048995f294c64287191c223e1c2188c41234a12b41bb8739088613f450e850313b63cfc25389890e5e41646948f3d21a627ac7a38f5d209627cc7178f451e0a445446e9037201235fc89e8d190e5a3b1c4a3896512fa38a470b89e71bfa3ccc682911915363d246f2872b170a33dc7238acd0e6e464c5518aaf1ed61cd46ce83711ada2ecc3cc8d35186a32bc89c805305f20b545d290431d6e3cc48198bef152a2aac56390ff154e2a446a18d071ec23d9c4f18d5f1b1e25e44af895521c200e4093833b18a23f4a67bc5130e72110c38c83710e5603cc39283fd07fe372421290491c021bbc35b8de0a097321438c8f870862310439c844309fa1cbc281872b1a6a05ac6ff8da501e60c3c39283fd07fe109439c90492096380439b8cf700b63a248ce51a5990a1c647088f8709de46943968513083e14ba8d2cf870a061cac64287191c2213bc2188c411a6a46946ab8da518aa349c3cf8333061e0c3427e872f0e72110c8ab852f187a414c0798e550e4a1e947ce909d1802331409a90af1fb6435c77b51a582d613f43974e4181ce03d48218bef01e61c9450e89890e5e41646948f3d21a627ac8d0913d1a32258c4be90371eda35f46c28f41232a385c4f38f511e8a3c1488a91731e66341488c8a9b155e3cfc7a38f5d1fce46b48529109225e1cdc1688135202546b650e872f20b234a479e90d313d635dc6bf913d1a3240dc7b68d7d1b0a25944be8e291c2e279c7a88f451e0a44547a091731e66341488c8a9b155e3cfc7a38f5d1fce03d407390432359310664287191c223e1c27785031a6a1ce422184fd0e5e31042828e41234a359439251a58e7e1ce42e88d3507fa0ffc8d29049233e36e48508e010e6e33dc354805b05ae3f248ce8e6d0caa3a240f287349acb1cfc39c85d108861cac61a80f31b9e0b5c70d87371a4e17b48188ddb0e061c02720c50309de1ce4221873f0ba234d42978e410e4a0ff41ff90490bce1bd474f4e418e7e1ce42e8872b01e6386c6938d1f1bb61cd4383905d1f7531067c3873f0e7217442218c850e32384427785030e560d6462084a7186a1c941fe83ff20921bdc79d8e0098831cfc39c85d1088613bc29786ff0df23eec3838dda9ca31c1c7dd903121423942642c4310e820dc4642916511ba1d041ba8d9d1dbe38447c3873f174631041b7879d1766141439c8f310ba244cc7208de5094a12ac27e872f143a35947638ec9189e0ff41ff8d8b207a27cc8088e470e6e17b48188f870e7e1ce42e88375222636e464a8a530a06276c708836f0a0a262482c8d291e7a434c4f588dd206e40246bf913d1a32251c4b2897d1c52385c4f38f511e8a3c1488a8f3f1e8e3d7425584a5168213bc6fd8c2d22ce3fe477e501194a6140c4ed8f3f131241646948f3d21a627ac7a38f5d206e40246bf913d1a323b1c4a3896512fa38a470b89e71ea23d1478291151bfa3ccc682911915363d241fe873907fe362c764913316821cfc8b284ef0e5603cc07a80eb01ce25544af89791b1e357c4f18f671ec2341c6a18a97156245747ac8d151e0e3fbc77e8d7d1dba43347968d6b070a0e2c8089189184636f439b8acd18e3403469b50118a061cac39f87390ba234d46938d4102ea404463891670dea3eea808d13316822e1469a874520221cd455191b921f22b3466050118e721cfc32a85892022356281ec72f0a061cac0b5903d0a061cbc395816b03a203d4073905f0656140c395816b0e7e1ce42e884ef1a6a421c05280a3013a350488f81a91a3e40546288db91fa5313e64284fd1f0e38443a085050e5e0dd42778dfb0e4935966428e4109fa1cbc7088de51f0e140c395873f0e820dbc28283750e7217448b28d351aca0ff41ff8c4f1c36391c6938737211a17b48189197200e1c02627c72f0e5a05ac0e880f501ce313c82f4d658e5e1d047c383751c2213bc6fd872498473b0c32a8f910e6939067c385030e56384439f874118820dbc2828ba306ea367476f8bb31e6244cc39c85d113122d04642916511ba13bc52989db1e7e38dc8ab852f0e5e287481b9059201234a46bf8f3d227a434c68c89eb1e8e3d7472087a507fa0ffc6c58c231aca1cb44f98ec71d92143c71789471e8a2594782897d222a38a470b89e71bfa3ccc682911915363d24745904702ca391c39b8acd0bda464c8189113154632542c791671dba35f477e896112f2363c6af89e31ece3d846838d4321623bdc3588d231e49411e52989db1e7e34a479e90d313d63d1c7ae8e2f1e8a3c1488a90091afe44f468c8ec7128e25944be8e291c2e) (q (ReplayFast.packedGroup 6 0x294c4ed8ec71eea25544b18d0913123cf486989eb1e7e38bc7a78f5d16820dbc5d9837117461e74395806f09e2397c6ce8c8500b6391c16b8e3b01e603d407390f10e4a43ec2318dc712fa33fc7148ce11c2e415c82689e71e0a1cd45508dfd222a172c7f38fc91dea45842618edf11223cc48998cc7234244f44a3895f12f2363c6af89e31ece3d3468291192202141c27e88dd214a362c8d58c5b04fe0e1c7c580bd1f61331e27e872e99e33f946ec8d391d161cb47638f751a4e36fc674895512c634244f9872b00de13c44ed8e5f190a33c43658cc70d86194432a8ba315460dcc1b7879d14a614bc73d8bb316824594222843d11ba1a6428284fd0dea1bcc4c4872f143a3cf481b90591fe6434c804897d13d635fc7148e2f227a385c82b894713ce3c144af8dfd222a25e47998d8f1a0a357c88c89e315363d9c5578f611a0e350c54b8aab158e366c70390cb1df23f0c7ce8f811c763e9a77ccacd0e6e28747638f7512c625f47148e1713ce37f47998d0522321cbc81b90091afe44f44a3895f12f2363c6af89e31ece3d846838d43152e1c947118b85115211842318dc708ea44d4820902f1d3a18642c38b351d8a3be41c58c69226635ac8988f311f0e367c7ad8bb52292343c6fb50cb89fa1cbc32a87350ca23b0c037805b1846431411e914d219239247f081610172098c833828703ee432c6774cf19d161cb46938ce90e5601bc8638e3b1c353f9639c851f1fc936462e58fc89fcb1cac693806f1c361cac6938d391b7e33a4745872d1bb21a6434b89f313b63cfc2848a1d1c623b1c7ba895512c63424397905912fa365486989eb1c5e3d1468090371cbe36742898edf00de22a42788e3b01ea039c7888f9b1f3a2e143658655098e371c1b9836f17461cd4551889119fe294c5d98b411e623db48d08ce11e0a44cc89e9033222a251c7f28a9912be2abc4bc91951ed6385c4f38dfd1e66341488c8a9515562b1c28388dd1afa3bf47f78d911abe278c7b38f611a0e350c5488aa72296362c8d58cf1209e387c87c4dd99bb21ce266dca5309fa141c3978a1d11ba40dc8c74dd98d323a2c39687410d56144c395806f1a7213c46938e5f190a376432886550e6a336c6f284a722d6120423c8f8118fa34447d3908f1d2a1b7407980f501ce1cbc69e8dbd237232448814cdb9a72376432a8aa30e6a19443658ba31d861a6434b8e8b1a4e36fc674872b00de22a470d872d0e821aac2898e5f1b3a35b47638f7512aa258c68489f309e2276c79f872b190a38ec07980f501ce3e7487d8dc712fa33fc36e8cdb1e3236546709051157217dc6e490d320663e1c87689eb1aee346c7178d811e9e44f44a3895f12f2364c70b905713ce34046fe8fe51b0640bc63d8c812059360e5c290931cbe1cdc5678f9103c2052c52984fd1cf63e3c4c48f050e5e23745d99115206e2d0477d8d831e61376634c86971d161cb43a085130e5601bc69c84f11a4e397c6428dd909563a6c39b8e1b0e821aac71d80f321e21c948178dc70dba3c6475086091b920e1c7624e9b9a72376425684ab094e379434c86971d161cb43a086ab0a261cac6df806f09e2349c72f8c8500b60b5c7238c35202638ec07a80e721e21c942338dc719fe1b7478c8e9b19c23a8482886091b923b14826838719ce1cd473785cb07b631947e48d5106860d147b88da5060e3e046e2824104723f5c0548fe117bd3766745872d1a4e33a4395806f218e38ec70d4f198e821aac78c8dd899d333a439551a99eda2aac7b591371afa43b477e912d23513a2e3958d2700de37c26dfcd391a4e36fc1e08da70e4932e67c08e93205936fe395806f1a7213c46938e5f190a36fc65c83710e72110c2e884291d161cb428f8db51c7603ac8b0916b1f023692878ce3b01d63e62745c72b00de349c6f84cb99a721a642788d270e721d043958e5f190a110c2e8842909fa1cbc843872d0a261aac7554dbf8e721a64395806f1b7e294c69c84f11a4e276c72f8d9d190a110c2e884290a5e141437c84fd0a0e26245d9872f143a237481b9059210e402439689f31afe3b1c2898409099a44f47ba87411dbe362c4a3896512fa38a470b89e71bfa3ccc682911919720dc45a08ba31e6244cc7458e1a9973397c3288cb91f9131c60d88c449b7f34e42788d270e56397c64281e31b4e1c941e0873908861744214806f06e61d0434c90bd209237c4204872c9fe701dc7f94eab8e8210247558dc91b7d323e6478ce318e22fba69ccd270e561ca40758db49dbb3da47034e919f023a42633c51309ce110c24f852ea1db43b43924c3b9cbe0dcc3a091210e713c8e54d8aaf1ed63c8c5f78a9718762aac6708ac72066319a62dcb33166a183430387449d733ae462d8edca12b170c84a4f6b9ed634e48788ac4a1131cdc56790889f0f42ac66f9143911e106c4484e5f86ea1c643a04f559a7640ec6938e86a293340c8a78aad15862af48a48f551a8a397c8a14c2b8a2630aa729c08f0159334e6688cd31ca530ae396806f0a163a4c3978d3b19860c541a88c2aa1171ca4328908aa12b17ac84a4c41958e366a642cc8506f6310438c8f870e7e395439687390ba244148904e559caa37947c38e110e7e13d46208719190a140c3958d3506e60de439c85d11952347c79d87351c3a1c941fe83ff22c63bda654c73f0a06) (ReplayFast.packedGroup 6 0x3a7c75b4ee7895a129c6f282d7237230d47738734986712b42538de50e6e30cc8dc91651cf61cd25f8c4fd0e5d34ee6938f130d8a416c69d8c7c986712b42538de51bae01bc39b805b218a0b5c7238e4902a630cc61a80f501ce09fc5f88725078a1cd411e8f91209a42cc80d8ce118b23f54104820d015a2fdc5ff8be719de1d0a864c51f182939ee39c84a71cbe172c1e28e0f0e4a1cdc16b8c34982b1ce472f8d3909e236fc60a8fc9184a3b1c7458fe51bae349c674872b00de22a46ce837306e20dbc3ce852f1cf62e8c5d98445087a13f437a86f30a0a1a5c34c872f1fe6421c39283c51c6243248328ec30d921b0c328847f1f8631f48998f811e623e9c76f836706ba372476d8c09027e051483a50658e6e2e8c832858d0c3a44cc77a9124a1931cd403790c905fa0bfc8dc4fc9a2ca03642974c158e7236fc6938c250a12397c6ce85131dbe34e47638e8b11520dc41b7850717462ecc34c8f31182a44cc7e486550a0a38c27e4ce8b1cbe367461285131dbe0dbc5d9837117463cc460a91330e5636fc03785090e5e349c7e490bd0d321a5c5a08d3909e20dcc283908713e63b1c67488a90de614147c18d911c61419639b8ddf20c930563958dbf00de3094284872f1a4e3a2c7e490bd0d2e34e4278850706e233a460a87370cde14147854c1585fe0c1417d8d390ca21cac6df806f184a14243978d271d1642f42898e7f1fca375c2788e5f00b64324862916f0b960f142c980b7182a35443928c0921ee03cc8aa8fa7036205627e4ce5f1b3a30942898edf1d160dbc5d9837117463cc469c84f10a121cbc693872b0a0e237434c86971d8e36fc7f28dd719d222a48b285050dea1bcc78591331c62195483d8fc90e6d38c650e89db1e7e1cac397908713e638c467489551eea258c684905912fa365486989eb1c5e3d14680837314a63c1488a9037201223746bf913d128e257c8ca8e1713ce37f47998d0522322a6c7a489791312363c6af89e31ece3d846838d43152e2ac47b58b4100de1cd45519129155642945638d9b1b1646ac89b82671be643b27e4ca1d0e561cbc84389f313b633a44aa8f7512c6342482c897d1b2a434c4f58e2f1e8a0dcc5298f05222a40dc8048d7f227a251c4af91951c2e279c6fe8f331a0a446454d89791312363c6af89e31ece3d846838d43152e2ac479f8e311a023d245a0837100de016c7e485cb0e6a2a8c827912922bd3f263958e5f1aa23f247dd84c91f46419471d87251bd63e9c75381f318e13c2e0378e5f0ca20bec1828f0b23463f2439284c920c93096693872d0e5601bc6f84e8b8e721cac6938dbf0e8237647f28dd700de34e42788e8b08ee121461286ab1e3234ec7e18f811b4934ee395806f1a7606540544f199e260d1477a4c259a4e1cac0378df10e593a2e74587370e56349c6df87411bb23f946eb806f1a7213c472f8c250e5a1aac34b86990bda13f43978f190a5e39ec2829165088a10f437586f31fe634446f08725226a186474e4f198e821cb435584f10e56397c0f18da5015e34c46e28dc91e31394e1318e52984b1cac693806f1be13a2e3958d270e8237647f2806f1a7213c47458477184a1cb43558fc31f023692612c72b00de37c2745c72b1a4e36fc3a08dd91fca375c0378d3909e2397c2838e8b0a5e4594612914c9d17141c0f18c25229937663958e931a753f9639c8fe51bb234e4745872d1d8e3dd46938dbf19d225544b18d0913e61cac03788a909e2276c72f8d9d19e2379425384ad094a12ac4c48f3d06e60dc41b7879d21a6294c5d18bb3168227ac34b86991c5e458436486c322d611e46118c7d1f021cdc5668d8b1f4e03d487d897d1c5213f482b872f143a141c2948f05206e23748c59115231e46628b0ce8b13e6276c69c872d1d8e3dd46938dbf19d225544b18d0919e2129c4c48f3d21a627ac7178dd9095a0dbc34c869716822ecc1b88ba306e6294c25584a51bca3f94395806f115213c472f8d9d190a458439b8acd0bda40348788f991f4e3e047e18fc50d8a1aac3578edf1e6244cc772903720b225f471490571e0a445478684fd143a141c29488dd20f63eec8c78735190632ec5998d8b2356099c1b2835b18f6104c6f98c5b1d021c941ee8dbb1f7214fc09b8f8d1d4e03147ec4f0d9d8e3dd44aa89631a12262479e90d313d638bc4be8e2920ae3c1488a8e1713ce37f481b90091e7e3d3c7ae8f0d19c61c946448ecb1a2606cc75c8a1d1b023ccc89e8d05128e44644af8a9b12f23d246c78d5f13c63d9c7b08d071a862a5c83f8ab11e5e3dac77e8fef1e0e34547ac901f1a062cd46c58aad229e320c20990411fd13b9627e872ea01b376469c8cf1095a0dbc39b85ed159a0dcc52989db1d161cb47638f751a4e36fc674895512c6342425389891e7a434c4f58f3f13e638bc7a78f5d0d321a5c5a08bb306e22e8c255872b00de22a472f8d9d190a119422e8dc708e62f6480684fd0e5e287481b90591e8a40244be8f051c52445470b89e71bfa3ccc682911915363d24283852911ba41ec6bf8735154644f4557894712be25e46c78d5f13c63d9c7b08d071a862a5c5558f57154e340c7ac8d151e0e3fbc77e8d7d1eda3ae444788911dca3e1c20b82670ab637cc392902f1ad63a741c585871d893d5e5608f571a8a2b147b48e071c462e148a2516186e6)))) (q (q (ReplayFast.packedGroup 6 0x431418380d704721d0a82ac72f02d63de404e808b0176415472e8c3102863eb2655c72f02d632aa829c72b21c20dc43a084fd0e5e37fc89d830f066605ac73f851320a639647bc903b1e2e02ec8ba8c310286034289dc72b0e5e05ac0378da4a0331ce4870901906e21d0280cc72b1d06397c66584ef088614bc3e1872f02d6455c79590e10a264064199830f061a414c661872f02d638ec079872507823e74600813522ea44ea80cc72b1d06397c66584ef088614bc3e190870e5d3cae39580eb09fa1cbc0b58cc29d07438427e872f0e561ca40758e83061a0ce40b28f2b203236b4168850502a9438669c872b1cbe1cfc27990e11ca2376c8468de51a9a1e7439c85d1231237a461187370bda444c6dc91531b9e429c380872f1cce305a6a6c72b00de353422187389a9b1cfc279874109fa39443978e5f1a72347c395816b1aae03cc39287351b4a353460f8c211ee60f046428e3b211a12ac25287390ba240727b9c73700b60b5c7b94d4d9996438427e872f1cbe1cac0b58d5701ea36946a68d1d06fe0df2846ce510e7e13cc6658d390e56397c39c84430ba246242979157211a01bc32584fd187a1cbc0b58d571c7603cc07a872522360f047ce4ddb9a72394477987389d0f17246f14e518e521cac0378c3ca1c343841b78740a1c31cac037873921c2394439590050e7e13cc6658d391cbe32142218e87224217448c48ddb1de61e6c6908429011a3bac6f287bb094a12ac61a8481203a1cdc6118e791dae301471a84fb0e5d3bae72f852f22ae3baa690cccb0e56397c2428d210a5e45ec39b50e1a1c21ce2647cd071a86323a870c72b0e5203ac6ab8e9321c20d5475a872f1ca21cfc2798ccb1a72397c64284430ba2462427d852f230a38b47108da11cf2321c7248ed300821cdc3928d2b19fe3a5c01f8cc90e6a372c6714e518e724594395902b200a1cfc2798d391cbe32142e891891d8639448ac8ef301461cd43cd8e37014a3d546f287bb094a12ac2408c35203a1cdc02d82811846439c76b8c4918a54076392901d085139468b284f30146394280ed02f206231743048605203a40e27aace5f1a7244848b2873f09e6332c395852f22ae3a4c7aa4e518e56397c39480eb19863f3474991849c6f1cfc2798d3923123b0c6ed85d122ca332c72f8e3722b212141e087350a5e39443924e3799961cac72f872901d63ad4020872f1f9a379471b4ccb8e720dec69c8e5f06f2078c3958ccb00de42f438085270a461cfc61d872d20e61ca484b917f0c960dcc3a090af0dba45f43558d2f20b545fe39f8e5f1cc21aac1b98740a0e71cfc0f18dab22fa41ca61dc3791a72397c0f1872b199630ec03790bd0e02399c27e872f0a0e077c6f88c3d02d61ca46618d6f22b245fa61dc37b0886077c69c872b1cbe321439f85d109e63a1c61d872d1a2e10a40468e5909fa37ba68bcd391cbe1cac61d872d06e61d0439f84f30ba2396c761844306f207840f18d170e4a01dc70e90bd0e6a15347c44ef38e7e13d47794d8792f2361c4b8896f20d63bf269cc5071a72369c2568b850e563f940378d27182a1cfc70d80f51b4a300c8218ba506ee2ecc72f8d9d06e235b47988bef0e721d04849837b14a62d042538989095612946f28ce912aa22a446e8bf10e5a27cc76384fd0e5e287481b90591f421cdc566903e9f43262416b901300b6276c7ba89631a123cf486989eb1c5e1cac037872f143a41640d78f451ce23c1413f9115227d2fc63958d2700de37c26d3c72b1fca01bc6938c150e7e386c71d8da70e4a36946018ce9115223745d28d391cbe36745f88fa1170a0dc41bd83770f321d046b687391682294c5d98dd921263cc427e8fc90a5e14143978a1d21763ca42228df1229a262481b90591f3a1cb44f98737159a3b1c230903e9f432fc4395806f1a4e305439f8da70e4a369469c8e5f1f4242ec7e48e9306e21d027d0cbf10e563f940378d27182a1cfc70d8e3b1b4a33a469c8e5f1f363b0c329873504d63e843d087411bb23f2478786dd1d752fc6395806f1a4e34e42728df10e593f9660a873f1fca0dc43a04fe58e723f9469386f317e2325471d872b00de386a5f8cd271b4d325664a85cd0e6a16fc2e38d551a721c941e08c150e7e2fc4256879906e212ac25284a71bca397c22184fd0e5e349c3958c851d1e3e846db8c470e6e40bc74e86151bb21bac6f04e9d8e6e17b47848fbf1d3a337c304860518d64352623c05b1c3246e46238eb6992b34e439283c117e212ac2528e5f09de110c27e872f1a4e1cac6428429210e1cb437a840d081610248898fbb2092325464f8ca5217d2fc672f8d3909de110c6938dd90a5d3f9660a837b0e7d30562838d39182a129c7f28d270e562fc474583c51cf61c948b28ff29d171cac69c8fe5182a3a2c256879d17e23b9c5668dbf06de30cc1b98a5313b6349c84389f3094e26246748955184a3b1c7ba896320b225f47148d091e7a434c4f58e2f20ae3c1488a8e1713ce37f446e9037201235fc89e894712be25e46c78d5f13c63d9c7a68d0522322a6c27e8a1d1ec2341c6a18a9715623cfc7a78f5d1e92432434c8b410e722ecc1b88ba31c462e1424284771bca375c03788a909e2397c6ce8735154638c45558bef1e623b7c1b3835d0d5635248308fc31a763e048138fa71db63d5c07a8143154e) (q (ReplayFast.packedGroup 6 0x3cfc7a38f5d1fce1cd45a087390e56438403788a9099e13344f988911ece42947b08b33166a341c1ad82851a8636647048a971be62aac62091a899871cbc39a872b00de1cb48438eb502d640ac6618e3b01ea417c61c82b10656354c6558c0118a2306c6108f9d1bae382a86cc735154643645fa51898e5603ac03c830f1c35438687084fd0e5d4386870872d2312448439481650e5603ac6658e5f0e72110c6338d970e6e464c80b8734a243438439691890a26139c665872b1cbe1414890873f06ee1e641b885070e72110c2978de5095a3c9474887251e9e38f42e68d550e6a43c402d82d71c8e404c8778f911c3208f48868eb7182604ac6248fd300de3f8483350f18e72171c2df872519964384396851309ce397c221852f0956129469c872b190a1cdc2f6841d00de43c47e28ee908ba11942398bd9205e42bc3808e9d19be1c0c2c3838718fe33ac76250f18e72171c3958f811aae38ec878902f08ba11942618c8117b244746e14e3d9996438439691890a26139c72f8739088614bc6f287991a721cac6428429081e10247008e3d209236e484a8f770e6a14ec2a0826b0e6e368c16b90131f2238646248dac9e9f397c870872d2312144c2738ccb0a0a448439f85071e4a3a443928a5313b6416469489891e7a434c4f58f3f13e638bc7a78f5d0e72110c27e8a1d1e8a3c1488a8ec71eea40dc80488dd1afe44f44a3896512fa38a470b89e71bfa3ccc682911915363d2429784ad170a12ac2528de51b3a0dc46b68ba506ee2ecc7989093168234e43958c85091211e4240895512be25e46c78d5f13c63d9c7b08d071a862a5c558901d00b60b5c6fa8e47221a42bc07a904317de45747ac8d151e0e3fbc77e8d7d1d7243b46b58f2d070a0e2c6b385bf0b8e337a6b3c7390852103c2058e011acd407639c8737203a40bc2df85c7083a3f047e58c91190233345ec90af19bd3a4666590e10e5a462428984e71cbe1ce4221852f1bca1cac07980771c8e1cdc8c98e910e693c9628291210e7e141c39583c107921c9439a80771d2309ac6f95121a242110c39c5121a312438439686ab0a26139c6658d390e56397c2979121067a1ce42e8806f0db6369423c8e90a243397c870872d231234e48908738a313438439684e7199634e43958e5f190a1d041b8873f0e72110c8c485d11e4a3b0c779872902ca347c2148dd1099a1cd42978fbb9c1e127c6cb87369a3f3bcc39481650e5603ac870872d09ce34e43a083710e72462476180411f993bce3a083710e7e43843968d391cbe1ce479286b109ce462476185d108860dbc3ce8ccb190a3bcc68f8725078210a420484cd1c0214bc7dd91131bca36e48a98c231b9e1cdc3808e87232d347e3a083711cbe438439684e71a72347c39a873908861cac39f85d100de141482e8fbb1d4637942838df3014a437a751c74106e21cfc39c85d11cbe110c870872d09ce34e468f873520ba3eec395806f0a0a455c2838ea3014a37ca8daced502c246d2870c72b00de43843958e83203212b43cc84fd22760c34187833b0e5e05ac2538de5190a40ac6ff8e3b01e61c941e0850720aa312c0e781cd1e5636b46708eb705a201340288f011c7e304c3a1873520ce34fc70580c117c607f47d68fdd069e3372795cccb14a6397c74184ef21c2406425683770e72110c1b8874109fa28744ed8f3f094e262439790591a523cf486989eb1e8e3d747958955206e4024829850711ba35fc89e8d1912c625f47148e1713ce3d447a28f05222a3014763894712be25e46c78d5f13c63d4c7998d0522322a6c7a4872b1bfe03cc39283c1176636746b6879922760cf45d28f31170a0c34815904317de38ec19d84ab094a379469c8c8519fa426c2e685bf0b8e1cd45519033155e2a547b58aab158e43fc5538a911a86341c7b0900b1e0e3fbc77e8d7d1d7243b48668e9519be372469e90af224e36a4671509b8e4a1ce472f84292136103c26a840905ea31247558e01212a3ddc2a08da298971cac72f8e8321c2406425683770e72110c1b8874109fa1e6489d830f0e5e37fc2838c8501e61c941e090551c7640ac19d833302d6379469c8d750352312c695805b00a2050c0a68f011d7a1cdc75791751fb63b6c60987350bda337405a80c11cce34fc05887010e8615bc6068fbf060e182c7d74c4b8e56397c74184ef21c2406425683770e72110c1b884fd0e5e05ac3cc913b06660c3c6ff90530a0e321407987250782301482a81a91aea38ec815830d067612ac25284a71bca34e475b8fe1021a312c088909b0b9a1cd48dc87370bda36240a28c13060e090c3a1509b8e4a1d0439c8429203a135439b8eab1f22425439a4c059cbe3a0c8709019095a0ddc665873908860dc43a084fd0e5e40dc804850711ba35fc89e872b1bfe03cc39283c1176636746b6879922760cf45d28f31170a0c34815904317de38ec187833b0666416450e84a713123794795895514a6276c64289f51956073c0e690551c6a301439b91930e6a2a8c84d8ce11d6e0b4402680511c7e304c3a1906717d6382a84dcf3f1a523cf486989eb1e8e3d7468c896312fa38a470b89e71ea23d1478291151bfa3ccc682911915363d245578f6b187240cc8978a95128e2aac4af8ac721fe25e45538d8f21362a42602c1cd039e016c16b901321de3adc0d68c050222) (ReplayFast.packedGroup 6 0x445439587410e720dc472f8d3922b21cd43ce8de523722b3439b8aa3095612947118b851b3a3b7c5d98ba31e622fbc5a090e100de22a461b89f3231e2ccc59a836506b617ec14282891b3245a47048cdd1be633d489b4c379996294c27e8a1d13b63cfc62084a713121cbc82c8d291e7a434c4f58f471eba1d0439c83711cbe34e48ac8aa320f23b1c7ba850711ba40dc8048d7f227a251c4b2897d1c52385c4f38f511e8a3c1488a8fe712be25e46c78d5f13c63d4c7998d0522322a6c5578f6b0e561cd43ce8de523722b3439b84ab094a388c5c28d9d1dbe2ecc5d18f3117de2d0439f90e100de22a4879902b1f2605ac0e88f6d01ea35d482f8d7d20660cac77e8a95186e3fbc55580d701aa3c1c563900b1ec2341c6a18a91154e452c7ab8b33156e40d41ad8c1118b63b6c672812b0e8541e63a083711cbe31042538de51b3a3b7c5d98ba31e62438439690f30e5627d44c4873906e2397c69c915915461cd47118b8517de2d0439f879d00de22a46658a5313b613f42838c3d0e5e23744aa90591f2646e472080f301ea1cdc83c87252212327487e913698831d041b8873f0e5601bc62087291c5a13a461e872c9f9b1cac03787290e820dc439f8e2d09d230f43964e2d8e820dc439f87390e561ca40758165202e1cd42e58ce91a72397c2838e2d223e3f34777804109fa1cbc28287250e721cac0378e5f190a391c39b858b0a66383c8b28ff11a563c0478f8dbb19122f62620c7410e720dc439f872b21c201bc69c8e5f09e2456428387351882459427e872f206203ac0b282c3007e36ac75f812722a2141484850318e820dc472f90311882388c5c28d9d1dbe2ecc5d18f3117de37b439c861d06e21cfc2e285d31996294c50e89db1e7e3b1c7ba895512c63424397905912fa365486989eb1e8e3d7472f8d3922b22a8c278850711ba40dc8048d7f227a251c4af91951c2e279c7a88f451e0a44547f38979212e1cac870806f22ca42f421e84450e6a2d0428289891be6363c3928f871abe38ec4f18e691ea63e748638f3308ba192c682911915362abc65b914d0e6e2f646ef4ded92aa1d041b88e5f206231048b285071b3a3b7c5d98ba31e621d041b8873f09e2397c69c8ded0d6236dc6658a53143a276c79f8ec71eea258c684872f20b225f46ca90d313d63d1c7ae873922b22a8c46e9037201235fc89e894712be465470b89e71ea23d1478291151fce25e439a8e23170a2fbc5a0879d21c222a43958c850a0a26246c78d5f13c63d4c7998d0522322a6c5578f6b186e27cc7b38f611a0e350c54b8aab158e366c07980f501ce1c9471890cb06ca2ccc86c90a51e4645348558de3159a408c66f50cb8e56060c07380f50e5e01bc82f903315222a9c8a58b33166a0d6c1448d6e9c63141469c83711cbe1cfc2788e5b1d8e1ce48ac879d21c222a43958c851c62432c6f187369b372a8c6658a53143a276c7ba89631a121cbc82c897d1b2a434c4f588dd206e40246bf913d128e257c8ca8e1713ce3d447a28f05222a25e428289891b1e357c4f18f531e66341488c8a9b155e3d9c7b08d071a862a5c5558ac71b363cfc7a38f5d1fce1d045a0873906e21cfc39590e100de22a46428d5702ea32b48d487251f0e42ac64d8de3225a42248b44f8791ba2a8c39a8b410e7243844548ccb14a63e1c7184c378e5e1cd43a0872b00de41b484381d102d641bc8a68c3720d201f439b8e090e4a3b3c71950318e821ce41b88e5f1a72456439f84f1206213f439750318e5a141c0e884fd198531063a0873906e2397c69c91590e6a332c39f84f10a0e388c5c28d9d1dbe2ecc5d18f3117de1e7439590e100de14bc8ab850509fa1cbc6618ec7188203ac0b282c3007e33cc093903117cb174c5f282f905aa0b447358fd2a0631d0439c872b01d6059472387370bda4384161803f024e3c9c1b8806f1a72397c6f690311f1236dc6dc909122a6035c06a8dcf05aa0b443808ed91cce0a2c8aa4c419996294c50e89db1e7e262439790591a523cf486989eb1e8e3d7455188dd206e40246bf913d1a32251c4b2897d1c52385c4f38f511e8a3c1488a8fe721c2330c39a8b410e720dc439f879d0e5601bc4548d391cbe25544af89791b1e357c4f18f531e66341488c8a9b155e3dac6208e611bda3b0c2e985c51be638c47c38e3b01ea039c0c18d7520be40cc54a8aab158e46d44f98f67226e3d848558d071b163b828dac4cb06563e746eb80a70152035c06a819b236a3dc27c3ca1d13b63cfc4c4872f20b234a479e90d313d63d1c7ae9037201235fc89e8d19128e25944be8e291c2e279c7a88f451e0a44547f3895f12f2363c6af89e31ea63ccc682911915362abc7b5872b1f2627cc7b38f611a0e350c54b8aab158e44dc8558d4f1f0e362c60f8c210632452c7b98aa7204e2a4469b9033159a016c16b8e04a26f28746948f3d21a627ac3979037201235fc89e8d19128e25944be8e291c2e279c7a88f451e0a44544af89791b1e357c4f18f531e66341488c8a9b155e3d9c7b08d071a862a5c5558ac71b363cfc7a38f5d1fce3dac852913721da362a7c9cf930e5531065518ccb14a628744ed89890e5e41646948f3d21a627ac46e9037201235fc89e8d19128e25944be8e291c2e279c7a88f451e0a44544af89791b1e357c4f18f531e66341488c8a9b155e))) (q (q (ReplayFast.packedGroup 6 0x36741b88d6d1e6238bc763894712ca25f47148e1713ce3d447a28f05222a144c272872b21c201bc6798b41170a22a46428f931c36355c4f9833b061e0c347c0817520862fbc7938de5094a12ac2948e470e6e2b342f68cdb12aa1224243848308f632d47e18fc10d6a37f48bc80a90e6a00cc74b8e8d221640bc631860918ba1d126fec5ed1996294c27e8a1d13b63cfc28289890e5e41646948f3d21a627ac7a38f5d0a0e237481b90091afe44f468c894712ca25f47148e1713ce3d447a28f05222a37f47998d0522322a6c7a48b4121261cac0378d391cbe105c0478415083233748208cf91a6e337c6a18d071ec23d9c4f18d5f1b1e25e44b08efd1afa3ae47278df30e4a433429d8bd90e023ea48424e4f9c9e3eea793ccc3174a2ecc72f8d9d0e7e0dc46b68f31170a1cac870806f09fa1cbc6798e1b061a410c5f78d571f020c3c19d83330a0a3c9c7c98c41212638bc28984e516821e6450e89890a0e22a46658a5313b63f2429790bd195a02ac0538445087a1c946eb918f02ca365c01d8ff11a562f6a8c7cf3f20b234a479e90d313d63d1c7ae88dd206e40246bf913d1a323b1c4a3896512fa38a470b89e71ea23d14782911513e637f47998d0522322a6c7a4895512be44fc4bc805b1b1e1cdc5668d5f231e430c4f1846108aa11647b38fc31ec21ad46474e2f8e56438403784fd0e5e33cc5a08ccb14a628744ed8f3f0a0a262482c8d291e7a434c4f58f471eba141c46e9037201235fc89e8d19170a22a469c8e5f0e5a27d48798c3d1be23e4c7178f6d12aa0ccc19d830f061a38ec0798f451afa258c65590430e4a3c146c28f4112fa39f40e781cd17de44548ca89791c2e363c4f38d5f1bfa278c7998f671a0a3d8488c8d071536350c7a48a97156245747ac8d151e0e3fbc77e8efb127e24f487e90cd08d2044c0cb80ab01ae3fd45ec853d1f5211f423c8fc8998713f4397850518821cac870806f1a72397c64284f11986379428f90611c821aac7b18735235a38ec07980f501ce3f9c63e879904d60cf46d28f8119723f0c23b84790db637046e28c7b20de40bc6b48f9701ae035439b81eb1a560b5c11e90ef1f22368c75b82e91da93f9e72f84f11a72310472086ab1ec62a8c6658a5309fa28744ed850513121cbc82c8d291e7a434c4f5850711ba40dc8048d7f227a3464763894712ca25f47148e1713ce3d447a28f05222a1cac661851f20c246b4075895512be25e46c78d5f13c63d4c7998d0522322a6c55780e701ea410c0798f3f1e8e3d747f38d9d1ada424c5d98b8521c201bc45490f31be20cf45d1917d1e6237045f790ed16823ce28d6c72b00de34e472f8f93235a31f635584f122fa39846e0847918f9390672f8d9d20c235b46618de51882424c6658a5309fa276c282872f0a0e23745d98b850e56438403788a91a721cb44fa90f3187a37c47c98955067a2e8c8ac8f3115462d0472050619986147c6f284f109fa1cbc283850518821cac870806f1a72397c64283710f3a0d741b3836122b2418439a91b90e6e30bc355909722fa39842e98ec30c96121423c84811be640bc8578f9302d6305c75980f520be35d476d8c1301ae035409587431dda3faa857c5ed215e3f0c6488bd8985f1cac1ae84fd06ce41841b0872f0a0e01bc3968c2f1be23e4c0b580f51cad330e2788c410e5601bc6658d391cbe330c7068ce9187a39d419e8e93210614ba706ccc309e213f43978c410e5601bc6658d391cbe383428986ab1f9214bc7b190bd0e6a366471d80f30e4a41b4841833d217636947cd8f810c9634b484f8cd30e0141b6355851309fa1cbc283872b21c201bc69c8e5f1be205ac836906f067a06648be8d6f0c2e399c6f04d9989e21cac0378d391cbe3e4c84191ad867a386a706cccb14a613f44ed850513121cbc28388dd12aa397c6ce8cc31ada31048498bb3170a1cac870806f115234e439689f521e640ac6f88f9302d60cf407980f5174645643928f310e6a2a8c706906d229a1cdc8848b412359330e27884fd0e5e141c2828c410e5643840378ccb1a72397c1b8879d06ba0d9c8ac8cc30e6a425c28986ab22fa3f242978e610ba642f430b8ec30c96366475990af0dda1c4c6e78cd1027e34c476d4dcf9b9e1cd4830872f00de46e439b866917b2454c6098d311b8e322c1218d751ce63b6c6fc8e53016a02ec0958143015a3ab45f387429d6713f4397850700de37c40b5906d1add366672f8d3909e20dc462090e109fa4564283836719861aac730864b1d8645f466585130a5e185c395806f1f9242f42e990970e6a0d746cc879d0e5e14147c990af0dda1c4c7598cd1060240946988dc721d6322c7d38df90176394c8a38e429d67373c3978f2700de46e439b866917b2053c0aa91531a62371c6458051025608ec7398df9016a3acc05650afa15e1c04840905a98831cac3a083710e7e1ce46208de520f21ca407590170e6a172c7dd4e5b8e521cac0758de5202e1cd439f87390b963eee6f2872b1cbe14a47dd50798e821ce41b88e5f1a72456439a8c41094e1cfc2788de50f3a1cac870806f09fa1cbc83c895501d61224161803f1cb633cc5f28126a0f3332c52984fd143a276c62084a713121cbc82c8d291e7a434c4f590791d8e3dd428388dd206e40246bf913d128e25944be8e291c2e279c7a88f451e0a) (ReplayFast.packedGroup 6 0x36c439b805b0a0e45bc870873504c61ca46d8873718821cac03782ff060a391c7268e3b1bae35e2730ce630e5a1ca42728c41095a34e472f8fc90a261d047cf837122b13e7e731872d0a261d046208729095a13943288e5f1b621cdc395806f1a721cd47cf84c906e239826d8c739188219bc39590e11b6212b439480eb095237948b2806f1cbe163428384fd0a521cbc7f88f1f0e6a3afc789918c9b631ce46d890e122ca1cac66b873f00de310485c87350a0a44426d8ccd70e7e0ddc39c8e5f1cc61cb439484e509fa1cbc620866f21c21cac66b873f22ca01bc69c858d0bda14142838db1014e375c17d830506e2468c3a0872520063a646bd8dc71e3e352c6d94cd78e72397c731872d09d23104395806f19ae03ac8b28d3919d20cf46d58e4b1f8e1cd4328918099af1ce4731872d188234e466b91090e5219442748e5f0d560ddc730510999ae0dbc3a04cd79882163439486511cc61cb469c872b1cbe19bc2f685050e021a5466b82fb060a468c392910921154596731872d18821cac870806f199634e472f80d50e72459472d8de5095a12a439480eb19d2384c8028d5706a60d4439f84e91c961cd46e8911f1e262fe48bc4e5ba2ca398c3968e5f1cb61cfc1b6879f0e8233a46ec872909ca3f2272dd1651cc61cb472f84e91f92144c1b78740a2cb310439c872b0a0a45946f284ad0e5203ac72d873f1ba6444439a4e5b98824594256872919d20cf472d51658e723104282872b22ca3efc39480eb2222460a7dfc73f1cc61cb472f84e51f92144c1b88740a2cb459462087390b1a397c2f68fbf1a7219bc3808e6709fa1cbc8c68f130a0e1414731872d0e5601bc274907b1f921cd42898df319d239d401f8fcd067a397c73282ff05f60c0c7668e43184231126f9ce630e5a144c3a084e918821634395806f1a72397c394865106e237cc8c386950e4a116466b908a9cc71cac0378e630e523ad427e872e9cc7141c39c85051cc61cfc1bb8e63174a1cfc8708c41095a1cac0378ccb1a72397c6ce8c85176613f461e8df10e5e28744aa833306760c3c1868f931c7603cc82287411ada3cdc8498d471e62459406b80d5168239fc29784e51956437439b8acf00b6332c52989db131241646948f3d21a627ac87088a921e635dc46e8d7f227a34644b1897d1c52385c4f38f511e8a3c1488a90371eda35f46c28f4122e63ccc68291191536361c6c78d5f13c627d47b38f611a0e350c54b8ab1039a1cac037902b18820bec18290131d6e443c0d6912f1ce23bf489f827d1fde3fb47bc8f071c6a34540888f5921c62b1476e9148a1bb1c94337858d0bda400c3808fbf0c1218143828695091643748178c8d07be3e1273fce7f0a2632aa822c72b0e5e05ac62084ad21c201bc6658e5f208a445c0e8916509ca14bc63c90c09cc7398c3a084f118821944256872b00de332c69c8e5f09fa30f46f8872f067a3e4c0b58e4b1cc237747328e3b01e603d439a86ab1e223e8c3928e690a5e455c88d8cab1baa307c6108f729cc734e462086511cbe13c473184ad0e5601bc81584fd187a37c4397833d1f2605ac0e88e611c7603d482f8fa31872134c7424c419882421c394835719d1421e665908718820ddc39c8e5f1a720dbc3a0872d0a261cfc278908318fa14ba843d08709fa1cba843c72b18820d5c8434c41970a1cac870806f1152332c5298d3913b6397c6ce8c851766310479f872901d605946748d57202e1cd45508f470e5a27cc7e8879906e2462419e830d0e722d047e78eef1ada2e948498c070e4a3cc4821909517de353c394816512ae141427e85071312365c3978a1d11ba1cdc81b9059236e162c89b8f1f127e042475b4f478e5601bc61e4f3f8e72332c52984fd143a276c79f850513121cbc82c8d291e7a434c4f58f471eba141c46e9037201235fc89e8d1918822ecc5c2872b21c201bc4548e5f1b3a424c661873f174a0dc45a08d6d19e63cc471784e51d8e144c4a3896512fa38a470b89e71ea23d1478291151c3638ec07580f301ea2554392904312be2fbc4bc8d8f1abe278c7a98f331a0a446454d8f49201627cc7b38f611a0e350c54b8ab122ba3d6468a8f071fde3bf46be8eb91eda43b46b58f2d111e22448a183850716105c0478e01229a129425585290e8a18147468fbf0e6a2a8c2c38737159e43d28a6ca5309fa287428289891a523cf486989eb0a0e23743979037201235fc89e8d191d8e251c4b2897d1c52385c4f38f511e8a3c1488a84e500de3f2429790bb229a111439b8acd2185402e6658a5309fa28744ed8f3f0a0a262439790591a523cf486989eb1e8e3d7428388dd206e40246bf913d1a32251c4b2897d1c52385c4f38f511e8a3c1488a872b01d625544af89791b1e357c4f18f531e66341488c8a9b1e9203cc39280f521c201bc6798b41212622a469c8e5f190a43cc6f8816b1eda0cec1878d7d1dfa3fbc783900b1ec2341c6a18a9715623dac8ae8f591c4e43b46b58d4722ca035c06a8fc91bca349478490d90e693c262f6858b212a3c2487250d996821cbc55190d915563a2456390ff154e2a448198dad1d6e3f6c0268eb09a8f01bc6f8830f09fa1cbc2838d472159386e6658a5309fa28744ed850513121cbc82c8d291e7a434c4f5850711ba40dc8048d7f227a3464620909319861cfc5d28bb31cbe)) (q (ReplayFast.packedGroup 3 0x34e439590e11cbe31046d8873705ba4084665806f1cc61cb40758e130e7e13a47c78c2b06de1d0269cc72b188236c439b8fc905ba40840378e630e5a332c69c8e5f0e5213947c785130e820db439f91591f3d3f263958fc91b621cdc02d850522e13f2639c85051f92310439484ad1b621cdc731872d0e560bec1828e47234638ec85487249f93398c62087290e5a13f43978d390e5601bc7e485051cc21cfc6d8873700b61cd483190bb0a0e1ca41b88e990e813f2672f8c410e5212b4731872d09ca398439f8fc90a260dc43a04e619cbe1ca4731872d09ca34e473091591ec61aac8bb4e618e56398428284fd0e5e) (ReplayFast.packedGroup 0 0x7e485070e4d3f2628187391f92))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000002200000000000000200020001000000001100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000002200000000000000200020001000000001100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000002200000000000000200020001000000001100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 60, 96, 113, 129, 189, 193, 253] 0x2000000000000002200000000000000200020001000000001100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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
  · change Q7.OrbitH7.ext p d 64 ≠ false
    have hv : Q7.OrbitH7.ext p d 64 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
  · change Q7.OrbitH7.ext p d 96 ≠ false
    have hv : Q7.OrbitH7.ext p d 96 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
