import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1141dd)) (.fork (leaf 0xda1ac3284d) (leaf 0x1368bc))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x1ea3cc5a8b3)) (.fork (leaf 0x1e62dc59893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x16626c49883) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xe3dc024e)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021e43b869) (leaf 0x13466127c))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xc8589310)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x12620c09803)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1646c1580))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0xffdf83ee)) (leaf 0x1b635469893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1da39471865)) (.fork (leaf 0x1e61dc39833) (leaf 0x125643484))) (.fork (.fork (leaf 0xae12423843) (leaf 0xb8569236)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b627c4d88b) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0xf0dda256)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0x1e23b4668ad)) (.fork (leaf 0x19224444809) (leaf 0x13f677282))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x124898)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xda19426845)) (.fork (leaf 0x17a2c4568ab) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x10c611266)) (leaf 0x1b235c6a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(bitC h 45 1 3 (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,⟨(up h 89 [91, 73, 121] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 51 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 57 [59, 25, 121] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 43] (by decide)),(inc h 2 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(inc h 18 4 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 86 [85, 88, 94] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1e639c728e3)) (.fork (leaf 0x1021c436851) (leaf 0x11de34270))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1ee3cc738e3)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xee15c23817) (leaf 0x1298a2)) (leaf 0x1da3446688d)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x1d638c5586b)) (.fork (leaf 0x104a07) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x122894)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x4207c0e81b)) (.fork (leaf 0x1d22a453889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xd619431843) (leaf 0x106605262)) (leaf 0x1ea3746a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1de3a4738a7)) (.fork (leaf 0xf21d439855) (leaf 0x12d653278))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xc157b2f4)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x5702e)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf8dea25a)) (leaf 0x1c234467851)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x114a27)) (.fork (leaf 0x19e2444788b) (leaf 0x145683286))) (.fork (.fork (leaf 0xe615c29843) (leaf 0xdd5b3364)) (leaf 0x19e31c61847))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x2023f44087d)) (.fork (leaf 0x1622b448831) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x11161b268)) (leaf 0x3e86e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 56 [54, 64, 40] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [35, 59, 11] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [110, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 115 [116, 119, 83] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 4 7 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 104 [103, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 99 [97, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 88 [86, 72, 24] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 27 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1be36c6789f)) (.fork (leaf 0xe21bc2782f) (leaf 0x1378be))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1ba36c668cb)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x14ce92522))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xe65c5388)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1f23a4738a9)) (.fork (leaf 0xfe1ec3986b) (leaf 0x13766727e))) (.fork (.fork (leaf 0x19a1b42684b) (leaf 0x121812)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x16a2b452825) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x10aa13) (leaf 0x102dfe3fa)) (leaf 0x3a43c86b0d41a630849052))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x12964b276))) (.fork (.fork (leaf 0xa212423809) (leaf 0xbd5732e4)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x2023c460881)) (.fork (leaf 0x17e2844f88f) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0xf4de2258)) (leaf 0x1c2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1e23bc758cf)) (.fork (leaf 0x15626c45883) (leaf 0x14267d284))) (.fork (.fork (leaf 0xae15429813) (leaf 0xdb5af24a)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xee1cc2b853)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x10e615428)) (leaf 0x1be3746d89b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 111 [109, 103, 79] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 15 4 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 61 [63, 57, 53] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 54, 102] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 23 5 (by decide))⟩,(low h 105 [106, 107, 97, 121, 73, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 3 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(up h 128 [120, 96, 64] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 19 5 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 12 3 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(prev h 26 7 (by decide))⟩,(up h 109 [110, 111, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1e63ac738e3)) (.fork (leaf 0xf61d439833) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xca13424845) (leaf 0xb4561234)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1722644a889) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0xecdd2254)) (leaf 0x3b06e0d019a3286204c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x1e23b4758cd)) (.fork (leaf 0x12622c41803) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x123896)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x7e0f41d833) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x1508f0))) (.fork (.fork (leaf 0xea1b432845) (leaf 0x109e0c264)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1de39c638a7)) (.fork (leaf 0xf21dc39857) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0xc4d82302)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x79072)) (.fork (leaf 0x14227c4c821) (leaf 0x1616bb296))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xfc5f13e0)) (leaf 0x3a03c0700d119832048050)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1ea3cc59873)) (.fork (leaf 0x14224446889) (leaf 0x147e88288))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xe0dba24c)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1762d459893) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x113e2043e)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 57 [58, 61, 25] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(inc h 17 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 25] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 34] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 115 [119, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 43] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 5 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 76, 16] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 21 6 (by decide))⟩,(low h 104 [102, 100, 112, 120, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 121 [122, 89, 57] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 3 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(prev h 28 4 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1be36c6b8cf)) (.fork (leaf 0xfa1b43284d) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x1da394668c5)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1aa2644a893) (leaf 0x14be9051e))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0x128820)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1d239c72869)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x13f84e))) (.fork (.fork (leaf 0x10714b) (leaf 0xca58d240)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1322240c809)) (.fork (leaf 0x16a2b4548a5) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x101dfc260)) (leaf 0x1e636c6b8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1d2394628a5)) (.fork (leaf 0x1e61ec39833) (leaf 0x13b846))) (.fork (.fork (leaf 0x28c3183304e09011c21006) (leaf 0xba56d236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x159eac292))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x12c828)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x1da3945686d)) (.fork (leaf 0x11e23445883) (leaf 0x14167b284))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xd95ab248)) (leaf 0x1ca33462845))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xde1ac2784b)) (.fork (leaf 0x1da2f4588ad) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10d613424)) (leaf 0x1b235464859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 111 [109, 107, 103] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(prev h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(bitC h 36 0 3 (by decide)),(inc h 7 4 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 51, 3, 99] (by decide)),(inc h 2 7 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(pinD h 19 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 11 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(up h 86 [88, 94, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x1d6394718c3)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xb255d2b8)) (leaf 0x1ee2e45b837))) (.fork (.fork (.fork (leaf 0x24c2983303605009c11006) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1422644b889) (leaf 0x1478de))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0xeadce252)) (leaf 0x3b06e0cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x2022043e879) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xde14427847) (leaf 0xd1d9c336)) (leaf 0x18e31461883))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x14227c1081f)) (.fork (leaf 0x1d22c454889) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x1328b4)) (leaf 0x1ba3544a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ea1d439865) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xc357f23c)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x6604c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xfb5ef25c)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1ee3d4798d3)) (.fork (leaf 0x12223c46889) (leaf 0x146685286))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xdf5b736c)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x10813d) (leaf 0x1ea3545a895)) (.fork (leaf 0x16e2d459893) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x13583a)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 19 [20, 17, 27, 3, 51, 83] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 16 6 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(prev h 9 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 5 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(filled h 37 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 21 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 121 [122, 123, 105] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(prev h 13 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(bitC h 29 0 3 (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 89 [90, 91, 73] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1be33c4f85f)) (.fork (leaf 0x1de1bc2782f) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x9611c21803) (leaf 0x1ba36c6a8d3)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x103125) (leaf 0x1f23d4728b5)) (.fork (leaf 0x16e27c4c897) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0xe75c738c)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1de3b47586b)) (.fork (leaf 0xf61cc3583b) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xce595242)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x1318b2)) (leaf 0x1ba3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb212422809) (leaf 0xbf57723a)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x87)) (.fork (leaf 0x13e26c4781f) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12d8aa)) (leaf 0x1c2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1de3ac7386f)) (.fork (leaf 0x19a2b44688b) (leaf 0x1438d6))) (.fork (.fork (leaf 0xe615429813) (leaf 0xdc5b1360)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xea1cc32863)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x110619268)) (leaf 0x1be36c6589b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 111 [103, 79, 47] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 33 [35, 37, 1] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 1 (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 8 5 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [108, 110, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 4 3 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [77, 71, 15] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 12 5 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(inc h 27 4 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x1e639c718c3)) (.fork (leaf 0x1e61d439853) (leaf 0x13a844))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xb6565234)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x155ea4290))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xeedd63aa)) (leaf 0x1be3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x18624c41803) (leaf 0x13de74282))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xd5da4246)) (leaf 0x1aa334628c3))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1722dc1c837)) (.fork (leaf 0x1d62b45588b) (leaf 0x151872))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10ae0e264)) (leaf 0x1c23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0xfe1dc39837) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xc6d8623e)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0x640a813024043084)) (.fork (leaf 0x15629451883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xfedf625e)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1e638c69873)) (.fork (leaf 0x1a228448889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xe2dbe24e)) (leaf 0x19e3346588b))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x17a2ec568ab)) (.fork (leaf 0x1e62d459893) (leaf 0x2b3))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x114e22442)) (leaf 0x1ba36c6685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 1 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 47 3 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(prev h 17 7 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 6 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 81 [82, 85, 65] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 121 [113, 105, 57] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 89 [90, 73, 121] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(prev h 28 6 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1c237c6d8cf)) (.fork (leaf 0x1da1b43584d) (leaf 0x11762726c))) (.fork (.fork (leaf 0x1021041f83d) (leaf 0x1ee3cc5b8b3)) (.fork (leaf 0x1e62ec59893) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14b68f28a))) (.fork (.fork (leaf 0xee1642b847) (leaf 0xe45c124e)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1d239c728c9)) (.fork (leaf 0x1021e434859) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x2943282d04e09812c2100a) (leaf 0x120890)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x18620c21803)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x164ec2582))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x130830)) (leaf 0x1e6354698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1ea3a4728c5)) (.fork (leaf 0xf61cc29833) (leaf 0x126645274))) (.fork (.fork (leaf 0xae13c23843) (leaf 0xb956b236)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x2023f47a8dd)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1498e2))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0xf1ddc256)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1da394668ad)) (.fork (leaf 0x19226444809) (leaf 0x1428d4))) (.fork (.fork (leaf 0xe214426811) (leaf 0xd85a9248)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0xbe15c27847)) (.fork (leaf 0x1da2b4558a5) (leaf 0x152874))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x10ce12422)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 111 [112, 109, 103] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 64] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,⟨(up h 89 [93, 73, 121] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 44 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(low h 37 [38, 39, 33, 45, 5, 101] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 114 [116, 122, 98] (by decide))⟩,⟨(up h 57 [61, 41, 25] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 2 5 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 18 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 11 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩,⟨(up h 86 [85, 82, 118] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x1ce394718a3)) (.fork (leaf 0x1021c434851) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xaa12422843) (leaf 0xb155b2b4)) (leaf 0x17e2e45b837))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1ea3545a875)) (.fork (leaf 0x16e27c4b817) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0xe9dcc252)) (leaf 0x1da3746688d)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xd159b244)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1d22a452889) (leaf 0x14f86e))) (.fork (.fork (leaf 0xe619431843) (leaf 0x107607262)) (leaf 0x1ba35462855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1ee3a4738a7)) (.fork (leaf 0xfa1d439855) (leaf 0x13d84a))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x11e88c)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x12e82c)) (leaf 0x1e234467851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x2023c4768e9)) (.fork (leaf 0x19e27c4788b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0xdedb624c)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x1da3345688d)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x185703604))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x111e1c268)) (leaf 0x3e86f0dc1b63484d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 56 [52, 64, 40] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(prev h 0 3 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 16 4 (by decide))⟩,(up h 102 [110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 24 7 (by decide))⟩,(up h 106 [110, 98, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 115 [116, 123, 83] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 104 [103, 120, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 13 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(inc h 27 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1be35c6789f)) (.fork (leaf 0xde1ac2782f) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x9611421803) (leaf 0x1be36c678cb)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x14a19412823) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x13e2644b893) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0xe6dc638a)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1d239c64869)) (.fork (leaf 0xfe1ec3583b) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xda17426845) (leaf 0xcd593242)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xde13c1780f)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1021842f851) (leaf 0x103e003fe)) (leaf 0x1ea354698c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xd212423809) (leaf 0x11d80a)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x620bc1380f) (leaf 0x85)) (.fork (leaf 0x13e26c4b88f) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xf5de4258)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x15a2444688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xdbdb035e)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x20238440861)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x154878))) (.fork (.fork (leaf 0x104169) (leaf 0x1348b8)) (leaf 0x1ba36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 111 [107, 103, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 37, 1] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 50, 82] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 15 5 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 54] (by decide)),(inc h 8 3 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(prev h 23 7 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 7] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 19 7 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 12 4 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(bitC h 51 0 1 (by decide)),(pinD h 27 1 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x1d639c718a3)) (.fork (leaf 0xea1cc31833) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb5563234)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1b22844c889) (leaf 0x148860))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0xeddd4254)) (leaf 0x1be344678c7)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0x1da3ac728cd)) (.fork (leaf 0x18622c41803) (leaf 0x1418d2))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xd4da2246)) (leaf 0x1aa324628c3))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0xee1cc1b833)) (.fork (leaf 0x1d62ec568ab) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ca1b432845) (leaf 0x10a60d264)) (leaf 0x1be3646b857))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0xf21dc2b837) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x11f88e)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0x610a212422843084)) (.fork (leaf 0x1c22844f891) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12f8ae)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ee3cc69873)) (.fork (leaf 0x1a224446889) (leaf 0x148689510))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x12789e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1762d459833) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x114621440)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 57 [58, 49, 25] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 1 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 17 5 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 114] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 6 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 121 [123, 105, 57] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(prev h 28 5 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1be36c6b89f)) (.fork (leaf 0xe21bc3584f) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1021041c831) (leaf 0x1de39c678c7)) (leaf 0x1ea2e45a895))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c691520))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xe5dc4250)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1e23a473869)) (.fork (leaf 0xfa1ec3983b) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x19a13425845) (leaf 0xcb58f240)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0x19222424809)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x1025fd3f8)) (leaf 0x1e636c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1e61cc31833) (leaf 0x128649276))) (.fork (.fork (leaf 0x109147) (leaf 0xbc5712e0)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x14227c4d897) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xf3de0258)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0xba0f40e80d) (leaf 0x1da3345686d)) (.fork (leaf 0x13623c45883) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xae15429843) (leaf 0x12581a)) (leaf 0x3883906a0cc19031442044))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xb215c2a853)) (.fork (leaf 0x1da2f45688d) (leaf 0x153876))) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x10de14426)) (leaf 0x1b23544c859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 111 [109, 107, 79] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(inc h 15 3 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 102] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 34 0 4 (by decide)),(prev h 3 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 19 3 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 46] (by decide)),(up h 118 [102, 86, 54] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 98 [100, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 86 [94, 70, 118] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0440680b) (leaf 0x1e6394718c3)) (.fork (leaf 0x1e61dc3a873) (leaf 0x1398c2))) (.fork (.fork (leaf 0xca15422843) (leaf 0xb355f2bc)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1b22644b889) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x12a824)) (leaf 0x3b0680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x2022043c841) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0xd2d9e33a)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d014018) (leaf 0x7e0ec1782b)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0x10960b264)) (leaf 0x1aa3144a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1ce38c638a7)) (.fork (leaf 0xfa1d432855) (leaf 0x13065927a))) (.fork (.fork (leaf 0xd613425843) (leaf 0xc3d802fe)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x72064)) (.fork (leaf 0x1822844f899) (leaf 0x160eba296))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xfbdf025c)) (leaf 0x1c234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1ea3cc71873)) (.fork (leaf 0x16224447889) (leaf 0x144858))) (.fork (.fork (leaf 0xb215422815) (leaf 0xe05b924c)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x16e2d459833) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1d61bc3582b) (leaf 0x11361f26a)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 14] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 103] (by decide)),(prev h 9 7 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(low h 28 [26, 32, 20, 12, 60, 92] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 5 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 21 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 21, 117] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x2023846e8d1)) (.fork (leaf 0x1021c437869) (leaf 0x138840))) (.fork (.fork (leaf 0xc611c21803) (leaf 0x1d239c728e3)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x10a125) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16e27c4b893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0xe7dc838e)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3ac7186b)) (.fork (leaf 0xf61ac2d83b) (leaf 0x140850))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xcf597242)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x13e25c0f817)) (.fork (leaf 0x15229c52889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x105e04262)) (leaf 0x1b235462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c718a7)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x12c651278))) (.fork (.fork (leaf 0xd214424809) (leaf 0xc05792f0)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x4f01e)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xf7de825a)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1fe3bc738cf)) (.fork (leaf 0x19a2b44680d) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe616c2b853) (leaf 0xdcdb2362)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x2023c440871)) (.fork (leaf 0x1822c456831) (leaf 0x15587a))) (.fork (.fork (leaf 0xf61b43584b) (leaf 0x110e1a268)) (leaf 0x1b634c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 112 [110, 104, 128] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 33 [35, 49, 1] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 4 (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(prev h 15 7 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 8 7 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [108, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 115 [116, 113, 83] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 4 5 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 20 4 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 119 [115, 127, 103] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(prev h 12 6 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 37] (by decide)),(inc h 27 5 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1e63ac718c3)) (.fork (leaf 0xf61dc39853) (leaf 0x124e42274))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x11b806)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x2023e47a8e9)) (.fork (leaf 0x1b627c4d893) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x12b8a6)) (leaf 0x1be33c6388f)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1da3ac668ad)) (.fork (leaf 0x13224444809) (leaf 0x13e675282))) (.fork (.fork (leaf 0xe214427849) (leaf 0xd65a5348)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x20230440841)) (.fork (leaf 0x1d62ec5588b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x133836)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0xfe1dc2b837) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xc758730c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1662ac51883) (leaf 0x14c868))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xff5f725e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1e634c59873)) (.fork (leaf 0x13625449883) (leaf 0x14968b514))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe35bf24e)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1762dc59893) (leaf 0x2b7))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x115623444)) (leaf 0x1ba3546685d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 57 [59, 61, 41] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 10 7 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(prev h 28 7 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xfa1b43584d) (leaf 0x116e2626c))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x1e62ec598a3) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1a626c49883) (leaf 0x14585a))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xe3dc037e)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021e43a869) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0x120810)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x14620c11803)) (.fork (leaf 0x16a2b4528a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x1005f93f0)) (leaf 0x1b635469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1ea39471865)) (.fork (leaf 0x1e61ec39863) (leaf 0x125e44274))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xb8d6a236)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x110a1f)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x149862))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0xf15db256)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15226444809) (leaf 0x142854))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xd7da8248)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xea1942a845)) (.fork (leaf 0x15a2ac5288d) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x10ce12266)) (leaf 0x1c23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [93, 81, 121] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 14 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 114 [113, 122, 50] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(inc h 18 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 11 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 86 [85, 82, 70] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1ce394718c3)) (.fork (leaf 0x1021c436831) (leaf 0x11e635270))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xb0d5a2b2)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1ea3945a875)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x15069928c))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0xe95cb252)) (leaf 0x1ba3346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xd0d9a244)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1722a452889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xd619431823) (leaf 0x106e06262)) (leaf 0x1ba35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1ee3a4738c7)) (.fork (leaf 0xfa1d439865) (leaf 0x12de54278))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x11e80c)) (leaf 0x1f22e45a839))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x5a034)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf95eb25a)) (leaf 0x1e234467891)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x2023c4778d1)) (.fork (leaf 0x19e27c4888f) (leaf 0x145683504))) (.fork (.fork (leaf 0xe615c29813) (leaf 0x12689c)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x2023fc4087f)) (.fork (leaf 0x1e22c456831) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x11161b434)) (leaf 0x3e86f0dc1b63284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 0 2 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 16 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 24 6 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 115 [116, 123, 99] (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(filled h 25 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 20 7 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 120 [119, 128, 104] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 88 [86, 120, 24] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(prev h 27 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1fe37c6d89f)) (.fork (leaf 0xfe1bc3582f) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x1da3ac668cb)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x10f195) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xe6dc6250)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1f23a473869)) (.fork (leaf 0xfe1ec3983b) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x19a1342580d) (leaf 0x121892)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1ca2d452825) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x1021842f859) (leaf 0x1035ff3fc)) (leaf 0x10f1d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xb212423809) (leaf 0xbdd742e6)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0x5)) (.fork (leaf 0x1be2fc5089f) (leaf 0x14a864))) (.fork (.fork (leaf 0x1b61ec2d81b) (leaf 0xf55e3258)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e23bc738cf)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xdbdb024a)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xf61cc2d853)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x2d03a03c0700d219824028) (leaf 0x134838)) (leaf 0x1ba36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 111 [109, 127, 79] (by decide))⟩,⟨(up h 55 [53, 63, 23] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(bitC h 9 1 1 (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 15 5 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 6, 102] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 23 6 (by decide))⟩,(bitC h 40 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 3 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [80, 95, 111] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 45 [61, 13, 109] (by decide)),(inc h 19 6 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 119 [120, 115, 103] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 12 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(low h 52 [51, 56, 60, 36, 20, 116] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1d639c718c3)) (.fork (leaf 0x1e61ec3a873) (leaf 0x12263d272))) (.fork (.fork (leaf 0xca15424845) (leaf 0xb4d62234)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1722844c889) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xf21642b855) (leaf 0xed5d3254)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1e23b4758ad)) (.fork (leaf 0x14622c41803) (leaf 0x141852))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xd45a1246)) (leaf 0x19a324628c3))) (.fork (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762b45588b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x109e0c416)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1ee39c638a7)) (.fork (leaf 0xf21dc39837) (leaf 0x13e84c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x11f80e)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x2102202402803004)) (.fork (leaf 0x1822844f891) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xfcdf225c)) (leaf 0x1101d1)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ee3cc71873)) (.fork (leaf 0x16224446889) (leaf 0x148689288))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12781e)) (leaf 0x19e334658c3))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x1da394568a5)) (.fork (leaf 0x1e62ec5a8b3) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x11462126a)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 1 3 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(inc h 17 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 115 [123, 99, 83] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 21 7 (by decide))⟩,(bitC h 39 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 121 [123, 113, 57] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 89 [90, 93, 121] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(inc h 28 5 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0x1da1b43284d) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x1ea3946a8c5)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x6609c11803) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1aa2d44a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0x1288a0)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23a4738c9)) (.fork (leaf 0xfa1ec3986b) (leaf 0x13666527e))) (.fork (.fork (leaf 0xda1442684b) (leaf 0xcad8e240)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x15222414809)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x1025fd260)) (leaf 0x1b635c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ea39462865)) (.fork (leaf 0xe618c29833) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x101147) (leaf 0xbbd702de)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x159eac556))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x12c8a8)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0740a80d) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x13623445883) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xb615c2a853) (leaf 0xd9dac248)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1a233c2884f)) (.fork (leaf 0x1da2b45288d) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x10de14266)) (leaf 0x1f23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 1] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 61 [62, 57, 53] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 54] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 57 [49, 41, 25] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 48 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 30] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 11 7 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1d6394718a3)) (.fork (leaf 0xee1d439833) (leaf 0x139842))) (.fork (.fork (leaf 0xca13422843) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x1722644b889) (leaf 0x15269d28e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0xeb5cf252)) (leaf 0x3b06e0d019a3284604c)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x2022043c871) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x19e1442780f) (leaf 0xd259d338)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x7e0dc17827)) (.fork (leaf 0x1d22e454889) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x108e0a264)) (leaf 0x1ea35462895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1ee39c718c7)) (.fork (leaf 0xf21d432855) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0xb613425843) (leaf 0xc357f2fc)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x6a054)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x1606b9296))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xfb5ef3dc)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ee3d479873)) (.fork (leaf 0x14224447889) (leaf 0x146685508))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xdfdb824c)) (leaf 0x1a232462889))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1e62dc5a8b3) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1358ba)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 57 [58, 59, 25] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 46 3 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 16 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 64 [60, 56, 128] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 7, 103] (by decide)),(prev h 9 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [98, 122, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(prev h 5 4 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 50 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 21 4 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 121 [122, 123, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 13 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 89 [90, 91, 121] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x2023846e8d9)) (.fork (leaf 0x108a0f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x1ee3cc6b8d3)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x107125) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14ee9628c))) (.fork (.fork (leaf 0xee17c2b817) (leaf 0xe7dc8250)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1da3ac718cb)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xced96242)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xbe15c0f817)) (.fork (leaf 0x1ce2dc53827) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x105603262)) (leaf 0x1ea3646a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c718c7)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x12be50278))) (.fork (.fork (leaf 0xb214424809) (leaf 0xbfd782ee)) (leaf 0x1822e45a839))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x4e01c)) (.fork (leaf 0x17e27c4b81f) (leaf 0x15d6b3564))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xf75e725a)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2b44888d) (leaf 0x144681286))) (.fork (.fork (leaf 0xb615c29843) (leaf 0xdcdb224a)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xf61cc35863)) (.fork (leaf 0x1622b454831) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x110619430)) (leaf 0x1be36c4d85b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 112 [110, 108, 128] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 3 (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 45 3 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 11] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 8 6 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [108, 98, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 115 [116, 113, 99] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 4 4 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(prev h 49 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 20 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 12 6 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 88 [86, 84, 24] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(prev h 27 4 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1e639c718a3)) (.fork (leaf 0x1e61d439833) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0xb6d66234)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x2023e47b8e9)) (.fork (leaf 0x17627c4d893) (leaf 0x1566a5290))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x12b826)) (leaf 0x1be3446784f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x18628c41803) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xd5da4346)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x1760f41d81b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x10ae0e41a)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0xee1cc2b837) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xc758723e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c629451883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0xfedf63ea)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1e638c59873)) (.fork (leaf 0x1a22c448889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe2dbe37a)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b5))) (.fork (.fork (leaf 0xe21b435865) (leaf 0x11562326a)) (leaf 0x1fa3746a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 13, 93] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 43, 27] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 121 [113, 89, 57] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 14 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 28 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1c237c6d89f)) (.fork (leaf 0xe21b43284d) (leaf 0x11762744c))) (.fork (.fork (leaf 0x1021041f831) (leaf 0x1ba354668c5)) (.fork (leaf 0x1ea2d459895) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x16a2644a893) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb215c23817) (leaf 0xe45c1380)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1d239c728a9)) (.fork (leaf 0x1021e434839) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x10114b) (leaf 0xc9d8c240)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x12222408809)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x1308b0)) (leaf 0x1b635c698c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1ea3a472865)) (.fork (leaf 0x1e61ec39853) (leaf 0x126e46274))) (.fork (.fork (leaf 0x18e15c23843) (leaf 0xb9d6c236)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1b62ec4d893) (leaf 0x1596ab292))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0xf25dd256)) (leaf 0x3b8680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x1da3946686d)) (.fork (leaf 0x1922a444809) (leaf 0x140e7a284))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xd8daa248)) (leaf 0x1aa33462845))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xda1ac2684b)) (.fork (leaf 0x1da2c4568a5) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x10d613266)) (leaf 0x1c23646a859))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 111 [112, 109, 79] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,⟨(up h 90 [89, 74, 122] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(prev h 14 7 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(bitC h 36 0 0 (by decide)),(inc h 7 3 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 114 [116, 122, 50] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 35 [33, 43, 99] (by decide)),(inc h 2 6 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 48 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(inc h 18 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(up h 118 [114, 102, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 11 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x1e63ac728e3)) (.fork (leaf 0x1021c434831) (leaf 0x11f637270))) (.fork (.fork (leaf 0xca12422843) (leaf 0xb1d5c2b6)) (leaf 0x1722dc53837))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23dc798e7)) (.fork (leaf 0x13225c4a889) (leaf 0x14785e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3104604c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x2022043f879) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xbe14427847) (leaf 0xd1d9c244)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xf616c1d81b)) (.fork (leaf 0x1722c454889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xe619431823) (leaf 0x132834)) (leaf 0x1ea3746a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1d239c638a7)) (.fork (leaf 0xea1cc32855) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xc2d7e23c)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x5d03a)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xfadee25c)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x19e27c4780f) (leaf 0x145e84506))) (.fork (.fork (leaf 0xe616c29843) (leaf 0xdf5b724c)) (leaf 0x1ce33c63847))) (.fork (.fork (.fork (leaf 0x2782f03e04007a0e81a02c) (leaf 0x1be33c4f88f)) (.fork (leaf 0x16e2d4598a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xf61bc3582b) (leaf 0x111e1c436)) (leaf 0x3786e0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 56 [52, 64, 24] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(inc h 9 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(cycle h [13, 29, 45, 61] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 106 [110, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(inc h 5 3 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 21 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(inc h 13 4 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩⟩,⟨⟨⟨(low h 30 [29, 32, 26, 22, 62, 94] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 21] (by decide)),(prev h 27 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1fe37c6789f)) (.fork (leaf 0xfe1bc2782f) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xa611421803) (leaf 0x1de3ac678cb)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x2482901a02c05009411004) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x16e2644b893) (leaf 0x14685c))) (.fork (.fork (leaf 0xee17c2b847) (leaf 0xe75c7250)) (leaf 0x1ba344668c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1d239c54869)) (.fork (leaf 0xf61cc3585b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xcdd94242)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xba1540e815)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x131832)) (leaf 0x1aa34c62895))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13c848))) (.fork (.fork (leaf 0xa212422809) (leaf 0x11d88a)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x7)) (.fork (leaf 0x17e27c4d88f) (leaf 0x15ceb2294))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x12d82a)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1de3ac738cf)) (.fork (leaf 0x19a2444688b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdc5b124a)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xda1ac32863)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1548f8))) (.fork (.fork (leaf 0xf61bc3686b) (leaf 0x10fe18268)) (leaf 0x1be36c6989b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 111 [103, 127, 79] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 22, 26, 2, 82] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 59] (by decide)),(inc h 15 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 8 4 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 49 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 12 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 61] (by decide)),(inc h 27 3 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e0440780b) (leaf 0x1d639c71863)) (.fork (leaf 0xea1cc29833) (leaf 0x12363f272))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xb5d64234)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1b22e44c889) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0xee5d53a8)) (leaf 0x1a233c6384f)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x1da3ac728ad)) (.fork (leaf 0x14624c41803) (leaf 0x13d673282))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xd55a3246)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0xf61cc1d833)) (.fork (leaf 0x1762b45582b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0x10a60d418)) (leaf 0x3d86f0d81ae34863096))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0xfe1dc39857) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xc658523e)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x2402803004003004)) (.fork (leaf 0x14227c48821) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xc217c2d857) (leaf 0xfe5f525e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc59873)) (.fork (leaf 0x16228448889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xe25bd24e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1e62d4598a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x114e2226a)) (leaf 0x1fa3746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 23] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 1 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(prev h 17 6 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 25 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 59 [57, 63, 43] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(inc h 6 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 16] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 43] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 121 [123, 89, 57] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 89 [90, 81, 121] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 28 6 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0xe21bc3582f) (leaf 0x13783e))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x1a233c668cb)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1aa2d44a815) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xe65c5250)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1f23a4738c9)) (.fork (leaf 0xfa1ec3583b) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xcbd9031e)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xba1340e80d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x14d86a))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x102dfe260)) (leaf 0x1e636c69893))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x1e61cc29833) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xbcd722e2)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x2023fc60881)) (.fork (leaf 0x14227c4d88f) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xf45e1258)) (leaf 0x1a233c668c9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1e23bc758e7)) (.fork (leaf 0x15623c45883) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12589a)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x10e615266)) (leaf 0x1be3746d8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 15 4 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 7 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 3 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 128 [127, 96, 64] (by decide))⟩,⟨(up h 79 [80, 77, 71] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 19 4 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 12 1 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 26 7 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1e6394718a3)) (.fork (leaf 0xf61d439853) (leaf 0x12163b272))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11a804)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1422644a889) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x12a8a4)) (leaf 0x370680cd1943104604c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x20220438841) (leaf 0x13be70280))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x123816)) (leaf 0x1c631461883))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0xde1ac1782b)) (.fork (leaf 0x1762b4558a3) (leaf 0x150870))) (.fork (.fork (leaf 0x1ca1a432845) (leaf 0x10960b414)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1ee3bc738a7)) (.fork (leaf 0x1ea1d432855) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0xc4581300)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x73066)) (.fork (leaf 0x1c22844f899) (leaf 0x160eba572))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xfbdf03de)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc69873)) (.fork (leaf 0x1a224447889) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0xe05b9370)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1762d4598a3) (leaf 0x15787e))) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x113e2026a)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 57 [58, 61, 41] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 50 [52, 34, 114] (by decide)),(prev h 25 4 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(prev h 5 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(prev h 50 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(prev h 13 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 89 [90, 93, 81] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1d639c728e3)) (.fork (leaf 0x1021c437851) (leaf 0x1388c0))) (.fork (.fork (leaf 0xc612c21803) (leaf 0x1de3ac738e3)) (leaf 0x17e2e45b8a7))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1ae27c4b893) (leaf 0x14f69752c))) (.fork (.fork (leaf 0x1ae17c2b817) (leaf 0x129822)) (leaf 0x1ba3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1d638c6586b)) (.fork (leaf 0x102a03) (leaf 0x1408d0))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x122814)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xee15c1b817)) (.fork (leaf 0x1722a453889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x105e04406)) (leaf 0x1ea3646a855))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1ee3bc748e7)) (.fork (leaf 0xf21d439865) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xd216424809) (leaf 0xc0d7a2f2)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x5602c)) (.fork (leaf 0x17e27c4781f) (leaf 0x15deb4566))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf85e925a)) (leaf 0x1c234467891)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2444788b) (leaf 0x144e82502))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xdd5b324a)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x2023e440879)) (.fork (leaf 0x1e22c456891) (leaf 0x1558fa))) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x110e1a432)) (leaf 0x3e86f0db1a43284d05a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(prev h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [47, 11, 107] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 102 [104, 110, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(conC h 0 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(pinD h 9 0 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(cycle h [11, 27, 43, 59] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 24 4 (by decide))⟩,(up h 106 [108, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 115 [116, 119, 123] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(prev h 4 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 20 5 (by decide))⟩,(up h 104 [103, 112, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 71 [72, 69, 79] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 12 7 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 88 [86, 72, 120] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(prev h 27 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1e61ec3b873) (leaf 0x125643274))) (.fork (.fork (leaf 0x102145) (leaf 0xb7d68236)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2023e47a8d9)) (.fork (leaf 0x17627c4d88b) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xf05d9256)) (leaf 0x1be33c6384f)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1da3ac6686d)) (.fork (leaf 0x15224444809) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0x124818)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xba15426845)) (.fork (leaf 0x1d62ec5582b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1338b6)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1ee1dc2b837) (leaf 0x133e604be))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xc7d8830e)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x11620c05803)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0xff5f73ec)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1a625449883) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xe35bf37c)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1e62ec5b8b3) (leaf 0x2b9))) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13683c)) (leaf 0x3b83f0700dd1a83304e05c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 0 (by decide)),(inc h 2 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 18 3 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 59 [43, 27, 123] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 14 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 89 [91, 93, 121] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 110 [112, 106, 102, 126, 78, 46] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f5e7c98a949f2b3e545444f899f2a2a1a7cfca791f3e3e245354fd59f3e299a7e9c9550d993f464aa85109f9f255c1244fcd92a608f27e5c953022d3f2611c86cb12d93f1e3f08a150fc93f1637288749f87257403f8fc1871203927dfc7891f7b20243ef4fbb8a8619e27dcc5730aea25f27dbc96d0d8222144294fb59eca142c3c085049f6703a44ae4fb198921b9c6254faf98563da46164fad965a16445974fab8c86191432386491ec21db43b7897c9f5305744b04fa792ae3e1c0944fa592ba039471480ea9f4701a40314f8592d20a6471982a09eff235c43f4f818a4a020c4b24f8f963e3d9c5904f8b96762cf47c3c961024e25942cd896e9f072d5c5ac8f91829225827cecb491ede2d2a7cbcaf301ba2bd27d0cfa1160a2bcc57a8f971f423e6c7c68b051f3a2ae45648adb1f422c1c5718aec9f2f2b344d28ace9f3b2bd45798aaf133a2ac27d0cfa11f3a3e345658f9b157a3e5c5568f93153a3e447c18f871f163e3c7c08f7f1c0a380c5164f7f9efe28ea7c0cf8114913e3e7c78a529f173e2c5304f879f0e29c27c1cf8315013e467c88a8e9f3b3e347cd8f991f263e5456f8ae1159a2b3c5648ab915762abc5588aa9152e2a247ce8f891f0a29a45358a6514b23b7c52b4f9d94f229cc53a80e11f393e865718af09f3f3e7c52a8f6314ad3e7e7c28a589f3b15544ae4f8d957e3db45604f9b9f323e5c5554f999f323e6c7c68f891f0a29ec53e8a7514d229ac5328a591dba295a7cdcf9515153e667c98a989f2f3e5c7ca8f9115193e5e7c98a9a9f2b2a0c7b58a849f272a447b28a929f233e0c7c68a7e9f073e1c7c18a6e9f0f3e2c7c38a5e9f173e3c7c58a509f1f3e3c7c88e031c0228aa7c8cf7f14713e3e7c08a469f1b3e0c7c48a6c9f073e1c7c18a5c9f0f3e2c7c38a4e9f173e2c7c68e011bfe28a27c6cf7f146d3e2e7c08a449f133e0c7c28a5a9f073e1c7c18a4c9f0f3e1c7c48dff1bfa289a7c4cf7f14693e1e7c08a429f0b3e0c5258f851f0e37ec6fc8a229f0f3dfc5184f859f0228fa7c1cf831f0a37f46fd8a249f0b3dfc5194f8394823e064ab8a3c9eff254c5174f7d8012278c0054f7b801227840054f798012277c0054f77801227740054f75801227540054f73801226f40054f71800a26340034f6f800a262c0034f6d800a26240034f6b800a261c0034f69800226140014f678002260c0014f65800226040014f63800225fc0014f6192b225544bc4f5f92ae254c4bb4f5d92aa25644ba4f5b92a6255c4b94f59801625440044f578016253c0044f559296002a7a9c94900153d464a2800a9e9f24fc0054f4d927a002a7a5c93b00153d26472800a9e8f238c0054f45903a002a7a1c81b00153d0637880069e7f1bbc0034f3d8dda001a79dc6eb000d3ce637480069e6f1abc0014f358d5a000a799c6ab00053cc635480029e5f1a940054f2d8d46002a795c6a100153ca62d580069e4f16a40034f258b4e001a791c5a5000d3c862d180069e3f16840034f1d8b3e001a78dc59d000d3c662be80029e2f15ec0014f158af2000a789c537000d3c4629a80069e1f14cc0034f0d8a62001a785c52f000d3c2629680069e0f14ac0034f058a52001a781c527000d3c0628180029dff14040014efd89fe000a77dc4fd00053be627d80069def13e40034ef589ee001a779c4f5000d3bc627980069ddf13c40034eed89de001a775c4ed000d3ba627580069dcf13a40034ee589a2000a771c4cf00053b8626680029dbf132c0014edd8992000a76dc007098e001276cc007098a001276bc0070986001276ac00709820012769c007097e0012768c007097a0012767c00309760002766c00309720002765c003096e0002764c003096a0002763c00309660002762c00309620002761c009095e002a760c009095a002a75fc0090956002a75ec0090952002a75dc009094e002a75cc48700113ade24280089d6b120c0044eb389020022758c42700113abe21280089d5b108c0044eab88420022754c41f00113a9e20e80089d4b0e6c0044ea387320022750c39700113a7e1ca80089d3b0e4c0044e9b84be001274cc25d00093a5e12d80049d2b09640024e9384ae0012748c25500093a3e12980049d1b09440024e8b849e0012744c21f00013a1e10e80009d0b086c0004e8384320002740c217000139fe10a80009cfb084c0004e7b841e002273cc20d001139de10580089ceb08240044e73840e0022738c205001139be09f80049cdb04f40024e6b82760012734c1390009399e09b80049ccb04d40024e6382660012730c1310009397e09780049cbb04b40024e5b821e000272cc10d0001395e08580009cab04240004e53820e0002728c1050001393e04b80049c9b02540024e4b81260012724c0910009391e04780049c8b02340024e4381160012720c089000938fe04380049c7b02140024e3b80c2000271cc05d000938de02d80049c6b01640024e3380ae0012718c055000938be02980049c5b01440024e2b809e0012714c04d0009389e02580049c4b00a40004e23804e0002710c0250001387e0028023000d38760028021000d386e002801f000d3866002801d000d385e002801b000d38560028019000d384e00080170005384600080150005383e00080130005383600080110005382e000800f00053826000800d0005) (ReplayFast.packedGroup 6 0x2d8a8c5cb6516e53e567c18b609fd33fa47ca8f931606462c7f08aee9f2b2c647c98afd15e62bd458b8b0b13522c227c9d18b15c62baa8c6cfdd15a5462e7ee8fdf15b13f767ee918b231a3e4c7ca91891f3d46368be8aa4a31745bc55a5189a312257453984e714e94626539911114e9461e60e8f73183d461662b8f7118b1460e632871518cd46068c0895d1a520e3469351819a4e2064694512d92be44b44b68d9b11923672896cd9b21f23672847d08f1b8e447c6e2508f92da423c6e3912d1b89423e84789709fb3379c7bd8de8a2ff37bc7be8df09fc33f7c56e8fe122de3e6c55c4fdf9fbe45fc8be8fd8a2ff45bc55b517d953e258c550904f12b53e0e5ab8f8312ce16fc5ac4fb19f6225ba8bdc18f12c945e68308f5d0e0a1f7a8bbc963122245d62c78612a2e700ec8205171a0c223fa8b7caaf1f022ac28b6cc97195632b464e8c9f1922272c644516b92d60b3411482fa9cbf25840ae8e5f02c145a67b091679eda3d7a8b2c971122217ac4825163848a09e411051618d7e1cc28afd12d11d6116a8aec6470c8a40aa8a9cf6904d6454a8adc76312f945663a0874b09c645547b0875b12f9455e3a587451e72138c7b051558eb245128a9c22b044145464b1858f12c624443448618a29f22ac50b88a4a29b18644b1514b8b1e18628a4c89510fd451e6be83c71afd45163af8f60a28722dc45451419f0e3e04319818ea27f0b1c89ec75712d144ee4b2895d0a321594787863aa27325b44298a0b10a944de3088962a26b0b241608f5ea26725940cb818f00ee3d7c0d1819d12f544c66768cef217e1f2c4b5512f83322592896c469223e25b2895c45712e144a64b8892d106223fa893c3251d1e0caa892c82910563d72891c5d312bd44867c885b712cd447e4918962a23b25a41508f8512da0f0c1dd8e991cd23d7a88dc90f12d944667468f5ea22f0ff4201897aa22b19fc4af51138e0e1c347ae511180922582887c0a5014e3d6a886c3ab07523d6a885c95d0ace3c142b15109a00a0a6a883c1d503be26ec33c51058f5e25aa881c467073e1172880c84f12d943fe6be88891afd43f6451883712dd43ee237823b10960ef287cc40b117e25a287bc437085e419a849c2cf212543d6402880f12f943ce2ee85e312f941863c79060a1e3259c2d786030ce143be37d8f5ca1d71e3487550ed9b9a11fc6e750eb8df61f82847cdc51b8e423c48a896aa1d3259c34885ff0ce9439e4d58162a0fb235c83e509592de1b6484a90e59116223c4be50e3805a256a870c83510663d7286fc6fd0e5143765c58b9ca1b720443f550d98a3218ea86bc0ed12b943560ea8966a1a70f344bd50d190f2283443e50cf92ba07dc07750cd8b5e432e2c2857e9e173c0c7858568a19336bc7bb8db0a18f26cc0ea50c592ba07cc07750c392ce07c483c50c1873e116a85fcced066e33ba85ecd7d1afe225444b8f60a17725740ff80eea17303bc4ae50b792ba26640744f8181023e044ae50b599823352859cd351eea34da853cdd1214d42c64ae81f701d142be4e78458a15b18fc4b250ab873e114a854c96f0dbe3cdc84f5089a112376a853d0891bb14246848896aa14b220c440897ca14724ac493897ca143119c22d509f90f625ba84bc23b212d4276497859710e9426e322863ea13324ac34a894ca12f1b244b6509592de21dc510887aa127119c22a509185ee270c17c508f9b8a11bc6e3508d92d21ca45078726a1171f144be50899baa3de46eb50878df61e3435986b0a0fb22f437b907ca10b18143018f5ca10740b447f50818dfe1f8a83fc59912dd41f641888aca0f71bd4832507992ce05fc833507782ce258283ac8110fc541ce3a8875312f941c636f8874a0df1b9c4b7506d877e270c1e0506b8e86283c3a0506983ae259a833c1d312cd41963c488090fd1418e4b285ff125e18d2830c78d1eb9417e37b88a6a0bb1bfc453505b9ef2122282cc1dd12cd415e22a8970a0ab3de419f8488a0a709a41318f5aa0a33d8481586d70e91413e037850f12d540661399018a09b01a480b891312d5412e4b885f72093244c48050479ece160c2d8857ea08b07744db81d6a0870cd41988f5ea08305844b0503f921a232c4a3503d9efa2374495894ca07725c44858927205d40e632c85dd0d4d40de4b187510ea6184c30d890d121625f432c8657205540d6342868712f940ce3a28a0d0e9140c6489891705e540be4828970a05b20e441d8f5ca0571d543a78f60a053259c24c8187029e074a813c70f11ae1d02812c46708a5408e4b484db0eaa1cb2810c803101625f280dc7bb2035407e3f987ed12f9407617382e91eb5406e3df8f60a03309b47ad501780d6184a80ac0f301ea3d7a809c96508f601f40c75011924a244c22c500f88f61142806c7770ef63d72805c45120130b8c1708f5a9e7b25ac3d78f3d0f65401e16c82d71eb53ef63ba8fbca00b0acc15c8f5ea00737dc7034faf9f5e30da800cfaf18693ffe7d78c329ffb3ebc6184ffb9f5e30ba7cecf9d16a93fe67ce8b529fef3e745a84ff59f3a2d3a7f9cf9d16993e2e7c58b469fe33e2c5a24fef9f162d0a7f6cf8b16813fae7c58b3e9f1f3e3c5954fe99f1e2ca27f3cf8f164d3f967c78b249fc73e3c5914fe19f1a2b227efcf8d158d3f767c68ac49fb73e345614fd99f322a9a7c9cf93152d)) (q (ReplayFast.packedGroup 6 0x37ca864d0c91b5a44b46d150c9a19236da8c4d1891b5644b46d05189a19236d27eacfd51b5244b46cf4fd5a19236ca7c4cf89230234ca7c4d0b31a813f5e7eb91811a613f5e8598d3ea2fb45f48c08d2ca2fb42cc69d4fe59fca45f47d88c54a2fb46146314fe5a30631c27f6cfed1fca3ec46294fe5a30a31827f6d18318dd3fbe7f78fed1f6231427f6d18518bd3fbe8c18c6c9fef3fdc7f78fb1189d3fbe8c28c5c9fef460c6354faf9f5e3fdc8e08c1a9fef461c6145001a0023fdc8e08c189fef461c6134fff9ffe3fdc8e08c169fef461c6124ffd9ffa3fdc8e08c149fef461c6114ff59fea3fdc7f38b351fdd3fd67c18b5ea2df45bc7fa8fed1fca2cca8b7cf8316b93f6e7ed916f22fa3f5c7c48fd523114b5e2c98962a5ab3e4c4ad515b9a32345c8ad8d1706de34628adc7f512d5455640c838d12b9456632186470c9219148ac86d91ec2138c3a2915522b544667b4896905423e1488c8220a01725c423d900aa3773d9c0a18125022144c66768cef226246ea8a4c96f0db24522969cf690e0a1b7c35852d19eca1424282505f917a417a8d5c91112da245c48991ab0785458e7b49162a59f3d9404d807900c54676488919ca18325c423390c0a12725c41678467212626dc22d52cda12625c2865cf6721954b2e7b2807d00c542667b2806905a2018a843cf69210d3df67be90989eff25bc1238f7ea59309bc13a8fbea58f463c34e52c592e20b948074fb58a8e17c47da4e3f9c7e393419452c3865a266c19452c18fc227bc3f452bf92ce43544d681d8a57b258c30d89e90c314aee4b8845913a6115295cc97108b626dc22a50b7a16e435a785cf0b12b941b6836896ca56f3db404c52b588b225c2959c45112e14ac622d8970a55f18f44b252ad8c722592955c61712c54aa630a8962a54f186c4b152a58c762592951c63712c94a862eb895ea53f0bcc4b5529d9ed21ac27bbcf7711cd4a6e428896ca53321dc4b7529790fe25ba94ac87912dd3de67bc8940a52721d44b7529190fa25ba947cf7b09454a3606a895aa51719d44b352898ce2259a943cf6d0a714a163d8896aa07b203c81e52839ed20882940c7b312d549fe3988968a4fb1cbc4b4527b877625b293ccf67022149de178896aa4eb0bd44b5527385ee25aa938c2fb12d549be7ba839ca4db0be44b5526b9ede16b2934cf6500c5499e067895aa4cb03644ad526381a2256a930c0d312b5497e06b895aa4bb0a644b4525b9ec600aa92cc16312c1495e14b8968a4ab3dc41305253878625b2928c3b912d9493e1df896ca49b0ef44b6524b878225b2924cf770851491e0af8960a48b3dac02f52439ece15fa920c19312c948fe0ca8964a47b06444b2523b9ee6084291cc19712c948de1508968a46b0a7c4b45233853625a2918c85312d948be42a896ca45b173c4af522b8baa257a914c5d112bd489e42b896ca44b1ca44b452239ef6251a910c72d12d1487e4828970a43b3df44a6521b91fe25c290cc67712cd485e3098962a42b21344b65213920e25c2908c90312e1483e4808970a41b039c4ae520b81ca2572904c45312e1481e0ec8966a40b076c4b35045a08a259a901c56912b948067b28504a3ff158c4ae51fd8ad625728fdc56512b947e62b3895ca3ef19cc4b351f58cde259a8efcf7d094946364b688c5223e44027c9c03312d213744af4fe79fce3e4c5898b1516162c24571895b01f625745798af915ce46345668545159d3e4e7c98af323be256c5718ae7231a2b340518acea3e707cc0ef51f184f209fc7ad51ef92c2050c0928fa8a3db1f7c50887e4a3d725740ff804101c947a61d18f5aa3cf3df424a84a4a3cb03ac4ae51e39156284c4515189a31229da7c9cf9315f9423e8478dcaa3c3423c6e451df9f262bfa8bed17d154545be8b78ab2a3bb259403f81ff22f5476e4b1850d23a9476645188a721c21c8426951d78e5625a28eac9630c8e185a8e9cda511b2369a8e8cc9d0576327a8e7cbd30c962f528e6c9630c8a162430d51cb92c62594322861b1e3618f28e4cced0f8233ba8e3d18f071a158407351c592d20a64749829aa3873dc47af51c19822463c60751bf97c22f8c5e98bd5178e26e45df51bd993a1d5c64f51bb8f8e25f28dcc63512c946de14e8968a36b19fc33851b391be25ba8d8c969235f0a844c7829ca35b394c7288fa8a35708d44b55111a222139c4ae51a9916e453a8d2c96b208646928d3c8050fbd46964b582cb06b60bea8d1c35d06e641847e35161a05645847b051a182ca25828cfc90d121625f28cec96d1226245c4b582350775466e3de87b912f946664ad80d9131e03528cbc96d046a465623383baa327136439451918b6216e47ae518fa31e46441018960a3231a5c4ae518f92ce07d40fe89650d3625727cbc189030e3d6a7c6c5bb0b7a3d727cdc96d073e10041dd4f999ec6134a7d0c9630c3627d430b4fdf9cb63a247ad4fe192ca165c32286389f1f1e043be8f5c9f1725747d9899b01dd3e76199832f12f53e7e3f18a190fbd462e8c58f9f1f3a3e2c7f48b391f1e3f847ef8fa11f323e6c7c68b1b16122c745668ae31f2e2b345848a9f017a256a7cbcaa715763e5c5678acd16162c245578ab101b615344ae4f9795922adc5638add15da3e5c5804fdf9fbe2b5c5718aea9fc32b8c7f08aed16063e8458e4f9f9f06) (ReplayFast.packedGroup 6 0x482aa03c64912f950166728cfaa8070194934540198724f1461d53ff92ce07dc9fec14720cd3bbe7778ee723f54fee753897aa7f340ac7b086d70e954fde36092209de348a4778922aa7eb22cc45d897ca7e7464445253f19ac24fbe6ba8d86a7db1b9446b874aa7d74bdc97a908925f23e548538ff0a7d3191c7b053e783f225ea9f2cbb1178d4f8e4b484db117a4f868eb8a0724414f7e323851b25494f7626b8f98a7b725a445a93d98d8a4894779927ea7af25b445a881f27354f5628f9200a7a710341fc53d192ce07840f59044a6bb24949ae896aa79f485c786914ca79b1d943b0897ca73725b49bf939aa79740cc4b7538fa71e25929e4d2b308f625929e3c67f275a19e29e2cfc9046e25aa8a2d1450cba19849e251458cb61984331865d228a25f29e2c7631ec14f0e8d984150e814f061d683b725614efe92089ab247d4ef60c2818326a54eee2cb92aea773236c90e53b79f0201ec8ff53b591a222c4456537588ce4dd29d9c96b04660cc4938534da05619449a653b1a3ea27e494553af870602841aa50d1a1a225ba9d6c5b30b5e3d729d5c5190c9e4a8a9d4d28322c6091c3a053a789b23e629d2c83712dd4e8e91989c124694e867b79042a19716bc865539fa36610549ce509b92ca165c84d539d9ec240ac36c874aa73725b4913922f0d8216347b05399a45e3cfc88053978fde1fdc8524fd192d64de47e85395904620947ae53938d764a729c8c67f0b6a19e28b0d16112d14e3e28c8647271b42b44fb92a4a7171ae4969537190464dc29c4d35d08ce48429c3ce311c6a497a9c2c47b08fe486a9c1c16b02e2410a9c0c17b23754dfe44288871ec14df6488920ea6f71aec969537980de256a8d2c96b12da08d493d92531cd246929bbc9652472267c89750e792c2439c8205375a6ba483a9b9c5b5116e22ba9b8c6bd25a547a61d091e8a6df25bc4978964a6db08a4941536ba51219e40bf869112c94da64b8847b25664d9e0c281831eb54d961169282a6c71a3433d928aa6c3049493c535f816e0e0c1aa535da23e11bc4b651a98b6a46a29adc02f0296496a9acc6df12dd4d5e29d9200a6ab0dcc3fe896aa6a70a041418f5aa6a320b44178f5ca69f17ac4b1534da0e61934815534b8e261f7a9a4d3490fea0dbc4b553498ff225a27e4cfc90d8e25a281fccfb19fa42fc6708cc3199944164b587f122093dee3fb8f7b0d0e40fa932c95b24ca265c930534780da4a329a2cd591ae54d0e6ac8d6ca2fb352468e917ca68333cc683533fa5ca338a99eccc919c54cee6648cdca5b7328c65c5183a3063232971cc791919461663c8c92a30f461c8c24ffb97b22fba7fbcbd917e93ff65d68bc2a5cf2eb45e44fe39fc62e72977cb6916fd3e0e7c18b78a5e32da45bc52f3a5da36049798d6aa5db46049798d6ea303460497692f11a9546068c08d5aa5db4bb48be92ef1a3d4bb697592ed1a114bae97492eb19e94ba697292e919bd4b9697292e719954b968e092e5197547067d891c119493ec68c18fb1191d460e8c18ffd1fee3fec6205183a30631ea7fed2e11ffa4b8c60352e1a5be4b845f852dfa5ba4b7c5ed52dda5b24b745e252d9a5b24b6c5d752d99fc64b645cf4fe39fd63f8c5c650398d0a3dcc81c85dd2056195c3534feb9f063fac5bd4fa39eca383c8038fa29f073fcc7c18b6aa36b051c4b3814d236a257a99ccf65014a01a40be8062a66f1a147b99038a2d30b243ae8767058245a2866cf67105e180c86653358d0e3dec3fd88cb123e251a999c8e10da14cc64a1869ea65f250c3b9532d87220932995c41b02354ca620d8288a11f12841ea4fd9894204aa896c49f047d45be24f81ae9fcf3f9c57c916f225a2c427f9cfe71fe63f6457d50c9a192423a97dd0c925f54bde97b92faa64f35ec6c653259af23632991cd7b1b154c866bc8d8aa63f35446b3531d9aa2359298dcd131f114c666758d00a62f33a4680531599d633fa989cce919fd4c466608cd6a61f3264657530d993632ba985cc9919614c2664d8cb0a60f3f946424faf97f63eba982cbfd1f5d4c0e5e88be4a6032f3c5f24fe997a22f9a7eecba51771462e8c58b949fcf3f9c7ee8ad49fcf2b4457450039bbe400a7f8cddd20053fe66ef8de29f2b37746f152ffa5fe2e028c5d2ff23162e0a7facff516d94bfe97f8f951ff23fc47f38fe9166d4bfe7fa8b70a5fb3fd45b750039bc2400a844cdd32111423e6e1908ea5f7370484751e19b7e478297ccdbd23c143266cc90c8a5ef365c86451899b2a462297acd9323113f566c88fd4a5e7355c8c0d2f11a8d3e266928f889faf348c7eb50b39a4242cc8c08d2ea16742cc69e52f1a5de4bc468d91811a554bc68598d38a5df3414976ccf125d7336c974ccc725cf32dc972cca12383322c7d8d18318ed3f966238fe49fdb31147f64fef98863fba8c2cc3f1fed460e7fd9183230a30f47d88c4ca30b461462d5183a30631a27d7cc0d1f5d400660590009fff30247ff5187980a3ff27fdd2e31ff6461c60191c11825461e8c38c20a5c72fb4970cbd725bf2f0496ecbab25b72e6c96ccb891fc72ddc7f5cf8316cd3fce587916e9f0744b47c18ff31fd62cc45868fe29f073e0c5ad512d95ee3f665688ae49fb729947ed517f94c63f6a801d00322fe3f646f6517fa2fe37d2801d003225a3f646f5512da2fe))) (q (q (ReplayFast.packedGroup 6 0x17cc4b15115893210cc221911507ca0fd44b482eb05da4de44b3895b12c654dc821803124ae38e4716953b233a394492c553b92ce258c2f982ed26f2257c33f91772a76485aa9fce9b24a620844b7553d80fe4832a9dc5911f3554e67c58e711f3954de4b185f32a6e54e433f895eaa7345dc4af553792da044c7cd511585d60bb49bc8967223a257c4b191152a6b17cc8bb55338a924182a98ce451f4a449c7af552f814615144ae552d9912329c65491bd18ea4b8a9eac53d27a952b6a56818112c94986497921a9c8b2574079807523c9498e9318e4524c14f4e1fd93d2aa5725c40bf900eaa530b2c055837f290d549e48890312a4b08d44b6552392d208d4200925caa4325748fc89eb23f9547e4b4822f246d547607b80f912f5546e74d8f5eaa33257c2c788b72451545e3849506aa2b01f484c50ab92e2119c855508392e224bc841551386ba0db41b987e90dea25a27f9cfe71fe6523457955118a7e16cca87c4e5274d54364b686bb2319542e4b49257138e48d2a84c96b24ee273494f55079022150c3ef5505a69245541a087e8aa0739dc7389040aa033dbc7b054ffa6a24e4aa7ed3c512d153ee84b94af25394fae8e993eaa5db456ca00917f28423eb4976531ba2b64c6a8bed40122b645f28c0cfad2802456c8bf9421230235ca859d15b21654bf67d692fca30f50848c34fefa8423fba96fcfad22fe4b7c5fa4feda8423fb2983d421260d3fd67d68ff4a5ff3eb497f52e5a2fe50847d692e519b93ec67d6942122fe3ec28c1d17f1f5a50848c152dd9f5a45fc96e52e9a2fe50847d692e8a38345fc7d69421238232e27c1d17f1f5a3e0a970cfad22fe4b82a7cd17f1f5a4b7c5f74fe39f5a45fc7f14feb9f5a45fc7f54ff39f5a45fc7f94fe79f5a45fc7f352d99f5a45fc96c8bc89fbb52847ee533f9f5a50848bf933ea5ef474c97b50c9a3a6432297dd1d325f546268e99188a5eb474c97a531fa8024c7a98ed40126393f5e8ad8fd69f13456c68a8f88a9ef50046a654f5a802353a84bcfc9212e25aaa79c53d0f1e1f7aa78c141028a3d6aa77c96b046a0d6c165929ea9db259c90289a720b153ae0a781511eb553a68df8ba71761539e330865d1ec153964b78f6126fe1b6484f54e38dbe50d2940d285140e4a02a70c95d01424792a6fd247135e41daa6ecc9d22d2327aa6dc969057200c491a504fa09e258aa6cc26b04e23d6aa6bc5ff12c953564b1850d0cbe44daa69c96b06ba4242a68c96b198a42fca2754cf92ce17fc4b390e90d2227e433754cd90424dfc9175429a6a250a47ae54cb92ce051c0f89204a993259c0f9809f240d531e8bf8fad16ea3f8aa62c2b5056e25eaa61c70b298320243f554bf8e0252f63f887e0a977137c26a8f98a97317ac2f98965030252de0f89058a96b2e142ee895ea967474c6bb9461264e4bec97a94a3a1124be485394a2a3734a8c4fe91b8a9633e3445154af8de61be47ae54ad8bda258a9f9c8bd27e552ae3238519255952a637b88a8a94f105420c86ff294b22d445654238cfe258aa14c96d121e462e35e9100a9433eb45b294a1231550066a193a51a893eb64af8fad12c5474e8e9896ea2ff45fc4ad5421a84225aca00942912d1456e4ad915b284625a2a51cde5200552867fa92fea93f14f428e9200a93b0794a099216a93700e4871925aa9330d9c1b8897aa92f051c0a488a4a92b0ddc1aa5493a6920d749605491a8964ecc7af548f925e20c4484548d961603ec584548b92ba45544b3948903ee496c85880c720d15226020881112b9521e1ae8354a90b1aec88054839df63b7c7ae548192ba51fe29e85411eb951f67ae90e10b32411aa3dc0c9018a4a7a9efd3df12c951e641389089deb3bac77a91faa3ff160c9144ee9a4063ba48ff5477a1c600dc92d547592c619142c6914ca8e7231ca38d0f912d93c8690b8f21255551be238946d88be1172a35c56f0ada25f29fbc96920564fdc7b0541792d240aca0b546992d240ac7b086c124fd519e4b2892f27755056a0a927ea85725a43aa942aa8cb148c320546387f625ea9fec96703e24ff2a30cd891ad235c2a2fc6b5253951765c28177170d516e5e9865317a951665ba92f0a8a31024a28545788d6416aa2ac9630c8e1434a26545392c61a1432192bca8a311b4947544f999a338467b544d92c64aa44f892aaa1b32594815915d21b13f9e5718fe69fb724444b15413a826258a8bfd17f1f263f6a717cb850bb62e1a71fd28d24c638fc7178f5ea89725ac036833521215126676833d19dd511e4ae807f241551167ca8ff0a8872ea45d854418dce0cb2a1fc75527c550f607a895ca87707dc8344f0397a619545ea4f099e123c0c9404f0d9e263c349405439a54a3c748dc5437917a2292a1ac6b9253950ce13e82771eb550c60bd817d1eb550be03992b6a85b138c3a2542b92d2136c46693e0a823258c3229410a85330e484b8c3aa84f08b47ad54259ed23d6aa11cd1726aa3462a10cc391f9230eaa0fcbd30cba2f52a0ec1e303c225eaa0dc581248550668aa83832066138c4ae54078c86501aa0bcf6122c21afca0ac9e524f94eee4b286452775504e2c7895ea297257c0f2914b12c550464b181e5229a16244af540f96162c2407f81031ebd50369218f5c9e473c8c8a65409a8122572a05cf6120361b5c3db540983ee) (ReplayFast.packedGroup 6 0x38ceaa983e7092e1264245849108861124719955307ce552c9bc849912ce110c22484472aba554caa5937907ce1264245849108861124223895f12b600c41b68f6712ce25842078f9d12de4e0c080911524ce55247388e7512c617cca938e77299e55948e54e7792ba00ec83b8e5126de39dc8cb555daaba256c1b68f672086258ca938e311f9a53fc4af4e3392d238cc4b18f6b23663d9c4b385f31ce63e1c4b0840f02b204949b7896f12ca1bd47ce8f7312be256c9d894ff1ef6533c080869323da469c4ae9095238e3e049568fe127d139ce7b3895f12ce17cc9d894ff231e25848f6840f102225747ce803b1ce538ce7b389672aba258c8218961023e49e4089895f12da53fc4888fcc9c7f25a44b6823522393a96371929caa87394482195431cc6492a750cf671eba1bec4b0840f12de1b7c816955729c653ec929929f24f63a6c75b8ea11ca239a44bd8f5f02e2258401d81ef20ed558e4888908a9ff259c33f95489c6325b408991969f9b410c4b3954324f2399c4af93b1231e4ddc4b7892f1ced55762f98962aabf3efc404955b8e1645e2ab2ce5126ed39ce9c19076aaa7552c9bc84970932122c2488433088610fc22484472aa61c541fa895f1ce6410cab2895f1ce6410caa9871512ce556c147828d2a121dfc3f895590fc1556eaa9895f1ce6556c82183310e2a3d9c4b3955f2a66152c2a48547287a3d74aae8fcd1c62150c4ad9043287a151c2a4854b0662231435d94ff20de558c7528e3f24be3e4c7138e33244a54e43f89249075e5422718ce31212e151c2a4896f205a4b4a718c9670a86152c93d92531ca238c4a9d4fcd9ece3d744ad87151c26382c4b688c50d7653fcab1925f1f26488491287f12a123f3489682870e6e0a12aafc95f1ce6410c4ad955f01ea38a471a895d299e439c4b2555faaa6257caaf8e732086558493c8ea712c5557e739955b20861c547b389672aba55243ef956122aa557c7c0896724f2472c9258f8712ba01fc4b285ff2a8e3e74758896f20c625848c79172aabf557c192556592d2259caac8f6712b60db4018956501ea38a471a895d299e439c4b25565a22a499caa4950712ba2584a6b803b2082540c0ba8f9caac74d243f4873524fd55864b38e5112c617cc9d8918f2a9e38ac8d6555f9ece259caae9549060e1c544b395070e2a1f7c4ae955f00762582aafc95d12ce471c9d885f312c5557633f8962aab7410c38a89671f7e0c3c181854b0a8650f47d2895d21ae26444b055598a9650f47615557905a4dea920c96524722664920555592c249644c891a09ce7258c4b385f32a8a49e4732954f2762150c4b09259234226444ae5551a78a44749e286bd253d4dee37d93929d87256c018836d24bd54de1b69522aaa7554c4af89672a6e19fc4b1553792ce16d494485f312c5554eaa9896f12be259c2a48f670a8e3d74388883d0a8625744ad83310b6a551482190152a6e3b0c46b954caaa7554c0a18960aaa749e44af89672aa64decaa795511cca3e74821817512c14dee4b385b5243217cc4b1554d917a22ba761c969058a0db40189232aaa719fc4b1554b9ece12644b3848b0922110c22483df07ae257caa592790666554c761954d2aa24ec42a5854312b62574a8e937b1cca39cc8218e2b1f154dee8d081ef12c1554e197833312ce3e7488b83fb1d5a25a44b695532a6615242a3937b1eb9554eaa793b10be6258aaa8d54f27062582aa7d18f234155362f989629cef20844844e319c62389c92c51158d06499c018895aa9af259c8c781ff29ae4ec2aa5c9631ca2257c4b385f30cfe5514821954b12ce19fc2f98e511ece51cc4ad911507f625b4488858f1cee3a9aaa5c96907fa44544ad554992ce23f483085b32511472e8748965237625829bdd35126f625ba73bc5490a8e52164b68f5d26a25212753c91112ce17cc33f8f67251225bc4b085b310424dbc83089089c5b4d243f8929e9d4b152c9c35545823e2582aa1c9670be62444aa189092a8a410a9b7ce5123764dba757d18f255d4de61f09378aa6b54d44b151159f3a0404a9b954712c225748dd90e912c954de4b3854b0a8654daaa3c9672762463c4b0817122e554de4ae8f9d2a6e00ec4b055379f1607bc4b0537985da4de424c89670866110ca9b9547092e12644b391150916124421984431d5e508c4af4eaf92ce54dc176937912be45dc4b6927b022a394c728921711de23b44758eaf1d4a38d4a1e93289d4b0bb44af8eaf26f245dc93d896d022a3944729925312ce3a944ae8e2d0a963a9c9bc82ed12be45dc93d896d022a4a9c7288e5324a63dac752895d1cee472c92c4ea7a4ca4a9c4af8f6b12ce38c4713925920ee472c8c7895d0a864ec2716c96126f20bb48bb927b12da04549538e511ca6494c7b58e2d1d4e472c0b88f9caa8f257ca11917712da49ec92981132a355516090936eaa8720844b75541904224b44845329a516463c83b543d8a8650f44ad4eaf92c200ec752895ca10f1b4c8434ea592ce150c40891eca39746cc4b1896120ee463c0ff91cb12ca45249f4553b9d6e256c4ae80f50e2a384c70592651cee54ec0f38ea503d23abc9944ea58e2a384c70581e712f607a47529328aa7739c48d05329a652491401e82849cef3ac473b8f9c9c5b4de44b39423276245dc8c7927b235a394471591a0aa6f)) (q (ReplayFast.packedGroup 6 0x564e5c28179170d56464ae804721614efe9df8964ab1f1a4433c558d8f4a1e9c8804f279e4e3d82ac5c70910221f7aabbd57b1f8e1fc4abb5589a3ee280c9445587993a44fc64f5585a72a1adc94e5583993e32741619581a37a25a2abfcc9d1396327a9a0d34122f955ee3c1957aaafb3e7cabdc2cf12d555e64b391f72512463c501923eaaef0b3c4b550ef8e0243baabac9712412274495a528592c2051c94255738a92151c87055718b7620d4451556f81f6256a9aed35d12c555b64ae81f323c93f1646b8fc4aad7163c45b9100aad327f489b55679d2e3d7a8b9c965177a473c5e38bdc9fe7256c5718ff2a0c74bd49f8d4f527e1551e6c392f4aac31fc44b4542fa02a50ba71ac9630c8a5132714c7870f163d72896c78b0a424802a9dc96d12225332a9cc1511c1209cc0178f02a38f00bc92e4f738a863dcaa31c3ff28c5471606380c9238a40528dfcbe3237e2ef45e35095859e11ec8815205a40a268c8335291a6fe4a427b9c789101a47b2739c245059a4d92a5ec77f29793c0e7ad910f24b5516ea2d8f031ec146ce05792d6a9ff17ac84150d39afa35fc8a390d29f9b2f4ca738bd4aab7556c3ef51cb92d246dc4df9232aa9f0f7c1eb9040a21325a420091089e7f16444af52d780f649a2729c09b013a3d6aaa5c3cf12de3d7c44a954a9e130da44bd54bf92264452753d4f51ac14a1620a8fa8aa8b26fc9394fc98a92151c7ae4f3392d608cc875520da41626849064e77a6921fc49394e7592ce152473a4ea19d4220c44b74ea19d423d9c24b849912ce10cc221843f088e39dca9985430a92151c4ae8f5d1e66425a9acd06f2585425e382929d0dba1b849614f338a923d9c2a38f5d0a8625744ad9533278a3ccc87586bd0d6a1ae44b6955112d2044c08a95430802258c4af850d0f561e8c92985f30cfe45343f4915520ca0cac961807f1d2225947af86452a9539de73b895aaacb0cac4e283289cef39dc7508497093210cc2239565212e258c4b385f31ece257c33f859126b2485c4b5904f234649ca84bd5651cee3d9c8308499088611244b3896f2a9225948dd8960a78b4f1484b8968a8831c14a8350eb92d649c44cb9274a6b3259c2f985910cfe3d9c83092170a163d7438887e10f464d6494e5565892e39dc7508499086610fc224844711e255944898962aacb3d9c830896b222a25a48f691552aca44544b491ed22aa1bec875934924e2425c94e944112dd55967ae91a312ce49cc82792011f020cac290895f12ca4ec48c789611fb704948bd54418dc6510288ac96b222a08d47ed896c9cef12644b389630be639d44af511592d60db49384e759d923b1473a8966a20b4d243f04e719ce225b29bcc07f06553a8624c89671d4217cc4b14ea192b63a8424b937912d61dfc88287f11f8d4416882849912ce3a84224844326f2445473b895f276225ac3bf95651f9255140a18960aa8b49e4aa28f5f1ed6258c489867f12c24a248dd93ad12ca142c7da8517250a18843e48ea70c39559624c8449088610cc9bc8e7712d225ac3bf8f9b2aca050c4b05565a4f225bc410956512c53a9e2c48f60a20b125c24c89671d42112421f844308664de473b896912be4ec48c7896b0efe3a547cd890f220a0f7c93c8ea712c544164b391051d4e258aa9fce952a7d39de73b91151d424de44b58497093210fc22494bf1e124d243f8895f12b625ac4b6890f1ca2394c3bf89672762463c96b91051e7e3d7caa78fc91ce220844b74f0992d61dfc7e34f3f9ca2259c733896f24722084aa4510592d246bc4b78715104255243ef896522f62044718c07f12b9553e4b48f8500620f94a858e392a9d4b5e4b692d7119248bc410896e9cef126424b937912d63a8488a8e7711f61124221843311da38c4a5f896d11e625ac3bf9478a97f259caa189630a1639d44af4e319c62050c4b04e3192d61dfc7b3927912de28744b68e31080225a4a5f87f11eba44147e48f3f249a3a6c44b8f091cc6472a882c96b220a142c4b14e3192d649ec9258e951f92398c44b88951ebe3dac7b087cd250a14344b151cbaa963d7a784c96b1e124b4273bc95f26f225ac3bf84990886112473b956512c5413e827895aaacb259caae936f12c139de22184491cee49e40a189609cef25bc88a8ea1092e4de44b5877f0932259c21f84491cee23dc497892b276225948c7917b00fe25743468fc70fe61fb4852896d2a86258c2858e749cef25ac3bf89672aba258a73ac67f275a4a22aaec5f31226242288ad37912d64454aae4e71a53627cc91355498bfe24bc48451158d7a1dfc7648ecd26a24b4c4b7555d9d42125c9bc896b0932259c219955d222a20e44b75115a6f225ac3bf92d312dd55764b6877f1e6655443f087a32a8544264b4826722113a869bc896b0932259c21f84490a8615242a3896f205a3a844b155518d723f247cd89689d4325743bf89670be6244c484892f12ca3a848ee89609d4304944b05543822a257c4b1867f0be638ce4899216aaa700ec7af554b9ed63d828d7ce951d2e46ba9bccf670932259c24584910866110c224844726f2552caa983e707ca38cca9985490a8e256c7ae954312ce15247b385470a862574a998ea0aa8725a4aac836d2a8655444b455439c7e4d443828967253a410c4b185f32a86549c93c890925ae044c94d886312dd) (q (ReplayFast.packedGroup 6 0x5a962dd9242abe70d5caf9550186761f24a8056a3993a44d464f56a19ffe2f745f9569f993a577c64f569daa5e4d241a28fc6ad370b347ad56999cd63d7ab4bd47f2b15484e909921aa9a35344acb4f21a2220aac3a051d5a3aa3c82b4ad29f1c9249c27ffd6231ffd461eb119186a003588c8005305ac464c127d7d6231f5d3ec6b118fb0a307588c8c151c1ac464702b49d1110e8d484e5009212ad2352b47cb904912c55a3e4b58f5f208608bc9365501aa023d7ab46d04f240217e44b1568bad16539c3229376ad173d84a73864726ed5a261209282ad0f4d2438492c112b61dfcb42c36d12d55a0e418968191ae22b2b3fd1e908020fe2b3ed111008a52243a2506792ce07c4833567b816a010492d567992ce1264a655677a012415aab6c95d00fe55b2b3ac2d30f0625aab39d1111f5159c62cc896eacdf0d6c1658354acdb41847b395e6a09325c43bf9048acd725740239408acd325c43c4921aaccf20acada544397c246fc8e79442a0ff11ec83f8964a7c325740238f8a9d5f41a48638eaea2c325a4815916109b64f8287cd0f910824e9493d5665a9ce258aa65c9672996268c9fe5663970a17845c3541fa83e258ab30cc9d0ece327ab2fcbdf174e3ff2793cef11e4e48aaa39c40528e625a2b2ec7f10dea1fa29a1cd831b0a43fc6aa9342ac3f35f46bf88972c3d4a8695089e52455596e93d8f3f9e7e258ab2cc9630a1617e490b56578cfa1a044be56559d8e3b142a4955eaca73dc47b0565192ca07cc91f8e6122f5593e06380c924b959364b68f9b0802592e7349252ac9307cc8bd56479f0e4332b22c9670292430ab21c0732b3959063898fe8ac7f1bfc3f892c0ac7b17dc2fc8f5cac77257404f895a9e130dd478456398b32490ab1bc6ff297958d62f5948eac671c248324fe98a823fa2b18c7091f7958be4b895f5243558b69ae8467243d58ae87c896d116e257ab14c07f07060c92b13c95d070a010c92d80c71f6558964b289290c924ab2b11cc012bd22ffa97fd2ff16ea2df2b10ccb519660b4c3c1896aac3f35f4aa58d7eac3b235c4b7540da6a25032b0dc96d0b1e1b1490ad215143a4402b0cc5710aee3d8278cceff1e323d72b0bd35d085a487ab0ac35d2209584e1aa836306b225eab08c06d24ce3934936551992be19fca8c560f9ca63e8a94dc96d25362824917560d8bea258ab05c53b0a7e3d72b04c97d0c92246c9555607915a27ec4515605893a051c0ef560392d20d6c11a8f84ac033e5cad89278a18f259c8639068a43b24cc90e55ff925e17ac48894789e433c847b055fd92ca24bc2f593bb27d24abaa7fcf691d9a3e5ca18897129fe2592afdd52f20c21f7aafcd18f03e24a92afbccf719f2472466c933aa1171f0c84555f585a61dfc4b555f386be25eaaf8cd83231157be0b6817520853fa63c4880d0fbd4c0e9818fe917a62f545e58bbf13722ef2af6d5b108ce4ae298fc96d122244027f7c2d3059647b2a7ac96312224f3a7a6d1011e9a48c29d0c971241e281490954b792ce051ca5b4fb78156447ea979288a7374e6c4b6937f223e27d449092311f6e1b247b093a124e147fe4af8f6324b63d747c991fea757218c4b290a526fe219c9d55107a20e4a227c4cf8929e94c767c4931c9fff3ffc7f752ffa5fe2e4aa7ad4f5263d3f96a7a8d62a16742cc6798d0c9fdb3fb4a108fe5190d57ae7f68c82a9ef3fb464050b3a16653da7ebcd111fad56de05c95b6abd3257c3448962a9033f244b380ad20d207dca40542f8bea16d433f936aab0b1b54ac254fd9d9e20f488994fb29fa4a7270ece1d285d497e4ad80f51ca6497aaf3d1f11eb647a473954cda99a25b2a14d42912d942a679b86df215227dc94b55e58efe55727e2cfc512dd44569ae9114aaa31af4aa854bfa6ba52faa6bc1f729ad4dbe72b936ea95752ac4b254e38de6538aa09c1e5282648a2a0cc37f2831453e20090f912be16d48a753c98be625c42fa85e527914d8e9b18966abc717c42859356a7171df49c555e18be6258a9adc27326b542864188971103e20dc850896c9f4738247d155a99d9e56a28d7d1af12d14f563c593d4abbf1d7489a87672a01555e3c69556aa970f44aa555dd87420b341169162a40b48144b35281a50225aaa6fd4df12c1576e2f485070a2e48029f0d3e112d151461b59450a7634ec44b355d98bde160c2d79242a7474e8c4b453718efa4dc27c8d4ad1f2219b48334fd3a78a3f4aa5ad4b5170d4bbe97e92eeabaf463c3489044a68f4d1c4ad55d592ba01cc8f255af8bd256ba8dcd1b912c9574e38987111eb957464969212ab9f1024203897aab9b244c9084ea99d5225eaae5c5f3241d57264b884992411571e8869282ab8b160c90b55c38d8a25a2ae0cd0f1fad412e4b8883f209556fe9d28831241156f60a295bb808a496aadcc95b005e497aadbc0bb1eb556d62c39242a25f25940f88125225d56cead48f5cab630e941d38f5aaad3258cab49216a93b258c344858f2ad25272ab5d56b12d956be285912cab5b0e141aa55ab92ba07cc05b838523c956a67658ec70bce51f2ad3c0af01663d6aad2d2d5244954bea97895aab4725748f2899121ad4c6e98d931cab430d944bd559f98ea31f2ac1d5832b0e25eaacec95d23ca264c85c559b903e235c9b9559999ee565ea7b8d0b216556565c290f3170d) (ReplayFast.packedGroup 6 0x55344578969116622ec87a938b0fd21f7c9a487a324ba4b4c0178f5d1f2e402477093a8aee725740c389692ee638340209538aee746c44b4895d013e061c7cb900925063acc837897b2a3a0b0cbb7d6931f155dc616e83831d66584a9c5c2dd06c24d7a8dbc7092c3a46dc8c8937127161b7c4b68969236245fc22f84632ee146de384961d2a9a22bc4b491b1116e25b422f846312f646dc161976eaee30b0c4bd576f8dbe45faa41d229290655a2ba2cee121c1488e34392229eeb3dd4a0e53fb92ba027c4b1817f12ca587479f858f249e25b493d93fb086e03e41bd8f8b1c8a0104aa59744a73f10549cf84e320661d9c81591b0a73f3d849cf86d923625db63ae917eaed7061c7b4938b1f2e54e44b4576985c240247b1953928fa4e2c4b452eb85ba5c84b09834106ee4bac4bd51b79eba51fc27293a7236e3e62bb3c5e70bd23d72bb2c96906c24972a47c967280225bca47896f12b60fa44b189132c6a2594a658960ab971b0c42c540192de25c441894012b96258aa00c96f12e220c44b18913280252b4907540192b60fa44b7896312e2244ca00896529962582bb1d20d12b9572e4b889132b955d8606080bf24b95c9e8899726aebf25c416a96b0a2eb258c4909174aebb2f4cb748bd4aeb73b1cb9457598e1222bababc9670b6a17cc94452f99ad2357c9a18d7125f15d5679f9228ac9359244b256c599b25b12ba9c6d528bd5d4616e8361275d553637b954ca5f3362497c5719a4a6493c9ae9718ae9f463c91c500f85ba403aba6c9670b6a4a22ba4d74912c54dce40f9372ae9754747c551b7a5aa46daba4c9210b1e55a2ba3d4ad02fe4a22979c9f725e55d167cb8f7f25055d0e38488110fcd5d060ac920aabe34c8475395f0ae7f4624a51573dadd23d7ab9dd4491ebe5ce6676833b19dd3f5645a86f7115d4bce76a8ed92dad57c66ba8d5d1b0e35c4af894a2a2b73b4c76b96d6a99b25b47698ed70b1a533279ccf3922fd50663b39418adaf25bc9bf929721a21b642cb8f60abe725a4af996d69e1b3db47b04f3d9e7a3c347b054018bd624bc908548fa95a05fc4b189651226523ab96d72d1ec151b6239946cae3b438cb8e5183a3064b6aa59c88d112625f2b94c96f2e523d72975c463251d3eb6419938aa2ff1d1c4f3874aa843333c670517d8eba3d82b11c1eb20d13a7e4b495f312f648dc74f8354ac434d04b1090bf19853dfe837896f213e27dc7bf54458c8e1914a03875b1ec14be68c492fb25f2422485394449d5340248b1534392de35a46b893429d474be485351b7a4ba46dc7518ea8a56b25c422f847325695b9e22f846312f53fce9ae892124f55836b068ff2ac435884b0696e72c4645f4a10917f1f5a4bac68350eda1da52caa63d6e72c1a531a9f5d0ed27d54bb6b73960d2c42588c97651d3ac425b9cb06962323a63eb4a00915b284245fc9798fd4a3035884b73960d2c46460296dd62125b54b7eb0696e725bd4c46b109310a16b588485a52e5ac425834b73962325c9460eb0696e723054b76b0696e725b94ba6b1096e72c1a588c9744f83ac1a3e0a970d60d2dce4b82a7cd60d2dce53e27f1d60d2dce3f8a7f3d60d1fcd4376b7390dca5b35b9cb0692d89fbb5b9c7ee54a1adce52845d28bbaa67f5884b73960d2c464cfa844d0ed2111429e87690a6ae6f588465e5735adce2e8ab99d6e717415cc6b108cbeae5f3e34457572d8db24e744f38746ae5715442a98740ae5343842cc9292ae4f2054b92c4e50e815c8e7d0965aae4325c422f847125615c7e3729296ae3b00d492d571b92e24ac44da9208a7d319149f4565ba5564af49ae965aae333cfc90b57179e7e44da8e0c12124f14fee92793fb1d6b49ec75a924e9d6725b44b8845f25623acc9294fb1adce5884b068fb125b65bbc8e054a3a1da4beca515715859e58bab89d04312d55c464888962ae1f57bc8d0570d90221c243f153dd89be4f727fbcff71ffd5c2e408965cae13044c7af570790221c247cf570592e22444ae5523592d23d7c802822324695c0e45b88aaae0359d43bf926cadff399c9bb56fdacba25a2b7dce9b1cde3d7ab7cc6912def17949c84e37a03259fa726ce4d1c6e559ab7ac38723bd5bce3c693c6ade352f44b455cd92e21dfcae656efaafe3222876d0ed12de373449c8dcea1db43b44b251bf979a46fab76c9711062487aaf7d3832bde3e72b75c46712e24d749ba8a2124213c8e7948f22add3192c0d48964adcf2e5ca568b98a9d325945df8bcb29d15b964b8846705aa4822b71c97105ba11ecb5556e192e2125c16a90aaad5725c4b5592b2adbf3a9c6ba56dd8e0a1c2c7ae56db92e20e7cb6cc97108f64b32b6bd2d524b9471e1b691c6ad8f0db4b6356d592da08d47cd56d3a5c65b467fd9186a21325a47af803122115b3e4b682352d9d4ce603e82d126715b3e2339252ad9b3d6c887900925955b2e7318e6f26ed5b2611a9236ad8f00c415156c5a6764d02b61d043059e0bf2b60cbd3034a2f52b5fc967093a532ab5ec1f112cd3faeb06895d15ea52347f556bb9eba38a494e56b988f64772b5bcff32c1b2b34a978aceacbf2ecc5e3965ea95b52b4b068966ad6b1fc47c792c0ac9301fcb2456b3a9ee3252b58c467073e42ac4da92b0ad5f570483156ad8dfa1c0c7ae56ab93b244aab54c5ef0be23d72b53c5230f6d))))) (q (q (q (ReplayFast.packedGroup 6 0x42f41e883cf22cd5f0e7b89618af8348344ae55f3abe6257279cc96f0db23ce494b576d8db25db2bdfcbd3228a2f52bdecbd317aa5cf60d2973caf7725c416e96e31fbf4da40c28fdea9cb25c40bf849b2d55483603f81ff24193b5676d8ed51db25392a27d44f2b2d5ee65e98bd50352069480250edab823a9c87657b79fca35d2bdac37f04ca5c1aadac5e72b69494692789d924a145f664e8c9f2cc245f2a96cd751fae3a9aaa5c8972a9555feb9b957f2a595ece64897a6ae975d2c4ae57b18fe21bfc3f04f399e823ce2bd7cbf720015836b0692f0af5b2e3cb9957ab8566547abd4c50b2f315e9e6539736af4b25c448985f9241d5e8e0ff8fc2af433dbcb0c579f8a2e4b4292ec7f11f923f1a7dccfb926fd4416bb2910524b95e767208e4f2ac95e6e8aa834b0fd15e662f4949eaf2f0acc92a57958dee5002bc9c12523b95e46bb88d7eaf1f43745d9578da24e0c947e7d06f1f9d5e2e87c88a6a5b743747fe550199da33bca249500a14f165c44b90d0a3c3478485356d3ada64b6a7fdcffb230e4b8cb4f92daaa031f34a805789a146242275acea71b763ad2bc3cd5d19c25662bc2cbf31ffd5e0e03f96509d6b35d46c392f52945596e4b8963d20915e0603f91eaaedf091494154a5903e5292970d2e1230d3a36058807b24154fbe9908ea727de4faabb8c3cf07a23d7aa00c81f11ae5292a47cfc92c614d168c493451b0546be4af896f12c246bcbbd87f10e12523c209840f2802256c1f183d907d60fa4b0e85b52efa5de49b99573106a5dccbb5915510222574050977103de03dca708f8b1f0244449d38f5d1f6a258abbfc54310225daa8d7c95f07d20fac4ad940112d246bc4ae975112c25dfc4b283d923621054384948f12de5874746961d291e25bc4b084150e124dcc4b685b507d20fac4ad940112d246bc4ae97512efe2594209840f07c60f648aa8805101e258c2f2867f2b525dbcbc095731f9222bc96988b3117642a4a0392bd2cb63cfc2c4850d24f6493c75a84632a965474b84578192ba258c2f2867f2ede1c249b9896d0b6a46c44b487e127225d349a4918f24ba391496a911d26ba118c22f91db2a3a577cad190b11f0244447da8f990e8e1b7ca3e4e8d8fd23e7c2a385492ae6258c2f2867f28fa5d4c36f92d30e961e8c3d0876723a956d62cc95b4ae1301d4ad1576faa5e027cba651afaefe2594a47854312be5be44b1577f92be256c4b08969291e1c244b79401081e104c4b1977f2a0e25749ad81ff07b20fac8d883e307da58742da867f26e625b48d7867f0b6a25740ff807f08f610543848413081e0f8c1ec83eb07da58748aa8809241a0564bb78e452a5e027cba3974d0bca45ea8d7c7e91f3e4d24a9791af06f65c24ab9906f0dbe3f247b395d92b5240247c38e8d2d715c267908f8b01ee5b9c079911ca35f25740ff807f23621054209840f241a39140ac8f210dca5dba746d283030a3d6abb7c95d03fe01fc906803b222225b44b4935b08f646c4bb7906f1d1a1d1c7af82c32c9a118c22f897b2a3a0674ad1819b2a5e5d1abb7c96d08f60c9419390092ede46bcb849360aeff25a41f183eb07da0fa4b0e836105ba257c9d793c90b6a19fc9b9895d1f6e25b42a19495285e5d34883946d28394d6e020809d26b5582eb058f5d09ca3e62bbec8312ef15dee41994e2aef316d4aa6577783de3ecabbac96f0b2e225c94c53a98b124af2bb7c4372012395493d4ea99d523d6aa41c9132c695c1e16e836101560d52af9c07f2419522e4ae91551012479480a8e4d29153ace8888f8aa9173a341935773913e55cc3f0539f9f921f82847c8090e121fa2a29c67f12c55dae3f886ff0fd54bae48f891b12f93fce7ae95e38a3e578aaaec831125a5572a47d48f12bd5da697192daa7f71ae4752548fa91e259ca00896f12b60f8c1ec83eb07da0fa4b0e93fb26ba25842078413082a1c24bb489651fe60fa4bb489650826103c9ae896707c60f641f5815b03ee07ac4ae9575036206fc4b189212b5225b4975969710665daa7f9d205295a061c4b1891f1242246c7f989e924a63cfc7349453236e4f448228fcb2bd2078c08c91cd257a423c323939f12ba5dccbb887f10fd2522c87a8f97201222349418eb304820f4a9cfc811273d46de055809f2a5e562c4ae576992ce05fca6553fba91e259ca00896f12b60f8c1ec83eb07da0fa4b0e8961081e104c20a870927f6258420a87090826103ca478967280225bc4ad83d907d658748c781f102b607dc0f5896512ba2044bb4896112ce07dc4ae81f112ca25bc0f584150e12104c207948f2802256c1f183d907d60fa4a56957512c656a42f491b721c2228440f883309ca15044b69697274e3e6422f95f2aed3258ca2a939f1c6a4eec28589392ed221acb9290e0aed356a44ad83e307b20fac1f491b72aea4ac40c39768a7f74814a56818702fe25944b194552b524fec4b3920502fe2594a568811273e504482280ab2a5e5c1a9fdc95d013e4f4482295e903c650449fd889d1142207c41997712ee61fc481587e10fd2520ca458f3f1f2e402475a92832a3a41bcbb753fb92ba52b4a00817f12ca51544b1841312de256c1f183d907d64feca299569229a142c32493a90b724644a7f80412ed54ea6a0089630a1605fc4b2896f2b52061c384895b07c60f641f583e92c3a) (ReplayFast.packedGroup 6 0x404cabc81232f3a3d7ac3dd0ef1f3e5ad42ae93a6b1032044b6e8f9eb0ff258c9e2987f274a0e7c4b689210b1e22dc880587fb0fe258c9e29881082a61fc4b193c512de61ecb1b94ad0be64f24aba8e8105c60ec4c2a83f8ac6f150c2da867f30fa27041d889692f6258dcba6936b0f065722c40d88112de60d40a5814330ae40249e4585792ba0e2402385b50cfe3a348c7985700f65d8c4ad585782964f1420a985530ae39f4ad25835a78a10541fc9473138225a43f8895b306a61644b295a92ee556964b487f130f13a360a39218b103258cc3d896eb0ff258c9e2987f274a0e7c4b689210b1e22dc880587f86fe0b744b193c5082a16d4c3f841512c619fc16e93c90a8661f41bf93c512de61ec1fd895b2cc24dac7db91b5220e07840d9946f30be584ac3fc95d008e61fc4b7988105ba4f2433f81472e9a050c0a3895d008e16d41bf87d52432256c8c797511d1a5692c40d3d307f251cc1ff89c10762256cc2c9819014225941ac95a92326520cb9092b108ee5ddac3fc96330f625bac3ec3f9028e5d32c3dc96d116e24842c79214ab5f151cad7586f901a150cb308f9f0bde574aae2c5ef2b893fce8068ff2aee7464cbd8977330dd61560a59854b0f325a415886f50eae5052c3bce631cda5552a0ad41512d161d67c38fa8b0e719fc4b1527d8cfe4862c28c95d2a3a25ec0f7959cab4b25a402393c5082a0e14ad28e7d30d62794c2855a592d23d6c37f88bd02965694b3d585192d21054c28908d142649f2c38cb6528b161be2a485471f923e3cae9929cb0b3257402381ff30b161aec358968b0db1a2c90c52a3a5464ab45018964b0d70ac437a875724fd61a64b6858b110e48c2c33c4e5274d6196a5d8f5cb0c71c24acd586188ee25ea8c9c96914321e047c790ef23253ee644088831f71617e23b96f4b0bb19fcb549288a8b34bbca2c9732acef11ecb3b57f392ba397cbf9585b8fe243bcbcd4e939d163a4c158564392ba03ccb21541b8b2a506ac2cc95d071257cac2bc22b2cfe61560a18f5ab0a70dfc1aa5851808e0e143ab82b0b09f17cc33f9660ae5f1bdc45a881f2e5d602e5d38bb13016258ac26c83929c5612e9088a21241d57564ae80f32ba9516e4ae80a112ba07fc03f83832a61598694489ed2431447e0e8911ea6173224987930b193a327cb308c950eba53dca2d984997ba4002c23d3a51145611694b89f7213d4b8ea7b92e2b05f3e34c1752f392de207c979538da71a2592c21c9710bfe24bcb764feb92b62b8c7f5584199565cc2c1fccc3267560f6b6891cf12c558869729620b07746f463a578baf16228ac1cc4990efe25c2ae1d5c3244960de13b976eb06b25a437a873724fd60ce64491bd2ed143e672a90f8a88b1d64a22583184de5d428b9cbb122e53fe67fc9002b05f1bfc45357e38a865f8ac16c47b20121172c15d111278560a68169548b04f0a041a88f972c096026a6e9808b04b52b42f992b2a7d74c74670932127d5608ea7392a8b043400498250db8a86436ac0fd02b273a138c819581d99ee3f5aadbc9672b6e430ac0dd15526f1606605095acb02f57ac64a581599f23f5a967c185259d604e80492d6b0234434754580f921e60029bcc47b26f15e4e4b2847b03065e4ac06c5e527d24af2c05d2e72f913b562f293e90c393fc64b7892d2e3d3e567ca8ff0a5e725bc9798ed4b01343747fe96d2b00f45ccbc256199616586458458058a1a146c94358039fce4bc2971cc952a5b32acb9a53eba7d633dca968d86ae6f5e9cb9b966125c63f34b684fed98e63fb2c00c8212a915ffe404965caffb4dc47e457fb99ce33eabfcc07f2b453fb68c291bd2f4d580679f9250a77324d49dc5627815209f4b13561192b658444b54e0f9c26383cb00560f9c1e3844b0755859d923b34ac255399c1a382ca9c5305a60a3fb27d7cfaf1fd94c1e9829306a6233ebc9834ff9a1123fe27cad0891f295cc6b989310afef5cc46695735ae62334297fd2ff2e6940065fc9000ae672e44b9957f592de24e423f8964a9172044a4556cda8625b32bf4d7e912e14e2e24d938aabdb57b44b854ff9d9253fa9b5d4ad26d53a36746895caefb235cbbe56b9ad7225928e3d1c712d15ac6b588970a9fb3b34a7e4e1d9c363872a7dcecd1d9e53ea854d0a912dd4dbeaf481e6af531e04bd455b5904a56d2a88c6f92a21396672c936ea30f17ec412859921953f2e79f8fcaadf7393cb7d4f199dca3c62beed7dd230d503e1e483cb20295ab687096aca4a349444b654c18fe25302bbbc95d2a3a5ddc4bd54e192ba5474a7057c396162c24be1940ea96752cc6bf5465926e1664a3257f3a02a3ecabf8d7911b0d5d064b2895d03fe01fcba096b8a9f353e48c357ef92ca11ec91f5791af2235f2bf6c70911455fae2f286789fff45ec72092389fef2f747fb57c9af92597a96fd2df1ffd5fa623390072e355f9e40493ecae4f1b94b9357e588ce55d2bf1c80d2ed55ab6b5693fb1eb95f86ad8971aafbf437497357dd974e53e2bedc7f10dfe1fa2becc80d28fe1f92bebc81f12d95f5622f951cae6f32a4b9b57d3a31e4862bdac49b2f695f462a395d2af935f245ee57a196162c24bd0940eaf9f1fb440287e8af9b4e3c9dd8f60ac1358244b157cb92e20b74b5557a3af462572be4d1cf177d5f1e45a97c5903e22aa8b3cd7d1afe)) (q (ReplayFast.packedGroup 6 0x50c0a3814b1f6e52b41cf854312c619fc2f291f7231e404c0a38fb72242258c2f88ea9312e3edc4b1839f092e4f22754c67f30dd404e8098ea8aed7258c2f2985912c960962f28965092211e4c12587d8286052c8049121028e3edcc4b987d26f6258c2f2985912c94dee1cf854323ee258c2f785f130f6125c9e4587d8cfe258a7dbc95b1f6e25744b1867f30fa54bc04f974cb0fb16d4c3e937b12c619fc7db976b312e0e7cb1b8415235a61f49bd89630cfe624c7db895d008e22f4be98fb707122572be9d5b52fa6037cc469478a35b25a420091b107f20acc15c8499085e39d494492192c9a151c8c78f5f235a590c7b4896528fa25bac46cf811f6a1fc402384152aee0c4c15882b3311a1ae47e491ff1ece4022c3ed37b0296050c8045851878a0f24a8e537b92c619fcc4b839f082a4dec4b484010b6a6144a97911f30f961469bd89692c6e625c20091b105720acc20a839f0b6a62444b1867f1f6e2574023976b30a24dec4b49637312e10048d8839f0b6a62444b1867f1f6e5dac746918f1d260ad415c82b308022574023839f082a0e3c153928330aa6274b2696e702d6627c923585187f2124424c848b2432463cc28927f235a405494182a72fa5614615a895d008e117cb7398512a3a38f4802966702d656949284e3d9c7a540c8cc51ad92ba4d6c023841524fe3e6cc4e91ad1eb5627e7318e5d24a162764ae90151ebe01c4ace537b92c619fcc498fb712ba4deca97809f1cea62729bdc9630cfe624c7db895d008e5dacc4b9637082a4decc4f937b12c619fc7db9897073e58dc8908e92b13f16d4ada97d3313e03dc07c80df2ffe51e412182b11d2e0af419684772dcd627e4ae8047073e1054ada97d301ee03e406f927f202a449412182b11d2e3a64196925308e211dca31547992ba011c20a97f2afff1dd4bff527facce493473295a59cba05a2749c95d008e5dbc749537b9f6e0e244ae564bac9649eac4ed2890b5e3e3cc4e51258eea5ffab33ce6d1cc605a2883d02d2c71624e7db895d008e16d41c280a112c619fcbe998931f6e2574c4b85b5070a258c33f839f008e58dcc1b8e92b12756d406f82dd312e0e7c24b841507f210044b493d312ba03dc050838530be584c4b7977d2e4156d6a0495b49dab162476a4fb78a863edc24c89630cfe5d329b5c83b24853ede7db8543312e0e7c20a85b512c619fcbf5987d26d62594200896931265ec27dbc543312e0e7c20a84970b6a0b744b1867f236a5fac7db966126d619e49e98965220e463ca3681e130be0dfcb0957d392ba011cac897d31f655dae2da976ab13b1fc47e3576bb12e58dc20a89630cfe5dac24c92192cc24a244ae895b008e6274c3a9667082a258c33f976b093259844ae804724326274c3a84972512151c73a912526f5599e4b484012362599c1598fc91ed256929bdc54721963e3c9bd8fc8b13b5dac24c89630cfe4a242a38e75313a4e544b7589daed60f7c4b1867f093259844ad9897073e58dcc4e896923620acc0a1814b09324024bb795a4b13b258c33f89210b1e1b1446288591de26272bb5c95b12c6163c20a9897073e22dc33f922912425dac93f8963028e46d473a8547224a22dc4b1858f0cfe3bc449093cf1e4a3d84361947910b149fe1fc840112d21b143f884d90dfe49fcc4f8ef11e823c9c2868ed530b22592c4fc859224a142c8ba589da79e51e69bf896eaed7258c490867f312e0e7c20a85432fd661f4a17867912ca10041d9868d12de25a4c499575103e1b1499a976b28f14dee3f890ef26f61cfc3f45875a31e61d2c4dc09d24b562664628968b12f25bcc31896cafd71a44bf558958a865be29dbd3b7213160de16d9836b01f1dfcc0758938efe4b12c48c3fd056e46c2738c7a70f4a39c2c47c1231ebd6236023838930d5622e2859174a7cf07ac9f355618e2a099cab087e8a7b34f644b458899242586ac43d41d03bd3c964b1858924563c9495e58858b126032c41c5992bb15dcea629117246d615e793922eb06b25c42f99048ac3725b4462961aa6e7574c9b957fda2264dcac3fd4ad241d5bd623e96f4ac6f58dc4b8896f0efe258c7a3c9710be6244cc25576b92d222f44b487f12ed61bfc403927f115e3d1c851566b828e12741fc562582de3d7aa5ec96d1cfb22dc4139100ab6b5f4c90556378b6a58dc38a826704f656d41cf896312d2256c3f8867f1cfa61642a194bd295a17cc2f785f1258261ec962849923ed52f613d8543073e099c4b487f10e2a4b04b3094bd0f0660e4a954e7d92c619fcb1b8e7f04f6099c4b4895b12ca179420a87151cfa257402383891d264f143f89415266a589404f966b1f0225bc8ae873b271a19ac7cf562592ba0e244b285e50cfe48648c7868b0d265d8c7d48f811f0e25bcb1290729c1f044c08f8e0e9d2725747469855231e01ecbb14e7d8bca150c3488678ab6b25a44b1896d12422314b0d896eac6f16d420a963712ba011c1c495b51cfa3a4cc3f849912c656942f2896530b2256aad2c95d0712011c33f84152432447c4ad918f2ec601ecc2a97f29cfb4f1473e822b2b4956d64b685b52c6e258cada85e512ca61644ad55b5ac6e2574023987f0932258c33f9289223e5e8c4b2896f2b6a5ff2b1bc5b50a8661fc24c849712c619fcb3085ef0be26202abcc8b3115d404e4b2847b00fa) (ReplayFast.packedGroup 6 0x199c334895d281a24247c3862b22f601fc4b2558d92ce257c7e387ed0f5256347388f49317224247a98f4b2cae485aaa5cf2712c562fe4b4964d1c7e01b4b614f079226258a88dc22d22364402c5bd8b71e0e08b44b6891112c54506403897c9e0f2584c5b88f11ed262cc4af8447086610fc224849912ce125c245849113b63c1cc5b88f11ed2257c2238433087e112424c89672a5e150c2a38fc912b625749d692431f0e450492198b3088e10fc2248497317d450694f904f28464864953861f23b93c1e9d88fc7269249c494f9695209e508c94493ad24025c467c0904f231e23c44759711254e25b43108f0712ca4efc8a081a112de4344aa5971907f63e72c5bc95f0932259cc5b867f12c562de4b0895f22023da4c598447086610fc224849912ce256cc5b89093176150c2a38fc912ba4eb492192191f0e18ac8ee58bb92ce43c494485b33176468c94f58bf86da25a49a4951320f64554b38927eb17b0c1cad158bba09e485ac5cc5f312c562de2f98962a2034f14116822922026266c4c896cb16b08b493d58b392c212644b3895f0f1a1e3c9d688ef11fa23e421f844912c639d433f984f20c248644ae85832bb245347c3861f23b94dd63bf896b04664dd2c58c95d1ca63d6c0208f8aaa3f25a415988111f3e1f8c4b593492a3d3d061eb9554b14f111c21f849912ce629c7a090971f9162be8888740b15b15242a398a4b1571a5481e58a9aa2e16ec2de9060b14f599c2238433087e112424b97ff1e823d6c1958ea122aa01b43f18f9f269249cac52d02d1eba41849694e8b9d164b0ac51c07322f5628683095fea80701c4a01535192224d44484566780ea01ecb334f278be619fc8bb560f80f6583a934c07b24d13d0622497ff066a599abffc07b2c1d5696b4a911caccf3a847ad554192221e24aa04e3d8d2640f293fc95d12ca01fc0ff937b2a615bc638a826d2de13c8e9e78f231ec13876b748e1ca48f4174c4fca1f114962764b486f522c13eae7c984d92a6d6096c1287691f55458e1d49162ab7753c4add554592d6551493a5443976253a45e694429d27386c70a807520860caa746c8090e121b943a05703a2425c0a8ffc16f12c151f6af494ad036e4a22a3ccf5d28fe4e9ac46c14727e6257a95bc33500ea03cc95b57d3846a0bf2908c49924215f26889960aa5b35adc97e8b7d2f5a2ecc96c97c912c5528e6c392f52945624e1ae9818a35b17c49004fb992ba4dfc7dc84e323f15c264ae80f32e113aa65df94f8a96752cc6be501380823d6a968c95d15ea52347c14f059e0a4b42c19cc7330654e4e36f9392b0fb25c4830920eac4b258c2859748a8bb2e145c3896128ba5892b56cf810ab6482abcece6f1cc648f29bdc96502464772930c9710bfe4982b5ace5d1cca5552882c96906b6548a8fec07f224d44a64b88789225155861cf897112de0fc44ad95372ac25df44af566992e224b4b345375abea0cc48755355a08643aaab0c39f12e2256c1f983a307420fbc4b3910f2ac2625c4b0556192c20e8c1d0895b12ce0e7c4b8956106ba0fc4a9b86ff26aa25bc1f993a526ea256c4b3839f12e20fc4a9b86ff12de4e947b291fd0f1a257c45e919111ae22ba9bad1e91e06257ca4488bd0fc61fa446b8f010f1a4644457556192be256cab0896112de235c9ba51fd92e2486c497933912c94dd61cf897107e254dc37f88bd07de0fcc1d183a112ce443cc4b896f274a22bc2d885b920c2486c9ba91fd07460e8488783f12a6e25bc1f982d123d23c0cadd9111291201048358fef12ba1b7ca3f51fd924e24bc4958965267247a478195bb28ee4444a4480412cfa258c835895d0ea63dec82487510dbe25f4a48919128fe3dbc815856d0a2a47f2c4bd4ad20ce4d3c4b2586f865645543a0556192b6257c1cf897107e254dcbbe896eaa6f54dc4b4562f85aa58bac3dcfc70fd24f8e3828fc89f6f3edc133896912c64f8c9d29835073e62244b753e392c625bc9f18fb704ce258c13d896912b61c543f8987b258261644b287e10cfe55842f2986f0d721ceca0a53e392e21dfc7a34f55922660a2bf5c5c50b864892c44d88912d961ee7db827b04ce25a44b1895b0cfe09e413f87830efe1df43c093ad30f63edc13d87810efa4eb43bf878304ce25a44b1933512b619fc13c827f0e2a10542f2986f236a3e7cac497eb0cf2455424c8f972b922574c2c918f1eaa4acc9ae8047013e5d8c0ef97f528aa5fccc3a8f8128223dc49568f611f564f8ac3dc96530b24da42a1849923ee6174763987ab0df150cc37854312ba011c2a3952f275a3f24ada8f67312d61be1c4895cb04b501c3b58faaac6f150cbf555c392d22314ae1589780f647c27dbcfb712e2258c4b7877f1e8d5dae37a94c09f6f256c7db976b12c61794c2c8964aed75dac7db94ad312e0e7cb1b8415304a1e0c2a182dd12c619fc2f285ef0be22594c378969312210042da91b107f2574c15a82b90566124424c848b087a44148fb802f231e4024899c125226561be3f890ef258160967db94ad312e0e7cb1b89630cfe17942f785f1304a25942a193c9092e1264245986f21de5ad42d9937ab0df25a4c4884010b6a46c4c3791f7056a0ae4159918f08f644cc091900500ee5e7491f500da01a5ab2bb5c143029640247db976b30fa25a4b1b9897080246c415982b92242))) (q (q (ReplayFast.packedGroup 6 0x12644b3843312be62dc4ad9873202625b488083fb07ae0f7cb07952f3166258c2f98e8f12c2111c245849113b64e1c24b8433088e257cc59910107ae258c24c89670be6256cc4c8f0712d21bd4a3983df2c1e151ca978e8f089261cc809896d12c208b4af993c50932259c4af899120f662b44b755f3abe600ec0208f31275a3f249158f6724863d6c7c3940323fe5552af9c3d707be54bc21989613166111c24584912fe64104a8295ef24e54e1e92690eb253e3adc1b395052eee00ecaf790431cc655528ffd1ff1ebd3cc6c598f3129f541ee4b385af248661d490c5101886612644b3895f316e61cc80989db24f64f14b0791011e0e25a4223843320f639dcb0787d10fe24d2424c89670892257cc5b9873202625b44ed927b0466492ca9789630be6258421f85af248648647c3918f270e00ecb7d9241310625ba9c3d4df1cda4e1ca898f5ea20362b44b756399cda405283dc49912ce1124219895f316e256cc39901313b649ec9e284972c1e151ca9798b31e0e25a44b185f31d1e2584223843f0dea41ecbcd87e9282a1cd493f929d275a3f24b1c896eac1f258c24c895f12ce17ccc3985b52511629ec59849723da45544af84991d1e111c2198e771422257c4b094d73166111c21f84490916124424b8fbf1d26629cbff95ef1d420104a6f98b11cc640528d1d1a3253d3d063f88fc69cdf39bc7358e611e82492ac5ac96d07be62d4c2a540da78a5544875501392b612644b39013256e258c2f996e912224532809cea10932259c4af90130b5e3c1c4b488c512c2256cc5984470866112424b940d12c62444b0791011d1e57cc0ff8965300225baaf9d563122257cc7e486bb2aae2164431896eabe724448f691552be62594c00896e9d1f259c2a191ed0ac24ec2880c5af0b6601047ad8f6922023f2492e91a3253d3cc67b480411e6150362f98962a02712644b390130be6258a809c4992432259c9448f0712d262cc21f844912be231491484d92026151c7e4940d1d1e3e1c4b0862d23b93a3eb388964a02725bc37d9392a4bf585494f50e3a1c600d41ef83dd31353c1e4af843f089212644b38f0711d623dc761925f20262584ba7c96500fe4efa761d04f2846485a92fc44912b63c1cb0788f711d60db44af8447086612644b3849113b6258c33f914d2dd2192c7508965203206940d581a124be596476182fd2e9e3da494193ad1d1e5564944574f92b60db47298f5b2e9e3934adc4ec392b608a41178e531ebe4054761574fa032256c1b68e531eb656e401780f9202a445c11782a2a02724bc4b74f07886662dcb6a98b30932259c4b195638be6558a92fc95b06da4a7c114925eaab355647af58b792b612644af84490866111cc5b8f0720265d3c8748963265a62647af90151d42394c7e5932b03d2122cbff89611eb6615402090e324ca540c9b75899b1320cc4875525fa59e49cc94f8f5b1d2a3d7c871925eae9f125c24c8433088e257cc598f0720265d3c98f8e4f1c82392c72392732a8a25a49a489611f8e54bcad186ff2a094c7e4ad806d256d56369a48fc6a65b3c1c99695130932259cac6895b2a5e0f5c1f283e7202643a44b1895f1e0e62dc2238433087e11244ed8ea11d164c7c7af971d2ffe3d6aa89c95b00da62cc22384332a260cd4939531f8be662648758e9b24a655044b75899a78a08bc1199899263d3a2ebff8e8aa65b56344ad952f07ca0f9c224843f0866111cc5b8f07202643a48aa88091d265ffc7508e8b9eb65c748218f5f1d1643aaac6c3e7202643a44af849912ce258c2f98f07316e62cc2238433087e125c24584912762463c4b0841512de3f1c9a4958d22aa20247498ea11f96047408c932d1fb25e3403f966712ca3e9c020954920ee2444af7896d25864ecc7e7558d892e62cc24c896712c6257c33f89611f8e4d244b790f120263c1cc5b8447086647b4aad89691eca256c9ad8f5b1d425a5403682352a4e49cc4b698012b195d3e4b389630cfe17cc2a1974ca027257c24c896712c619fc4ae85430be65d32874c95f0932259c4b1867f0be610fc2248e5d1cce43a421f89db1cba39a424c895f12c6112473389670be625844b78e1b1d42399433f8e75316e62cc21992412a92620c488901307be0f5cb5a5013a4a64f14809896130aa5ffc4ad5013b14a62b47b29012a1d325742a193b121d25d3a809d013265141964b682352c99563621f84491d42394472792409e0f12644b38f070be6258a783d8b712b63c1cac68e330932259cc598497288225743828ecf12be1ea43d6987b20ca4a7439a98a7282a4d6c4b0511ba09e38ce7198962ab1b12644b3942312bd3cc624c89673166125ca20895d0e0a3b3c79886dd314d3c1e4af84991e0e4ec4c598967092e5634944867f12c556363328fc70f521e9c90b4f0792be10fc224849912ce150c2a38fc912ba4eb49218f8712c619fcaf292190c56463c4b2807f22f562de4af849912ce3da4c5b8f070932259c2f989629e0f4ec42a393ad243219fc4b158b7a31e62dc7b498b3087e112424c8967092e3c1cac689db092e12644b38433316662dc4af911b2de212644b38449087e62ccc5b8f07231e3da42a18fc90cce19a44ae924312123e1c315896500fe45eab78d6f11f8e4d243f889690802256ca9180310f52552cc5f558d92da56342a485430a8e) (ReplayFast.packedGroup 6 0x54bc2a1854724f2258c24c89671d42257c4ad91a30be619fc88d8f3f316e23b48a696e9256d446e24c89670a8e1524c59844913b646ec4b2896f205a60a4307911aa4f3258c2f9867f24f23cfcc5b88ed242d49e624c89670be63a840a198b30892276c8dd927912ca25bc7c38e59205a60a488d95e50c164ab47c095a322aa544ab07d1ed22aa202474951a380da256aa06d8b30932259c24b940d1e82468c2a38549205a25baa06c95b092e1264248848b0866111cc59940d2c1e23b447d90b712da259c4af8ec31d1e1bd4c2d840f12de20e441d925f1f923d6c72994d72c2a010493983332e95616e24b86f513b612644b38433088e257cc59985b281a583c47d8e8f11da3b0c85b98b512da16d447d98b312be111c219849912ce49d494f93b3045a39bc8c79873243149d6b0a85490a8e40b44b758b592da0f7c1fa9855316a4d941169275253e494c73493a52a7d39a673490152d3a62f285bc82112dd50364af940d0b1e258aa06d40d1e7e616cc59895f088e10cc21f849912ce125c4ed896d216e5b54c5a88fb1e2e3a3cbcd8f171e7e62d44b689672846256c03689631cea3cdc9cf8f69045a3f247ae90eb249a49ecb468e9b07ae3e04c3b95532ec55e6ebcd896d24be259abcdcf5b00822024749895b30e6394c79b979b1f1608cc80a8fbf07ae492c73194df2c723eca7dfc96730e63cdc737539fb16a25b47ad8e5300823ecc061925b07ba0f9493d82331cdd3cde78b8967231e535c90c87d10fb23f2479b97eaa81b62cc24c8967092e47b42a48547281a42dc816896ea81b257c2c78962b0b762cc4af849722aa616cb2e896b281a20fcc2d540da236161485b585b8932259c24b98b322aa47b47e4985b107225bac2dc4970932259cc59915523da151cc2d896b2347446c4af90b70b1e258a85bd11b12be42dc2c18962a16f62cc24b849912ce5c744b4895b0866446c79f896d216e111c21f925f1eb6468ca068335092e12644b38433088e62ccb8e8969216e25b492f8f5b13b6446c79f98b5273e1bd44ad8fbf20f63f229cfc49912ce256c04e939f0be6258a9cfd8b3092e12644b3971d12d2256c88d8f3f088e10cc21f89db1c1a4e7c93d924d2f360f5c871987724ba55448219096a81b503484b51a39ec612644b38433216e62cc24b971d12d2256c2238fc924ba42149cf91a2a4bf1bd44ad8f69045a3f2492e925ea73f5c744b484970dea42dcc598447086610fc24c8967278a4e7c4b68233278a010470698b3092e12644b3971d12d2256c85b911b1e7e257c219848b0922276caf798a7278a4b4c4b758a79f923f1ca6b98a72a9e492a9cfce77212e4e7a85bd71d12d2446c79f98b312be111c219843f0932259c24b89db209e256c034806d12c63c9c75085f30b0639d437a90b71d1645548f695fb1f923da44b098b520f6404cbcd4e8b92c2276c219911b1e7e257c24c89672e3a25a424b904f12b601a44b18f27316a17cc73a858300da3a84c598447087e3a2c1f29899209e0f5c93d896f278a0bb4c5698a5235a0caa745c9db0866446c79f895f0932259cb8e8969092e413c4ad806912c63c9cc5a98b30be63a3c4b6858300da3a84223843f1d160f7493d93c504660bb411690971cde3f24a6b4e8b93b610cc88d8f3f12be12644b3971d12d2125c827895b00d2258c79398b5087e111cc598583216e17cc747806d1d42508c224989912da259cbab952f1f9249fc7b48e8b12de61dcc5690fb2a915e6e7508447086610fc22489db24f649341ee83d730ee3a2a83dc96131321b741ee94fb24f542de177925d2aa2425a8d6cf81235939be7298f5b00825fcac4cc6f51f7e4494a978fc91ed21b747ad94fb28ee49ec92690eb07ae61dca8d535999f2565ab8ed11b1e7e257c21996d50b1e258ab88d6dd2a0d446e4af849912ce16d424c896712be583c4ae984f12c53c1e09191a11cd64ddab07c9610932259c4af960f12b6258c2f98ec311d6413c793806d1d4201a4c5b98b3088e10cc21f8449091612444ed8f0712ce508c4b185f3223639d4761904f1e4e25b4036952f1ca643c49d88f69045a3d7487597112d193c1e78398b512da58741f283d724f6492c176822d1eb65c74bb88ff126b24a5a783cf0712d2125c37a89db086662dc4ad960f00d212644b3896312be413c79398b5284617cc95398b31d1e3b0c4b6806d1d4210fc2458491313239bc85b89db086662dc24c896712b6583c4b1895f209e3c9c03498b51cde3c1c4b486f5284617cc953843f0892455483d9111008e038c9df915d2f3541ee78389693166125c8aa91ed0dea276c21998b712b6583c034849912ce258c4af904f1e4e62d42f98ec312da508c223849120f6397c7e481ef253a1b7c4b7529da53a53eca0690fb24f63a7475b9462a16f61dc926924b21f60bb4116947307f6408c82d8f5b2a3a010483d90b6b133276c24b843f0866111c4af98b312b6583c24c89672846258c2f9911b313262dc034904f1e4e62d49538f0712d23a3c0368ea1202a3d7c7b5803b20f642dc8aa91ed1f923da47ad90e3202649eabcdd03312dd404e9e282ed212d42de7d990b729ae25947e4908727d1583e783896912b662cc4af8447087e112424c8967092e25844b185f31d1e583ca9786f5202657943f891252f3649fc497896ea0273c1c4b484970dea)) (q (ReplayFast.packedGroup 6 0x5fb2bcace6912be3a844b754019cd250044af8ea112dd50067ef8e69069e1c54b71896d280225ba709c81311aa3df2712d62b313d3f7e734896106920d3c1a683510e2a3f7c7b18e2504e225a4bc0896f12c2384c46b9795274a581c4af579592c65e544b6961b12e23a844af4e13a18625c4750895e9fbf39a44b08349069e0d341a887151fbe3da470982771d0609ac74489692d3a58a4734969d0e2a4ef4b03895eac5325c4a95847b12ce58a4408854312de5e54ab8896d2fd225acbbf87811f1e3e3427291d8a6c74e94a56935d086a61f2bc0d78112b9586e46b95712c3625ac2a18811295a11ec0bf936308ce4284b8d93b5115a41847be88b921b61fbcbc4561b9f1e5dfa8ecd1d9279558a6b4e895d00fe07fcb14920b22223a344b7569d91ae25babfcd7f912b94ef6418896e9fbf39a41a7834d1fbe257c750896eaf77201c830987d0fd61fbc8cf4fdf9fbe25c2734c961069e0d4414082832a7e09bc4b4828305020d3c1a683511cd225c49b497bb277a44344b8847b2256258cb4e935d12de586c4af569d92d654544ad553f92ce50c49fe4fd591ae3f52734c95f04de25bcbbe8968b0e74d74a48572f91ae5cba737d7f508f6573281bc9630b0658f481b5789a33e5e2293ac92720764254af2896aa1eb43d481954c18eea53028afd7f522bd3fb67f68968b16b10047c24f279e4e25aa92fc9670cfe4f24944585d92ce16d4c2e585bb0ba259a747cee91ec15a668d08e2b2d31612ec258970a16f259ca89d3ad30b962de1119688a23736e4b9f51a39ad2357c9a18d711b125cfa93cd3c5253d5ffe2f98911243d413696a92329e4f08a494f5659a22249629a3c0f3268d50569e29414a87325ac1ae8069253d44ee4ae8815231e07c489d943920a15c9e46b9726add308b492657e38eea5f8a91dc1ef01fa48eaa5fd0e7234200fcc474e4991ae207cb034f9b8062495ab38c22d1d064462750c8311d4138ae8d08e2b1f51552e2a188111f3d387646b95732fd947d68fb89ff23e9627ec4f88a6a9534e941cf961d2951466645b895e9d2301a48d9564792ce17cc73a985cab4f259c7cb95a727fd571eae38f5ab03701a49675535a09e54d2b8ec96b06da00c4b47580f8b1e244491756c992d21004b6454e592e20b74a7252d792ca501c2f2938ca86f16d4a1b531999ce4c6498d932125ee3fe475192f51b0e35d475395c1217e33eac45d88b12c5628e4b582cd045249b2750c8d72ccf1c24b035471919251c2a06d15507061f8a878c6bb1d49527e300949eae1741bc3728328a24b25c42f5892f205d3d064ae80f906f647929b5c5af26d562ce4af849912ce62cc4ae854312c619fcbab560fa09e49cac59d8b312c15f4e96c9784b167125c24c8449087e111c4af98b32fa625acb07896712d23d04a9791252e16256cb2e915524fe151c2a4896f309a3f24816988312c5583ebe9896b12be1264b07843321e25f4c4b584972c1e50344ad935b088e10fcb338ea10e123e7a750d15510120caab07d60f209e125c24c89672fa625ac4af952f12b63a84c5185470a8615249ad98b3088e10cc224970925ae45547b3987b0f4662944b74ea18932628cb0797d312d6257c223843308923a844b3895b209e4d6c96bc5ff0a8e54bc2a492d71eb63da47e493ad12de603cb8e9106b147125c24c89672c1e413ca0697d312d6276c4af895b26b662cc2238433087e11244b292cf31463d6c7b4981b1f92591c4b3895f1f923d9c74890cd1f0e4772748c95b12ca4b3c80c935b1eb63cfc0ff89670a8654bc4b684010456494c941964d1d2240548cc95e912c64af470e8f5f00763e2ab23d647219a3e1c8ee58a392ca07fc21f84491d420494c51560f89325f4c4b5895f0866583caa5581b8c0a180c2ff8fc92abe556cc0d8964aa97257c24c89672a9612644b397d312d6257cb3884331f3625bc4ad940d088e3924a5f89629c931264be9896b12be39249e29671087e11244b38963289a19fc73a96e9242e160cc5298ad1f6a4ec47c096589f373e6c79f8e3392c619fc7194e49a78a12644b3895f12b64d6cb38940d088e3a847ad8f6512de39244ad94bf12c539264b1867f1cea485c2c198a4a81b12644b3895f12b64d6c219940d209e39247508f27281a413c24c97d312d6257c219960e9e4f59c47ad8f6512c63c9c33f904d1cea3cfc2c18f9b278a62944b7560f9ed2259c4b190f10be619fc7e485831c6550364af8499281a259c4b1867f2ead596631093bea1e33da44b389630be619fc73a891321e23d74285965922ea5c7679f964792da08ac7cd56718932259c2f98962a81b12644b3940d0be6258aa06d7d312d650344898962a81b112422398b313b6257c24c89672a5e4b5c4ad935b087e50344b385470a92393c72193bf305225baa06cea11eb640642a385432a5e1524a068f691f9208acb38896d2c8e4772a06d28305fe0c244b7982924fd59c67b4822b1f9225b4b38882f21955f4ebe98ea1281a25a44ad836d2e3a10cc4ed960f1eca4064bff896d104225bab07d40d12d25c74b07940d12d25c7447d895f093239d44b1560fa05a25babe9c95b00da50344b4836d2e3a111c21983352fa625b4410896eafff25a42008e3f104225baa06c95b281a1124bff540db166257c223843f0932259c24b940d1d42256c079960f0a92) (q (ReplayFast.packedGroup 6 0x1a442a192029e1b38bc786945cab1f17fcac753c39f2e117276fd04f2a11596e38887132cb55af689085b512c25af482c5845b08a25baa07d40f2a3945ce0bf8963174e45ca858c1e3251d615e4af896d0b1e22dc9cc919130ad530e40487752fb54f7e9ef902aac835fd449890ae9fd338a487855aba7d2258a8f1c9711f2e42aa740c03b1f1556b6137966aa3cf0e2c8f354c9881e104c4bd504d8eaa40cabc4c1f7059e12641c19827290d48ce9ae8433243d50b63aa942ca73325b42c788b727315f5eb15989f115e1004beb568389aa13847cc54359f6e257aa57d4af28693b963c488090e163b94b4187eaac675e54a6e568390623b94b4189690e1658cca9f92c926921b9440488d7115e48cca399789209954fe418959d91ae228ab19c5b912bd48ce7728ec912be591c4b1504d92d21d043a68f9905764132a58cec91d8a20c446b94b0af135a0c7728ec71d8a557c4b492c9093a4444272896112ba4d7c4ae80b7068e0c54a044ee5ad061c2c7b18ec91d8e54bc2a4947f1dc23b94bc493492465574649695d11402486ab48d7a72e6e1d7464e523392ce256c4b486e510121e2441888d71d1a228c457874d04ce0aeca399233236246644b68235045625acb48963312ba259c3c4807f03e656744b180c7122654fca64563392ca520c4b157899d8e3b24a3f895d0a92259c4ad8ee51dc254bcb4189690e161b9440487891ec65e24b19826f06c2127441888d71d1a22bc3a695ad057651cc91991b123323a044b6823512d65a448f1896500fe532406395aaa3c7520c4b1568391ae1e24404968323c63fa44b296412986259c4ad870b0dca24b47628ec72162557c3f48ee11dbe1fdc3f7874d0e821d543a7871b2786051c4b053c392c207dc9e18047250a57f481e934f2116259c04f83892d59422e95693e912c557f64b381f7008e4a14afe89650dca259c0fb8047125a1e24c3a90412116257c3a9902b269a176c9358f2b0bb216244b1526b92fa2244935858912c54a167c39284abfb1d3c3aa95fd12c5422e3a989651012422c7978f2b2245422e28d908b0f6d42c63c488092d063b949a551e390624d2c46b91e29fd35a0c4ad88d70e161b944048ec51d8e3fa4aaf8ee10e8261644b051e39dca478aa8ad5152bcd54fe24c95d0a633333498c5641ad0659044ae562fa17e33dab41c78910125a0c38587eb1dca235c418954d12bd5e26385883111ae1fac77288a2ad071c2c37288092d061fc44b5895b29865e24a618967093a256c05587f10e163d8cb17827b06920a041a68961028e625ca9f911109ca50244ae90b103ee258c834830f2a820314a69896caa7f259c4ad80ab093a54fc4b28147312e1d543f887f726921b94404892d0f121d0446e8eaf0a3644ec3db92051e263e5c956886924353abe4b2874f0eaa259c055892d1ec24d347b78597255e4ab4757918f1f02148c4af915128223e94c39896cac5f25843aa94c312ce12744ad80ab0fe225ac3ea93490e161b94404892d0f12051cc4b962f12ce12743f8896b0faa4d247f7562f92ba1394418921b2c5e430c1aa896512c6148ca90837f0f6e3f847889050af13202437289672f121274385952911ae1d2ab41d6831062235c38d88a31dc61d32bc4c70b04f658743a554c39062530a7f7cfef26bd530e38585490f12530c2de86e510123b247628ec72f121e24496870b0a925304a6193492e5e25b44b589630be658b4b2a962f2766486c2de88091d923b14763977f12b61c2c7648ec50e4a1c7476e982f312640cabbfd60b0a921c2ca608789298616f44b08f63125a258c2f9921b2e5e25b44ad896b2caa5dfcb16962f317a01a405093491d924764938822d1eb6257c75094d72c8e61547c58e0f202962f62a4895b0e1653047648ec51d8e534cc5e84d912bd62f6b0591d8af132574b0584e50e3a235c3a65893892e09ecc4951d992c247649dad18f03ee47d28ecc383061e5d8ab97cec91d8a5cbabbfc70b0a9244443c494c30dca20247cc871d11ae1d32bf4c5b3274d4ef64b8882722c960be46b982eac533e1cb5c569d9f6e257ac49c2d531253df646e8f7c9d134444a448740ac0725a413796029efb205c7be510592d209bc8824e838b6a257ac30c47130c1586e9ae846730f93f7e283851524015c4e70d8e152bea1dfcb899564ac8b3b6476b948d2c322572a9ad8b3220559be1c1966ea27707dc89d52d9a5fe2d947fa52df92d6256c4b4836d0ffd59c64b582d30f215dce13397729d0f3a1cb3854bfa97e2582a3cd0ef28f1609e14198269fc73f8c96f57c99f1a5f227f1cfe325b156ee70695baa20f3b1c88357d39fc65f4a792cf2512bd59deb3b8970b01b60344b1570789365c1ab93cec52e4d508ea119534b01f603c4b6509da13a25ba9b5c60326d54e4e4119392a1e3208c878584fb09e259ac48c26731215dae3ba976a9c1f382c70753fb8eee4feaaaec7792ab942be4b890af2565483e4b8921f1436483a8fad1f512cd606e16c981aa807026ca0152b780da4adaa4fc78f293d458e1709162ad5b463cb565589ab12259ab30d66112cd61363c2984cabc71decaf155d1aba225c2734ce191c2a5172bcace1f1c365172a00c96f280225a4138834f069a09acbca9369274a25c4734896106a2235cb22834f2f2a3f7cb71896d0e2a566c4af5645ac8a) (ReplayFast.packedGroup 6 0x58c44b5571fa15e25bcbfa88872e3d582eb1d896d103e25baac7c9630be645327f4cf5d21de3fa2a58c6c11ec1477e20b91deaa2f258ca8b93a5296219b4c54896ea44f489c4fa9230aa2f52c42f9897107560ea4887895aa9634e944ad80a70156027c05294b112de62a44ae85bb0b7a38a4a8b54b1a21a4e94b34896eb153235cbf6563bac7602ac4ad5617afea585ab1dd63b12ba027c4ad553f8e1254fab1dd63b315225c41d283a7221e256ac54c96f2c76256c05380a523d262a2be1d6c12f8539367c395d8b1531c24c5451c3ad82470c7e6563bac76257404f895a9e2f25848218e2b0076104caf794deac7758ec78b8e4d296225bc4af896904ce20c438a961d2c0d52c6726963b12d23c5c38a8351296225bcc54826d221e256ac54d8a92a7d52c6408952f1e2e1c541a88e4d0fc64d24a83878d2c7607340e48f6720c225bc27294b12066257cb7c8f6712d2552c4b582352a0e57d4a7993ad2b1e582c4b2895b25aa4704a2591352a15393678b871503a20724a978e4d102225c4a6b90249c9b0d4478b563b9e2e0d44b1d567590721b7ca7d563b9e2e1c54b1d81d12cea39349e489629c9b258c0e481d11c9a25acbf28e2312de3c5c38a81c12a5e41d43f787cf12b6027c4ae93a7209e257cc55878d0f1e19fc9e395110d1a45e481695c51d8e40daae2d5c50b06576481988e9233e4a9c7c384e311a64e729d3d67520ea4d243e7895b013e257472681c903a225acbf2878f1c4625bc78b87152a5e4e9c8bc902d1ece443c73f903112ba1e343c788d7285a257c33f93ad0b064f3ca0d563baa0e58ea9cecf392d15506ea0d939ca74f54444af5075aa5e41d44ae809f12b5393678b87152a96257404f895a9c47388c4ae809f12b5388e408896f1e2e388c0e881c9038254bc4ad809f014a25744af87151f3e25ac8f68f2f1c9a59b4b7c85b30e2a3e7c4b591ed1c9a2724af3966d2b1e4e9cb868964afcb5f944b856f98cfe258a797c8bd1e5d5c3688891ee9c9b25c4abe8f9f215625aa812c96b2afa409278bcf1712ba027c4ad4e2592d208d491b96c91c493c5e78b896b03a20724726897108ce55d2726c95b1c9a3c5c4b581c9038254bc055970d2a2e62a438493492bea1e3c3c6944b12de20c446b953f115e58acb7c87091e2e25ac392871b2f9245fc7b3906f26ca443ab7cc9692a46257c05f971d2332258cb7c96cb12c2259483696ff82465bfa726cf1712d607440e4952f12b6029c0528e4d12de258c7398f5b1ece17cc70988310dfe257c2da9437117a3decb7c9391115e259434688cf2dea4d3c93a97bb12f94d3e2de895f117a19fc9a784d92ea939364b18e4d1e2e25ac4ad895f0b6a25a41b6823529b606ec0e89451015607340e481c12a5e17ccb7c867f272225844b285510aa65ee44b28f1712d608d40e681c92382443c166976eaf735ee47b393611e7e3f8c05f92d52a32476491495fb2c56226c8d8961b241e401493b96fb1c8644babdcc95b1e2e25ac4b4836d046a536c0dd910f2f72499c91a4fe392b625a41b693a3200a499e07f806d24cd393678b896b12be16d40e681c12a5e393496a89632df219fca8c896112ca3f8c7318e5d024641b4795962b28453f8e4ad89632f723932a11c16f22455ee678b896b12d217cc05f836d046a536cbdc9043212257d4b75896eaf7302fca844e4d92c625a44ad8f1712d60db49d18b0b12be08d457181cd03920704a9781bb0be65be44b28bbf1c9a3c5c662896923a25adc97e92ff2942027c5799871176e4c0c63a896b16ca531c5d991bf260e597c80094f7261a42d41b693a32f722dd415995371b1e257c11a94db0156340c0e681c1284601b45d38d552f224014a2e92e11cc639747f18c7f230a49348b697a708ce5cd498c4e4da4ce39344b2896102463cac73593769c9b4014726961124ee57d4b75896ea97f57bca5f56f588ce0b3cb7a4e9b880210541fc56f588f61172907c23524a646acb67846b2c5a483cbfa96f49cbb399472e8f2a9cc739b47318f2aa63335a46dc9318a73f4014b644f37a05a574283ac6f520e95716ae28962af37089cb444f1792b602ac04f94d712b95bd64b2900500ee48fc0cf8e4f298a5bd41c382a9064d535e384954aa383044c8e051d98e263e6278ecec51d8e5b7440487409e373c6c78e5195a78a3cfc424919512d947e64b5846729213c7678e914ca217442c8fc8ef71ec162f60fb8147013e624e0f181deac8f1e343c78967275a591ac17c965024a5ae2a92c96b26ba2444a929508aeff5bbcbd35655acd225bab97c34326924b02b48cc912f4e5a4464f513baeba44eaa60c55120653b8e38a826f2a0d528e6ba93232945414624c89670a864ec2788c0a12a5e1f7a861d5b11eb64024115976e9fdf235c4b758739f1e49727d2c1a52579570e26c95c29e2725c44109704a277473c7e689651ed65b047af556b92da207cab54eaf9d8a43bcbf454d39f6e532ac02d3e9203660147b050698a1a4a1a9fdc83327f53cbe37f926aae5b146c3df87b6a1b34e3c9dd90d92e5956ee053802f2b753cae4b091a1132a41dac2dc9670b6a49ac2a187110e26616a935c5b5313d422e9a6919121161c4cc4f534d90661c44456508ba3224384455527d8bca49f29a7cf631eb625840a09360a07b259ca5694532cc157f64ae8523101a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11749ae89090efe25aca9a896d12c6161cb5254fb92ca62b4a7d8fd10a92151c81689632bca113c21d844d12b6150ca9788d70e123e34457962928e625ac03f942d233225b411690eb2c96410c80a945aac5362b44b2895b26ce4d6c4b4977d12bd5ba6b74896ca8b700ec85d54fb830a060c227843b089a256c2a48547205a150c7678f690f1a53ec9b358ad9d42257a7e8cfd112b55e8e4ae80472f453f467e88fc9315a516cb1485432a5e4f8c7d2987b12d13e96497896511ea28849c98fa4b0f724b449797f530f623d4497896512ba54c4b7e982f12c15bf6c59895d269e4024b7e8960aa6324bc49697f524fe2582c3dc96b059e49fc4b058adac523f442a1895d11ea23dc8aa83831f9262b4c3d9531059e10e44b595510f463cfc719895eaa63150c4ae83831fa20e2447a93e322aa61ec7e486df28b6258c497896511ee23ac510892b124e5fd4a979531125e60bc4b05531aa62606c934896b209e5d4c3f989612e9e3cb44b19145289a257a796c74b11a63cb480f55318a8625741c188f51fa24f8ca828fc91ed2516cb14892f12ca5fd4a978f5b12c207fc9bd98b126b65bf4a1e896923f254c2796c67b0cb64aaaa98d39312d9516e4978965030a060c227843b089a58a47e8854311ea28847e48f6926ce2584a7dcfc91ed2257403f952f03fe62c4bc0935b1e8250f407b8383071625a49f186df2dfa4e4ca7d896b26aa43ac4b6964b0666518ab14cea112bd3e96a71896d225e25aa7e8cfd112be25b447b88eb1442432c2c28865116e48ba7e8c5bb1c3a54bc2a1895d12be16ec7e88fa5089e258c510892f2bb258a44b04fa591ea23dc47589610e1224b4497896530b225740ff807f144224ac49397f512c6160caec867f2b1e3e1c4378873247a3e9432d945b2a6245543f4874b0fe6407c3ad91449fa362cc765892f12ca23dc475892b2fea25ac167910302fe258c2c1867f242e4f3cac792191fa23cb42899331258d5bf64ae978126b64554b7e545192ca01fc0ff937b1e3a4054a288f5e9e5325741c1927eb09f16d4c274f1f9e3e3ca4856535592d60b3c9aa52299f2648a294cc96d12424a62a7cd6d129f2507cbe1562f998a25ac99e962ea037179433d901aa0eb41d43a04e638a1a191c3df9286ae93258c2869748a4cf25942f28691271d55feabf97a6a25f62cc84a5291a52225bab7dc97105ba125c958506d8dea1e349c9557baaf657d44b850c592ba027c80a90c4ad0b5a147935143903e450ab53c9372d4d3996732906ca41f4bfcb5b92fcb05709bc24b83f8a0ef258483b982b2341546636f896e9fc7099c0a38e9a9eab1dfc7aa583592e260d451095cca6c361dcb5a924caedf1274a94556f961655bc58457b9919e22c445756659db65992a51cea729455a063849680a8a300ec0785225a78a4892baad4432f5d5eee5d39442a4eb19fc4af50df916a1aec86f521bafea10fc90d560bac1625ba9a7d4012ea14e4689589db20ad4ee6a038f0f277153ce40894f2a2e324bc2f588312b5245c2a0dd15510225d8a7efc78f1fbd4c369ae89112ae95676bfa912aadff5bfc4b2585f882e617a78ec96500ee390491f4f0792c23c1c4b25649afea5922b5dc6e32d753b7676e8f1caac72084ab1520992e248244b793a5073e5672748c2cf1eb63e5c7485309a6124c34b778c94a85b25ac11295c4a587204436f96dd0e813a5612096891d2a4b0a818d6b725e14a2ea5689b7251539fe37b93f8a73b201ca03503781e601d407855c59c3e38649aa896aa2f325b43608885244d45ce4b38beb22e65e12c55cb7d2f5959767c7965ca74f5ebc800917317d1489e913896ca52f25ac7ce90eaaf075e0c4b24f439ea23d0c7a7897c9c4709b4941500f892e403a9b9c0312a153c16a0093aea8cb25a413991c69e1f1a4ca0357979c3e3864bcb5215a42a25b294cc96d1046462abacc8d72eb162d6c5a8968a52b25bc94a8a1f25315dfe8c2977eae6f2f2c5f057b3991246f4bd9577faefe5cda720ce411c9e0caa80dc68b0cf13c36b318f0cabfb0db44b593490efe1f928b2c92f22c95c4e03b9712ac174dfcc2257058dfe5292bcbd043045e5e5ab24c92f2c914096122936caa835fd423d921eaa2f1bdcc0f5641ac7625b44b7986312bd42be85792b312d61e0cb2e504d89c64132962c96312b602ac04f895d101a54bc96287df0e261c44b1d896d12de029cb2089652a2e07440e496a92a8240944ad80ab2c7625b44b7809f12ba2034a9792c50fbe1c4438996a92a82207cb82964112ca545c0e881c908f642ba812c96b1fe63d9c80552c5ac822594a8b81d103921e2496253dda7ba4f5aae8d5d112e15906b20809f12b55906b20896b0eea4094b05963b12da54bc4ae95fd0d22148c4068ee9203625bc49b87b70db63c3c7b094650c823c14438937312bd5906b1d896d12de207cb2088d712dd59060e481d12a2e5904711896f0dca4a5a711c96f1c4607240e895172c824094b05963b12da54bc44293a7013e256a9d3c95d0d22148c9528f0f92ba148c3488f0ea0eb3bb43a54e23a04a58ec4b68e2312de55044b14e2383920744a8b897108f642ba787d5fd101a3c3c74750258bca258ab8fd04f254d582e4ad809f12ba02aca97960b0f12562ab05d60b12b602aca8b963b12da07440e4952f2e3e235c4b7571fae3e) (ReplayFast.packedGroup 6 0x5594abd984b121a256c74195391f7625a43468e129f8725740218fc29fc73f8c4b596412d3a25827f1d6411fc6150cbd189609fc759047f197a312c13f8e7f1933912b53f8e4af95dd1fc63d6c7b194eb12de534c4b196db0be6258420a81f1008a20c47d48f87208e4184ac54e139c261bfcbdc981a9fc75774a75896f29a6258cb6d85f32dfa382c1d1895f0cfe258420a81f1270204947f191ef1e7e46844b491111ef63abcb36984b23da242c403881321e616d49504f0192d20acc78053fd80ee11d40d3923ea8af068c1e59456a1ab57a433f90d4ad3b5a749fe54d392be554424e896f12b65dbc418896112d6256c7d294d2aaa325c423d94e4a9370544a4d56fd82fe44baa98c499073e0fe27d2d4ad02fe41244b153e392da163c48e88c32429466679f858f12da119cb6a4e8192ba03d47405629a226581ab5bd6b72e662dd48185785974e258cb509785239e2efc96d4ffba2763fea792cf25279e572e7b0937f2b95433601893a2a0fb41f424e977d12cd52fea5f8960aa6b410c9394faf92c2011c0fb8e5ea1bb2d947f354bf866a0cc4a5f56bd8b6a259ca1896bca147467c851921eacbf2d947fe553d92ba07fca9e5821ac3a1054455580b92d60b2ca4855c3ab8625a2b92cec52dba5c92846d3c5052a25a426c908ca9d33a1ca74575583da067c039923eaa3746d44b0505ba0624b6a760c4971f3d3f060238fc0a88b51149f44ebd90121e2c3db4ebba2aa0e0c8f64ebf92d63afc75d8ebd1d820ccc94b822d1eb651dca4883cb0346416ab67d6cf2c96546a7f3cfe72e662dd4c014fdd9fba5d52842d2e71d0e4c0c8e19084a7bb1c0c9ee5735995a5cd2bfbccad2fed5cc66569730a61332acbfb55ebabd64c22883d5eb192d53dea7b9308a0032f7c800578597be5e1296cd2d91769528696c94a0a5ff4bfc5da4e87a5fe2eda973d2ff2941531ea6392e69ffb531c7fe52efa98e2ecab5bd6b725dd4bf6b5b92fc9fcf3f9c9775773aee625a2c38c8c530e13a167428e869e6f3cdc4b852c39d9e4b0a74dc2671d3549f693e89669d13011474454af9d9e52ba861d053218545968869164a04f1b648134ea590663a92bb7c27b2edd4bc63bf9482a25f44bcb6d57c591ae5f12807d00f12e13f7e29e8fde9e0b0b2c78250a7a14e25bab89c7892e255ffebff8970aa4b244ca9257abaf5625a2afec3612bf94d1e9a3895aa3cf07ec8f34fd5903e3f5281ec17f207956ee13495ba9d5f3b1c757574fafea5d3a9d9d3b312e15d5ebab8966b09f613c4b35213a42625c2731c51b1cc5437e86f8968a72325c423d818505c64e4286bd39112e15e5e1219796a6af14742fe9356a7f71bf49fd57279d8e5c9a9c9c6f327256246c4889689c1f050470756659da65992a2ccae32d6e4bf497f8b6528b2435c978895d15ea5234a63910730166082978d6b725fa4bfc5b29459176e435c4af8b7525e2597cc4a895eacbf25945df94e93042597c86e975d17ba2f1c5d38bb0a1b71bd43f88f8f21b561c62c7937f0d8a248442c50f18df61e1c8785831892e60c28a0d141106225ba8a0c95f228216d45f592d92d6e61c486b8bb71f5e5ebc5d39442a28353ec63a895f117a1bfc45788d712dd606e2a185f32076606c7099140b03725f4840c7ef21015eb65be975d2f5948361c1920caeab4c0cbaa520fa41e2fac86b8bb71f5e5ebc5d39442a10b5ebc7d75755aeaa3ebaa7dd2d929422e9c5da9303260e53eca21567b805e0514138967aa9f75adcc3856359fce4bf2883cbb7176646fa8e1c965177a473cb9b575daeba39a4b3191c29d97179476585af0b06441a780c2312361435ea508bb726054ece4189260a04b0b34812516592e24e948f4896f22ca25b29a8d7272226235c87088a29f1b574c457524d86724952c1ed4c92cd54b7696e983cb06760cc4b44e5799123244abf57578cfe5d5a950d2a112bd3f464eb8f1723d14bb6839897d11a61d2a752c7071d49550e2a38fc92ba63a92999c26730aa3a6a96fcfd325be4ccc4005453a8a63cfcaa1958f12c6181c95e4ea992da25a44b5823505aa56928efc201071e477aa1bc71520a650dc4b4583db07a3aa278bc969046a471a96bc68b25ad62b6c56854312b9552641885ff26ba58b4aa4878512d53cce799896ab15b62b4384883111ae581c4af58adb15a256a9b0c8d7252555567c3955526c20804af753619f0e4d8478b4f3386623cca8c0d18125da3612c56d8ad12d25df44af55c592c225b44b582cf2b8a43ac199832f1fa2117472a8e5724f649341ff8f8d1e2e620e0f7820128c53e3636f8f8c9fa325b418084770616568c07b901528c6592a7c6c3d12c3a6112716c9692442475c9e28e2cb15b258c4af896126b662b44b585470a9240b42a1836d059e62cc7c685ff1fa254bcc418fc92a663da4aa4935126ba4454a93896d27665b5403482ed073e10047ad964b1caa4d5480a845d00760c0418590d6b15b3e344b18913315a3c04b1a58ad9f1a62b44b155f7a67a57dac56c5491ea93e367c689609e0b0d747824f8d9fa2151c2a4902d1f1a3f44c5685490a8e40b4a7d908512ca11ec8ee8f87305e01fc9bd81ff0a86256c167981b2a6a62c47ad896d287a4d6c82189692e16555c7e490cd12bd3e364b595e512c542164b2847b23ba3e1c2a498b31ed20b841d48fc9210a)) (q (ReplayFast.packedGroup 6 0x4812754c96912da25ac233835b1d51382e7059367237561364af94bf2ea2555c4b68963309e61344b596fd0ea61d443a78755309a25ac23382d51d923b347678965125e17ac8ae97cd0d321a3c8cf944d209e256c1ae929f278a6292933cf9726ce258c4b392671ec252b47cb936712ce25943489466aea35d444b494bf2b0a61344b582d512ba62ccb7a82830706521c4ad56f5aea225a44b094bf2aae1e34b3a896d309a25ac23382d51ed25bd4c2a943912b55bd64ad8f692b0a5d444b494bf2aae5bd43c6967512da61344b5846705aa50e47ad896d12d6119c1cf895d107262ccae256f5aea225a4c26896b2b0a555c4b6839f297e2584c598f6912ca25741c196f52f024d9aba8c95d297e62cc137975112b556164ae94bf0142256abeed6d12eba5f72a67c14712be259cc5694ceaaaf555c4b28ecf1d924184aff8962aaaf555ca5f8961295a56142f98962ab0b5afc4ad5557a6e225aca5f86df2aae25a41ad826f0e0a3b3c76490612b0a2584c598f692b6e618c4af55b788f60b544b3814703e205fc9af95b729da257470583ab27020494af488112786235c79f935d12c641d4b45914ca97f2584a5f909512ce07c4c59814702fe48144ad5095a97e258484a8ecf1d924184c5687050fbe4554a5f89611d9a5c444ae955f08f601fcc528f6927264dc435b896b059e3a4c9bc833312c6558c497978d12d225749ad895aaf1b4d9cbc6974f26f6092c821916f1ed600eca73953d1cf606b284ac96d212a62b47668ecf08f63b2483087050fbe4554b88895d31663da4c26957712d6256c88198292f814256c56896312da42540bf975712bd42564b489631d9e3b2483098ad0e0a1f7c8aa8ecd2e22257441c98b31ed242544b5895b2bca3d54c3d982f1ca560a60209366a97f3b247668ecf314a41844b08965297e62b42ff9829236a3d4442288d721513d467648ecd1d9e62949e2896520c252fcc1498ad1f8e1e849ae934912d60b3c9389509209e5c444ae8f510e0a469c71e892f12c220e436f929312da0e7c3d08f5126ba4f14200872311ae494c8a492dea52725a438b88d712da0e7c197833326ba24bc9e2984525261d1c7c39111232a0ffcc41955529924e0ca6f519592c64d742ff93c524a64654446919f280e19ec95351b5a36a258aa5fcec91d9a3b3c830896110721b7cc598f69297e52bc4b4951f297e25844b381471d9e3b2483086df1d9a20e4a57896911ae629435a87051ed2204496190752222256c4b38965125e62cca9c8f97240a463c4b185eb2f99547e4ae951f12b552fe4b089651d923b3476798a5278a20e4c59896b297e55049b0895b12d60b3c4b3895d03ee25b41cf81471ed250ec04f920528f657140c498b0a6c34d844b488d70e0a3b247668ecf314a418436f917f0e2e4b029b0d54112da0e7cc59896112ce051c4b594bf12ca24bc7648ecd1d9e62949e2870520c220e436f90650802494c9b088d7214e45247c39845111a0f1cb4392c31fa6444420981f91f513f4e4b582cf12ce4f14408917f20ea1c648b48fd30d9e4cbc3b88f450fce256ca97836d27a242c494b5687b16625847b4895d12b6547e4b381f7028e4d6c7cb9204aa833b3c764906112ca57fc4b154bf92ca3b24767906108ce258caff896cac5f0db4a9255f7abee58bab4dc2d12d35545624b87dea447231448e87f72445393646a921ca877259c04f943aa6fb4df44b8571392ce41644d89206a9a711f48f34f73829a2582ac0d48d21ba61245e38b6525dd5a8eb519580ae636104b779730a19b0d8486657a3b0064b6ab9ad52d2e6a5bbeb778c90b073235c4b74fc3ab763d6a7f1c96f1fc612647e1896b30723d1c4b14fc3ac823f0cbd189609f873f0c20a89609f873f8c24c89711f8617cc4b14fc39fc612644b8896f1f8625a47b9877f2af620c411a94d32e260cd4b0b90eb12b5534e7e189691fc626c4a699641092a123c0e181cb093225c47268f732af61e243c795150802099c2a194bf1fc612644b8896f1f8625a4b2081cb1c9a5454418840104ce585caa0951f1fc612644b88fc312d2534cb43551f9c7e24444b154bfa97e3d9c8e095d3200a547c8e58f5f1c4e47baa5fd5e700fa52fcab25515874654544ad4f739f8625a41338e4d1fc612644b881cb038659044b78f73274a47a4930807d05a257849659669270a019c8bd923f2aca3984175939e9ee73f0c4b482350802099c7268fe3093225c40e5964112de20c47b9896f1fc612647e1896913624ecc4b88831046a100413381cb0386123c24a89630be63c4c90996eb270a494c4b08e59247246847ff8e791d723ac4ad0911c9ee7579c03e82d12bc24b2cb759129270a258c03395651e260bac88e4fc392be3f8c24c89710396534cb2089b11c9a070c7e18495091e3dccb86896312de17ccc25890b0a8647b440988072df23dec4b081252702468479f90f30b6a4a82b86d51512b53dce7b993a523d201f416895e1270a52fcab24fc39f86150c7b3906112be5c347574fc3aa2a256a726c9631c12534c2a18e4d12b62584add8969102247b2726c96f1fc612644b881c313623d8c3c7902d20c2258420a80451f5239344af4fe3ac823f8c4d9817d02f625bca698963295a05fcc1a896b2bce3f0c8f8949b12e2071c4b08415008a20c472f8fa924ea44a4821818d0316) (ReplayFast.packedGroup 6 0x402274bcbbf19123364bc792db18fa5a4464897f719ca40fab9ccc7512d232246768cef2e723a5c3e48c9d2da559767cf85492cb94976bbd925cab375d1ca9f55e592de257caf2959b1cf645344af896f1eaa61ec2da89652cf658ec4b8849b0e12119c16e966f04d609c47cb9208acf762544ae587b9e5e25a27aac95f0b6a25bc46b8f5512be2594c3d896f12be16d446b959b1cf625c48a6849b05ba58ec4ad87092286355457192fd28b2330c4b5867f12ca17948e78bbd191236ec6c78cd9070607dcb3d938b291a62a479798951c3a49ac7228e8116ca09ac33c901b28ce31d457a88bb2f225adc9778d691f2e1a4c8988ba71ffa3a1c8df8bc72b7e3fdcac0930b26ba4de463e90b523b6339464893132d3e4faac3dd89512b93d5682f8968abcb618c4b655f78b6a22ecc4f514d92de25944af867f0bca3c3e2da8e1d2e994faebd38cd9199a40fc9f5559b92de235c4b285e51cf625c4384895f0cfe16d4acd8f2f312a49ac70e90fd28ce406c33c896d12d258ac45d974d231e1a4cb1d8f0f08ce08d4b25895b06da3a049aa96c31f3e413c40296089e1f25bc4af85b51c3a259480d870928ce49ac45d896b1f3e19fc2f286790d2620147878ec92262330c5de91cf312a2bd4b1a92e726023cbc63a8b7521ba3a1c8e193072b3625746aa8d03191239ec6dd8d8f19b2256c571948d24e22f1cc24930b2d6642d4989931b16ca19fc4b285e5239e2ef46448ba71db651548a68ffd22fa171c7fb952d170e3394970916f2ed257dac42cf6f29213b6e33f8ed31db66212c14d89512b9440e6448ffb237a460a9bccc89302e4de2abbd5bb12d60db416790c31c1e47e273dc96f1d42257ac37c2dd05be3d1ab85d70b30dd54f6b68916f98fe3244abf586d8cf661b2840c807210159965ea966517a55d3e7688ed322f95e3676c8edb22f9558e4af87092b3625ba9bcd52d30763b9a749d4c908d64a5abffc971125e5ffaaafc96b059e119c1da83ff218211dc94b5653aca65172b88cc731fda4614bfb56ada7765ab47f05095a95a54bc0e4974ca34736ec8d1568ba8aa61c2c04cf0b25514fbe6dd93eeb02744341d5809b202e604aa58c6210c3953e6571903112b64b6ca7c53cf916e616aa3ad35d242a51d49e794b0abb738a4aed52818a161dec940576b9f925daac2ece7530b9480ea3592029dab3b4c76d8ed4af47257c5b28e2f2f455dfeb68977ea41b48344ae513b8d822162bc2d1111f0e4962aedd5db1eb95f7ebef9784a777259449b93baadcb52b42f996e4a9bf44447c394deae7f587420a874aaf1f2efcbc7527196ca4bba866c96904ca0ae48664f1b9e364f3c7b04f159e2a25aaa23d1551022511a78ad0911e2a49c297cc51d27194c9e7c391dca3eb16d48fa553f8e12235ca9f90fd2db15cd663a89691ad225bc5df8ba727ca31f4b9a94a319ca333467d8ce12b8233dc75395971aea357499394611ae24be4b9f93411b064cec6be8d7f112a225c1e783d122763c34c04528992d6119cab3520b92ba0e14a1980b11c76482a93cc8d721c222ba913d22726ba49e2bf0c97108ce5f82962d52f258a4a229e1d04f2e3151be137946eaaf316d4abc4fd799c233dc7eb55b7ab6e4bbc5e35381846a119cb4a54ed92d60db4034929eab6f5a84bae9784a7cb2efc9f28964a94731d4a514ee798fa5cd2b14c8d72c51528eb1996911c5e4b6ab19cc7512d23244b4897a72c664b6a7f9c4e51fe53aa64b6839f12d210047544ea58eee3a92754c26f1d51559e4b58969046a485cb6498b52d2a559abc7d78f29453bae7758ee72459571657a855f15e55ff646b97fcadeb1dfca415735a20e5cd29f2cba727ca5bd2800cbbf178e2594c2490012eba2e9c96d56f5af0a5d74b505585974e2ec2a33c8d11166229a8cfc3c512f53b3e99c8fc2aa375cf491e535f84de0d6c9af560586020c2c905557191ae55c274fd57b0fd54a564b793e90c46187c787888b2529549e3488ffeafff25c441097fea42f25ac11a846724e13c56827935d2dd63c5490b5853a802614a78acf1520c14a7e4b5823508ce4a7aac7d2a72b1e413ca9352aba6ba4aaaa37c71511ae228a764c6930d164baaaa4d63b2a5e5d32933c95d00e603cc85c576592c6179432592bca8b74d241ae87e89c33386470b895d202a0284a2d4ffb9ffa5b4463a89692ed258cc7d84e9799da33bca248e970f9a1f247fd56d3a2765b4aafbcccd2bed5d7e24b975ea9472f1cbc24fd79fae528a876c2bb274557de6aa95f7267a565c67e8d5d21d959569d29654a13b1b7c83a582bb15a612a746c8d71d1938c68aa8811101238c489351fda9ae523c7cf895d22aa47f2a67d6831ec1613638a915506921f7a8d7c47108c24ae274dc39f1d355d464ae81f727c1555e4b2900527fa5312c49c48d312555beab78fb0a97f1b7c4b094bf2aae25b41cf9751235e5d4436f86f3309a235c8bf51af92d209bc200870711ae45fc754877f29fa46bc36f896d12d20e7c13784011d521dfca7e87071072517c46b98b31ed224bca67982b12b6103c209909d2eca46c4017876722d20b0c933964d2a925b9c7648966a35f25943bf896908020e7cc598963235e11ec16e8969080209bc1cf95ad02fe07c4207841308ba51bc4ad846301563a7c0f09604a35f259cc5685f3235e546cc154ec983d6))) (q (q (ReplayFast.packedGroup 6 0x437474391c32f5e53dc2f28e75177a340ca468d6912de19fc6dd8cd91f6e322457196b325a249c4c038c7d2e625b4cbb28cc3230e355498d8ba7294640fc66695c119c216d446b95a90e125d3493e986d1f1e5f3cab98693115e55e489855e592d60b3cc31897112d60db4233823508020e7c1fb95a4a26322ec89894b32bc9461e2c79186aecb257c8d4948912e2256cb71839f12de4664233918706da100433f9765256e0fdc71f51878bca39d433f892126e2461c7e490b72762142ca588fb4adc725c48d496e31d8611ecac6896b215e25c48d4839f24be257a857c97123520e7cb718ec312de257c33f895b215e4f3e73a93ceac8356a47e4974cacbf2574a468af52cbd3b0e4b2895f0bca25bc33f8e75279d5b8e8d4897112be5b8c761964112d644bc2da903c9d8725c48d4849712b65224b7186f508f625740ff807f26b63b0c4b59553295a17bc2f2937b2cba5e4c8aa941b2012449c720555392be25bc33f8e75279d390672095529d875b8c8d48971073e256ca44895d26b601fc0ff895f08f6100433f82cf06da08d48cc8467225e534471194ad1ed209b474a8ec312be25c48d48497225e52b473a895d00fe07fc23d867f12b64af494598730b5e447c740973d247a4adcc474ec3a2d64e0494f82ff209e3b0cbe092a700765244b9e96cf0246211c421923d0c4e18a486856e392de257c33f89650bca39d49e7548992de257ca44986312d95b065718f82a9135224b6096e312d2257c8d4897108f656344b5839f0cfe1bd42a187f110223a7c9e4974ca4bf1fc42a186f510223a7ca88925f0b5e436aa44c96f12be5224b71895b2d8225c44b491a9073e42bc4af896f12d219fc73a93cea913618c4b650af92ba01fc0ff897108f646a4a5685e52792403c857979320125224a0d50cda6ce4024705c1251c16066c79f9764ad835b8c4b4896f12be25c48d496c1219a125c2a186f52a9625aca17912ea19b618c4b656c192de257cb6090cd12d625a48d496e312e2257c33f896f225e52b473a93cead83618c4b650cdadc6257403f81ff12e246a424b89690dea11ec4ad90cd295a17bc2f2937b2cba5e4c8aa941b291200ec8048e312d8143364b4895f1cea19fc9e7896ea517257c4b891a9092e39d403f81ff0dea19fc4ad912f251601fc0ff86f50cfe46a4312862f257a3ed42c190cca5174a2c90c85470b5e43367ae965d1ed2506ca4494d0a9cb1794a7256e392de25942f2896912be19fc73a93cea82b25ac16784671e6639a4bca941506e247e2a0ac9690dea25ac1678b851cd25e54786945d2bde4d543a7806d1cee50528facc7d2f6553963489050a79f1bd4ba6854724f143f657a8b753005590624b86f52a955796acc95f09e1f4554857558d92e20b3c86054d1a6ce44babefcba72fbd395e63f8e5729a149e62da88bd24f153be9ae94ef2b1a549273dc621254d5b067208f5eaccb5da4b3296c129b950369a4940c9f833f044ae51a992de257c8d48e7b12e2256c78795e512be59044b290fd30b1533eadd90c2ac8325b479789692f6a59042da85e52b5262544ae9751008e0e240fb80f52ec63e0403d95bb2aee56c48618fb51c1e574c80a95f724d63dc4118962b1166235c45188332ae64f1c7cf8693100a258c2f285b512c6501c33f9723257a142c2868589299e56ca787c96f2bca257c787895b30b24f3ca7295e51e1e256cc2c895f0a8647d43468695231e3cbc4b49459279e35544b6985b116622ecb158c751cf625c42da903d312a2efc23d8be916ea36ec6c78cd906fe0b74a0096e3219a390478083532f223d7ca28945d2f7a4bf45d396ff2d962bcc97f925121ba5cdc11a8bb12f5e25ac6618bc729ee44c4b5090b516ca4c4c63e8ee729f233946b4918519f655fc98e8ccd1fad53964af95e530b239eca72896d12e216d42a1867f2b355396a6b896aaca738bcb3196529e1f257c4b285e50cfe3c3a9dfc8070fde1f8a81fccd9207d390603b8e41277d40fe81f96ef19c95b4e66c93172626339485f8cc31dcd5bbe98496ef2fed579673d95e52da625bc4af90fd12b65b4c4ae809f2bca01fc4af85b50cfe25bc46b8e7b12e205fc0f8847b235225b4a72870924d65fb470e953f2bee55c4a33883312d63e7c8aa880f100a506c8f5911123fa1794a0396f70c5e3ed48708f990b964af287ec5b512e205fc23d91a912da5394a6b953f12d5428616e82cf29ae25aab69c95f2da625a4797896eada7257c33f95e51cf65b4c4b590a112de43f42da867f12e2598481e85ef0be25ff4b14896d274a5b6287ec95b11ae25c44b585b508f625740ff870922865f5c451896d274a119c11a92cd2c964d54a56911f1d0146a640f91a8a14339ec4b896d312d60b3c4af85b52bca11ec4b790a131515b4eb69896d12be46a440f896eada7256c4b7895f0b6a39ec4b896d311ae417c33f95e508f61c24787926b3152387487e95f72ae252b42f885e5106647dc870918f1ec647f416e940106c20d4c1a592bb1e523c749ae88112f921a5434684e520664b542e593a32bbe53549e651fd88f6535c7cf895d22aa01fcbc9937b2f8248fc804803b1c8247f47af56d392be5b4c4b6986312dd5b4e4af867f1cf625c4af2847b12de5b4c4ae94d72f9652b478756d391ae16d433f87091e1e62a487e85f10bca4f2487097931ec6) (ReplayFast.packedGroup 6 0x330c9ae8b6528aa3f9c8be8bb1261e2f1c85a98492d6654b467293172636609c2a495731f923e3cabc88af25a642a4be7975311764f147b0909d22aa203cb8494072ee25802c13c95d12e212645b2982712da55d49ae9455028e58ec0fb81df03c2117cbf28cc3317a4d6c7db8c891d02523457a8709174e36ec6aa8f9f16ea4554b8497912be2383c80491b325664064b3f8f5b299208ac71183211e8157c67f38bb1178e340c66c973b1ebe33ec7b895c11ec257c4b31959725b633dc7fb8ae319c24b8476c5601ac024af28d9c95d236601ec06291e49db345bc666542b92da25944af895b313a25bc4b48edb0bca22f4ad4925d2dc6464ca2a547392da25944ad895f313a46a476d867f0e1217942009473285625a4b718ed928aa60342c1919324ba25ba8c9c7952325609e57a8b75300562768d494e512ba07dc4b884990e1258ec0a382dd30620e0cb908969313a609c9d7953106b20d8c4b7961d081e104cbbc977729c255cc8888f812fd23ed48705827a35225c44ae983112d21fc4a7282dd1db607dc38485e5304e06dcae4935d28aa22f48b0589da35225c44ae983112d21fc4a72849905ba5c841c18edb03ee19fc38485e52c7651cc1ff83fb2856627476c9455301a4d742c195752df606dc0c3818908ee609ca70951d2e964ebc7c08321316201047da95c71ed242347ae548785965004a4354e5a9ca5d5cc27895ea33b52849818ba725b15d5e4af896f30c6257ca7285f312de5d5c4b691a9233a10044ad94591aaa2bd4a7290dd12be17ccb1a95cd12ba07fca4698591ad225bc5f48cd9217e0db45b290fd2d1a36e4c1a97ff198a56145df94e9174e4f9480095eb26f242d4672931319f64c7470c8d032b824e24afa9647289654bc7408ae316ea5e447fe97dd1cad4e2685f8cd929ca17cc5b290fd12be2bd4b1a895b21ba25b48d4919d080225bcb4697ff29d22574c1a958520025734c2c8cc517d24f949bc8ce519f6386468194592bd642d49898d55263a36e41b6935b1912612cb75962f00d201b48f493892e6a0fdc71f575792d660d4c569756a7135df44b74e1985963862b46d68d29c938664b68235080225749ad807f1c324e24b7591a5287247a2b46d8ad2ead4676a72895f12de5df44b453898fba591a971cc7312d232248de92e2ab9b2594a72896f12be17cc73a917129ca25bc4af98ad2ead395e72b95f0afff3b2c33f97ff12da24bc2f995cd1cea25ac830836d046a4984c259389210654249d2919d0a8e413cb468f3f1cf64ec2b71c9690fe262729cdc81112da231437a904d273553964b794e512da618c4af54e592e246a41cf94e52dc65d3485093c8ae9b5b8c2a1895f0cfe5d32a72d6e3235225c44af94e512ca40f48d489712dc6125ca6b503d92d644bc2da903cadc75b8c4b891a9073e52244b7895f0cfe256c4ae935b2bca45d423d81ff00fe534484a91a912b625c4a4496e322ea53444ae807f03fe0e7c23d95e526b6257c33f90cd0bca25bc4af867f1ed25902866d0cd26d14256bc99009201616d484a93c926d25d1c7408f6904da3a54ab98fc90b065a9495e8f872a3545d64b7895f30c65794b719489235210044b8839f12b645d4b718c7517d22bd4b1a91a9291225c44ad895d3062257c4b290dd174e2ec4c038c7d1aaa516474391c32f5e53dc6818dbb286a322438496b319225cc4b69931b24fa3b6c63e85e51a0635a44b7867f19b24d7423391db198645f4bd3903f199a570467085b511ae56a4ba69573243261b473a8f8f115e55e434997cf226145d64b582cf06da08d4bf28467232e53b4ad28e55203149f64ad9489235225c44ae983112be25941cf87090bca10044b7867f1cea16d446b95a92e9a55cc90c986d1f1e3f2445792d30d265f3c9e290a927ea224c92955e5a35252244b8895b12ba4d6cb71839f12de579423d81ff00fe534493e9793201245d44b8895b291246a44ae935b2dc65794a68927d2f264024c2c807f03fe11ec1cf896f272252b42f785f126f65b747298f6904da3a547e48ec122aa3902729c95d26f625c49ad9793201210047ad8e53280649fc74091551ebe3b041188fc90dbe0fdc46b91b105821d2a9c8c97112b652248d4895d26b65b8caf294d124fa5e4c804839f00fe07fc23d848b092260c4200895f0cfe39d49c8935d08be10c49bd923f259e3da41368e950456548c2d78583223e4af4740973caa473e3c7ae8fc90a163f1ca2693492a454b3e804895d00fe07fc7ad8e53259e500c7408f41209e405c7af944d1e7e08c40d0919f24a14e468d4895b12e2257c33f94892dc62574af2935b073e49f4bc9900900fe07fc23d840112de4e4480c8f5b1d2a08ac711964d236241bc80a88d70e125524a458f211f1545d69b89175295a17bc2f8937b2dba3f2476091551c6239028bad1a9291225c44ad895d12be25bc9b8858f26b65e4c804807f03fe11ec33f8e7522ea622c95e90b7209e4e547ae952f259e432c74090191eb63e1c74a951a9c833904a0d55239f0a5cf2a68c95d26b610041cf896b059e0db411a94d1242e4a7c136936d05fe5d84a9180c32ff149f64af95e50bca25bc33f85b511ae56a4ba6927d2ae63f24316863120e157964b891a92912256cb71896f12be57944ad948928b25b8c63a8be915ea58d48d4897112ba60c44af896516ea)) (q (ReplayFast.packedGroup 6 0x55444ad98b32a22257c8d494e5028e25a420088d7256a2044afe8f7d0e1207c4b1d93392dfa08d4c1a9465220a541ca7995f50f1a4f1c9d6868d279a077c9fa91a929ca25b4a3985f32aa23f8c95a881112b662cc7be951112be4ce4b7e8969046a1004a328709220a541cafa878d29e64eb49e3868d279a1a44afe867f11ae07c47b38125237641849bb8f3f29765c94ac786d929cd4fd680c8831115e0fe4ad2903b27ea103c209846b1ee9552e4b5954b306a5004c3795ad02fe5254a36840f0826624c9f353cd828e25a420088d70e1205eca1890191c4620c445783f9236241bc81d88bb279a5cfa882d4730be625b4aa894e523525bf4c1a895b1fc64ad4a888969046a62cc4af867f0802235c384963b290e50048829603234a46c4a778f9326ba5064bb6878f0f1a5f242c18f1b26d55446a39977d12bd62ce4b794e5039646a4a3998b312b625b4aa881f10be660d44b5933912be19fca88896908020db411a9465316a1c5438594ef2bea4184a258f670b063b2c9b58f5b2b1e3e1c8519118b16b46a4a72895b28e662cc2f99835256a257ca88849d2a0e53cc3c693c70d2246a4a72814728e617ccaa881f1039619fc24e95072bea25ac4b4836d12da512c11a840107d20fdc7839537236262d47af971d1d324f0a851c1a526ed53be4b5896d12d208d41b6984b2dd653bc036911caa23257c95a947312da53948d495511fc63df424e98b3102207c42f98f7b0dea47b4a8893bf29e61e34830902d278e160c9b5903b0d1a4bb483990a3141a219c9e588c11eee178ca6f52b592de46a4a72896d256a1c24a3985f32aa23f1c4b58e6f12ba534c0f8807f2c76256c7a08147306a05fc8f998bd12be07849a7977d28e54d3e4b4934f08024d6c7cf9155288e5fe406296f5081e0564ba096e7281e066cc16924b0c96514ab7ad1a926b625b4200955128e653940a383f92dea09b4bc996cca56b51cc7e3896b235262cc95a4fc792de46a4a72896d12b63f1c858955112ba3c1438496fd267207c403f963b1e823a04a3985f3306a257cb8c896906da08d49ad94572baa01b419a91552e021f7aa2bd67f28ae104cb76545792b625748d48fc728e65544a72896d12be42c4b8c896926b60db420096fd0be660d499c81f100fe58ec7a08e81028e59fc8f981e12dda103ca648f9d08ea515c2358f5f26ea6142a69c41329a55bb620096fd2672051c1fc8831203204948e0964920865bb4b8a9114acff25b44b4823508025bf40f8814702f650c480c969b106259fc71f911926ba11ac091912524225322858c3ff08da0dc48585719aefa51ca7e3d4731f8e1e344af878f275a57d433f895b235225b4aa8895d29ca07c4b1d8e8112de5bf42f99835039606f4b8c947312be5df44b7571992d210041b68235268e52449ae97192dfa048cb2496ecae333d7cb47904f2e320fdc3848e991c493f1e4b6955129ca46a4a3985f312ba256cb1d8495091e25bc0e581bd093a4ce40a38fc72dd64d249a3985107c246a2c28c95d30a2613475d8e3eb0a325744b697812ff2614480a964b2382509ac28c96d046661449295211ac960674b0b923caaa325bc4af947312ca3b2c2f99551315a4842aa8c95f28e625948d494e512da1c244ad955112d617ccb1b96f312be5df4a3956f392d210041b6823528ca5bcc4b5896d2c7625740fb8e81276657d4a2596b529224d74c2153b392d625b4b75964b26aa4ecab79c6912a0e53ccb79549192da592ca4856b592da119c9ba8f5f2c96383c1168e90b0ef07dc4b5896d059e47e472f98772d6a383c02096e91d2158deb1b895f2aa225ac4b294e523520b2c9af895f2efa51ca9afc96926be60a2b1bc95f28e6259476585f3235262cc908870912be51cc4b291a929ca58dc4ad955112d625b4b1d81bd125e17cca06923328e65df44af523392d20db411a896d12d210041fb883124664472908c5470a9254cc8415637b1662594765892f0cfe17cc34896370b664184841921126ae1474306938ca06f0e240239036a81b2574b84940d268d416e5ba905aa56b51cc2f9983512dd54ae20095acaaa32594a3996f512dd51cea72896d235225c4a3996fd2aa225aca6b94e512e205fc8d484992c765bf4a95955112d611ec4ad895f028e07c40ef81e12aea118c17182e1256a257403f8f412992534ca319531201657a48d494e5093205fc23d901103e21794a0894552dc6382c80c500baf26402c80c91eb1e1e25a2b71c969117a5b8a9f3d3e7310d51ce4b2895f312a256c8d494e512e212644b6963b028e25740fb947312d6424cbf28467059e11c423b81b7030e062479995a301ee03e480a94632c9608b47cb80411cbe103ca649499251d568e4b598b1045a43ac180830b2b4551ce4b6896512b6257ca39942b28b2627438487f1266a25bc33f85e50b6a22f4ad4925d2cba1df43c087d71f1e20149e38eaf09b25a0c39c873d0e664a549e287972e45516663a91a929ca25c424c8fb712de235c6b49459313a340c6448edb174e2bd4b1a92ff238658ec4ae81f71d0219fc38485e5239e2ef46aa8cd90b6a56a4c24895d26b63edc4b6963b03ee3a044b884990e12051c0db818703123e5c80490192cfe3da4bcd822b1c465c842078413290246c48378f9f22aa5c247af964d26ba118ca2a974b2bbe5a4ac24d7e52aea) (q (ReplayFast.packedGroup 6 0xdb411a969527d95f86c31896d12e25e2c4b590c12aa2119cbf0822d061a43aabf0d8632f1625bc4b6896b21822574bf091e300824eeabf0c96f12ca17949e753bb8e1225942f2955110121b9418e83232ec6463c9dd88d70e954fb64b6896b08ce5b5472a93eca79f19fc9e753ed92da0e7c4b5846706da100411a921729da4064b6793ed05925b1ac2dd2d91f2950de80c95a4a6034c5c670931b26023ad27cdc96b06da4a7abc5c96b12e20b3cc31896d12d65e2c4b78f2f12d208d41b6989512ca16d44b8867f2aa24a7c90b938129da413c7cd94372c56627cc2d87150e261c440f895bb29b65aa4bf093d5039e574c8708f670b06411c7e1922924563e1c91a816f1e555e2e2da95bf30c625b44b589712aa225bc797896906da5e2cabe9380af1725bc2da95bf12e25544abe978b12ca25c44b5896f1e5e25a41b685b530c625b4aa8921730b23e6a867c5b52a92433c85c543792da25a411a836d08ce50da7cdc96d12d208d41b684670dca235c38488090e96611cbeb964b2d9e44d47cd578bb0c625bc2da95bf12e25544abe95a90bca25b44b58f2f12d208d41b685b508ce4a7c90b94ed209e5e2cbe8989f28e250dabc5c5e50b6a19fc37288d70e12202490e978b20ea1d2cafb8f3f288a4a9aabec70910123874abe5437a86e5b3c8e3c0310572495aa1bc969046a4e941d395b1286e471abe8d7d1225a574aa37d3212a5a5aba75ad3212b823ad2adfd86312da25acadf946f2ebe62544b2546f92de25ac4b882d506ba618c4b684671e5e16d44b48235270253b4a3790f8ab7f2574050896f12d625c4c31896d0b6a56fc1cf96e1092e3aa4b7288bd0dfe235c45788332ae66174a3e9788ab7f16d44b582d506ba618c4b684671e5e25a411a938129da51bc87cc96911ae1c24beb98471c7d51be38a834f28de5364c4f90f92b7d4c8e6ae9322a19f433c8c79218a60f08b48755063a5ee57048318f94aa8f551c96c56afa5ee5014b578ff8a0c7418c96c56afad5e4b62a0bd161282e226483a53239aaa4784a3092f525b23e54864d0c91ad24c92c1dcc89261e60eca7b50b399ee42cab99cb7d2e653f967f29322a9433f946bb4ea79d4e4c8a8f0cea71aed4c066738cfca62f339498b52e7a5ce4c02981d2e726054bee6dc92fa9d4736e475152f79b764bdaacbcdbb25f54b666dd8ea2a403413c90051d3a3a64b647fa8b7d20625ccc5d891bf2f5e5acca968ce519f657047538d75178e5a8463e8c912f4e33346708cf72b2e35746b88d8923124784a509303260e53dc85a931326364c94864900321123792704ce0d1c12615446b967d24b551d62339474a0a7414c93c5643ac8662ba7abcf5725ad44e689c9226ad775aec7ae50e7a1ce4102a1bd1f1286d45c68b88970a7034e044b54ed58cfe3b52940d28112d54876349921ca7cb4f944b151af859e46bab2ac39f2ca93b1e7639724a5873b3496150b1891e42c276dcedb12c55d7ebaf8970a93709fca4d53fda7fa2592baad75512c9531e97794c69fbf17e47ef502584c64092addce092b754bbeb5b92eea27b0b2489e58afabaa499c8aa98aeab6f2bd45b28fe712be2b8c7f595b6a22720ccaf19113102a25a4be48ff31f2643b43a6573da0ea3ce47b0568992ba03d401d8f8aae8b235cb0397450e815ab64b289372d5946e6ad795d2aa4f463ca9351f592d231cc8fa53dfac3a1d2a9ddc965126e4eec9ef55139cea544a820d25920823e1c8c791b8b137011c0a5827f313555be6448c752add618ec31896eaa8715247149542a44f489c9175425824a5092c31d86312bd41fe7c3895d26b63d9c4b2907f2d724024740807f26ce4af491e826d04565a24b9e556faade38bc7fd55639df248b28d4d6cf242d4b5e96b8964accb322457a895d2cca55baaa8d551235225ac2f9896f2ac660d28d4c95f235225b4c31896ea35346a4c5989d712b65394765933923d24984aa8896f2efa257a930c969046a519275fc4751d7d3b2e4b7955112be2594765895b316646a41cf93a5224a49848308f6323d201a4b17977d12d15546c5991a912e20e7c4b6895f30c625baab1d8b323520e7cab1896cb0270e7c4b683a90756604aaa2c30b2a89604e9ad8e911f2e25ac4909812a21725bc38488d725e6442c81958b392be25bcc3198b2a4f340947e1570b8e8628543a350f58bbe43d2ad6c26f2b5a5254a644fef9fde1c24b8553b79ec613949db8f5a9e4b3bc479258b392de62cc4ad854312ba46a493c896926b625b420094e52aa207c4b1d807f1e823a044af85490a8e51cc2f998ad205a60d44b5933906da08d484190b1305657d4a99944b29223b2caec967f264d60ae8d494e512da62cc4ad94730be662b4c1a896b210642c493c8969046a0db4aa893390a8625749ad840103e258ec03f8f411d02534c0a3982b2dd646acb17964b00da3d7cb3f83c507924f9a841d27912d225b4a3985f3316662b4c1a896b046a256c1b694e52aa24ce42a38549205a46a4200854303e258ec740895f12ba06f40e59347210657d4a9994911d964c9caec508392d225b411a902d08025bac841921b223a4ad48ee5327ac2e4c9a95ac125203149e64b786f53166257c2a4854724f162ce4b791a929ca25b4c59870912b6554495a881128e607c42f9963b028e54444b484012bfa552c4b694730be6) (ReplayFast.packedGroup 6 0x2e9c5d89807198a58d474391c32f5e4de4a028c89210a57ac85a931312ca473c5de82cf08ce523490281870312568ca3d80c5019208d41168ae3212231cc7488ffd18fa0104b6896912c0a60cc66693c126764cf46aa92c4a1a7434cbc8837b2e11568e4b5895d03ee027c7c595a3008257b2708c96b059e259c4ae81f7013e3a04233895f029205040a28e911c220e9411695ed21d64d5418288d726ca1c548a1964b2c56627a7a3c96f12be3a844b582cf2f16259c4ae81f7013e3d1c8229409008e3e2c7e080c9018a0c3c8485409af16259c4ae81f7013e3d1c822896f1d1a44447c580c9018a4244187830328113d1ebc58f4712ce25bc4af8969117a1bfc0a492469e8f5e2c4b3895d03ee3d1cadd804712d60b3c4b594ed2b4a57b27a3c96b059e25bc746911112d608d41b684672f1625744b381f7013e485ca768f47028a0c34af64f47a08a51ec7c5553d9fce2ec44b28bbd300e473c7fe953caaa32b8c7fe53239aaa4c8abc5d78b2aa21dd47a3920d12bd3d1e7a3896ea41b5e2c90694d7241a55444b7986312da38741cf978b312a150caae942f201d6256c4a8964a8df5a7cb0f946eaeab5e44baa90d2a3c335548f0563195c62574a468af5199e2e9cab7520d92be38744ae978b241a5544a61896926b61dd44b796312ae620243848f112b5e07fc37288d72c86618c4b69129073e19fc7db91b91d1a41d4888914f0bde160c83f95d8a29f5544a61896912da58c4ab9914f0eea423c46b86e50e1225740ff9129291e550c7b4945f278a1e843d1936708f601fcbf7917b2176539c7c3943d213e5dc4b8b9250a41b3874ad795512f1625bc4af8fb71d1a444490655af9c3a5e2c4b789652b5e257c8dcd551126e1dd47db91b92b525f9c746948f10121b948478eed1d4a20cca2f972d0f421e8c76a8f60ab5f25bcaa88965126e5e2cad786e511ae4fec70e955112de44a4c18895ca7f725a49fd975b2ed53876bc58e1d29ae578cc31896d2f16554470e97e312d209944af896f06c216d4ab856bba1c25aeaab8d7e30e121b9446b9571222662a2af1c95f0b6a5e2caa88e1d2bc61c244b7957126a14b16859981d263a4c8a70ed78b2aa238743ba8f4712dd5dae9fd976a9c3b3874c2c92c4a3731c4c38895af2b654b164b7895d1c3a011c4af85b50cfe5e2caa889650bca56bc49b95a9258a46e4afb926b11663cbc7e491551006202cada94071f024a8c9528f571d9240848cd8f7910c22174b034fc9a58a24dc4ae80470eea3e7c3f485492ae63f24b5d86e30f321edc1c48f812b693cbe4af896f2aa25e2cad491b90cfe387479789690b6a5ed4ac488d72ae6581a70ec95f0b6a5544bc588090e12519c4b795f71d1a1b9446b8e1d222241d47de93b5241a25929dad78b2aa21dd440487090fd61fb42da895d276a235c78889372772487480d8f8b203e4bac8cd80fb1ef23b6c8729804af175e2c4af512992e217cc894577da78a5aeabc5d78b2aa2618cbbe896f0f1225ac4b685f32dd625a411a836d1d423b94b2a8401315a4b2471f806d2a115df6bc5977d12dd62b63c4854731593cde4b5945b289562b6c568f36a35710048d5578bb0c625b44b5978b2fc24cdc4b4840124c24f7c4b8839f08ce419411a836d0a8656fc33f95512d621264771957b0f161e1cab394ed2702485c9d6826d07ea0f947ad96cf23ee04947154ee392d625b41cf846712d241942009551101a150c77195152882559c71f870b2d52111421e900720a20494a9356b192e225ac4b682cf2d6138ae8c78e2aa7bf62544b25337aaa25f8440685432f1656fcc31896d12d625c499b93df093247b43c587872a2652b489753dfa66e5e2c4b8986312da25ac16796b0a66f5f84c4a89649eb33d64a359336afc325c4c31896d2f160e7c4b584670cfe2574bf0804727be25a41b68401046a5b54832935b04ce5eacab38e3f202a0b6416b900700da4ccc7288e5524ee10f47278e43219e179492053dfafc261649ef5549857e49ba9efd55110124f7a9f8cd6927e14f7e4b295510bca25744b8986312da25ac33f93df2a92463c0fb9219276239d42d7854721de38a4a2d82cf289555264b293df0cfe5f842f2895d30c625b4aa49036a7bf25c44b582cf12ca17944ae867f27be463c0fb85b524314f7e4b293df0bca19fcc31896d2a925a229efd78b12e22574bf08047082a618c4b6896b08ce4f7cc31896b12da25c4233978b2fc2257402390c12aa25c6cbc589650bca19fc7b9911f0286052cc31896d2fc225acaf38e3b1f815c6ead290d6a7bf397c7998f5ea193355498b933b26364d6499151e1a3c2518497a92d921923fe2860d55112ba5f84023978b30c625b44b595a5218146a64b6839f12d6119c1b68401046a46a2ad2c95d07120c8cbb157e192d625c4167897112d65544404896f0dca618c4b6978b073e119cbf0896906da100411a9065242e4e04ad296cf0e2a00c4a85913527bd5f86bc589712fc2618c4b6896b08ce0e7cb8d849912de5b6ca5693cea0ef048c83b8e6d1cc95f864b8896b059e25744b8986312da5e2c1cf896b08ce5f8471c97e12f1625c424c89650bca4f3c4b74e3992d20db420082352daa485ca7693812b4a5b3c1f2901907ea00ec0188e512a1638e492c57e1aaa220244b7897130c625b4bc5896b08ce42ac38497e112d2))))) (q (q (q (ReplayFast.packedGroup 6 0x5704c5b8e81036a25b46aa809f051e0a4c93197911d4e4bdc7ca92d925ea361c6b496dea56f31d4c1f8ce1199e4adcbb4828b19394fc697b8f9525b24fc497a57f19ad25b7ac1fd59926b242fcb9c983ea56f25b464492b6b16f4c8c4b681892b625c847cb822b1aaa25740fb809f1d0262dc9418d692fe225b4ad8895d03ee027c74095ed08ce11dc18b83212e1247947a08f5f01ee3dbabf8d6df19864c9466692f719c23e54acc92d928925fc295bcccd199e330cbb484672c9653729f7c85b1ad235fc9f7517d9912324466c8b6512be33b46779449217e54043e6965319865d3ca9697a7207e3334ae08ce121925ce496d8b753005476e4b6935d08ce476c661917d2a5a5e9ca028ccd302757046709812a4f733646aa896d2c9649ec6b4973b29ba3cfcbd392bd207e192cae093232dbe56649928ce125ee33347ca8cc325b24adcbf8d7f125e93dbeae7964aa71753649c555df92ba2ef44b2809f0e12235c37289370eea202474697e72e5a44447c580f32bbe47247b796ad202a0c64181977524a94726372895d101224dc3ba972d013e3a348888f8b01e6594cb4f88d720121c2483a91c912da473c57a8fe72c6a3a1ca2197af1912605c6aa948d28164fe47c08c752ec631f41c1831d1922340caf68b752f4e5fdc6618ae32c624c5497497fb267e4c6cc0a90b326454ea632293a8a6134c24acf96eeb0836104b98959fa37a567a708d78b12ba259c0fb809f12d63844814814709324f4482293ff20f257a40f194ad03122594755844f0882113421d915123e2477c4b788311e4e257cad4858f122257fcc5094f50f1e1e347b195e730ad3c9e4b693d31e4d4546708978b12ce257404f849927fe3aac0c481f72052257c4b7915120ca22f4708978b12ce257404f849927fe3aac226896b03ee40a40c4896f22a225b438494bf08761104227814720f225948e7904503c64f444af95a911ae20c445785b9232241848f3883111ae25b4799870912ba07dc04f8e81125e051c4b588090dca3a347e28ff10a423cdca2d911129be5dc475e8f5f30ee3e2c735905501f253228f3ccd923ce103c20983eb252e08b4ad398b10082031c92d51e79ad22dd44ae8967013e07dc814849927fe062483291bd1aaa25b4740896b217e32240a39079177a2bd45b28fe722e62e9c662895f291a2fac8f38e3730ee5054639835d18fa2b8c68197b32306588497291d3199a4cf48599176a2bb104c8f34f2792d63e7494b822d316203140649090a2ef357c9a15151af16259c04f849927fe10ec227896b03ee051c83c8965295a4114af4895f0b1e45448bb94f5209e3c9c3218649104224444af858f1ef6231437f915d2276136c77590f524593c9e4b4935b06da3c9c7cb513ba6fe44ec9f44eab9c225e2c4b3895d013e25ac0fb902909324ffc0c48147208a3aacbdd55a392ba027c1be80f92b213aae8f8895d008e10540f18499028e07dc04f93e130be0e24063989b1e06443412283f9235e0ac4755974aaf775e2c4b38e1112ba027c24c93ff031207dc0a39045205225acbdd896d08ce0b3cad180c5018e51ec1169604a0cb25b41cf896b08ce25a49ad836d203241948039288b027566499157bb92de3844bc5896712ba027c4b581f7205212649ff8189028e41e44b294ad208a57a44af858f059e5eec4b4935b06da4064c098f97116e235c9b6822920de257c2c78709103e4bcc7bf8f231dd61d1c77995629e474fa47918fa126ba3b7abddc96b217e2bd4bc5895d16ca3f9c7088967013e12649ff9173198a58d474381472f764e9c9bc8beb291a257c46281f720f225bc8228ba71d0252b4af4941319122b8ca9e5413999a5fec81481890dea483caf590b5262a0b3c87f858f12ca235c40f8edd19b23384c0e8f891ad24bcc99094130b723d1c4ae895f118a259c04f896b03ee40a424c93ff03121bd40a3907912ca52b482295e91ed21aecad398b126b60314063902328ea58127a3d5b31df63bac3aa84db206645547a3896b059e119cad180c501924a7c7164f479aa65b7c6c395971ff24b648c48d831ae23574acc8f471a05504ebc589671c22051c4ae81f7013e126483c896512de235c979881f12be23144b582cf0b1e4ffca5690452bd2504c7788f9309b251d49f4914b1f42413cb028f69075256cc8af85072dad3d1e1ae8f469df725ac167947527d23e848278efd0a0e3bec9bf8f612c2a621489c560592d60b3c4b3895d013e12649ff818903ee051c82290292b4e62c4020925b01920fc4939960525613b7646b89652b521bd4af4893710121b9476e90750a4247347f085071cfd3b7645b88d70dca43c47f491911dba504a7a3d35306a947368e68fa10c8e4fe271bd35b1c6d3846708896d12de257c3848e489c2325acbc5895f12ce25bc7508e1102fe235cb6c93a52ccd3846bc5895d12d60b3c2338f3312ce07dc04f8e8112de38448228f47008e0e2481b93e11f823d7ca3d80c700f6383c1168f03055a5fca7a3cf4719b225ac85f8cc52f162fac57a963512ba2d947f38e8723865ebc842896703ee027c4b78e11208a2e9c5d898072bd642d498981e327a235a47408d8f12be4de438494051d22126c2498e491a06355498d95c12dbe4c9497b8ff925b24bd48698d869d2325ac85f978b17d62bd44ae8b651fce259c0fb809f208a) (ReplayFast.packedGroup 6 0x61040c481871d02363cad486ff117a4584768974928aa191ca808d5512264af498a91932ef6418c323978b12ba257c4b488bd1c22259c0fb83a5295262c48c897eb01f6145c8345063a0c60b7416790091a06330c7b1931b199a5f9cbfd8cd93025418e4b4988912ca25743f886ff117a4584a2a89131ad256a46448d8f1da2459c8c986470a1a235c63991bd22be5cb4c4f96812116418cbf585172f3e340c3cd92ad250e1f6c43680fb1d6641aa834c79b20d14e2ebc5895d12be38444b3809f03ee4adc82295e920f2259490294ad27522bd45b28fe7241e2facb1a8e87174e510cbd7983b19122ec4c0398173082473c0c48187177a3a044b7948d2716340cc45844f21ee0b8416790090896330c7b1935b008200bc9bc8d8f2bbe3c0c57195a91aaa54f47fe97e7199a5b4466c8c7f262e338481f931b2b824c8cacc983f2e760a34148964ab117622c8e4978b12ce25740fb92b7240a06249ad910d12de061c80c88d72b4e027c83c8965208a078c708895f311238dc11592f1081e104cae397212e965474a0e906f22220dec7a083692e160c1cb19588ba3922574bc5896703ee4adc902818726b6569c7b4818912de235ca56809f20f2259482281e32bd24f44708895f0e124bc4c45895d26b6443480c84011c6e08acb90840f0826571c8d894c92e9641bc1619692b11725b4490881f2e92622cc2b4f2592be163c490881f116e3c92b19c75724dd4726bc5896712ba07dc95b9205030e06249c58d0312be384404f90452bd241e44b294ad27522bd45b28fe7241e2facb1a8e87174e510cbd7983b19122ec4c0398173082473c5de8e8112de52346c78ea12b52577c4b68d55239216e4bf38cd92c663834c5880f32f222b8ca9e8ffd26125b4498b8c7f263640fcae08ea725ee3e5496c92f52fe2361ab19caf52f1625745b2895f23922dd4c018e1112de259c0fb809f256e41e44b290452bd24814a5693a92b5216e4bf38cd92bbe35547508d8f030e06249c58d031fce483c5f596351d0e2e9ca2197af307632245d89807302e61048e78bbd291a58ccbc5895d12be47242dc896703ee027c95b907912ca25bc9028af516ca384482295e9295a4ea4ad497e719b2577c6aa8fe7241e2facb1a8e87174e510cbd7983b19122ec4c0398173082473c5de948d27e24c245718ffd2da231fc81f92632f16259c4ae81f7256e48140c381892716340c708896f013e41e44b2895f208a57a4a5693a92b5247242dc97e717d652345b28c89174e3e3c57a8b751f2e3da4ad987f127e23f9cb1a8e8728865ebc5d89807302e473c5de8ae31ffa5b4463f903f2b82142caef896d045656c466c8ea11b1e483cc1d98411d0262dc1489722ac6731d463e96d32c664c6c81f95c126462b8ca10cffd2ade5084c1f5723ae463f9cb1a8e87174e510cbd78c89302e4c2466c896d2752473ca468ffd2da231fc648927b26ba119c6618f3d199a598c670910321914fc657a8ae32a794726bc5895d12be38444b3809f03ee25bc95b90452bd24814a5695df1aaa25b483c89652b523a846c7818703124e2c68193a915ea2d947f3920f17d658d47438ba728865ebcc1d8c891762601cc0b9841239e2ef4740948d23923d8c70698b101e65e44571953d1ffa5b4463f93f112be235c82f53f198ea5f9c81f96d3263a570475393f0a3935e2c4ae895f1c22259c04f81f712de4adc82295e9240a52b4aef8d5512da3a846c7818703124e2c681907912ca4ea457a8b651fce483c5f596351d0e2e9ca2197af307632245d89807302e61045de81e327a23a04ad89721239233648be896f11ae417c4af517d98ea31f4b698c91263645f48ed92b108ee35a4ac19206afcf3e3c38488d70dca24dc40497e72e5a41d4a058f610a423cecb5d5263a62e4c72903d0d320c5577e38488d72286622c9b89190a56f5e2c4b3896f12be051c0a488d70e124adcbc5896712ba027c0fb95df240e07840f1895f12de051c0a488d7028205148048709228635544b68d8f1d022bd45b28fe7241e2facb1a8e87174e510cbd7983b1762322475096ab08ee11c423d8d692b06601cc0b984124c6257404f838323664e2a931cd032ec6434c831905f18e94ade4b488bd114d418ec0b8c7d2da6324498d97a7264240fc83150d3a1a62572bb1ce8d06460c748889762abbf25bcbc58967028e257c0a488d72bbe417c4b4572d8dca2024b9655dfaf16259c0a28f9702fe2bd44ae8b651fce483c5f596351d0e027c0fb8ba728865ebcc1d8c8922e6605cc208189295a25bc0a3895f0292235c0a08709228635544b68d8f1d023844a46822b1d42577c66c938b1a064adc769950122ce4c4c571931b2a7a4c24a0295c11d4e4fc295bd78b12ce25740a081892716340c5f581f712be2d947088ba712de05140a38d8f0292235c8048709228652b457a8fe722e605fc90796351d0e510cbd7983b1912605cc208f9712da08ac75095df19b225948e795b1177a3554a468ae32a7a3ff498496d1262e31fc98d903f2b824c8cc5b92b72f16259c0a281471b1e0504804896f12ba257c0a488d7013e1c248a18ea117d607dc5b28e11174e52b457a8fe722e605fc0c4920f2c6a3a1ca2197af30763224c0b98411f2e25b411595df19b24e2c681948d15c654f46aa9309262e4c6c4b291cf177a3ff4b688c7f207e)) (q (ReplayFast.packedGroup 6 0x5f0463a8ae32b6e57a44f88eb5208a1b940a281572e8a41d4b3b90c50a163bfc9ae8f7130455f065d3870912be39246aa896d2c0e4e94750978b12ce25740fb809f1d02340c6c78b65291a2bd45f597db1f3e31d457195b71d6a1b94746974520ea590c888850b1dfe3d7cbe08f710622539c9559056af03259423d895d2f2645544049781201249faa41d78b12ce25740fb809f1d02483c24c849b0e12340c6c7848d092626dc7088b6512be523457a8beb239e520c9e890452bd22e9c4b788d71d423924b03896d1aaa4e948698fbd20ba1e0484588bd18ea2b8ca6396a11ad23ad282ed78b12ba257c708920f12ce126424d81f7013e520c82295e912de3ef466c8e8127a2123424987091c9225b486988d72c0e20cc9d28d551d422bd4b1a8b651fce3a1c5f58ba71fba510cbd7983b239e340c6c789b719125234be78ae3298e5a84c0b98411ad23ad463a91bd266a5ec445e97db20ba2dd4845880f1e32142ca5a92dd22de4c249808ccd199e330c8c196d9177952d65c28b87296a178cb044eb5ac6a3f9c7438fdd28865ebcc1d8c89302e3ad27ded5a90e1220247de86e51d1a5d1477085e927525f9aa41d78b12ce05248e7895d03ee027c740920f0932126c3848d031b1e26dc6448e1115ea58d45b28fe71d0e257ca468beb174e510c5d88fdd2f5e60eca418cd92ec625b46aa896f11ae3a84ad4989f20be611c63a96b32b0e17342e48ae31fd62e1cbef98412da631f498d92b72b8247846ae97090f023e3c71a87d723b24444a238b75177a54f4a105709af16259c907849b1a062fac57a895d291a2d9470889b703ee027c7408ba729065d8c4b6895f09321c244b78ea10292235cc238c891fce58d474394432f5e417c63a96b32b0e2b8c5d88feb313e17245c397df18fa4adcae08d551fba60ecc2096d326361a1445d8d8f2f9e5c2440794b320f15c2638488d72c0e3a846c78d692dbe4c9497b8ff925b24bd46c38d7f22ce216c83a558799125e2c5f58af512ba2d947f396351d0e2e9ca2197af12ce483c24c814912be26dc24d87092ec625bc46b905f18ea5accc238ea11aaa25b4a418fdd3076473c0fb809f1d02340c6c78e11291a561c3c08e3522aa5c24bc88ae3298e5a84c2096d318fa4c6c95b95c120f1561e644978b17d62bd44ae8b651fce58d47438ba728865ebc4b3920f093205244af89b70926123424d87092ec625bc46b905f18ea5accc238ea11aaa25b4a418fdd307606e48e781f7013e3a046818d8f1c22523457194c72d426104b698c7d2636561c3fa92b72b825d3c8aa97092f223a9c97b8ff925b24bd46c38d692dbd5d3e681978b17d62bd44ae948d12ce07dc04f8e81174e3a840a4870911ae611c6448fe72c6a3a1ca2197af20be31d4b59960715c6473ca6396a118fa4adcae08fdd30766104b69931b1b1e3e7c6b4974f2dbe17a4992974525ee216c7fc8d7f2a8d5d3e6488ae319b25e2c4b38145028225740fb809f1d02523457a8beb27525d3c70d80f3268e53747c5928d19865e9ca9681531c8e333491d90d326015d3e6488ba72f224c8497b8ff925b24bd46c396df2b8240fca9e97a72cee5d3cbc6969f26ba14348ea558799125e2c4b3920f093205244ae895f136e124c246849b0e125d8c4b788d720be31d48e78beb15ea52345b28ba715c6531cb508c7d1922355468194831fce58d474394432f5e3f74c1d96b330825b4c98d98471d4225b40a2814103ee027c7408d8f0fd24554b8497911ad24c8497b8ff925b24bd46c396df2b8240fca9e97a72cee55b4ac397d4a0f33a9c97b8ff925b24bd46c38d692dbd38d66448fe72c6a3a1ca2197af2d661c2446b96071d423f74c1d8d031b1e3e7cba2885b15c635a46bf94c72d423ad6c2096d318fa4c6c75a92b79912324466c8fe72c6a3a1ca2197af207e54f4bd396d92e9e330ca8092b6aec75e2c4b3895f241e12643848e4912dd520ebc58967028205148048149241e126424d8709136e38444ae895f03ee1dd44048fbd12de235ca4186e51d1a5d14ad49763308e415c770850b0bd25f9c9ae8e34a56f4de4a02520f9912384457a96352f1625745b28fe71d0e257c4b381f7013e52345f5920f174e510c5d897af307625bc74092b727a2411483c92052bd2078c4b28bbd300e52b48e7981730824ea49c5896918e647d4c4487f118fa458437f93d91aaa5cb466c96d3207e4c748c9844f13a20b74167915d1a06330c86995c1199a3a9c5718ce11ffa5b44c19933b26b23574b7194a128c23b44acb95011ff24d049a292d8ae5b1b9449b877510125cb4a0b53d992d25d2446293d928d1464ebc5895d12be25bc708938b12d262248b0839f12ce07dc95b92050312061c5f58af516ca3f9c04f8ba7176241e4c0396351d0e510cbd78c89302e47d49848c7318fa4114af48965295a4ea4907983b3082473c5de93d11d025234ad488bd2dc64bc4768974928aa5c846b4950122ce35549ae919322be4c54958972d08ee336481f931d264259ac68195c12dbe361cacb8ff925b246246c18d711aba56646708ccf30665544b68566b813e0e0c9a9961307f6103cb355161af162fac57a895d16ca3f9c4b3809f03ee2e9c5d892b720f2601cb1a8e8728865ebc6449817271647d49848e1112d21fc44af896f31124114af48965240a52b49d4920f3076) (q (ReplayFast.packedGroup 6 0xfe4a64910f27a15b164b492e3209a545c98a90d92956463c7c38b75315645cc8fa8ccd2ff657047c493212d8a0714887822d21d60c341828cd926ca3384acc97b71b0e565cb8792f4ad8b25ac6b4896f21fe42fcbc58beb1d1e259c5d392ff23865ebc66292e32fca62ac8b991f5199a5fec5de8965239e4b9c982983b216a4c54ae08f89264225a4a56963511ae1c2484997f51022413486c8b6520624b6cb689833267a5664bdb8d872b2e4bd48c48d8f1b06051c6b895d71abe3b74b62570f9b1e42c41f5970ea983259440888d70e124564826951720e6436428c94c1250d39de45b847712d61c244b782cf2f16259c055835d2d02627c9a990b127a25254b09983ca4032d94b5b57d992d63e74a4c926c9c5313948ec561387f6518c1bb9612a99f06240c394ce9d9b14f47668e292fb2480473b4e8f96ca3fd278fcb652d6d60264b298091e3e3a3a901c519240556ae2c7978b12ce05fc4b289b7295a58d428e8efd293a4aa4aeb943b1dd256aaa19d4332a5160263239808b0cb56a4ae9919130c9471e8e38968af5b2efca7497ad2e6d47b68f692470b7238a2c4fc1470292627a942c96528f2619488893e9255a4a14b0e97c69f831a3c34c897ca69715049a5518b92da20a48c55037a312565a907c5b128fe47b2a87c5412a1d616e2f485e72ece46442729478ab2f565cc2d4eef8e12392277acef51dde48b2c32d47f30c938461b094d906a958d6bc58beb12ce257457a948d013e07dcb1a895f16ca3f9c7438e11241e011c4b78e8130b240dc7e08965177a470c84291cf2b524bc4bd7921512d231cc45e87f10dfe6224a7b979127c2126424d89b7313e363c68185b922423e3c82297db2bd22e9c5718bb11ffa601cb688c7d1fda441cb9898711aaa5b4c37f88bd313e16e4c44896525e256a480692cd274a235cb0356d3ada640fc98d95c11d4e4bdc7fc92d925ea361c6b496dea7c35e2c4ae895f12de384490a89693112483c4b3809f30b2259497881f71f8201ec9f080f72b46617c80e95b1208a031c9d4841523e20e7c1fc989b28c64024b9053a9af1625744af8e1112de483cc2c8965242a259c04f89690fe21bfc0fb95b1208a57a490294ad2752589c4b488bd0b1e248440f93db2e92572ab13cd5518e62fac57a8b651fce2e9c5d8980718fa473c5de948d27c22b8c7fe96d11fda58d474391c32f5e441cb138d03210a53dcb9890371d026224bc892f101f6363cae18e632dc5570eb69903f2b823e2475392f71f2a4b6497a8d871ad25b7ac38c969103e4f6cba49870ab635e2c5f58af52c6a25745b28fe7241e61648428e8723865ebc90a8c7329ee259c04f81f7174e2ec4c038c7d220e5cc480e985f206e3a044af896f1c2225a4c4497910dfe1fc445e896525e23f0403d93e101ee0e24023948d028e0514a7895b120123da4b9095c31aaa50fc907978b12ce257404f81f71f8201ec80e81452012257c4b78e11242a25a4c4495b130b2259497893e101f60e2402395a51cc64acca5696ad2dc550fe66c96d3287e0914c1b94332c264f14208986aa87f340c98d8d8f16ca3f9c5d38bb1300e58d474391c32f5e31cc63e910712be25a45de89651ad24c8497b8f9525b24bd46c396df2b8250fc5d391cf16ca5c44b688ae31ff950fea02943f2a01570e4b48921103e570c9ed97672d1548564ae920f2f16259c04f81f71f8201ecc2c896512de38444af95bb242a12648b190452bd24a64bc58beb15ea58d44ae8b651fce3a1c907985923865ebc842896703ee027c4af896f1f8201ecadd92150932458c8228ba71762601caf58965239e2ef4a4693e115c63ff4b688c7f220e5cc406380c5019257a424684932f6a340c8e88e1125e203dc81b8e812b46011c86197912b62383cb9d9005202a08c412188d72d8622dcb12908aad873554b618cc32a5a4c5498d92570932363c4db8d03117a422c3c097db1ad24b349908cd92d5d495e92b84072b9e503c926529992da163c49088b7103e5d24b12929930ad5b0e23396c2a59b569418a87b5259a4ae49ae9280a2c70504861896d11ae207cb815215af16259c90795bb12ba027c0fb8fc100f661644b2896f1c22257c80e90c31f8625b47b4858f124222dc40f88d7242a4f148b19703115641147c895e91e4940764b38141030e4812923c8bd0dfe491a792c95f2c4a46447925627830e257402381f7013e0e14b13901d241656440649818a41f384457a96352f1625745b28fe71d0e4c0c4af896703ee027ca468beb1912483c24c849b136e363c6818709290625a463991bd266a530c45e931116ea4c3c66c8e8112de235c7508e49313e422c9a68d5522421e0428590452f9e5f6cbd88ae32bd2203cbc08f1925de2e9ca5a93a9237e5f4c96e96e32f5e605cc208c7d2da647d4c198ed1263640fc66795012b825e1c8f054839c225e2c4b3920f0932126c384895d013e26dca4181f712ca01fc7a0848d1d0211ec249895f12de39244b697551aaa60e4b0393a51d4235a45df8d031b1e2d94a468af517d62e9c91f87750f02422c45e8ae32b6e31d475a523f974e3844bc58967241e126424d870912ba027c4db94832f023e7c0fb896500fe3d042468e8108f6124c4af896f1c9225b4baa8d553072581c9d28ea1247e5ae40918d692f262efc6818d8f16ca523457a8beb2fb6) (ReplayFast.packedGroup 6 0xabc1568e5f1f524d547c38f6b29564a42a52d78b12ce25ac79c896f103e235cb8197e5299e25a437f8189030e4f44a5294a723e20fe49e9955eae07051cb814f3992de2594ad4896b2f163a3cb1a8beb12ce235c79c84990936340c40887091c92581c4b68833212651fcb4b8d692fea1f8c9df87091c9225b44b582cf2692512cbfa846711ae581c4198d551022363c5de8965239e4b9c85f8cc51f3608d490b904f061a0cdc5d38cd925fe470cbd79305307642d4989931b1cee17a4bb3985b23226194b3884e528ce5f5c87c87932066409ca48932f1e8a44f43b84e77991239dcc198c752d6651ba9dfc969209a22f43fb985b277e4364845868f0d3227ac77e91591fc24ab4a8b886d30664bb47a7944c9e7325bc46b896512d60b3cbc58e8f2c6a259c40887091e7225b440f858f293a25a482690752a5e02ac0538d031dde354c4b590bf198a259c5d392ff23862ef44b291cf25ce2facbd79305307642d49719315263625b445b881f12d245e43848811209a4fa42c788d72b520b3ca568f971ed24f5c7b48709102225a4826881f21fe235c4b295a912d60b3c85f8cc52fea10acb6b8d69285a4c847868b75315645cc8fa8ccd2ff65704b6f8d872b2e46246c18d711aba56646708cd92e4e576a9ebd2b926ba4f5c954850723223e32777d57525663bbca8697f5231e616c86c507592ca25bc79c896d116e207ca4e896922f21c24b1a8811209a4fa42c7978b12ce41d44b2896f1e7225b445b881f293a25a48bc87092c6a204482693e90b1e25ac167978b12ce52b48a594ad12ca25bc79c896d116e207ca4e896922f21c24b1a8811209a4fa4bc589672446235cbfa90d92dae1a3c34c989f115e575cb9595e912323e84839850722b5452e95c935d2a1a4f5c8a5972b028e5f1283ad575257e4c34a86985b2295456e3a586df2321527679c896d116e163c4b7881f2c6a20444b5978b12ce235c4b282cf293a54bc04f915b12ce029c4b688b7103e1c24408896b11ae259416794ad1f2e3da4114907512d608a41b68709059e10ac8b583051c46392283ad2b926ba4e6472491b7115e388c8c8906f1dfa41d49f4944ca2b74acc98697f5245e456c777918f1c9a442c7dc84e30d0e5b5c7859568a93b25ac1b68f3912da22dc2c7896f103e1c24b1a88112f16259c8d78965059e527479c896d116e163c4b7881f0e1258d440888d712ca56a44b582cf2f16259ca5691572f16259c0c481871e7225b445b858f12de207c3849635102225ac46b89652b520b3cbfa842b22b63924c4f90192d0a5b5cb9e84e3213a41bc819947f26da3bdca90935b1f2d455e95c935d273248bc443989f2e564dfc8ab9075213a619477c8ef310ce51fc28e95ab245a5e64304886325595276aba92b3257e4c34232847703c25274ab5922f209e4f14444926d2fb20cbc18595ef1f463924c4f9117081e0fe49249019058a44fc8219033023e5962777c9671dde051c9024fb9910622049018fb8ae572594323938f25f3452caeb57c5916e207c46b89652f8a5c0c8c895d725f15a16a56896b06da25b44b282cf2c6a5e2c4b38647271e52acaeb95e91f42413cb4291391f2e219c74495389e731c24b1a881112d65e2c4b3896f11ae46bc4b295a9059e5f948498467295a061c0c497f508ee3ce4419947f2e5658d44b789652b523ce4419947f103e35544b5978b12ce424cbfa97e50312061ca568d6908ce1c246628e8f174e4bfc8e18bbd239e4b9c5f597af260a60ec85a88d7059e42fc7cd836d242e413c036830d066e0c0466c8e112626340c98d98331a0625ac11a8d551022322466287e31cee31d4b59943728dd5cae4b4904d117a4364347869913d63f84a8b8647295621b43a58ec72e561d4c3a895b30a0e4a1ca2683371e9e3d0c8759035278a08b4953910f29e21f8cbf593d126a6229ac19c9650a32191c9c794ab250e21b4b954e7790222594826871f0fee43643a5869913d621b48ac92ac9e7325ac16784671e665e2c4b3909308ee5fd4bf28187295a1c24b1a8811198a3a3c5d392ff23862ef44b291cf25ce2facbd79305307642d44b788d7235e42fc79c97a11e1a39dc6aa983312d60b3c384896f11ae5e2c4b390932fca061c1b68235242e0c148d4910f1c46581a8d4c96b2f16259c84982cf06da485c1828f9b00da08d473b97e50312061c384896f11ae581c0a39019235251dcae3583392d24b8c826931527d243648c789eb16ea4ab4c558f8722e647d466697fb263a60cc05581c5221e340c11695c121d60c341828cd925063384acc970f264560ce4b590bf198a5e2c74792ff23862ef44b291cf25ce2facbd79305307642d497193151aaa2dd4c55917323ea3334bfd931d12d246f445e8c7312ce06240c38d690e1225bc46b8c8916ca581cc4f93d115c640c496d96d130664cf4c0e96df264a4d4c681959923464d0499d92e919b257147465353a1620b3c1ae9353292a584ca649530a86f363c20094369c2302ac7084e7792d60b3c2338f330e1225bc46b96352f16259c84997f51e723c3423b97e50312061ca568d69102233147478ba725fe470c5de8965239e4b9c5f597af260a60ec85a91af217e43fc8ad8e771a065b14bc5896712d646bc84997e5030e06244b788b7059e1c241b68235242e0cbc1829681313e100485890191c46)))) (q (q (ReplayFast.packedGroup 6 0x471c8d788d712dd46bebc5896712d646bca67849323f2424cbfa8d690936340c24c8d8f091a3ce44b789652b5242fc6628e8f2c6a2fac45e86ff248e5c14c4f908b269a22b42dc8d551eca14f428e85e916ea62ac743908523865ebc70a978b17d63a3c4b3896b235e47e45ba98ab1d0e470cbd7908521265fd46b4846712ca0b3c85f8cc52c6a3db432394ab2bb63ea4afc8f8719b23cacaf790eb046a31cca7b90b526264c6c99092f71ff24b6497a8d872dbe5704a028ee7300e2e9c5d84e159c2a31cca7b90b526aa587c98a931b26424bdc7fc92d925ea361cb6f95c1280a336440691eca38f25a4a76957706da08d401f82b90062471c90b84072bde4a5c0809244ac3f25ac23382cf2c3d4d566398ee7300e2e9c5d84e1592d6119c167978b12ce55dc1b68235007e0ae401892172bde439c922841102024a5ab0fcd7d1afe587c85e83d11c2a512c26d9355269248928fccb85170e05cc8fc54cf92d65e2c4b38f39235e3a3c5de8965239e4b9c16790bf198a25bcb1a8beb174e4bfc8e197af260a533c4b68d5321fe207c2c788b7257255d4959930d1ad21194bfa84772ad64e6491793c5110e2224b0c93dd11ae25ba9eed703240a07dc0f58af327ba25a463a97b52f2e53dc6818f0d216a53146c78b7521ba2ec4c038ee718fa4c5498d932125ee3e5496c92f51b0e5b7cae097fb199a5dfcb6092daa98b25a4a62896b06da6244bb9950b2fb23e741bc80c324dd4f760fb918f12da207cb8188b70b1e48bc44188812732259472695a924465434a3f93dd03ee463c4b2851d0bd260249ce95f8a7bb3d748c8947911564f7488884150a32480c87388071eb2429295cd4cf12da22dc2c7896f103e25acbc589672c6a259479c8e4d2b520b3ca56818703124ae4662978b1d1e25ac4b38ba725fe470c5de8965239e4b9c5f597af260a062479c818720a631cca7b90b512de533c4b688b7103e25a48bc94331a0652b487f8d53059e42fcb1a842b1ad2529404f81bf221e2bcc7b4942d250a5e847868cd926264c6c9908ae3240245cc7738c7d280a5704b6f8d87206e360c6b88d5d2b3233846668fed2da24b6c5ba8f82a94b5e2c4b3896b1e72533c4b6896f103e2e9c0c4818720a65294b818d69085611dcbfa8cc51d1e4bfc8e18bbd12ca473c9738beb2f5e4c1463994f7216a22dc4b491790dfe50cc68194ad0b1e43fc6a991af2b520b3c85f963527a23b348f8841507f2598c37f90f11fd251fc2dc9866acc73364989931b2642598cbc593d112ca25ac167963512ce1464323938f295657e4aeb8f872bd2078c7958fa12bde3ab4827949924e5598e5ba8d6912ce061c4b581892866340c639896d21fe354c85f8cc52cc625b44b582cf2dae31cc5f583352ca62d94c55917318fa3fb4b68960d25b55b5e87593c52462408c9bf5663999a3384acc8d5d1ae2360c81b8d872dbe5704a028ee722e662acb3196d69d9b35a421584770dfe340ca56896f21fe56a44b582cf217e5e2c7479635228616e47f48cd926264c6c9908ecd170e39a4bca96632b26170482193e92932583c7d052b9a0a650cc95c896926ba54348c686ff24464a6ca3f93c51102220c956970325f2029cc089143232214748eb937f09b660949c6944d0d1e3f0477e9397100e1f9a8ebc6470a0e513297cc96924461bfc45b89651c9a5cac9bf84db30ca609428e92f89c9b1a644098e4ca5f3259497c938cb04b60944b452ad92d2488c37f88b712ca235442f886129564dfc26d98650a3a4ab4c12c643304a4e5c8eb54a591ae25ba942d7f50dfe2594ad485231fd23b142dc9284a99f5e2c747896b12ce2e9c4b28f3912de56a416796352fca424c23381870312533c799943312d2340ca52977d19b239cc04f80a7221e2bccaf3822d1b1e43ac19a945d1aaa331497f91c3177a25948e792e717d65ebc9828c7329ee42d44b590bf26264c6c5ba98ab16ca45ccc018ee718fa4b6ca274e73a94a3554bc5896712d65f940c38f39031250cc6818cc51d1e2e9c97f91c3177a25948e792e717d65ebc98294cf18e653dc85a90bf2c6a25bcad4909312d25df466c9313263639cc37f88bd08ee35a423391af059e451c4b5978b12ce533c4b488bd030e0624a198d0318e60b3c2338f332fea52b46b490bf198a25bc7479635028e0524a788d8f115608b4875830d066a3364a2e931326363ea499092f71f2a4b6497a8d872dbe5704a028ee722e62dd4c555147a7a2451cbc593d108ee5fd4a56896b08ce2594167963512ce191c9c795d730ea078c2089861252e3e74a4c8379045a42447cb80cb018a56f4152926ea28f451c8fc93211d9a47c485895e727a656f4c3092971f3a52647c98379278a424491080c32a91513ea0296d12b823fb4a2793229d9b25ac85f8cc51b1e4bdc7ca92d925ea361cb6f95c1280a3b9c8b98b7531555df6a56896b08ce0b3c291830d21d608b47cb8f632efa3b3487051f992d60b3c73497952b2652648fc577d8dfe148c1868ecd2efa43aa8a3d14712d53ea66bf961f10ba52aa739c8d712dd4c1e43094aaa28f451cb0f949928953fa6291830d1d9a3fa2c3ad4ad12d6119c4b282cf231e27acaeb92ad03c63e1cc3a8f2b008a57bc9838f96a94b25bc40f896b2f16259c79c97e521265fd40c394ad08ce58d446b9703294a06fc8878e73045a) (ReplayFast.packedGroup 6 0x6240c38f9729e23d8c0178f5d1e0644449614fadaf523eb438491912a1e56ca86cc96f11ae2594c0796352f16259c16790d9093242ac1cf958d030e0624bfa88112f52571c99a904cab8f25a411a840120324984ae391e320de3da47639728a1b325bc46b89652b52603cb1a978b12ce1c24408981f0e1225bc46b90d9274a581a86cd78b12ce58d44b7980f21b225a44b297a9228620443848e4d11ae56a484997e52fea52b4a2a9471117627ec8cb91591e7e4af4af485cd1c523da43be88332ea65e2c4b38189030e52b44b29635221e3e5ca788f632bae3d7484e97cca8ab2594bd488d72115607e24d8f9f2c0e3f86419947e9c5356a4ad9947f1c51450e38488d726e246448a150d992ca5ea446b88bd211541363848811209a259472688d721265f94bfa94ad21b21a3c4f58fe1303e1434a2a891b0f3e5302c07d78b301e533c4b3817f2cf24e944b788d72ccd533ec0794cf12ca25bca5f839f1d4152fea5f896ca99f25acbc58967299e2594c0793a5059e25bc46b870921fe25b4b818e49271a48140fc81eb2a6a0ea41d5910f257e078cab5978b12ce25bc4b5870912da3924c0783a90756443c95f88d7274a5c0c86a92f3082a0fc490281f7231e22dc2c7963510223934ad482cf24464434887896b1f863d9484c8069276e5434aa2510da21a25b44088e4d1f26032c06691391f7251fc9c987d321bd4436ade910d1eca42649db8f810dbe543435d93931dea611486b8f4d30d23d844408fb906360c84a3587d323f64444c3c556b92d23f0c84c80692a8a4d74230956b278a5312a9ac96f11ae603c9d287092c0d5516aa290d6a71b5e2c4b3896f12d6533c38490ff12da392446b980f274a5c0c45b89652b520b3cb1a94ad030e062421a938d07e210541d4910d221e3f0c7b18045293656f44b49535271e426c36f86bb2046582a9c6c96f301e4e949c6509ba71e3e4c4b4881112ca5e2ca3f8f5d0a3a426c9fb902b1dd238b4065943aaa6b25ac167918f2bae397c06580cd2a694e3638488d72c0d43fe384896f11ae603c9d2839f2c0d533e4b789652b52473c5de980f274a25ac16790bf198a5e2c747963517d6259c64488d7299e25b46a990ff0b1e22dc38497031c924e344b48c7506da53ec8de9205231e07dc579968107e20ea41d58d6925e6443c5b28ba721aa3f9c97f944317625ebcc03983b26f231f485a93151da64dfc2f493b70dbe4b0c5ba960b2222600c76b96452a72528c7ad8ccd21325fec98e932121662b8c7fd568192de533c4b6980f274a22dcb4050b392d642fc662933d303a5b7c6c390371b0635c46ae95992166340c99d9707063e33629dbc81128fe4edc7ae537f92ca4e3c4b693e926fe3e8482791389da71c2440888d71da64274271947f221546f69c689692f16259c4b794cf12da1c24b1a89651c9a22dc2c788d7301e4e944b58187031246f41f883a907b644348879465005e54e49e28e0923963a249f192311e9a1d843b287671f824eaa8ded80f12de533c4b688b7274a5a029c6d78b12ce25bca67896d0e12392446b980f274a5c0cb1a881112ca393445b858f12d60b3c8269223271a33148de8c892f163a3c4b291cf177a4b9c5f5896712de533c4b687091c9245e44b2896f299e25b445b980f274a1c24b1a8811209a488cbc5896711ae5c0c726858f12d60b3c9c6896b06da5e2c4b3896f11ae533c4b6980f274a5c0c38488b70b1e0b3cb1a8189086a3ccc1f8910d2a72029c0178e091d1200dc38c939b2462218cb424f33b01e4e94a678f3312dd45e66399311261e42d445b980f274a45e4b1a8811209a4fa446b970321fe354c4b590bf295a061c0c48ba725fe470cbd792e3262a51d41f883a9221a35a48878edd28ee3364a02931d26423c7c4b692230e12204482688b722f22594726858f11ae25ac167835d27364e3cb95868f2bae24647ea95e920e63bec8ad4f1f9a065704b6f8d87206e360c6b88d5d2b32338466691f51e3e45caa3ad80f12de4e944b688b72d01392624c8e48a71b48148c7938d07520eac1f1910f21aa51d4c2d86df2a1a4b0c35d874b2c16611489591111e9a1d443a9851928d64294bfa903921cd51d64b294752b3a43629c6c96d116e5a0276ed4ad12ca148c76e95d727193cce4b688b72d01533e4b788d7301e4e941cf87092c0d603ec07896d116e25bc40f978b12ce533c0bf96792d01603ebc5896712d6533c0bf967908f625bc7509092a99f25bcb1a89652b52533c418892f0bd6603c4b794cf106225ac167978b12ce119c799949f1f36533c4b5978b12ce527cb1a896f12ca20c4ad488bd0dfe556c46b896eaab722bc45685b92ede1bfc83092c112ca17ac4978831102253ccb4b955b314a1b7c84387170e9a138c2ab97cc9f3725a47cd94ed2aee0db411a806d1c2e536c88487152c3a581ac07c96d0b1e22dcc0798a10a821c4c2dc94bb115e4c1ca9d54bf916e25bc41895a911ae628438485b9115d527e4b294cf0bd625bc41895a912d60b3cb1a88d7293e25bc46b8965299e17ac49788312c6a3a8440894bf2a9a464428e8fdf1fc2545aa4fc9691f36413c75088110e12527c8cc94bf1eba51fc8c898651d8e139445786d923b24fa42e692a6a99f25bcbc58967299e126479c896d103e22dcb404f39af16259ca67848d09263ce44b582cf08ce)) (q (ReplayFast.packedGroup 6 0x5bfca5696172f3a48f4733924ead1f5a3c88c80cb296d3f764b793a112be462c4b88ea10e12235c4b58831313e5e2c4b392132fea24bc4b281f126723f744089493269645fc3a091112ea225a4a9c95d500ee01b419a944b31465a6ca188fdaabab235c384918b12e220c4909934b22fe524c49789652f16259c8db8ea11cfa1004bee90672baa5e2c4b3918b12e220c4909892f12ca07c4bfa8e1f02465baca56989724720fa4b4c56ebadd64df4b2555d5a26a5b227eed78b12ce25bc8c589711062484c497896503e246dc384896b12ba3f74aea926700da0cd4a82804121225a6c092817b2c913f768c593a112de574466c896b217e33145b28ff52f16259c4b891b71062484c497896503e22e9c97f8beb15ea3f9c7ee94e92f5e60ec85a93131d02257c46b8d032f224b8cbc589672742462c4b891b712de20c4909892f12ca07c474097912ba233644b590bf198a2d947fa8ba725fe2fac57a8fe71fba53a4bd7983b216a4c4c4ae807f1e82257c750870911ae32246818f5f24265fd44b8979d2f0646acc3f4f5fa0863d7c6b496a326b6462c4b88831242624bc4b2978b12ce534c4b593392fea16e48b594ad2c7a50948ee516b92d60db44b88831242624bc4b2984b2dd646ac8b583c507925074b5e56a3ad4622bcaa688b718ea3554b59931b2a5a4c84a0295c12dbe361c97d8ff91d4646246c18d711aba56646708ccd2f4e324463e93e516ea600a971c96925c65534a028b750b7257048188f8927ca47d46668ce12b323f946b497b71b0e4bec7fc8ea32312360c6b88d5d1aaa4df4836963ca96f50c4a5b56ffadfe5b2c92757518e124b0440888d72a9a1c5cba8534b90224d2c418951910e6603cb4b5067a0320fdc83357dd8e124b0440888d72a9a1c8cba8d2d3241d40564ae809f202a5d429d0d18b12e24e84bee89692f16259c055989f12be25bc418907d312e41229d0d18b12e24e84418896ea74325ac165835d2fba25a4bc589670156627c4af918b12e24e8499c94012eba127485898972c46419ca439495070225bc46b954d0b7216c4b0d8ebf28c660f29d0c95f2fba25a445e918b12ca25bc762d1712b52235c76285b91f195f768c589712fba20c44b757ddaf16257c8c589712fba244c3bf9049274252b44b296bf1d4225babeec3612f16259c055989f12be462c4b8896b1cfa0b2cbee940112de3a8424e952b2162588ca4a840f08263a4abeec3612fba25acb32895f231625c44b2896f1d424494137840126ba244471f566586c25e2c4b380ab313e257c8c58971117a5994bae849d2d7e54acc4b9623218e3e944b7840f082657a40f1896b2eb239f41658f9d0b723c52b32c95f117a462c4b2896f22e216e4bac575d9d4225babeec96b0596512aab7c95d291a2bd463a896916ca257cbc58beb2cbe55bcbee975d2cc9588e4b381e12c45419e4b3817b20cd627e4af978b12ce051c4b79635a3163a844b8580fac7a411a73ed3c5046a25b42c789111cf957464b8878910625742b3ccea31ff1462e4af87092f16259c8c5817f2cf2603c4b79635313e126c46b88112c0e3e7c41a8fe0b13f5e2c8c5896702fe59e40f8896f240a0514c4f88b712da3a8423d896702fe07c480e90092d55462ec07896f12ca462c9788e22a31725bc4b2980f2c6a25b440f858f124222dc8c597a9232256a4ae988d7115d388ebc5896512de603cb1a89671c465ed40a384991d363eb44b455bd814e09fcade57b592de1c2446b97b51066581abdad63512de603c4b28fad12d25e2c4b38e232b525ea4bda947f3101388ebc5980f12ce388c3be91b721b2330cbc58967303e12640a3963512de2594ad488d7301e5ea47d6896929e23e5c90281eb03f20e7caba846308be560c6448c7517d62e9c74781f715e620443848e2316ea43745d8980718fa3244bd38ccd25861df441992d3278a4dc46aa86df22fe5d4c84e84012b5a340c97f91c32f5e5acca96935d239e2ef49739305307642d486a8b6527d23b5c71785892f4642f4ab496d10f461e74bb48ae32e8633bcb53933d0a9e4c54bfd8cd9303a5664585931b1d4e3574a509461230240da9f4d3e9073e5e2c4b384992aea117c9ae8147240a07ac0fc896908023d847b6850d226e3cfc9279845078e0f44bb88f0922d24dca711d78b12ce607c1cf963512de603c4b28fad12d2100424c81472b52235cbd494f11f2e48140f5957508c6117cad6947f310156b624c80ab05ba0d84ad64f97830e062480c8f96a9e320441cf88d71ed20b8411594f11c45607e4b788d712ca56a4c0796352f16259c3848811303e25bc46b870929b220ccb0354d9a9b2603c4b296352f5225bcad4947f31015366a6c963512de603c4b28fad18ea53ec38490d91986235c644978b1d1e2fac4b380ab2f964afc5d3847708e2078c0f092ff16ca560c8e1930f2f5e42d4b5991431066581a8a1d52d174e25947d68c752f52450c6aa88111b1e235c6448bbd2b665c9c7638cd9262e5adc5d8980718fa3244bd38ccd207e338498e915327de6074c0a8ced19de512499d87cd2ca6416cb9c51538e12235cb0354d992de1c2446b94d91066581aa6cc96529b258d44b7980f2f5256a4a3f9880a9b35e2c4b38189030e58d44b7980f1f5a25a440897a911ae56a416e94d91f2e3da41d2915329e356cc8378ec69f2f) (q (ReplayFast.packedGroup 6 0x4e944af918b12e25e2c4b38fa529963a82892d18b12e2581c489896f313e4e948928964a9970fbca6556078e1225ac4b7989f274a257c8c589712f16259cb03921f267261644b495bb20fa0fbca6591e9295a48ba83ed18b12e2257c750896eb0b3627cbc5918b12be4e944b7896b2c0e487cc2c896712e241f4c2983ef299622f4a4b9759102253cc2dc85b12bf646449b19061218e53fcb3a94932b7a032ca8458539d4225c283ec0ab06ba0b2c83e9852a43f25acb03896f313e4e944af918b12e225942f5892f243e45c47b19525231625c4c4f93a512de259449792132f16259c4af878f0f1a4ef44b693f3311a5dbcc10552592d20db4a92806922ca3a82b03c96b12de627c9d2895f231625c4bc5896711ae581c1f783f11d8a2594a6594ad02fa3f44bc5896712d6257cc4f93a512de235cb0383f123160fbc7628965299652b4ae890bf19b22d947fa8ba725fe4c0c0be8e5b03e20f8c0a38cc512e22facaa68b750b7216c4bd6906126c65ebc909937d206246dc982983b12da3554b9993e51ad242d48f49379262651dca02931d2b820f8c4b5835d3016397c7109560ab83340cae096df264a47d471b97dd12b947d68fa8ccd19c256646ae94611ae24bec7fc8ea32312360c6bf91672f22218c3aa917f2c853f467e8922f92da163c48888b7245e612ca5e4ec587e24e944b885eb125e4ef490f896d1d8a22f44b48fd106da01a4a92589f92be462c4b8978b12ce627c9d0896d0b1e244441388b7245e52f44b78fdd12ca07c4a66984b295a17e42fb92052ba63cd48c8961d1f1953368c589712f16259c4b68827116e24442c794bd1fba25940f894cd278a235c3848ea1115e16e42d8987d20c252b42fc963d236e4164902948528521b7c1fb83e107d225a44b594652362593c783836d22d23e148bf9042aba7462c4b8896d1222209c45b858f245e52f4c2585f90bee574ca56896530b25e2c4b381f111124f14909972f2fea217c8458f8d091e12541fb83e10b724644a4294291ed225a4c4894db236225ac7679797056a44cac25c971309640bc79a878f10be21948c890471f193f768c58971104e244489253a1b13e257c8c589712f16259c9d0896f10623f7482492f1295a25940f892052a6e4b04247849507ee0f848c589710efe4bc44b298592c7e25a44189049295a5e2c4b381f1240a596cb979213209646dcb4b934b29724dc4a7e81e1246e5bfcaab553792be627c9d0896f1fba54dc661918b12e220c482494ad2f16259c978896503e248143bf921320965e94b2d95d111ae3a848db94e3091e12541fb83e1297225a45d391412e5e5a5c9a5937129fa45fcb7f9237058644d489f93fd283945068c5897122825e2c4b381e118ea32244b281f112565fd45df877f19b2340c5b28ff512be2fac4ae8af51d02434ca46807f2c9259447f3973b1ad24714a748f8b2ada5ebc888815522aa60ecb598741170a2dd43f493cb15c63facadb90b50db23a5cab7965f0fe65efc63e93132b824cecb488f89268250849908d5f26865edc88d52c192e23a844af5537a31625c4978896510621dfc825965b2a6e4b04c2c5537a31625c44189049295a5e2c4b392f112ca07c4902877f20965e94b2d8ea1236e0fdc1f094b929c654dc78b92c112d200c40639042a5834b04b4b87a525a5410ebc58967231625c48db896503e220c490997f52ba225747c5807f2c925944888812520865a6c7f754e391ae538c8c8954c9fbb462c4b8896f1062627c4af8fdd20a61e3c3c691912bea25a445e86ff2c3a22ba829d18b274225bcae88cd912d642fcbc58beb12e220c4909892f16ca3fd482989691fba2594c2c86ff25822b8cb5b94e92f5e31cc662895f124e24ac7bd87ef2b2a2dd4818978f1dce50148ce93112bd642d498a8d032b823e2463e8967267207c45df88d71d4246dc9a588112b16553420a95dd2ea2483c3a6906d210e2e9c88884e30ab2153c6aa92db23de35a47e68af316165b7cbbf8f5b1f624c94666949b267a4cec8b395992682361c6ae9678b043462c4b888310f1e257c3c691910dfe22f445788d530425ee47bd978b12ce25942f5892f2b5245c481d962d09b24dd47d7947928fe42047e0903512fa501c89192af0bba5e127d7c95d1f5e4052afad18b12e21e3c3c691912bea25acbc589672b7640941b68e7d2c6a105413384012d8e52444b281f130b24ce476781252cda3eacb39854123b15b1e15c96c6a92325ac4b888310bd624bc9de962d2921446ea30911aacf34bec9a191892cf1414ebc5896712d625bc8c58971274220c4909892f12ca4ce47ee985903e25fd4c4f895f2b7640941b69053286204948e08fff200a20c475082672fba5b227eec96b231625c44b78831313e257cbc5896711ae1c247508fdd2bea1e3c3c69191115e553445b947112d249841b68e7d28964d744089067102225c441888d7232255344b48709115e22ec2f591251c523934a9285cd0b964564b8f506792ca4ce4833896503e25bfc0bd943120324db48379076a0cf419cbb0896902f650c480c8e8526d95d86a6583f72a6e5d84b8e506792ce25ac99c81f112d20db4a25926120ce54dc88c971d2862032cb89535d92d625a41b6944b24c2462c4b888312f16259c4ae809f03ee3a04a48935d224a259499c807f20ce54dcb4789650246) (ReplayFast.packedGroup 0 0x4b1895b12c24494b03896f313e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080008008000000040001000000000000040008000000010100000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080008008000000040001000000000000040008000000010100000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1_H2_R1_H1_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080008008000000040001000000000000040008000000010100000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [44, 52, 87, 102, 156, 174, 207, 219, 235, 250] 0x400080008008000000040001000000000000040008000000010100000000000 hsat ?_ (by rfl)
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
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 51 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 87 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
  · change Q7.OrbitH7.ext p d 125 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
