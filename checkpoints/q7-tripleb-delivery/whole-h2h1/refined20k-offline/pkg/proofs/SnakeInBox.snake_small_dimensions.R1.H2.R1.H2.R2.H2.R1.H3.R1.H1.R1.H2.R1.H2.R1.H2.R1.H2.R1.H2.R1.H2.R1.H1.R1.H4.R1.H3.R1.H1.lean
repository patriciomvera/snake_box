import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf20e41b835) (leaf 0xb155b2b4)) (leaf 0x1762dc5a8b3))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1be27c4b88f) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xd619431823) (leaf 0x1298a2)) (leaf 0x1b232462889)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x1aa2744a815) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xce12423843) (leaf 0xd159b244)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xf61cc1d833)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x103e00260)) (leaf 0x3d06e0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x19e2444788b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11e88c)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x13a2340e80d)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0xf85e925a)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x17627c4d88b) (leaf 0x145683504))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xdedb624c)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0x17e2dc578a7)) (.fork (leaf 0x17e2c45782f) (leaf 0x63e))) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1348b8)) (leaf 0x3e86f0dc1b63486505a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 0 3 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 9 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 23 7 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 5 1 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 20 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 13 3 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(finish h)⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1da3a4728c5)) (.fork (leaf 0x11e23445883) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xb956b236)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x79072)) (.fork (leaf 0x1c22844f89d) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xf05d9256)) (leaf 0x1d636c678cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x1de3ac678af)) (.fork (leaf 0x1722844c889) (leaf 0x13de74282))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xd85a9248)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1d62ec5588b) (leaf 0x15687c))) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x10a60d264)) (leaf 0x1b235c6a899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d239454869)) (.fork (leaf 0x16224447889) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0xa611421803) (leaf 0x120890)) (leaf 0x1f22e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x7a0d416825)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1d21a433829) (leaf 0xfedf625e)) (leaf 0x1e635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x17a2844e81d) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xe3dc024e)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x1ee39c6b8c7)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x114621440)) (leaf 0x1fe37c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 114 [116, 118, 98] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 2 5 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 80 [79, 78, 112] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 11 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 92 [91, 124, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(inc h 22 4 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 14 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1d639c718a3)) (.fork (leaf 0x18624c41803) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xf20e41a819) (leaf 0xb5563234)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x5b036)) (.fork (leaf 0x3785f0a013e2684701e) (leaf 0x1498e2))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xecdd2254)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1e23bc758cf)) (.fork (leaf 0x1ae27c4b817) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xb214424809) (leaf 0xd4da2246)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x20238440861)) (.fork (leaf 0x1762bc558a3) (leaf 0x1548f8))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x106e06262)) (leaf 0x3d86f0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1d239c728a9)) (.fork (leaf 0x19e27c4780f) (leaf 0x13d84a))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11f88e)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x13e25c0f817)) (.fork (leaf 0x16e2a4538a3) (leaf 0x168eca592))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xfbdf025c)) (leaf 0x3b86f0d019e3286308e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x17a2844e89b) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xe0dba372)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x1722dc5a8b3)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x111e1c268)) (leaf 0x1ba36c6a85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 1 4 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(filled h 26 (by decide))⟩,⟨(low h 79 [80, 77, 71, 95, 111, 15] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 17 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(up h 119 [120, 117, 103] (by decide))⟩,⟨(up h 75 [79, 107, 11] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 10 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 24 6 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 78 [77, 80, 94] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 13 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 27 7 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x3d0760e81ca38852064)) (.fork (leaf 0x15a2744688b) (leaf 0x126645274))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x11d80a)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12620c09803)) (.fork (leaf 0x14e29451883) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0xf45e1258)) (leaf 0x1a23346284d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc1081f) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1b62744d893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0x1a214426849) (leaf 0xdbdb035e)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1ee35c5b897)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x10ce12422)) (leaf 0x1b235464859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x16626c49883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xca13422843) (leaf 0xcd593242)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xde1ac1782b)) (.fork (leaf 0x1622a452889) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x1308b0)) (leaf 0x1b635c69893)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ee35c5b877)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x1021842c821) (leaf 0xe65c5388)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x10c177) (leaf 0x11762726c)) (leaf 0x2023846e8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 31, 79] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(prev h 12 4 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 8 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 15 4 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(bitC h 58 0 5 (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [110, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1e6394718c3)) (.fork (leaf 0x12622c41803) (leaf 0x138840))) (.fork (.fork (leaf 0xf20e41b819) (leaf 0xb355f2bc)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x87)) (.fork (leaf 0x1be27c4781f) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xeadce252)) (leaf 0x1d236464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1da3ac668ad)) (.fork (leaf 0x16e27c4b893) (leaf 0x140850))) (.fork (.fork (leaf 0xd212423809) (leaf 0xd2d9e33a)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xda19426845)) (.fork (leaf 0x1762b45588b) (leaf 0x1538f6))) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x105603262)) (leaf 0x3d06e0d81aa34862054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x3d8770e81ce388630a6)) (.fork (leaf 0x15e27c4788b) (leaf 0x12c651278))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xc3d802fe)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0xba1540e815)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x165ec4586))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x12e8ac)) (leaf 0x3b86f0d019e3184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b627c4d81b) (leaf 0x146685508))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xdfdb836e)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x17a2ec568ab)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x110e1a268)) (leaf 0x1c23746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 60] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 79 [71, 111, 15] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(prev h 9 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(inc h 24 3 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 21 1 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 13 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(inc h 27 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x19623c45883) (leaf 0x124e42274))) (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xbc5712e0)) (leaf 0x17e2e45b897))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x640a813024043084)) (.fork (leaf 0x1822844f891) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0xf25dd256)) (leaf 0x1d636c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de33c5786f)) (.fork (leaf 0x17627c4e89b) (leaf 0x142854))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x12581a)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x1de33c5788f)) (.fork (leaf 0x1da2c45682d) (leaf 0x15787e))) (.fork (.fork (leaf 0x1021c437851) (leaf 0x133836)) (leaf 0x1b235c64859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1d638c5586b)) (.fork (leaf 0x16228448889) (leaf 0x133e604be))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xcb58f240)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0xde19c17827)) (.fork (leaf 0x15229c52889) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x1d61b435863) (leaf 0xffdf825e)) (leaf 0x1b635469893)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x14d693524))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x128820)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x1be36c678cb)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x115623444)) (leaf 0x1fe37c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 3 4 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 72, 96] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 18 7 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 7 6 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 22 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [107, 103, 127] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1e63ac718c3)) (.fork (leaf 0x19224444809) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x11b806)) (leaf 0x1e62ec5b8b3))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x6b056)) (.fork (leaf 0x3785f0a013e2684b08e) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xee5d53a8)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x1de3ac738af)) (.fork (leaf 0x1722644b889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xd613425843) (leaf 0xd65a5348)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0xf61cc35863)) (.fork (leaf 0x1762bc5582b) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x10960b264)) (leaf 0x3786c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1e23a472869)) (.fork (leaf 0x11018f) (leaf 0x13065927a))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xc758730c)) (leaf 0x1822e45b839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1d21a433865) (leaf 0xfcdf23e2)) (leaf 0x1a233c64851)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1ba2844e895) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0xe2dbe24e)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x1ee3cc5b8b3)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x11361f26a)) (leaf 0x1ba3544e85d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(filled h 42 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 111] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 10 7 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [114, 120, 52] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(prev h 6 5 (by decide))⟩,(up h 92 [91, 96, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 14 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ee39c71867)) (.fork (leaf 0x19a2b44e88d) (leaf 0x128649276))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0xc05792f0)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1322240c809)) (.fork (leaf 0x1662ac51883) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x12d82a)) (leaf 0x1a23344684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f817) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1762744d81b) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xdcdb2362)) (leaf 0x17e2dc5789f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x2b9))) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10de14426)) (leaf 0x3e86e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x1aa2d44a893) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xcf597242)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x720dc1a833)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1d61ac3184b) (leaf 0x102dfe260)) (leaf 0x1e635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x10b125) (leaf 0x2023f46e8bd)) (.fork (leaf 0x14227c4d897) (leaf 0x1478de))) (.fork (.fork (leaf 0xce19431823) (leaf 0xe75c738c)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1ea3cc728e3)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x118e2a26c)) (leaf 0x1e639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(prev h 4 5 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 79] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(prev h 12 6 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 8 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 117] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 5 (by decide)),(up h 126 [128, 110, 94] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(prev h 15 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 29 7 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1d6394718a3)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x820e41b819) (leaf 0xb255d2b8)) (leaf 0x16e2d459893))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x85)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe619431843) (leaf 0xe9dcc252)) (leaf 0x1b234464889)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1da3ac728ad)) (.fork (leaf 0x1ae27c4c897) (leaf 0x13866927e))) (.fork (.fork (leaf 0xa212423809) (leaf 0xd1d9c336)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x20230440841)) (.fork (leaf 0x1762b4558a3) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x131832)) (leaf 0x3d06e0d81aa3484a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x19e27c4888f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0xc357f23c)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0xf95eb25a)) (leaf 0x1de37c6788f)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3cc72875)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xdf5b736c)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0x1ee39c5b8a7)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x110619268)) (leaf 0x1c23746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 16 4 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 20 7 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 122 [121, 114, 58] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 13 4 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 27 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x1da3a472865)) (.fork (leaf 0x13623c45883) (leaf 0x13a844))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xba56d236)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x610a212422843084)) (.fork (leaf 0x1822844f899) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xf15db256)) (leaf 0x1d633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1de39c678af)) (.fork (leaf 0x13e2744d893) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xd95ab248)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x17e2bc4f88f)) (.fork (leaf 0x17a2b45582d) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x10ae0e264)) (leaf 0x1c23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1de3ac7186b)) (.fork (leaf 0x14224446889) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xca58d240)) (leaf 0x1722d44c839))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x15a29416825)) (.fork (leaf 0x1ce2bc53827) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x1d21a432829) (leaf 0xff5f725e)) (leaf 0x1b6354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x1ba2f44e895) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xe45c124e)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0xee0e41b827) (leaf 0x1ba36c668cb)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x114e22442)) (leaf 0x1be36c6b85f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 2 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 76, 96] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 11 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩,⟨(up h 86 [85, 94, 22] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 7 4 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 22 5 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 14 7 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 59] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e639c718c3)) (.fork (leaf 0x13224444809) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760f41d833) (leaf 0xb6565234)) (leaf 0x1762dc598a3))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x6704e)) (.fork (leaf 0x3785009f1342584701e) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0xeddd4254)) (leaf 0x1d6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x13225c4a889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xd216424809) (leaf 0xd5da4246)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xea1cc32863)) (.fork (leaf 0x1762bc5588b) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1328b4)) (leaf 0x3d86c0d71a43184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0x1d239c64869)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xc6d8623e)) (leaf 0x1722dc5a839))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xd219c32849) (leaf 0xfc5f13e0)) (leaf 0x1a233c66851)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x13a26c4681d) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x12789e)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x1ea3cc5a8b3)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x13583a)) (leaf 0x1fa3746d89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 25, 93] (by decide)),(inc h 1 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(filled h 38 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 111, 15] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 17 5 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(pinD h 25 1 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 6 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x15a2744888d) (leaf 0x13b846))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xbf57723a)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x18620c21803)) (.fork (leaf 0x15629c51883) (leaf 0x161ebc576))) (.fork (.fork (leaf 0xee1a433827) (leaf 0xf55e3258)) (leaf 0x1ba3446688d)))) (.fork (.fork (.fork (.fork (leaf 0x13e07c0d817) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x1b62744d88b) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0xdc5b1360)) (leaf 0x1fe2fc5d89f))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x2b5))) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x10d613424)) (leaf 0x1b634c6589b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x16a2744a893) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xce595242)) (leaf 0x1762cc5583b))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x1622b41882d)) (.fork (leaf 0x1722c454889) (leaf 0x1518f2))) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1025fd260)) (leaf 0x1e635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0x2023e4748d9)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xe6dc638a)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1d239c728e3)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x117e2826c)) (leaf 0x2023846c8d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 79] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(prev h 12 5 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 8 5 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 15 5 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e63ac738e3)) (.fork (leaf 0x18622c41803) (leaf 0x11de34270))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xb4561234)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x5602c)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x12a824)) (leaf 0x19e334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1da3945686d)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb212422809) (leaf 0x123896)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xda1ac2684b)) (.fork (leaf 0x1762b45582b) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x105e04406)) (leaf 0x1ae34c63897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1f23a4738e5)) (.fork (leaf 0x19e2bc4788b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xc4d82302)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xea1541a815)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1686c9590))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xfb5ef25c)) (leaf 0x378680cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1f23d4728d5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1448d8))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xe05b9370)) (leaf 0x1a631461883))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x17e2ec578ab)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x11161b268)) (leaf 0x1fa3746d8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(filled h 21 (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 118 [114, 86, 54] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 24 4 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 5 7 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [10, 26, 42, 58] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 52 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 122 [124, 114, 106] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 13 6 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 27 6 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x3d0740e51c431052064)) (.fork (leaf 0x13a2444688b) (leaf 0x125643484))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xbd5732e4)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1422744c821) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1d0360680ca18822024) (leaf 0x12c8a8)) (leaf 0x1d636c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x2023c4748d1)) (.fork (leaf 0x13e2744d81b) (leaf 0x14167b284))) (.fork (.fork (leaf 0xc214426849) (leaf 0xdb5af24a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x17e2dc4f897)) (.fork (leaf 0x1da2f45682d) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xf61d439863) (leaf 0x10c611266)) (leaf 0x1f23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x1a22c448889) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x121812)) (leaf 0x17e2ec5983b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x620bc1682b)) (.fork (leaf 0x1722a453889) (leaf 0x1508f0))) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x1005f93f0)) (leaf 0x1b635c698c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1021842f821) (leaf 0xe5dc4250)) (leaf 0x1ce35c648c7))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x1368bc)) (leaf 0x1be35c6785f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 3 6 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 18] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 12 3 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩,⟨(up h 86 [94, 118, 22] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 49] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(prev h 22 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 15 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x1e63ac71863)) (.fork (leaf 0x19226444809) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0xb8569236)) (leaf 0x1e62dc598a3))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x72064)) (.fork (leaf 0x14227c4e891) (leaf 0x14a8e4))) (.fork (.fork (leaf 0x1ca1b432825) (leaf 0x12b826)) (leaf 0x1b633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x1422644a889) (leaf 0x141852))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x124898)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x2023e440879)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1857032aa))) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x109e0c264)) (leaf 0x1b235c6a8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f23a472869)) (.fork (leaf 0x12223c46889) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xc8589310)) (leaf 0x1722dc54839))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1422741081d)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x12f8ae)) (leaf 0x1b635c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14585a))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xe35bf24e)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x1be35c678c7)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x113e2043e)) (leaf 0x1c237c6d8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 93] (by decide)),(inc h 2 3 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 80 [79, 78, 72] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 50 [54, 18, 114] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 116 [114, 124, 52] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 6 7 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 14 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x12964b276))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0xc157b2f4)) (leaf 0x16e29c4b837))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x19222424809)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0xf75e725a)) (leaf 0x3b06e0d019a3286208c)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x17627c4d893) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe615429843) (leaf 0xdd5b3364)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x1da394568a5)) (.fork (leaf 0x1622bc5388f) (leaf 0x2bd))) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10e615428)) (leaf 0x3e86f0dc1b63484d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1aa2d44c895) (leaf 0x13766727e))) (.fork (.fork (leaf 0x18a15426845) (leaf 0x122894)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762bc568ab) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x1035ff260)) (leaf 0x1e636c69893)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xe7dc838e)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x1ee3cc738e3)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x1378be)) (leaf 0x1ce394718a3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 12 7 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(prev h 26 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(pinD h 9 1 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 15 7 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1d6394718c3)) (.fork (leaf 0xf61cc3583b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x1720e41b835) (leaf 0xb1d5c2b6)) (leaf 0x16e2d4598a3))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x5)) (.fork (leaf 0x17e27c4b81f) (leaf 0x148860))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xe95cb252)) (leaf 0x1d232462889)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1da3ac728cd)) (.fork (leaf 0x16e27c4c897) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xd1d9c244)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1722dc1c837)) (.fork (leaf 0x15e2b45582b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x103e003fe)) (leaf 0x3d06c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x15e27c4888f) (leaf 0x13c848))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xc2d7e23c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xda1341680d)) (.fork (leaf 0x16a2b4528a3) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xf8dea25a)) (leaf 0x1de37c678c7)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1b627c4d88b) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xdf5b724c)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x1de39c578a7)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x10fe18268)) (leaf 0x3e86f0dc1b63486509a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [27, 26, 92] (by decide)),(prev h 0 4 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 79 [75, 95, 15] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 16 3 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 9 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(prev h 23 7 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 5 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 20 6 (by decide))⟩,(up h 103 [99, 111, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 27 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1da3a4728a5)) (.fork (leaf 0x13623445883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xb9d6c236)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x2102202402803004)) (.fork (leaf 0x14227c4e821) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xf0dda256)) (leaf 0x1b633c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x1fe3bc738af)) (.fork (leaf 0x1b22844c889) (leaf 0x13e675282))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xd8daa248)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x10a60d418)) (leaf 0x1b235c6a859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1da3ac6586b)) (.fork (leaf 0x1a224447889) (leaf 0x13365f27c))) (.fork (.fork (leaf 0xc611421803) (leaf 0xc9d8c240)) (leaf 0x1722d454839))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xda19416825)) (.fork (leaf 0x16e2bc53827) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x1d21a432849) (leaf 0xfedf63ea)) (leaf 0x1ae35469893)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1ba2844e81d) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xe3dc037e)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x1a233c668cb)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x114e2226a)) (leaf 0x1be36c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 114 [116, 118, 82] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 11 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(inc h 7 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 22 4 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1d639c71863)) (.fork (leaf 0x18628c41803) (leaf 0x11f637270))) (.fork (.fork (leaf 0x1720e41a819) (leaf 0xb5d64234)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x5d03a)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x159eac292))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xed5d3254)) (leaf 0x1b6334658c3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1e23bc758af)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xd214424809) (leaf 0xd55a3246)) (leaf 0x17a2ec5683d))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0xd219c32863)) (.fork (leaf 0x1d62bc558a3) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x107607262)) (leaf 0x3d86f0d81ae3184b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1d239c72869)) (.fork (leaf 0x19e2bc4780f) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xc658523e)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x4207c0e81b)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xf21a433865) (leaf 0xfbdf03de)) (leaf 0x1a233c66891)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1ba2744d895) (leaf 0x148e8a512))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x12781e)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x17a2ec5a8b3)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x111e1c436)) (leaf 0x1ba36c6689d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 1 5 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 17 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 10 5 (by decide))⟩,(up h 94 [93, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 24 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 6 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x3d0760e81ca38862064)) (.fork (leaf 0x19a2744688b) (leaf 0x126e46274))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11d88a)) (leaf 0x16e2cc53837))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x14620c11803)) (.fork (leaf 0x1c629451883) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xf4de2258)) (leaf 0x1da374688cd)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x1762744d88b) (leaf 0x14267d284))) (.fork (.fork (leaf 0xc214426811) (leaf 0xdc5b124a)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x14227c4e89b)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x2b3))) (.fork (.fork (leaf 0xf61cc31833) (leaf 0x10d613266)) (leaf 0x1b23544c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x13f84e))) (.fork (.fork (leaf 0xca15422843) (leaf 0xcdd94242)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1d22a452889) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x101dfc260)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x2023e47b8f5)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xe6dc6250)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1ee3cc6b8d3)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x11762744c)) (leaf 0x2023846e8a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 12 5 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 57 [61, 49, 25] (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 8 4 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(prev h 29 4 (by decide))⟩,(up h 112 [110, 128, 80] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1e6394718a3)) (.fork (leaf 0x14622c41803) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1720e41b819) (leaf 0x11a804)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x4f01e)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xeb5cf252)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1da394668ad)) (.fork (leaf 0x1ae27c4b893) (leaf 0x1408d0))) (.fork (.fork (leaf 0xa212422809) (leaf 0x123816)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xea1942a845)) (.fork (leaf 0x1d62ec568ab) (leaf 0x17def42a6))) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x105e04262)) (leaf 0x1be35c698c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1e23a4738e5)) (.fork (leaf 0x19e27c4788b) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x13a2540e815)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x14d86a))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xfadee25c)) (leaf 0x3b86f0d019e3284704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1b62ec4d893) (leaf 0x144858))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xe05b924c)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x1da3ac568ab)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x110e1a432)) (leaf 0x1ba36c6a8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 28 [27, 12, 92] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 16 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 75 [73, 79, 107] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 24 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 21 3 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 13 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(prev h 27 5 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac05803) (leaf 0x3d0760e51c431052064)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x125643274))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xbcd722e2)) (leaf 0x1ee2fc5c8b7))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1c22844f891) (leaf 0x14b866))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x12c828)) (leaf 0x1d636c6588b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x114a27)) (.fork (leaf 0x1b627c4e89b) (leaf 0x1428d4))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x12589a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x1ba3544e895)) (.fork (leaf 0x17a2b45282d) (leaf 0x1578fe))) (.fork (.fork (leaf 0xee1d439863) (leaf 0x1338b6)) (leaf 0x1f23646b899))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x1d632c5586b)) (.fork (leaf 0x1a228448889) (leaf 0x13466127c))) (.fork (.fork (leaf 0x9a12422843) (leaf 0xcbd9031e)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xee19c1b827)) (.fork (leaf 0x1622a453889) (leaf 0x150870))) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0xffdf83ee)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ba2744681d) (leaf 0x14685c))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1288a0)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1de3ac678cb)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1ee1dc39837) (leaf 0x13683c)) (leaf 0x1be35c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 21, 37] (by decide)),(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 3 5 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 80 [79, 72, 112] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 86 [82, 94, 22] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(prev h 7 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(prev h 22 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 59 [57, 27, 123] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1e63ac718a3)) (.fork (leaf 0x15226444809) (leaf 0x12163b272))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xb7d68236)) (leaf 0x1762dc59833))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x6d05a)) (.fork (leaf 0x14227c4e899) (leaf 0x14a864))) (.fork (.fork (leaf 0x1ca19431825) (leaf 0xeedd63aa)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1b22644b889) (leaf 0x13be704de))) (.fork (.fork (leaf 0xd61342580b) (leaf 0x124818)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x2023c440871)) (.fork (leaf 0x1d62bc5588b) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x10960b414)) (leaf 0x3d86f0d81ae34863056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23a4728c9)) (.fork (leaf 0x11318f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x10ca17) (leaf 0xc7d8830e)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x13e26c0f81b)) (.fork (leaf 0x16e2bc538a3) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x12f82e)) (leaf 0x1a233c48851)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1f23dc738d7)) (.fork (leaf 0x17a2844e88d) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0xe2dbe37a)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x1ea3946a8c5)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x113e2026a)) (leaf 0x1c237c6d8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 2 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(prev h 25 4 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 6 6 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(prev h 14 4 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 28 4 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1ce31c53867)) (.fork (leaf 0x15a2744680d) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0xc0d7a2f2)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x15222414809)) (.fork (leaf 0x1c62cc51883) (leaf 0x14c868))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x12d8aa)) (leaf 0x1ba3344684d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b62744d81b) (leaf 0x143856))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xdd5b324a)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x1be36c4f89b)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x2bb))) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10e615266)) (leaf 0x3e86f0dc1b63284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1e23b4758e5)) (.fork (leaf 0x1aa2744c895) (leaf 0x136e664ca))) (.fork (.fork (leaf 0xca15426845) (leaf 0x122814)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x7a0ec1a833)) (.fork (leaf 0x15e2b4558a3) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1d61ac3182b) (leaf 0x102dfe3fa)) (leaf 0x1e636c698c3)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1be2844f88f) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xe7dc8250)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x1de3ac738e3)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x13783e)) (leaf 0x1ce394718c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 115 [99, 83, 51] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 12 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 26 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 21, 117] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [80, 71, 111] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 15 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1d639471863)) (.fork (leaf 0x1021fc3b83f) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x1720e41b829) (leaf 0xb2d5e2ba)) (leaf 0x1e62dc5a8b3))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x7)) (.fork (leaf 0x17e27c4781f) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xe619431823) (leaf 0xea5cd252)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x1386694d0))) (.fork (.fork (leaf 0xb212423809) (leaf 0xd259d338)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0xba15426845)) (.fork (leaf 0x1d62b4558a3) (leaf 0x153876))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x1318b2)) (leaf 0x3706c0d51a43104a054))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x19e2bc4888f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xc357f2fc)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x7a0d40e815)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12e82c)) (leaf 0x3b86f0cf1943184704e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x17627c4d81b) (leaf 0x146685286))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xdfdb824c)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x1622bc568ab)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x110619430)) (leaf 0x1c23746d8cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 28 [27, 20, 92] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 79 [71, 95, 15] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(inc h 16 5 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 9 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 5 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [10, 14, 26, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 13 5 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(prev h 27 4 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0x1d239462865)) (.fork (leaf 0x15623c45883) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xbbd702de)) (leaf 0x1722dc59897))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x2402803004003004)) (.fork (leaf 0x1c22844f899) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0xf1ddc256)) (leaf 0x1d633c6584b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1de39c6786f)) (.fork (leaf 0x13e2744d88b) (leaf 0x13f677282))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xd9dac248)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x1be33c4f88f)) (.fork (leaf 0x17a2c45682d) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x10ae0e41a)) (leaf 0x1c23646b859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x1de3ac5586b)) (.fork (leaf 0x16224446889) (leaf 0x133e6027c))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xcad8e240)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xea1941a825)) (.fork (leaf 0x1ce2dc53827) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0xff5f73ec)) (leaf 0x1e636c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xe45c1380)) (leaf 0x1ce324638c3))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0x1da3ac668cb)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x11562326a)) (leaf 0x1be36c6789f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 3 3 (by decide))⟩,(up h 91 [92, 89, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 80 [79, 76, 112] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 18 6 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(up h 119 [115, 103, 55] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 11 7 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 86 [88, 94, 22] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(up h 117 [119, 85, 53] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(inc h 7 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(cycle h [18, 26, 50, 58] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 22 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 14 7 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1e639c718a3)) (.fork (leaf 0x15224444809) (leaf 0x139842))) (.fork (.fork (leaf 0x1760f41d81b) (leaf 0xb6d66234)) (leaf 0x1762dc59893))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x6a054)) (.fork (leaf 0x2f85009f1342584701e) (leaf 0x15aeae292))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0xee5d5254)) (leaf 0x1d636c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1de3ac738cf)) (.fork (leaf 0x1422644b889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xd5da4346)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0xee1cc33863)) (.fork (leaf 0x1d62ec578ab) (leaf 0x15587a))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x108e0a264)) (leaf 0x3d86f0d81ae3484b056))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x1d239c54869)) (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xc758723e)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd219c32829) (leaf 0xfcdf225c)) (leaf 0x1e2344678c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x1ea3545a875)) (.fork (leaf 0x17a2744d81d) (leaf 0x14968b514))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xe25bd24e)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x17e2ec5b8b3)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1ea1d439835) (leaf 0x1358ba)) (leaf 0x1fa3746a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 93] (by decide)),(inc h 1 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(filled h 41 (by decide))⟩,⟨(low h 79 [80, 77, 75, 71, 95, 15] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 119 [117, 115, 103] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 10 6 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(inc h 25 3 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 6 5 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 14 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 58 [57, 26, 122] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1d239c638a7)) (.fork (leaf 0x19a2b44888d) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xbfd782ee)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12222408809)) (.fork (leaf 0x1c629c51883) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1ce1dc34867) (leaf 0xf5de4258)) (leaf 0x1da3446684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f81b) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0xe214426811) (leaf 0xdcdb224a)) (leaf 0x17e2ec4f83f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x2b7))) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10de14266)) (leaf 0x3e86f0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x1aa2744a893) (leaf 0x13666527e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xced96242)) (leaf 0x1762ac4d83b))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x1622bc1882f)) (.fork (leaf 0x1d22c454889) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x1025fd3f8)) (leaf 0x1e635c69893)))) (.fork (.fork (.fork (.fork (leaf 0x2482903202c05009411004) (leaf 0x110a1f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14785e))) (.fork (.fork (leaf 0xce19431843) (leaf 0xe75c7250)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1da3ac728e3)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x11862926c)) (leaf 0x1d639c728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 115 [116, 99, 83] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 4 4 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 115] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 31, 79] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 8] (by decide)),(inc h 12 6 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 8 6 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [17, 20, 22, 2, 50, 82] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 15 6 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(inc h 29 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1d639c718c3)) (.fork (leaf 0x14624c41803) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1720e41a829) (leaf 0xb4d62234)) (leaf 0x1762d459833))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x5702e)) (.fork (leaf 0x3785f0a013e2584701e) (leaf 0x149862))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12a8a4)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x1e23bc758e7)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xd212422809) (leaf 0xd45a1246)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xea1cc2a853)) (.fork (leaf 0x1d62b45588b) (leaf 0x154878))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x106605262)) (leaf 0x1ee35c69897))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1d239c728c9)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x12de54278))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x11f80e)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1ca2b452825) (leaf 0x168eca29a))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xfb5ef3dc)) (leaf 0x3b86f0d019e3286304e)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1422744d895) (leaf 0x148689288))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xe0dba24c)) (leaf 0x1a632c61883))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x1de3ac578ab)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x11161b434)) (leaf 0x1ba36c6a89d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 1 3 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(filled h 22 (by decide))⟩,⟨(low h 79 [80, 75, 71, 95, 111, 15] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 10 3 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 21 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 13 7 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x3b0740e51c431052064)) (.fork (leaf 0x15a2444688b) (leaf 0x125e44274))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xbdd742e6)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x11620c05803)) (.fork (leaf 0x14227448821) (leaf 0x160eba296))) (.fork (.fork (leaf 0xee1bc34867) (leaf 0xf3de0258)) (leaf 0x19a32c4684d)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f80f) (leaf 0x1ee3d4798e3)) (.fork (leaf 0x1762744d893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xe214426849) (leaf 0xdbdb024a)) (leaf 0x17e2ec5789f))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1be35c4f897)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xf61d439833) (leaf 0x10ce12266)) (leaf 0x1b235c4c859))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x13625c49883) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x121892)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x7e0ec1782b)) (.fork (leaf 0x1d22a453889) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x130830)) (leaf 0x1e636c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1ee39c5b877)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x14f69728c))) (.fork (.fork (leaf 0x1021842e851) (leaf 0xe65c5250)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ba36c6a8d3)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x2ec3d83f0780ee1982b036) (leaf 0x116e2626c)) (leaf 0x1fe37c6b89f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩,⟨(up h 70 [69, 72, 86] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 3 7 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 79] (by decide)),(up h 121 [122, 123, 113] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 12 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 73 [75, 77, 65] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 123 [115, 91, 59] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 15 4 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(low h 59 [60, 63, 51, 43, 27, 123] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1da39471865)) (.fork (leaf 0x1922a444809) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xb8d6a236)) (leaf 0x1e62dc59893))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x73066)) (.fork (leaf 0x1822844f89d) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x1ca1d432825) (leaf 0x12b8a6)) (leaf 0x1d633c658c3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1fe3bc758af)) (.fork (leaf 0x1b22644a889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xd7da8248)) (leaf 0x17a2b44e83d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x2023f44087d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x185703604))) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x109e0c416)) (leaf 0x1f23646b8d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1d239464869)) (.fork (leaf 0x14224447889) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x8e11421803) (leaf 0x120810)) (leaf 0x1722dc4c839))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x14227c1081f)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1d21a433849) (leaf 0xfe5f525e)) (leaf 0x1ae354698c3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1ba2f45089d) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xe35bf37c)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1de39c678c7)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x11462126a)) (leaf 0x1be36c6b8cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 2 4 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(up h 50 [58, 18, 114] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 11 3 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 22 3 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 14 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x10f18d) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11e80c)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xba1340e80d)) (.fork (leaf 0x15a2a4528a3) (leaf 0x1646c1298))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0xf7de825a)) (leaf 0x1a233c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b627c4d893) (leaf 0x145683286))) (.fork (.fork (leaf 0xe615429813) (leaf 0x12681c)) (leaf 0x17e2dc4f83f))) (.fork (.fork (.fork (leaf 0x7a0e41a825) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1de2fc588af) (leaf 0x2bf))) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x134838)) (leaf 0x3786e0db1a43284d05a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1e23b4758ad)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x18a19426845) (leaf 0xd0d9a244)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xee1cc1b833)) (.fork (leaf 0x15e2b45588b) (leaf 0x152874))) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x1035ff3fc)) (leaf 0x1ba3646a895)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x17e27c4b88f) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x129822)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xb0d5a2b2)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x11a62d26e)) (leaf 0x1ce39471863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 51 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 20 4 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 18] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 27 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 9 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(prev h 23 6 (by decide))⟩,(up h 106 [108, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(prev h 0 2 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xfae38b887081eb03d42a7891c80f301e44888493123108d6489825104690f9e11a891287c70eec49043d9921a10e444485b08793243c08583a102d50a6614d829887671e440ce8796875f085c30885430a790d1608583448757244c11e81a304610ea610b85430b0e14f21d2c19504690e8e48c86f30f210e7e11a8981045d0e563cc89e10f2d05be0b7890e872722e4490438f902a205c0f7438d86120fa41db438b8fb61f84496438787d623c4488437f8f3a0dfa1c0c7cd0f8a24b21bbc3770f0a0dfe3d0820485330a640f5437d80ee07b2062c0c3018a07c21bcc91103ee25ac0f94377922e1e040d6878486eb0afc15e81ea8517246c3ae828a86e71d743de43719b623702140c28118450dae1408c2086d30a0460f4367850230721a5c2811835089e1138b36868f089c59a433f844e2cca19ec22716610cce1138b2e821f043c594430f821e2c9a186c10f16490c2e0878b228607043c590411182222c2a17cc11116110bde0888b0685e7044458242f182222c0a177c00b15f50bb61368aa485d709b455142e184da2a8216cc26d153d0aae0708a8284cb099453942a784ca29c2133c26714c90a0e1338a6284b72954141825b148d0a561418a4285271f4448d427f84fe1b8c48e4291923e2384147c6f510790a3648d876f05171f7c3db4289921e177c4d485dc850f155c2ee4281982e000460c416b82d6243a135c06500b9098e40c881b03dd0986150802b0551097648685b7134616d2038ca7b14fa1204038891684b3124448c411195fe085c580410f963a2c7c086c10d0ac615944888111123d0436487810d021e24442b3891e84a72c344b28b0e84532ce459d8139827205144868583121d089e595821d1659027e04f891281672bac574895d157d02a656980a915a9002e0058ae515a62b54071800b04be09b457280b3152a2a9455b800b04da038457280b315ce2b2c5668abf15662a8c1438a9281c72aa44ad8aaa81672b545698a8b12a22a32005c289016609b4553825f153209ac544826514f2038c114825304b20974113800b1b7e36f4504400b8016285a113c227144909761308a2e84b3097451e425384b22932114c22914b9038e1318a6a816709b412f80e104ca099c55d8abd15522aac5528a95152e2a2c5468a8514e62994059825b04a629145238a41146a038c51940b394aa293c52880b305010a26136825f01c22b3c5688abf050a2adc5528a97050f2a0c53d894b14f90a1655f8aa912ae2aaa141c28314620824519428384a628d2140c4fd121509b654d82191539097e070826b150d0386136828104be096c1298a5714b229445228a47148228d40708a328503099c533426d84ca29d2135c26b04ce098c534426b84ca29da133ca5f00062982132ca6d042a29ba131c22904be296a114c2590452292a12cc25d04b228ea12ec26104ba28b2130c26104c636f46dd8a0684c7002c50a4261844e288a12fc22904b62922114c259045228e212cc25d04b228aa12ec25d04be36ec6dc8a0484bf002c509425d844e288212dc22904a628da114c259045228a212cc25904b636e46db8a0284b7002c5084259844e287a129c229144e094c12c8db51b6627fa12cc00b1419094e1138a1a845308a41298db71b6a2802129c00b141d08a650e8227920e2862005c9031415002600489a100150896004899f0015088e004899d00150886004899b0015087e00489910015001e004898500150016002893d000d0876002893b000d08660028939000d000e0028937000d000600089350005085e000893300050856000893100050826000892f000508164848905125107c64838903124d07be4828909124907ae48189071245079e47a800a83cb22b400541df8fea002a0e9c709000d0716383800683771c1400341b18e06001a0d6c701000d06ae37f8006833b1bf400341978df6001a0c7c6f9000d060e368800282cf1b3400141598aee001a0abc575000d05562b9800682a715b400341518ad6001a0a4c53b0005051e29b8002827714d400141338a66000a096c4a3000d04ae2508006824b127400341238936001a090c499000d047e24b8006823b11c4001411b88de000a08cc46d000d045e2338006822b1194003411388c6001a07ec461000d03ee22f800681f3109c00140f7884a000a071c42300050386210800281bb001c20f800481b7001c20e800481b3001c20d8004818f001c20c8004817f001c20b8004817b001c20a80048177000c20980008173000c2088000816f000c2078000816b000c20680008163000c2058000815f000c2048000815b0fd400440ab85e20022045c295000902261498004810f0a440024085851a0012041c28900090206143800480ff0984000407d84ba002203dc1230009018608f800480b7047400240598236001202bc0dd0001015606d800080a70364000405181160012027c0870009013604280048097020c002404981020012023c07f0009011603e8004808301ec002403b80ae0002016c055000100ae0258004805301240024027808a0012012c02b0001008e0028023000d00860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e00080170005005600080150005004e00080130005004600080110005003e000800f00050036000800d0005) (ReplayFast.packedGroup 6 0x2482292c8291239145e45d89208a2b22dc4904513916624821dcc3b9124114461188912846708cc489439f873e244a286c513121511ce10a84728a0b145c48542f78a1a242a170c5151215099e288890a812b0bdc04a8af301662ba45758af50a46242c56a8ad91586099c554809f1555038e5548aab0992246a04ac50505c22b5456980e305c22b4c282809504ce2b1455682d909b601c4153828309da0a5451f89411481038e55f8ac301c6099a04acaa9012a2aaa287cccb08ee33320adc15b121905d648d87b713ca126207fc90f01fe05e40ba450b96de17ac5b84301860207aa143c90f0bc60a1a284c89910ea279c43644ed89da294a170c2e115b90f4e1e98d848a0f0f4c6c1450585c22b7a038c07114fd136e26d8a8e8a0707644b381dc8a03358444d8d6280f703bc03d81da89ff2efc32a8bc089fb332c3d18ccc89f72efc32c8bc089f31f8c48544f797fa093c5fd44f5979a2f3c5df8bc11766260c5d544cf99121d5464544918c7e24421a6c10b0699114613d82c2885709ec48b404380861144485417382e6243a177c91d04f60f6c19142eb923a09dc1aa8326855724440fd81f4850b244c09b823b046509562c3858f03dd093e489824f04aa244435f890a84db244c11f822c837306e40db81ea84bf123c2864253921e15842484227826e08b2088c2d50f46245a087c91d05fa0e2419140f5841210aa079c59b0b2607ba070c0f301ea2432054c7690eca07ba053c91b0f7627bc3db400b84a613d4113810f04ca2c6c08882eb0556002c070825f04da2bec5748afd15520a140538aab15d6133c53e40a795062a5c0548aab15522bac5748a8b151a029c27c890a81532a945498aa315722b2c0548ae085570aac55982ef01662b1a175c2ef01660bac5658ae300162bf227ac2291689094e5ac8b5709ea2d1c1298b4889eb099458b830f068e0be61148b4284cb0be427a82e115c609941758acc89eb2be41708add15a62b5457b8aeb12be2ba2170c26515922b1c142826784b62aba132c25b05562ad212dc2e109ea13dc132826709da096a27bc071150113d626d8a9089db2454276890b149e114452844ed949e010c52844eb9812001c60544e9988600146224479923631443968c5287bb246c67c847919ed0f5e1ee83d7123a355c4468d5887bb24346ab839d1ab10f5e6ab83991ab10f4e1e98d8107ae35fa1e9c91d07ba36041e98d7e87bb0f7449044e79b4208946d142ed9b5200246d542eb85562ae417684db04be2a52155c2eb09ce01c415544e789b62a4a114c2291225139648c8915186a1bdc61b41ed83da2442270c91b07e607bc38e87b689bf243c0be803f02dd105e490841707e622c226dca8b00f22a3226ccae915d614bc296820489a70814266c21903e110d621a85b8835724740d5818f1051132e448887f10e5131e43a89eb10dd0d6e25384310855054669d835b1a79046648785d902a204641024151921e12440a885d8892f0aec15881f082072444081849683ef07dc48844c590de273c43b43d387a613061eb891c877b0ef449044bd900620140f741398272244a1ebc8c507ae248225bc90b0a22127c130c51d040902261548261123a0cac1918089096d12e646087f9117512de02d81f089671bd43cd44af818a07c401a80a48333066402e44538e3e1c940f7404388a6010c48744a986aa0d5c0f844a5812e02640f544a386320c5c0f544a1922e1e144ed8786893f242c288811f0a1912763c0891687870f3c17e83c2893720ac48e440192321e6c200879089331ef448d449783fa07d224ac1ff03e1124e69d88531a79101e3e0891a85f721b4203849305f621b2249c86d1026247a203c807123903b60768406892317544874489922609441a7c129073d0d261a789690691114e229891487e71df41f9448189561f0a1eecd7f1b020f74464891688fb196c32b892c88f31f9448c44778f5e1ea410244718f2a2462237c811101e07ba236cb75171511ae5df8203178111a64d3851688cf1e2448b43f785fa0fda1fec6f5114a0ff2232c79b13621e620b3c9190dde059c3cc422d845a244a231c90f02ea25a40b744619082277c422445f8aba20f2110cd6b044235b222ec97d04591006091840088b7244c125841288b334ec69e885510ae0812060c0c112150e5648c87e30729115e17a891c84b31604439407980f209644854455994e32da10fcd03043e3412221c8a110f110ce6c58432887f263c1df443d8c92244221bc2fd0771088e1118d948867088c6c943af8af615741d7442385ea108a0c1c843123d04ce0c18132885f10bc289422f922608bc4bd822a885f269428a4429894a11ca213c549040910961ea819b0779108e49083e907ed106e475841a884334ec1ac8d3c87bb35fc1ee8d80883f1eac49642239b1e088c6c8441d8ac220f220cc4191215106e2b0863e883314344d9850e882f187c30e81ee882b24643ef87988827244c0d7822a8823160443c417582ea243a207c91b09561f9c3dd440d8baa271c2eb412d825a0812205c90d0b62271c2d74133826607ba204c8d911be24b2203c32713160ca21fbc92103360fda200c1d304090ff648a874913c61d1a1fdc22f12250dde1bb891687ef0f441df422b8456244a1fac91b0ede1f7c3e043f38ef607ba1f8c8890b0222841f7c71110e1)) (q (ReplayFast.packedGroup 6 0x24aa317c23f091118b632882048c5722242c0889910e115ee2bd857f03dd18a65ce8bb287fb113c1fe412d9232242c247852b076604b4286462592161fac312462792320dfc10286e90ae91896485848f089e0bda282c505135e099a311c921034618861ea83b8898311fc34c84ee87bf24442b0848f11d6124213fc3df098109f613f827d122d186e486854b12c6058a230c4830a36146218ac461123d0466202856f032e0462095c81d12420c54409891e820f0394083856682430484095850c893714e40d8849a86031fec1804619909e21441024617921a05f401b815c86031b6421542ff85fe0c0230ac91d01e20e5c13d82ef13260c82134c26f04d1183e49083d503520ef2306c91707aa019c1614425884a24820d9c1b5036607aa082c1050acd182e189831103d505e60bc817d03e1182603782c28c0309ec1cb82a086930d2448f45f38dde16422f8c7d105ce245a2f7ccad198116e66568cbc8b6332346504295852a31e22d7cc6318f113ae6318c7e89cb13ac27244f7978a2f6a276cbc517c113a61b88bae89cf2e645d744db97322ed2199c333171508a61148b6689a72d345b3447984522d821a5cb4d16c10bce17984f7191d0bce14a84e918f50a5623c829505e60d2c616447988f2319214ac429052a16c45f9442987ae16bc5ee43d787a613b45e343d386e2139c5d8437186e2136c5cd437186660f5c5c6433386060ccc5bb430384520c0c5b1426b842a004c1ba826a84530bc41148b4e85630aec3ac875b0562134a1b5c77708ea0854309848b0851096e12d85b88507096c56c828306e22bc2178c25b05e20dac56d422184420f4a2dac2210b6916ce2d985b48bdb34dc6a445eb9a72351a2f0cd371a8d177e68c8d288bbb346469345db99ce0d6a2ecccc719b5175e6638cd88bab329c65c45d3990a32622e8cc871935173e19e8c6e85032f9c14045cd97d20a022e5cbbd17a117265dd8bd08b8f2ef45e945c597262e92005c00b170517060058b808b732b64178425b8b72096c55845b9955a2b12176cd9905d90d1e6cb82ec861f36646ce42f99b2e367204ac09516d50a4e04a8b68801702540058b6c84cb0a4c5a840958b720be41a3830f012a099458c45b985262d522dbc29316a50bb66cd82ec8447363411143d39afa0f4a2dacd7b07a5141e6bb85068443355411045b39aa608821b3cd5106cd0f766a7836686b733d41ad433f99e60cfa10fccf1043e0f7467e421f843e342227bcc7709d311e4630433d98660cf2186cc3106190c2e617830a89cb30ac1794479869611e42748c2909ca30e2274c4e9188d11e623c8c5485032fe414042d997ee0b62153cbf5054d13ae5f88294869716c41a584eb17de13dc5ff44eb89d630322d8cbd90b5f2f0c276cbad09cf2e5c26dcb8907af2dcc199cb5f060708a45a542f195de0a0a114c37104520ccc1818b1115da0bc2114c22916790dc656b836b955a2b02038ca4100e10da651f807085db0da417684e71b4d0bb61768dae86d30dc41b484e71b490da61768dac844308846b483d71abd08861108d7286cf0d9c6b383d71ab90d9e1108d7086b70d6c1ee8d0086b7087c686433f867e0f7467f433f843e342a19ec33d067e1394620433f89d2313a19ec47918b90c36186833d09ca30fa19ec4e918990c3623c8c5a86170c2c18684e518790c362748c4a861711e462c42f385e60c2c2728c3a861713a462442f388f2315a140c28105e613dc60342f389d6305216cc36b05b213dc60242d989d6304a153c369054e13dc60142a789d6304214ac367052a13dc600429589d6303a149c293067e025458a830c852708a45a0428385060cf418582f316250a0e1148b3e80e30b6426d8071054e0a0c14a84ec833333b4675819919d60b9c67641998526245a09fc25508a607bc225835a80ef085403b819881bf085c09f810501bd16b611d80f103b510ae000871d0de21b4a031c913026e09b202ec21500c601721f7c88907dd0cae461891d1196231c215832a886b24342f384348b570854047807700b916a6104835a81db24741ab80ec897312e449043fd87fa245214ec29d051a24521e0c913047a0e921c6c38d124108c648d87b913761f020afc913045a25bc118415d921a05744b0815e877724841e0898107750ece1d98918875f205c1d7408d843202322d3c5d9121d0efe1df8920876f0edc49045a5878224822d1c6471221168632189108b3f191448845998c8224422cbc5db121d16562ee890e85870b0c48b459180021b4a2c6c83f123d162e423891e8b13210448f4585800a1c2a2c1c83d123d15f6422891e880b1d1c48a4225844a10122bcc799123115de3c989188aeb1e6c48c45738f06245a134c00104d115c63a789148adf1d2c48a456d8f82246a2b5c7b9123515a63dd891a86470c8c48e4567842e037a160c2c1122d0b161628916858f0b1c48b42cb8596245a164c2c9122d159610a805c82e305c448745638f7e246a14bc005052d153e195891c86430c8448e4327864e2472192c32512390ca6194891c82db05b4487416382c624322a5c15d121905860b0890c8a7b085c29e41f383e624420fac1f5122115063db891a8a7720bc48e45399062247229bc5b7121914d62d8890c8a6720cc48e4531844a23ea295c797123114a63c889188013002448045279162) (q (ReplayFast.packedGroup 6 0x1da639086608573322415c8c8a8ec712f436c85908eaf322c15a8c888eab246c2a0874f8ee624622b7c9150fce113c2b7474d92161f9c17b474b8fce1d263e787c282c724340b1894302c11d1e2cf89c10b411cf627d81ef0e521502147c897051d11ce25884750c0a11ca098c131026a07aa39dc8990e6b03cc4364439921a10e434f853483b7075402581da8df324445d484ff0d5f2ecc5e44695921a10e435746378b9e2f8c2e982d908aa0c342eb8c6b033232042ee8c950bc232941b48cb30446330c34a8cd50866338c283833f07ba1b4c31b46618cc2246a25dc91b09761be21fac91b051a26dc1fa416582fa0592330c56d136e150224ac1fd0929165648785e30aaa16520a9c91101f6054c096441b8836244227dc76d0ee207ba239c771091a11ca150cbbf178213ec330892c805f00bc15044f5979e13d45d48bb28e6708cc4aa822a8e5f246c3b787e302e910be217890a8973238425c4727889a15fe2bf870d886203d2141c2830c9a08121aec35d1255198e3e7856a8a972efc3318bc0854b243411f854a85470a944c382a288a317c43e78451122d0246047809103d51c2e2f884988e131b4c6914707930e0b1a382c47b04090d7e1af8853123d1c0e3ef85288e03245c165894905891bfe48f858b138616221d3c3a7000607c237ec6f30b21138648d828d0fbe1c8c2704171921e05c44a281728df7039412181d48df31f4c2b546f781d20c8a340c8990e2e1a02148c8a5052112ce3ef84b28a370b1c165806704de07aa0c9cc73122a324464984cf18be16ba0c6cb6f16e206340c981f084c3146c13046f184f60e2415042679216099c4d682e08dd7246c38786e78fa615a202cc1d500b20762371c27505511b8622782668117022c0f846dd921a15344428534886f24841e784368087010c48a4689923a0e24177463384ee0c820adc90d01e200c6018813502b5183e49086330632183c251463392420f541df85a5034e0dd2307c3750c1d176e37b89148b6f0f541614573843a0812280c9170d1215ca0ccc1990bb5087e0cc821e89cb14042db43d78c861392185c643061501c6280807107ae2f82186c6430619173e32185ce8527140414942658a020992114c0710a0208a204ac50101290a5603885010c860a52274c50100e213a21e9c50100e20f4a179c0710a02190c1798ca088f301c428084788853140403884288b8b01c428083d717b50cce280807106650c0e280807106050bc6280807105e102ce280807101650dc6280807106e22ed22d9c00b0b890da61b485b284430da411045b586d216d21b3c36906cd0f761b483dc8bbf18cc2ef45dd8c66177219fc199067d0d6e0cc8ce906b51b6e3198d148da718cc68b46d1922609341e0402982b600a40b046cf827a05040f546cd821607d2253c4a70b3603d2365c14b029a07aa332c46b1799198e332866304091b2639089148d8f32241588c8a8d8b245422788a508091b0e5df821317811b0644c891e8d7f245c03783db05811ade489823d02bd1ad6575852315d11ace4898143049608ca358c90d08621abe34c85348d5b244c12680930a211aae0388501060611b4199850b16b91aa62f885628a5714ac48c41dd80d207fc0ee466d87b619b22fdcb6f0cb617ec48646a58446141c2198694892316644e884908d47222431c46a190a60d8448f4693910621da2e0c7df1235002e28085c10d422d6c341869300151a86149800a8d07196c5a346339a1e04ac6884501961a03845874369922a140448f8d630c661a0a038c6a100e210ec1b446a1921a0da401e80708d2b367c176469384ca0252348c50b16910e9e430885f04090ba61d383a110e10b7e16f82e912551a3e0a1814510dd18be48980930c5d1a361d383a110ed1a2e25f84c303dd06ee0dd81970aed0ea60f7846f0abe0ea2290c8011179045e48681ef04aa150c08b40fb8a1a03ec17b451f8a3e148449646899356119a343c90b040a111425b4685922a243c450844f01e60462241c90b0a36120c28646839142243a340c889082119fe37a88488cfb244c0a18251045d19ee1cc891c8cf32454450844f08090b9e17387d9122d19de04582db03e11066485848f08311036206890e8ceb09444854289921e178c2aa82888c83244c12586408aeb178c10241238a5218fc2ba8123040919ce48c88e50ce3123c294466f9a8635142108d2b1a610aee15d829e8cdb01bc329418996de06245b84283977e19745e0425b8a162d741a540b384b602cc141466b80d605e2334cc6718f9199e5b785f916e1197e69d88611a79196e5b7818116e118d631a89148a571e84242852a8cb3348469846578cbe081207ec90f04a6158407e443d972a2e720abc90f122215542ca81570879168e48789110aaa168c0ab85948ca703c40ea453f84aa14fa326cbbf0cbe2f020a9c59f02a61242324c3a7121d06860cf81a103d518ee31d89188c630d4c31846478dea19162ba81230a5114fe29f853c81fb03f42ca40d7889e242a068c0d101ae07c22b2ccc319a9017e02f85648c87309413e8c268c83050c115463f922a24643748575037615c231dc63b06fe14aa209c24d082518ee48c89b1090e189a08bc535022e14da31cc25510dd18de6918d331a8518d637a88970ae1044608881f08c6735841d38d628c5f18bc489463186a2) (ReplayFast.packedGroup 6 0x1c495483397962e5427346a18d4220c6460806f122d20be227849f023120b63f387210ad113b627682a69057010c0b547e981d21fa2414c883100221ba370c90b0fce1b82411c397053d195648c8655123e361c4768d888cab361c1f68d8889eb327448d874f193d084e5dc84f4841719541058910841f084c10781f0825f1674097890e903f2e140d28b868ccb24445d58bb70cc906960d28912900f248440383b6903b153c4b3832690371c2469948198e3a1c8c0f7402f85ca00ba40ac88904b1204e48e884f0a65202e489824d0f0a1442087c91d04f6043a3cec4f707ad10ee48e827b0f3900f621d803d12191e761e7854e8e3312d43e987190ad11c9e13d82a8838b12d43918726832f065c0e286fe840f2efc1038bc0846f093409b823f0126100c11b419d833a074c37f45778496244a238c91908e227c42bb42f183de13ec2c840e385e2027e5548aab01c6027c48541b1973e2ecc3ce418f831e06c437f48098d3e320238dc3cf05fa10dc4bf85a48e2b1c5438d81ee900f26541de42f185e202cc35a8ad48afb060c4f0857c87bf244435c83de844f244c11d89130346089a175c91d04ee0bac4b3854e8c67322424b8c8a8b5b0a9c5e48bde86bb32241ae8c8a80c301840f843a5922608ec1d241618ac22122014c90d0476247407885ad005205840ed8061095218cc0f8464381ce0c8a026c2c3009a0b2a153c643054d0f5e32183d685b3190c16c45cd8c861732140c64305010a56321829485e7190c17947ff923a0f3c17a854e8e9712ac3a547fd85ca245a3fac89710ed1fce489824b045519ae48c8387051d0f3616582c704ea19aa1e3c3c7079a05ea3f8c913034608f431c4225879a08922d1c9130806168a39ac8a10e6918de3218ba30b8e2edc140843d0c6d0756078823b0342019c0ea4547900a151a3f6c91d01de0d5c194443d979a13d427f843c8fd30f6c0ea46a184fe230c0ea435f86be1a840f843998732207c09583228f1f243c223878e8fcb2464475848d0f79168e48986b312aa19020abc91102ae26c42d145fd96de17f45b8475b99121d6c645479d88d62f221d3c6a1074d189631286b91215189e391844d0809179e48f858313ea1632295c52b0c4d169e22385e70b4d18ee2ca863a86ef0ddc48b4705800a08122bac5750a9a09721d3c35f074d016e02d854e86ef1c141bb4501922e1e7428042018476076a0fdc20103f624aa3edc9191236245439083f48fb3244c0a2845a8f27246c39587928faf04340fa47d18b3a1604489863904762432308c6110c2607ba3c9c91b09861e4a145c91b0e420a2a3e3c1ff00d21e321cec399073a2474442890c8a2f248440085168c872fb41228bea812b190c04a87c116c9025604a8b7c8f832dbc5b88b5d12ee2d6a324c649122a225c48f47bf84fe23041634621891e03ea1a2c91f07d20d121fbc92106ea18820bfc3f7124105ee0bf817b12551ef648c852913da15da2b3c877139621b20dcc1b90f12159a3ddcb4909a624345bc8b7b0cb62d6c1a5445d922611741fd4663923602a433144138826244a129c90f089e094a2cfc24f0496167a3d2c913047a1294116441f8f4a107a3dcc90d0bc6152429b45db8bb624623dbc91f0ac222642c147b380de07523bcc7791231140636f85008b5302d42d4476788a61c9a129c90f0d72094a20cc90b0fd6106228bc7670a2d1e4e48d876f0fc615022d4c2550b510b2648b82c9129a0b2a31cc913045a256411945179182145a2e5c8850c71171e2e585c7177e2f045db8bab13062ea2369c789079e0eea278c72b10dd0496278812509dd177e11e81a3046d145e490851313b2145a2eec90b15a6038c05945358a6a24721adc35b0bbd0c2e1ad85dc854f0a9c185429385262df2321c09516fd177e36985de867b1b4c692430d861a190c19e8c708ec70c34636469f861a31aa256c09f095a242a1f6c91911e20fb44884649922a22a432444c9813e13244854245848a1a7c486473d8e7a246a304c4bd0f2502e605c87628ae702d4057872b0e750a3e147891e824f245c1ed8608820f049c083434d923e0fa41a6426b801a09aa1d4c0bb07510d763ac84970eb615ca0a8cd3b1a7a05441ae47338e66244a180c765060117ee2fd8b7089a7139426947b1849e0e7a3d5c91b0f9e12ac24c4351923a0e641a847a9849e0934248c49112211e8e395872903dd1e7e47085168f37248425183b88f33248420183b888cb119448c479791c20e4a19fcce3067d1e56095880d07711e4e0f780f30ab6180c2a34391923a0e441a8c3510a9d1e46237881b123e0fa449046dd921a10c436e45478a8e14f2253c449094d1a1648789150cf21bbc342478f8bce165a3c3c8eb0f0e247a29ac3250a9e03841cc85348f1b068c11e81d88f170ea40f74789860a0c1c0f5478791e223941dd82f512410ea605b80b10c060ea21b9c91b0f9e0dca3c2c09b013a07aa3c1c4bd098906660cc85dc8f030b74495477f98be319a3abc493123d0ae63ab82b912551dde181833308da196c5ad42db85b6246427e891681cb03941ba4041808201140ec46db99a2087e36d8ce1043d062e5b7818b16e1013e026805103b10126024804f03b115d62f38574858317c43e7891704f60b0216dcccb05b63332064caeb15d2032435a890a8ed7246c39087e70a81)))) (q (q (ReplayFast.packedGroup 6 0x22176c3590ffd035e06b874c8447088c17648c98992024c31240cd819a2baa1fec9150fd60ff2362c9150dea1fac362449f889e127a2d5c763190106d60da85aa8db3244c09b822712b223221a3c6d90df90be617c834690a7247c2b0885291ef155c2c646f98df2219247ac997077117ce40185f291e702cc1a548f1992a20ca2dcccbb0b7107661ea806f03b122ce454879d09d51066485844f0d72106242cc1291191214e48f88eb0dea179a343cb95173a136c45943c5878a24722bcc8e90d0d0ace5ca83d30f3a20dc2e242ad8f4215e20fdc1fb05660ab21bbc0d9017a0dda423c131073d0e9e69d83a71a79198e4728520879b245c17283cc83ab005400681d48b9b02bc331430d8b9a0c32140c2810619173e2e685ce861f0a042e7422384460c3a17cc22305f1175642385d4906b211c65a4833908e32ca149c29310b1025604a885885b32f9416c479196f6214a27ac00b09e914d63e285348da71b4c49045f38ebe17ca203c40712351d9e0588766846f06bc11b471b8e362482313c627122916a605785a8817302d405c45478c06151a31bc637123515f62be891e8e331c6448d41b1836220ca27bc0b701621e421ebc4f707ad10062008d3a86430c8448e44019a7a20d442b84008aa7247c42885530af901de033807691df247c2af87588cd7210c6a142bb806e0aea2e2c5c507ad07ce0f981f7021a19aa421c8431a75239e390886c91bf24440cd81c303e9236e0f6804503e91eae3d5891e899b2f2427641b1899a06c2156c2ad09290a9e65d8cbe80e301c415348d98fc6126246bc9110abe180c2d048d18fbe18d2229c9150dea114a466c4b1096a07ba465c0f903dd1da648d87df0ed12326489823b034608ca3d4c0f3073e12343d447958fee24741e783750f29194e1e88652907f1e2441f48c788da136a27bc4e908d613da240c7170fc6120241ec9150e4220f2462c7f712391ede48f88eb0de6203c3db48bf891610ba41ec9150dea20f245ec91111d6123c35c85610921217631b891a8f771eec4294631992621721e2c631078913362668bc88cf324543f38678878b0f143e240cb95d6032c57446098e561ca430447dd901a21b23e2c7c51239198e05b86628f8b153c4b18324819f246c3e287dd0ad9033657480cd019d133627f8baa88b31fdc43a444d889a11ba193c32707ad06e669d8d3d08b20d941b184cc81cf026c04e878501ce06e23adc131045913be39088ac867b0cf4699403d807a13ba193c88f09ed0c8619389950641158e6448c8b0eb6158a222c44504cd045608a84ee9177243c5ae865b07a517762ee80e30c5e2afa45cc913094a09b20c9c19310b922de63e88a8916b09341d248ab915a21c41ce88aa916720cc2358bc88557092c1d24247848e0f9a124c91104920aaa458cbe305b10d7e69d835f1a790cb617a84a9065922be5bc8852915b21c44fb886c86770cec19788129157247417a883e9153324442e42a580720a92156c2ad03f5229e1a5846c9147069c0d481ea8e5b1cb448d4663923612c433146d19226024c3684843908634f20ebc1d712c2076244dc46d173d22561cc88709127242c56986b506e1223e23684e6911731a463e487d992221746574163921a08ec094816290f7083c002828290e7056c3c44833973e20ca435c1a31225056e486823b02b521a600284d88d4b1c246ba86a4806300c4486483397521be45d9883290cf32fc36d486597be0a9a431c46d173e2eca430cabf12162b4c35a84e88d4b34cc6a183dd0d49033e067892a8d271fdc349485f923a0f4407883970f120c8a214c42907ad215609587f7108b24741cb883e90870d8c1b281f08b4f169c48744078fbe1c8420346f7923a0f4437b483f907e24722d8c5af0b61210604984c90ed6242a07bc0f708dd1816301860503dd114e229884284172efc1058bc0903f1c8443c481d92161fac247850c8a7b156c29e47b9921a160444287b89027207448e452b92321fac2954767815e1d9a3f7c91f0aae215c2be458590aa1612250cb5b0942243a08ac11509e51d663ac891e8a8f164c2ad85468f571bd442044a188f21eaa23dc37f08f612822f9c6d90be51ef648981950d651eae2368691013d1a1e3f780088907120c3434777923a1b7c409449d8db21272107cbbf041e2f023acc8eb051d0c562ac831484330864102474b8e421d2a14ac2950b61195648f884503dd10ce21989188ac71d64102450792361d743ef856288671bd448c87eb091e23ac3de43cb8a0e10ca1e2c3c5079624aa31bc75d0fc61eaa27ac4f50caa18da04fc81f013e1dda355c81f013e1aaa2d8c4f50b6101c604f881f00e1175627a85d488ab13d422a4229813e08a214ac09f103e0a52274c09f103e13a21e9c09f103e0f4a23cc09f08f110a604f881f0851171604f881f0b890cce04f881f06650c0e04f83028167027c059446d903e11b21b8c81f013e0dc22d9c81f0b65002e40f800b17262e9a111c655044510ce32a843290bb13d46514859903e2e42429c81f171d211e27a8ca4865b03c41e8832c88d311a4286484588de157c2c14843922a1fac22584048b4b24842d2897f0771193e48f855710a215f2316c64f0c59210647587b6907f03c41e88322907b1fac33c42f3903e13d404f8c7305e51a9632a85b50d4920de2358ba8800f) (ReplayFast.packedGroup 6 0x6042fc890c927324543f58634803f008c00f890d01d605e40b1408d82c605f4486404b922e013c036804b011924de1ce88850c2d1ece48b806f07aa154229dc7150f6514ce29989bf0a7515ae2b489f10ad516ee2a685ba926b13ec24c44ed89f61da2274c4e908d613b2282c505121500ee305803b120923de3d38ccc90e724341cb899503aa21ca40ac91f102a155c1d1854e91eb226443648ed8fbe1d52473c755014e10dc48b44bb92361c5c25d48cb8192199c4348184918b246c3a787691231180617280390c01201e1c7870682cb0fb447283be806f00dc0b2457b8e5603d229ec7171051082e2bd853c80071e7410580028db3244c20186d88a970fb44708806800713fc2a589110006081c0f8481590ae23da3bec92107da23ac1df81af1221177604a829304ca13945ad85dd168d07f648c848f11d607f2278c77b04aa13c439589248ef7203c394887689e3095423788748433199c10c818487e71dec3be83f304aa13c23fdc7210b0222843a647ed8ede1c1a2bbc5810272243c2bb83e68307060c48f4259872e0e7412c890c8fb307bc37782f0854b243409482a48dd3143c00181108203018408081f087f7093c1fd42af92320dfc374875d055d106e1f688e5076d055e102862d0cba068c0ec40fd9222243c20d848711d615840ab80fd040a186437688488d5701bc0ac40ed81da1aaa3ddc91d0a9a221424d479f92420f3c17a88a289c3093c35c81f488871c84221426d922604c4136445b92261b3c22d44b9873a249443c83891189110622080f485ef242c127824b09720bda057c4b5016202bc270471f912e21b21dac1a507691c1e470879f13aa149a2dcc21f0b72334a1dac3b50a4d1b8e489838712e61b422f9c71f0be51b5e49088f507791aae48e81f109521b8a336c5810e0d05fe1f688eb02fe2442326c2430cd905ce071817283bb065411e81dc813f1aac04f890c86af24743f6898906ad0fb61f6891f11da2462229c46b0c9a2442217c90b09561f8c21743798c821f62149c29316de02541328b49168e25d45b841f386f207ca199c0b708a506c619981b0856f0ccc15b46638ede198a29fc0bb0a7d07e605781f88d830bf409582f50d82205221fc7fb0dad0dc61b8891a86af0d5c48e437781b60dda1dbc921087e0eda3a3c7471221019615f806480bf023c02f45798d7a15e2088c1111995096e12d87ba8f3f1e7c490401d803a00640c245978046007c0c24169821a05a42cb47d98fb2239a3d9c801106d0bbe48e80f1072e0bba2a8c551122d19c63fc879e894324644758670843b0874287417389421eca030c173004e0182213c885084d14fe4868255111214fa09dc13b11951b8e13c87c48223333416d811084c3242c1308205090a0b8222fc45f123d021e48b82750dc6021c1644933922e09ec0934695809e12ba2a8c26f0585137e487825109bd14fe2a1869488a7154429f4249849e010c0b741f9922a225c22940519222066c124404780a2011c0fc4931912e1fdc2b3402782e6009c0b54925924a21c20b6c96d02d924be086816a836b221401c890c80cb01940da464592321f7c47086f50ede1912393c3890e4d24a648d87710ed1223644b87210acd19ee446867a914f065409e80e9020920de44184c48f672d6c487890d168e142c45347ad847a0f540d187b282b3068c1ea805882ab05640aa825c88bf204444c845e8f4f1e9c3d6892c8e0f1fdc38346d78dae1bf2259c6f512310e4e490860711c60e4a1d1c91f114a179a15bc1b110c90abe48c87df08c907fe259891883fb1f8c1d141fb83fa07fc0fd82af056e07c20ebc06d106e075a0b8c2430f6501ce487817903e204040b8404b809620da02fc07300bd190e321891c811301340444927922a246448d876f0ed1228e451892087d70fac492c9fb10dd248e036804f05991c1e44c8874869f244c11f834e88af04ac2b389cf1132171422b891e8a73243c0948538858b245c38382c4906f245c0288707106d10f65ce8665177210f2373c91b0e2e1b9a423c913047e211a429c91f114a214a279c47f0f9e13ca46cc9150fbe1c8437a8404906f014402582c486e312ac46c41b181c613945b288af173e0dc40d880708b8b2214437418d92420f4417a83b883132eac2e2418596de2dc40c6890d0a16243c0c4818489031f4c3b784808d0f095443c41bd839206f431c446d9242100c3114387922608f40ca86ac80e3038c2728b65115e0d2c2368687172a0f4c038883709d904b648c890b0fc6242c48c838707d22444247812c91470fa41f1435781de0d5c192405b80b60c8a3bbc3b30c590e1e1c389188ec311542eb46b191460fda096c0fb025914e60bd8172868f1fec1a344b9891e2442213c91d0c3214e43bb842686fb1ac40f74185830a07c212bc25706f90846490876109710836108820d03e1041e0d3810692131a0c457490780f206a402e490592220fa408581ec8d9b24441f486cc8d5f1abc432425b89a622bc12d87908bbf100c049814304a2177a481cbc905b120fe41f891c8307162c4e28182905b20b448d4901809e07c247fc8eb0dea195247ecc950ba923ee55f890b15a6218435a82b38f3a13fc15948e9856613a447448f9899e317a474c4ff0f3922561cb8d1a854b0a94486474d912a21b235dc609115900263f088e90d76)) (q (ReplayFast.packedGroup 6 0x231c2d684ef103f11ac194421f843e1ba4668481792162b4c35a8478900f223c34184e6855b246424282ac852f09d422082968ffb136c33247f59242100c26f463187d2066c31847f392321dc4120454192361f7c3b8854086532ea4447432586522624192408b8876016c04546af92222eac23585979766240a103cc5f11e21f643638c7d0b2e081c633889b0d5d02ce05988af0f221f0447947ed8df62d943c886e5169223ca3b9c4d311362d242858773168d1b562d986d48e4b002c26d85c70cca1c92114c6fb04511f6664b88328ec7325c41a45d5992e1752230c76308c11df63b18c828d3f1a7c23047798d3e320a16ccbcb05b113be5e5886485270a4c5d14095812a2e8226dc0951745002e04a800a813f027c26d44e7813e139a269c09f173d038e07184d289cb038c27240b38166134a274c4ef03dd046625581188107020c4884027804e243a0d8c1b109d1183630689128ebf201c490420b8c0a082a313c62712251c4e40c87d8850f205c14346ff8ef2246232ec65d121d19c637f8912897712ec48d4459912e11622b5c6711241137626e891a89eb1db427a43b387662462054c8c101510abe06e82ae8a7f23843be42f784a20bda12cc38904b111a63f68920866702ec199434d88d2242a171c34d124109c60088270844b0b8c11243b58ad6246a0fcc12b076902c605881f8816f02dc29f43478ebe0d1a21fc7130eda10fa1c9c7f9072515be48a88a10add1b562e386d48d9308fc364472591620a0236ac6d5050116a639285a88df702cc27245a9889616a237bc911175611ac12f469392222ea427f825e8b4f030c03580a487a71e8c43c42b3912e1a4a075c3d301d50a4624b8822850f157414841238226048a0f5c90f114a169c1438204834f1ecc0f5418980de0f540d386fa82e30c1c37b40eb85660622017c27b005d00ce0b8824301d607c406280328a07008400c823d092a01a40ca85028f4f24841ba86228f1f1b2c399425384a6243a3a4c74912411de624787e30a51044e089840485f70bec48847738cb6243a381c7791241150e49083d105ea066c451422b899208aa105c1ef0a86082a318c3d50c61101e3ae84068c63249c1a645af8c6231cc2d745518e06245a20fc91705ca24ca1dec7fd0aa109c648e801504e2217a1c5c9211232121c20f847107da23741c584650e9e1d741de83d5122d11de23b891888830b4c167817a885b10b42204767917e242a32ec5a713821e3a03bc09b00ed14b61f688e1076d0d765758ae9019214b41ae42038cba080c48843a18c920e84456425d921a221412e475b85ce20b20b6c16d02d51d26184893a8e5709dc0f847078e421fd2381c2e50f6500ce01980a480bb068402e46ff825208d2048c09101491b2609b845c8cf31b2433c46e5921e2d6c28585dc8dab10f4458462784761d6a306c6cf0fe50d361de899907c505ce0b984e6824b049430c42f18de60bc210ec21d02210d1648a86f5114a189a041c90f123e0d341a28083004d0e6e47b8cca8483246437a8702844b09041fc839b04490c4e48b82bf0c19041e18981068ba3248436b83b9123e04ac17e871e88c317446398c8084a72294129434b81c60d2a08cc915121e113c35c87e70e42118408c46258eba1d222eecb65115d163642989188a6714cc48e458982560c2437f4555912e207a28cc91f0b1227ec2c6450791421c8443844f58fbe1bbc29444ef8dca1b5417844dd8f9e141a25dc7d50ad50f9645084ee85f71ae4247849084bf2edc5e6425b819621ea02ac055122907b625e85c482af137428c412d923615ac24c87710f4503ce48d84ad097627c437340d98e2e15aa02ac913123e015449083d512320c4c10b891b034612b445087210fbe231449487990e7a166c3b388ad05de243202ac0551231028e38b883680ab244c48f891b00aa2afc071892107aa068c2568d2d0bba35d45eb80a3013a026c3c283750c160eec4518799077232ec1f283e112222ea41fc80d90fbe245206ccd4b0002337448d83d50dce0dcc62f8cab04de245463988a10e4224a4004856b01e617c43ea88ab115a21c4026890d168e247468e835706a221fc12d8421000e18cc27a40a392162484256891f01b20c24051891481b30364462891481b312b449083d51226068c48f88a31222189448a40a391421c843b5892905f602863b680f280ab24841ea89130132024c05180a11216246442e812d1226247c04c892107aa025c48c80931216246c30581a3095a085c02a821b01b2242c48d87e3091e097c217844909c624d206cc91107d2042445181ed0e9e01e406c412d86ea154425240d986e2138c21740559226026404b8921123206dc10b891b0992182c04984df076e011448883ed01b204b402a87ac825b242c35c83ed07d21c1c48c40d989922444489809312aa1ccc485812d049e123c1d980bf01b215540ab85988e0f1f8c247825f092211242aa84fb0259137e49081af1275097e48586b904bd04b648586b9025901ce26f8072843317f410c40a984fe20c416140a79236029c3e7872b015212620b0c89902c10b4638b86928203213c4288482808b1d741688916804f244408580270d9a241402281008ae31c1c49042d18ede1dcc31140079996333416880070f4d044e08985708767123c3f183b2927724841f483b68bf3) (q (ReplayFast.packedGroup 6 0xdf43d8806f12b103561af80d502a106de48688330c35054e0a98915118a107c48e41539226054c201837d1232245448d872112a606dc420876d04aa16a40f641b782a6244c201891b122a24641be872112a61fac0db841b047a244a20dc39f12ae07b42c384fb0cc106de3908913028a16a40f64153923e054c48e891b122e085448a8947036e251c4ad815e836f24641be848f05ea106c15787eb1226132404c894f042e06dc127895701f6181427d8776929f1c84146894e92b708f448949478346244a0a9c1531226257404c891b1232134c48f8917012e0df4247891512b6182c20d82af0c0a255c0db83f682a7246448b895b123e244c4ae8099012e182c20d891b09a6251c264837d091e085448a87eb12be23641ba8153049e06da4afc919122e247c48d84d312ba244c04c80970c16188a4aec95b0d6d1dde3bb859e92b7068c4894959814a12ac291881c8af322742bc49578fd6130c22582f692ab246433183a909f51e4e12a81ec84c71e4c13140838c922284041421586fa246442e891304a2024c10a823d073d254e48d84bf0a81085648b89151226254c48d8721080618bc486837d028a04f40a08375083e069c48e82150b8a2014401813e8e4f04ac17a872692a7244c1288093075506de489813d036e1cca1f5c8890e2e0faa4a8c919091a225c278494f879e0dd436b437d86fa245448c891b0eba1da241ac563115621923bfc6cf0e65133e47e8835099e1dfa202c4050276179a1bec37d1216177c489437d86fa242c368890b122e0df40328913027a05040d34361923e2214390865f06c1251e30584de86fb242c489825101260df411e839e8cbf16041f2437d9232244c0a289151222242c317890d0cbe2474442854d1236131c402880308e60df2167c2cf05a624aa32fc9171216244c1288093083e0af415f86cf047a0e7a1b0c68d0105087e696891f1a86351469d8d3d0cbe34c41b0821e84433474110891c91bb15940cc833f0e13347448e891f1a5a10843bc4365995e219469d8d3d06ca19be2e48199197e176419f881b0bda21941b48d3d0446215c1e586e90e110cae1c4832a8cc71bd446e42218cc619bc1ee83cb0442088a341c6830bb924fe243865111ad23e61e58222919732bc43242f987960be2457ccbb10cb172465f81990bb21a92114c0b30d0608a2352c5e1067e1a923bcc5eb0d49088611085ed0bd6108469547098db60f74690866e8d6331cc48a85d311f21a7a339c6ef0ce517ae38485ea8cc71c2469a45d9998a335a2e4ccc30bb1002e00585c88b8f002c2e345b38b66171a1b4cd7506d116d66ba85b4879735d41e540c181822482076c0ed122d0bc617881ee8bef1ac4490404b8082012402545b7927e245a27ac0b31195134e3038662883b16dc48b43cd883a247a0b8c17112390c96192891c813f0f1c04f4287850e247a157c4f51231031e06382ae878f038c26940f7922a225c2b380f7080908a611488ae80d7245c03583c7079917d628785f50bed06063bc891482df06040b741a7922e0b941ba81a6860f0c1c48e459792222ea427f85968df71c8448a400f8632003a333c8650f390b5e2728b6505ae11e437d894682f7199c2fe817a916f006445b452f95d614bc57449099752244463989150ac622a41ae88e88e8300fc23142b198e624542d5870485530ac4154456398d231f40c9429591f20a5206ecbc104062efa011c023004218ca05fc0bd017e158a00dc0db01ba158a00cc019003618ca382c8f111f21df21e6c44107990b5e48480e282f71c140c2406b922e05ec1e3817900d60b5c163473f8e7e1d0445648d191a224523f9c6fb17651236475848d0fe525360958801076d252e07c84fa90f324345a3866710f116be2d78cae924f2eac49389108df7134c341889a8d5f1bec3fe89490cb62d1c26986ae884f24743fb84268fb31d043ec4257821a095a4a4c89b0d5d251e5d988f68ec722a43b1494588ee11c24a1c633115103b602680ec8367150c0d9494186721ffa3eccc8b0fb117de2fb850e8cc7230c331493f84f60f3c026493d8cce13623becc670ef9232e44d88cb09a520ce48b827b079e0d0c0268832924f226c49348ed9136231a43fc2d5030917de2fb839a8fb331cc45b477d8efa1f6241bc89110fe21c2321c33f0efa20da183c3070c850d0e48b827b079e0b2a1a0c91704f60f3c16140c386820d0c0b640c1879e0eec476891880eb242c03a80c30181153e48e87890a9d24d62768918926704ac097837b10d91a465ad890f0fda11e4348432792222eac2358326843f087c6904927976623de23585ac91c72e5441145b780de16da12bc257122123663a7891a8ef3225c46c4693819206120d9c693172a10f206fcc670ef1003e00781b301bd237648c87eb0941230663484ea917f061444d4831922a20c448c441d91c61072455ccaf196216c465587cb18bd144648983e712e614422b1c563122920d641a85d48dcb038c3728b4890f323cc44747ed96b61fb2432c219111d20de66a8cc30fb31f6441acc7318f91c9e2e2891c8547244c1258097078100f61c48727054617c401e469191361a44269438588060bf41c247c181c2153448e83cf021d1e4609582f511dd038e07188af0f221f041a5416d82da243a419c44102f120c63ef81228b170fb41f4858a9047) (ReplayFast.packedGroup 6 0x319c63e8d2b1a3a06744548199003202fc10e8196834f246c3f181a685b313945ca8095087a097c1be822880e3223c0384245972a2b540598b9d17522ecc4888abf09ca025421e890b12060b6412284e6800b2e5456a80b3173a2ecc4858abf0b0a16b42778005041e032c273429f813a0a7a20dcb950835168e11d867087d7246c38b86e707d61984258859f8eda09522c8c56510861a922c6c8591225106e463841a853f026c14f87848b0b02cc5ce8abf176616b427780dd062515c648984030cf90c9611d891d01e20f440d1878910be076c03dc72b123a03bc03d832486cb18dc48c41d5923a0e5c1e8827b03aa20fa038cad512162afc266824500e1088604a85c6833b34ac48f8d1d123a0ac41b241979a3a24741588c670aca31f419f8221103634842f686db06d232fc1118caf079622a41ee80190cd5063e0ce818f123e1bb40cb858489ef071427b429b8e420a6a211c423124105ce55f81728a932afc40b452f923a0f6c30a451992361d743b4447b88f60812035c06b122a246448d875d0ed113de48f87ab091a11ba0b9c90b15a61ad40b9448398e6245445888090e0a23c42d680dd0d8d106e481881f05b110362b18cae8677243c45085810cb90c9e48788a50ac2103212dc3ad123100c645a8912805300c40d08028848b14bc12d4119857a0afc365406b922a01ac48d87210232243c48c87df0cc20f9449480a082ab143c2fa854904b901ae48a890f1236106c48f84f70232106c48f8493121e24546958abf122e32ac19d891b122624842728b95012a0d845eb86d5087a22c4358845518e62e745ad86d9121a2d1c285834b10460ac428c824509060c9c2b18919197632bc2e48cbf0bb2337419f835b0bc2245448f86f50fbe124c4528d2b1242100c1ea87210f72044c28786db067a350c0358d411a62348468d827b05fa055228cc9131242100c0d18639029a052c1fb83171016163448844f79216113c0c089188907243c42989188837245c19d89131242100c0d183d50dae236448a876912310a0e2b188a90f3a02fc00d82828823032c297821c843f350c249821e879b22844008721110a1042179c8850b0221d214acc73122a0a5417943c1921e2454417890a867724641d689148627136427341eb88421d5a044c91d122e09ec1c4817105fa0f6c1da875505ce0224189829882330f0448b8119121e0cec0f543c1922a0eb448c43b1923e0e3c1c2c91f114a0f3219dc9211226068c02a891d07b6245417e87991232246c15e86f504f60e240b887850cf2242a08cc921123a245c489833b19562afc2728b95012a0d845eb86d5087a22c43588455122a2484489891b0e42245c462890f1142352c48e827b07b631cc5ce8b5b0a160fc42c081c50ff6159c22b8c5f01e20eec5a3834b10460ac46338c7d1232337448d890f122a228468e891d19562d6c55f8769125213ec23784f7123e34b44888421023232ec56a890911950cee486887305dd055648a891f0dea1f7c48685811142011429f81230aae205428c839d02a90a6e46285d083d7247449082fd05de243413d838902e224544878913080611b40d189190f4e23641db829b029a246c1f688a1070a16042e0822f0e420cec31f824f123e191c0f543ad92361dbc3b4437d8196083a1b0c4e50dc90d3e4428686866705f41994027922a246c48c802712421c841fa433384a21d0217cc2b111e21be401188be85c3095426342d5896a1892168c9210ede20342b842cf96de2dc40c58185030e0b3a15ac317063222e2152c7e70956120a14fc789114d098e3f18620842f22143364215812608d20fec68301c5079e6a583dc83cb1c8438f41b792321db40fe41a789561b9a0b3c6a70d7a24b20a9c76f0e9e1e7a035c36700d505464478693100d04fe34581748107346c32c406b8b6a0be2013c02712320df448a891b0eba1d2a01dc3330409009e48c837d122a1fac489891705ca246c39081511222092c0d785a3004e2434094823f007208941a7873309920ffc3aa8541036e247401d80b1112e18d4237873d05a21c1c10b839d094a0a94137808300d500ee4898027121a0544488824b035e24641be89150fd6246c390834f09921d541468099123e0fa4366803b038e0eea041c2b5053d009e4898151122206bc2d1891512361c8448c837d004e02c444b8953027d009e0a88911123e0fa448981af0b46092c48a891b0e42245c48c837d004e247417a89530106245c4898027123a04f40a08375083d020e041856704c6030426483c0827f11bc2b340279226054448881af0496247c48280790b46245448d8721122e24641be87eb110a197c01388850e420504347880510061a2c2a0813e804f1ccc4a981530b1e161c12a84fb097a1bbc2c881670d1a0d8413e8027075a0b541d8870082a7247c39380831159054648a891b0e42245c48c837d0fd6244c247857902a202c437a88970c6a1b1433188eb030212344aa84fb022606ec3b7876d0e9e11c4021846f121a180c2af862d0caa077c33f864b11ae167c0f381e50d4e06bc085879f125a05b448e88810d190546489837d1232245448d872112a61fac0a884c90132025c0a9844b0e7a085c0d34153842a246c48c815106fa24543f584c9105a123c27182e082a3054c4868039122608fc094891b122e0b9410a89151232))))) (q (q (q (ReplayFast.packedGroup 6 0x80e40080a283d72d74487890b0d6a097a04fc8e30cb6027a041c1eb010503763be8089195e03720cbc921032e149a0edc9211002149a0eac21d0ac906765ca8ad516ba0c4c487419793f214520c6c0230419060e25586750455059e49088c307250546222890a8293244424386510e8d051e45286f50c9e155c095852d074504ce094833282031c4415940c98fa61c5c06483b481bb159465f833f06b6032a06dc60b1275032e36d833d0bda0da411183cb07ba350c10f81eb1a3503262588782818317bc2dc408d854e1762044ccbb0b9101ee101865680e3247c4288314806f0c5c18c86cb005b244c3c284128053212c42681670201001603589150a3a2484002890d04e224741cb80f107a2244c0d1815b003e08ec094808d064a076c3298029006e00b40f8891f02560f9c13b889704960c84259891106c6060a01bc91d01e20f440ed807b1089001628e8921000a068c48940059232247403589150a3a03240608ba9019601c449083d105ea0d5c68e8abf09ca2e54110891b19ba1f7c00284ab091e0d9437588c50ed620b448b8cab0b521c842bc89291226317c04487870eda1f243ea852f09da11bc01b85cf1a9632ec12a8b47028e05245eb883701c6168445882a1173a11f434f8bb30dd211542d685d70efa2372002cbd7122a147449080c900d62474485891b0e42036c28c891707a20bd448987690e9e0eec494876d04aa054469680c117520b6455f84e5172a08842978b47048a0c342018d4b195632ec56a8cdd06ae108468e800508c2115406e891500d61474064891d0196248406d85191956030448b852f168e09145d482d9157e13945ca8221061a0014230845512361c841e882f512261da43a783bb12521db412a8151080620dc1f08d4b07fe0fe465d8ad50fbe33740388d1d0dd60fbc1f888890e3222745ae813307b210e434e869709a2012c1cd8aeb059e175c474819918d2190c38440dd98be319c3be85c910ca06646578709067e159416d84110dd218cc27380dd1165054648e82f5112e0cdc25c843a81b7245448d851d019224740c6874f0ed1032e48889190183150c48d874f0ed101c648c8071122a1fac48d84ab0a3a248406480cb0dd6317c55f84e5172a088404a8373122e14bc5a380e3087a173c5ce891d05ea32ec6558cdd07a20d5c210806b1a3a244c5eb840307f20ffc45887210af2231425d882d0eb6352c34f85670182150c3e485b708aa228444b889107c22ea431982cf16ba34b41508bb3069616b4447877d18e61e7441a40cb923624543f5891d0a3a0634390874f0cc101c648c89150a32245448d806b0a3a03243908cdd1976248448e82f507a2347455f84e5172a088404a8917195609ec2978b4701c610f406588c50ed224a4489854307761db420183f907fe2ea412283e104aa1a8c6a584cb10de159c39a830d03ca317c33d888706a222745ae869f0ffe001c22a83550bae0664384833f0aca1df4038819d0b09032e462818c8193245406485191231032648f8915112e246c390851d123a244c06487e7095616a406589210806239a065c567102224d2064cabf09ca2e5404a80db0dee08845eb88b1061a244c48f8915112e246c390891d122e09ec6558bab12223374695851d12420f440358d1d1216231403b829f0806352c2b3812b102221545a38919197600143ef892907d613b423084f118be082422a867b0efa153c02d85c90cde0664657891108d62eac5ca80e3173a2ecc2d68c6712162b540a884eb0f3a139c06480cb0609036e06d891b123e24542d48897123212340db88fe81b724540ea8ba901b6246c390891f123212343ae84dd11d6090425a863d0535036e0ea8ba917ae244c48f8915112e246c3908ad51216337448e851d124201ac55f84e5172a025448b8cab04f6231414f84031a96159c4088855123232ec27b8951168e13b45ae888901c60d2c25a8c5f087a1b5406d83b5116211843be82e708aa17242db8c73032d0a6e237875883ab24540ea85191231075603582d9157e13945ca822117ae22c41868913123e245444b891b0e42337448e851d12420f4448b8cab118a246465d848d0dea23ac3ef87690eda095432a829b04121c6425a840303aa317c1da8d4b168e1a7c173800508aa16dc3be85c918e6065a12fcabf15a615244034037923a13945ca8095087a097c0718b4701e20e5c11d8129006d097e48e84e5172a025421e825f01c61b0c1078b4709520e5c175419392261e1433e415195aa22a40c9802306ba0c0c0a8420d8032083415c451d922a0eb448c445392321fac3ba867282a32e544888bab08d6054206dcabf013e03245ca8abf168e038c5ce890d1046147406d817a8627161406d8453099a2d1c55f8879062514765ca8abf168e038c5ce890d013e24f4411415182a21e72222c51d0889164633189188b0b2d1c55f834b172a038c5ce8bb3121a2b54038801d0bfa05ec43d802102a21332038cabf06962e540718b9d176601c216ccad512162afc2728b95012a10f412f82d904520374434445b9222042c12583e911b50df62d18912833b036c10c409f972a2d1c0718b9d121a027c181819c860b32ec48c8d1d123a04442c842cf922e2dbc5b8818b059e061c3c08342853f244c1e885a500ee0c1414f845a833b16b43618b95104616b4229817a832f) (ReplayFast.packedGroup 6 0x22463388b70455011e48982a70346027c48c8473000e242c48a87210fce19843b680b7121a244c48781290cb60a9c03983d5122a246428c8cab157e13940038ad312161ad411484db16ba11e43b982130b8e1f9c25586e718be173c5eb88b10d62115466e88c51a9631cc696891f1692007c44982b70906319c63e8cbb019632bc2b188a911f618cc5d4806d07d2042c1258047058902de2d484bd0535027e0398915054e247c1ea8919016e001c48584ab122a1f9c390891300e6246455f84e515a61ad411484db16ba11e43b98213121e352c63985c70cc21464462840f0dce15043b68cdd01e232ac62f865b0b9e106c358845517ae027c15880bf0b521e4a05fc00712161ad404f8c6718fa0a9c1ea81d7121e04a432d8b9516ba2b4c696891f157e2d2400f88bb01d618cc14188ab1976032a05bc6d711b21da2039c007121612ac48a8721122e137448c4007800e24541d689188013227c0044007800e2452026c3d50c4e0afc36b403f923213a40f78205090e0aba005c7d5110214c2003c913000e0ae4153891f07aa068c46286d6800f245406e804d0b020ae4489891f01ea247465d8919054e0bd413d83cf1a3a337448d84031a960ffc1fc898100e62afc27288c50e42141c28c88a107e2071441b879f07c60e7444383511956317c276891117520fb41f0843b019a156c27f8009066a0cbc17d800b17ae01540038ad5061e08a426d81b311621a7c22a85d703321c2419f85650efa1be434883c7007e2d1a026c915054e01cc48982b9123e03d448e891907f20ffc1e782f5118a14644c083e3026602dc62f82a712260ae448f80f5123a246428c8cab157e13944878b5d03fa136c46281b30b8e26043cf807307f20ffc48d80dd079e0bd41f183e102662d1c0268597061a1ac422a8c73197633742018d4b101202fc0ab8088816f246c3ef80b70e3213b20abcbd70df102fe655891f123a108400c88f1045622a463e8c670df22f5a026cb5d157e0d2c462890f09ca07f413d83cf113613d41678ad5009a12ac3ad408998e632ac48f891d084234741588c67011208ac63e819911521c2405f81d5067d04ce48e827b0f8a0cd4197813281eb03d448a414f8b02221434c854708e61aec3d18783096a10c42bf85c30b7503d606e82a71226246c20180730e4203d4138891912521da42cf81ec81eb244c153891b01ba100c32f890f04a21c8444280730d32247c094891912521da43b6825505d207b425a843101ea16ec021816e81bb037448a40ed8a8e11cc304891b0fc61ae4255848f076a1cf42248157094d037648682b9123e14bc153891301ba028448c403f923a0f3c17a839704f60c8c1c88251025219c40ce814f078a05dc16e803f01d904ce48e827b0f8a0d4c1cb890f0266094407682dd0a71067611c824681bb0a9c48982b9118a24344c0891f121e0374088c37d013a01da06ec90d121e244c153891b13020374264837c81bb243c03982a71226246428c891b0e42231466e84031a96260406c83b518be31cc00f890d123e243c0998abf09ca2d2407184db0cb62d741a5889b04262f5c45885c7061a1be42308cab08aa0ae463382e7054e34b463e811119560f54083837d0f0a32ec13780dd009a250a0b1c4ed1235032e044890d0a5e023465f833f06b6032c6658ccd05b61ebc0b183a70c2e2254432407380e624520b1c35f0bc20da411183cb07ba350c40d8d1b04f60e5c19640c99236220c06440d992361f4c06c407787aa228c03b860a80e70a9c0398919000a244c050c403123624a43b480a107c901ce48c82b900e603c448a4155857e01da078c91b121a0a9c48f88c512521da4390876d04aa03c4488890d054e24a448d87690eda095428c8cab0e421f7c4628cdd000a22145a38abf09ca2e5404a890f16ba07f421e822107aa34b448f89131302100c6a5887103da1c9c44e84b50b5210b4218871901ea228c65d84bb048a317c5d48155061a1ac40b18abf168e038c5ca8b9d176606720b1c45518ce1f6406e4117896a1c32078c3d50336228c318872680e7245415386d9054e01cc0d1891280e7352c639891912360a9c3b4876d0e421f7c49485190572231466e890f07aa0014696891f12260fe41ff8251047604cc094804b043a0ed437382e718be03c4442825505d207b4039843104ea03d416480430882118a078cabf09ca2e5404a890f16ba07f421e82210b9e0b9c002835f1956196c5ce8b49003e0d2c0f886330222106c13a85d319762024164845511e211042eb856502c60cfc07882d4807711cc48b875d0f9e243434c847f11aa09c444282a10a0212f41bb860503de045c01d42a1922e235424e429f9232245c3e780c70eba11ec48b40a7814e246a05cc72105420a7c27d40a78e42221420185cd014e09543b288030cc202e43a18876814f1c842e681ed08621c842e6888510e2131c0f68805096a15ec3a280a685ab0d6c68d87788573246448a8519122d0ace256891b0e42137204fcb95121e2afc2728b5d03fa2e745698549013d05560aa890c854f246449083ad12290a863e787df0e4223343e1429f8fbe0b52138c90d0d3209c214dc88505c109de21884c0845308a41b042718b1e1b72115cd1d1a5a32ac65788ae80e323ac038421f8ab223ac42888970fee19fa10ec4ad0911083649087f90f2d)) (q (ReplayFast.packedGroup 6 0x23ac3d582ed0cfd063648a87df068905fe3fb88eb0ae61cec26282f10de620840b0416d896a09da0adc90b01ee246448d800702b611cc0db80b10f15056e028816d1236001c48c82d1121a056c48580f708e6001c0db8397079e09ec3f184ab122a02c444b872108661d6c462846f03de21dc31a83430b6e1e440bcc7370576022a0adc919123603dc239815a82db246448d80f7123a11cc0ad4029800e242c0db87f7091e1f8c47584ab112e1c8437a81e502a2087c41684bb0f9200a433f813b04c206ec3a8415b800e242c0db87f7091e1f8c47584ab122a060444b87210dea0794383813b0c6a11c4440867f03be00a207bc91901ee246c0ad800707d61f7c48a415b92322444486891302fe04a407b824b01e60e92092c91d1106001c3fb87d30e2e245446887310e721d4c092853282ab1fdc48881af112e1bd438388250b1615f412b86d281ff1fbc0c7820481ef2464003891b05a2014448a88970e421f7c37a80ff0a3223142b38931125203dc2b4891d09e217c413d83cf0732073c1a040ff800e246c48c89150e4223440c080430dea1f7c44b8c7305a2317c488891302fe092c0288bd7157e13944868b490cb604a407187fd0e4a22c434f880902da0ffc28c8661031a23144948cdd075a32ac3b68b5d01fe0d2c49386690186042c13d839702aa0e5c13d8d2b1956245446287df000e225c37a8721022623440c084ab01621d6c23782bb0b6e21b443b81b90c6604ec041857d104a34720aac90b10aa056c0aa886d10be1b4c1f6840482db2444489817f0496243448c800712361634168410b9a56001c48a872111a2225c0c0891d1a36124c3fb873f01f213ec2a986c70105030e488824b025203fc11281af000e042c22d80c308c605b424b817906620a5a0f3c3cb0445075617a893a836323640a984fb0a96117a0cec8990fee0bca0bfc91b12320634487412d8be204b2099c7630266020c0cc8cab0bc213f40bf418d800e24540c0817712521132075c0eb0ec21df46658ccd05b621fc4934177800e15cc0f2859302c5050646085ae81e30c6c18f83b8819724743db82f5000e1bcc475889904b21bf40b0827d06b2204a060c54d04b902fe00385cd0e75014648a89170a322462023cc730819000e011801b0005001e003891f054e014402389110c62231448a4007800e242c48b885d123101460288918816f243444285810ae9014648f82a7008e2444003890b123621743f18913122e06bc06580bf008e244415380b7000e242c028891b122606bc42e8917123e2454050893b01820c4402a804c819724740a986610e422452060c90d0a9a160434c88850a6e17a400587b91216244c0d787e309560fa44a6893b10ea0bd444f85c30b7e141425b851f119e1eea05fc3ad122902de0028051054e244c05b80a1122902de05b82a7008e24440cd8051123e0fa4003890b10ba245c02a893b084a0c4415f860d00d502de1d6891480a3014448d40838ec621f40e2808d0339014648c80bf010601444894083923a011c48982a7000e242c041885d122d020e48881af123e1e7c46289148017234c0054051957e1394003890b0d6a2b4c11484db008e19942e3890f16ba1524065830d054e014425580d918be1a7c42e8cab122e33741fc83ff122206bc48f810b07d2092c0fa80bf175634b45eb891518e623143b4892910121e7c3b68d1b016e24345a4865b03620f5c15886690b5e07140468199067e020c06085b103f63222028c91f017e011c003890b10ba245c4878051054e244412581af02160fa446f81ed028208ca05fc919075a2452028c91312320a9c02389110336247c487810b07d2092c0fa81fd07f201441ff818d19ba079c55f84e5000e242c35a8ad30452136c33285c717562d742a481d508d6240c1868b95017e13342308005095634b442e80d9122e32ac62f80df0efa245463980f1118a1da449486690cb6150c3b680b710fa071468d8b49011a0664214833f0b6205da0fec919008e24440f3891f000e242c15384ab07d21f8c48a8721118a1894212891683db066c1f48425057e036a0f3c9190ede1da448a4047808e24641d6891483ab08a43f94145828a171448641739a8205ca0e2ccbb01e903b6076891a833b066419f819c83670cfc0bbc0c101070cf42f6814704460f2c0ab808302ed05fe2b28147067e05fc111419d903617ac0b7815711f1011e0d9891f054e011c184819d12262454462862283670a9c02384031225067648b80071216217448c4047922a001c0238419123105fe40d8157079505de6a281e682e735141b3416f9a8616d20abcd4303cd051e6a58368826723f42e440f58baa1722075c4550b9100fe40c803e805300a448540dd828e247a06dc0db12410336152890a819708a4357407180e2247a05fc25f02e5027e470817e8113098c4854073891a2462007c017001d011e0238915075a2462023c047123501b618686b0808f0a9c48981a3000e2b4c48586b5157e2d7423c8913008e246403682a7123e247448a8073079e1b5c46c876880e7001c48584ab1232245439084dd122d01b6002891f123a108448a8721000e242c3f384ab157e139456986b50452136c3b982131a9631cc2e382a7130214644628cdd076a1b9c48b8cab0f3e0b9c62f859717ae16dc2e7880919761ac437c82f9099e) (q (ReplayFast.packedGroup 6 0x1c168801f0222242c36c890d0f82011a085c90f1236042c4888919000e0b4400f84030222242c06f890d0f82011a079c919000e0b44088890b003e100c06f890d0f82011a072c885000e1fdc44c891911c21dbc1d788c301e61482023c01f0806037c48681951232001c07a891d01ca011c29640df832a007c06f4111923220f4003410b9232245c28c8914820f245448c8007050e20643624101922a007c462843681f3245448c8007031a246423980070dea09ec00f838908de05840c788270a8e1c4a07bc91505fa0f3c21b81d50e9e205441840f5921a007c0d782fd000e24641e7853f071203d4072843a81eb001c48a88a512321bd40c6853f04f6007c1c48721036220c42ab8857102a212440684de81e7184c1e9400b8d36002a073c5d30d3e008c00d82191291039648a8919003e001c3fb81810b020f3412e87490b7a0a3a043c00712322484470851507ea021c48d40df922608ec09b863881871b2c22e40b98046006c05c8666813708bc0de8233013602740e682ff064502fe3e7816c810f1c8c38e861080db04ac3fc862280a3092c1424047862e0c641bd802c803f246400f8921075a2452014c1290289007e4898051000a001c00f80870e5a24c448a401f81be24341128051047602fc0d183d5008e001c48c88eb0052246c043872d000a1fdc48a806b0302225c3ef86f504a2007c094821d00860df42c6809d07fe028433088c5076a1c1c0f2892900da1db42f88937080a07c408384630882146a05fc0511232021c3968007000a1fdc1a380e51232246c3e78029010e1cb4486823b0186021c3968919017e243a06fc9131232245c043872d000e014400283470fee037c072c5cd0b95037e48c891b122e1f3c01480870e5a243411d80c3122e021c3968919017e243a061c21d076900a648a80291231021e043891b0186014400280071226007c3fb888d1229030e028806a810f246c061808681971f3c3ae8498818701440238005000e245444b888508b2161c2c78721123223ac27d87df043e1bd409140a7817619a2043c087122901b60d183d503ae0394036408780a22434489823b0186246c0538007000a1fdc39080cb1232037c094870702020e7449b80e707aa068c10e88c503ae0ed40f885f1010d039e1d6892081bf243c0038051000a1fdc0bb40cb8a322462061c91b122e030c48c891500a200144428047000e0c043ef86f508b21f9412a40bb91da02ea061c91b0186029a05fc00700a200143fb8347017d030e486805100d6001448b8915008e145c48981a306fa0acc48c40bb91ee0ca427740b98046006410740a792322454014c91b008e01440028929005101b60d18200808f014400280071236011c3fb888d1229011e028891108d62e545d58abf1692038c3148bd70b5a139404a86f7120602e4486804700da24840cd837d123203cc62f80df04420c342308cdd095a244c04e801f1236029c0028007122a31cc3b488c5017619a408881551956042a036c915075a2462023c047124224641d68914808f0144003891b122a00143fb888d014e0144488846b157e13945ca80950dee2eac569890b0d6a08a43148903000e246c48c883d03d6133448a87210956137465582b117ae1e74023808d18e6222c2d5822100da244c65d80f519ba0cfc1ad80b904960eb45ae8181008624e4002890d1692196c2c6829507fe06cc0618d2a814f245c0288005000e029c1088918814f246c065890d122e24540288005122202e4489819b000e1fdc44b80a706f20acc48c40cb922202e4489824b0336245c11d812907ce12b448a80bb8516246205cc06b00a102d65d582d7122101de003846f019607ba028c00700a2225c48a40519236001c028880f0e5201dc2b3890c80ef244c0ad81b7121e246c003891905a201440008077123a04a407b88eb101e02d43798583021a039c11d848880a3246448d800701ee02e448683a9119a11cc3d182d100a21e2c12a820900ee24741e7827b09721d341da80bb02e20dd205dc91b000e2464168805100ee24741e781cf08a102e60288077123a09ec48d800712320b441e780bb02560e5c18380f708e611bc104837510221e8c48a818111a203e43ef88cd123a0e5c1e7827b000e02e409689250b6e05e416540bb9236001c48c80b501ee11cc48a81810e421d6409d886c816b01dc0ad81b71236001c48c82d101ee11cc02880b5121a0ea43d180bb101e159a05dc91b01ee2464239800700a2056c16881b700ee02d448683a90f461a6448e82f5079e09ec489890f04a209543c582090862045c29a8043066e0ce4198816b027a0dd43ee83ba816b247417a83cf04f6244c4878251000e04a41cb87c512820604198882a80ef01dc0038897122901de48d80f7123211cc0038077121a09c43c588850ef501de48c8077017602d40b1891480ef001c03b8897122901de48c815b122606dc487891b000e0b440d1837d013a244c48d800712320b440d180f709a61fdc23988eb02b6014448a81810e421f7c37a88c503ca04ec0898849080a03e430c8077127e07ba0dbc91b000e246407b8473036e063423741b78372246c003891901ee226423981b7121a0ea42c087a310d906e648d8007123203dc23985470c1205fa0dbc91b000e24641688051123a09ec07b8397122a063e48e85611132) (ReplayFast.packedGroup 6 0x92c5eb8abf09ca2d1c07184db0b8e317c18789150e42246400386f50fbe225c089891d0fee32ac2498d1b069624346398bab0ffa22c40738cbb101203ac0cc85e100ca214442786190a1e081c26c86450aca006c19f8ad3103602d4013800310cd00fe48888eb08e60ea410f803e80cb15f42c587d6805b001c48c88eb07aa1f7c37a801f0036242c0a8848f0b2211c43a7806d058a01c423b401b805a027418b87a6800731cc3348b47121a21f40018023003608644304009801203cc48840379226100c01b40638002244a013c91d1a36124c013405b9226000648c8001075a2452026c4d50815009e32c816f02e6079a000c001004e243c48d8063009a243432f8914809b009c487800100c6246c02683e5122901360268027121e246c4908063015e2444000805b00aa019448c859b0b2601d2032c23f035e09341f3859d00c9016e0318027121e000448d891912420134488805b107a242a03ac91b09f6242c3f184ab06e21cf4271876680b7085c486823f035e024c12683e70b3a0192000c921009a24440d7891d015e000448f879f118a2452000cbd7009a009c5ad890f00c602bc488891900022d1c132890d0a161774149866511621c9448d891518e61ac441e818d0302242c56a8043088e024c126807f00ea16ac65d86f512361f7c39088990b02248448e83cf04f6347466e80b7111a115c25c8c5f08de016c33487710a82046c3198241080204cc41c8d2a8003247449081af1236245406089151142246c390891d072e00e411f83cf04f606bc172883d11a2242c049824d0b4e0f9c499800100b60a42060c91f02a61da2026c027121e030402680ed1231028648d84ab0dc2138c416404d9242018c05780c101ae24344858919123611cc06e891f004e243c04989150142013206ec027121e246c304854702fd035e06080631236009c487814f1231030648e80c1122a231420f40c19232146448a40b78e2e18aa057c9151232146448b407f9756244405788f680e7246c46684dc80cb0f9448a40639242100c03183170632019448881af06f61e92032c92100c60c2417e891d004e243c48a88531231018e032891100c6248420181af076e0fb408889191236009c487891500e6247439080f680e7009c487891f122a229437a87df031a06bc20180dd0746157427d88310a522064245890b047a1ab2032c063004e243c0328055017d01964908063004e243c48c840300ca0444072891d10a62452032c027121e018c48c8921080622f405b890a80c7246449084031236009c48789150fbe018c486813700ca018c48689151232246c4908403004e243c464822680cb24440d786c9046e1ccc264890b049e03f406b848b0e421a12031c919123624543ef89170eba018c4908403004e243c0328911035e160439088a100e6247c1c683e9077e01fc490840300ca244448c80730846247a03fc91d110a1b8c0e3890b089e15bc060824f09c20eac3998103021205a426484a506da0e0c2f186a900fe0aa2060c915121e242c45087210782130c25f84bd088501ce013890f123624440d78403107a242c11e86ac80cb245448c891b1242100c013890f11921604450833b00e62454013833b121e22842c0891b123223243ef89170eba2484201806503462482039c91d0756093c2ca829e80cb0f441d58165049e18ea031c91b0e2e01cc4868065122e2484013890f00c6044411b891f12160ff448c406380c62474039890d00ca245c49084031236030448c406380e6243403289171242246c013890f01ee246409e805500c501ce0328917004e01cc0888119123a247c48d8027025a243a08cc111123e243c09f891881ef044448f8915114a24840d7840307120bf413d83b712320fb437a80f680e7009c4908065122e243c039891f00aa0c2405f4073804e243c488891b123224541d4807311a2063427d846f0f161cc42154065922a046448c40638806018a000c23f01260934032839f108e167400085091022036209fc91b0e2e24840d783cf0c561b0434084030f32203c408874f057a0afc09d86cb12160934399413d804e243c45e890b0126100c031413b92361f8c09f412d8fee1a0208cc91b0fbe1c3c3e581178eba15b2026c921034603a415e804c817f2484201823d08da068c05f40d99236233406c411192420c243fa410b880611b40d182b481ff24840d7874881fb242c3f3849e8183248411f8027121e04dc03180c100a903a649083d503461b5a060c911004e243c44c87f70ac222f421f88eb1216024c31c80c107f6069407e40638346018a072c921035e0bf438d83b7057e0af40f4878e818316743d440b7816e2482001c87d0006050205fc119045902de3f881a3029a052c1fb40af8fda2d6c487890d168e142c479886280ef02bc1c7403b80762482023c67703fd00ee461820c8017243c48c801f000e226408588eb12360b4420181a300160f54088890b0db21f4448686990f8210d40238009123a043c1c482fd01d206f421d814d0f4e0dd43ca86070786052419b80fe80172464003891b05a2007c0858473121e245c3ae800b0db2243401d83a9017e1e8c03b400b923221744854009923211cc00382d1003e044448586d9121a0ea43d1840303461f4400487f70016039413880c109d2082c2f285e9016e1bcc1c540479232)))) (q (q (ReplayFast.packedGroup 6 0xafc02b406580ca03843d689170eba1402032c009034624744428919035601f41ea804f00ca01d4232875d0e9e0b1203ec1ab123a246448b837f0eba1b7c232852508ce1f8442d838080ef1d743a782c480eb074c0d6852480cb1f7c48a403f8012068c48e891108b607743e3891f01c209fc3fb849a804301d448d401d922a01dc03e891704f20f6c01f890b0cb62434010817b123600dc00f801d0e4201fc3228897111a24c4490812b03460194438867b01160b9435f407f80ee01f448b827907b600dc00f806f1232246c5b88b6f030e062c48f807f0e9e1dbc38082c301d2248416983ff05bd01fe3b4891880fb246428c8914807f196c4868077004205ec48c891b16de2dc42ff85fd0bf217ec00e87e3090a2454390807f06fe1d74156852b007e033c1ca85db07da1f3448f8409095201f4490407f923600dc00f891512321da43a7841e80fb0bd41a440779236002401b801f0cb624340c282190a06244448a80c7118a107a03ac919122a1c841fa406d80562442032c139008d01863b7892080a3025c0184047847a085201bc047123600dc3ae8918806f011c48d874f006e196c486891700a2248423680e902560bf448f891d110a24643b8876d04aa155448a4051808e246c3b78918808f24543b48918806f100c490891b122a1c841fa8918806301440038919006e23ac01889150dea246c3ef840300c20144018840300a6011c18b83190325018602288970e42087c0914037806224640238403123624440308045006d018602880470062100c029867d00a22464018840300a6246c0a181a3030624540308911008e1acc12880070dea1f7c04e84a3112e01941f486cd03820efa032c4a31236019429680cb122d019648884a3123614a42f38079021a07dc0e081bf0f3604141ba80cb122d018648c83ad1229014602b891700a200c402385df047a068c0498403122a246c11683ab0dc604e412789110512031c03080bd053d018648a833b0409015e0188047000208f40d1809308060f5403786ab045a052c0a686cb06ea128c172829904de09a449182cd010212ba028c031008e243436c4049849e1cca023c047122a0eb448c4047808e245c485885d1231011e48a891b00620124487805300a2100c07f8047123d01464888057121e242c35c8053122a113c48d8253064e01442ce810b1219015e48f83091232232405f4053800601aa028c74f0b2101261ea81a30062245448d890b0fce100c39080490d6e100c48d809909921d543cd40499236245439081a30fce100c0038919118a198449487f7112e02c407484fb0eda0d3c477890d00a22442023c90f12362454390890b0d8a246201fc91b0fbe045a018c031122a146448c403b8076245201ec129121e04bc1f2403b8a322462018c01f0002245448b8031073a22140da890d05ca062401d8099094a0dd43d9403b922e243411282e5000208f4355806f034607641ea80a5009201f446283bd058a10741368131015a02ac04283ff02ba24ac0c881f08063246c48a87210062007c000891700de068c11e81d90f5a0f5448d89150e420b9401d80931082242c3a7804b077a0b1420e86cf094a02140c4805700a62434498865f123e246402289530eda086c12a82e900c100ee48b801f047a01bc0d183d51236245439088c5077a1b3c1cf8235049e092c48589110956103c271881d123100c64878507098a166c25e8929123100b600f81430346060c48d40098012000a015c8e51231009e0ca85768037000432682730341003e0cf87e8801704bc414400580060012004c0011225000e48d80030036002c4894003922a24643ef8003122e1d743e787210f85000e48c8007122a1bd400f8003001212b425584b50962006c489890b121e04dc36c8031124224440b3852f0761002648c800705a2002400f8403122500260018919000e245437a801f004e003c013800312260024015400f9242244c09b823b001e001c48c818d122a069430886390e3a1b14485400f807614bc177800f0256242c1c280df122100ae00f891d05fa0bba013c919000e0b444878003122a24643ef801f000e244c11d81a30b1a1b64359824f05ee242c488848f089623ac24885590abe033427d83b28007000c00d800b1225006e255890b096212d42568919003e001c2b889210ede1d7a001c00312320b44003400f92320dac0834003921a1a64489800f0006246400f80070036027c0138913121a1a64007801f00361f0407a8002804f03e4488401b921a1a64489800f0006002448e400f922a24643ef801f000e100c3758469124204ac3fc807711c21dbc14e8689123a11d424c80870e1600f437881d101de073c160832b0056011a001c919000e0b444898003000e245400f890f02860bf41c488971232011404f86fb04f6068c3ef86f51062090403c800f122a246400f890f000e0f540d187bd049607240e18101021e1fdc26981f2801f2444250890b04a2087c04d4003922a000c3e7847f121a1a6408a891d11aa13cc003842712321d7400386f50f42047c20a4003923a243448a89190fbe001c37a8721112e1fdc1388113007e001c48c81810086243434c8125123a244c0d1801f121e050c5ae89150c821ef412583c90392072c007800309a600b2001c01f0286068c32087bd0392003c66e8d2b0386) (ReplayFast.packedGroup 6 0x243400f8919002e007c489823d16ba067401040178bba10f445880191a5634b406e819d057a243c00b805e8033245c005890d1232006400f806f122608f40d180c7001e030c18e8375057a082404c87a50d6e009448780c9005d00660008b95168e099404a85b31236244c0d18bd70502006434f891518be1c44498801b123e1d3c06e4019922e244c68d8019123e037415f80308043244c0d18b5d16b601540af401b9226007c32f884100d9006648c801f122e244c11e8001034607645ca8cdd123600245eb800b121a22145a382651956124c3fb819d0e0e243c5ae8c7502be177404984c912162b4c3f188f3017616ac158801918be1c5c21f81750ee2172a00cc00b121a32ac334801b0106008c00c80b9092a2ea200bc913034608f40af80931216123c48d87e30992026404b800107aa07646958d2d01ba02dc305853f057a1d3c1d986ff0d9e20ec024859901f601ea005c0170016246c031801f122e244c0d1864d123a00840518803100a036448c40178016007c487862f1236018c48589170072244425580168073244c48781290346193448e82a30061005e005801f121e18bc485801702fa244c094891b00c6245c0d1864d123a008438b803d10061fdc402891f12320ed43f180390276138c133894b074100f600b890f02fa244c094800b003e18bc010891b00c6245c0d1864d123a220c38b88770c92246401cc90b12360ed43f1848f09c6099c124850c802f002c031801f122e244c0d1864d123a000c1ea824300de00c400682bf002e01040f882e50039006e6558141118202340e2833f0121002e489891b0016247400d803700c2246200dc00b123a008438b80bd121e011c014890b013a2462005c917003e002c01c801b01be049a005c01f0072002c20f891c801700840058918805700ac0238197034a00a2005c91b017a243c38b800b003e00f448d8061048600ac0cb8913034a02643388056807b244401e890b0da100f604e891a80731c0c01e8059122200e402781a5004201fc03e80a9121e1c5400f824300b608d4485891b0fa608c202cc03d0072008402d8059121e02f448d405b825e02ac48d404f807a00e4010805b009e244448d87170016016202dc021007a243c05e891a80b30aac489404f8e0600ac0ed403d9226247400f8917019e19340ca8703122200ac05382ee8073008400f89130126246c48584c9010e2462010c915004202c448c40218042068c4894021807a243c00f805b122e06240088021048601bc17280390c9a2474489862f094a246c48583e7009e12ac127891500622314483834c807b016c48b83d5003e090c037886b00b2245400f805b0022245c1ea802100de0b9401e805d018a231400e403d80b6007c0c48243122612941f3824f0141008600f805b0486245c03782e500720304487803d07aa00440c489130346000c09a8131094a246c1ba8021014a09ac00e80d100f210bc48c403d922e244c48d806b003e180448e803d122901ae489891b0182243c09789170e5a01ac48f852f007a2452060c1291225024618580c08103245448c87210101023e019891880bf24440cd89130d6e092c04b877e80bb00e41218917002201bc1728189012100ce48d87cf01c500860d4805f011e019c1ea801d0065005e04b801500b9004600880170041000e11e80cf0d55000648980010005020e3ed8082805300a448940a18142242a034c069122502fe48987db017d033606a80cc81cb00ac20b403d826e00f2071c4071235032e065891a81bf0b9400f400f819e003a06ec7db01d1036e067878c81af068c3ed8798818f033c3d640c1903617840608157018e088a067c0010005016e02d8002819b001c2498004818f1f6c1e5406b80d62482015c02b1241002e005892081871f6c07840c18fb6051a05ec203124102de3ed80da816b114c49040b1875a2482057c7db0bed02b63ed82e280ab1f6c02a40ab8a7a2482054c53b1241029e0fc8920813f0fcc490409d8902248204dc6a11241022e3ed83f6810f1cbc49040858fb6183a040c28d124101fe30e892080fb187c490404790022482014c01f0052011a03bc059120101d603783d5047a0564049869480db1adc487406b901a23d200ec01d058d018e031800280d31444399814b09490196489823d0185013e29180a4807f23cc0534021922e0dd42a8400980760024010800300d5008648c8021009e2484032803f006e1dbc48d403f883e2472010c04f1242019448b806f00020084004890f0a16243411d864d123a2464036827f05ca1efc034803e80db24842b5876f123501a63df80850151013e032891700020024487850b121a08ec0d182e5009d00de0d180371241019646c89190ed22452010c0211231015e27c86608043008448d89150e421f7c330404f922e0f54037841d058e021401fc04f030900de0d2819500da065a010c021122e2364003806f00020024487850b121a068c1ea81d705ca0b1400e8184804324843b7891a803b021420e4009806e007c48d891900422484004801d0eba1d3c48b806f07aa01dc04282e50839007648c87691229002600480211242196c4868037003a247444289191236007c11e8b6f16e217fc2fe85f90bf6061410c8069007e019400f892104fe015c063891480af002411e81a3009e01a448b82e5058e)) (q (ReplayFast.packedGroup 4 0x1f7c48680050e4217cc44280cb00e6151400140198db2003e48c80010a322452005c063122608f40d181d9001e02140f0873300d2052c18b808a8013014435b4005923224540028519122d0016005891d000a01bc489800907a20bf406b80bf057a129200bc055017d003e48a80010a322462005c919122a1464000c01f122a000448e88c5083d002611e800e8003245400080470016243444284c71236002c486858f0b0e00244878001110a011c00b89110e42027c072802b016a242a00bc01f122608f42638587004e246c04f88408013246c0008081001624340008047110a007c262891b0f6a244c11e80370012007c0058001121a246c0238885098a04743d1854500050026289809b01c2000e26b804c8003007c4898001012e00c2000cbd7122e00045ca802118be244c0d1801b07aa007c03782c505ca007403a8ad30006246c11e8077006a012c319841f1a360064696891f002e0fe41ff8cdd0012029406980cd00162d1c13280950b660c3c059843d11621a7c4868cab122a31cc32f880916ba00fc04140218042244c0d189190046200c40280d88047246c38b8029034e242a010c00b121a246c487865f1229006e48b8913057e00c200cc00b1236243444287f70e0e245200bc00b168e099448b8001172a0254489800917ae) (q (ReplayFast.packedGroup 3 0x1448981a308060022001c9190006242c42e80031216246c25589170036004400b80031216006403783d5001e244c201823d01b601a4005824f001e100c48c891b0006242c3f18005091e02242b088eb03c61664090807b0c320ecc37685890089002e488800b001a026403240178036245c007891f0612005a00dc91b0006242c003883d1231000e00d800f0006177c489401b801e1b6400380050fee246c4868581110a110c48a400380a6000a00cc919034a066c1ef4003800600140188912800700644898915002a004c006800f0806006c18480af0006245a00dc00f08062464002885312220e1a001c9191236) (ReplayFast.packedGroup 2 0x48a800104b62482000c001122e2464019891480030004002891300620afc48d8067002a004c48a83d50346000c48784030286035c00480ad032600b406e812b000e246404783ed0dea0b14005891104960604147836f008624ba000c03b0001002e48d87df12160014038848f02a22512004c003121e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000000000040000002000000000000000044060000020000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000000000040000002000000000000000044060000020000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000000000040000002000000000000000044060000020000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [53, 77, 78, 86, 90, 157, 186, 235, 250] 0x400080000000000040000002000000000000000044060000020000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 39 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j7.mp hpred)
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 93 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 28 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j8.mp hpred)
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
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
