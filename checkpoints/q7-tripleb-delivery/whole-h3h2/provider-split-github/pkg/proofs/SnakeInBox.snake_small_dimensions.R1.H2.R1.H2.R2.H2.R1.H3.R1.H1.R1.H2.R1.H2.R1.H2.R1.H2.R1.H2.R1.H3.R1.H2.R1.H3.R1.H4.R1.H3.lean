import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x6a054)) (.fork (leaf 0x1aa2744a893) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xf95eb25a)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0xc357f23c)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xda1ac3282d) (leaf 0x12be50278)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x17e2ec4f89b)) (.fork (leaf 0x1c629451883) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x110619268)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0xdf5b724c)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x144e82286)) (leaf 0x1e638c69873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x14227c1081f)) (.fork (leaf 0x17627c4d893) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x131832)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xd1d9c336)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x140850)) (leaf 0x1e23a4728c9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0xb255d2b8)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x11c63126e)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x19a1b42680d) (leaf 0xe95cb252)) (leaf 0x1ce35c638c3)) (.fork (.fork (leaf 0x19a2744888d) (leaf 0x14785e)) (leaf 0x1ee39c6b8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(filled h 41 (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(inc h 20 7 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(inc h 5 4 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 22] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 13 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 42 4 (by decide))⟩,(up h 121 [113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(cycle h [15, 16, 79, 80] (by decide))⟩,⟨(up h 77 [79, 73, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 9 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(prev h 0 5 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 30 7 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [54, 6, 102] (by decide)),(inc h 16 3 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1322240c809)) (.fork (leaf 0x16e27c4b817) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0x1ae1642b817) (leaf 0xff5f725e)) (leaf 0x1a233c66891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xca58d240)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0x1021c436869) (leaf 0x133e6027c)) (leaf 0x1de39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1ea3946a8c5)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x11562326a)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xd613c2684b) (leaf 0xe3dc037e)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x149e8c288)) (leaf 0x1ea3cc6a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xb215c2a853)) (.fork (leaf 0x14227c4d897) (leaf 0x1548f8))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x10a60d418)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x9611421803) (leaf 0xd95ab248)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x13e675282)) (leaf 0x3dc3f8780ef1d43985706e)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xba56d236)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13a8c4)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xf0dda256)) (leaf 0x1b633c6588b)) (.fork (.fork (leaf 0x14224446889) (leaf 0x15aeae292)) (leaf 0x2023fc78881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 11, 107] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(inc h 7 4 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 56 [54, 52, 64] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [113, 119, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 14 6 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(inc h 43 7 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(cycle h [41, 42, 43, 44] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(prev h 25 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 37, 1] (by decide)),(inc h 11 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 40 5 (by decide))⟩,(low h 119 [120, 117, 115, 127, 87, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 2 7 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(inc h 18 4 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨⟨(up h 72 [70, 68, 80] (by decide)),(inc h 48 6 (by decide))⟩,(up h 128 [127, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x640a813024043084)) (.fork (leaf 0x3283504e09812a24842014) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xbe1642b847) (leaf 0xfc5f13e0)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xc6d8623e)) (leaf 0x1ee2fc5c8b7)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x12fe5827a)) (leaf 0x3d0760e81ca31052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e81b) (leaf 0x1722dc5a8b3)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x63e))) (.fork (.fork (leaf 0xd619431843) (leaf 0x13583a)) (leaf 0x1f23646b859))) (.fork (.fork (.fork (leaf 0xd212423809) (leaf 0x12781e)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0x1f61ec3585b) (leaf 0x144858)) (leaf 0x3e87b0f41e638869072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740a813) (leaf 0x1722dc1c837)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1528f4))) (.fork (.fork (leaf 0x1b617c2e85b) (leaf 0x132834)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0xd5da4246)) (leaf 0x1f62fc5e8bb)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13b66f4dc)) (leaf 0x1fa3b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0xb6565234)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x139842)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0xc214427811) (leaf 0xed5d3254)) (leaf 0x1d234464889)) (.fork (.fork (leaf 0x31c2b84f09011e2284300e) (leaf 0x1566a5290)) (leaf 0x1fe3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 106, 10] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 35] (by decide)),(prev h 21 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 6 4 (by decide))⟩,(up h 91 [92, 95, 123] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 30, 78] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(finish h)⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 52, 4] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 74] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 109] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 10 6 (by decide))⟩,(up h 93 [94, 95, 125] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 39 6 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(inc h 1 6 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 8] (by decide)),(inc h 17 4 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨⟨(low h 71 [72, 69, 67, 79, 87, 7] (by decide)),(inc h 47 4 (by decide))⟩,(up h 125 [127, 121, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x13a2540e815)) (.fork (leaf 0x1b22e44c889) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x1025fd260)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xce595242)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x136e6627e)) (leaf 0x1f23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1be36c6b8d3)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x11862926c)) (leaf 0x1f637c6d85b))) (.fork (.fork (.fork (leaf 0xd616c25843) (leaf 0xe6dc6250)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x14d69328a)) (leaf 0x1ea3545a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x2023e440879)) (.fork (leaf 0x14227c4e821) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x10d613424)) (leaf 0x1ee3646b857))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0xdc5b1360)) (leaf 0x1822f45d8ad)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x141e7c284)) (leaf 0x1ea3cc71873)))) (.fork (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0xbf57723a)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x13b8c6)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0xb615c29813) (leaf 0xf4de2258)) (leaf 0x19a3144684d)) (.fork (.fork (leaf 0x1a625449883) (leaf 0x15e6b5568)) (leaf 0x7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 8 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 29 6 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 37 [33, 45, 53] (by decide)),(inc h 15 5 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 44 7 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 80 [79, 78, 16] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 26 5 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 12 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(inc h 41 5 (by decide))⟩,(up h 121 [122, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 4 3 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 34 1 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 19 5 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨⟨(up h 73 [74, 65, 105] (by decide)),(prev h 49 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x79072)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14c868))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0xfb5ef25c)) (leaf 0x1be3446784f))) (.fork (.fork (.fork (leaf 0x620bc1580f) (leaf 0xc4d82302)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x2d83b03e0700da1902602c) (leaf 0x12de54278)) (leaf 0x1ea39471865)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0d813) (leaf 0x1da394568a5)) (.fork (leaf 0x16a2b4528a3) (leaf 0x2b9))) (.fork (.fork (leaf 0xd619c32863) (leaf 0x11161b268)) (leaf 0x1c23646b859))) (.fork (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xe05b924c)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfe1ec3585b) (leaf 0x145e84286)) (leaf 0x3e87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xde1ac1782b)) (.fork (leaf 0x1b62ec4f89b) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x105e04406)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x123896)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13a66d4d8)) (leaf 0x1d239454869)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xb4561234)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x11e635270)) (leaf 0x3e86f0dc1b63486509a))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0xeb5cf252)) (leaf 0x1a232462889)) (.fork (.fork (leaf 0x19a2b44680d) (leaf 0x153ea028e)) (leaf 0x3e47b0f41d03605c078))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(filled h 56 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(inc h 21 4 (by decide))⟩,(up h 103 [104, 111, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 7] (by decide)),(prev h 5 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(low h 54 [56, 50, 62, 38, 22, 118] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [113, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 77] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(inc h 27 6 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 13 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 61 [63, 53, 45] (by decide)),(inc h 42 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 77 [79, 93, 109] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 39 4 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(inc h 1 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 31 4 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 16 7 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨⟨(up h 70 [86, 102, 6] (by decide)),(inc h 46 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x13a2340e80d)) (.fork (leaf 0x1422644a889) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1ae15c29817) (leaf 0x1005f93f0)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x121812)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x134e6227c)) (leaf 0x3d8770e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1ba36c668cb)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x116e2626c)) (leaf 0x1f63746d85b))) (.fork (.fork (.fork (leaf 0xd61342580b) (leaf 0x1288a0)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0x19224444809) (leaf 0x14c69128a)) (leaf 0x1fa3d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xea1cc32863)) (.fork (leaf 0x1be2fc4f897) (leaf 0x1558fa))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x10c611266)) (leaf 0x1b235c69897))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0xdb5af24a)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x1428d4)) (leaf 0x2023c4778b1)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xbd5732e4)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x125e44274)) (leaf 0x1fe37c6d8cf))) (.fork (.fork (.fork (leaf 0xe615429843) (leaf 0x12c828)) (leaf 0x1ba3446688d)) (.fork (.fork (leaf 0x1a228448889) (leaf 0x15d6b3294)) (leaf 0x2023e470881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(cycle h [6, 14, 70, 78] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 43 [41, 11, 107] (by decide)),(prev h 22 7 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 37 7 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 53, 5] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 44 5 (by decide))⟩,(up h 122 [126, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,⟨(up h 79 [75, 95, 111] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 26 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 12 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 120 [119, 128, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 3 6 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(inc h 33 5 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 33, 57] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨⟨(up h 72 [68, 80, 104] (by decide)),(inc h 49 4 (by decide))⟩,(up h 128 [124, 112, 64] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x12620c09803)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xb215c23817) (leaf 0x12f8ae)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0xc8589310)) (leaf 0x1722dc4b837)) (.fork (.fork (leaf 0x1de1bc35867) (leaf 0x13e84c)) (leaf 0x3d0760e81ca38852064)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ee3cc5b8b3)) (leaf 0x1ca2d452825)) (.fork (.fork (leaf 0xd619c31843) (leaf 0x11462126a)) (leaf 0x1c23646a859))) (.fork (.fork (.fork (leaf 0xb214424809) (leaf 0xe2dbe37a)) (leaf 0x2023045c8a1)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x148e8a288)) (leaf 0x1fa3d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0640b813) (leaf 0xde19c27847)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0x10960b414)) (leaf 0x1ba3544a855))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x124898)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x1418d2)) (leaf 0x1fa3b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0xb8569236)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x12263d272)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0xeedd63aa)) (leaf 0x19e3346588b)) (.fork (.fork (leaf 0x12223c46889) (leaf 0x149862)) (leaf 0x1f636c5d87b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 11] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(prev h 6 7 (by decide))⟩,(up h 91 [92, 75, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 119] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 82 [90, 114, 18] (by decide))⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩⟩,⟨⟨⟨(up h 36 [40, 44, 4] (by decide)),(prev h 14 4 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 43 5 (by decide))⟩,(up h 122 [121, 126, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 43] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [110, 74, 42] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(inc h 2 3 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 32 5 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(prev h 17 7 (by decide))⟩,(up h 101 [102, 103, 69] (by decide))⟩,⟨⟨(up h 72 [71, 70, 68] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 125 [109, 93, 61] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x4207c0e81b)) (.fork (leaf 0x1762744d88b) (leaf 0x150870))) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x1035ff260)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x122894)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x137e6827e)) (leaf 0x1e23a473869)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1ee3cc738e3)) (leaf 0x1da2b4558a5)) (.fork (.fork (leaf 0x1ce1a433847) (leaf 0x11a62d26e)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0x19a1742684b) (leaf 0xe7dc8250)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14f69728c)) (leaf 0x1fe3dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1be33c4f88f)) (.fork (leaf 0x1c22844e891) (leaf 0x15787e))) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x10e615428)) (leaf 0x1ee35c69857))) (.fork (.fork (.fork (leaf 0xae12423843) (leaf 0xdd5b3364)) (leaf 0x1fa2f45d8b5)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x142e7e284)) (leaf 0x1ee3cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xc157b2f4)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0xe21b435865) (leaf 0x129e4c276)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0xe616c29813) (leaf 0xf75e725a)) (leaf 0x3b06e0cd1943104604c)) (.fork (.fork (leaf 0x3485909a12c25049812) (leaf 0x14b8e6)) (leaf 0x5602c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 23 6 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 86 [85, 82, 118] (by decide))⟩,⟨⟨(up h 51 [52, 35, 115] (by decide)),(inc h 30 3 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 46, 102] (by decide)),(inc h 15 7 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 45 4 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [105, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 33, 43] (by decide)),(prev h 12 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(inc h 41 7 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 4 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 50] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 20 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x73066)) (.fork (leaf 0x16a2744c895) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x12e8ac)) (leaf 0x1be344678c7))) (.fork (.fork (.fork (leaf 0x620bc15827) (leaf 0xc3d802fe)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x12ce52278)) (leaf 0x1ea3b4728e3)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x1f636c5d89b)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x2b5))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x110e1a268)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0xdfdb824c)) (leaf 0x17a2d45683d)) (.fork (.fork (leaf 0xfa1ec3585b) (leaf 0x145683286)) (leaf 0x1e634c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0xde19c17827)) (.fork (leaf 0x17627c4d88b) (leaf 0x1518f2))) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x105603262)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x17a0f41681d) (leaf 0xd2d9e33a)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xe618c29833) (leaf 0x139e6c280)) (leaf 0x1f23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xb355f2bc)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x1388c0)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0xea5cd252)) (leaf 0x1ce33c63847)) (.fork (.fork (leaf 0x19a2b44e88d) (leaf 0x152e9e28e)) (leaf 0x1ee35c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(filled h 50 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 103 [104, 99, 111] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 19] (by decide)),(prev h 5 5 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [77, 93, 109, 125] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩,⟨⟨(up h 61 [62, 53, 45] (by decide)),(inc h 42 5 (by decide))⟩,(up h 121 [105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 77 [79, 69, 93] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 94] (by decide)),(prev h 9 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 57 [49, 41, 25] (by decide)),(inc h 39 3 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 0 7 (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(pinD h 31 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(inc h 16 5 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨⟨(up h 70 [78, 86, 102] (by decide)),(inc h 46 4 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x19222424809)) (.fork (leaf 0x10d197) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0xffdf825e)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xcb58f240)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x13466127c)) (leaf 0x1ce38c63867)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x1de39c678c7)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x13683c)) (leaf 0x1f63746d8d3))) (.fork (.fork (.fork (leaf 0xd613425843) (leaf 0xe45c1380)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x14585a)) (leaf 0x1f23d4728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xee1cc2b853)) (.fork (leaf 0x17e2844f88f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x10ae0e41a)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x12581a)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x1ea1d432855) (leaf 0x13f677282)) (leaf 0x1161ef)))) (.fork (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0xbc5712e0)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x125643274)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xe616c2a853) (leaf 0xf1ddc256)) (leaf 0x1ba344668c5)) (.fork (.fork (leaf 0x1a224446889) (leaf 0x14a864)) (leaf 0x2023f478881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 7 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 37 6 (by decide))⟩,(up h 115 [113, 99, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 53] (by decide)),(prev h 14 7 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩,⟨(up h 79 [80, 71, 95] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(prev h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [50, 42, 122] (by decide)),(inc h 40 7 (by decide))⟩,(bitC h 54 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(prev h 3 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 33 4 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 18 6 (by decide))⟩,(up h 102 [104, 98, 110] (by decide))⟩,⟨⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 49 0 (by decide))⟩,(up h 128 [126, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x16e2644b893) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1ae17c2c857) (leaf 0xfcdf23e2)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0xc758730c)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x130e5a27a)) (leaf 0x3d0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1ea3cc5a8b3)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x113e2026a)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0xe25bd24e)) (leaf 0x2023045f8b1)) (.fork (.fork (leaf 0x1021fc3d85f) (leaf 0x148689288)) (leaf 0x1f23d4798b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0xba15426845)) (.fork (leaf 0x1422744d895) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x108e0a264)) (leaf 0x1aa34c62895))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0xd65a5348)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x13be704de)) (leaf 0x1da3946686d)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x11b806)) (leaf 0x1e22c456891)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x12163b272)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0xee5d5254)) (leaf 0x19e334658c3)) (.fork (.fork (leaf 0x11518f) (leaf 0x1576a7290)) (leaf 0x1fe3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 107] (by decide)),(prev h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(prev h 6 5 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 14 3 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩,⟨⟨(up h 63 [64, 61, 47] (by decide)),(inc h 43 4 (by decide))⟩,(up h 122 [121, 124, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(inc h 25 3 (by decide))⟩,(up h 106 [105, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(prev h 10 7 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 39 7 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(inc h 32 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 17 6 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨⟨(bitC h 6 1 4 (by decide)),(inc h 47 6 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0xbe15c0f817)) (.fork (leaf 0x1762744d893) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x102dfe260)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x10b133) (leaf 0xcf597242)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x13766727e)) (leaf 0x1d239c728a9)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1d239c728e3)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x13783e)) (leaf 0x1f636c6985b))) (.fork (.fork (.fork (leaf 0x19a1442684b) (leaf 0xe75c7250)) (leaf 0x1ca33462845)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x14685c)) (leaf 0x1f23dc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2023fc4087f)) (.fork (leaf 0x1c22844e899) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x10de14426)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0xdcdb2362)) (leaf 0x17a2ec5a8ad)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x14267d284)) (leaf 0x1ea3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0xc05792f0)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xf61ac2582b) (leaf 0x128e4a276)) (leaf 0x1e639c728e3))) (.fork (.fork (.fork (leaf 0xe615c29813) (leaf 0xf5de4258)) (leaf 0x1ba3344684d)) (.fork (.fork (leaf 0x16625c49883) (leaf 0x15eeb656a)) (leaf 0x4e01c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(cycle h [11, 15, 43, 47] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 5 (by decide)),(inc h 8 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 40, 102] (by decide)),(inc h 15 6 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 12 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(inc h 41 6 (by decide))⟩,(up h 121 [122, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 4 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 53 [61, 37, 21] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 57, 9] (by decide)),(inc h 19 7 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩,⟨⟨(up h 73 [75, 65, 89] (by decide)),(prev h 49 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x610a212422843084)) (.fork (leaf 0x16a2744a815) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xfbdf025c)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11f88e)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xe21bc35867) (leaf 0x13d8ca)) (leaf 0x1ea3a472865)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1ee39c5b8a7)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xce19431843) (leaf 0x111e1c268)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0xe0dba24c)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x146685286)) (leaf 0x3e87b0f41e634859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0xee1cc1b833)) (.fork (leaf 0x1b627c4d81b) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x106e06262)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xd4da2246)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x13ae6e4da)) (leaf 0x1e23b4668ad)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xb5563234)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0xe21a433865) (leaf 0x11f637270)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xc214427849) (leaf 0x12a8a4)) (leaf 0x1d232462889)) (.fork (.fork (leaf 0x19e27c4788b) (leaf 0x148860)) (leaf 0x1fa3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 21 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 55 [56, 53, 51] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 114 [116, 122, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(inc h 27 7 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 13 7 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(inc h 42 7 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 10 4 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 39 5 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 1 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨⟨(up h 71 [69, 79, 103] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1b22644a889) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x1ae1dc2f857) (leaf 0x1308b0)) (leaf 0x1a233464851))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0xcd593242)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x13f84e)) (leaf 0x3d8770e81ce38853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1b235c6a8d3)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0x1ca1d434865) (leaf 0x11762744c)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0xd616c2784b) (leaf 0xe65c5250)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x19226444809) (leaf 0x14ce9228a)) (leaf 0x1ea3946a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xf61cc35863)) (.fork (leaf 0x1be2fc4f81f) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x10ce12422)) (leaf 0x1b235c63897))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0xdbdb035e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x14167b284)) (leaf 0x3c4770ec1d034058070)))) (.fork (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x11d80a)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x126e46274)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0xb615c29843) (leaf 0xf3de0258)) (leaf 0x1ba3346284d)) (.fork (.fork (leaf 0x12e25449883) (leaf 0x15deb4566)) (leaf 0x5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 43 [47, 59, 107] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 8 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 50 [52, 58, 114] (by decide)),(prev h 29 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 53] (by decide)),(inc h 15 4 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(inc h 44 6 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 79 [95, 111, 15] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(prev h 26 4 (by decide))⟩,(up h 107 [108, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(prev h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(inc h 41 4 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 33 7 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 33] (by decide)),(inc h 19 3 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨⟨(up h 73 [74, 75, 65] (by decide)),(prev h 49 5 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x18620c21803)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xee1642b817) (leaf 0xfedf625e)) (leaf 0x1c2344678cd))) (.fork (.fork (.fork (leaf 0x1621041882f) (leaf 0x120890)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x13365f27c)) (leaf 0x3d0760e81ca388620a4)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1ba354668c5)) (leaf 0x1ce2a4538a3)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x114e2226a)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0xe35bf37c)) (leaf 0x1a632c61883)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x14968b288)) (leaf 0x1ea3cc728b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xf61ac2d84b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0x109e0c416)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0xd85a9248)) (leaf 0x1f62fc5d83b)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x13de74282)) (leaf 0x1fe3bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xb956b236)) (leaf 0x10e1b1)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x12363f272)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0x12b8a6)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0x16224447889) (leaf 0x159eac292)) (leaf 0x3f47d0f41d83705e07c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 11] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 88] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 37 4 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 83 [84, 81, 115] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(prev h 14 5 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(inc h 43 6 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(cycle h [37, 45, 53, 61] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 11 4 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 40 4 (by decide))⟩,(up h 119 [115, 127, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 2 5 (by decide))⟩,(bitC h 23 1 0 (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 32 7 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 72 [71, 68, 88] (by decide)),(inc h 48 4 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x13e26c0f81b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1d82f0580ae14823016) (leaf 0x103e00260)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xd159b244)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0x1e61dc39833) (leaf 0x13866927e)) (leaf 0x1d239c64869)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0xb155b2b4)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x11b62f26e)) (leaf 0x3e86f0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x19a1b42884d) (leaf 0x129822)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x15069928c)) (leaf 0x1ee3cc738b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0x1ea3545a895)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x1348b8)) (leaf 0x1be35c4b857))) (.fork (.fork (.fork (leaf 0xce13c24847) (leaf 0x12689c)) (leaf 0x1fa2f45d8ad)) (.fork (.fork (leaf 0x1ee1dc33857) (leaf 0x1438d6)) (leaf 0x1f63cc71873)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x11e88c)) (leaf 0x1ea2e45a895)) (.fork (.fork (leaf 0xfa1b435865) (leaf 0x13c848)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0xea1642a845) (leaf 0xf85e925a)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1aa2644a893) (leaf 0x1616bb296)) (leaf 0x5a034))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(cycle h [13, 15, 77, 79] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 11] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 9 4 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 57 [59, 25, 121] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(prev h 0 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(inc h 30 5 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [40, 54, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 45 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [111, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 51] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩,⟨⟨(up h 59 [51, 43, 123] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 121 [125, 113, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 90 [92, 74, 122] (by decide))⟩,⟨⟨(up h 54 [53, 50, 62] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 34, 58] (by decide)),(inc h 20 5 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 74 [73, 76, 106] (by decide)),(inc h 50 5 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x72064)) (.fork (leaf 0x1aa2d44a893) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12e82c)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xc357f2fc)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1da1b435865) (leaf 0x12c651278)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1be36c4f89b)) (.fork (leaf 0x1c629c51883) (leaf 0x2b3))) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x110619430)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0xdf5b736c)) (leaf 0x1fa2f45a8ad)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x144e82502)) (leaf 0x1e638c59873))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605409803) (leaf 0x15a29416825)) (.fork (leaf 0x1b627c4d893) (leaf 0x151872))) (.fork (.fork (leaf 0xf21642b855) (leaf 0x1318b2)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0xd259d338)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x1408d0)) (leaf 0x1e23a472869)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xb2d5e2ba)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x138840)) (leaf 0x3e86f0dc1b63484d05a))) (.fork (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0xe9dcc252)) (leaf 0x1ce35c678c7)) (.fork (.fork (leaf 0x19a2b44888d) (leaf 0x1478de)) (leaf 0x1ee39c5b877))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(filled h 49 (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 21 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(prev h 5 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 118] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [77, 79, 109, 111] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 27 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 13 4 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 42 4 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 25] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 60] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(prev h 9 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(prev h 0 6 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 16 4 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x15222414809)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0x1696cb594))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xff5f73ec)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1621c41882f) (leaf 0xcad8e240)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x133e604be)) (leaf 0x1ee39c71867)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0x1be35c678c7)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x115623444)) (leaf 0x1be3746d85b))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0xe45c124e)) (leaf 0x1ca324628c3)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x149e8c516)) (leaf 0x1ea3cc5a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xea1cc2a853)) (.fork (leaf 0x17e2844f897) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc21742d855) (leaf 0x10ae0e264)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x9611c21803) (leaf 0xd9dac248)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x13ee76282)) (leaf 0x10d1ef)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0xbbd702de)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x124e42274)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0xb615429843) (leaf 0xf15db256)) (leaf 0x1b633c6584b)) (.fork (.fork (leaf 0x16224446889) (leaf 0x15b6af292)) (leaf 0x2023fc60881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(prev h 22 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 56, 88] (by decide)),(inc h 7 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [113, 123, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 28 7 (by decide))⟩,(up h 109 [110, 111, 45] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 14 7 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(prev h 43 7 (by decide))⟩,(up h 122 [121, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 79 [80, 75, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 25 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [35, 37, 1] (by decide)),(inc h 11 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 40 6 (by decide))⟩,(bitC h 54 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(prev h 3 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 33 3 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 18 5 (by decide))⟩,(up h 101 [103, 109, 37] (by decide))⟩,⟨⟨(up h 72 [70, 68, 88] (by decide)),(inc h 48 7 (by decide))⟩,(up h 128 [127, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x10e195) (leaf 0x1656c3584))) (.fork (.fork (leaf 0xee17c2c857) (leaf 0xfcdf225c)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xc758723e)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xfe1bc35867) (leaf 0x13065927a)) (leaf 0x3d0760e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e81b) (leaf 0x17a2ec5a8b3)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xd619431823) (leaf 0x11361f26a)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xa212422809) (leaf 0x12789e)) (leaf 0x118a2f)) (.fork (.fork (leaf 0x1f61ec3583b) (leaf 0x1448d8)) (leaf 0x3e87b0f41e6388690b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x20230440841)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0x1328b4)) (leaf 0x1e636c69853))) (.fork (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0xd5da4346)) (leaf 0x17a2ec5589b)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x13be70280)) (leaf 0x1da394668ad)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xb6d66234)) (leaf 0x1822c456831)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x1398c2)) (leaf 0x1fa3746d8cd))) (.fork (.fork (.fork (leaf 0xe214427811) (leaf 0xeddd4254)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x10d18f) (leaf 0x156ea6290)) (leaf 0x1fe3ec798bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 21 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 6 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 63] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 46, 78] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 40, 4] (by decide)),(pinD h 14 1 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 61 [53, 29, 125] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [109, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 10 6 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 39 7 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 1 7 (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 8] (by decide)),(inc h 17 5 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(bitC h 6 1 0 (by decide)),(inc h 47 5 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x7e0dc0f817)) (.fork (leaf 0x17627c4e89b) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1025fd3f8)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x2642c81d0360680cc11012) (leaf 0xced96242)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x136e664ca)) (leaf 0x1d239c728c9)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1ee3cc6b8d3)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x118e2a26c)) (leaf 0x1be36c4d85b))) (.fork (.fork (.fork (leaf 0xd616c2580b) (leaf 0xe6dc638a)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0x13623445883) (leaf 0x14d693524)) (leaf 0x1f23dc798b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x2023f44087d)) (.fork (leaf 0x1822844e899) (leaf 0x1568fc))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x10de14266)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0xca15424845) (leaf 0xdcdb224a)) (leaf 0x1822f45d89d)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x141e7c4f6)) (leaf 0x1ea3cc69873)))) (.fork (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xbfd782ee)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x128649276)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0xe615c29843) (leaf 0xf55e3258)) (leaf 0x1da3746684d)) (.fork (.fork (leaf 0x13625c49883) (leaf 0x15eeb6294)) (leaf 0x87))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 23 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 29, 17, 9, 89] (by decide)),(inc h 8 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(inc h 29 7 (by decide))⟩,(up h 109 [111, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 37 [45, 53, 5] (by decide)),(prev h 15 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(prev h 44 7 (by decide))⟩,(up h 123 [124, 121, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 12 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(prev h 41 5 (by decide))⟩,(up h 121 [122, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 4 4 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 34 3 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 19 6 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨⟨(up h 73 [75, 77, 65] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x2102202402803004)) (.fork (leaf 0x1aa2d44e895) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0xfb5ef3dc)) (leaf 0x1be33c6388f))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x11f80e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x10c16d) (leaf 0x13d84a)) (leaf 0x1ca38c62865)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x2bb))) (.fork (.fork (leaf 0xe619c32863) (leaf 0x11161b434)) (leaf 0x1f23646b8c9))) (.fork (.fork (.fork (leaf 0x9211c22809) (leaf 0xe05b9370)) (leaf 0x17e2ec5b89f)) (.fork (.fork (leaf 0xf61cc3585b) (leaf 0x145e84506)) (leaf 0x3d87a0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1622b41882d)) (.fork (leaf 0x17627c4d81b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x106605262)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xd45a1246)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13ae6e280)) (leaf 0x1e23b4728ad)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0xb4d62234)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x11ee36270)) (leaf 0x1c23746d8d5))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x12a824)) (leaf 0x1b232462889)) (.fork (.fork (leaf 0x19e2444788b) (leaf 0x1546a128e)) (leaf 0x1fa3ec798db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(prev h 21 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(pinD h 6 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(bitC h 53 0 5 (by decide)),(pinD h 36 0 (by decide))⟩,(up h 114 [113, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(prev h 27 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 34, 4] (by decide)),(prev h 13 6 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨⟨(up h 61 [57, 53, 45] (by decide)),(prev h 42 6 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 77 [79, 93, 13] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 10 3 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 39 5 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 1 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨⟨(up h 71 [72, 69, 103] (by decide)),(inc h 46 7 (by decide))⟩,(up h 125 [126, 121, 109] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1722644a889) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1ae17c2b847) (leaf 0x130830)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x121892)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xee1d439833) (leaf 0x134e624c2)) (leaf 0x3d8740e71c431853066)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1be36c678cb)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xea1b434865) (leaf 0x11762726c)) (leaf 0x1ba36c4d85b))) (.fork (.fork (.fork (leaf 0xd613c25843) (leaf 0xe5dc4250)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x15226444809) (leaf 0x14c691520)) (leaf 0x1fa3d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xee1cc33863)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x10ce12266)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0xdbdb024a)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x140e7a284)) (leaf 0x2023c4688b1)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xbdd742e6)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x126645274)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xe615429813) (leaf 0x12c8a8)) (leaf 0x1a23344684d)) (.fork (.fork (leaf 0x1a22c448889) (leaf 0x15deb4294)) (leaf 0x2023c460881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 43 [47, 35, 107] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 25] (by decide)),(prev h 37 7 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [110, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 15 3 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(prev h 44 5 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 26 4 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 12 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 41 3 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 3 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 33 6 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 57, 9] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨⟨(up h 72 [68, 88, 104] (by decide)),(inc h 49 5 (by decide))⟩,(up h 128 [120, 96, 64] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x14620c11803)) (.fork (leaf 0x16e27c4b893) (leaf 0x1686c929a))) (.fork (.fork (leaf 0x1ae1642b847) (leaf 0xfe5f525e)) (leaf 0x1a233c668c9))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x120810)) (leaf 0x1ee2e45b837)) (.fork (.fork (leaf 0xfe1bc3582f) (leaf 0x132e5e27c)) (leaf 0x3d0760e81ca38862064)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1f63cc5d8b3)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xd619c31823) (leaf 0x114621440)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0xe35bf24e)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x148e8a512)) (leaf 0x1ea3cc728d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xee19c2b847)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0x109e0c264)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x1021041e821) (leaf 0xd7da8248)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x13d673282)) (leaf 0x1e23bc738cf)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xb8d6a236)) (leaf 0x3603c0600b115c2a048030)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x122e3e272)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xae15429843) (leaf 0x12b826)) (leaf 0x1b6334658c3)) (.fork (.fork (leaf 0x14224447889) (leaf 0x1498e2)) (leaf 0x10ea1b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 107] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 91 [92, 123, 27] (by decide))⟩,⟨⟨(up h 55 [53, 63, 23] (by decide)),(inc h 37 3 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 14 5 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(prev h 43 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(cycle h [35, 43, 51, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 25 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 16, 64] (by decide)),(inc h 11 3 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(inc h 40 3 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(inc h 2 4 (by decide))⟩,(low h 88 [87, 84, 96, 72, 120, 24] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(inc h 32 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 33] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨⟨(up h 72 [71, 68, 80] (by decide)),(pinD h 48 1 (by decide))⟩,(conC h 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1b62744d88b) (leaf 0x1508f0))) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x1035ff3fc)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xd0d9a244)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x137e684ce)) (leaf 0x1f23a473869)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xb0d5a2b2)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x11ae2e26e)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x19a1342580d) (leaf 0xe7dc838e)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14fe9828c)) (leaf 0x1ee3cc738d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0x17a2d44e895)) (.fork (leaf 0x14227448821) (leaf 0x1578fe))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x134838)) (leaf 0x1ae34c4b857))) (.fork (.fork (.fork (leaf 0xae13c24847) (leaf 0x12681c)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x142e7e4fa)) (leaf 0x1ee3cc59873)))) (.fork (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x11e80c)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x12a64d276)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0xba1642a845) (leaf 0xf7de825a)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x16a2644a893) (leaf 0x160eba296)) (leaf 0x5702e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(prev h 23 6 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(inc h 9 3 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(prev h 0 2 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(inc h 30 4 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 6, 102] (by decide)),(prev h 15 7 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(inc h 45 5 (by decide))⟩,(up h 123 [121, 115, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 39, 43] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(prev h 41 7 (by decide))⟩,(up h 121 [123, 89, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 46, 34] (by decide)),(inc h 20 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 74 [73, 76, 90] (by decide)),(inc h 50 4 (by decide))⟩,(filled h 22 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x7506a)) (.fork (leaf 0x1aa2744c895) (leaf 0x1626bd578))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xfadee25c)) (leaf 0x1a233c6384f))) (.fork (.fork (.fork (leaf 0x7e0c41782b) (leaf 0xc4581300)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x12d653278)) (leaf 0x1ea394718c5)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0x17a2d4568a5)) (.fork (leaf 0x15a2a4528a3) (leaf 0x2b7))) (.fork (.fork (leaf 0x1021842c851) (leaf 0x110e1a432)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0xdfdb836e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x145683504)) (leaf 0x3e87b0f31c434859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0xda1ac1682b)) (.fork (leaf 0x1b627c4d88b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x105e04262)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x820fc1781f) (leaf 0x123816)) (leaf 0x1822e45a899)) (.fork (.fork (leaf 0x1e61cc31833) (leaf 0x13a66d280)) (leaf 0x1d239464869)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x11a804)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11de34270)) (leaf 0x3e86f0dc1b63486505a))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0xeadce252)) (leaf 0x19231c62889)) (.fork (.fork (leaf 0x19a2744680d) (leaf 0x15369f28e)) (leaf 0x2023e47a8e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(filled h 52 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(inc h 21 3 (by decide))⟩,(up h 103 [104, 99, 39] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 21, 31] (by decide)),(prev h 5 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 64] (by decide)),(prev h 27 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 42 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 23, 15] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩,⟨⟨(up h 57 [49, 25, 121] (by decide)),(inc h 39 4 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 31 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 6 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨⟨(up h 70 [78, 102, 6] (by decide)),(inc h 46 5 (by decide))⟩,(up h 124 [122, 128, 116] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x7a0b40e80d)) (.fork (leaf 0x13225c4a889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0x1ae1dc2b853) (leaf 0xffdf83ee)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xcbd9031e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x1346614c0)) (leaf 0x1ce38c53867)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x1a233c668cb)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0x1c61cc35863) (leaf 0x1368bc)) (leaf 0x1ba36c6989b))) (.fork (.fork (.fork (leaf 0xd616c2684b) (leaf 0x128820)) (leaf 0x1ca334628c3)) (.fork (.fork (leaf 0x15224444809) (leaf 0x14be9028a)) (leaf 0x1f23d46a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0x20238440861)) (.fork (leaf 0x13e26c4b88f) (leaf 0x15587a))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x133836)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x12589a)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x142854)) (leaf 0x1181ef)))) (.fork (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xbcd722e2)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x125643484)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xb615429813) (leaf 0xf25dd256)) (leaf 0x1da374688cd)) (.fork (.fork (leaf 0x16228448889) (leaf 0x14a8e4)) (leaf 0x2023e478881))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 107] (by decide)),(prev h 22 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 7 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(prev h 37 6 (by decide))⟩,(up h 115 [113, 83, 51] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [101, 102, 103, 104] (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 49 [53, 57, 113] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 53] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(inc h 44 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 41 0 (by decide))⟩,(bitC h 54 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(prev h 3 5 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(prev h 33 4 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 18 7 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩,⟨⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x11620c05803)) (.fork (leaf 0x16e27c4c897) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xee1642b847) (leaf 0x12f82e)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xc7d8830e)) (leaf 0x1722dc53837)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x13165b27a)) (leaf 0x3b0740e51c431052064)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x17e2ec5b8b3)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x113e2043e)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0xd212422809) (leaf 0xe2dbe24e)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x1021fc3d83f) (leaf 0x148689510)) (leaf 0x1fa3d4798d5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xea1942a845)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x153876))) (.fork (.fork (leaf 0x1b617c2d84b) (leaf 0x10960b264)) (leaf 0x1aa34c4a855))) (.fork (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x124818)) (leaf 0x17e2ec5589b)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x141852)) (leaf 0x1da3945686d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xb7d68236)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x121e3c272)) (leaf 0x1ba36c6685d))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0xee5d53a8)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x11718f) (leaf 0x157ea8290)) (leaf 0x1f63cc6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 35, 59] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 6 6 (by decide))⟩,(up h 91 [92, 83, 27] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 36 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 14 4 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 63 [64, 61, 31] (by decide)),(prev h 43 4 (by decide))⟩,(up h 122 [121, 126, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 37, 109] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 95] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 2 2 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 32 4 (by decide))⟩,(up h 110 [109, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(prev h 17 6 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(bitC h 6 1 5 (by decide)),(inc h 47 7 (by decide))⟩,(up h 125 [121, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x13e25c0f817)) (.fork (leaf 0x1b62744d893) (leaf 0x1706d929e))) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x102dfe3fa)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x122814)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x1e61d439833) (leaf 0x1376674cc)) (leaf 0x1d239c72869)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1ea3cc728e3)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x1378be)) (leaf 0x1b634c4d85b))) (.fork (.fork (.fork (leaf 0x19a13425845) (leaf 0xe75c738c)) (leaf 0x19e324638c3)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x1468dc)) (leaf 0x1fe3dc798e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x1da3345688d)) (.fork (leaf 0x1822844e891) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfe17c2d857) (leaf 0x10e615266)) (leaf 0x1ae34c63857))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0xdd5b324a)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x14267d4f8)) (leaf 0x1f63dc79873)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0xc0d7a2f2)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x12964b276)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0xe616c29843) (leaf 0x12d8aa)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x1a625c49883) (leaf 0x14b866)) (leaf 0x4f01e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(cycle h [11, 15, 75, 79] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(prev h 23 5 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 57 [58, 25, 121] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 109 [105, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [37, 34, 102] (by decide)),(prev h 15 6 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 123 [121, 127, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 47 [45, 43, 63] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [105, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 12 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 41 6 (by decide))⟩,(up h 121 [123, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 4 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 14 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x2402803004003004)) (.fork (leaf 0x1aa2d44a815) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1d02e0580aa14822014) (leaf 0xfbdf03de)) (leaf 0x3b86f0d019e3184704e))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xc658523e)) (leaf 0x17e2e45b897)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x12f65727a)) (leaf 0x1ea39462865)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d815) (leaf 0x17a2ec568ab)) (.fork (leaf 0x16a2b4548a5) (leaf 0x2bf))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x111e1c436)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xb212423809) (leaf 0xe0dba372)) (leaf 0x17e2ec4f83f)) (.fork (.fork (leaf 0x1f61ec3983b) (leaf 0x146685508)) (leaf 0x3e87b0f41e638859072))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0xf61cc1d833)) (.fork (leaf 0x1b62ec4d893) (leaf 0x152874))) (.fork (.fork (leaf 0xbe1742d84b) (leaf 0x107607262)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xd55a3246)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13b66f280)) (leaf 0x1fa3b4728cd)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0xb5d64234)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0xf21a433865) (leaf 0x11fe38270)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0xe214427849) (leaf 0xecdd2254)) (leaf 0x1b234464889)) (.fork (.fork (leaf 0x19e27c4780f) (leaf 0x1488e0)) (leaf 0x1fa3ec6d8bb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 10] (by decide)),(prev h 21 5 (by decide))⟩,(low h 103 [104, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 6 3 (by decide))⟩,(up h 91 [92, 95, 75] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 36 3 (by decide))⟩,(up h 114 [122, 98, 50] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 78] (by decide)),(cycle h [85, 86, 93, 94] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(prev h 27 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 44, 4] (by decide)),(prev h 13 7 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨⟨(up h 61 [57, 29, 125] (by decide)),(prev h 42 7 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 37] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(inc h 10 5 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 39 6 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(inc h 1 5 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨⟨(up h 71 [79, 103, 7] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xba1540e815)) (.fork (leaf 0x1722844c889) (leaf 0x14f86e))) (.fork (.fork (leaf 0x1ae1dc2b817) (leaf 0x101dfc260)) (leaf 0x1a233448851))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0xcdd94242)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x13666527e)) (leaf 0x1e23a4738e5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1ba36c6a8d3)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0x117e2826c)) (leaf 0x1be36c6589b))) (.fork (.fork (.fork (leaf 0xd613c2580b) (leaf 0xe65c5388)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x14ce92522)) (leaf 0x1ea3945a875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x2023c440871)) (.fork (leaf 0x3785f09f1342584701e) (leaf 0x185703604))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x10d613266)) (leaf 0x1b235c63857))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0xdc5b124a)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x14167b4f4)) (leaf 0x1f63d479873)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x11d88a)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf61bc3584b) (leaf 0x13b846)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0xe616c2b853) (leaf 0xf45e1258)) (leaf 0x1da3346284d)) (.fork (.fork (leaf 0x13625449883) (leaf 0x15e6b5294)) (leaf 0x85))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 43 [59, 11, 107] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 8 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(inc h 29 5 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 53, 5] (by decide)),(prev h 15 4 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(prev h 44 6 (by decide))⟩,(up h 122 [114, 90, 58] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(low h 79 [77, 75, 71, 95, 111, 15] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 26 5 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 12 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(prev h 41 4 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 53 [55, 61, 37] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 41 [43, 45, 57] (by decide)),(inc h 19 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨⟨(up h 73 [74, 77, 65] (by decide)),(inc h 49 6 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x12222408809)) (.fork (leaf 0x1ae2dc4f897) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1ae1dc2c857) (leaf 0xfedf63ea)) (leaf 0x1e2344678cd))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xc9d8c240)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x13365f4bc)) (leaf 0x1de3a4738e3)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1da394668c5)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x114e22442)) (leaf 0x1f23646a859))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe3dc024e)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x14968b514)) (leaf 0x1ea3cc6a8b5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1a233c2884f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x154878))) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x10a60d264)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x8e11421803) (leaf 0xd8daa248)) (leaf 0x1f62ec5583b)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x13de744e6)) (leaf 0x1de39c6786f)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0xb9d6c236)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x13a844)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0xf05d9256)) (leaf 0x1b633c658c3)) (.fork (.fork (leaf 0x1a224447889) (leaf 0x15a6ad292)) (leaf 0x3fc7d0f61dc3785f07e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 59, 107] (by decide)),(prev h 22 4 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(inc h 7 3 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 14 6 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(prev h 43 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(inc h 25 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 11 5 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(prev h 40 4 (by decide))⟩,(up h 119 [115, 103, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(inc h 2 6 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 18 3 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨⟨(up h 72 [71, 68, 104] (by decide)),(inc h 48 5 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1422741081d)) (.fork (leaf 0x1762744d81b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xc21642b855) (leaf 0x103e003fe)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0xd1d9c244)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x1386694d0)) (leaf 0x1d239c54869)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xb1d5c2b6)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11be3026e)) (leaf 0x3e86e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x19a1b426845) (leaf 0x1298a2)) (leaf 0x1ce33c638c3)) (.fork (.fork (leaf 0x15a2744888d) (leaf 0x150e9a28c)) (leaf 0x1ee3cc6b8b7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x10e1a1) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x10fe18268)) (leaf 0x3d86f0d81ae34863096))) (.fork (.fork (.fork (leaf 0xce15c24847) (leaf 0xdedb624c)) (leaf 0x1822f45a8ad)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x144681286)) (leaf 0x1f63cc69873)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0xc2d7e23c)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xda1ac3284d) (leaf 0x13c8c8)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xb215422815) (leaf 0xf8dea25a)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x16a2744a893) (leaf 0x1616bb574)) (leaf 0x5d03a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(inc h 9 5 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(prev h 0 4 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 30 6 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 38 [34, 54, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨⟨(up h 70 [72, 78, 86] (by decide)),(inc h 45 7 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(inc h 27 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩,⟨⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 13 3 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(inc h 42 3 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(inc h 5 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 54 [53, 50, 38] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 42 [44, 34, 10] (by decide)),(inc h 20 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 74 [73, 78, 90] (by decide)),(prev h 50 5 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1fdc48583cf121925de4858035121925ce56186a31589258e57e864d15fd257658585e3161925464a887f717860a0c5e0495197821bbc5e148c19182200c6138755184923066128303184d1e863d08c510f5e313a3d0c8030f42202245fcc71101e31ca455cc79102231ea40fc81712ea23044ab886f12a1205e45f8817096e22aa40bc957129d12de49b87fd1272207c20787f481e703cc40b87ff096e27da079c7f913ee03cc403483d95e220f4402818915dd256e3fe879d12b312542804957928e019c4a44955830206ac0b349458b5618020d1c3b3034605ac0b349438a0e1ff20f8c1ed03e1219e403831510cd25061188071046d24d60c382be81f303e425b87fe8f5f1ebc3fe4035806a1fea499c2d105a60e82389c713100524c66048737181524be36288850d8d0c0e181880681131fdc0308089015d24b6402817f05a221161648845058524ae3eb8651089e1af2494c4d309b22052477c65111dd249e3ff84b309f6158a492c64f0bb61afa480c4370ca21afa3d0cc4f18a224043d08800923b0c5448e49238ffe162c27b8566924315ec2b1491f9462291a48ec187038902c605887f6920b1b54482491b8916121248ccc39101630ea48bcb91048e2e4a48ac7f7029e02ca489c0b30fed10863d987b911ed019e03384210fed24465b28b7892132f343c58bce90af316c42b49078fee052c0564905887a1f5c2eb86c091ff23fc632485791fe318a2dac857100105de0bb85b51005215e10488570415240e60482d518152406627836518a123fe62f880d18c123e6381878691ef187430f88148b8b171440248f58fea15ec47648f38b621e6c38948f1858a216c16348ef8c9e0e7a476c7f50daa10f422b48eb874e23a42dc8614881f015420788008fbf1e7c3c447d1848a09041d047cb8f961e643ac87dc8f6f20443e8875d0f6e1f7a381c7010e060e7a474c6210c360e9a473c0b5016e0e820e4c1c703920e82472cc811921238e41b8adc91c320dc56d48df906e2b6246ec83715ad1fc63f889f491b71fc44f948d98fe227c246bc7f113dd23563f889ec8947128c4f348d389462792468c4a313c5233e25189e0919b128c4ef481b90362722465c81b138d232640d89c4918f206c4e148c590362702461c0a7137123064388960917f21c44af48bd90e2257245dc87112b522ae410893e904f209c497489b904e24b2429c853124121ce429891e903b2444439881d120521fe43988fe90eb1afc45586c290cf068417b41f183e20e72421c3af080618f41fc483f815a1fda41ecaef0b8a2bc241bcad107662b4a418c9cb092e2732412c7f7015200bc0574653875e18ec32988011047013c024481f926e24e4206c40d0ff9206e4de83b1137d128e4ed89dd01c71fec07184a3100920664e588431399205e4fb80f981f21fea3f8c9e9089627aa045c43f01161ffa233c9a9134e25ec41f897c814b26440528992814f029c4d1899113261fb4053886f10e2268c233895112c225cc05388711042268c23389a51312262c4bd897d12de257c418894e8fdb259441e896688cf264c4c88947106e2522053c875014e21c44b1886f12aa219c4a28827126a119c40b88191036207c3f887ed191e323446247ed8fda234a3f8c7f111c1207e41188ea9037207c47c48199036242240bc8171231119e4128926814f21c44378821104e214c4bb897912ca259c4b0895112a6251c4a48941125e2484053881d1032240448188fd11e20e5c47740a79222242c48680a708cd21d6438886f104226344c7897b12fa20ec4b9896112a620c649f8937106224e241dc97d12f6259441d896690e721cc47683ad11dd21ce40c88f088cf119c3fb487192ae11044ac486f9042219c4a1482190de21c4410881d1032244c48a890d1202240c47e88f1072a23ba438c853124521be413893090cf219c42988251249219e413893290a7246c1da891c904f24a41d7892a904b205c4108916902f206c40b89069037207c40d88f6903f208c40f88e89047208c4128c8d1916230a412c7ed11a1208e3f888de9043205c40e8904902f206c40b88f49037207c40d88e6903f207c4108c8b19122302410c7ed119d207e3f888dc903b205c40c88f2902f206c40b88e49037206c40e8c89190e22fa40ec7ed1199206e3f888da9033205c47188191036321464188ba90371fb446448198fe2235a40bc8171032321c64288bc90331fb4465481791b21fc63f888d48fdb1fb44634811801221d4005480f801221cc005480d801221c4005480b801221bc005478b8012219c00546a38012214c005464d800a2094003444b800a208c0034441800a208400343b5800a207c00343b38002207400143b18002206c00143af8002206400143ad8002205c00143a78fe61fbc40843a18fe21fb4407439f8fde1fcc406439d8fda1fc4405439b876a000a1cbc3b300050e561d8800286ef001c1d7800484fb001c1d680048453001c1d38004844f000c1d0800083cf000c1cf800083c7000c1ce80008323000c1cd8000831f0e5c00440d7872a002206ac191000901c60c7800480db0354000406b80e20012034c06d0009010e0358004807701a4002403780860002017c037000900860028021000d007e002801f000d0076002801d000d006e002801b000d00660028019000d005e0028017000d) (q (ReplayFast.packedGroup 6 0x3dc07587f901f224824d7c2950512200c3ce881a881b10343fa4149829a05242b349ad86ca206a4d5c84905ed26960b4890a934705b44854845908a20121b2c7af06ca200a36fc2730dbe20024d0c1b103660e724cfc6fd0dfe0e7a4cecb9d173e245c4cdcb8516ce2dc24ccc2ff100e0a24433436b900a0b3c1b588c28f971b4c40785830f95265e5b68b80932b2d1c5ae498f963a2cc247dcb1d166d239647288fa931b2a0454a498b91ba29aa4c4ca5714d5261e52b8a7091ab235452340f381e6288a4a3ca09144523860798a1c91bf282450e48dd91ba238c52c48dd91aa238452448d5919a235451948cd81e6233450f40f3918a03cc50543cf81ee1ffc07580fd079e1fe240ec81d128d12de40e8997096e237c4d748c5903a231446e89988f4323643d04985927e1e824c1cc07182d26066038c1492ff301460a497997c62fd24bbcbe317e525d65d888d092e32e3c5d1496f971a2e8a4b6cb8f174125ae5c68ba092d32d945bd4961967a2d4a4afcb3f16a5255e59f8b5492ab231c5944953954221ca4a7ca791519253653b8a8c929729e4547408d811a28fa4a4c08d1479251e4cb88c4903b251c40e896c928f25a44c148ab98d222aa46dcc671155234e6348c6c9083319c63647ed8fda289a413c7ed144902363f6808d14511bbe3778a0c8fdb251c42088db11a61fb441389d6928f1bbc50849458dde283a455cc6b115523fe62e88fe8f43312c3d04819988e206246ccc2311b124fe61088d891af307c46b493d983a235a468cbbf11a1233e5de88ce91fb2eec47e8951178d23f64848bd2918f2bb446348bb95d622ea44dcae9113523ee572887e90e72acc439481f9562207a3f8caaf0fe1239655586fa91c72914470ca2f11ab286c466c0f3140d23164d684b681e7237c07988d5119a273c4d588c481e703cc4fc48df932a23764b4897e893323f424c48bf91f61262455c8dd115622fc63b48ab915631fa46ec8e511ba22fc63a48dd915631f246cc8d9186e230461648d99232310246bc8d7186a230461548d7923230fa468c8d112a22f2a468c90917ad233e46789511791233e4848bd4918f231c467883d15f5233e4b18b08918f257458b48bb9176231c41e8af8918f258c58348bb92ba2c5244dc89b117620f457b48bb92c62c1244dc95d162521fe43f889b107a2bd244dc963160521fe4ae8b1090e7238c439858f158121ce4b98ace903f238440f858f157d207e4b98acc8fe3237c3f8858f15791fc64b98aca8df7237437d858f15751bee4b98ac88ddf1bbc46c87ed13a62342377c0f313f912de25b88d7119e231c4e844b781e627ea24cc8bb0fe212dc44d887310fe207a14ec4990ff90a5614e8805052a1bec40143fd985e0c6461842838dde0a0c3fb43f9875e0ff41fc493b876625520abc79d02ad246e1d8891a90b70ebc02781df00911e26404879d0dfa1e2211cc23710b608e241ac44f09d6210a11ac23b106a08d249cc7fd0a1221f42834073888201ca49bc2bf100924d628487fc840b0814400490f8766167a04ec09d0fe9243622b87f48acf159c3ff45638ac61ffa32fc65f10011ede37487b692170ecc0b348f38cc22002101c2031001081e10388009197083440048c9875e012204fc09f0fe9230e1648804917b0b1c40244858762121217bc2f7100d22a626087f890a7203c3ee478f8f1e20223c3c787101115a62b487fe905314043fe47918f2220223c6c78d1011206e3c48808815702ac3fb481181521fda2b5c3af07f115962b587fe879315943ff43998ac21ffa16dc81107310b5e16b82db102500a601483c90ff11fb646487ed136226cc4d489a708ce206c3f689b108ce269c4d489b308e21fdc4c989971302214c4b2808b12cd206e3fa80bd0fee26444cb898110a6205e4b2844d12cd1fb640b881b132626443f6881b132222f440b88a910a6260c4b488bb0fe212dc44d8873103e21fc47d882911f922f640d8991102e1fd44be89811152214a3f6c97b13021fb442948a992ca01f44b348718da221be21e8874835f06ac0d7839c814f20141bd880501c2029a41dc6bd11521b0a410c8f3100502be05787f6903f242c487481b917a266a3d0c7a118a920663d08c52902f22f44ce44b7896e24ea3f8c95712951e8e53d853b14f91d7e5c886851725164641283a08b1f2adc0a68ab489472a2453d885114f911865a0862316850f3e2ba856286331d7c18c8804806b00d41e787f688ab1b8c35e43b791d225141d3415790061e7c3d1880102ea0ac20a6c14d076e055c3fd43b78b1e1fda0a6c7ff029a16443fb42c385862012053c31f126902961d683b681471fdc41f88350165023640c88cb0fe2128c41389d91036207c40b80a7104221bc43889b9134e26ec4b2883b0146259c4b289a9134e24dc49c808d08aa1fd2051c93f12a602944b389651352269c4a38949014611843fb40a592c2253c4af8975131202944cf4817902e25bc46184671309207e4618467103e26244d080a71375232e0798a009033285450988cb1406206450248cb904e275446988db108303cc4ff48279196210445e89a1104e207c4c54841936e22f44cd8991132626d44d48841134d22f64138987130a20ec429c81d12d5209e40e881712e1207645e890d127a209c429890b103924f625b893c921b255c4a6490b92ee) (ReplayFast.packedGroup 6 0x2ce2574c39d00c608c2462c4e909d60e7a238c8c508ce11c44c94ae5848a017411c4ae18fe22a1454c486183b60e72119c23110c208ca56fc7d113f208dc02e83a08fe32a943f848e5954a239240fcaa5103d254e552895289e3103c2b584f10ff91f7e404863b0fbd2b7640487d70c8e1e1a4f1ca8909461e8c4f147d3901213dc3e987b90f19272647483b70786272256dc2df13960e8214ac295100d135e51584d71459289e3678a2681b303643fe4ad98ffa100c278882894f31f5c53c4ad7900a03845584aa789421212552caa7028a2a923f6c7ed15a7286451041e196b22d5c0f0863f100120963fb827910492b465cc8b9b0ebe2df44cb4acf83c218ec400494f8caa1c4a4a5cc0d11ad21464a7894b14f629f4539885114cd28ee367863b0d9128e62298562943b1fdc0f882790b2325042c848d191a225e244dc8d114391fc63f8889a904f209c51c47ed8fda28ea4bcc5c512f1231e2e28bf0917722ec4ee88c716552b3645d8b268b0f22ec5924585975e286a0a2c5850ffa161c0a287f48b0b1fe42c287fc80b7007c02d4a578296295a565c0eb100d2b2627687fc958b0a340c289a29367201c0d389b2945f069414c8a2e94ef193c53b489d8522076c0b6893a83db227440041a3851a07b40c281a2937f26fc3ff4ac389d212242598484933326644034947928a251a3c8c7bb0f212b063cf878c957f1efc3c64abd89da206a51fcbad1435022e51f808b0fe920ae3fb80af105602c255dca25143920b63fb80af105a244a55bca17175223f255ac57b13b524a651589291459241e3fb8033120d26164018be517d6300c4c1898511fe280442b88191517283c50f49db8792225c2b1418f9712276c50d40d7831e035c057485f9682217c5a1436586ca1ff24c8ca670f4629bc54248bd8fea25f44c8405b91ce016a06ac93701aa22f2504c649083a15aa16bc0b901760b5c47344a39516128c5338a6e892f1b3c31d8a09124a0e7a06cc0d9092e1fe203bc07500ee0e72559c5c517dd2ac64028317126d2abe402831711790b7e16f873710092aae228844f073d2a864008173151d20e6408883901552a563ff845115192a3e40088cb105e081a546c1e703222a343ff440f881e1032546c5751376158a53cc4f70f7a1e4a4f0c43d08a6278452c4a778dfa29aa538c43d0daa1afa535c5db136d29663fa802704de027a52bc7ff029a13dc4df49f590060e7c4cf89f4853b0a743fe4a4988921fda523c7f5078a23d24f0c43d089227843fa429d89da256a01dc83f0076204206cc0d9053a200a522c45111dd28fe03e844d889a1fda51ec7bd0f0d28ce3fb80b500ba02ba518c0b90176204a517c1db030a269242dc06310b523e640487bd11f128a61338273144f175c497499188ce23144fb89908407200410188610409033e1fe86df10622d445b18b4b019d274e1fe89d2944b1b7c4ba48fd8dbe23f24a2c499128923964ee88e49137277444d48bb93ba22ea4aac9dd12a9209e24c88268ddf126437740f3878e126407947ed89321fb24c5c499078e262a470c3c70932238246ac499078e2352462c499078e2312233c499078e119a511c499078e2374538498587fa26123d0c3fd0f41235e1fe88d6943f0ff449e4979906225e250ec83112ed286e36f88ce91a31b7c5d988d0942f20c45ef45c590622f820c4c1890b89227632f889d11e5285640081d90fa216d2207c40f0ff9284e40484f70f7e1e1a508c80104ce16d2238c9a908e2269a25bc80116d2245c25b45618ffe13dc3ff89230b16223c2b04a0f9822304c4988bf917f928361e3849914322352505c6e50d9128262ee89ff8d9e1afa4f2c3fd180627ac4c187a1127a277e47f8819139b215c50044e789ce1ff24e5c73705c220124a4c5750ff9023624c89491396285c45f89ff0119272e413808c917f044c5014831900e2f6414a8bda8933272c24c89cb139a22fc41887fc917f03643fc449990060a744e643fd87fa201a1e3c49913ca1fd41e388be93bb27744ef88008dbf2edc5da86df140f1b843fa4a0198de22aa4ffc6ef0fd927f64028187062a24da4fdc85913820e824fcc17f048208d24fbc9a9017a269a4fac5a70e2527ce3df837d047527c60b689ef8306242a067cb6116ee2e2406749ed81ee1ffa4f5cc111826240c5fb8bfc93d328ac0908a2c93cf201406d82d311e1207650c88de896f2dc45c28b9888cf207423384b693cb22fc0148498899f28ac2678a2c90b3200402982450b69044e51581131459092e5c8824b17250b0e40282c310b222f24f1ca5314b5278605b87f6824f061449b4125824a049c1ce405b80b601ca4e9c80517f2240c4bf8c011822274a4efcadf02ee2b8236fcbb50dbe2eda4eecadf0b662b824ecc5b10e39033e4b8899d12ea2eb44bb88cf13b103264d489a70192033c1d049db973a2eb24ecc97f17c2274c4ebcbef13ab300460849d3930a24f447f881913a3210442b88da939f14dc1d34311862220124e4c5fb113a17f24e3c4030ad50c4616683111179271607b880693871fd436e83c50f631fd4205858112190d963d883651001270640081730482232a4dfc399111e159a4dec27900f609824ddc4b509660e7a4dcc3bd0149246e259891a936f169c48749b581ee03ac3fc857501f215924d9c2ff135526c61b2878c9243))) (q (q (ReplayFast.packedGroup 6 0x12544cf881b13ea1adc4934c418fae193c35b89bb187501b603686709473239c6208bf114720d944fd4c41900a0dec4964a1d80420074402837b17a919c63fd80f50ce105260a78a49029119c63eb81b3036206b43fd825704b6097c2f189a100c6232451d87f7105628f40a78069006a317442d865310021ff4276879f03da310462f86b303e219c457641f183e2287411b818908961a8462b4c5f879e1fea62ec7fb00c623242078c5b948e316607587f898af23a430a4c418f862bb251dc7d70dd6112451d880110b62b2460a87f4987f1fdc032882498771ffc2ba84df0ac530e65e987fe986f28e4404478f89da1e743c74a138ffe1f5c2768a9517a522de40487d70c8e2afc45b8a12986b1f5c09e429d881e0a72618c8990a36250a617c7f7017609d40574a2394462c9a5eac805074224cc5ea4c2d8d9e21d2615c9e1074104f631d887082731e744cf879280b7016c09c813d1025309e3ff856f0b12159a3dbc58d0f6d30962eb8a3a980f1ff43d68ad9133d2fce2eb89c897b725143fd8a1914422f6a5f7ca5b14ea278a5aac01d002e01743e8823680e7091402e80b500e5288e2388945144228d452e8a2316ae1ff257ac805030a0a6457a4b1798221e8650f87a083db103c02781ec819f2cb456680ce96271fdc05a8b12960b2c146044a3d8fee017c5aa49df8fee264c4fb88e090332c6458547a18f42277c40c89e98fb221024a7ca2b145a1fec4f48bee920f202427b8a3c892f20243dd8adc86fb1f4454742c397f22c5c402403b8ffa00ec14a87de807720243fe8bf3007618ec5f8403b920e201440487fd09da15d44a78bf3063a270c01d87fd120e20245f98575180d00ee3fb803314ae09fc58480670c762b044e3837d058600ec03c807b124e125a01dc7f7100a00ec41f80b711ce24cc0bec17d1185241e4838c23887a1fd2483c453100a20243fe84ed0aea253c5f98aed08920df43fb82c3125a09fc47380f9120d307e404879b183d30860308bde983f267c40d4c1d8e062a9a5b2c48f11b5241e3fb8033120e2d9441f4c15887a24824a7cbf310061ff42ba84950f5a202414e8ad9183a1bf44dd88030ea6200c3fe880909da15d414e87ad092a2b645f9894f133e27145658c150ac5307640484ed10061eb424a8753129d30561cb88a8929f253c40d4c07938a248a5facb7300ed1f362be87cc97e71f5c40447df901213b43eb87de97e32024276879f14712afe40484f7157d2abe40280e1155d2fbe08c83a08f9b1b6c3e64ac1901213b456047cd8f9a1e5c4294bc381ee2f0c4da4be38fea102c5234bdf81f62f325edc81d17b322fc51a4b0d8fee00cc0a78b0c97af16242b44bd581b62aba5e9c575118a158a40ec947103a28da161c80501b60b4c1614bcf81f60e72586c7f704fe2c325e6c0f507392f2e2768575110128e63c688b9103522062b188810ad1050e0a18a388867119c2388993086625f25dac5871769033e59c8b7d019d2f2640487d715d92f1e5a78b7893171ff44c587a31179033e58c846116422d3c5bc80ce96172cb42308b0a978722142b44bc196f622aa5dfcb030b092ef65668b38975f1fdc03a8bae91b7137c4e7850a9083210446d4bbb93222c9a5dbc46711bd2ed659c8bb3969e292a5d8c6f514f12ebe03080b0964b29345924ba9805a24ca5d1c06510552e8647d8b8f88c22cf258bc8c7130a30044818c1113062c5a4a9c95311752e364a9895496f72bf4469484195fa21025bccaf712d1293657b8b7694972bdc5ba4827904e29323f6c7ed149928de51b8a4a8f870df43e1880495d32ba43ff4af595ea201202dc01d00b510ce21987fe91e323c44024b7381ea1fea279c4f30df2128448d4ac583b62b12581cb03096d2c463fb8a311622204a582cb0518152c5658a8c08923f247c4c344338866162c5744b65829a15a25acc8e71055274e55989d296af1e8c54246cb8d961b8c3634b0d961a1fda5aac14f10212c7660089e513062fac5f3893116392d4e59a8b3c819f2cb423080ce968f2a7440f4b3f98122b6c6054ae989be15dc2b34a35946a292a0f8c1f115d12cf65a58af887f310541fc4259850609644974b15962a302a595c91f14b92ca648f8988819f2cd40674b2795321fc2592cb8912e2267455d8a3f12fe2acc6008b1d98222c5e50f89de962b0ba417583a096072dcc5c28ad116062e62589c05d10552c460a3883e961b019441c4b0b931e2bfa584c8390fed2af6404879f1579252e4bf8ab318022fac6088bfd1296277a583c441074d2c1639c873b10292c0e48b8b669033206457d4985948626124f2ca4313c9033e0f08a43019d28364b388171419274e52189d295ff07844ca496983c225a2488c1e1122103ce40b80f29317205c4b3898a91c3205c47048d5902e259c46a4467902e119a48fc967123d288e4b38817144529964b3808d149e299257eca4311fd2bee521885695f307845b04a4d92ce2932525c96714952bde0f08b62939f14d44e749df94861e844ef4af586f62b5a578c967102e238448f88bf11a92bbe404879d15792bb6404863b1581217e42f8b2c9487290c4028c570f863162521cc5706fa3162520ca75094526b64048365135a22e43c649679482139c52149659566300245ec98d11c911c640b84711179205e4b28967102e022c3fb4aeb8b0e) (ReplayFast.packedGroup 6 0x13b431d8abd092a1e7c2ba8acb18da267c2018b650a1614dc6734259979620242ba892310121f6467082591796201c3ec8ce10fee200c404879f0aea13b413c807b162603e42b4814d0c76329a12ccc350c761b3c2eb897d185a09642298c1916262c645e58807007611843ec8433165a25845488acb14061bbc4c98c6b190a2a245a38aeb178e33843fb89f718f22eec66c8be71642318c66d889b19d6200c4818289143220246218a6709da2df42788aed17f21f0c4bf892d0f42253c608898b177e3002657c7d9195d33ae40487d7101213b45e58805186f288c54a88ef11f2113c4d8c3cf100d13c627687bd0f3e32ac3808a230aea18ec3678a9515561c0c4df8c39080620d41fc8b650a1e2fcc25cc4b90a15055e5118575195e200c3de84ed15da2a5440088ef04de05d44838c37136223e4101829502ae113c20784f101b233744df4ce992fa277c65c49018bae2402673c6cf17e5335e5598beb18322792663c9bf0806331c41a4ae199ae2b82648c993192133965908ab718c612da654c46118c62df45e38c8919b62e2451f896f1951247e528891e99c7200c3a984b3096a27d246acb0711a93386403880919bf13b465887f499bb143c49a4cdb96fa267451b8b8899b32df44b7896b1712245c5b38cb2946f322451b8c8a962f255c6668911162d335e48f8cd5917e32025ebc957199a2f5a5dfcab310322efa666cb2d177a3332669c7f700f632925ebc911031d15be2b78bd6912b076413c8ade8f0f20040ec8241112a1e1a668c753100a276441082d505122aba667c80510121e344d787c301a933362308bb2995f20243de8cae99971f5c509883a999313cc65b4cc78a1e142a662c14d17b5330e3eb8ba29983113c64a4cbf965632f650c88e096cb08a41bb8b649977262c591491f923e3272651c7f71002015c0268ca30b6932e663c88bf165532de477879d1761282e21e87d7141532d65958bba99672c8464f4cb18fae305264fcb3b193d32be40486f50f1d32b6404878f0f1a19444cf4915803600643fb88e700f62452505c647141532ae31d8792962f2e244b68b9d157628fc58b4ca991362c5a24bc2950512125a577caef1011329e3c68c370f86307a634cc691009248e3eb8922994b1fdc13c8b58994701ac4154a0b8daa282a430c0df03bf077c4304ca181fa1fea64fcbb3191a28de42f8b3493e71fdc05b89f2839f073c1d04947928e28dc50c88de993b1ff43d18ae0963b28d445f8c6a930b231c58e898499372ca445f8c7c93b31d4c4ec41538502054a64cc5b10d9e180264bc6e50c9219fa64ac6e50c921af2649c3c50daa17ea491c7ff0892248a635cc6b146e324650c8bb698e731e45958c731405323e63f80f2991b2d445254c8b96a22932644cb4f1499255e566895696772b3459d4c878b0e255a642c7ed14c1320e3f68a64990328344c34c7d941a262263cca0d14b9251e238894698d7119c4a34bdb81fa2f0a16ec2dd10112bc663587fe80db0764036478f8f1e20224e9ca9108e225143f68bdb18f6254c5a389d318f9282e2eb8a0a93a728643fd87f7132627dc5784433952228644138a6713a610cc4a98bdb18f22d1a63fc467128931f65308a5d14812a2653387a31511288e26f8227096612245114c7b94ca29844284c7994c229cc4f149d394ce29944a688510f46294c52f418f97ce25b455d818f13a52a864008241154101b6133806c922b00b448a4bf18fb22fc2425c4490fae212a592c569110a1592067c461165a2c642c38b39169e2de45be80cf16422cd459e8b2518ef1f641c987fe98eb3024605874705be2c1c3fc8c7382261fea55ac7ff087a2ad245cc8090fbe22e45e44c7183622b12637c7ff14262b0c5224c6d8ff2079c0c88753077a281231ac8090c6a2b0258bcab3162d054e0a982da97531fdc16882d311ce09e40518a331751240636a890092af255c4af885f1671237e23888de98d710f45744c6991ce0b640bf88448043008400d837d100101b603689bc98cf1fec03f8c6595ea2f7a544ca731511318e5968b5388c22d4a583c4d7160d27063fe84ed12851e1e40081d913810b763818786858728fc55b88d105850b6616b82d905ba28c260ac0f7182a1ffa093c1271009284e32786510ffe26ec5094497892e201258bcc0113022c5a630c07b08a61af2583c4cf160e253a577c99f15dd2afe1b28abe983f2014144831713ce1fdc4968bd511ce27ce01680a2912b26c40bf89f28f23202431d8c1e8f0f1eec3c888950f0d315e3ff8c41900e30fe07b87fa984b284c3fe4bcb900e3162502c7f9137622a2425c6eb184909de1c4827705b5209e4138a2b0fda1bbc5028a03109628b2511c1e31839235646a8a22853b252414e4ba397961ffa039c05300e51f363ac87cc94731f640a147918f22202250ec021003a253a036c06d100d274e4018be713a519c65d187f680db1fec4f688090ce21ff427387d70ff6097c0368a1d08920f3a50ec7f7029e30fa036c06d10371fe4092c0eb0ff501b633884e718ae06cc0d886710ffa15d409284e70fae1fec12b825304b6097c3fb8065105601b44d083af006e206c51c87fb036606c433881250ffa139c03689a1075e0bcc3eb8a95143a31043eb88f89473285431d8abd17c60a5451c4c578fae1ff42248c5e90372a54401879d0ea6)) (q (ReplayFast.packedGroup 6 0x846598365031d0b0e672894a831f310c3e1878d0d6e30645d2818e853b00ec400891716fa2da44048ce10fee1f5c2198a91132631fc50c8a21163a32145448b471632321c488896b10062f9c4fb8c43053a0a0c13f827906d62e944828b89157625f45ce89df197228fc5dd8ce519ad0a7640181c9101233843fb803b10021f5c5e5857509da201c07a80fb079e2f6c0ef8453029a2d5460f41c9979620243eb84ed186d049e22783ce8113201c40487d9179615d467584ed152a07243ce8cad01120a544d7865110c102263fb812703921f4c4038ce1101233ac5e5803b10021f6414e82f109da2a543ce8cad0f8632bc07d831705860e844808807101213b40e487d917962a543ce8cad0f8600ec4008ce1053a32bc09387f719d60e241c28279112a02244f2c259135d022667580db179615d4403880909da33846628088912b1fdc0ec89f900f622544738a5913e605345784901974a1fdc3ec8127101207243ce8bcb092a201c657803b10020a742768a95195a24043e1803b10022f2c2ba880719d60c5c40484ed19c20a244f3892d128614ec2888073185626fa480cbe518321f0c5fc8a91132631fc50c8a21163a32145448b470866310c48b8b6919d62df400c801d143a036c0928b3f13fa280c58b8c91196921863278c6f137614742b447d397961254404879d19c200ec400857500e6181629d89c085e328bc3fb89e114ae2fd44f942c393f2218406a42598d6e284a0e4cce100762004093826f100e33ac51787f701f62a444c98c7f17961f6450c8a21163a32145448b4708662024621891716d215d418b84ed16fa200c5f3828912060bfc0ab8a5117f2279c52d8bbb03921f643fb880103b201ec13c80f910b2158c2b486b7029a09620e4cba518322c5c0d0827f006603e407a8bdf123a28e40ef8ca30391049e548899318fe2f2c3ec8a1914422c746428a89168e10cc4038809188633843fb89f70076200448b8b6919d6299c2768b7d1632321c488896b024e2e9454a82f10f3a32bc3a98cad17f21f0c60c87d3030e09fc01982330c0a01845f28abb16e606bc2eb891d0c46324c4be89df19722eec5908cb317122e7451f82c3156612dc6008ba113061e846088c75131623e60758a028fa720245e5812705e213b43ec8a950f3a32b460c87b90f6632bc5d2803b1002245c5be8b6908662a444c98c7f1432288458e8c8515122d1c58c8c87122225ac6218ce10fee27dc1b58b89173a0b0c25b8c6316422eec3e9843d19d11f4e2eb87cb14261154538892912fa32fa302c7f7006609fc18b828913ce24b4473889d0c090bc60938ba50076200448b8b7d16d21f642198a91132631fc50c8a21163a32145448b471632321c488896b188633ac4018be712062aec1788bf912fe30643d08789982230045598a3f173a2e243c3ccb30d972eec0e84605975e2f7a1b5cb19165a11845da42f1824e2e9401d8801122e2df45b487d9179610cc548899318fe28645108b1d190a2a245a38b19190e24444b58be71576200c40484ed152a310c67087f713ee1e8c5338a2311de306447c890112fa277c65c8bbb164232cc5c48b9d147e2acc4f28beb156e12dc5d081d3917a073e5288c9a824f2f2c3ec880710121fdc01d88010aea33ac2768ce107120e140ec807b04f22c4c54a81270f3a1254657829d195a1f0c4fc81cf1002099c3fb8279070a0e2418b828918e2279c50a8c6901ea00b45d78bce839f0dac4f983a101b60bc404441278fee338403d8279162600ec4008807070a0e2442e891716fa2da43ec84331522264c63f8a1914422c746428a89168e2c64643891112d6310c675831710062f9c14489031832049c40484ed19d6201c5e5803b0fb220046388a95144623bc47c81cd875e2f7a093cbf913ce07445dd8b2119662e245ce889b12fe1e846088c011566161425b8c630066073448e81d3039d02263fb831711e2049c16c83cf01122f7a1b5c14d14ae2c942278ce283a3294452d41cd862e0a244f38b130fee061c019836b123a2c440e881cd074109664f98787074100ee5e585751012248c40487d7007620240d1cbcb100e18ec24a84ed152a15d41e78bdb089e04e428889388077201c40484ed19d633843fb82590c7626bc0d18a91132631fc5e58a1914422c746428a89168e10cc4fb803b165a1e7c533880317ce240c2eb89b3174a30d4365897d13be32e45dd8957177a310c56087d311721ecc60c8bf901d6280c57642599796202427687cd04b22a5431d85d7144e30b42278789177e10863a9813919321084302856f14ee26ea5dfc80319c22f2c4048259157b201c31d8a27050630b42298b1309da13c42ba8791983e33123c4c7c3179109665e588090f3e13b43c8863b0f122af412c47919006201c3fb827919c201ec5898bcb10121e7c2ba84ed0c76329c66241a3979615d4404892310121f643cf8bcb09da18ec55e81a30f12096637f879083472a444c98c7f17961f6450c8a21163a32145448b471012201c67082590fee18ec56087b30f862fc45fc879f0fa613b467589af13ee10cc621803b165a0c5c533880317ce240c4f3892d1596280c5df87f7034630846694bbf974a30d44be8c1918f22eec4ab8bbd144e1b8c5764791892a15d454a87911556331a576c7cd195224a465d425997961f6412c87531012) (ReplayFast.packedGroup 6 0xc861c0800885bb0dfc00442878646002213bc3210011066e14380088333066c0024197833200120cac1970009064e0ca8004831b064c002418b831a00120b2c18b0009058e0b2800082c3058c000415f82c200020adc15f0001039e0ad800881cb039c00240d381ca0012068c0d30001033e068800080df01bc0024047808e0002022c045000101060208000807b00f4002403980720012011c0230001005600080150005004e00080130005004600080110005003e000800f00050036000800d000500ee3fe80cf18821ffc01d87fa819f1fec4038809014f1fd40758ca101ee1fe43ff87d7156900ee053803b10121f5c06740a79796029c404822389da15d42c581df97b6201a053c80701ee2024053803b0fae13b44038a95079e191c3eb844f05b9029e4038801014e03ec07a81de814f1fdc13b814b100e20243eb803b0c8e13b440080a710062afc37285d718c228a424b8805062e088a13bc807101200ec27687bf15ba1f5c54a8277089e1c0c4028317014e200c3fb864710022afc37285d718c228a424b857517b6053411142779012096627687d71361088e4f389f313f507263fb827f045e2c220b9cc6b117e05ca0c7cb250ffd05ce6478a34819f20243df8634814f00ec45b406d899e2c1c13e88ea80772714403880909da00ec0678bcb0fae01b414a8289135e31bc40185230f1d01b640484ed179615d401d87d7152a01b43ce8495186232b2036c807019e0c5c053803b06f60e243fb81530392038406a8ad7101213b45e585750fae0524670880313ce0c4447380c919c20e243fb81c90076033c0708807062e0dec06a880313ce239c036880901af1f5c31d81728193016c22983ce80b720043fb8065183e30bc338824500a6088c02d85b4814f20242768bcb00761f5c54a80cf100e029c14a8289135e31bc401879d0a4632b2053c807101213b45e5857500761f5c54a8389014e1e74656852117b5029e01d80cf06f603840e488030622201c18b89e701aa096440484ed179615d43eb814915ea33843fb88e701ae264c63f8ce1101201b40c78b1d190a201c06783170392200c4f3803b01c20dec06a87f711ce03244818be7014e2b5c12c8801122e2da462187d7174a2fe45488b7d159e088c33884530f4621d460c8a5114322fbc52d8b4704ee1b544be40d781ae03d403b4389901201b45e586eb0892332a13bc9931522274c4708ae1162d035e3fb80651002307c61780d710b20914029805b84e2016a12cc80917961f5c2768a950fbe096413b884b101109de0e4880909da00ec06780e1100e1e7c03687d7062e18ec6678ce1135e200c4f387f711ce05ce5138c2d0506114c338406d807633840b9880104ee01b43fb8bcb100e2024178c0fd198509de4038809019e2f2c3ec827709da279213bc80710120e14670803b019e0c5c1bd815117960724044caaf01121fdc0a7806500f609da0b9cbcb0076201c0e480cf06f620243cf817305870a541448803092a33420b9c809179605cc24a81c90076201c067829d86f62b2c3cf857518da301c668427784f20b640574259892a15d46034173839200ec067880706f62abc4048ce102af200c633884b02ad05460a8827682af1fdc0a78ba8819f033c22488090fae2f2c4048561019f2f2c40281731006201c06782ff19c220245e587d7100a055a0b9c8090fae13b454a8cc8819f20243eb8bcb100a0a7401d8ce1161a11845968a911632264c63f8c831012063c58e8c8510a22e344b08805179630642eb8be710061f5c3fb89f717ee2df448b817316d2310c488896b04b22e9455d80cf101220145e587d709da2a5451188ee819f29c416181130076338458689931012063c58e88070fee2f9c12c8bcb13ee1f5c2eb8a7112fa13b44028ba5188611845968a91163231fc6418c8510a22e344b08c190f962fdc3db8907144632fc3808aab14322904613845511c22d1c582891f019d0b0e4be8a0318f229045a3836b17122e7451f8ab3130a300455b8983096e1e846318c1116423024605873d05d2286446a429d89e2200212cc91716fa00ec6708b0d08c22cb45488b19132631fc6418809031e2c746428851171a258440287f702e62da4488896b18862f2c60c8be710061f5c276806517ee01ec13c891503b22c4c58a8259135a2b2c5508a03129e32445958a41168e0dac5c48b9d113625fc3d08c1118022acc2c284b718c62c8448f418f932631fc569417389da22e201dc809179615d4491803a811315d4491403b90122f2c3eb84ed152a00ec3ce8575100e32b41e7844f15de267c430403b9522264c63f8bcb19c200ec40080891432288458e8c8515122d1c40487d70866245c5b4880719d62df4401828902e60bfc5288a5b1776063c3eb8156831f310c60c899913662e945eb417399d6200c4818be71522264c63f8ce10fee00ec4008a1914422c746428a89168e20243eb843313ee245c5b48b7d1632321c488896b03922fe46218173050609fc13c836b174a24145c48abb12fa2e744ef8cb9147e2eec161417399d60a74403831710060a240e489e700762da44048ce10fee200404487d7179610cc548899318fe28645108b1d190a2a245a38b19190e244427689f7122e15d45be80f501f603ac1e78bdb1962077c5018453029a25f45728c9113e632e41d08bbb02e6)))) (q (q (ReplayFast.packedGroup 6 0x2fa45fd469f97ba2ee434f47f3972a2e9a3eec6f1170d1f6e5b68b868f93163c59847ab95022a6a3acc6fb11822e5a37dc6f1116e2e0a378c6f1114e2dba378c6db11062d7a36dc5c9107a2d222e4c58f10662cca2c7c5c90db621fc2c78ae68b93172458f46db8b261bec4068aac8b27164c4058a968b27160c3f98a828b0723743e48a6c83af0ebc00885cb104507560eb86290c56075447a44dd8b06203c36d87590f561f721ebc59307ad0f5637883d488ff1f6c26e44138fb611fa0acc7db082504d60ac813486c323641b0491991b2246249fc93f123125766028c1690e72a8c4394951949e298a1b0cc4d06c1246662583609213312451148e3988e288a3c5cc1b0f1523065bf88b796d6229e5ad8883968a20f65978833963617262c785c910662b8c41e8af29067258c58045c992ba2c3a2c7c80d0b9220cc554858f157120ce4b98ac6901b2a4c405ca7f0fe729a43e4ca5511c51e2e3c58c33118230a23c5c91918791a7e34f895117891a7e4848bd089df1bfc24684ef090902ce20f87f700ce1064059463586e218d234cc3750c69167e5c88b930d3e1a62164c3b30bbe16fc2cf405f900a0dc41644049875e01d402f80488e630d7c419472f8e5e1cc445b88a682cf0ecc0b5828d02cd13563fa843509a902c635f88830d8d02b605680b08a0b14143fe45038a061ff2264c4c90ff11db6405876c8e2b1c54401472b8e562012394c80d0f91174e32685d28de71ca4402445988b21fd2331c6631001108e03387f308451a8e3c586f285630ac4401420984122002105c20b1001028605087f4813302643fa409b81361fd215bc2b710050ace1598802856b0ad440142c185822012162c2c510090c964058324821b04343fd403f876a00fa0aec6a302b91c5e38b88028e331c6440144c5898a1fe225fc4bf0ff1131e26387f88e371c6c40147118e22200a52ccb910d1a2e4a52bc7ff0af6249a34ec7f50aee102c22d429385260e7234bc6970d3a20521b0c36118a9288e1b08c5293cb1ff420489258ffa14dc28241cb9682072c5a145098ffa14d424785088f331b5449286bf0bba0e7a34cc69910290b260c382c8858f0384163427384ce09cc47788748f2b1e643ca8814935f200c0ba835f056126b61de85f88d0b04c4097839c88df107c237424d849a1a14400498590060a3c17f82b092971ff4284888b0a09245624f85350a51241e31e8639073d08fe121823f102522be36088af0d790d866288361189d2406477839f0bbe1af2168c80305120b42106c80103b605a410644578772115a47ac3a711c311041d048a18daa0f142ed85f88f5f14dc29a88e88a0f125428342e598120b94605465b90061c5c45087188a8f15242a388f68a9b196c40044ff89fe1ff22a4c5490a9a23a234fcb911726245c34f880086c30d843d788028987130c3fc462f85f60c14409445d88ba1fd2152c2a505460e72316c62d0c5e0e9a46ac8010b621b3c31d879b0cbb197440048b986be0a3c1aa48b788ee11e440a48a78e6a1cc43978733074e11cc452c4751029225634d86a1074d1f8e0ee87e290c71b8c3748814816702cc1d3864d11cd1356200845689a3135426888148d27176c1cf468d8d261a341d345438a862052430c8e90bf51b2637586c8906f1ff420588008ccb199440044c185161302396c72b114a1cb2419c28f06a520262eb86c48fdf3024605873d0e7e0e9a056c7f7106602b23f5c29706911fa643183508fcf0a3c1a547e58e621cbc40a44c186be0d4a216c7f9098610b426047e386be0d32257c3f3095d1f8640582f9059a0c3419245f78bf2229c2fb468f8d1e20523efc61f0e9a17ea3e9c43708ad1f1e1c688f50ffd1e862eb87a08f6f0fd421783a6895f12bc1d3460f8c1e229c30647a18c8e1b9436342d190060ac415b80e505a20e82280c1a90a01014602780510f3e200215fc0e1057d15162a288e88f1f184445286148f1b0f0c31085fc8ed70a2c1aa445b88b61fd235bc2970d030dcc1a441f98d021ada0fbc1f703f20e7235bc683074d14060d2839c80a3014428042a7852e201414782a710061eb435b476986ea0d2235bc5af0e661c52330c6330c6e0e7a31ac3490ba307d40f9839c8b9f200432e84af0cc10d8e1b185008b9b1fd4137804f0131172e0f581e90739172641b8ad488231fbc20843d18fe60f42054c27f0151171e32386e50d79002e40185ad0e661c5a004c00b0fd600222cec00b0fd200222cdc00b0fce00222ccc00b0fca00222cbc00b0fc600222cac00b0fc200222b0c7c70015148e3b5800a8a431da400540078ba2001a278c5cf000d12c62e68006895f172c00344ad8b92001a255c5c7000d000e2ce80028953166c00144a78b32002a252c5970015125e2ca800a890712c40034481895e001a22ac4ad000d10c62558006885f12a4003442d894e001a215c4a5000d10a62418002884f120400143f78862001a1fac42f000d0fce216800687e310ac00343ef8852001a1f6c427000d0fae1fb800287d30fd400143e787e6000a1f2c3f100050f8e1f7800287c30fb400143df87d6001a1eec3e9000d0f6e1f3800687b30f9400343ab87c6001a1d4c3e1000d0e961ef800687470f74003438987b6001a1c0c3d9000d001600383ab00090dfe00383a90009000600183a500010c8e00183a30001) (q (ReplayFast.packedGroup 6 0xb5220acaef0ff50fee27183fb082a15aa08dc6390235044e0898a2c8727076c11e429b8726201a13dc4e304f50a6614c829b07392eb61e085fe97530a944854ba7891220a25cbc297100927be14c89ee97072e0c4014b87822227ba5c1c40d09261c525c0c48d090903363fe80cd105109ee2018a0884c309ec130476793762c921ebc3d70ecd2dfe5cc8ab68e871d0c6054b77862e20125b7c481074d2a2e4018be517d6300c4c1893f11fe280442b88e315152db62c587f68fe7240c3f788048d3f1fcc34f49cd97da300c49e898317ca24fc40688ff18262732573c63f14e3077440049cd943e2732432ca710d2717743494351869621941a845738ffe16242b98566871f0e3c448c7d90ffd13fe21b83ff09c62822066c89109fd031e16680c7019a24ca0cbc1970741275e3fc83c515cd171650f85c513ad21ee43d88008923200c248871296d71914324839e833b07a40b4819d13dd2d862248b60957f0bf455f4b6383ba0dd445c4b618c8e1b9c41d4b5f8302076c4d14a7d8fea160453e49ff8c7627fa5aec299107902961dc80a494fb1fd436a83c508b129ee36886be810b02145ad454b94f6152c53e490192021af23ddc7030f752d6e03088c885ab0b54174880507421cf458d4b3f8f3e2cfa50dcb9d18222eb46008a1b1565214e0c382348e9f15e43a7885290ab21541044b518dae1b3c1044b4b8aea20a25a4c7bf0f252d160c48234967f200459f8175013b02744014b3f900209bc46548899112200a59bc065046d2c3e0c98b0e966715dc205890c96631d241da83a091131c54444871a965f0ed412483a0963f1e7c4144b1b876a0e9a58bc5c1121d24062f0890096231bd43ddc7bb0f252c3e0388199056e1bd44614b0180ca02aa2c8ca330b2113c630083d909e20e9a55cc27f00ca08c2507c5d70daa1b024e8c19907411f9e1af87e6888b111425a83cd1371233e37584490d79094636b828304a21b1a21fc44b074d01f60a08565087e01f43fa483182ee2b7448743fd90620ff455c483190060ff46018983141e274236fc3fd0dbe20c45a88b631696233a4bac3fd12e925461fe89d08d3f20c436f869e8f170ff43c5458f893227741e3858f166d1bc61e389dd09321bc45c045c9893227741e385c88f930f1c24c89dd0f91160e24c83c70b051bee1e389dd09321bea36dc3c70932277436d8b5c8b2712641e38592919b12641e388cc811b02344a847dd893227741e387dc927f0ff449f436187fa0d8248cc3fd123116ce21a8439073d05de2d9817710012bce0c282308c8320041cf86410b4a19722a7c0ff02020e722a5c54f0a960e9a578c7fd09be228e29b894a8c8716fc45146418c82190c1cf40af8fee01ec05744c38ff2132444484c295df212408641d5968207545a14aed81f6201a43dc6d110f52b9e2c088a889a730243a48c0a822728ac08984d30ff124f61fe8c0313d6260c48c893d15cb23fc4e6c8e313992b8e29388910a492b762ea85d9073d2b561b884c08e931d243a383a6959f09b41388812918323044014a6980621bac3fb4007900616b430080070e21111e13382608887110c223839e8f8b1efc3e28352882f105c534487b88161972208c75510f61ff429a84108eab1ff429a849312850c0e3aa8303100512b62fd84ad0bf110be414842f0a09258e3fe858112c5016602c804a8b5723a42d548cf96c22ddc5c488ce958f23a41d385ad0c012a8e5518600883f107c2984ac186e60d5255fc2f910252ae6601898313a227aa556cbfd1819221e3fe85370812140a2bfc7fd0afe14cc49c45038ffa140c4438504813b1e743fe409998121d246054039813a00e404c4aa98d46205244acb91112a2e4a479c3f707e223ca215c52b08561492536c66507e61972451c5a5121d184630888a30c2525de244839e92eb20145fc890312fe300460889d0859f0ecc1ce42cd859e0b32243c4870909233e4b8899d12ea2eb44bb88cf14d92a0e2998a828b570e9c1db85ab154721dc2ff4a9b89261cd438845418a6a150254bc4950ff110c62188942952703e43fc4a838a722052025c04b11912a0618a82f694ff23a41d385b90c2d0eae45483ab098d29b64bf8be113a2275a126c24d0741274649f893d11fe238c4e842cd859a204a4d5c9ab100d29a629b852a94c710243334963891e20a222ec537083214aa1eec7f5078217ec4b183dd10f6117252ac3c30bf60f7c2614a4f8b620f662fc83d90c01288e40085b10f5a19724b9c3c50ea617e2407c8010812203a4b1c3dd07b21162446c82907e2250a040c803081a223203fc07f01020e7247ac575137615b246ec319063a183246cc12d02562682460c4930e921c422a0c49f0a5914f647485410a7922de1dd80a481db03b41ce45a38b4616dc487472d8e5a2012453c80108061eb4407c8010b62203a446c8030e361c642d68493074d12c638c84b10e251046249850280ab200402a841091071bdc37c839e90ff2004204850507ee23ca297c4170a6e0a4e297888d0a55046e37b8292822b045408d87d0881b1ccc39a83a680ab015420642938b520b22148c291052520f60c2890a90670dd41a482a1825a04ac1ce411185420a7c1ce410f821e04441d0453d91ee14f4474482f8dfa208e2de890e901f2004367865c81431fd4050882f013520365f48bfe9017) (ReplayFast.packedGroup 6 0x2843e849e395662fac5114909969a2be2060c9a90182269a469c3610f162bf448488d315f622aa21bc27f13c5089e113843696eb0d941af865c96db2f9c61e498d8a5e15041d347f188c21fc225ec4bd0ff923964c688e491c3302460587ef05d60ba44704af38fee20e6032814f10712a76600893d13062fac5f3893118950f4601a83d0931b2ca44c648fd90ae2dc44ce8c0918162e1451f82eb0e7e2acc52188fd127915262708548953330444a846df9802161455943a987522432041c08300f62db2041c45301060e62170cb2d08c21b7a065c0cb018d065e1b8839d0ba22bca01ec03d032d02665f28b7d171225c455d880316e226745c28a3f17ca215c5598c091816026454582e114862dfa4f1c1f513c529ce3678aab10e910de21b868e89c7138c42149e380c208c20eacb7d03aa290c5a7896b15ee2aec5ba897f1712313a21fcb911726092c21f496992122bea21fc6a1087d257e4c488bc8fe32df453989e3153a207c2c38a6f150a257c59c8a99169e1fc457b8b2112d21b7e59a86de950f29745434c4f94362542543ca67132229bc54340438476010c4e84c4d971225c44ce8abb147e25fc5598c0118973044624ca1f15c9311e0c0890a9887066c40945938b262392043c08700c2204261ec97f156627564ea8950986f0f042fd4a6d8b621e6c5364b8198122b6c6054b5d83e62d722a4c4a1170115162a4854497eb123c49c4335866a174406882b091e71ff420488f30a05258e2d7871c90ff1ff43d689588ed31ff42c0896310fe0e9a36dc1ef04d226f2159c2b705660d9436d44f583de1da2200c4f508012f5e3fe87ad165f12540664aff8e7a174a1d4c3a908b5208e34283488803107420045a98b52208a4a5c40b12952a9612583a104932e441248b9294872e445c9824b165e22524e6c49f0e59190636e86408f931f2457f48798c2621e430b49cb8b5221ea4bac6310dca1b121abc35706ce0d4a313c5370a6a2a0c31383a692cf20145fb8bfd17ad238e4718afa90af290c42b481794862fd21feca43118e0ff44ba89ca878f290c4e641e183c2259c40b83c69517290c5454a2394860ff249eca4312791b7e0f08a430dbd254652189508b1f259c40b8aa50b1d1bc60f0881712ce2a9437847c9902e259c3e44583902e259c2c146fb83c2259c40b8aa50df5164e40b89670b25233640b88cc811b259c04647dd83c2259c40b8aa50fb9252e36e8a2290bf252c42f454786ae0da41a945458a8e151447b499586a621341a547b78b9e1eda42fc50512720d9459846db81b220a22e4c96703c2205c2e4899510be1b6a572ca4312322b9256dcadb08821d22543ca8714a626223d5c7ab0fe1120e3758a26823f16c43324115822a047c11f4431890610c23dbc8290f6e1412183c807060e26aa434c1ef06ea21a261ac38b03ca1f9a434c869069102ae06080aa91fb2e6447e45c5973a1712618c5df0bc20e7a1bfc28f186909f613e837f081a1cf440182ff186130d61ba87e281e3200c0ba898481db03c40764c33900605d41af82b69113200c399888898630d7c0ba828f056d30ae3e881dd041d30a640b87f7132627dc4664c27900e0a3c1c589b298370e7c5b5890e81631b3c48380b08a9b200436e840b0a99305e1af828f0fce21341a945c5947e17125d5c159084921a6434834e8ccb2004367866495bf03d407d81f6887f092434d843e81431fd405b80a09573061c1bd8ab884ab113436b825510e927760ee8ade91fb2adc5f5475990060a2c4d74499840a01bc46543c7954a23f424c89dd078e1d645d54873954a21ca2e4caa50b911f2655287c88db72a9436d4c0590020e843e8816f041510fe21f83a097ff05e44854bfb84de20025facbf7100a231c60083fd13062fac4a88be7126230425f8c805030e017c069893681431fd401280a097d312c424183a69693191c5a44a018942038c55887fa808708ec021823091ff0f143fc485796e22e2c4b88abb12fe24fc47f8a0110ae238c50f8c1118022acc51f875f973a26743af8b7c97c31ff43d7893897bb1fdc01980a28c572d043158b4293972f945f542df93960b7a5b7c3ab16de131a5ebcc0d181e24c45f3880a85ab3024605873f05a91e9e40388470f4d21de2648877098d2cc615880d88afb1b3c40445718ae215f440a42df85be2cc25e8c803130a0bfc5e4c0e5056d2d863eb8b6090131b94404462d968218b45a14bc5978a201218fc0e309421fec402831f126d2f1618f82be88ef09e4118447388e611dc3f742d598120b546054bbf8ffa1e744144bb9887222da5dac803092a16c4540c711116a1c4a1edc3db074d01c60b28071041506560cc819504150afe4028373057d1e9e14b8a80801b01dc006471590061c5444f8718880310042b544bd902a14e43d38504897712ec25e882894f72dd46088b8918022e7451f8ab28d1f241c53d46878d0e1a3a5cac5a712e5047e08b811f0fa11ca63d28728970f1ff43ce888c970711641f7890c944b0f241c74979944a25e250bc8fd172a2eaa47ec8fd142d1136045844c967f08a45c14aef80262e1a4f8c7f5016e01dc04f4291835e0e741488b5e90ff21fc3fe482f86ca2cfa321c5d50c85104620887fc851b0a344f842c78c9620ba0ebc80506e60b1a006c00d03ad27be0d589ee833b0a7c0ce42d585d6))) (q (q (ReplayFast.packedGroup 6 0xe7401880a28fcb20543f2874500bd2f26070814f026d0b26381839f11de0b22025c05700952f0e0308966975b13b42ba895a975706242de8232962301840064ae380aa2eac211496796e60e72461c79d0c8e2c42177c58b15c5034e1a0833910da20145ae818505de24dc46180d3008516465fb8bed17fa259c60985908863223421883a692770e3c3eb899485470a8c49d4855900221541034b2f8ffa160459747b982321fea3d9ccb50ffd15c60ba820e804b038c27b87f71626239c1d0882b005a019c051814d021615a4292803f0f661ee401285710ff12b9660889e9943e27a2566c3c50ea6132a130c26704c1257e5968acd12bd281e3108bac85c32df417044d58fea1b7426a453f8a7e14f24f4c91915ca238c4f448a7852e201a31ec8010c7a229a135c26b140d26de2df89b6976b1ff42018bd6817f1fdc49982cd005a051c05f883e8d8f21d436385df155521ce5fc887310092dee3cf8a78944b0dc40c38437035d15b6224856c935b1d4c62a48d386e60d32416c7f711ce0e8402b882c91772f24158476d8c6222ea2b6c58b0ad909a631d8b7a838b0e2c318887082f705ec0e241f784d207dc130415582aa0b6a058c0b1052e20143fe828f09d7200c27544c7880621fa0b2c575092a131a0a1c9bb075502c63fe857509be02c40d58be301f20592058c7fd01622f8c26f857501f22bb407a8cb50ba21fdc623814289a313443b647a79802134c46944f18bc61b3c49744918b621e6c62a84f1077a267c24844eb8f5a13aa3a3c7fd091e131c22a89388ccb123c536460989422b0a2eec40b10fd13ae4018753176911ae36e83c50bed11a6401875309161bfc410415f8bba26b2058c1770162178c0d081ad0d9e2a8c0af84b3096a241c304892e82bf02c43fe8be302be15d426f8165996a1fdc0a1c03304fe1fdc5e18468816303e418e80b10fee00cc13f814302ca1d1c1c687fd09be1fdc13f80330fb215d463385690fea11a60a68b09184105960bb815b02d61e9a0a1c80301f21ff426f80b10fee09fc019874710da0e343ec87fd0aea0c7463385630ad2050c3fa814d02ca2fc42a4866481631d1c1c6838b0fb21ff4224846b096a12cc48380b110761a4c27589c708d226fa235c4490e8e0e341c587d90ffa15d44408a2509d213ac2354c0d92063032235c693115e02c423589b88e8f1ff40bb8747052a0a3c40187ad092a1d4c38947478ffa05dc3a38cb50ff91d1e3a384df0fee09fc01980f90aea2f0c0a68ca900c22c245f14ca981f605dc18e8bdf1952056c3d3c6cf19611d1e18e80f90ffa15d44018ccb093a1eb424a880500be1c443a384df110e1e9c5b74ccb900612743d68cc3892a2a0213dc44f04f507e649c84c7075607e2556c80517f2240c5564cb5889232d25d3c4e9174d32ee18182f6996b137c2c589b4996307142eb8623154532be2ba818e97e320141b88bf0989f036c08c8414912f13cc1cf45278a4e225c29447438e8630224fec36d06ce18ba4b9c69312e51d5e402837113f911be36786930d8906362c5846e82cb1fdc6278165031a071224ec75705ed121e24e8486995b2bb45e64c4b98963022654c16b1799261e5288a5b130e1ff2653c7010c85319e2bb843d0ac5033606687fc950b2a142e7495f96722df463344398fea10e44af4ca380ce0a4a296c5890a59217e42f87fc9853296c3f843198632201a456c7f512fa30a22a6c8ad0a9931be45e87a30ff9319e58c846116422d3c5bc82e08fe32cb45338b190fe131562d885f88c4f16c430146078bae181c30046258c4a189a36dc1a70db5264652d89909157299c4554c5396062ada53cc70314f131464bf8b7112a22e2c50d412f826204ba36fc89b170a25fc36f485f881615dc42f4c4d86ca1e7c4ca4049825a103c02446c988921b22624cb990b09098603d826097372e6c2c24c0f825a0122097c12f0a01298e3418a629533220c535839e9307226c4c14407880e2a625bdc79b17612bee55d8afa96af24445258afc966f0dd459b4a9f917a2c8a536c4df139e24e2066c40b0aee03324c3c98716ad293609586b6931f04b435b41f988aa07e24c1c58515f1257e3fa86dd07762cca484c86b069518ae0f7862a8dbf25445cc86df182118ae1b883488a972cf4484862b131e152c45e48ab8ffa29443d1895e90172fb45fe8c13143e0d845bd88ab12d21e2c6068c0f12062f94405495596322e8245dc6e5144d21f65268c4c8ccb046c555466397162e722e2c6cf0cca21f4331443597161712200c43508010b7e60482df181521ce4638a8b1802240c60889831891003600880130019089e0c88226903f21cc45d476990e625522e7ca9f103d0d162e78768866b0d1419a48f391e62002043c0870fed18ce53688008b5318cc2d44b3f800a2cfa577c00f15dd20c61918001106104ce27381328a931be42a4494b92962002222c5d9088902be3fb8a31015d313e473883e98971ce46054c3d95222c9a2b6c4df0ad92bde54287aa914b3024605873b18161fbc2398739114929ee4b5858715762ce44bf8b4f12a22bdc53d4b3396661fd2270c4a109c214a25a6c35f06a12bf64b58b8915762e7457dca3f15f32fdc402880317ca24c461e49d592fe275254cc6830cc5234e4c18a988b23287c469402b8fee28cc2c880a307420184015839c8143) (ReplayFast.packedGroup 6 0x202c34f899711562c2a011c38f10da0e2c1c6838707060ce41a081250ff2194400c8801008200943ff8c2d089a1db4241813d0fea289c1418b73089e11441188bc30046329c0378aaa804700c411a88051562211406d819906420b5c021802b0046051c085809b007d02fe40086cf10061e6c3a9811f0c66124204dc287188500963ff8c2d089a1db4241813d0fea289c1418b130dc6113c22885d70d9e0ecc55589bb08d203940128185100a01ba012c23100ca01bc4028ab1108a24b45ea80bf01b60b5c016819b107e0094085809b0fbd039627b86e30dd20a0c0ad8b45046a2cdc0338185100a29e438184a10f7a1e5c29285890ac1026e014803e80df1c0c30487fc80830064400838f024a1fe41c6809b06620fdc1c58651071a1ffc00c880100820e3c04d840f00de04f43fa80fb06820ce45e180e502b60ec448084030ff9056e14186e5046d03961a08343073a2f0c03b88c881370e340208019100221b409287f906820cc419c834316e61ffc27b844d081e03ec072840f01f6026a072cb5b073a14040ad409b89ee113c226845116b60e741d98185155626ec402826904aa3072020c38f071a006440081250ff20cc42138040809725a42c8880d181a1e2a020c1250ff20e343ff80d3071a1ffc00c8801024a1fe4139833101360e3c1c5838d0ffe0064400813d0fea03ec1a08343008203d41ce80770095026e4c280d90ffa15d4120404182ee0e3c1c5838d0ffe0064400886d024a1fe407d827300de19441a0833106720e0c1c38b73073a0ebc02080e5027a1fd404d40e58ffa15d454a882909120b22020c7ff100204f43fa880302e22f54013880501f60e740bb82ff0082026e41787fc808300b43fa80b700ee200c32e86d713e2026c02081450ffa20a43d980d91056244c15a8275059901be1c7838b071a1ffc00c880110da04943fc813d0fea03ec328833106720394207806f16e610ac072840f071e0e3400c8801024a1fe41988426885709cc1ce83af0ffa2eb42ba8051152a1e7c401842f01b212244c281770326197c16486a10d362c6c5ea442787661ffc3fe83f709da15d45558489048108665138283043103961c780e507160064400865118590fde1d987ff0ffa13b42ba8a950f3e249c1cf840315b221fc12ac0d902d7200c0b5898481cb0e343ff8ac90032200404e83430682194443681250ff20e343ff844d16b603ec19c8b73073a1404227845101ca2d7453c880482b7242c072c3b302d6056c555880314021bfc48d40198ca204943fc838d07160e3c00c83af01ca095400c8343162109563fa8a570f31039600c8343071a1ffc21e8b110fe900665b981250ff20cc41c687ff10da006420789490f021dc43c1877512b61e1200cc651024a1fe41a08339071a1ffc1c5886d071e109c00c8c2d0d9e289c228844f0dca1abc27b886f0e062ddc5aa843d0fea113c224844d08a21dc43bc8703133e201440189f913ce2f5447383b513c200b4415883f015a019c0a68525085614ac21485ab15560fdc1f884a90ccd006632881250ff20e343ff838b071e0954328838b071e0e343ff886d06720cc41a081250ff2109c24580190f0611b43b887750f26039212ac7f5148e15543fe40e590060bb417a8bdf10921dcc4d1816d040e081415b80e5052a2c3a072c0e511ce095410c47938ffe1bfc37e8aab09f70f3c3fe448b81b20cc44368773024a1fe443244278ca204943fc838d0ffe0e2c1418b1f144e2004245838b071a1ffc09287f90ca20a0c5138b1f09f60e3c41d843d0fea0d0419887710dfe109c401877518262f3a245c01909161e4a609c80102da28a41024b1f871a1ffc1c58651071e0a0c41d8aab154f0ecc5ef486f803204943fc879310cb12543fe479390da0cc400c878581b21dca166c14705991e063fd886d0662006406c81250ff20e343ff840f148e013c3fe8bad0ee7200c176877317bd11b63ff8449107611b44df4775881e252441440198ca20e343ff838b071e00643fa86d510dd00661a180190a3a2c44379cbdf0ff515563ff843d14ae0ffc432451d871a1ffc3fb838f0716194422486eb10751216401817517a1090658f87fc803304943fc838d0ffe0e3c1d98019048209ce1c68784848326fc22789bb0ad2252200cc38f0716194400c8c2d071e0e343ff8651003202741d98aab0aaa155c242851d0f25034e5d687fc813b1e7c3fe401984e600640b6809c80331fec13987750766194409287f906820cc41c687ff07160e3c37982730eea0ecc09287f906820cc41c687ff087a1134224844f15561fd44dd8485151e1e04242865106720e343ff886d1452090414186e500322a9c0694781840a103c4a4818f0a1a24d2379c9bf10ea1b5c102840f1292158c4dd87810ad51586402872d0de615843ad88148f03103c3ba8cdc84e704943fc838d0ffe252409287f90f020ecc328834106620e343ff838b071e3084564879304e6113c55589bb090a14740c742738ffe249c2b184b5182609cc1024c218ff21e043ff87f5087a1e1460982050dae21d2120c7f714520a0c12088e71402086610c882a9827103c41447858ffe2b223c0c17702da1c4c3a988028ee705b41584651871a1ffc09287f90c9e19444dd87730f0a1e041c787fd152a15d4477818f17fb12245618bf18a1a250a5f6c7f700ee)) (q (ReplayFast.packedGroup 6 0x159a29ec1a50352131a153c61f0c3a0a9c2a1853c8f6f06c40d984c68f6710f43728a0e8f5723a461b8ac68e67200c2d687330d651cbe5b5874680d71cbc03544c78d0a30f415084c68f37288451a45cf920e289a277cb470b9e13bc54846b38d66200a3ccc1a5121500be01789bc8f2f2a0440145c79556171a3c9c6d112e91e160ee8ad48f0304a437646a19632161c35047798da21dce205845e8ed71f0c4c6423196d22df458c846116422d3c59a8a4b04611a865f28b2d08c22ce44b086a08ec30dc40f54181830226921efc3df09851d1e36a88088ca7194c3fc43a5874a185a395c40f12691c6e3728904883f162c20f46ed86e607aa254c39f0d2612a2374c5ad074d1ace38d888b0e2d1abe36088b10d7d132e24a84ca8d432d3c5ab403f807e2e4a34ec91114f51a463fc89bb0d131d4c24a89d681571fdc01680aa8d0717a42f388a88cdf1f9c400466786be14aa32fc7f90966066232ec64f120d194e1e288a88ca32834528898908e220744c387fd0f461eaa327cba70ff918de3a987108c671ff42ba80428c5328fc55b88d110e5189e0c881e318621b9430645ff849a2a4a2ecc80106be27ea02ec80100a601722e2c4951409165e32787ff1426182455543f7966a2cf41fb8b428b2330044c08ae48ac3223c25f455581f61fea2a5c38d071e1ffc22489be8a7f1fdc376818c80bf201418a829700bd14ae1b8876a8a3b241c539451586e21faa286c3bd13590ea60c88693075113e620c86830cfd13c626f8cae89df04a4263c7fd14a2264225ac4e709da1a02255c45d11d112a65b5802a89470dc40ee89f889231fdc030882489171f0c459873088d31ff43ce848d08d213ba236c89f0bfd11a628a8942861f0c3c18d881288b70a5c1c681b103661a14315445982da2fb2215c6cf18a9109e1af828b11a5059e0b383a6880f2f945c5897100de2bea200cb7101372e2c4b88abb12fe026c4a843f7967a152c3148b4087931064343867e8783245c5cc43a9896a26e21ccc909069d0d0e4be809312f508f60c3827f04790d0636e83c50ea6189a19cc50102790cce21e87d50dd2283a198c80706532b2c05887f8864b0794130425590021fd421e86d10aee102c12a869c86430e2c60b4319825604b40d743098bb222da179c3c50af6117a16bc8e90f1d0b3600c88b883ef0c0c184419f833e07da065c4f901950b263a387f8857329543fc42b7995a201a15aca6d0ff90a9e2cb853e85471f5c4ff42938dee26da015c6f700550a1e0d684f0831b06343fb427d98ce1ffa12fca9b100509762038800823f047c400425b86321d820f5c7e9069101f603e87fe817f07ac05f41f183e60a8a0f6c9db0ffd06f644087fe82ff18dc2004163837a2e4200dc01b002e253a0b0c3a102fe0b2a0a2c805114e075a017c02f100d01a60b08163126d018e3118324805f1fec4f681b30362097412d802f05e620ca01cc1450aee00e2017c8d90ff603d43eb81b3036206b43fd825704b6097c2f189a1075e018c464840f14761fdc4158a3d029e01a401a802f18ba216c329880111aa1ff440184ed0f3e07b41ba8c5f08a21acc0f887bb0cde201446e828f1266075a13ac5c5100109ce47b88630f1d08c65c48b3d046109561d487b6849b201c42382f68483200c37a879d0101066e0cd880084632f94118423788962962118cb7d133a12dc4c142198ffe26ec5e9420f82ee08120decb93049609320cdc1690409059e0b387fc81971ff43ce84ef091a2fc2063c3651285031606380cb018a24ca0ccc7f90912275a0c5c177154501c60ca8071058905f64008267009e08120b3c4051249022e0b489ee810b112437588ae80fb0f24449839880d715dc22c845b07821014206405d848a0822026c04f010900f60c28166803f00f402e880701d61fe4515803d0212041c07d80f502fa0a5c402829501ee1ffc07c84d7099e11041d3804d100e03ac3fc8a2b145a1ee401e8109020e03d407b80f9003e062c3fa88e71226022c03b83b31849013609e85cb054a09f4401804d0ffa12542ba82a700d60134194824510a901ae03583650666222446484ab09be01f44a185110a1a1caa035c34f10aa011c0358912831703dc3ff87d7087a2484564417d837a26aa01ec94f0c9a05f440380eb0ff2135c267894f0c9a0e9c0c5816f145628b43dc803d04de03ec0a385cb01ca1ff4027820f04160d9444384df13d905f640380eb0ff2135c26783a713da1fd440380eb0ff21ff40b8c405148d051e07a8806827b201c17f828f1355042e3fe84ed0ffa12542ba8b8681cb2ea41ce40bf809e303a056ca8309be0a4a04ecb8b12e22aec4bf893f1782238c50f809b982230045598a3f00df245c5ce4043898e1ff2020c3650f3a265201fc6890d222052015c5a7162d009647382d702f9006600c851c80470ae415b40198ff619440928a030dde1fb453287f906720e3454887ff07162e94436838f003220045b380b1165a04f43fa897d13ee11c440e8a6110a2010458c8c2d144e175c23084830eda2e34226844f050625844c98b7d162624445068a5d14ea128c5a3858716722d3c5258b8912e2008c012844f08a229e404e4025900a2fe418b817f017e240c4f38bd511ce00b410c80ad17222a1c5ce8b27147e2c844688c19166a25fc59e8b71170a2e6455b88c71802) (ReplayFast.packedGroup 6 0xbbc3ff436383e607d43794321900e0e4c00786f5052a20040ee837106a60d943fe87850ec2139c3fb825f0dd61c7440387250e4e1c8c39082ef0ff6263c19085e3063221e430683cd110631641b28575092a1d4c1b1879707ca17944974393987e1ffa190c80707262f7a12fcc570642200400787f70e3a201c37a87270e460a543fe87ad05de0fcc37a800f0fee1c9c39187fd05de201c14a825e87e70bdc3fd80fb15be265418982af0727202c0bb883c8643003c3fb871d100e1bd43938723052a07943fe82ef0d6e236412687f9100e0a5437a87230e4e003c3fb87fd03ca0bbc24a832100821c7424e87fb01f60c4c3cb817716b9097e0d981b107160a8427a400f801e315a11ec80716ba153a086c90710e1003e08687fb0dea201c00786f70df2201c555838f0ff61ff411dc4df079d08d6403800f801e14540fec1f517bd07c61de8552815300cc05441af8c4a273a0c2c047102104360c288830df21c8c2738727021a14943fd86f71556201c3fe80eb079e1fe42a8849518d906163fe872309ce1c9c08685290dee1be4555880709c62dcc40083af0ff6139c4038bdf03ba0dc41d787fb100e1c9439088b5030a175c3d781fd035e184c30b82830dca08ec092869b0ff207c44e741fd900e28bc2eb818503ba0dc437b86f915561c9445a8b5d158a05dc62c87af0ea612543c68797139e13f434d8a09046907c63a9849507860e8c262410d8ffa201c37b825f0dea201c2aa82a10ffa04ac096837309ce1bdc37c8aab0e3a1c943918721052a18f42e58185021a1fec1b2893b079d043608684c105ea268a086c0650aaa172c2eb87fb029e03841b9839306ba15542e587fb029e03841b98065021a07c40fe823c87270d4c084893b0706325455c810c84bf220c40d8753077a04942a9410d830a172c3fd825f048e325c0cb82830502183c08a810c84bf175c0ad82350726185c1d2864904f215ac33f880907e6179c2f2825f14fd043601a810c8e3b201c36dc3170ff51b663fe840b0f5a2cba364cc3311762742361ca6f1509190632088008d5f280c5db454d900216c43d6854d1295076e04681da8993320c642885115121322012c02510091a8e4138a5e8ccf209c53045bf904e29922ccc7ed14bd11c62388944803f007c3fb45958ea616fa121c85d04850a660098298801316642ca800911ee175c55144a180261282278c4f10ffd0ce619c880688d32264234425584aa1ff22eec5dd0ff90bf636c82fc81430bfc05041d990b60dfa017c1d9005d17d60ee86668be71ea43a743a983c60ea2233c375025a07d41a642938baa0a4a0e8c1d11432209a0e8c46718822a440e88c7b14c2254c5208b4688cf1fec4038acb140620742338cb51325176e2fa85f3115117162eb86cf120e1b222dfc495081a16c43d6871c8b2f176c015c6450055160e1c586da8aa71fe42ba85c48a9309e441c41db90a2076a264cb4712a5076e361895281e71fdc4c989f701e506060ed8180898b13143fc44a1822220f2246c80508db0dc460f430d861a0bda19ecabf13550c6e2c18c6e861f1b5421e86ae85fb187423a86a284db21dc3fc425191ee20543ad86168487236456042038ffa1fe42ba848f1272115426440ad8b1202b2006ca49001a201a025c80317ce2fac4f58a1f06c2012c5e0400d801a308a081c8e908da1eaa050c303060223fc2fb400d8ff603ec006404d82060282006c81b001a113c22887030ffa1824555801187661bca006c44f08a21c0c3fe882510021ef40088013017e013418d881b0b2e1fec22784510e0618243498aab100620944008061001a0cdc1a3804f08921f5c0ee8453091a2004030800d067a0cdc02781dd00320bf417c85bf121e05dc101820704da0944121830e891b16fc4188021040622ec1288b58861f20ac05c8a31061e055218dc451087a113c22487d70ffa13dc46181390f3a29142508549091a154c2ab8bbf111a2b8c29242db86360b6a412c44f104a1ff243ec7db15a121ce26784d70b5520962288824805f099c017486f8bc6069c36245c78fae171a1bec80103ba0df2321cb7d096d180e36a83c50c0514ae0f7852a87832da440087db0781161e2308b2d1632161c59c8b4f16f22df44af8b21166a2cf443e8c768b53200c3ce86f504820e9c44f8b3e80071bdc2d480030c850e961d2860c90db1ff42048bd690cb1fd41e28b828a5f137c2c5852e90b700645b1410983de0e2c1a941078212041c408454f8a9e201a1aac34d00320a5c1aa419b881e100c5fd819a909f20140c18bc48ac31b7450344c58ac21312423c79d07311a6e2d685d30d36091c400452d8b4e0e7a153c2a70a5a23da41fcbe517d62a2c3ec8a2282e31fd40b84757972e1d5a417c7f5087a2cca412c63b16f5204e05f82a4901b02c40a385cb1001020e3fb827901062c4a283c7fd0b02141a376c2970dd9164655985908d872fbc5a3465b97d2196a340c38b071e1b0a1a6c34f10da0d32189c2a10d010c361868313102518d614186eb16110a6618b8299030a0b2a14fc3650f3a0d42007c015001e0a7c31a480b900632ec1268a970f2d08de2e08c1a82c708dc0b1403f807e2e423f5c3950c4d01360ee839d0d0a01323f4c37113b91eee5288bee8f731fe40c9c7fb159505e60bc8bff032608d204bc0970145150e273838f109e))))) (q (q (q (ReplayFast.packedGroup 6 0x2f2c40282970ff60c5c4f381ef1002099c4fd80190a560ecc0b382670032201429587fb03de0ecc0ff8039076a05dc00c88050a56139c14b87fb062e279c1b8892d03de17541d981b304861a143fe87ff0aea1bcc0228047194232945d1858b037a1dbc3be877f082e0c34191890e807326f43fb8bdf0262011c3ff87fd0072248a0b3ca11063100463fa80110262011401b804717961ff43ff857702ee20044028297062e279c1b881ef0baa006418a836304d6093c0fd8aa3140e2eac11c861b0c96243c3b8830d02cd0d8e50a843d136a05342c58490862b0f1465d86d50bf1094e3fd81ef0766094c0be8bde84a70af440287fb07660b142ea80190a561fd418a82bd100a1fec1d980190a5607bc1298205063300dc5ef431581d61fe418a86d506310d3e2d285d507662f7c2b086dd09ce04c43ff87fd0aee1e7c20589e5085e16ac62c43238b6e0e9a18cc019100a1fec18b82970ff232ec3fa83c50bf61bcc09887ff0ffa03e4216817111d10c562c087fc861b2b2c3fc87fd091e15d429a89c0858f079c191800106ca0d7c41b8640858b309c3fd42c190ca21820dec7770ef606f215ec7fb072600343eb84f709f50aee43e83c0854f2014160886b05890a36403862f0619099636b82650d890a1e1b2884684eb169c16340e993ee323c58e8b47150a2a4453780e9140631e2126cc090e8a302a11ecc7d117908ce31d8ae70a2908063fe8bfc839b036424a880306be03c20c1c7f90ea6194a0afc3ed07e2149a0adcb6710022fe442b411f86ca1e741a7410f874e10344b1410191a22adc07fc8c7153a2a2a077c10f0742046413640ed8fee053c580407d8ffa29443d18c28802b1ff4007c7fb00fa1fec007801501de1bd414a8807062e0f841f383e9075e26c41c782ba80fb27143ff40158ff6005444180ef001e1bd437b829500fa201c37c86f7071a0e3c3ff8aab047501f64038bdf1596271408087f90ffe0e5c26f837103ea0d4c1b283bc802b220c07788070df21bdc14a87fb002a2aac1cb87ff071a040200ac0150026220c1d686f901da30c4077800f00ce201c39287210dee0a5408f87210e461c9400781cd01da03bc37c8c31100e03fc44187270dee22d414a86e50c4e1fac30b839b02020e341c787ff0d7a01f40f684df0cd2163428785790e520a9a08fc197050618341ca8101071a0e3c3ff823a820326ac56589c50606154c3ff40ff9882003c07f87ff100e137c3fd851f136903be40382f50ff603bc400800f100e1bd437c86f7052a0dc40ee876106a6139c1b280f70ffe04041f08363103504063fe84e70ffe2aac1de8bca81df003c40386f50df21bdc14a80ef035206940808371023e0bd4403411f90461ffc55587b90ffe1ff426f87fd0f5a1ffc31983bc8203201c07781a90ba2051c3fd40ff900e1be437b8aab072503be2f181cd001e201c36780ef06e2077407f850d103503be2f180ee81ff019c37a86f9052a220c48383e70d7e1b141c7815b04020d4a077c3cd11061b3c28687b881db057c080815f1002201c07f81a10d9e06ac2f1823d0a1a1fe4076815f100203fc2f1880703420734367850d0ff206442d8800f0df218c40c188010c621c14077811f0ffe19ac143418388560e5c237866b04ea1ff2076c18701d9040644183cc81ff057c4008233100e0c5414a824d0ff2060c14a8807062a08cc07f810105ee0c0c12687f906e2174418c41838ffe02c43fd415f82be1bd411982950ec1057e3fe815f0326003c033823d057a107444183ad100e1bdc14a87f903e212543a987ff0d0a06ac0c181e9051a0f9448543bd8ffe12542ba89bb0aca143c4a1415f8f721c1438384e7001e019c11e82bd083a220c1d688070df21bdc1f985e303560684342815f0ffa1ffc1de86cd0da61e9454a8575155626ec2fe87d50aca0fac26543f3801e019c11e82bd083a220c1198807062a1bdc14a824d18821ff40f887fe87d7148c24b8814861f1a4c187418786e2061c21b42338466220c37b8807071a1ffc0c981f10ff908ce00783eb0dee1be40e68807071a1ffc555838f00ce20ec141867d06e2061c11983cd8c7a1ff215ec37104fe061c11942bb86e2201c5ef824d03e60d8c3fc423d8fee31043ff88070ffa32d43fd41cd900e1bd411e81cd08b61ffa0e6c8070dee1ff43fd82bb047a201c0d887fb03990aee44180eb03e31fe43a981f0847b064c1e6800f00ce08f415d82bd083a106c0f784770fed08f63fc81ef100e1bd41c58295093a0bdc00783cd07c20fa41d7837102120d8c3fe8365055e1ffc24a83e504790f36403838b052a1b6c12683cc86331bd414a835310461ff41b282af06322bba1f2c1770f2d0f3662087ff0ffa1fe424a88830aea31b21b1c3530ffa0d9424a8b4a864316cc2bd8456863305dc66142ef86ca1e5a0b2c1650ff1097e1c68780801f201c12f800f071a1ffc3fd86f70df21fdc221838f0ffa03ac1e787f9088a231212fc00f0fee1c7440386f50e4e1c8c37c86f7052a110c190837106c6003c3fb83210dee1be412f84430dd6178c1778ae70d9e1b12177c5e30dea1c8c392800f0fee0c8437b86f908861bac40387270e42145427387fd1086220c62083cd0ffe183418c82ee86c7093417b87f906060d8c28a835309ce1ff41b282af108612544418797075a31040bb84a11066) (q (ReplayFast.packedGroup 6 0x2a0c0d786950ba50b866228b7d17f20ff41708ab717ca2e643c2899a883718ec3eb8a9502710fc64be87f50fee27dc4c9834b100207941338b69165a160c48b89bd163220640d883c10d0a29442c28a9111a2205c37d8a1687031b4c2f942a3988a20043218ab7118e0a8c40b434b94a2164a151c785107d09a61ce803713e1090664287bb09dd07ae4888cb312da2aec628411f8806142a087c80707020e8c56587f90aea328426140818102201a043c8830b290206040810f100a046c043863d01d61fe40f88896810f043c040880504d207743f384eb18b1020607587f90aea1d4c24a82c118da0204400810f100a07741ba81d9023e1e5c2d388c503d60a5404341eb86ea1d4c0f5810b0481021e08f841a8103200408788050fea03ac3fc85750ea6125427982c118da07740438295051e02043fb829f962203ec152408789be0a7c04381dd169a0d2c143c3650f2e1d5444686e8846b299c5948cbc84672dac1f840818a5e137c2c58080821f201c087828709be03ac3fc8575092a31b42eb8233144e182c11a82a30fae29dc2278a73137611a409c4287900e043c2eb880103ba0a1c2fa84df0a2a03ac3fc85750ea6125408587cb058231b43aa89c108360e9c4cf85390a6616b449587110e82218a1f1c5d704ea0f8c15640df8c12037a1f1c6ff0b8d0d562388a3515a50ab626f879d0fae2d22087cacb0ff212542ba8c6d0ea60b0440383e308ae16c43d68297062e137c1b881ef0c560d5431e899f0e2600441568755110e0e7c087846f158511d600a859488df038c478446592fa1fd44fb8a670ca1117e47485d288af0f8c403829715961fe42ba8753092a31b431585f5180e2082221c88717ae1d5432c83b687c720042fa8801100e0a5c31581e5050e137c56587f9088615d424a80d30efa1bf437f8c6d073e0f8c1e744438ff215d43a984950582106a21bcaab079d10be40381e504c210ae65a87f684c306b4130441b8e2a12c421844178b4a16ca200c5490fed0fb621e83ec87e72edc47243f187f60e7a1f6c4df00f20fae4da880687d33284075834e8103200c04087330ed6047a1f3c7c10a81025e2bb809687cb1914149406b8f9e1f5436a843d00d50f862bb8b95012f26ec04b43cd95ce305a1dec49f0a610eee04988bc83eb0a3c09e8339034a06a40fa8832875b03ec409439b89da1f5c4614101947e040203cc4df00f10466225811909b50bce28982f2872f2bac5de853d1631083e3598365041d050622981410ac500fe01f8a5887271ca440a438982ea0d7c24c4323900209bc027832085e70a2c6268504807f133401f412f900e04f409787e685830e8c1c084be84ab0dc414583528473220c2d3871682cf1b740b3409b92fe0952049ca51165101e62eb8078811f20045b48400810f23bc5d840798b1630644038079100207745b48acb14061bbc3fc843d143205342bb8035132631ac33383230fb21f543e785590aba1f5c5488c450daa0f14047834f10062f9c147835f0e62305c3f3878515121324277880517ee16241b18b19190e244407d80f51092061459684610712026c3fb87f904f2021c04989a1197608e204dc2f3174a026a0c2c7f704fe0a44030818481372da45758bb3013508e621682c08137200448b896d06be07745b4809b15762dc44ea8b3d15662cd451f8b21173a131c5c4816d16fa087c11c42f3960a1fbc202847505e50e2615c83a3140e0c0c136817716610d8e09e81b906410d3e1c487f8864710f44d8421d8f3a284c5d8409381262c2410e85b48407084c10e881080f31b442058acb0ff210f403c846505e501e63fb843d0da20c8c56587f9029a15dc01a89c3078a0b14051807b00f21f643e78559069e10f43fc89c30fee05341e282c5014601ec403807506661b4420582f3094a15dc07a833904050d3e1c4880280f315dc20583c500f210f41a7836304f90e2624a818284071fe43ef8203097a11d42d5436389661a3a1a7c57707360eec03c827c866f2b9c36281ee858b1b4421e8577058a20ba191c3890702059a04bc4951599024e0498096817b0dc414b8352812b20040ba835f119501e636a843d029a00d4476845f08ca1fdc05e80790145023e36a843d029a00d420788ed08be023c04a84650145056e631815a864320040ba835f04090c66114800506ee16a218acc4500190c363fe84df0a7624e2166cc270bae1af2163c5d504e9078e0f181e706410b1605e8778857711cc3f984791609095650d89e882b72fe4644815b1712245c12a426b971209564b68b9d157628fc2c8425397ca093e3ed82bb173e1614121c89b0b2108e64658a8f040e1fd420786e10aee24320ffcb1911f62e84646840083f7197412a41bd9512294c5f741678aee1dca098c35f1329037e1cf8b6b0b8229aa03fc637100501660ee828f059a1f8a01cc7f7029a02a2008c011058e1fd41af88010ffa0cdc1b282bd100a0a5c1b887fb125a07bc1d98acb0ff200e40c485b71562037c272888717be01fc02c80f717aa1ffc1da830d074d00e6008835f058a1fec40085a50c761754487878301ee0d7c40083650ffe0c3456587f9110e23a43678aa280230af440282970ff60c5c4f38371125a0b1400c852b00220d3c3fa8aa70262011402387ff10963292008c019057a201429584e70ff60b1412980110ff6) (ReplayFast.packedGroup 6 0x2b2c3fc84950aea002c040812b0252201c273829701f22c942aa805d15961eb4040800b025a201c5ef855501c21fe424a884d15ea0a6400a873713b1017640085cb0082144c4a1402b9832201c62287310d41002e04080350056017456587f90aea12543a98c6d05820f441e981590116286440387f9016220042ba849518da1d4c50184e701ce002c40387d7055a1bfc37e84368017017c00a84f301be1f045b5844f083a0fec48a83a70f0a002a02fc7f50ff215d440380b1100210bc5d2829715da280c3fb899308ca25f423880f3163a321454484ef16322c8459d8b691966320c428881f190e24443d18a6713ee3064273805f17f231145b48801163206ac3428a51152231f445e895516e22e2c0378971147e23441fe8ab70782172463a808f03fd017e0a389c513562f6c0a685cb0fee09fc02f8785017a2c2413b835d008a07dc09981350615039e3fa8807016220042178ba51632264c4be847101e62c746428a8909de2da43fb84651966320c428881f190e24445be891712d62e245ce8a3f11a2201c058810a8117201453387a31406201c3fc80b112fa11c44c987f501e62c746428a8919062144277881f1632321c5b489110fee11945908cb30aea125463684f3196e022c400875309ce03d407d8bdb0b96053413f818516120a1c022822f054a0d4a045cc4510021fd43fb89f713263064403897d16fa077448b8b8904c225b45ce8ba5147e23441518af912aa2274576808a811f1e145f2408b8d0a2a44528823c80bb201c015897d08e2264c3fa80f3163a32145448c8310a20204277881f0f46299c3fb89f71832139c0e581a101f6043c1988acb028e04f40cf880116d21fe450185cb17ca2e94528826f0aea125463c8c8118fa2bdc4ab8911138a2a4445e8a191646327c097805d15961fe42ba87f50662200413787f7100e03ec0a385cb034202042738035052e022c4338bdb17be01dc0e08305037e053402280370b9a027c1058b09040a039c05d82dd050a0a3202ec80517ee24c41cd8c45011e2cf42c7801b143a1d4c143805d024d04be5f287f918322df415a8917100a25ac55d8b89173a28fc57c8c45062a0872093c37d02de253a015c08109ce1fd45e58575092a049c372812f10021d4c2eb813f100a13cc2e187c100562aac5658c6d05822dac1cf81dd1452107464b8a09122a091c20784af041216d4177413f825e2da45968081132625f43fa847101e62c746428a8909de036c58c8aeb08c22ecc6418851103e321c5e38bcb0ea6200409384950aea1e8c53387f71832201c2738acb140631b416083d107a611940ac8b21166a2cf45b88b8b12e204fc2eb88070fae0ab413a86ff086d04fe1658ba50fea099c0f28c450fee27dc4c9897d0f0a26f405e8be508b629441b28287152231f44468bf9027d0b2e5b48b2d132625f43fa847101e62c746428a8909de2c6457584611766320c428881f190e2f1c3fb846516422cd459e8b71171625c4400806f147e0b8209fc8bd09a6206412740db825e049c5e584950aea02044038acb027e1fd40978801100e03ec0938bcb0aea02042738035028e2f6c2e5814d062e0a5c400826f0fee0dc41ca8045008e00dc584891313e608ac10a8281016a301442a80db06ba0b64165439581f628bc4b3413f900a0e6c3e085c309e61fd4400826f09ce077409f87530bae31b401582c1050e2aac1cf841d1412325c207824710a904fe40081dd0e62087c04a412f824e2f2c2ba808109ce1eb4318812f0fea1fdc40381270b061db2097c7530bae1b3c2d883d914c61d541db4127979612542ba8b2d12fa11c44c987f501e62c746428a891906214404084ef103e1e8c53387f71832201c5be8acb140604fc4008b69122e0774093813f1002077448b8b6914ce1fd43fb89f7132625f423880f3163a2b2c5018c7914de2df45e58b2d190a2a246418851010213bc40f87a31832201c2c18ba5056a201452882bd18fa311457b846112ae2ef45e38bb312d62e245ce8a3f11a20a8c57c8b3d025e2cd45488a9e824f2c643a9846118da321c57582c1178e2ecc1e88a1912d62e241e98465173a05645908b35167a12dc5b8858511a2049c5be8801122e2cb44c9897d0fea11c40798b1d190a2a242778b1915d6320c428881f190e11845e3896b16d22ecc5c48b9d0fee11945908b35167a12dc2c282e191a2042a093c80509e632dc62282a304622e941af807b04f2099c4de8aa1162606cc4a783f082171d4c40081dd092a15d460c880709ce0b8440384e70fae034c0858055024d0b8662280bd0f0a0d945f28287111a2acc5fc87a6856b12542ba87f7100e020427387f5006a051c2518a2f19422f6c03b814d13e6028c05a88e701b603bc20a413f979612542ba808109ce0e543fa87f715962f2c403808109ce160c15a88070fee1fd42c18ba50f5a27dc4c9897d08e203cc58e8acb140631e45be8bcb092a15d45968c851512320c428808109de207c3d18a671832139c09f8bdb15222eec4ab8bbd14a2279431989390eaa31f4288862d117a106c5e38b2318c62cd46458b8912e21d7c51f88d10ea60b04269889508ea0b8215ac80502360ad21cac5d70d9e16c45f08aa2856b13cc55587ad092a15d44f2857f0c6624e4618839f0a720e541e58a05056a10343a587510b5e16ec43188af0faa))) (q (q (ReplayFast.packedGroup 6 0x320c4a68b8d18d632145448b47190e2cb45758bc70d9e27dc5fb8c4516fa245c5a6844712d61edc5288b2118c6336c080897d193622f440c8b030b0a234407f8a170de2006c26b8b15010e2db2080c4dd09be20142ba83ed081610f45748573078a16343ef84bd0b3a09ca049ca9116321e8c5338acb14061bbc641894d171a264c6358c8515122d1c643822716d224445be8801122e25ac403838b174a024c5f28abb17ee2014401893112fe311460c89e90f11024e5488b190f46299c5658a030dde320c4a68b8d132631ac6428a89168e321c1138b6912222df4400891712d607741c78807071632445e58ba507060e1c5fb8805188a00041af8aa11832062c08080011796201c1c383830716089c400835f03ba2a8458c8acb1406062c402838f18322a443d18a670dde320c4a68b8d132631ac6428a89168e321c5b4891116fa245c4b58c91174a1fdc5fb8c4504fe08bc5dd8b2119662e245ce8a3f11a203fc55b84b712aa2a443d188bd1922024a080cb2b123e2cb45908aeb18c612dc66d81008317175c40081dd1456006c50e8b07129e04541be861b00a62d440c5422f900207741af8aa10fee27dc4c98b2b1972006c50e894f0bb20d0c589422797960e3c26f880707162a545d28a9116321e8c5338acb14061bbc641894d171a264c6358c8515122d1c64380010fee27dc5fb8805188a02c42758263165a2f9c23085d715d630645e381af12fa31e45dd8cd90b0e2aec6048c0b0e7a0ba45838bcb100a137c1c7880707162a540588c1916322a445658a030dde264c6358c8515122d1c5968aeb0bae098c5f384dd192228645d287a314ce320c4a68b8d190e00043fb89f717ee31145be8b2b123e2c842c38c631812302c6258cdb0e7628fc07f8ab7160620644c5897d07da10f4199857304e506be21e8227045e21c208fc4df0aea12543a987ad09e6046c527850d19320e7c0d7811e84ef25f41f683c502ce11cc13942759642318a135c58b0a95098e279811b0a39091e46c88688487077407d83ad060e069441941558502055211ec7cf070108e61c7838b0bae0212104c1dd0e61080e59181e283f7294418d41e388c2318c5be8bc71912336c5c48a3f12de090a0c1c2a103b1040e2c688f6812f201455d8185171d01ae1bc82da80cf31144008b69122e247c0e04001900e337c26f8001100e08f43ec880517961fd42bb8067028e03ec07580fd0ba202f41b2806b10021e140e68183100501ae3fa85770da2102c0f18829039a07ea033c7f517c6291c0b886d5078a175c40083ff03ba1e1405e880306ca040c283845507c10006548820314322f2c11e80670fea0fb452387f507fe1014401843d14fa1d4c1d4806b1106000427484b30e66121c1ed8096818717740f188c480d7200c24a87f5087a1d4c1d4806b04720e7a052c39f13760292055c3a905260e7a033c97b08e2288404582470fea0e3c1f681dd00ce13cc10486d9148e103c1b1406792f611c4642838f0fae201c0ee8c1715122d1c264878517ee245c62287cf0faa2cb43fa843d16fa2f9c13587d7071e1e145fb880703ba1cc41b787c3051e151c26f8c17169a245c2eb87f5087a0fb460c8c450f9e1f545968b7d0d62309c3c78b190c42187430d8be3148e05c453e8461190e2bac45283a716d2103c1ff8bc71766112c48a854112d62e240338463029a12940ad87f708462cf413c8425166a02ac2098b21142a11f43db826301860cf2135cba5148e103c205840516d230643fa8a7d08c20d8c15d896116321a72123cbe31001043655a8c270966043211ec8070fea10f426f8920845f18e410c4225942e265c1dd88188407080c40188070fea08762bb83e884131fd421e8a470daa0ea41ff852d12e5080e10487d7040508265e588070162200444e81dd0fea10f426f8203071e1f9c01ccbdf136a32d40228047007102a605487f68407137c40387f5087a0f3a0fbc2af05520d4a0f0c8cd1935076e4d4847b134d072e5be899d11361724581858501fe11840f041c192ae3334488826a81372f944018b810135067e45784510b9d00c614186350062065a0c2cbf716fa2dc44ce8b85147e2acc40b89d5156e30246058b990e7e0bac521415b96fa2dc44ce86de827f2df45c4896f15762d9c47e8800826b1fdc3e8802d040504ce2ba822906ee199204dc43f013504be0a689f282532c8c0ad412796462d4a087c2611001042e5f28b7d122e2bf2043c7ad0aea1254319888d010d022e5ec89468017002c040ccb5100d01763d18a67165629bc57b809280171fd40058b0d0102002c094899312fa1fd423880f3163a32145288bef09de2a440ed8a5b0fee27dc01a8b2d1596280c6408c9d12ae0174402808b10022da4488810b0736043c02e80350fea0204005897d08e2264c0798b1d190a04a45488a5103b62fbc2778acb0116042c40087f9092a04ac09687f7100e139c07d8501075a09bc15085cb134a01040b487750436082a087cb1908c22c846598b35167a2dc46228c19100e10045798225174a305c203410b96d2200440287f9109a1fdc4038b7d08022bcc0ee8917174a039c15e802a81cf20040ee8495025604b427380fb0a020eb413782a1134a01040b482110eea082a045c05d100a020400584e702522b2c3fc84950aea18cc49c811b00bf26ec2898b2480bb) (ReplayFast.packedGroup 6 0x22e1918bde805700ac040407d9796201c1ba82091002111414785750bae112436786eb066e137c626807d0faa1f3c045880706ea082440086cf051e15d412386b5135623cc181830117e603e4164408b8906173c244864f127219542a28aa280fb11242228c3b09661712015c08b00fa0dd458c8805179600045488b7d0fee264c5868c7f190600ac4c98c7f09be03cc5be880700fa0dd4045820916ce00045868461165a2a4458c899318fe320c528859910a22e344b0891117de2d1c5758bb3171225bc52d88010d9e175c4028bcb188a089c5f38101110a30640578ba5157606146318b210002201c14783750412200436785d70fee01940a78bcb0aea2a440998a1902260cdc31a8a690211044e4c98c4d13ca21cc4e4891f176e277c501897d081612ea080cbcb100a022c03e8001100e0dd410488010d9e2c342eb822717ce2df45b38461165a2a4458c899318fe320c528859910a22e344b0891117de2d1c5758bb3171225bc52d8c45183202bc5d28abb030a318c59086cf0bae29443fb89f713262a443d18101143225f44ef8ae0805713ac4008b69122e07740178a51174a16644288b8d0056067a084c0f50ba102be14787f700ca053c1ba81ef048e042413c854713560d6c03582f9015d022e5e588070126044c2308b2d100e0e2c5d28b1917ee20145e58c4515222df44c98c7f1906072c0458801122e2df45b4811308c22cb45488b19132631fc641880700fa29442cc8851171a2584488896b179620141c7838b03b230640008387023e2e945fb8c451432288458e8a5b04822bac5d98b89173a28fc46880ff156e12dc6318b21123e2edc47c41cb90062f94275893110022da460c891714a216644288b8d12c224444b58abb12fe27a46088c01156628fc5ce8b8917662bac0cfcb4717de03ce58e8ad28117137c4c98c7f00022f2c1c788070716044c2eb8a95035e25f4079808b190a118459689d312c2201460c807d0fee27dc5d28b1917ee3114548826314322f9c4ef8cb914822d1c5758bc702b62d9c5d9813f18c62c8464e891f14a233520adcbcb071e201c1c58a9500ca053c2eb8575000207640cf8065029e175c2ba88070a26147c49c88350912056a0cfc543031e113c259815b873e067c1d9863514d2060a089c80700fa2f2c0008b0d0127137c135407d81022a4458c87a314ce2b2c50186ef190625345c68c4516fa264c6358c8515122d1c643809300fa20045b48917122225ac089815b0226264c5658a030002024c3fb807d10022a4458c87a314ce1bbc641894d171a31ac6428a89168e321c5b4891103ba31144038261174a3064085878682b72cb45758c1904621b2a089c9931596280c5e58001012601f44008a19176e2a4458c87a314ce1bbc641894d171a31ac6428a89168e321c5b4891116fa245c4b58c45100e08241b7815b00fa20040ee800106be2a84403809304120dbc4c98acb14062f2c3fb8a19176e2a4458c87a314ce1bbc641894d171a31ac6428a89168e321c5b4891116fa245c4b5827f04c208bc5d28bbb164232cc5c48b9d147e234460c82a312aa294445e81131651056e596846115d62ecc5c48b9d023e2cac48f8b2118c612dc2c288d11832089440b411f900207741af8aa10227006c50e818b04e2176203ec8071796201427580b10fee024c3678a9116321e8c5338acb14061bbc641894d171a264c6358c85000227dc5fb8c450bae28640ad87d50f9e221460c811f17ce01f44038bcb100a02c40ad87cf09d6024c2eb87f70d9e1f5408f8be71832264c5658a0314322edc2308a9116321e8c53386ef190625345c68c6b190a2a245a38c87165a2bac5e3800113ee137c5fb8575188a2df43588a5114b62eec5908cd918c6336c44d81cb13aa2acc2c28b03103222f45948c9b145628b4089887312fa136434b840905fa12f203ecba503f6006c26b88e100f907ee5db8805100e02c42eb846116321e8c53386ef190625345c68c6b190a2a245a38c87165a2bac5e38bf7188a2df45958bbb0fe22c8466c8c091816312c6318abb0e76336c51f8817156e2c0c40c827703f5089e3a98a4f0a1a021a0e5c7f704f201ec5898c0918162c5416a82e905d627cc29b8cd3029a328a0adcbcb1432201427588070162024c2eb846115222c643d18a671596280c3778c83129a2e344c98c6b190a2a245a38c87165a2bac5e380010fee27dc26f8bf7188a2df454a8c1904e62f2c40284df100e02c454a8c1913262b2c5018a19176e13ac04985d708c22a4458c87a314ce1bbc641894d171a31ac6428a89168e321c5968aeb178e1fdc367800113ee2fdc6228b7d00f609e4589822716ce2ecc5c4896f14a204040e58a5b12fa006c50e84d71776326c5528b15010e2c841fb8be702b5072e5e5880701622c64548880513262b2c5018a19176e31ac595891f1642318c5be84610f46299c3778c83129a2e346428a89168e321c5968aeb178e089c5b38bb3171225bc3fb800109be2a5460c85d70d9e27dc5fb8c4514a204044be81cb17ce1d4c527808684e72e9413181af17ce25f463c8bbb0fe22c8466c8c091816318c55d873d05d2336c5838a3f03f603fc40c8c52844f1fdc13c800100f62c4c0f78bcb100a137c40380b1152a30644c98acb140628645db84eb01260a3c2eb846115222c643d18a670dde)) (q (ReplayFast.packedGroup 6 0xd4c26f8a030b3206940bc816901ce0d741ac8775128631ac4d5820b00d62d545f78a5b05f6045411f894f168e28c409d815d00ce19c404888ac80bf24e4021805e803f201c01580010fee160c5d2899318fe2014010880312622f940e88bf7188a2a445be8a1914422c746428a89168e03744008b69122e03cc06e880103ba2da4548899318fe201c01580010fee160c5e58a1914422c746428a89168e137c3d18a67174a036401081d10aea311418e81a1006609fc00f87f702020cec14f41018fee09fc01981a119420604592814d1612018415b401f96aa294452d8c1915962eec5018957176e24440858c9f164622f4594801f02f6253a079cc1903821b2a06ecbcb100a008427540d99796201c04987f701b201940a78375000200ac40380fb071e2f2c0108803092a20142ba84df09e6025c54a880103ba02fc06d83b315560e7c2b38513128624d41b2819a81b70a841ce834d01ba0d9409b853b128503664c98c7f100e0e2c5d2838f100a0084401893117962f9400081d117ee15d46228a9116fa299c3d1809710022da450c891714422c746428a89168e294452d8bbb12ae24444b58abb12fe30644f48c1118022acc51f8b9d1712327c59180cd917a03fc1f4897c815f201c07d8bcb08ce2f3426f8575076605ac06c89390a32144c41a8766812f125426f8a950aea1eb408d84f3155608646634021900e03ec04b8021051e02bc0158807012e008409581f4815f03d434c4097900e32d4010802b100e0a3c00081011522264c63f8bcb100e00ac00087f70b0628645108b1d190a2a245a385d7174a118426f87a314ce008417f828f03a220142ba8c4516fa0ca43678b2d12c202bc5b3891101e61f543e78885183204f40db8a510266296c5dd8ccd171225bc06d8be7027e2df4230800100560744403828f00420ca45968961015e2d9c4888a91132631fc5e587f70b0628645108b1d190a2a245a380fb01e604f45288a5b177633345c4896f177a04cc0db8c19110a1f3c3ea8ba509be1e8c53382ff17ee20146228be7066a025c59a8b23117a03fc4be83c502ce217c06683f506560aec5e881d4819b201c01580010fee160c07988851796299c50c802114a22a443d1899318fe288458e8a5b17760a3c1948b2d16fa32145448b47015e2d9c6668b89174a07442308961122225bc6228c1917ce025c59a8b23117a03fc4be83ed07520d4c1b280cd17960084000802b100e1fdc2c1813d034a0a3c1a9836515221e8c4c98c7f1432288458e8a5114b62eec1948b2d16fa32145448b47015e2d9c6668b89174a07442308961122225bc6228c1917ce025c59a8b23117a27dc24485cf120e0a0c07a833900ee0ebc0308b13073e25042d2894f10f625f411a413f812e0d4459a83651646279445e88e901fe25f41f6840b078a059c42f878f0566129c29c86e30d5a218c1a2874d0eb61ce4268410190020774137817504120c8c04a82170f322f7a06dc5750db22ed406d84f30752241c05540ff8fee27dc4c989df193503ce2308001005607444038329165a25840578b6712222a444c98c7f17961fdc2c18a1914422c746428a89168e175c5d289f709be1e8c5338bf7100a311454a8263035e2f9c4be8c19020102be403828f0056008419480010bae137c4028bcb0aea08240e68b4d01e622145f080af068221fc5da80db09e6195c05540f3900e0a3c0108b4d08c2000401581d106522cb44b08a91132631fc5e587f70b0628645108b1d190a2a245a385d7174a137c5338805152a098c0d78be712fa306409e89df072e14f407940af86be05d413781dd0fee0bfc1478485135e034419c804f185615c405b802d04262eba010c807071e00840578449047220040ec84e7079d02be26f8bcb071e201c1c58a95015e2004010800100561fdc07d806506ea201413180ff071e0e2c54a8575065e0a841d9816b0a3a036425981139272144c27840ff821201261c7838b152a053c2ba834d06ca012449c830d1052144c09b840f0806063c06e8c0f059e26ea024c6cf091203d4483851d076616941ce804916e902be0108807051e000401587f701f62f2c17f857503ba09bc0ba81cd06be07640c1879909ce02bc40381d909ce056c3fb40af841a0e241908211081e1dd45798935005a1b2438687090a2e146c3964021900e0e2c5d2838f005600040e88bf7100a2f2c6228a9114ce1e8c26f8093152a28643fb899313ee31fc5108b1d190a2a245a38461183202bc5968961022600ac230800103a2201c5e58575100a137c1c5838f015e2cb44b08c190bae2a44049899318fe28645108b1d190a2a245a387f713ee1e8c5d28bf7188a2df448b81dd04de05d40e6835f004200ac000846103a2201c5e5880509be0e2c1c78a95015e2cb44b08c191522024c4c98c7f1432288458e8c8515122d1c3fb89f714ce2e94086826312fa2f9c4ef8cb917762ef4079402196d20e241908021122229442078775129e25ac52d8935177614dc3d78ccd05aa2e240e08b9d17ce28fc3a9870f11a203fc55b84b7024e22f411a860312f9044e4008b67021a098c488897d17ce04064ef8cb91776333409f812703a503ce5e5802b100e073400089f709be1e8c5fb88050aea31145488a51061a24e464d80730a6e22f416a8202815f0a3c05881a110022d7c5ef81dd0645) (ReplayFast.packedGroup 6 0x31140008b7d0fee264c4fb84a300e631fc2eb8c93129e28644be8355046a277c12088bd00ba321c591895512222cec25b8cdb12d6161444d8ab300b2201c4008261174a306415140599032265c50b806a8043007c0138807017a0d9426f8bcb0aea04cc4f28059100e32d4010405990061d4c67340219796201c00f831706e20a5c0138133017a0d942ba84df13ca02c4367805900422f9c5be8b2d15222c643d18a6714a202344a68b8d0c5a25843c28b671222264c63f859915122d1c5758bb3171225bc62285d717e61f543e78a1910e61d3460c8a2115962f6c58e8a030b12296c5db859f17762ca45ce8b21117a226c63188191606161411289e28043007c0138bcb100e294409980bd06ca15d426f89e517ce2df45e5880701622cb45488b190f46299c046894d171a18b44b0801f004e1e145b38911132631fc2cc8a89168e2bac5d98b8912de28645108b1d14b62eec5908c6319b6226c26e87f70d9e00044fb84df0aea31142eb8bf310e61d3456580fd17b63054501856f0b1a25f43e486f10b3e2c0c50b8585004101660fb875305ee178c4e44027900e009c015c1f303f9009e54888071796024c4c98c7f071e28645108b1d190a2a245a380010fee10cc1c58ba50f46299c00f8c4516fa00ac07d802710062f9402c880116d2245c5178a5114b62eec4ab891112d6019c6668b89173a02440138be5100e0e2c5d280591002245c5be8a911796024c4c98c7f071e28645108b1d190a2a245a3802b14a2296c5dd8b69003e1fdc07d8a2f00ce33345c48b9d147e2acc596843312ae24444b58abb0f46299c6228c19107e2adc25b8127117a200c00784a314321d4c3998b07024a025a048c09117f2200448b8b7d16d22e9426f843d0ae630640e08743049a08f44318a0e812325f407f88bd1646318c25b8090812f1abc5944067830e2f3202cc02710062a444038bcb0126264c63f838f1432288458e8c8515122d1c26f838b08662e943d18a67003e15d462280010162025c5968bf900b22d9c52885dd026621b452d897d0c5a2eec07f8961199a22f44888b2318c6306404c40599796201c0588b2d004e200c1c5838f012e12545f2800101261fdc548899318fe28645108b1d190a2a245a384df08662e943d18a670aea31145be8a510bba04cc436830d14b625f43168073177603fc4b082df177a22f460c8bc70251009e00088070056007c02c88070002007c5e580930fee00ac5288a91132631fc1c78a1914422c746428a89168e27dc26f838b152a10cc5d287a314ce0a5c18b8c4516fa02c4086897d13be32e45dd8957004e2d9c4888ccd171225bc033809713ce04cc07f8a43117a2e745918c6316e22e145cc8091983218a2033cb7d1522201c5e58093132631fc1c78a1914422c746428a89168e10cc00087f713ee00ac26f838b152a04344be89df19722eec4ab802716ce24440588ccd171225bc5968bbd174a1e8c5338c4517ce2aec52880ff117a2c8c6318cdb16e228fc5c28a19152211840108ab716062e641258249129e049450187c880b320041918a2f17bd00f6280803c804f201c00f8bcb01261fdc26f838f07162a5408682ff000203ec14b83710aea28bc13784a302ea07341af8059061a01cc01387ad012e2f5c3ba8bd50cb2195c033402785620b44068802704d1019e4f08874805700ac066880707162e940158be5071e2f2c2198a910126264c63f8a1914422c746428a89168e2c64643806716d224445be8801122e25ac55d801f0fee128c4018753000227dc5338371188a214c019827f048a253c2eb80f5144a24743118c9312fa277c65c8bbb164232cc5c48b9d147e2acc0758a031316255404840cd94a22f94403838b174a019c400891716fa2da42308a911796024c4c98c7f071e28645108b1d190a2a245a38b19165a2bac5d98b89173a28fc5598433190e24444b58abb188a296c5dd8b2118c6024625b8ab700d7306441f40679796200c3a9849517ca0e3c2198a91100e024c4c98c7f1432288458e8c8515122d1c58c8c8700021fdc4fb838b174a15d462280b109d61b3c3d685b1165a2fe423585f70bae2bac4be83c3000e277c65c88db1776102459084d31832078a015cbcb003e201c033806b1002024c3fb802b14a22f2c2ba838f100e0e2c60c8801122e2df45b484611522024c4c98c7f1432288458e8c8515122d1c58c8b2d15d62ecc5c48b9d0866321c488896b174a28fc46887a314ce31140008a5b17762c8463184b7156e231c1e3869f132e2064066406b8ea6125426f85750bae2f8464c4067803e0e3c5e584331522201c049899318fe28645108b1d190a2a245a38b19190e1fdc1c58ba5188a2df45f3806717ce0e3c5e584331522201c049899318fe28645108b1d190a2a245a38b19190e00043fb89f709be0e2c54a8ba50f46299c6228b7d01622cb42eb846115d606bc5e3897d13be32e45dd8b2119b2318c55d8cdb147e008455b8b03103222f452880fe80cf20045b48917122225ac55d802b165a11845758bb317122e7451f8021156e12dc6318b210d9500ae0c3889d17bd00865598beb183224f200fc08101b22014010880312622f2c24a8be5000200ac0e88bf70aea2a444038b7d0fee264c2c180fb18fe2e9400f8375161a053c60c80dd1002077413783ad0486010452888330692)))) (q (q (ReplayFast.packedGroup 6 0x330422488cf00bf191410c40598fee11240c64051877e0f7a024c43d0f661db43a387d9079a2002021ca670f461b0a01ec1e50261009e400816d13460844465401f86060c044eb40198b66270a007c805162611b2003c9c906ca221a000c9c5100e009c14b8bcb0032125402487f70aea001c403801f15ea003c276800101ea03ec5ef85d100a2303a00cc807004e0c5c00c800706f601243fb8153003e038406a8ad7001e13b45e585750fae0524000880313ce0c4447380c9000201243fb801f000e009c0708807062e0dec06a880313ce239c01e800f01ad00f60038001007a2004021802f0fee01265e58807001e0bc2021c807004e0a5c403800f070a00040038027062e0dec0a88bcb003e022201ecbcb000e201c00f802706f6003c3cf82c3001e2f2c01e8495003e001c4038027053900f600f8007004e201c1bd8aaf001e00040ab402b87da002a010c0430286021a003c00f179615d4491800f09da2f2c2ba87d700421e7424a80070ea62a5440383cf089e27d467180cb0ad1001e0078bcb00021fdc00388010fae13b454a8021199212543ce8575004e201c1b883cf08a6181403987908043000400388010032201c0138803004203ec51782ff100620043ac85f503ba0c8c068839c8043009c1b880210002001c5e587f7100200644038027062e0554401801f023e2fe448b8b7d16d2003c3eb84331522264c63f8a1914422c746428a89168e2c64643891112d6240c5f3828304fe09e4482836b174a25f45c48abb13be2e744bf805d147e2c845598c63180212dc6088ab717d62ab446b8361108225a460c878a8043201c013831710060a2400f89e7001e00043fb800710021f5c5e5857509da1fa41e78bdb08a604ba00fc807001e1f5c2768020800f2f2c2ba800f1246003c3eb8007001e068a003cbcb100e00043fb800f004e006400384ed0c760a5c40189b305fe0dc42ba831705ee051c1e78bdb034a01dc006814d183e289c14186eb1465001e5e58027001e13b43e68007152a18ec2eb8a27185a113c1b88421100600045e5800f157a001e5e5802b0ea61254007879f0aea1b3c2eb801f0a1a293c4108007133e100c46d402b9006007e01388070fee09e4000807b16262f2c007857509da0dc436785d7003e307c0a680f90ad10066403800f0031009e00787d7001e13b44028807004300341e7401f89da1ef43cf8cab0e0215d4006863b137e2a3461c87030806271c1fc8b650a1e12e44e4400f900e32d400f800f100207744038bcb0aea00ac3fb838f007a201c010800f1002077400f8027084d00f64018bcb092a00840078801000202fc032814f03ba201c00f83710aea137c2aa80db07662bd4018c4f3086d00ae26f8785017a200c1b28495128600844038bcb0aea144c5ed40278aaa0a8417a8ac4801f007c01088071796009c01e80490056201c01888030f5a125414b83170aea29344c784b50a0203ac49c888d01f212741d5865b001e319201ec0271796201c010801f052e0dc42ba8239007a12d46268059100e009c11c807d0041016640184eb092a1d4c2d88aaf111a2304673403181f600c403040498aea0e3c1c580850bbe178422488c501f2158a01ec1ef0c7e120a013c807004e03ec00f802100920a5c5e5857509be00f40848030807b200c24a806100b20c4a018c297149a263c01e8312804f2f2c403801f0042175c367829706e215d401388070aaa04245e580210092201c00f829702661fdc00085550bae1b3c26f8065029e15d4526898f189a00c40cb89e504f223a45138aa317b6195417940498fee01240108065003e0dc45e5857500be0cfc1968bc9015e1254186405f9796201c1c784df152a000407d802100ca007c14b83710aea017c26f857506ca0cbc5e4853b061a140c244840f080603d41cf8c0f059d017e46980af0542125402c40498fee2f2c40385d70d9e008400f829706e215d401388070aaa04240108807003e0e3c5e585550716137c54a8065029e0dc42ba8001009204ac09680310b9e12cc244811280b30ecc02f4027900613ac24a87ad135a1d4c2d88aaf000e0f0c46088db081216aa010c807003e0a5c5e5857500022a445be8a670f46137c013802103a202043fb899300ce01645f288031522264c63f8bcb100e008400087f70b0628645108b1d190a2a245a38ba513ee02c459681d109be1e8c5338575188a2df452881330bba21b452d897d0c5a2eec07f8961177a22f45e38b23024e336c51b8a3f17122acc4b78abb183220fc0758ab714062c0c3e484eb0036135c5fc809a80cf160c07d8c7f10022da45d2891703ba28bc3b08785039a128c05e8be514a228641b286a31442250c0338a89163a118429d8b2d168e131c4b08073199a24444a78b8912d62e7455d8a3f18320a8c075812714060fca02cc80701f60164030c1470ba10166403802100021fdc2c18bcb004e007c14b85d7062e0dc40aa84df0aea02f428a835706ca0d6c0a3813d01fa2f6c19c81b9036a06ec0a6807500c200dc4f980590fee15d420583ed078a0b145dc864f10560a0c2e74059813e02d40628a310fc2041408b816080430084403802a8043020426f8807003e009c05e8365179615d401088010f0a200c3aa8495111a2c6447489430a761d4c5f2891716d22a443d18a6714a202344a68b8d0a2a) (q (ReplayFast.packedGroup 6 0x56428583c900a901fe26f81de80e3137c11e856f011901b626f8807100a15d411e852101121d8c0ac806d0bae1d4c24a8093158e0154284406d8d9a0232030c807052e20044cc886704de17c40ce81bf056e013c4f08205105a0d9432684310e21006e03480010bae33043fc8575092a31b400d888301bd006e000876d1002175c03488070ff215d424a8c6d100a0a5c00d806d16c2097c030406d900e03f400d8805100e000414b8317057e062403487f90aea1d4c24a826d0dca175c01a88050eda20044038c6d047a137c1f1825f0ade2c942c6851300da23dc043401b80d200042eb8cc10ff2137c00d844900e2233a00dc80701fa006a038c58b0c8a23d2036c6150c2e0f441eb8088806b18841608614803700043b68b69165a118450186ef00d21ecc4be8947190a2a2464188510ff2201c03389f7132631e4021881f12c224441f18c4509be1e8c5338a190bae1b9460c8575092a31b43a9823d174a09b41d58465199a006c1c3838d09e215bc2c6803f012e176c4978b6b076200043b688010ff2201c0338ba5183201a43d9897d1432299c3d183e3188a2da4596846114061bbc4a38c851512320c42889f7132631e4021881f12c224442ba8753092a0eac2328ccd00360e1c1c684f10b1a09b411e84df0ade00fc04b80fb0b9605340f68141115220143728c6d05ea01b401a83d1189e0f540388765011101c60148807100a0a5c40085d70bd601fc30b809117bd01b6000876d1002201c07d85cb16d22cb42308a030dde1ecc4be8947190a2a24641885113ee264c63c8043103e25844888a1908ca33344b687f90aea137c0a087a314ce201414b83170bae1b9460c8ba500e22c645908c6316e22e2c037862907822c2c0428a2b00da0dc408280d4812f25b45fc8b691002280c3fc8b191642318c5b88b8b00de18a41e08b0b010a31d408f8be5013902460c489a48113148412d407f900209bc02789e1013e02d4602407180521fe42ba826d09be201c402831700021db440085d70dca09bc2ed85eb125e185430886750ce606242dc852104b626944e78763073a14a423f804f01c6046404f807111cd006e000876d00d21ecc3fc85750ea6125445483e30bae1b945d2800b00362c642ed85eb125e0222034c069010101f62aa807c80d3201c07e806900fe1f643fc8575069e002c3a98495075609b4636800109e62dac3e084df0faa221411e86e50bae0f942e18809015608cc58686cd0d06107464b89150c320e9c290868b015a205203fc7f70ff2201c03480b110022bb403f807d96e602fc03e407f80fe03f4403407f89be201c44289b514061bbc4c98c6b190a2a243fb87a314ce1f5c3ec87f90aea0d3c4be80e9100e28643a9849507561194442806909be201413688a900fe2c645908b3b01622da46418851103e255c488800b0bae0004372829715da2fe40198801188a1f5460c823d174a05342c48b730b96025c00087f9100e01a405888010fee201414b87d915da15d41a7800b0b1200cc0a68b730122172c50186ef132631ac6428a890f46299c4be80e90ea612541d58465110a137c13688a900fe2c645908b3b16d2320c428881f12ae24445fc831d0faa08f43528099088214dc20c8093031219cc303852902ee038c18f89ef054e10541b6836717be048c090811d01de013c567819481331a9453385d709be1e8c3fc880700d202c45b4880114321f5c62287d90faa30643a98a03047a2e940008ac709a6133c29a849b0902021456181ff17ca122c3858529154619a439488f681231fe42ba8753092a0eac13685d70dca1f544428c6d047a2dac40486cd0d06023426685210c3216e42de8090812f20243668683011a166c266874309b2148449484150c32021407185b903fe273c1d38be508320d7c3e285288127175c37282970a6e024c30f861d11ee1a1c3da87e50e51024e30c85210d0e24d44a183ef0f4a2aa2048c233074d023626f84950aea2a0c40a80878f4a250a03fc029100e0a5c5768033016220042ba81471332219c13783eb101a17c40ce81bf029a0adc03b8c4f009e027c10288e706ca1934218807e80d302042eb80010dca1f6444287f90aea125463684df00d21f0427983e50b861cbc5b58233073e002c404841d0c2a1ebc34188e90ab20ef2034c4df00021db44008a190fae1f6444288070ff212542ba8805062e0a5c04386ed0f021554070837302560a842e58069008217fc4a185130ac9021e26f87a314061bbc641899318d6321442887f713ee00043b68b691002175c3728461165a1f5c62287d90faa221460c87f90aea1254636823d174a299c54480870002175c37287d9110a201c3fc8753092a15d407c83e91152176c00585eb1012022633b8614810f2c643b489611222006c259855f0ab21cbc5b58a9112fa002c4048b4718f21b341b58bbb1642318c5b88b8b00de25c451f897907fa2adc1e08b0b010a133c26b892911d61ed422e401b96d211845968a030dde320c4c98c6b190a2144544876912c224445338bf9100a1e8c3fb8801188a30643fc8753092a0d3c1d5897d08ca03a46668b2118c62dc45c5806f12e228fc4bc83fd156e0f045858085003631d40b1808f03d502163fb89f713260d2a03ec8050222213c1ce406b8dce0162033c0010fee1b9c02c809300550196107871880c3) (ReplayFast.packedGroup 6 0x16d40278bde80d720040f2808a8097012c5f5806a8053201c4028317051200a44038805051206c40d98adf062500a601482f680df2cb423089608053201c40283170512075c01482ab132901b6559898080d72acc601406999062532033cc45127d0196622891880b331144714055846e0e7a01ac4df0add00be1c48800805706440f840098b360022014cadf100d008609987fc803716cc052400789be04cc367800704a9000e001880680172c6413a400380360e2c015800300021fdc224853e80072b2c3fc8753005216c424a87ad00060a541478712800700a4000800b00060082005c7f90052002c00d80f915be00ba010c7f9092a15d463688c50ea60082017c7f90ea615d424a83ab100a0c5c15f81890f5a05142d88001096a223416481f9005e1d2422f402f8756223416483a68053002c00d802f1001002e00d838b01d6002c01487f70b16137c3fc857501f203dc2b4402981d600a402a80650ff21d4c3d680010c62203c01a8ce680ab175c07580290ff215d400d87530b621eb426f85830f1a110a014c01b0002200401480550fee00ac0354055835a0c92014c0eb000200a401587f90bae170c372860f0eba12542ba84df0f1e18743d780610b1201644a14029805203ac3fb800b0ff215d407c856c805300a400d880103ca00fe13389bc80532b2c01484df0ff215d45ed402981d601943fc8575092a31b42c584df0016280c3a98b6908c22cb43d18a67143216fc4a68b19132631fc5108b1d190a2a243b48961122216242c6801b0bae08f40008c1900ce1aac227843d0ab6155c15c805512fa2a440b288a908ca03a401f8029164233344b68c6316e22e2c07a880112fa099c5b489f717f2201462281b11342013c52889f103c22e0445e8819049e023a033c00b0475019600d858280c31f041f384aa80b31e943d48250806b1fe43d6857509be1d52005c01b0722000435d86b10d521ad435c800b005600d402c81ad064a0ca440040358002006c21580eb0b861f042cb84df0ff215d424a875309e631b401a8a99046610742c18915158d002e00d839100162b7c65a8329021e1fda005c0eb085632d400d87f90ea6000435a86a91326002c3d685b114c6160c0998bf28017271450c801b0d76137c54889b516d211845968a030dde31ac2648961122232145448b471002006c4fb87f90ea612542ba8001100a2fe460c87d7188a1ae43e787d50d620e4426f87a314ce15642c4834f04da22a41d5897d0016119401f8ccd12da018458c8b2118c62dc45c5806f14a2078445e88190782161446883fd142e1bec3c28c7504a5018640081e5052e069c0a380fb0bd626ac30a81bf031216e407289cf018e05f200dc80701d6006a018cc45174a294459488bd03fe2da4318857c804b1b942eb82d680371fe42ba849518da000400d8597118a201c034803080371fe4403801b01622004012807d00cd00960128a9280ab1efc3238138804b201c00d87f900ce15d424a834f00d215b426f814104da00cc4028297004a002c1c38383071a13c40a68c4f0121009603480010bae3304403801b0ff2019c2ba8753092a22a401480fb09be05042b683ab04da0d3c0198805052e02c4400831d18da08f4030838707060e3427881ed0ade05342c68c4f16e6021c02a85b90b7a273c1cf80650d9a1b5c03687c3004a1cac04f406d8ff212541d589cf00da1fe424a83ab139e1064059866d16de13341c9406d8a5201b2032c18910022dcc2e583870dca0a5c49786070cea19cc0bb852913de038c18f839d082a0c9c1b3804f0246047404640558b1a175c66086e50ff215d426f81410ada1254136834f047a019403886a700a901c62eb86e50ff215d43a98495115200a41d5834f100e24bc038858d0ff21d4c11e861b0f5e23dc03687f9092a137c2ba87a50a161ed4294815f0cd22dbc3944071829a200440380870bae201c3a986010b5a273c044806d81c61d5a032c5d719821b943fc8575092a09b41a784df18da08f45b580550d8d01863fc8575100e01fc2c6806d187e1fe42ba849518da01a400085d7198216f41cf8753075616e44e78807003602c44008805052e2bb4033803300fe05345b985cb04da313c2c683e3188a2da450186ef069e25f44a38c8513ee15b44c98c791482010c50c84650f46320c533894d103e255c48888a909be05045fc8c19047a2e940f6806116322c8459d80650d9a01c42cd84cd0e86136449480b3082a021407181ff0a522f941af87c480cb00042dc89cf031202c44008067006620140a68b730b96175c37284df052e0c743a984950aea24bc30386750ce605dc29489ef01c610a418f8bdf082a0a9c100836d06ce013c0908123023a2b6c3878acf00c901b640380010bae1b943fc8575092a01a41368c6d012e201c07b87f9100e006c0588801100a2bb41d885cb00d200042eb8cc10dca15d43a984951152137c0a0856d075609b41a7806700660c7411e81ed0ade2c940a68c4f00c201b430c861b0bd21ebc47b892f01261ed45b78ac70e52126c3348528812f2dac36386cd0d06186429080f700e10246402837118d22f72046cacf0409022626f84950aea2b0c3838942810f201414b826f034206741ce804f13c2027c41680bb017200940e3816f13fa070a02ac6cd0d0618642908089150620543b187a50f6a))) (q (q (ReplayFast.packedGroup 6 0x1f4a019c6890ff100c648b8662805f245c4b6402d900a1cd44e640278b12040a011c29b1121008640381a1027900763fa857b1002097420b8864802f10f43c940138fb20712008c0c103b6058a007c04b128d0036032807080130d7c2e58398800f14d45fa4003900e32d44038c59100e03ac40380010dca00243188003016215d400385c30f8213e413d80210bae1b3c01288e90b560e8c1e58aa3194209b42d289768007002400080031006309c3b64007800200243b688070006200c56587f90fee137c003857500f6328400680830919001e3eb8007100e2014001880315961fe418b87f7071615d414484df00f60bdc5ed8257029a003a003c00310062b2c61387f90012175c40383030716000c401880515be001a006c14d029615a2004cbcb0012004c11140098026005c00687f70002201c32388010006200c3eb835f0dca175c6308a2901f603d42e5800902da0042004c0010026005c3eb88070dca1fdc32385d718c200243d080fb100203d42e5800d0006200c1af8a2917be013c5a8807d1002172c42c4011951e126403e40099002004c00688050006200c00886ab155631c4244801309da15d45ed858d01f6200407a85cb0fae328407b80350006200c1af85d700d62f7c0be81771546002430e87af0f2a270200bc2590027201c65a880103ba137c4038575198a000c400880306be201c00987f70066005c000801d100e137c2ba8ca1147203d407d80031006004c4008291008a02a200ec1c90699005e00087f7002600cc40380031006200439881c8802720040ee87f70026053c40080bf100e000c401835f0046005c00e80b506fe0df409584588047009c58c8b69165a118440380130006200c400835f051e26541c6893b000200fc024897d13a6258448889930fee27dc0b985d719822a441c3814f00462fdc3728ba517ce245c1bf811f09ce29440168a9514b62d1c0188a1918320dac4f989df12da2c5448f8abb12fe2c840338c6317822dc421a8058805b31fc6428cbf1481009e0098003100620041af8807051e26543fb80bf04de0bfc0ba8095005e1b2405b802d05ea2f7c01380ec802720040ee80130fb2201c1c684331432137c54a802317ee0004372805b0b862cb44c98c7f0fee27dc01f8ba50006200c400835f16d22f9c2eb84610f6633044b0897d183224440b989df190a31cc0398a89008633340268017003a1104125805312da01fc55d8b191642318c5b88663147e25944ae80671782016450f8c1118161fbc1d2871f0c12015c02a404d96d2264c63f87f713ee000400987d9007e1ecc4be8173190a2a24403838d1432277c639804300e63334596843308c22584488805b09be30642eb8a9507060e1c3e0802317ee1b945d2880100062f9c401805f0fee000400987d9007e1ecc403805b09be175c66086e50b86000c401828f10020d7c2ba826f039a0bfc0ba80f1090a0c8404a8c33081e1b242848935076a1a343d789cf15fe17b42f885ef0b421b04502844d0099017e58c8b2118c6245c5b8896d0cc62aec51f896512ba019c5e08059143e30446048c0b05ca0b5458a82e71462106429b845d005a13840a680a316d6318202bc17706f9012e45f879a8063113402f8c608027201c001880310021cc400080310096004c042404b8fee02d407a8bdf00ee015c116882a8063137c4038003100620042ba8bdb029a328407a873100020d7c0258063132631fc3d180031006200440387e701d6280c6358241165a000407a804b16322bac5b484df01ee306454884c900de244450c8bb70aea2f6c0a680fb0e62299c0118bf70fee00fc5f38885010a004c03a84c716420dbc08f89f3162a00c2031c1410102200c40087e71092175c39887f706be2f7c02780451542087c116836906de27cc61785b5040e2d444158107074209c40bb80b914622a8c55f82e300c5021600188031002201c398835f00022f7c040c16d043e2a3a025c80306460ce2011c7f7100e200402580bf004607a45ef402380961fdc40080bf100e000c401828f00b60d7c4ca880317be0bd41768022809720040ee804a80db01645e0404b80062004403805b10060a3c1af808105ea0bb40118b69100e03dc54880031006264c63f80eb140631ac64287bb168e28645db87f713ee328401f8ba514ce1e8c264806f1222200404087d9156a25f46398bbb199a0e0c1c384611832240c596835f17ce2f7c1918b191642318c5b889171542062c331896d14a21f7451f8abb0df6012a011c16d0046268a025cb7f00da1a7c0254081900620041af80bc80b703e402d407180b2210202dc80103ba000c4018071100a1fdc4038801051e109c273835f0aea265451c8317057e0dcc0708311029e075c16980d511ce0e1c02d407180e229c2039ca6714de1e8c3fb89f713262bdc0e740718006200c400807109be201c40287f7051e0d7c2ba80010dca02043ec838d14722a541b88859162601cc514822b0a762dac33d8679140214a2038c0031006201c40284df10020d7c2ba80850fb201c2042c14100e20e340c7814d08d9020605e880480ff2004137832080fb201414587f706e2086c1108215108a20ac05b893280e3200c12a8804807f020440081e5100e0e2c03887f7100200fa038c0030002200c40381b1100e200413381e507160d7c1478353043e) (ReplayFast.packedGroup 5 0x12401e88d9100226ac36e8303060202843fc865f0b4a0062007c03f000a002c3fa87fd00aa0034401854d09261cd40ee8015001e0a5400ec7c10059004638d88d906320d1c2bb87fb13560c0c18087f9078a03e4216400d807e0014005805518ae1ff43fa87fb002200fc002800b100a01543fa87fd18ae00344034011900e004401480488023201414b800f89ce200c2a681dd00821042006c3470e361fec46c831701d61fe4006848f10060bdc2ff801e8017201c02a87f50ffa003c2a6880318ae20043b684390dba1fec0028577007e001c46c828f024a1fe41e289ab09aa0c0c005865f1392198400e400f900e064c3fa8c5700ae077401f8005109a01540038731009d003602287f8800b1ff462b87fb0fea201c00288010816316a005c5e315ba26ac181865e800b201c02a8c570fea0014003c7d907161eca002c0390ffa1fec01f805518ae139c3fa805b0f820fb402f87f5024a1fe450187fb00b6009c025805917ce2fdc14780550f82315c3fe8c19004a08a40028043091e1fcc3fb899300c200e42308b190ffa1e8c4bd847114ce01a43fd8a19001e32140de8769007e09046438b2d15d62f1c46f84cf00ba002c5908a37005e015c02a87f518ae15dc27381b303622944003868516522da454888bd16e2206401887db113625fc0068c1112ca31245cd80110df501864d58ca1003d009609287f50ff21fec02d8c570ffa0fb4012405f8f6610f42eb86e50e8e1e3c3d780610ab20c24397867b09c1009602a8c5700721ff40b880248097015c3c2802780b6175c3fa8c570ffa1fec1f68577100601543e08039007e139c02586e5047a00943c785410eaa1e94013405b80ae20143c288030ff601663fa87fd18ae087202bc7f500aa282c62b40558ffa315c00087fa802b005414b80410e29012e20288a28073201c3fe803f09ce1fd462087ff024a1fe41e2803907160e3c3e3827d07fe12cc3fd830f000100e6620812500aa1ff43fa87ff087a0a3c01f84e70ff60c7402581ab0071012e3fa87f9078a1b543fe8577006a03e465d842d03321a4c0254055824a31043ff804f90061fd43fc83c50ffa15dc36a804f006a1a42006c067143e00343ec806c808b1ff406983ff0089013e3a985a7114101362c089588087137c29a849f083d00fe3fd804d18ae00fc0278807110a1f5c3fa86d5071e1ff400088090eda010a025c4ad0095013e62b803f0fae1ff40268807186a20043fd804f00a7315c611404f93863162026c7fd18ae200c3fa8577100e0fa43fd404b97060f741d34045858e1a42021cae70cdd00fe40387f50ffa1fec4f6843d09be26c201ac7f507fe)) (q (ReplayFast.packedGroup 4 0x343ff401380aa1b9400287d70c8e0b32003c0070fea015427f80010ff213cc61885810dca201c1f680110f1e191437b85a3002e0e9c6508050800f315c0c987f9100e006c1c5838d0fea10f4009805509fe137c55a8a8d0966001a00dc0050ff60084401800d8ff21fd4019800c8027064c01180050ff600844018c410ffe1fe4009800d89660032009c023000a1fec010880300661fd2006c7f900aa00040068012800731043ff80030ff500664d780cf0b95004e00984a8801f1fd4368800e802b1ff43fa858110020054368840b0185003e21d800e802f0074402401383ce00aa000c7fb100e0004053400796d6005a000c8050002004c00388070ff603ac3fe87f5194200ca003c785100500063fe87f5100e0e343ff87fb000e000200bc6e518621af2007c00f0fe9004e3fd87f5100e004c402800501ee1ffc400801902fe03ac3fc857b01f632840a3829706e2174421e81ed002e201c07b87d70ffd005e1a987fd0db20d9420588030c9e26cc61880168033201c07b87ff0031004e3fd8801100e1fd41c687ff0026006600087fc802b20043d6863913950046618801a801f0ee43d8400d8fea16041e286d5006900163fa805518ae0014005c7d90f660e2c4034005900e1fd401f87fd18ae0154002800b001a00443fd800f051e) (ReplayFast.packedGroup 3 0x63fe80030fea001c02a86e5100e000440086310fea1b44340800510de1fec005800918ad002e09e880280131fec5e580150003064c0008052800f10f462b4001988200043ff87f500aa002a000c7f90ff61ffc3fa80550dca00044038005000e102c00786d10c6221bc09e88030f5a046c462804c800f1fec3ff800d002e1fd400087f90b0213cc00380550dca201c2eb801309be1fd427f8005027a06940d48147136a2f7c00485cb00f200dc00883210c8a0992003c007080a2bc200bc7ff002600141af8807051e05d45e884df027a06940d482ff196a00644da8bdf0e621f9c0a68047006e04d442a400d9006))))))
private def done : ReplayFast.Store4 × Nat := ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem outputs_ok : [ReplayFast.get4 done.1 29, ReplayFast.get4 done.1 0] = [0x4000800a000008040000000000000040000008000000010080000000000, 0x4000800a000008040000000000000080000008000000010080000000000] := by rfl
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem collect (f : Nat → Bool) (c : Claims f s0) : ∀ m ∈ [0x4000800a000008040000000000000040000008000000010080000000000, 0x4000800a000008040000000000000080000008000000010080000000000], Replay.Sat f m := by
  have hs := ReplayFast.good4_fromStore2 (Replay.init c)
  have hg : ReplayFast.Good4 f done.1 := (ReplayFast.runProg_sound (st := (s0_4, ReplayFast.get4 s0_4 0)) 6 13 hs (hs 0) pr).1
  intro m hm
  rw [← outputs_ok] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl
  · exact hg 29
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ False) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800a000008040000000000000040000008000000010080000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000800a000008040000000000000040000008000000010080000000000 (by simp)
  refine peel_all [43, 52, 87, 114, 174, 183, 205, 207, 219, 234] 0x4000800a000008040000000000000040000008000000010080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j9.mp hpred)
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
 ((∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 22 ∧ (z i).1 ≠ (z 0).1) ↔ False) → ((∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 20 ∧ (z i).1 = (z 0).1) ↔ True) → ((∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1) ↔ True) → False := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x4000800a000008040000000000000080000008000000010080000000000 := TripleBLeaf.collect (Q7.OrbitH7.ext p d) hc 0x4000800a000008040000000000000080000008000000010080000000000 (by simp)
  refine peel_all [43, 52, 87, 115, 174, 183, 205, 207, 219, 234] 0x4000800a000008040000000000000080000008000000010080000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 21 ≠ false
    have hv : Q7.OrbitH7.ext p d 21 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 20) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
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
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ false
    have hv : Q7.OrbitH7.ext p d 91 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 102 ≠ false
    have hv : Q7.OrbitH7.ext p d 102 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 103 ≠ false
    have hv : Q7.OrbitH7.ext p d 103 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1.H3 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8
  by_cases e0 : ∃ i : Fin 52, (z i).2.val = 56 ∧ (z i).1 = (z 0).1
  · exact collectiveBranch2 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 (by simp only [e0, iff_true, iff_false])
  · exact collectiveBranch1 z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 (by simp only [e0, iff_true, iff_false])
