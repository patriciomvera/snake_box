import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x11c888)) (leaf 0x1b22844c897)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x11462126a)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x129822)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0xde1b435863) (leaf 0x150e9a28c)) (leaf 0x2023fc7e8f9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x123896)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x12d653278)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xfcdf225c)) (leaf 0x1e234466851)) (.fork (.fork (leaf 0x1fe1fc3d85f) (leaf 0x2b5)) (leaf 0x15229c14827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c05803) (leaf 0xc6d8630a)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x121e3c272)) (leaf 0x1fa3b4668ad))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xf3de03be)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0xfe1f43d86b) (leaf 0x14e8ec)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xdcdb2362)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x1408d0)) (leaf 0x1fa3ec758db))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x10960b264)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x19226444885) (leaf 0x2023e4788e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 3 1 (by decide))⟩,(up h 76 [75, 80, 108] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 28 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 45 7 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 35 6 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 21 7 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨⟨(up h 63 [61, 47, 127] (by decide)),(start h 2 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 13] (by decide)),(prev h 6 4 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 32 4 (by decide))⟩,(up h 118 [126, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 19 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 12 6 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(inc h 25 4 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0xc057923a)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x11a62d26e)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xeedd63aa)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x14a8e4)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xd8daa248)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x13e8cc)) (leaf 0x1f23dc7a8d9))) (.fork (.fork (.fork (leaf 0x820e414819) (leaf 0x1035ff260)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x110a1f) (leaf 0x1ca38c32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xcdd94242)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x104151) (leaf 0x128649490)) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xf85e93d0)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x1fa2043e83d) (leaf 0x17e6f52a6)) (leaf 0x15e23c1780f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xe25bd24e)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x145e84286)) (leaf 0x4007e8fa1e83b05e07c))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x10e615266)) (leaf 0x1da394718a5)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0xb4d622c2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(inc h 4 5 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 30 3 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 17 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(inc h 11 5 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 124 [123, 122, 108] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 12] (by decide)),(inc h 23 6 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(conC h 7 (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 8 4 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(bitC h 39 0 1 (by decide)),(prev h 34 3 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 20 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(up h 62 [64, 30, 126] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 14 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 42 6 (by decide))⟩,(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 26 7 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11406805) (leaf 0xbd5732e4)) (leaf 0x17626c4981b)) (.fork (.fork (leaf 0xaa13422805) (leaf 0x116e2626c)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x12a824)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1488e0)) (leaf 0x2023e4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xd5da4346)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x12fe584ae)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xffdf825e)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x1021f43c861) (leaf 0x1021e420839))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xca58d240)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x124e42482)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x12d82a)) (leaf 0x1b2344648c7)) (.fork (.fork (leaf 0x104a07) (leaf 0x173ee02a0)) (leaf 0x9a11406805)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xdf5b724c)) (leaf 0x1141b3)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x142854)) (leaf 0x10f1fb))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x10c611266)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x15a2344280d) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 34, 66] (by decide)),(prev h 3 6 (by decide))⟩,(up h 77 [73, 93, 13] (by decide))⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 29 3 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(prev h 10 6 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(prev h 36 4 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 22 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 64 [62, 60, 48] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 7 4 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 33 3 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 104, 108] (by decide))⟩,⟨⟨(conC h 1 (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 24 1 3 (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 41 0 (by decide))⟩,(bitC h 60 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 26 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 70 [66, 86, 6] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0xc357f2fc)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xa212423809) (leaf 0x11de34466)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xf15db256)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x14c8e8)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xdadae24a)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x134e624c2)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x106605262)) (leaf 0x1151d9)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x16a2944a885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xd159b244)) (leaf 0x15e2b45582b)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x12a64d498)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xfadee25c)) (leaf 0x1ba3446688d)) (.fork (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x188f0a2ac)) (leaf 0x14226410819)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xe5dc4250)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1458da)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0x1821041f821) (leaf 0x111e1c268)) (leaf 0x1de39c718c7)) (.fork (leaf 0x16e2644b893) (leaf 0xb7d68236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(prev h 5 4 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 31 3 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 18 5 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(pinD h 51 1 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 12 2 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 37 7 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 24 5 (by decide))⟩,(bitC h 43 1 4 (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 9 4 (by decide))⟩,(up h 85 [86, 87, 21] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 34 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 21 3 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 16, 96] (by decide)),(inc h 27 7 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xbbd702de)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0xca15424845) (leaf 0x11562326a)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0xe9dcc252)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x153ea028e)) (leaf 0x2023fc788c1)))) (.fork (.fork (.fork (.fork (leaf 0x105117) (leaf 0xd4da2342)) (leaf 0x1131ab)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x13d84a)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xfddf425e)) (leaf 0x1b235469895)) (.fork (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x2bd)) (leaf 0x15a2ac1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x120810)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13a844)) (leaf 0x1e23bc7586f))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xf55e3258)) (leaf 0x19231442845)) (.fork (.fork (leaf 0xfa1ec3583b) (leaf 0x14f8ee)) (leaf 0x9211404805)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0x12689c)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0x10c15f) (leaf 0x13be704de)) (leaf 0x1fe3ec758db))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x10ae0e41a)) (leaf 0x3b83f0700dd1b43504e05c)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xb0559232))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(prev h 3 3 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(inc h 16 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 2 (by decide)),(prev h 10 4 (by decide))⟩,(bitC h 20 1 3 (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 22 2 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(start h 6 (by decide))⟩,(cycle h [21, 22, 85, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(inc h 19 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 61 [62, 53, 29] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(bitC h 46 0 5 (by decide)),(prev h 39 7 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(prev h 25 7 (by decide))⟩,(low h 110 [109, 112, 106, 126, 78, 46] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x11e88c)) (leaf 0x1121a1)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x11c63126e)) (leaf 0x1fa3b4758cd))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0xf05d9256)) (leaf 0x1822fc588a1)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x14b8e6)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xd9dac248)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x133e604be)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x104e02262)) (leaf 0x1f236464899)) (.fork (leaf 0x3105209411822042804) (leaf 0x1021fc3e87b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x122814)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x12964b494)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xf95eb3d4)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x1558fa)) (leaf 0x420740c815)))) (.fork (.fork (.fork (.fork (leaf 0x14a0a412805) (leaf 0xe45c124e)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x148e8a288)) (leaf 0x1fe3ec7b8df))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x10fe18268)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x16a2644a885) (leaf 0xb6d662ca))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(pinD h 5 1 (by decide))⟩,(bitC h 15 1 2 (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 30 7 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(inc h 18 3 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 11 7 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 37 5 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 24 2 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 9 0 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 34 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 20 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 2, 82] (by decide)),(inc h 14 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 43 5 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 27 3 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0xbe57523a)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0x118e2a26c)) (leaf 0x1de3ac718ab))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xecdd23a2)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0xfe1bc3382f) (leaf 0x157ea854e)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xd75a7248)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x130e5a4b2)) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0x1015fb260)) (leaf 0x1be35c69897)) (.fork (leaf 0x14621c42883) (leaf 0x1aa34c2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x121812)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x126e46274)) (leaf 0x1e23bc768b1))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xf75e73cc)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0xfa1ec3a86d) (leaf 0x1528f4)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0xe0dba24c)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x142e7e284)) (leaf 0x1fa3ec6e87d))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x10d613266)) (leaf 0x1ce38c51863)) (.fork (leaf 0x1a626c4a893) (leaf 0x11a884))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(inc h 4 1 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(inc h 29 7 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 17 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 55 [51, 63, 23] (by decide)),(prev h 47 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 11 2 (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 36 6 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 23 2 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 33 7 (by decide))⟩,(up h 120 [119, 118, 88] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 20 3 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 62 [61, 58, 54] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(inc h 13 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 41 7 (by decide))⟩,(up h 126 [125, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 26 5 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xc4581300)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x19214424845) (leaf 0x11fe38270)) (leaf 0x1fa3c47686d))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xf25dd3b8)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x14d8ea)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xdbdb035e)) (leaf 0x1131b1)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x13766727e)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1328b4)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x14e25c47887) (leaf 0x1e23a4688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xd259d338)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x12c651278)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0x1fe2043f83f) (leaf 0x158880)) (leaf 0x1c628c31823)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xe75c7250)) (leaf 0x1f62fc5d8b3)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14685c)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x18220420839) (leaf 0x11361f26a)) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x16e25c43817) (leaf 0xb956b2d4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 5 6 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 36 [34, 40, 100] (by decide)),(inc h 31 7 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 18 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(pinD h 52 1 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(prev h 12 4 (by decide))⟩,(bitC h 23 1 3 (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 38 5 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 9 6 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 35 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 63 [64, 31, 127] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 15 6 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(pinD h 45 0 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 64, 96] (by decide)),(inc h 28 3 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xbb56f238)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0x9a12422805) (leaf 0x114e2226a)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xe8dca252)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1478de)) (leaf 0x2023fc7c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xd45a1246)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x12de54278)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x12f82e)) (leaf 0x1b635c69853)) (.fork (.fork (leaf 0xfe1bc2f83f) (leaf 0x2b9)) (leaf 0xf21a41c829))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xc7d8830e)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x122e3e272)) (leaf 0x1e23bc758cf))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xf4de2258)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x16ced229c)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xdd5b3364)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x13ae6e280)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x10a60d264)) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x13623c45883) (leaf 0x119802))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 3 2 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 28 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(inc h 16 2 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 10 3 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 35 7 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨⟨(up h 63 [55, 47, 31] (by decide)),(start h 4 (by decide))⟩,(cycle h [20, 28, 52, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(prev h 6 6 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 32 6 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(inc h 19 5 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 12 7 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(inc h 39 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 25 6 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0xc157b2f4)) (leaf 0x3403805089e13826048020)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x11b62f26e)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12b8a6)) (leaf 0x37c3f85f8ba16c2b84f03e)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x15eeb6294)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d80b) (leaf 0xd95ab248)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x13365f4bc)) (leaf 0x1f23dc748d9))) (.fork (.fork (.fork (leaf 0xf20e414819) (leaf 0x131832)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x18a29442883) (leaf 0x1d638c35863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xced96242)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xb215429815) (leaf 0x128e4a492)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xf8dea3d2)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0x1fa1f43a85d) (leaf 0x181efc2a8)) (leaf 0x3a06c0a813)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xe35bf24e)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xea19431845) (leaf 0x144858)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x1348b8)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x16a2644a893) (leaf 0xb5d642c6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(prev h 4 7 (by decide))⟩,(low h 80 [79, 78, 76, 72, 112, 16] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 30 5 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 49 7 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 77] (by decide)),(inc h 11 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 37 4 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 28 [20, 12, 60] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 8 6 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 34 4 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 20 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 62 [58, 46, 126] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 14 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(pinD h 27 1 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x11d80a)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0x18a19426845) (leaf 0x117e2826c)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xec5d1254)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x1576a7290)) (leaf 0x2023e460881)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xd65a5348)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x1306594b0)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x720dc14819) (leaf 0x130830)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x1021e430841) (leaf 0xc216428849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xcb58f240)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0xc214426849) (leaf 0x125e44274)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf6de625a)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x1021f43d86d) (leaf 0x1776e72a2)) (leaf 0x720a40c809)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xdfdb824c)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x141e7c284)) (leaf 0x1121fb))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x10ce12266)) (leaf 0x1ca38c51863)) (.fork (leaf 0x1a22844888f) (leaf 0xb355f2bc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(inc h 29 5 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 17 2 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(prev h 10 7 (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 36 5 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 12] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(up h 64 [60, 48, 32] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 7 6 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(inc h 33 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 20 2 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 62 [61, 64, 54] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [4, 12, 20, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(inc h 13 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 41 5 (by decide))⟩,(bitC h 60 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 26 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0xc3d802fe)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xd214424845) (leaf 0x11ee36270)) (leaf 0x1fa3c4768cd))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xf1ddc256)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x106a0b) (leaf 0x165ec4298)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xdb5af35c)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13f8ce)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x107607262)) (leaf 0x1f63746d8d3)) (.fork (leaf 0x12e23c44887) (leaf 0x1e23b4588ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xd1d9c336)) (leaf 0x15a2ac5188b)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x13c8c8)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0xfb5ef25c)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0x1021fc3785f) (leaf 0x1578fe)) (leaf 0x820f41081d)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xe65c5250)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x14ce9228a)) (leaf 0x4007f8f61dc3785f07e))) (.fork (.fork (.fork (leaf 0x1822042083d) (leaf 0x1358ba)) (leaf 0x1ee39c718c7)) (.fork (leaf 0x16e25c49817) (leaf 0xb85692d0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(prev h 5 5 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(inc h 18 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 51 7 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 12 3 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 24 7 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 9 5 (by decide))⟩,(up h 85 [86, 81, 69] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 63 [64, 55, 47] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [14, 16, 30, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 15 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 44 6 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 64, 96] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xbc5712e0)) (leaf 0x14226444819)) (.fork (.fork (leaf 0xca12422805) (leaf 0x1368bc)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0xeadce252)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1546a128e)) (leaf 0x2023f47c8c1)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xd55a3344)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x12f65727a)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xfedf625e)) (leaf 0x1ba35469895)) (.fork (.fork (leaf 0x1021fc3c861) (leaf 0x63e)) (leaf 0x720dc1a833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0xc958b240)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x124641274)) (leaf 0x1e23bc738cf))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf5de4258)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x1f61f43d83b) (leaf 0x1706d95b0)) (leaf 0x3a05406805)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xdedb624c)) (leaf 0x1762cc51893)) (.fork (.fork (leaf 0x1021842e859) (leaf 0x13ee764ea)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x1338b6)) (leaf 0x1fe37c6d8cf)) (.fork (leaf 0x19a2b44688b) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(prev h 3 4 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(inc h 16 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(prev h 10 5 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 36 3 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 22 4 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨⟨(up h 64 [63, 60, 48] (by decide)),(finish h)⟩,(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(inc h 7 2 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 33 2 (by decide))⟩,(up h 119 [120, 115, 103] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 61 [62, 29, 125] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(inc h 13 3 (by decide))⟩,(up h 89 [93, 81, 73] (by decide))⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 40 6 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0xc257d23c)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x11d633270)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0x1560ec15823) (leaf 0xf0dda256)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x1626bd296)) (leaf 0x70060)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x12581a)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1346614c0)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x105603404)) (leaf 0x3b03806c8d61a83204c058)) (.fork (leaf 0x3105209411021441004) (leaf 0x19231444885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xd0599244)) (leaf 0x1622a444829)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x129e4c496)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x12e8ac)) (leaf 0x1ba344668cb)) (.fork (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x15687c)) (leaf 0x720dc0c817)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1288a0)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x149e8c288)) (leaf 0x1fe3ec778bf))) (.fork (.fork (.fork (leaf 0x820fc1e839) (leaf 0x110e1a268)) (leaf 0x1d239c718a7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x11b886))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(inc h 5 2 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 31 2 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 85] (by decide)),(inc h 18 4 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 50 7 (by decide))⟩,(filled h 47 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 37 6 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 24 3 (by decide))⟩,(low h 108 [107, 106, 112, 100, 76, 44] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(inc h 9 2 (by decide))⟩,(up h 84 [88, 68, 20] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 34 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩,⟨⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [11, 12, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(pinD h 15 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 43 7 (by decide))⟩,(up h 127 [125, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 30, 28] (by decide)),(inc h 27 5 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0xbf57723a)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x105145) (leaf 0x1378be)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xeddd4254)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x15b6af55c)) (leaf 0x5a034)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0xd85a9248)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x13165b4b4)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0x1025fd260)) (leaf 0x1ee35c69897)) (.fork (leaf 0x14624c42883) (leaf 0x1b634c2d853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xccd92242)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x13b8c6)) (leaf 0x1e23bc688b1))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf7de83ce)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x1fa1f43d86d) (leaf 0x153876)) (leaf 0x12223c0880f)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x12789e)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x1438d6)) (leaf 0x4007e8fa1d83705e07c))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x10de14266)) (leaf 0x1d2394718a5)) (.fork (leaf 0x1a62cc4a893) (leaf 0xb4561234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(inc h 4 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(bitC h 33 0 2 (by decide)),(pinD h 30 1 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(inc h 17 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 48 7 (by decide))⟩,(filled h 25 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(inc h 11 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 36 7 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(inc h 23 4 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 8 2 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 120 [119, 104, 88] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 20 4 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 62 [61, 54, 126] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 26 6 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xc5d84306)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x120e3a272)) (leaf 0x1e23b45686d))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xf35df258)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0x1f22043c839) (leaf 0x1696cb29a)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xdc5b1360)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x13866927e)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x108e0a264)) (leaf 0x1f636c698cb)) (.fork (leaf 0x19226444887) (leaf 0x1e23b4688cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xd2d9e33a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x12ce52278)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xfc5f125c)) (leaf 0x1e2344678c9)) (.fork (.fork (leaf 0xfe1ec3785f) (leaf 0x18ff182b0)) (leaf 0x720d414825)))) (.fork (.fork (.fork (.fork (leaf 0x14e0bc14827) (leaf 0xe7dc8250)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x14fe9828c)) (leaf 0x4007f8fa1ec3b86f07e))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x113e2026a)) (leaf 0x1e23a4738c9)) (.fork (leaf 0x1422644b895) (leaf 0xba56d2d8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(prev h 6 2 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 32 2 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 19 2 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 60 [64, 28, 124] (by decide)),(inc h 52 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(prev h 12 5 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 38 7 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 25 3 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 68 [67, 76, 100] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(prev h 9 7 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 35 5 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(inc h 21 6 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨⟨(up h 63 [61, 55, 47] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [18, 20, 26, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 83] (by decide)),(inc h 15 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 45 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 28 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xbad6e238)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xca13424845) (leaf 0x114621440)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1298a2)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x14785e)) (leaf 0x2023fc7e8c1)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xd3da0246)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x12d6534a4)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0xfcdf23e2)) (leaf 0x1e234464851)) (.fork (.fork (leaf 0xfe1dc2f83f) (leaf 0x2b7)) (leaf 0x820e418829))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0xc758730c)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x12263d272)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0xf45e1258)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x16c6d129c)) (leaf 0x1201c02803)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xdd5b324a)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13a66d280)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x109e0c264)) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x19226444809) (leaf 0x2023fc7c8f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 3 1 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(prev h 28 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 10 2 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 35 6 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(prev h 21 7 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨⟨(up h 63 [59, 47, 31] (by decide)),(start h 3 (by decide))⟩,(cycle h [20, 24, 28, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(prev h 6 5 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 32 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(inc h 19 4 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [1, 2, 3, 4] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 12 7 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 39 4 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 25 5 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xc0d7a2f2)) (leaf 0x340380600a113c27048020)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x11ae2e26e)) (leaf 0x1fa3c4768eb))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x12b826)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x15e6b5294)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xd8daa352)) (leaf 0x1de2bc5588f)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x13365f27c)) (leaf 0x1f23dc7a879))) (.fork (.fork (.fork (leaf 0xf21041c829) (leaf 0x103e00260)) (leaf 0x1f23646b899)) (.fork (leaf 0x114a27) (leaf 0x1ce38c33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xce595242)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x106151) (leaf 0x128e4a276)) (leaf 0x1e23a4688b1))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0xf8dea25a)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0x1fa1f43a86d) (leaf 0x154878)) (leaf 0x19e23c2780f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xe2dbe24e)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xda19431845) (leaf 0x146685286)) (leaf 0x4007e8fa1e83b06e07c))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10e615428)) (leaf 0x1ca38c628a5)) (.fork (leaf 0x13225449885) (leaf 0xb55632c4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(prev h 4 6 (by decide))⟩,(low h 80 [79, 78, 72, 96, 112, 16] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 30 4 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(prev h 11 5 (by decide))⟩,(up h 87 [85, 71, 119] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 37 4 (by decide))⟩,(up h 124 [123, 122, 60] (by decide))⟩⟩,⟨⟨⟨(up h 28 [32, 20, 60] (by decide)),(inc h 23 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(conC h 9 (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 8 5 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(bitC h 39 0 2 (by decide)),(inc h 34 4 (by decide))⟩,(up h 120 [116, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 62 [58, 54, 126] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 14 4 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(inc h 42 7 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 26 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a1140a805) (leaf 0xbdd742e6)) (leaf 0x17626c4581b)) (.fork (.fork (leaf 0xca13422805) (leaf 0x11762726c)) (leaf 0x1da3ac718ab))) (.fork (.fork (.fork (leaf 0x1520e418829) (leaf 0x12a8a4)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x156ea6290)) (leaf 0x2023e478881)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c815) (leaf 0xd65a5246)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x13065927a)) (leaf 0x1fe3dc738b7))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1005f925e)) (leaf 0x1b235c698c7)) (.fork (leaf 0x1021f430841) (leaf 0x19231c24847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a07406805) (leaf 0xcad8e240)) (leaf 0x16a2b452885)) (.fork (.fork (leaf 0xc214427849) (leaf 0x125643274)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12d8aa)) (leaf 0x1b2344648c5)) (.fork (.fork (leaf 0x1021f43d875) (leaf 0x151872)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xdf5b736c)) (leaf 0x16a2cc52895)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x1428d4)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x10c611420)) (leaf 0x116a2b)) (.fork (leaf 0x1622844888f) (leaf 0xb2d5e2ba))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [10, 34, 66] (by decide)),(prev h 3 7 (by decide))⟩,(up h 77 [69, 93, 13] (by decide))⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 29 4 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 84] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 47 5 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 28, 76] (by decide)),(inc h 10 7 (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 36 5 (by decide))⟩,(up h 123 [127, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 22 7 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 70] (by decide)),(inc h 7 5 (by decide))⟩,(up h 82 [86, 90, 66] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 33 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [98, 104, 108] (by decide))⟩,⟨⟨(up h 62 [61, 64, 58] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 13 4 (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 41 1 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(prev h 26 3 (by decide))⟩,(conC h 10 (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xc3d8023c)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0xb212423809) (leaf 0x11e635270)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xf15db3b4)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x1656c3298)) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xdb5af24a)) (leaf 0x1e230458891)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x13f84e)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x106e06262)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x1e23a4588a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xd1d9c244)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x13c848)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xfadee3da)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x15787e)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xe5dc4386)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x14c69128a)) (leaf 0x1fe3dc7787f))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x13583a)) (leaf 0x1de39c718a7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xb8569236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 5 5 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 18 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 51 6 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 12 3 (by decide))⟩,(up h 88 [96, 72, 120] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(pinD h 38 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(inc h 24 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(inc h 9 5 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 21 3 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 15 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 44 5 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xbc571238)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xaa12422805) (leaf 0x115623444)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x720a413825) (leaf 0xea5cd252)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x153ea053e)) (leaf 0x2023f47c8f1)))) (.fork (.fork (.fork (.fork (leaf 0x10b117) (leaf 0xd55a3246)) (leaf 0x1622b4558a5)) (.fork (.fork (leaf 0xc216424819) (leaf 0x13d8ca)) (leaf 0x1f23dc738d7))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xfe5f525e)) (leaf 0x1ba354698c5)) (.fork (.fork (leaf 0x1021fc3e861) (leaf 0x2bf)) (leaf 0xfa1b41e82d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x120890)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x13a8c4)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf55e33c4)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0xfa1ec2d83b) (leaf 0x1706d929e)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xde5b524c)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x13e6754e8)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0x133836)) (leaf 0x10f1dd)) (.fork (leaf 0x19a23445885) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 3 4 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 28 7 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 28] (by decide)),(inc h 16 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 46 6 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 5 (by decide)),(inc h 10 5 (by decide))⟩,(up h 86 [85, 88, 82] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 123 [124, 115, 107] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 22 3 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩,⟨⟨(up h 64 [63, 62, 48] (by decide)),(start h 7 (by decide))⟩,(cycle h [22, 30, 54, 62] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 19 6 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 61 [62, 45, 29] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 13 2 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(prev h 40 5 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(pinD h 26 0 (by decide))⟩,(bitC h 45 1 1 (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0xc1d7c23c)) (leaf 0x1141a1)) (.fork (.fork (leaf 0xce12423807) (leaf 0x138840)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xf05d93b0)) (leaf 0x2023045f8a1)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x161ebc296)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xd9dac356)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x13466127c)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x105603262)) (leaf 0x1f236464859)) (.fork (leaf 0x3105209411821441004) (leaf 0x13225444885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x122894)) (leaf 0x1161a7)) (.fork (.fork (leaf 0xea15429815) (leaf 0x129e4c276)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x12e82c)) (leaf 0x1a2334658c5)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1857032aa)) (leaf 0x1322540c815)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x128820)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x14968b288)) (leaf 0x1fe3ec7b8bf))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x110619268)) (leaf 0x1d239c718c7)) (.fork (leaf 0x1aa2644a885) (leaf 0x11b806))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(inc h 5 1 (by decide))⟩,(bitC h 15 1 3 (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(prev h 18 3 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 50 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(prev h 11 7 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 37 6 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 24 3 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(pinD h 9 1 (by decide))⟩,(bitC h 18 1 4 (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 34 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(pinD h 15 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 43 6 (by decide))⟩,(up h 127 [125, 123, 95] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(inc h 27 4 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xbed7623a)) (leaf 0x17e2844f88f)) (.fork (.fork (leaf 0x103145) (leaf 0x13783e)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0xed5d3254)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x15aeae55a)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xd7da8248)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x13165b27a)) (leaf 0x1111f7))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0x101dfc260)) (leaf 0x1ee35c698c7)) (.fork (leaf 0x14622c42883) (leaf 0x1ae34c2b853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x121892)) (leaf 0x15a29442825)) (.fork (.fork (leaf 0xc214424811) (leaf 0x13b846)) (leaf 0x1e23bc748b1))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xf7de825a)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x1fa1f43d875) (leaf 0x17aeee2a4)) (leaf 0x7a0b40e80d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x12781e)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x143856)) (leaf 0x4007e8f41d83705e07c))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x10d613424)) (leaf 0x1d638c51863)) (.fork (leaf 0x1a625449883) (leaf 0xb3d60234))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 4 2 (by decide))⟩,(up h 79 [80, 71, 95] (by decide))⟩,⟨⟨(bitC h 33 0 1 (by decide)),(pinD h 30 0 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(inc h 17 4 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 48 6 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 11 3 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 36 7 (by decide))⟩,(bitC h 58 1 2 (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 23 3 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 82 [86, 66, 18] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 120 [119, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 20 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 62 [61, 58, 126] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(prev h 26 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xc4d82302)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0x19214424809) (leaf 0x139842)) (leaf 0x1e23b4668ad))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x12c8a8)) (leaf 0x3045f0bc1702c050040)) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x168eca29a)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xdc5b124a)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x137e6827e)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x108609264)) (leaf 0x1be36c6989b)) (.fork (leaf 0x13222443885) (leaf 0x1f23a46c8c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xd2d9e244)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12c6514a0)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xfbdf03de)) (leaf 0x1e2344678cd)) (.fork (.fork (leaf 0xfe1ec3b85f) (leaf 0x158900)) (leaf 0x620b414825)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xe75c738c)) (leaf 0x1f62fc5d8ab)) (.fork (.fork (leaf 0xd219424829) (leaf 0x1468dc)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x11361f43c)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xb9d6c2d6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 5 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(pinD h 19 1 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(inc h 52 6 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 12 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 38 6 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 25 2 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 9 7 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(prev h 35 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(prev h 21 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨⟨(up h 63 [61, 59, 47] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 15 6 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(pinD h 45 1 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 28 3 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xbbd70238)) (leaf 0x1422644a819)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x114e22442)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xe95cb252)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x15369f28e)) (leaf 0x2023fc7c8c1)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603c05c09006) (leaf 0xd4da2246)) (leaf 0x3542e8570ac1562884502a)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x12de544a6)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x12f8ae)) (leaf 0x1ba3646a8d3)) (.fork (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x2bb)) (leaf 0x7a0ec1682b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xc8589310)) (leaf 0x15a29451885)) (.fork (.fork (leaf 0xda14426845) (leaf 0x12363f272)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xf4de23c2)) (leaf 0x1ca32462845)) (.fork (.fork (leaf 0x1f61fc3e87b) (leaf 0x14f86e)) (leaf 0x5209404805)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x12681c)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x13b66f280)) (leaf 0x1fa3ec5d87b))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x10ae0e264)) (leaf 0x1fa3746685d)) (.fork (leaf 0x15623c45883) (leaf 0x119882))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 3 3 (by decide))⟩,(up h 76 [74, 80, 12] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 28 6 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 16 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [9, 15, 3, 27, 43, 75] (by decide)),(inc h 10 4 (by decide))⟩,(low h 85 [86, 87, 81, 93, 69, 21] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 35 7 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(start h 5 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 6 7 (by decide))⟩,(up h 82 [81, 86, 66] (by decide))⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 32 7 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(prev h 19 5 (by decide))⟩,(up h 98 [100, 114, 34] (by decide))⟩,⟨⟨(up h 61 [62, 63, 125] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [2, 4, 18, 20] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(inc h 39 6 (by decide))⟩,(up h 125 [126, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 25 7 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0x11e80c)) (leaf 0x1101a1)) (.fork (.fork (leaf 0xae12423807) (leaf 0x11be3026e)) (leaf 0x1e23b4758ad))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xefdd8256)) (leaf 0x1101bf)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x14b866)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd95ab354)) (leaf 0x1e2304588af)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x133e6027c)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x1318b2)) (leaf 0x1f23646a899)) (.fork (leaf 0x18a2944a885) (leaf 0x1021f43c875))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xcf597242)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0xea15429845) (leaf 0x12964b276)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xf95eb25a)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x1fa1f43683d) (leaf 0x15587a)) (leaf 0x1a624c29813)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xe3dc024e)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1448d8)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x10f617268)) (leaf 0x1de3a4738e3)) (.fork (leaf 0x16a25449885) (leaf 0xb65652c8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(pinD h 5 0 (by decide))⟩,(bitC h 15 1 1 (by decide))⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(inc h 30 6 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 18 2 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 50 0 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 11 6 (by decide))⟩,(up h 88 [87, 96, 120] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 37 5 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(inc h 8 7 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 34 5 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 20 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 62 [54, 30, 126] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 14 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(inc h 27 2 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x11d88a)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x11862926c)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xecdd2254)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x157ea8290)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x124898)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x130e5a27a)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1308b0)) (leaf 0x1ee37c6b8d3)) (.fork (leaf 0x12621c42883) (leaf 0x19a32c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xcbd90240)) (leaf 0x16a2b452825)) (.fork (.fork (leaf 0xc214426811) (leaf 0x126645274)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xf75e725a)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1fa2043e87b) (leaf 0x152874)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xe05b924c)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x14267d284)) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x10ce12422)) (leaf 0x1d639c71863)) (.fork (leaf 0x1a625c4a893) (leaf 0x11a804))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 29 6 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 17 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 47 7 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 11 1 (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 36 6 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 7 7 (by decide))⟩,(up h 82 [86, 90, 18] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 33 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 20 3 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 62 [61, 64, 126] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(inc h 13 6 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 41 6 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(prev h 26 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xc458123c)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xa212422809) (leaf 0x11f637270)) (leaf 0x1fa3c4768ad))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xf1ddc3b6)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x14d86a)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xdbdb024a)) (leaf 0x360300588ae1582a048030)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x136e6627e)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x132834)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x14e23c43883) (leaf 0x2023c4608b1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xd259d244)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x12be50278)) (leaf 0x1fa3e47a8b5))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0xfb5ef3dc)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0x1021fc3783f) (leaf 0x18c7112ae)) (leaf 0xc21741081d)))) (.fork (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xe6dc6250)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x14d69328a)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x1821041c831) (leaf 0x112e1e26a)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x16e27c4b817) (leaf 0xb8d6a2d2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 5 6 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 31 6 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(prev h 18 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(pinD h 52 0 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 12 4 (by decide))⟩,(low h 88 [87, 86, 84, 96, 72, 24] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 38 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(cycle h [88, 96, 120, 128] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 9 6 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 35 3 (by decide))⟩,(up h 122 [124, 126, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 63 [64, 55, 31] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 15 5 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 44 7 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 32 [28, 24, 96] (by decide)),(inc h 28 2 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xbcd722e2)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x11662526c)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0xeb5cf252)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x1546a1540)) (leaf 0x2023f4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xd5da4246)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x12fe5827a)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xff5f725e)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1021fc30841) (leaf 0x820fc1c837))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xc9d8c240)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x124e42274)) (leaf 0x1e23bc7386f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xf5de43c6)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x1f61fc3d83b) (leaf 0x150870)) (leaf 0x5a09406805)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xdedb636a)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x13f6774ec)) (leaf 0x3f43f87d8f21d43685d07a))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x10be10266)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x19a2b446885) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 3 5 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 29 2 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(inc h 16 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 10 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 36 4 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 22 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 7 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 33 3 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 19 7 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 13 3 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(prev h 40 7 (by decide))⟩,(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 26 2 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0xc2d7e23c)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x11de34270)) (leaf 0x1fa3c4768e5))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xf0dda3b2)) (leaf 0x202304588a1)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x14c868)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0x10611b) (leaf 0x12589a)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x134e6227c)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x105e04262)) (leaf 0x1111d9)) (.fork (leaf 0x3105208c11021441004) (leaf 0x19a31446885))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xd0d9a244)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12a64d276)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x1660d419823) (leaf 0xfa5ed25c)) (leaf 0x1ba334658c5)) (.fork (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1568fc)) (leaf 0x13225c0c817)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d412805) (leaf 0xe55c3250)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x14585a)) (leaf 0x1fe3ec6f8bf))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x11161b268)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1aa2d44a885) (leaf 0xb7567236))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(inc h 5 3 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(prev h 18 4 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(pinD h 51 0 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 2 (by decide)),(pinD h 12 1 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 37 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 24 4 (by decide))⟩,(bitC h 43 1 2 (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(inc h 9 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 34 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 89] (by decide)),(inc h 21 2 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩,⟨⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 82] (by decide)),(inc h 15 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 27 6 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xbfd7823a)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x119e2c26e)) (leaf 0x1d638c658ab))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xee5d5254)) (leaf 0x17e2ec5b83f)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x14a864)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xd85a9350)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x13e84c)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0x102dfe260)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x14621441803) (leaf 0x1021fc3085f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xcd593242)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0x2a03403805109c13024010) (leaf 0x128649276)) (leaf 0x1e23b4748d1))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xf85e925a)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x1fa2043e86d) (leaf 0x1538f6)) (leaf 0x13e23c0f80f)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xe1dbc24e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x145683286)) (leaf 0x4007e8fa1e83705e07c))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x10de14426)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1a62cc49883) (leaf 0xb45612c0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 4 4 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 30 2 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 17 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 11 4 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 23 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 8 3 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 56, 8, 104] (by decide)),(inc h 34 3 (by decide))⟩,(up h 120 [118, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 62 [64, 54, 126] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(inc h 14 2 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 42 5 (by decide))⟩,(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 26 6 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xc6585308)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x12163b272)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xf3de0258)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x1f21e42c839) (leaf 0x14e86c)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xdcdb224a)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x140850)) (leaf 0x1fe3f47d87b))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x108e0a412)) (leaf 0x1f636c6989b)) (.fork (leaf 0x15226444885) (leaf 0x1fa3b46e8cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x123816)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x12ce524a2)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xfc5f13e0)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0xfe1ec2f83f) (leaf 0x2b3)) (leaf 0x720dc14827)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xe7dc838e)) (leaf 0x1f62ec598ab)) (.fork (.fork (leaf 0x1d21a424829) (leaf 0x15069928c)) (leaf 0x4007f8fa1ec3b86f0be))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x113e2043e)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1422644b889) (leaf 0x11c808))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 6 3 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 32 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 60 [44, 28, 124] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(inc h 12 6 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 125 [126, 127, 61] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 25 3 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 35 5 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(prev h 21 6 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 63 [61, 47, 31] (by decide)),(start h 1 (by decide))⟩,(cycle h [19, 20, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(prev h 15 7 (by decide))⟩,(up h 93 [89, 85, 125] (by decide))⟩,⟨⟨(up h 52 [36, 20, 116] (by decide)),(inc h 45 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 28 4 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x95411e4ceb831e1c72654cab319522ad2674c985194e261a5cbc2d30e59336666a88c119b22e5a671c083010a1c7c64b83fb195e326266accd119aa338a66cccd519b22242668cce719a221c266accd119aa21d2673c86910d6339603c871899c7223445088a3180e221a668ccd1173e2182668ccd119462142668cccd19a22102666cce1199a20ba670c8271052337638c805300b21c5c1e8871a99b7335c66d890e99af2404656890299b7336c66c8cd511fa23ac66f8cd7114a223c448887f10e602344344cd7994a336c6668cd1194633545cf88fd19be23fc47388c911ae22fc66b882f10823374428886110e9337e47688eb0ee2225a66ecccd19a2328c5cf88eb117e230445688a1111a335c417884110a22184438886901621c6266bc8ad11d6209c059871899b7329466d88e8994b236c65288dc99b7336c46488d8972f2e5c4524cd999aa336443c4cd599aa2e7c4314cd599aa328c4294cd599a233544214cdb999a336a668cccd19a220c2666cccd19962072666cccd19a6332440388090ffe20043f887dd0fae1d2c3ec4cdb99b6334466a8cd9173e328c4628b97114a230c45688311086214c4318879112221cc43a886910c22144420882f104e02d438c4b9799b233346658cd119aa328c5cf8c07172e333c43b8807111e207445388311116210c439885310c5336666c8b9f10c9336666c8ca310a9336666a8cd9108933566688cd5106933466688ccb103d33466668cd1101933366698ccd0fe5334e3f58c9f0fd9333e667889699b7336c5cf8ca319b233546658cd1115222ac44b8c07111e2e5c43b886510aa211441a881f1016333e3ff875710012e5e44b88690ed621aa603c89710fe1dbc4404cdb99b6335466c8b9f1946332c6668893112a21fc4408c07103e20d4422885510ca21dc43c886910c6214c4218831103a2e5c3f98807011e1ffa5cbc7eb172e1fb2603ccd1199a202c40688010fe6301c3f64cdb99b62e7c6518cd919aa332c6688ccd199221ec43e886910ca21544228833106a209c40f880b101a1ffc3fa800f0fae1f7266acccb19aa2082665c8151942205a66dcb9f19b6219a5cfc8591956216a66dcca319b6215a651c8491946212a66dccd919b6211a66cccd919aa20dc41c8827104220545cf881699b7336c66c883a99b7336c665882499b7336c667881299b7336c66987fc99b7336c66b87e899b72e2c5c487d499b3332c66a88229997333c6658810999f334c66787fa99a7335c66987e699af2e245c387d299ab332c668880e9997333c66587f8999f334c66787e499a72e1c5c287d099a3332c66687f69997333c66587e2999f2e145c187ce999b332c66487e099972e0c5c087cc99932e045bf87ca998f2d543978b52997732ec5234cc599762912661ccbb1485330665d8a40997f32ec51f4cbd947a32ee3928a3a997300243d2800a996f00243d1800a996b00243d0800a996700143ce8006996300143cd8006995f00143cc8006995b00243bc800a995700143b38006995300043b18002994f00043b08002994b00043af8002994700043ae8002994300043ac8002993f00043a98002993b1cc4393874099371cbc392873e99331c9c398873c992f1c94397873a992b187c0054c938c3a002a648c61b0015323e30c800a991b185c0054c8b8c2a002a644c6130015321e308800a990b183c0054c838bee002a640c5f5001531fe2f9800a98fb17c40054c7b8bde002a63cc5ed001531de2f5800a98eb17a40054c738bce002a638c5e3001531be2f0800a98db177c0054c6b8bba002a634c00b0bb60022633c00b0bb20022632c00b0bae0022631c00b0baa0022630c5bf000d317e2de800698bb16ec0034c5b8b72001a62cc5b7000d315e2da800698ab16cc0034c538b3a001a628c59b000d313e2cc8006989b165c0034c4b8b2a001a624c593000d311e2c88006988b16340034c438b16001a620c589000d30fe2c38006987b001c2c280049877128c0014c398942000a61bc49f000530d621e800a986710ec0054c318872002a617c437001530b621a800a985710cc0054c298862002a613c42f00153096216800a9847106c0014c218832000a60fc417000530761ef800698370f740034c1987b6001a60bc3d9000d30561eb800698270f540014c1187a6000a607c3c7000530361e2800298170ee40014c09876e000a603c3b500053016183800898070c140044c01860600225ffc30100112ff6177800897f70bb40044bf985d600225fbc2e900112fd6172800897e70b8c0044bf185c200225f7c2df00112fb616e800897d7002416d800a97d30a640024be7852e00125f2c29500092f8e149800497c309ec0024bdf84f200125eec27700092f6e13a800497b309cc0024bd784e200125eac26f00092f4e135800497a309a40024bcf84ce00125e6c26500092f2e1278000979309340004bc7849600025e2c15b00012f0e0ac80009783036c0044bbf819600025dec0c900012eee0638000977303140004bb780d600125dac06900092ece0338004976301940024baf80c600125d6c06100092eae02f8004975301740004ba780b600025d2c04500012e8e0218000974301040004b9f807e00025cec03d00012e6e01d8000973300ac0004b97805200025cac02700012e4e01280009723008c0004b8f8042) (ReplayFast.packedGroup 6 0x54a766c60b0cd93b2e3a680ba9d930a741518c969d8f0ea438b4ec58e323a0416680bc9d87075c0ea81d90e6a1c7c760c6871d613afe37187329d7b0e3c75dc69f1d6134fe11f87491a7d3ae6394803502be058c11f821f044e1cda75bcccb19c13ad61128c9a9d071c640278e829d671cd435386fa9d631bec39a4eaf85120b426d1c54b1b453ab60c6871c9d57063438e4ea98e6e3a9e01781149d4b29242a78a4a9d47296c52e8223045e1cda750c5410e2d3a7e15d827d05b13a6e38c8e651d353a7638c82831d023a6e64b807101793a5e38c87211cca3a5a74cc719054e1c841418e811d2f02f40dc81bf06962ec464b4e9584fa2e5a73ac2d505a20a0c7334e8d9d1a19a273dce7b1ce93a4e74082d09d231c8415b8e671cca05ac0db4e8f80e201fc7334e8d84ba38d43944e8b87e20fcc64c4e8983321c8a743ccdd00ae39d2742c0511d0701ec7084e8184fa39fe1418e649cfb1bf439a4e7b8e561ebc2bc4e79890a049c3904e778dba1cca73ac5750e5539ce37b87349ce3384403d87169cdf1c640388e4f814202f272bce571c9d39b636f87329cd71c6c3a7814e9cd3144428a872102ce1c7a733c2b1056e325a729c0d31ca602f2732c09f014e325a731c57f0bfa19c2730c10101e6326a72fc4970926323c6b74e5d86da1cca72dc16702e6138a72cc55d0aca1ce272bc1e30a261c8272ace111ca70a9c3964e5183b607a43918e4f8a2e1c7a726c057016d392e39986bd0e0235b2724c70b0d69391e38786370db5391607c80ff0e6d390e28885369c831c6405c8769017538fe38b83b30f5a0eaa71ec66f0f6a199a71dce090cce19a42fd8e398c4e327271bc2490e5538d633687b90cd138ce38c872d1c63013c15380b69b4f0c741068da69c5f38bc1a787349c5f1afc3668733069a1c82716c2d70e5938ae714874919f138a638b8bad176a005a713c0c10e3138962d58e129c4738247018d589c4316043954e1f83761c826c7cd8f0e65387625584b50e36038c0a54e1b8e5608441244e1999ba01446ff872a9c2f1cd438386870a2a1bea70ac72b04aa08141244e138c0e1aaa708c0b70e31383e03b806d192d383622484c309c9382e11e87289c13192c3218c9c9c0f0c8419184dc9af7117c6bd4e05895614ca701c64f0c923272700c78b06dd37fe38d863b1bfb12ac2494dfb830a19fc26e4df98e0a33c26fac7170ea237d26fbc3710e6537d600c87169bdb37b456f4deb9bd62caa6f9cded15c137c66f68ae29bdf37ac5964ded95b632c456e4deb964e32dc5944d9f88f6367a6f4c73305360dbc5f182d69b5336a45794de79b522bd26f2cda915ed378e58182c316093786150826c9bbf32d41734ddd8c0e1ca417f82409bb71ccc136836f17d2325a6ecc7230e2a0e2c39a84af1baf144429c4dd5895e19926e9c5070e413746657831f04d9373e33b867f1b9b0da43994dcb8e1a1c1c38a87330e6a37261a2836c9b8f090c3944dc584821ca26e1c50d0a7137066a086ab18ea180464e4dbf850e0a0464b4d6b868a0d3c39986410e1a35aa6dec7230e0e36ee28a85389b731c346794db78d5e1ab433b867f0e2a36d61b787329b6719dc33f8db186d61cca6d7c4970e3536b638d847d092d36ae092830d029936a65778cb315e1355e2418d569b4f0bdc1734c058e3630046028152990b199c3328c7b190a32726d2c6410db5368e33a85c50b1d368637c87349b3f11cc64e4d9d8e3a366e25d84e09b3333941f48d97816e365602787169b271abc3e186aa9b231c640088013016d363e18f83689b0f32d43188d869b1b1cd437a8c5b0df5362e2d285a11931362612e862f0cc9361e2a685e49b0b313c6c1cc151931360638f84ef09d212fc6278c989aff33946b0818309b935f638f85a70b46326425f83f109d935ee2308c9c9af30fd42764d7783aa078c67d4d7588ea11fc64e4d7387621c5a6b8c6910d121c7c19987349adf11542228c9c9adb1ccc6b5c6770dc135a637087329acf1c6c076814a9acb0d1c36687349ac7047c0928c9a9ac3039c22b871a9abf1c6c05a81a702a9357639086c5082a141a6adc0570e5535661c487349aaf12140908c9d1aab32dc64d4d53850a09fc64b4d518c9617ec3364d4f870e1cd26a6c3150c7a1c6a6a5c3e909b9352639180d30a65351e06b80d91a8b14cc3914d438e221c8c06b872c9a831ac43e086ae9a7f09143944d3d8cfe0cac38e4d3b96fa2e32654cca9157934e66548aba9a6f32a455c4d3599522ada674cce9132534ce67489909a6333a44c74d2f99d22632696cce9131534ae674898899b7336c4904cd799ae2432694ccd71215349e66b89089a4b335c4834d2399ae2412652cca511cd348665288e49a3f32944714d1d994a238268dcca511bd336666c88d699ab335445e4d1999aa22ea668ccd11111345e668888699cf339c4374d1599ce21b25cfcb9f10bd344e5cf885c9947328c4274d1199462132666cccd107d3386670882c9a1f33844154ccb9996206a686cccb1031334e66987f09a17334c3f74cc999921f7a684ccc90fb9341e5bf87c89a0b1cc43674d038e621a62680c731099d33fe392821899fb1c5c00a8743002d33ee29c872299f3007c38b4cf78e420d1408f8177037933d633b86b299e719dc3554cf18d0e1ab2677c2d117aa0b52676c729040a)) (q (ReplayFast.packedGroup 6 0x1372792c71b1996125c6138f249e63097438d86651d1a17ec72f4e718e3233741e78e709e5f31fc64e4f2d829e1c6a795cc2b19393ca631a872a9e4f113422584510e2e1c6c027814c9e4b323c64e4f238e6a0d143904ef98e3a12fc77c4f2199ba332a78fc4bb09c533661d687169a13066433b871c99930b543964cdf89c61c72652c71d09c6137425e867b1c11332e249871a99c31c6c23984989cdf1c6473780bd180f02ac64b4ccf999e227266dccdb19af335c6038cd119ce2e7c6518ccd19c2332c66988050ffe329447c88eb1a2e024443f4c07980e335465288f919be2272603cca511f6348446488d4999f333c6038d17113d333e6678cd3100a332c6708ccd19462e7c6738c071109334e6698cc91a0e1f1c3e28d090fae1d143ec4ca5994a232466c4f1d9e3a1c6c4cb84ad13293c764ca8165132d3c6e78d87211e3a1c8c50e81d914353c6e78d8735143a148450d4f1d943a395c50d4f1b943a394450d4f1995a232bc5694f178e5a1c6457d82a915f13c5658f8cb516413c4e598860b165d3c4659b8cb916713c3678687211e221ccc5b48d6516cd3c465b38b691e1a3c3e36387209e1b2da47178b669d7b2d5c5ac8ebd0cf21cca785cb5d1ae22d7a769c77d030d3b4615382a91ced3c2638c80d91912324c7848ed11cee35b41548ed30e393bb61f18c989813303c60487389da71c64769871b1cf232246478e350afe05943958057016e05ec0aa4ed18e3639e438c8c89191e3b4471a857f02ca1cac02b8eec9e0b3c1438c4f099912323c7834f05817602dc3b28f049e0f181c3374f0585a20b546778bcd17ca325a781c01b0e9a0062780c3451c2d3bfe08280fb0e6d3bf6524854314953b4e0e181cf1da53bee3948c991b161ab4628855697bb1c7c5ef8bdd03113be61f284de9def13b438f4bf78e4210442628dd29deb07fc3914ed1838e074c7694edd8e42143476e4e9199663262772c4c102e61c7a778c4e30e393a265ba8b769d8732246478c931c4219a476187191d121c8c255871b03a6073c3998d690cee1c7261bc0a10156354a744c1c103963b4e390847b0e353b0e76187189dbb12ec6e94ebd96ae34f45ac4c958e6a385c76087230a4607fa770c1bd0e413b0e6478c891c4219a433780d91d861c6c0b28e791dc2325464986070e521e5412a872b1d7a3b7433b86750cf21a7c38e8ed301c23a2438b81550a5239ec66e8eb1055215dc16b854f05620adc74780bd04da061c5db8c969dbb3b7406c8ebd191e3224710866f0c0e1ca43ca8ee119261b9415482d704aa1cac2e28d69192a096c12986691d861c6c0b28e790f66182c61b8cb918ca3a0c74480e10e2e14a40a9815506220d8c1ae8cdd008e15dc2a7818d0e3e385c15b82c11d1e3bc405e8de11dca326c7328e911ba605bc25d81869dbb036475e8c8f1912388433786070e521e547708c930dca0aa416b82550e5617142e18d69192a096c12986691d861c6c0b28e790f66182c61b8cb90e3a3b7c76e87230a523b4475882c11dea038c07380df01ca35fc38b84dd193638446cc8cdd008e15dc01b8095032a153c120810b172a1c7c5fb8737097605740f287209deb0b0439482550e56096c12987950e3639e47108c89192a32e4632815302aa0c4466e804f008e15dc38b854f1de2326c5fe803702293bce26284bf1dc61c7a768c71d1cd6326425f8ed09cd71a3c768c1950e3d3af664a8c891c42323c33786070e520954395866901b23b0c38d81651cf23b843d98c3719263af42948ed106be0e2c7358153029e1cd4758871701c2039c74386850d3e1c742e185c519320f9c26e4ed19912324c6b6819d0e393af638d816518221c8c25b8393097235a41d18ebd0856308c2114ec39912323c649847b095a12ac39087231d8607fc0cc83931ada1c72770c0d9191e3224710866919261ccc770871b08f612b425587211da21c8a770cee1033a1c725fec0f501e21cda778c7291de209045fe81149de308c4086802f0e6e0c640ae838305e13bbe0aa8e1101c2039c67284e29ddb0c4c0a74ee1991e32247108669192630dc33787b30e6612340b28edd0e4614a43058c110c0e1ca43ca825504a6096c7708e7901b2323c6498ee917a612ec775c1950e3d3ba670b81950e3d2f4e39087290e660a9c1c5834505ae0db41b782b705823b8c38f84c1037a06dc0f280a31cca1cdc5e98bcf005e3844120814517320452771c72103c205cc0de4ee18e663b841c58ee29dcf137c1d384e09dcb1cac1538e11017a33740278e87014215dc38b8e671886153c6f04ee181b21ccc15382d70e5639e46448c9519263b841b78ee3056e0d146e98ee51d0605f40bf8e6f0e2e05547338cdd195e378460fc54f0aed3b963998ee11dca307c39584e309be039c33e815519ba013c74385770e2e31642a785c90b960e842138425012602f40508dda9dcb1cac6728e11017a33740278e87014215dc38b8c450a9e376a771cc8f1926385c0ca871e9dc3060469e8edf89be138467287b11b2d3b7606c8c110a620e4c0ff84b70f1e12e438f83a31d8610ac390851f0976374c60f84229db703dc0838c9a9c4309647104ed99d5e0a343554eaf87223aba76bc71f0d4210042764ed58c1219b2760cec10e693b4e38d80eb009e0552768c3931d8607fa767c92308c62492735c71b1cd6) (q (ReplayFast.packedGroup 6 0x3482666cccd1135339e5b98b769a171f5c6854cc78fae331a7c9c7d9198d3c5678a8b429edb3db47c94d2b9eda2c3a7cacf6d16113c6678c8b069f273c645854ccd999a2212668cccd19a13c365b28f0c9e172d447854f6596323d927c0cb171ec93dae5648f6a99532ac46544f7f955e32a269ccaad1a713d7e5558d389a6f2aa469b4f87954e34da69acaa51a693c6e5518d34997f32fc5304d119a22294265fcd11149932ee51c8cba998b28dc6624cc3946a330a660ca3319813e167c28cbe997b28bc65f4d119a2232f27c2cd1114613dce5058f729ee328247b94f75940e3dd27b7ca051ee93dde5018f769ebb28047bb4f8993fe3e227c5c9fd1f1137b66f68f8a9f0727e47c54d119a223e0a6f6cd1113f53de64f18f789be727847bc4f7b93be3dea6f8c9dd1ef53df64ed8f7c9b5327647be4f8f93ae3e3a7c8c9d51f1d379e6f38f909f1b27447c84d119a223e326f3c9d31a2334444dd4de5937e344668889a89e2f34444d64ce9930233a27b4c98319d134ce4bf8d329ecf25f46994d3192f634c26f5c9791a6134be4bb8d2e9a5b25d46974def9bde34b278ec9711a5934466888f1c9bdf25cc688cd1112a93c4e4ac8d119a2224f27b1c9411a2334444934f119256344668889149a4b344448c4d2991ee34a2693c8f51a4d3d867b08d249a4723c46924d119a22348a7b0cd1111e5348646a8d209a3f234c68f4d1d91a2347a75bceb71a39346e4668d1c9a23344468d4eb7919e344668888b0999f344445a4cd199a2333a68bcd17199d344644c8d111105334e6698eb69a772de469d4ebd96f634ea685c7c51a15331e3e38d0a9e173c2c6638ebc9ecb3d947b04f159e2a3c427b2cf651ec53c5678a8f129ecb3d946f74f159e2a37aa7b2cb1d1ec93c5658d8f149ed73dac7b34f6d9eda3da278ccf191e2d3dae7b58de49edb3db46f34f199e3236a27b5cf6b15d93db67b68aea9e333c645744f6b9ed637c27b6cf6d1be53c6678c8dec9ed72b3c7b54f6d959a3db278ccacb1e3132f65168cbc9ee73dcc7ae4f759eea3dba7bbcf771ee13e267c48f849f173e2c78d4f839f0627dc7c34f8d939e3e32674cce91ebd34ce6998f7e9a6334c47c04d2f9a5e3e4a696cd2d1f293c7678e896f1a55348e4778d229a37232c68d4ccd999a339a688cd111a2933366668b9e9a2334446894ccd999a328a688cd11107a343c4018d0c9a17342c68387da9c5f38bc7874d3d8cf234f43994eef9dde1c6a76fcedf0e393a6613e8e989d3b09f474e4f059e0a1cb27a6c4591e9938ce2108e329cab108472a4e539ca61c62762c2cf1d89397e72f871a9ceb39d43964de99bd21cb26ecc3931bb1357e3b98d5e9e9f18dc7a74e9f9d3e1cb26d3ccb51b4d38660278e189c87390c3914da3995e368a773cee70e393abe757872c9b87370c3914de1995e37826d5cdab0e353c0e7818716987330e46044ed39da61c726facdf519f140760df8720a03706e43905019995a037280bc1b50e4140560c4871ea027142c39050118a6e1c8a653cca70949403e24c871aa01b125438d500b892e1c6a804c53b0e45401e29a8722a00b140c39050038a0a1c82800c14d0e353ffe11f87289ffb1bd439a4ffb802e1c5a7fcc4e90e3d3fde28487209feb13c438f4ff389de1c7a7f8c4eb0e3d3fbe270871c9fdb137c38e4feb8db61cca650cca107913fa665985c09fcf32e43104fe5995a10fa7f1ccab07c1338e0408ce29fc332dc2fc4fdf9962167a7eec5590e513f6e2bb872a9fb315e43954fd78ab61ca27eaccb50bc93f4e1d587169fa3061c38e4d039ae2340a7e7c1530e353f360a8871a9f97055438d4fc982961c6a7e3c49b0e353f161d987169f870ebc38b4cef99de1cb27e0c0bb0e313efe26e871c9f7b02f438c4fbb817e1c627dcc2d10e593ede657826c9f6b0b643964fb381721c627d8c01d0e2d3ebe00a87169f5b155c3944fab8aaa1ca2795cc8f1e55355e0948d569f5305a4265871e9f4f1c846158c2d0a113e9639183130e3612ac38885389f4719ec7d0c6010d6530ee61d864d0e713e7e2b9872a9acb38bc6b287209f3b194432987389e5731fc7954f9b996e0bc27cccca702b93e5e23d862d0939334e66988049e3b3c744cc4f959e3a266a7c9cf1d13393e464f289e89f1f27944f54f8d93ca279a7c5ca0d14213e265068a129f0f28345074f1b9e3628827c2cf1b14453e0e78d8a1e9e333c6456a4f179e2e2bf278acf1516453c4e7898b329e233c4459d4f819e3a267a7bfcf1d13413df64f289ec9ef727944f74f7993ca27c27bbca0d14293dd65068a169ee7283450c4f719e3628927b7cf1b144d3db678c8ad69ed73c6456c4f699e2e2bfa7b3cf1716013d9678a8b249ec73c4c59a4f619e222cf27afcf1d13453d7678d8a289e1b3c345b54cd799ae247a75ecebd16b53c2e7858b6099b7336c49c4f5b890211dc64e4f599d620b0c37f4f5789623cf27aacd5b0e353d4e18b831b19353d4638d86390c6a356c0a64f4f8e3618e431a8d5b02953d362a286330bc93d2e66e8d4d028a37f66fe871a9e930e6c1cc87389e8f1c6c02b831302953d1673281ba9e871c6414f80a701793d0631b8f3f8956199279ec44d08961c5c38d804f1acd3cee22e844919393ce6148872c9e6f2e9439b4dd58c12375279ac6870d653cce38e84e11836) (ReplayFast.packedGroup 6 0x117484a8e211ac2301438d87111b9e3f3c8468d570c16181c2fd903b0e52418c64e871f0f2a3a3473081911c5a1924323811519f60dec1189053211542566b087190e36015c39587110e5a0a9c6b28fb921221cd47048c9521061c7c82887291d020644849cdd70e4142463968719054e332438d87111aca0d141bd837f21220c5482887291cea02845db8bb31dba40543bf871ea1230d143908cc906fe0dec7dc8c050e361c446e78fcf1c4a355c394903b1cea1c7c847ce612111412e719871708ba11243888c0d08421cb438c82a71c22107c20e816102ca057c09f8cfb1b9e40f48258f230e3e39847498f390b5238b47dc87291c4242342fd9063193a3a34704873506f6422a846cc850d653a4e791903d0e321cb41538e1100ae1cac3888fbd1a82384c6e08d710e52189484587351c1214447468e930e41422e38c872d054e384402b872b0c4a012c7de8b9b19ba0d147288721211239d4746904d1d86094c3ca8645191a0e942a78e2d20ea2ef47db87370652327c76f8ca18e7213dc6505089976e2ecc80a5087805e1cda842c6830bfe1ab25e4c62d08f636ba762c47b193940ee3908d651e4640ea606c72d1aca0e2c39a8c0d09561c6c7198717089211747048e17032a1c7a606c72d07161cd438483930e320a9c2108fbd17d2384420f841d19f636f481e904b0a221c7c730872103c606bc04f8c0d1c66014438d872b088a115471d863b1c1238842bf8ecd0e523b1401a8fb51c162f741058c96981b1cb438c82a71f7a027c0d881af07260e2c39a8dbd0e3e33ec0f1835506a62fa47088d610e2e112422e84531c121c6c8308fcf0e56420c3348e351aa219b47668e210e5232747628fb5181a2f7464b4c0d8e2e114c38d815f0e561c641538e1100961cd422e84491c120fa438f8fbd035e06340548099173633746b28caf1f6e153c6068edf1792102c35285a31ae639f460e8fe38b9e3262606c7350e2e11742248e0907d2359426a869f1cfa173c2e882bf19321cdc64f8c0d1ae60ffc7f14bc982be35046b8901502223ffc5e48b950e6d420e3de90630bf6199a71cc6070d5a0e2c39a90470d0638e25ebd04b1e46144438f87211cc235dc0d78bdd1c5a2f5c5ec9014a1031cb438c82a7006a09f438890750e6a382471d8e211f723ed41aa8bdb1c2a18ec2bf8ecd1ffd41d639687a920e9417e6ab905f193141fe75886a50cdd411e1c9904719f52f363968719054e3ee478281391d3141763968d4120ce41746b88e8d17563ee46778bcd192d41f6017907b857e0b1439b50799516158c544505b94da29a4686905aa0ef33241bf9072a0eb399c7165073999239d41bd8baaa0e31ca439687191f823c148008bad174a094c3ca8e2d05823a3c73387371dbe2f4401784c71b8a2e5480a506f8bf641b634186b2a0d7065c38f50699aae40ea833c5fb20cb1a0c35b4bab97622eac80a5063809e015c39587170c4a3cea830c71900ae3d1c8229000a0bf1054801505d8e32190c7048f3b18521c5c03d8edea0b72a0453e8a9715263d7c82ccf87158e2b146838f95162a3e02827c72d209e1c62791c50d0a2a3c8a82bc5fb0cda415663d86ac981b1cac6b28e591fb615ec39c8c0d181e40147f383451c121cd2829cf9b022e326a828c72d0e32181c332904f9c4215fc6ad8f04a09b38847468255191a3f6a825c34106921cd4824c5110e41411e3038e350de21ab2822c13103623f02821c7290e5a3a6438c82a71f6a382c7ff8bd117b63a5a820cbd1192d40fe2478fc8a07b14642878f22a07712ec7fb50399f9e055c2298d94a06f3e7c7ed8c3f18aa326281ac785022940ce01a87169f570f047d550318afe3eaa817c71f1fea3fe425d86871e4533c639a8e170cb633c276cc72d0f2a33241448f391aca3b64356867d1b9e35c409c901919360bd408a82331cd63e6c64c8e0306fa1cd42e78e72a05b01bc03e8c96999b168c64c4eb78e5a399c7b0cd531c59333e53b8a909bdf29dc5464f17949e297a688cd1114c932f65278a649bdb37b465e4f839f0632f27c7c9bd1f1d3e364de8f8c9e3b3c744d54de5927e255a7b1cf6312b9379e49f895c9f0b245c4944d259a4a24ba691c917125d346e68d8d22997f32fc688cd111f0a37b66f68de71bca3c5c6f78f139e263d8e7888f629dbf3b7c38c4f119e2234966928ccf1ec13d363018f4c999f333c75b4e479c8e1cca669ccd31999345e6698d1699a3334c6684f0f99a63c3a65fccd3197d34466698d109f0b334c7c24ded99a637b26f3ccd31bcd37966698de49e2f334c78b4def99a637ba789ccd31e253d8e6698f629e23334c7884d2599a634927b0ccd31ec13ade6698eb6999f334c667502b8ba616c2814c6570911409e34e869aa04b1a742d750238da61b42810c1eb0591407e19a821c98130cd40444cd586a2086a668ccd119a93c3e66888b69a2f345c7874ccd999a22ca787cccd1171333e6668cce9e1b3c345b84f0b969a3c2a695cb4b1e153d967b28b449f033e045a24f6b9ed634aa683cf6b161932a654e8ca89eff2a747bf4d0d95363dfa687ca711509328e5378a849ee729c45434cbb997629627bccf791ee53dc67bc8f709be737cc7b84d13936a271a5cfc9b5139133a64b38ce89a2b25a46744f6992d23da266dccdb129d348666d894c99ab33546904d199a32)))) (q (q (ReplayFast.packedGroup 6 0x420c39087191ac23a5c38d8c0d06223f240278717089232d46b290630e6a38248258e1703221c7a831c4210e5a1c641538c0d0e223a5c749871b1ac20c4481c8dcf1f922e74027871708923d1c395903105f64174841804b19ba32d41bd82bd05820dfc8398e210f2a42342fd9063193a39e4826903b0a9e1c7c6ef8e4520eb0c9483a90891756394a839c72d0e320a9c82e837f05820af41bd87111f7239d479c8dc11cf240ec38f8e4520e642247de508388421cb438c82a71d26358474b8f470e561c6c60683111f92013c38b903120ba2f8c17d8449009640e45ce8dcf0e2232d46b28345036206a408c87351ca6382470b871f210614a473982bf058a41ec7228ea6a0bb1cb471687951991420e38f8719009e1c5c2248e090e5a420c7468fb91e721dfc82e4e938e22303465a872d0e320e2c39a8e9308a611142558e3b0e2e41c471c8e211d961c843948e81006a0bec1068e0a9d271cb41c5873506aa3a5c6068cb51ac21c646b2871b1f92013c38b84491c12385c0ca871e9d2f1c446068cb50e5a1c641538421096a3a5c3908e9308a6111438b9071190a337402780510e5618ec5e48d6f212a17ec79c86651c423ee2642cecb17d21c443968719054e108472a8f05175a01f48168e2121021ca430385a9190a1ab2838c38b0726412c39a4e939d2e1c8425a8711181a32d46b0872d0e320a9c210871b062205840b1815f19f6412c79187350f5239446e78e930e2e013c741907118523b7a749c72d0e320a9c606871b062212d474b872102c2412c39a87a91b9e1c4467d8e511e461c7c81e815f02c632d46b0841f08421074224907119ba011c02b872b20623a4c71082530f2a423471685fb06f60b048318c9d0e6e39143348ec3209a327c845817f0c8a32341d28ca11dcd3a4e72887a91e461c7c3968719054e3ee46648e751e720dec15e82c11c8a2eac74950718e5a1c6415387a91b9e1c7c38d8711084239547e08f05200238845d2908d0c16181c39482530f2a38b41bd8bbd1c8a41c274bc4b50e22303465a872d0e320a9c21083450e6a3a5c63e8453088a38ec38b8e211d963ee478281b3036206ac74c80510e5215fc3954c7d9d2e0d1439a84b50e22303465a8d610e5a1c6415384210e360c440b0904520c2412c6de90010e561c7c0278d770e2e11248188e091d32420c5cdce8d1f713a5e1a28735096a1c446068cb51ac21cb4210835306aa0e4c8258dbd0e3e35dc74b8453088a1c5c71c872905f608346ef4e398b5238e2765c72d0e320a9c2108ecb1ca53a5e1a28735196a35843968719054e1c6c830816302be41143959001009e011c38b84492062382417d8e992106377c7468e3504123ed474b82b9056a2f6c39b802f1ffd412e288904a981b1cb438c82a70842024c7de8e11181a2e6c22987171c663374255871908a61c5c028872b0c7636bc22a84450e5a107c210841d18fa388461d8735068a1c845e48d6f186e065c38f4c37868a1c84396839117d21c6415384211aca3c8c76e84bb17ee30dc20a80a11d6e32bc6e88e8b1932082c34b872909e617f4795866a98771c24704866898fb18ec6d7872d07220a9c7578fb919de1ca479c82850afe39943908bc908f235bc2fe866b18fa30ec1de8fac97371cb46068719054e10840498fbd1c222e6c6b0871b1c66015c02587170892117464a8e211cc630146c7909b032e1c7a84dc72d1c420a9c5f483911ec235947918edd186e02847168bc717fa40d480f8dd11d6e325c39a82bb0e123824739501f8e561c5c2a7823719fe097c80f82629b1f1c6c6b2834503621cd47e787091c120c54334866f0a521a9c7584e638e32015c395842102c2059409f8e631b1e065c38f4d8f8e5a0e441538d651e463b7467d8c3701421c2438787351b1e41d2731c72d07222fa41538345013e1cd43848e0919f619a45eb86351b1e325a64ac7190e5a0e441538421051e3ee27b0c72d177a025c7b0504b8e0e33ea606c4210e5a1c6415380931c2233747de8c0d0e22412c22984ab0e2e38cc028872b0c7636bc64a8fb91e623b0c3948d6f20ab181c2d490551cc5325631d8f39192a415c6b74c958c7636bc5e48c8f0e423a04774c7290c0e15fc3385095a0ae35ba825c711012630342108d61083e10746b2871b1c661c5c224845d209642547748eff0e6a382464a81950e3d3bfe3968719054e108438d8e330e2e384402b872b20621e547168529180a3ef46b2834521320adc1bd837f1dfe41d4657909b06ba0d646ed8237046a045284dc3450e421c6c7e78d572076426a818c7290b5240c284dc1950e3d426639087111cc23b6c38f84bb20763fcc76190978d1a3272774c41d0842107c0498c0d0e3638cc38b8d610e5a1c641538fbd1c22412c84a8529180a015c395871117d235947dc8cc919de3ce48188e810506325c0508edd1ba61c7c26a8e611a821aac6b8865b1dfe0dfc77450318e52150430383c120613bfe0508edd21112ff65fe8eff1935425622e84490e321cb41538e110e36015c39587111f7a425471090970e6a38248418668a12f1cb438c82a71f7a3844224845d212a38846b08c050e36015c395871119ba0d1484b835d06b20c5482886650e5217ec3ca8c9d1c5a3b0c826837b056e0dfc81d854b0a9e1c7c8478ddaa12f0d14390872d0e320a9c7de8e110892) (q (ReplayFast.packedGroup 6 0x32dc2fd86830c9638ec71c8c9b0d5a39f4710872905f6080c79c8e0b20fa3ed2636c72d072612ac6de871f0e320a9c6e58cfb03c6107c210841d1caa3f046e387290b520f0430390471c261ab463686f11c7238f4710857d1c6e3d24009854919b137fe1e78dfea08b303439683931daa12ac1a287351b7a1c7c1f48e5b0e320a9c6e58cfb03c640f48258349083e108420e8d65208a06c46ef8cdd009e015c395818d0c7640c47938fbf1de2354424e8e810cfa30c46ba8c3b1c1238842bd866d1d9a3ed46ed87390d3e0e5c73e8fe38ba23f8a6efc4210e5a1c6415383930956412c6de871f1b9633ec0f183e91cb6411420f841d1caa377c82187291c7232d433d8f4ca0871c6472a872d072612ac6de871f07d2396c1538dcb19f6078c82584211b8e18ec7938c3b1c7238247108ecd006e410a6efc3e90e5a0e4c6de871f19f6078c38c82a71bbe1ca481885a90782181c82386ad09221bc471e8e210afa38dc7a480131f89377e38c871f1cb6377c6e3c72d1d021c7c39582551f6a38dc5e882031cca39845ee4ddf8c760f3c24e8c3102fe3bc2822cfc10276407276ac72d0e320a9c210871b1daa1c5c0278f2c9dab10843968719054e1c6c6cc83451b961cd41a98349181a107c20e8d651e5a3374027804b008e015c39590311e4e3b5429484b5094e41140d880b51d023f3c06f80e101ca3efc7788c9b0cfa377c65b8e09193a385c7398eb10c4a1c7c626869f1b8e19bc60e8e211932173c7da5045894e12d429487190e36015c3958f272062011c025804f19ba108439682a71b321cd46e5841f083a394c8228e091c2e39cc758871f189a1a0c64e86251b8e303c7e781271fce158472c83bb072e3b1c2a58c98981f1c7c72d871b1afe038409a867d1de2307464c85611fce14046074dc78c4a1c6c71f8fd31f8a153c01c83bb1cb23f9c0938ec31f9e037c07080e520c23bc464d8ddb1b8e140474c8221045607740ef8736a08b129c2948735083e10748228c3507360e741cc8f4909ca3e7433e8e731d6231342e68c98a08b1c640278cdd081a3f1276acc0d0e5a1c6438d8421054e0d1439a8d991daa3cb402b872b1e4e40c40278cdd1b960e4c1a983491aca41146de8cfb209606c40d780b51d021c7c81e818d1de2377c7578c0f081a3f12607cc1d181e3404243902909a1377e6569061186a3f4c7e28ddf0a9e03947db8e929bbf41847e98fc50a9e3edc6ef8e939d263ad4732506185f60bd464d4ddb9fa6153c7ab4f03969219545a350459ca63034396871900ae1cac7939031009e337421082a71b320e4c1a983450e6a372c1a58349083e10746b28dbd19f6412c38f903d03c6396c80e81350262049c08f90451d5e30d41cd839d07323d2477884e51f3a15ec03f8e9b0cfa199c6588c990d3e173473e4eaf883e10747048eaf1876199c312904f8bf63272757ce090f7a354464e8fe70ad639641dd8ec6a08b3f4c7e2854f007241146b0cc9b1cc20bd408a4e9380720f046e2504585f6377a793c67b1b0f18046c34ca7985e0e6c61983991e923e746534f579c7e3f1401c8e0a9dab1c6c6e58719077e12bc304846f1e5a013c76a4f2d8e363f040d890010ef63cb276ac60919ba015c7638fc50e5615346178e091daa3cf63de86669bb31cb464b8d53057638b274bc71b1d2e1c62606c4210e5a303438c82a708961c6c6ec8391089a1c5c0278f051c6601bc7658be900fa3adc39a844b0e361c6415387071e7a0c547108dd49e7b112c38d87191e7a3d5c79390450e4207dc8254dd9981a113438b871908961c6c210872d054e013c22784411bb23c1430484af0e2238848468dd5062a373a6ecc44b0e361c6415383551bb23cf479390450e4130366068e9305f20c746b084211d5e114c22287171d96413c395830f1b4f084c6ef504f8e321cb425587110c76413c7108da70e52181c3324da797d21c5c18e872d072232d41538289006a083482e8da71c763c0c1ae8735176a0adc75b902d195e376a827c72d07220a9c19f8fb89d5f1c446068e9305f20c7439683911ac21c6415384210e360c446ef8dcd1d5e1c5c6d38213009e1ca43958e1d0c0e413c31a86649d5f30346b08e9305f20c7438d83111bbe1cb42108eaf1c4241843958255042a1ca430385a91f5541866b08c0d196a3a4c38d83110e5a1c641538391063a37348308dcf084236646b2863520623acc144905d1cde41aa757c72d07221c641538eaf1e0a40c46ad50618e361cb438c82a7084235941a290610e5618d475987171d2f3b2c02781b120013ace39a87110e5a1c641538421089240c47048eaf1c423a3433785291d653a4e6068cb51ac21cb438c82a708421c447498e9708a6111425587171d962fa46428cdd00a21cac31d8ee9009e36bc390847b1ade4154394803505f608347988f031c1633bc5da8283192d3ba639682a7068a1cd47048ee90e5a3a045cd4c858956321274bce931d2e1c446068cb51ac21cb438c82a70842359438d8f47062240e43958fc9173a013c0258717089240c417d905d2106418c29490730e6a382470b8e730e3e0afc1628e45006e0452839c4210e5a1c64153905d05f60c446e78d991aca0dec15e82c106fe41cc3ca8e6f0e3e391408a823720ea377a737c2b70e421c641538edd09763fb47478e6f064e39e61048fb6a0c7) (ReplayFast.packedGroup 6 0x3ba6210872d0e320a9c76a83550e220c54828872920ba0c4c3958c0d062230047938ee90c163b348308665195a037c7108e091f723c1439a8f39029204fc023804b179a0b0484882bd20ae2ff47298c9d20ee323c81d4ee9981a3b54189872b1e4e10843968719054e0d54388831520a21ca482e83111b3230047748149028204f40a383cf1f823c1424e8e2104b63a34761866518e632742398c310e42337c0518e83194d3ba66068ed506261cac79384210e5a1c6415383550e220c54828872920ba2f8c1888d99180235947748cdd1e9604fc09c8e19008e012c5e68721194e3ee46778fe505063ef464b909101421cd476e904b03221c7a653c72d1c42094c6538dd50e6a0b041bf837d17fa3e647544fe5a0ba2f8c3968fb919de0a0c64b80711de212ec38f8e6120ee1cd40c8904a979b3b5438c8c0d1c3204fc7a58cdd06261cac79384210e5a0a9c1aa8711062a4144394905d17c60c446cc8c011aca0d1439a8bcd194f1cb420f841d1c423a346538dd51876194c3288f23195a3d2438f8ce99f8a00e46b04bcd8e6a1cb438c82a7062a41443948fb91d3a3bc481e871f1aee2f340c8904a9dd325b46068ed506261cac7938ea508421cb438c82a706aa1c4418a90510e52417453a8a9f169e2d041888d9916c634ec1ae8b6f11d62c44464841f083a359472a8fc11e0a38847468ac10cca37546398ee90e4227cc6748735209630ec32986510a2205847d384c31e923f946ab8eee99d3244c66b893b1a420b2c572825b177a30046f18e8f07020df44db8ef11d122d1c26184c709763c3464e89a50e3e27346958ec3191a39844a98a8b124633a449a81911a2625245158cfb1be6258c27b8cbb1ece22bc4d98d19138a34a46f8891d1ede24c4662894514ae257c6878deb1a1a26c44e18da91eba330c52a8a6d15022a5c7af8ac71a0e3e0458a8f95158a3e1c5498a7d14ce297452d8231045a326c06f81150266057c80c8ba11d453ba618a872d0e320a9c38883551e0a388433290510e523a3412d825320ba0b2c7e08bbd06261cac7938311180235941a281b1035e028c0d58ee90e6a2ff465686530caa194464d8f491fa63bbc7cc903d0e6e2f74017822b1cca2f446e24ca78e5a107c20e8e211d1a199461d8dd50ca2182c6568ca71f8a0ffc01c8d61022a3b6c8174fd382be3f4c39b8d91006a08ac6ee4fd382be1cdc64f802f04561ce46ee83cb0a9e3f4a76ac72d0e320a9c76a83911d72303421084ab1b9e381a763c72d0e320a9c21082890e520f047638e551f822fa45d68d529c0f1c6438d8d99033e3efa75cc72d1daa0e446068719054e3ae438b8e191caa373c6e34eb99d721c6c3968ed50722303438c82a708420fa46ff8e070e5637343878637199633747828e2104aa1ca43038f409d731cb438c82a71daa10846068d990e5a0e441538dcf033e3efa823cb031fc62c12763ccdd00ae013c763508181c23f2276ac72d0e320a9c76a8dcf181a420482387210e5a1c641538ed51b9e30341f484e509763ae47df4c4d8d5631d43584ec79d8e15043954eb9831a1c7a76ad0470e4230343968719054e10846b2838b20e21cd42978529095612d438d8d991daa19ec33e8eb91de2130c2628e091ce63ac46268683193232742e78c5d20063b0c7da8f0905161ca275cc67b0e361cd439084d901c23fdc7e78485090632747048eb89dab1c64255871b1b323efc27284bb031a1c7a823d04709563b526e5c5c30c821b9276ad0470e5a1c641538ed51b9e372c1a58345181a10846b2871b1b323a5c0b28fbf09ca1c5c0b68e5b0e523cb4070905d1d3a012c02380571f9e3ee439581b10352094c7938e53207a01fc7228e9aa08f1cb438c82a71daa373c1a287351b960d2c6068421208e396c3948bd921031c5c70c908097b30fa47df8bd909c9396e2d48e1297b31cb474e8fb91c420954395863b1e4e0f3c24e8c311875420672a8dc799ca01ec7df4e978e3236647418fbea08f1c6c823871701c63a5a823c4210e5a1c64153871b1b323b546e78345181a359479680570e563c9c7df84e5207a063438f4e458e3e0ae47228bdc9d731a0c758503d8e6a385c25e8e089dab0d1439a872d0e320a9c6e5834b0692303421083931daa12ac6de8cfb0e3e078c81e87171d9638640d78e5519ca01ec8168fbf1de219ec75c90470e320d2c816807d013e06bc70c84ab06921cb41538dc7210218ec618900e9d731c641a5872d1c3239548168ecb035e0e4c25583450e6a36f438f82a71b9633ec0f1834908423ae4823c7290b52181c82386ad0c7635c4378872b1c7a388471b82131cc22f7480a8bd91f693ae63968719054e372c1a2873509560e4c67d8e191d9606c4071815702be058c72a8ce500f63bc41a5902d00fa026404f80a3035e36f438f81e30692107c210841d1d02371c840863b195a30c4830849d079a411c75c82531d1a1cdc64f8f9ca08f16a4823503d8e5a0e4c76a84ab068a1cd46de871f0e320a9c6e58cfb03c640f48258353069230342108d6507d2396c8228dff0e5631b466e8051009a01246658fc70c6641f480e80b51eae1ca471f8c331c713d5e31386330e6a1cb41538e8104aa3d5c71d8e09193a197c34186ad1cfa102c74f8ec71cca081c6f04f57995a30cc8308f57040e3f4a83ec72d0e6a04b47ad812b08ee))) (q (ReplayFast.packedGroup 6 0x3847a74ea38d661eec3584e4d855a3932683c68d0d5934362628feca1230be48484d81897a323a62dcc5b0dd21bbc6c04d19825a406a7a9cf531ab1412e52e879314b536ae5248217149540068008dab023e326a7f2ca8b0f2e2a22647c735193a38243498eb09ca729242a48a4aa1230bcc64d4bcd94ba08a452d4ecd897a32725ebccdd20ee384276cced90e65342e1fa8ce2998f331c1cf8d0a9aab35547ad502d9c1219b2797c0470146389a7d3cfa71e5d3ba643f83f511013b6635e8e6ca0ef171c38c872d1dd70a943955059997a29fc54c8f5f1e2e29ec54a9058a0a7114c38b4ba5996232627cdc5fb0cdd38fe2fd868d0d653e76315863f19393a461fd8e91192d355e2338d5698ff1c8463f8f2b193a13348094c9f8d7232725eec9251db6248a777cb03160a0acc15d8c969aaf119464e4c3596923d4c5a34ea783421c8a6cbc3e71b2d3e666958f0c99e3380c6954ce99492081c5254cad92a6049c4a84ebb8d8618a46b44ed79836305477b4eff82ca1c6a6bfc7191cca3ef26cccd990e312ebe2428483193934fe69f872899db00d46764be38c122f8a82fc1fb1a8936561f48d950e312fde3ff803910013e964d28ee5134d329e5458a89194e157c39c4e039692380c5a34be38c16181c5e980370e514266492810312452f4e3bf8114a083038407380e31f7e0fa438b4e79864a39e27ffc7291ffe382c11290409bb31c6c0918dd8a07b38843324ec582121cda670d00f19c23b12747c8af015222b2653ca8b0ad22a226f4c7350e221a1c70b865b0d653b1e38e878d1fa140c66148c271fed30066148c251fe53cf679e866c975b181c7a04ff99c42095433286070e5137e63038df8985b30b47fc4f058e5a1c6402b82551e09376602390009bfb37f40ce871c9d6f1a1c77b4ecb831a1c726ffcdc30e3d40fe66e903e981b17fc3028c9ca0a31a1c38f4eed87d63bb276acf2319f537f63968dfd1c423b546a6905106aa303438c82a7084235943888dff0e2e3b2c70c8be91caa01bc6e3807d1d6e376435486a31b4214a43324dff9daa37f46a68c0d0e5a1c646ff8bad1c323b54606872d1a9a37f46ff8bad1e9604fc1888e210e2237548288c0106261cac81882fd032e1c7c38c82a706aa10841f48ec71c5a2f1c793804702722e9c66e835d06b237a46b28ca70a523a3c7de8f6117fa40d40cf823b1de240f425d8bd29bff1c44710871b095637fc332872b0c0e09543944bad9bfa1cb438c82a71daa0d542108fc117d2414472a8bad1aa638b45e383e91a9a38843888dd51802303420f841d1aca0c44189872b20623c9c12d819f1de23efc35486650cde14a425584b5094e426439a8be31c12130c3904dfd9daa35348288355181a1cb438c82a708423ee47828cdd1c321c5c1f48ec71bf941468288fa509561c6a719c7290bfe1ab46408fac9d2f19ec302853f1fa93e9682885291daa30343968719054e10846b28165062212ac7d287171d96386474b8e3300fa01bc0718be90cf619f464b8fcb196206c43908bf720bd3e968288ed5094e12bc210872d0e320a9c606852f062a0c440b28d990a5214c47d2872b1802107c20e8d6520623c9c5d78e211afe33747a58e191dfe1cd476b903d0e3e06347df8ebb0cde19447048f49195a33a276bc5290a5e139466f818d0e3e3b5c6784eff8e3235fc0238ed518021cb482885290a623e9439590310842303429782a71b320d5418a8f27175e094c12d831120ba388466e8f4b027238647478fbd177a2ff425584af02ca0dfc1be8eff1f3232b439b90611d4d3a3e25781651aca3a3c39a817f1f7e3bc475d903d0cde1c7c7048cad186a33a2747c34506fe0df4747837b05821c847788bfd098e12ec7cc90150e3e1cdc5c7802f203235826bfc72d1daa414429485311f4a1cac8188421181a14bc38c82a71b320d5418a8f27175e096c12987951c42417425384ab095e0c440b28c01083e10746b28e551f82426439a8be30e4235fc7e58d571fee130c0bf8e091f7e3aec3374d7f8e6a03846bf8ef11d76130c704866e97c71cd47e08bbd175a2f8c79384a70956059438c81b1014606bc0d58fcb1dde2ff407180df1afe40f48308c9b17ba325c5e88ebb0cde19543288f990e6e327c017822b1f3a37141e58e3f1e92382275dc65b1d7542665de825b04a638841888315180235941a2837f06fa3a3c1bd87211de2130c26384bb213240547cd860b20c2043c3378fcb174a355c08b90030e6e104c64f87390c9a191464e4f9b84b6094c7cd8fcb022a2e94017823120a61cda7cdc13701be3e6464d8cb71f3632745ca8ec30e6e02948014baf8e5a1c64153835520ba2f8c257831102ca30046b28fb919de3c141418f4b0272325c5d78fbd013e028476e8eea975f1cb41538cef20ba2f8c7dc8283192e32ac02580471c3233746b28baf176201c47df8ef120ee1cd481e871f1cc240646b080391f8a30d47048ebb1db141de82e872d068a0af4160872117fa12ec83b50519daa0d54606872d0e320a9c21090510e363534388900f1996337472a8f0519ca3b0c71086690cca31cc3038601193a1ca4618825519be39c439550519daa0d54606872d0e320a9c2108d65062a0c4438890510e5241745f18ee90e2e3b2c70c8e971c6601f40378f05205a399c71082bb0e6a19945eb869f1b41) (q (ReplayFast.packedGroup 6 0x1ccc3868ed31ad212ac76550958e3a352c33b90950e2d3b4e31b87329cd31ccc31b873318ae1c347f5867720c93b2e33b871d0e1a066467d508b99421cd467685a90e321084399870d21163b2c734871d0956066467d4ecb8e661c3476586370e661c346b6871d033212ac67d4ecb8b521ccc62b86c50d821c8431b8feb1a7a19cc33b8ecb0e3a1c7c0e18ed300f6067c38b8447181a341c64e508b99da10843998529211619dc22a84451f3a315c7234f9d8e6619dc2d487190e1a35a483d8f9d0e56313419f90549cd3114c38b84450e6619dc65987190e1a39a46b48e6d20f63e7483b872b189a31f40288bb1176e3eea734c4450e6619dc659870d18ae1b143608feb0e4235bc6068641189a1adc395868d18fa05c438f4c7d8e5a0e346a98baca0cb067438e4d5b958a3e0283dd07b0e653a1638c82a51d09422e0ce871c99431ccc6508677033a1c7283dc6410b8639da650c4ab194130b638f8687185a3ada806ccdd009e40325d5cbab0e393286399870d194235a435c8feb0e5a1c646f0907b0e4233b42d4842121161cac6ad906518fa1c5c2ff8c0d1ade309c38e81c320e9356e2e286b918ae38bc386872d0e32378439085a90842356c35b8c0d1cd23fbc7df8c3119ca127480781c517ad39a6390871908421c340e18e691ce212746659003185630c46198e831dc23f147288d771fe9356e3738e34a1171ccc386872d0e323784390908b212a1c5c6ad8d4aa1171ccc3868d690d721c646f085a920ca1c5c63e85ff1ade422c38e4c7d8b521c3435b86e71c694196223845920ca40b2650c6370e65422e0e18e84a12b1c646e3805120c541ee399870d0d7a41ec31b8d68a0cb3034832507b89561ccc33b8d5b0e3933b63968729051633b2603c0a1180d2eae7df8f3307da3262839ccdd1f75424e69c8f81158a3e1c69b8fe5151d3a0e38c81cf1d0533b6676872b0e66108439490930c820674839504d84ba3d0266dc7330b86336a7e2c3fd07fe3f1283ace711d06402a839c72d0e321ccc386871d1a9619dc6b687171bc22e7412e8f410c0212ac2fd8e8d2106322c3908d6f1b8e3864831cfbb0ee63842841c6c31a012e763968fb50f3e3ee2849c73319da1cac386864121261c7433b8feb0e6a392c3908d6d0d721c646a5871708422e740e281c1095633ec3768d510cd235bc2b88cca973b1c3433b84ab0e5a1c646f08b9d1c22013c74d8ccb1aa235ba5cec7191b8e35446b750938956424a81cc6850b461ac2849cd5b0e69400e6658789093933b62558cec98b331648014eb79d6e1c7a5cdc6bb1931352e38e867708a6352a676c4210e321ca46ee872d054a09547da879f0e6a1ccc3868ced17361c7433b8fbf19ca0fa438b80511c223eec0fa877321253a16742871897371c6421087291bba1cb415282551f6a1e7c6ad873499db1ccc386872d08421c643948ddd054a09547da879f0e6a33b40fc8dbd1d961c7a816c7331f3a327435c8d6899db114c22a84450e2e33b4305902ca0ab1ccc33b870d0e5a415439a8bad071a396a5d6c72d054a1c347dc8e21175941563998607205938163888e0499db33b43944c859766325a629cff318a63fd25fccbfb17f235626adc199031a36f438f4e6fa0fa1cb26efc87f01022202693cd271bbd3ace4a9847d12a13e065638f6b1f2a3e027d5c68d0e3d33a62618cde9b5736ac67487169f032c547c04eb5924a355c4914d018e3a340464e4e938d161ada7d2c9a5134e3e942638720a05312f47f74d019ade130c7f74eaf862637327f4c5c30ac23fa272cc71f09763fd2821d0431c4d2e5e396827f056e2e5a607c721097635726edc6771bb53d361528e10a0870a8c7324ddb8c1a16a43554d758a2a1c7a694c50d0a221c7c19887349c4338843964e4f9c9e1c6268ac60b06721aaa65fc73306820c246fb4e018e6638046fb4bf78e660d041858df6a0b31cb41588e2ca0fb38847dc4c6d98da41f482c505b98da41f482d4f6da0fa3db2822d04517ee32fa789cbf7208a3c4a788d04517ee3c42690cd211a293da66908f6899a72fdc6694d1797ee345a7b1cbf7208a3d8a692cbf71a49348e8228d2299a333446944f0f97ee3c3a688d04517ee34427b5d07d1ed53d966368f649f0b41147c24f8198da3e0278acc6d1e293e5683e8f949e3341f478c4ded97ee41146f64ddfa08a246a66cd0451239335e66b89369e530a947948de185520a9c7f54eeb8b0615fc7758fb898b3316464c4e699f52059c734871f0d0e3a2c77b4e7d8c6e35347e44e519ca21cd428a85110e3e35dc390502d8c6e40b26bccd790e3d38ee2d1868f1a8139262fd868b1c9138e602882ad1c2137be39a86871ff934d6545856715112e8e7fd8cfd17461cda78dcf1b1a6a3f946f74f57839a1c6266dc6c51ced3ea60b68fa90e41348666b8d211276336c4918781124933465fb88c919a13f9654f8fe5154141f65728f3915cd31b65a08d4d167d335e66b9045a08a1c5c48980e912214116822871b1226116c48850459222039c4894cdb926a336a729c92508ca248a674cce91ca61ca25eccc4319313a6e66e8e109e5b15047e14f099492083c5254f459e8a1c82703c50d0a793ae638b82051f5d35366a686390e6537763968255054a3ee26c8c8af082222b2817d02f0e413f4e31b8fd2a05f367c7fb4fd38e36) (ReplayFast.packedGroup 6 0x33a438e4f8f9c4241dc7dc4f1b999e3c6a849ca9521253df6390809f1c3d3a5674a8ec91ce93a5615b8e94973f33447b48cd71f4a3bf483d89631ece26cc4e28b9f1ee232ec49d8933128a257c6f589b113863dec7b78cc514ae343c691894312b634b44d789c11efa3d746618a5514da2a047c78f8b1982294c5348a7d153232a46518a631fca29e469c4f8f9f4a3e3a651ccd119ae3da483d8efd1f4a344c4b18f67136627147b88cbb194624ec499894512be37ac4d889c31ef63dbc6628a5714d62a047bf8d231286256c69689af13823df47ae8cc314aa299c53e8a991ebe3e045628f87152a29e45318a5319823e2c7c7cf911f1e272c78e90991f0a379266cc66d184e38227b4ccd71ed233643908d211d6625b266cccd71ed23484656896a99af334466b893119b2426438f4cd999a2335c4988cd91d9e24ea7d2cfa51f521c7277ecefd0e5236ac752872a9ed3258c7b44c3388aa19ec7df4fa18e1619cc7d0500388da00e45e94dc98e660e2c6e44cfd9c6e33f4738c25104ae1cda6b3c71b1ec2360c02a87871acd33466688f0991da407c4754d1f9a2e347468f88c71d1e334a752cea51e121c5a718c71900e638c25ebc2a701853ac66488c8d1d6130c60e680d7054e36625d8c2a520c534c66f58d3112d632b44ad504b94da2a045418a732096299a63ec0a71cce325c1978d4ea0ab1b2464e4eaf9d5e1cca683cc8b19393d063878f409d57150481b4d5b8afe18d43324f539ea61cd269cca93151e34e469b8d5a984f332c613900aa0f72b047108abe9a531c8c69490089b2f1c646728d969ec3039c7b0871a9cdb1ccc73687bf1ad13aee75d8732a0cb181c01b8728a0eb298c7c38a7f15253ae683b8e21173940be255853c98c31c846cf8c61205d40ce8198eb89fbb0c2c1a48e5c9e6b1c1479a4e298e5a0a047144fd78e42143425d8edd1926404a7fdccf90e923fea644cccb19123f1a630cc612025310e6a686351cb932165f28bdf1909417e80f8eff20bd38a6396838b056e38b27d6c6870e0e1ac26d2d077054a0a9c3958da50e6532e665c8eda9ca307bc77f8e5119f52eb680f81f12021355e34786ac9f330a1c7db4f038e6618dc6b44ce78e6a339c7818f98a0ef41dc38c4cb99972355a7f9ce611db63fca74bc50d0e3d3f5677f81611a89314638d87091a8a390c77f8721201b358c7e54bab94ea412c5394dd39ba61c8284ac057181a4252840ceff09561c6c02b9080990342547084c0d89561c6a749ce65192e1c840508dd38d7a14446e94dc78e3e0fec77b4be98e3219dc399829f1f7a2fa46d94eff895a3bfa785c65b1b193c5678a8f0a99af335c4a54cd999ae2522668ccd119b13d8622d871701de115c38e5077a0ee0abc399501f81a61c62800d0010e352ea65d4901e9c8b0ad47224bb997723d82670cce10e35414e03a90529c0b38143914e399c721c62726c1d31c9940f66a6903ca0cf1c148334bc997921c6a7a8c6371ea13fa63608fe89a2b34f468a503f81ce40fa793c45d1e4d331e66387169d973b947704ee39dc61cd2769ca7914f63b4c53a4d93851e3ce46c94f258e4612bc6a24efd9b563bf43954d4b9a7a0d6c7178d689cd31c8c2869010a1171c8c28a90109b071c6c02a8fcc9f5326947d489a698a7314c6c18ff498af35b462b8fea99431ccc32085c31fd5414e38e8ce500e6414c7df4ced8e661c3421087190e5a33b42d48ca10e6a422c734871d1a9619dc38b86371ada3fac6f08f251d96371c03e806f1ade399c626838d067e38b2765c4211e4a18dc39a8ecb0e1a1c7433b8e930e5a1c646f08d4b0e2e16a421084c309fe131460686b70d560e346408bab1f7e40343458c5108063eec6808fd51d2e151c3958bad05123eb47108b971c522ed43a38fb099031cb41c685a90e32115c6b7868b1902326462185c50e5601445d68fbb05123f5c7ee8e2120ea2ed45cb4ecb8e1a1c7433b872d0e32352c38b86371bc21c8483180511d961caa792c63719163c92831d0630e313c96255870d1c6941ce38c90731d363844027900aa0e71c640e2877320e636ba749c71d0b523fbc7f684451ade0f941f68c0d1d263262734c7330c6e39a42558f249f3b1a2c64c507587820f0c6fa4f258e661c340cc8cfa9da729cc8258f169cd3328467684210a5239a25cbcb970e5a3b245ce8cc90562354a7f8c71f1d163fc2742ce851f7539a63998e691da619cc39a85a90e321c347658e350c0e1cac7a08e211e4a01d483a4f258e5a0a945ce870d19ba015c792833f20ad41d638c872d0e663b2c39582a51c22070c390850d031e1c7a769c7190e661c346b48ed303861c84286818d0e3d3a1638b8cfd1f5e3fec0188ba10e6d3b4e386872d0e3237842d48ed31d0a1c5c223845920ea303464e86b718f638d283acc8b1c693a1674290750e553b4e38685a9184e324c606819f0d5539a63998e691d963b4c3954e698a1a063438f508b99da1084399870d211639a42948f9d20ca41ec39586371ada3b4c2868eab0e3d4196399870d18ae18dc7f5867720c93b2e38686070afe3d02769c7190e42070c39682a5212a01d4708509599ba015c6654f9d8e5a1c64399870d0e3a19dc7ce8c570d8a3fac39086410e560a9484a4f9d8e661c7433b8fef0e1a41ec6b68e6d0e5618fc83b90950e42130c7ce4e699cd2))))) (q (q (q (ReplayFast.packedGroup 6 0x1ccc391870f1da612ac6768d449da71ccc391870f1da6101c6a24ed38e360fa438b83ed07ca1ccc31a87230e1e3b4c3908cdb1932038c20387231dfe1ccc3878e690e3e366433b85a317c61aaa6ccc7330e461c3c73481970e3d3b4e6b087330e460714387871b095633b46a24d7b9af611ba715c717006a38ac82e8faf0416399a6a1cb4f1e293c2e7858c989ac306846b04e8b99323a2c6a14d618e5a35843918ed3054e1c443918e57175a33ec6cc8c0c9da735843918e570e5a1ccc3878bad19f612ac38d8d990cee3ca277ac71b1dfe038c7e54d438d2a3bda6b0c72d1ac21c146a187110e6a1c8c1c787831de9358639683ed07ca358438d8ba31da61c8c75f87831de93b4e7698d610e3639dc6fe902f1c0a3c8c0c8871e9ac33b4c39682a701a236625e0c717006a33e45e08d609da739dc3998e2f0c6a1c2c6b64efd9dfa3b4a784cf091a4d41ee83d8f8098db3bf483d8c6c9f4b3e947848efd20893c4e7848f129e233c247884f639e123d8a692cf091a49346e7848d1a9e2f3bf478b4d119f4a3c246884cbd9dfa32f26f6cfa51e1237b265dcefd19753c767d28f1c9ed33da47d28d129d333e944d74d959dfa294a73ad07b1585335e66b896299a333444994c6199ae259273fcfa5136133be7d289b29c0f3bf452a4f319dfa295a621d07b158930c683d8ac69cab33444984ba381ae1c8c2558d469fcb2a647f24e779cee1c8c5d1872d01ae1c1439a838f0f063bd25d1ce770e460fb41f2872d01ae3afc3c18ef49d7f0e4c75f87329c571c5c5da8e2a9cef0fa438b83ed07ca339473b87110e5a2e8c1538e5503f2035c6188c431c223ef438d8cdd1c3212ac22a84d309b6396c0c887290e3e3cc471d8c991c0e14b42028c4d19de3ee473f8c609c0f12ac06b8711205e381c28a87210e6a027c73a4e559cee1cb45d182a70e220fa438b83ed07ca339472a8cdd1b2a386438d845509b618ec2558e051cb6351c6d784050e523ef43558c4d006a3cc43058d9f1eb61c8474c8fb51a7e382c5ed820b1cc93956153871111921c5c72a8e111a8a3814792905f1c3a1c6c185831101c63f2c82387350716326c3948eb31cb5326e38b803519f22f0464d906117f20452823ccd119ae3da47848fa51dfa1c446a28e1d1c0a1c6c5a78313153e3c940718311061624ec4b6905f14560a9c75e8b63208e3ea4628908b1c862dbc5f5871f139a1c844fa9099031a3a3c6568931136e3c3c4b189451a2634747b3895f1be6349c4d98deb197624b44e289b1128637c44e1895b1ede36a46968cc51eba26bc52b8cc3138229547c88a6d1f163dcc6608a5317fe326483c8ce71b6a34f472d8729006a3582673c38b1622416c6734bff8d0a168c5f186ac9a9f1bc43594ba38e220fa438b83ed07ca1ccc31a867718ae378472d8c990e52168c71d8cf30e3e182c3048191006a2e8c6cc871b20eb33b47024ba38e22407c82f8e0517a6038c38d4e7787d21c5c6728e7717461c2438787b70e5a1cd439982a70346310c72e8db520ea0c7c19b8d591a9e2ffc15b8e67179633746ca8e190e363d8422a84d32036065c80f83fd0a561c7c6bf8e4f1dee3fd47eb8c831add2f2e39a8d4f0582399c6ac8bcb054e39547088fb301aa31f404e87212012143438f908917f22f147628c9a974739dc1f4871719ca2e8c39682a71886068c8358ba519ba365470c871b0956065c67d8d451a9236bc38f850d1aa61c825d2c735054e39545d28fb31b6a0c7c19b8c7d1a9e1c847338c851cd22edc80a877f0e3d41ae5d1872d054e39dc621906b067636d25d1c1a307ca0fb439687330c6a39dc1f4871719ca41ac5d18cdd1b2a386438d845509a6136c65084ab1e0637840cb8c9919f635246d78fbd0e3e324c27d8d6f0e421a5c63e8ff1050a31e4795907d0ce12e8e39986350e5a41ac73b83e919ca2e9480f8e110cee3ca25d2c7350c6a1c5c6a28eff0956387438d819701c61c7c7e58e690e42047c08c8ba51c223ecc06a80cd18fa0a145d18fb717e6082c6b18729065a15fc7a98f0697470cdc5e78d591a9e2f2c5d14ba58cee3ca2835d06b203e2e946ca871b0956065c6ba8cfa974b0fb41f28ce51c22389c7688f29053a0a8c26b8ba49cef39dc387872d07221cca73bce7707221cb273bc79107d21c5c1f683e50e6618d4396838d0e6a41ac80f840507fa39dc66e8d951c321c6c22a844509b632842558f03205a326466c8c7719f539de6728e771c2141ae845906a9cef1ccc31a83ed07ca339483b8e771fd6135c396838d0eee0a741518735174a389a72fc6691cbe199280dc71b1b5e1cd4804901b0e4234a46d68d9f0a1a35646a78cb70e3e2ffc7338c9b1cc200340ba9018a03713f463e901b1a32300c6aa4d538e6a1cb41538fbd1e86027c63e8d53172e0c7c6e88ec306e6082c6b7903d0bfa1ca27d4c7090cee40e464c85c30d763ea275fcebf072a0e3c2e18b9b0e6931f639a809f18f92e9635d8ba51d2531de63b8c750dde3f7a821d0431c21397e6398e5e9f5318d43724eb39a7a19dc6da4b9b8cee40e464c4ebf87260e541c787330e6a18d438586771d7e40e45cd50759b6a2fc472e4d199a321c8276aced50e45416e83d8a6d14d22a0c54b8f5f19523e0482d8ac5175641d2690cd8d193134e6152872c9fcb29e4849d07b2125328e6cd871c99d3) (ReplayFast.packedGroup 6 0x3d747c58cc5198633047988e071b2a343c534904b14fa3dfc54c8f5f186a34ac7c49093151229e45f38a63015a296c0578be11812021a61ac93b182e22bc60a888107ce30647c98f111e1e34747848d251286379c6968e9913823e447c58cc11b2a2d1c61a831702422f744a88c309b2319dc3968f291b221ca4145819d03420654391871f095636f439a8b9d209a3a3430085fb191640a26c8c6070afe06847a087229bbf1ccc33b8c570e5a3ca46b08ce51bbe1ca47128e131b22362c38d83e7182e306c6cb80570e2e072c0e28fbb0066038c39187211ba602540ca8df51f5e1cd45dd871f171e2e845ce850d1ff2091c73890131dfe04746c14ddf8e661cb47948255051606845ce87231bbe1cd26c8cce51c26362c1f3871700a206840ca90630e461c7c39084ab1b8530c66188e55128a257c6f58e7f138636a47ae8cc31c0e29a453e83e7183236447c98ded1f4a344477e8ccf1e362a5469b8e7518863db47b58b151eca350c6958b13168e3c641ba8b029bbf1ccc6728d691bbe1af483a4ddf80a2377c84a50238a4a341481185269cd31c8c28a90109d231a1c7514e738e6a39cc7fe86bb0d2a3262640c2ad19013aae39583e71d55377e3d887169dd321fc4408ee91bbe3a4282cc72d053a416283ad0630e4135861f487171ac21cac0288ce520ea39a47ab90350e5939a683a8e6907d21c5c6b0872b00a20fb41f28ce51c9240d43964e498e661c2c33b81c10392072c390871b0c6e315c6b48c990d86168c7248dc118c6340283ace6907d21c5c6b0872b00a20fb41f28ce50e4641d439a87071d0a0ab45d1871b03a60c4c79b8e4c97472e8c3964e858e461c1c38b87330cee40e464c8c571a9a1cb47428e5b0e5141d61f487171ac21cac0288ce520ea34e47ba905f1c713dd66728d610e560fa438b805120ea34e47ba8e690e6619dc7028e5b0e361ca40719032a0eb3dd43918e6907d21c5c6b0872b00a2339483a82ad175a074c0e3871b0e423814255872d203e10142018dc320e23eec8248cbf040a095474a8bb5006a3ec265fcce51f761cb4390871b095641c439583e90e2e0fb41f287291cb6181c69e84db09ae19ec3568cbf1ae2415c6fb8d651c36388477d8e33082a367c8024e1b8e3e1cb43958e1b1c6e33247338213211d415e6a6905719c1412633b83671cb63a1439450759cd20fa438b8d610e560144672873320ea19dc38d8e5b0e5241243968e858e5601441528e14a093050c8194f758e221c8a734cce51ac21cac1f4871700a239a47ba90350e593dd673481ed1ee92eb63918e5719f62eb425590489cd339a47ba87231cae101c8084e698e221c8a7bac3e90e2e3584395805119ca3dd43998e691eae40d43964e699ac21cac7ba873307d21c5c0288ce51cd238e469c905f8e461c4482f8e051d0939a6391871103a6071c38d87210956370c0cb871e9eeb0fa438b8d610e5601441f683e519ca3dd473490350e593b2e76587209cd31c2c38b80511cd234e47028e851cf934e680f8d389cfb41d438d871700a21c2c734867701c640cc73e872918ae181c2d48c990d6e1a3c0cb871ea06b035c7a64e698e46417c69ccd391c213dd619e81a30e161c8c7ba81d3038e1c6c39084ab1b86065c38f4f758e5a35843858ce507d241d438d81c50e421c8c1f683e51eea33ec28681970e3d3dd638587170e56014483a871b01c640cc39485a90e421c8c7ba901f1cd2065c38f4f759dfe1cac38586770e2e014438d80e320661ca430386b71ae21c847ba8fcd206a392c76c85110d7a419c342862f175e316281ac7170e5601441528eff0e36038c7e684af206a1c2c7b1825704a22ee408d8117178642446ac81971c5e0cec38f8d6d1b4e18bc8344f63867e3ee27bacd4d18ae326434781970e3d41d683a872299db33b43914d319b621e9c72e50499c9a1c6a5d1c72309561c245d18cfb20c64122742c71b03a6038c7a34f379c3a35226ebcdd70e452ee638d871701c601447dd8bb91e6e3a141238fcc9e6f2ee479b4dd78e06375a699ce55128a318468b8d1d1e1224b44a189611a6633bc4e28df11a6239fc4e18da91eea33147988f631e2634bc74c89c11f223ddc6618e0714da2a047c58cc11b2a29a453e8a991ebe30c47b48f791976343c7bf8f1d1f1a3e0c6368cbd1dfa2a547c38c431f2a2c5478a8b131e3239d478d8f171f4a297452d822f172138ae15381c71b912f2682d8d2a9fcb082c7d75029993a35bc8144ca9997a29fc77e8a991952424a745ce8b0e3d320e77b8c831cb1372e3628dca9757330c7034ced89521c8c399870d19da3512636cc6d197a2eac53f8fe49723254c4a8812f172140d681a8716a01f34b474c50698e4214348344bb981362ee2769ccc11b292e460958736a06b00b481a8b9119f13e266f38d2d1d3227047c88f771986381c82d8d9519823e2c7c489f31f1a32b46f28f1c9ff73fec38b4d619ac23b4c7ab87230e22358476981d30e3618ec7ab87230956071c39081d10e5a0a9c1f48ce51746351467d8dc3080a1c7c80784db032e19ec82b8ce0a01f1c6c255863b0a221cd41c5900f1ec211140cb8dc11cb62f243948cdd1c563eea807d00f09ea3fba769c7330e16358476981cb0e36070439081c90e6618d41f683e519b632646cc8d6d0cee168c6798c4d0c02420a6ccc1a31da7)) (q (ReplayFast.packedGroup 6 0x37ac6878e7f138636a47ae8cc31c0e29b45408f7f08121cd439687131bbe339438d8bb10e5618d46ea8e21095e356c53a87290c123cf454f8f491ac21c740708b4f1bc61e7c58881c30d56355c69e86731fa205ac71387170f563bb46599079152e3d7c6bd8d2b20f6310c7c38a9314fa299c5e68ec91d3a3ed26bdcb471c0619242218d7a9c4f1c6c0278e27035a044c7e54ec787161cb2696c7350e26377c7a487231ac21c746728d2d19da1c6c0e78609095e038467d8d450a1a101438f86ab1a7a3b1a696c38b0e593de666b8f6719de27147b48df11ef232ec72a8f0f1a3a3c24496894712be37ac73f89c31b523d746618e0714da3dcc4a1895b1a5a3a644e08f911f1633046ca8a6920b62a0c6548f831f1a3c746f28f851a36334c43f888107ee0fe46534ea79c5e0d5c6b44fb79f6e35fa7a4cf490e3a066c6ef8723095e3a9c7a48dbd19d61c7a7a4cf491f8e1ccc75387131bbe3c9438f86870e5a0e543048cf49e4b064c7a4cddf0e263d2480f8f24a03b0714051812320393d267e387330e4619dc6ef8ea70e263d246728609095e33ec19e873319ea1bac3968e6d1e061cac5d8871a9f8f3f1c1c9872c9f8f0cf47e38ea71bbe1c8c38f84af1b793f1e6758fc701a21cb27e3cce51f8e39343958ddf0e463a9c3898c2f095e182467d8d4f1e7930be6728fc71c9a1cac75387131e92071c7a18ddf0e46136c33d872d054e38c47dd8e110e2e027c66e84af0c1236fc6de8f3d0e3e382461c8039006e11bc3948c2f1e593f1e3918ea70e26377c38d84a919f6146428d8dbd0e3e35147a48ce50e5a182438d844b0952071c7a182a71f7a384404f8cdd1c3236fc7e38ccb19121c5c61c8633007200dc23787291e5630ac71e8c9d182615f47e190849f773ef43ad8fba9e931c847538f491bbe068439184af1bad3d263998f490e460e4c3964f4983f2377c25787211d4e144467d4ea79d4e1cd43898f491bbe1cb41c5838d0f3e1ccc7a08f549763015c5d84f55833a1c727a0c6090e5a034467286771b723ca479c8fb520c638846ea8f410c6a3d525c9cb930e6d30e63b680949e931c840d08ddf0e4612bc67d850d032a1c7a65cc9251972248a805cd1d1e11356e3038d5a9bbf377c0ce871c984f1ccc3868e471e0618dc83b8e9b184e402c6498dc09837305c60d90129bbf1c4c6ef4e1d89561c6c0278e1c9f87154c2a88fc31e9230e464e86831fc1377e0d08ddf18821c8c396838b0e6a14540ca871e9883377c6208e350e361ed467d83930e5938d671a8ddf212e0e443965097a12e068439150979bbe074c6208d4d212e1c5c0278e1d034233ea84bc755188233946ef8e4d0e56189479383ef07ce1ec40e98d4d1ac206840ca819d19f61c7c3308659212e135c5f48dc70d5a1a1c39a838b0e593ba643f8881010a3ba26e3cf39012a1a846e38ef7193202040428d8d192e1ea41558db2a12f3fbc35984bd212d310662081a10e4531066b08c41006e377c672872d01a20e4c1c58391054e0a2c39a8195012a1c7c28a8e691b7a1a1c2558ed70e36074c7268e311c221c5c66e83ef18aa3044710865d1f6a3f8c7fe4c558e6a1c7c3438ed718aa3c2c3564c1187de1cd438f86871dae3e8c6088c9907f6311c6168e091bdd30461f78c110e6a1c7c3438c3d1b1a3aac2d6865b204a32042148c210849320677b84d70d65315638f868f0d62135c6e34c41988206843914c418e52377c6728c410e36074c39680d107160e4415387350c0e38c47268e111b2e1c5c3958cdd07de15042bf8fdb1f3e31546c58c990d0a1ab271ad01f019e404277ac71b009e3bd2620cddf09563104396839319f5310625587291bbe339439680d10716310471a87350afe190c32585110e5635bc39081c71901310630386649bbf377c068872c9fa7073c7e94ddf8e6619dc3968f291ac233946ef8d4d0c6a18dc395871b00ae310401b8255051602547da8e371f7608046424c4183421c8c39981a50cee1ca47098c411d46377c31a872b0c6e1c6c02b86230c5e1cb47948ce51f76384483181cf0e42065438f868d1b3a12ec2868c9d1aba30946294ddf8e66069433b872d1e522c445b18b6d1d7a358444b8ce51ad23fac62b8c451192377c3958d910e3625b460c80370516067404a81a1032a26dc515871f1f2629d478887351d122e746f18f0d04a6096c5a78bbb1c22365c76f804f193212ec25e87170d1e0fec39089f51e4e35044408e8f195a380c6248cd31a3e34ac52e8d1b1e122e7a5ddc71f0e4600dc67281c50eb61c847dd8d9d097614345dd8f610f62314c67d8ffb1f5e3bfc5c78ba1046a1cdc07e81149e231ccc33b8d691c961ae434387211f4633d40e285fb1d9a3b7a7c9c72d051633947098ea31b161a1c1f38d971e661cd43ad8f61173a08e47d74c198e66069433b8d6918ae377c3958d9112da1c6c54f8feb119231143968f2916222d8c5b68ebd1ac2225c49d8ce50e5229cc7128e130afe362c65583e7182e305460d8c191b2e1c5c45788811f26072c0e281cf0eb600cc0718f0f1e221c8c515872113e6374c4db8fbb012a065467c8d1d0d861cd47448f6917761c7c4e58b8f17423c246f18f0d0a1a37cc6688d25169e3c1c6299013197625144a18c7f18c225846f38cb51ece37ac6968cef1cfe3a644e289c3138237c46d48f911ede) (q (ReplayFast.packedGroup 6 0xdca68bcd1703421c8a797c1a10e453ad63048fb91e721aaa68bc70b0e5a345c394828b1a6a1c6c75a870b1a2e1ca47978d610cee3fb47df8c291c2637743958dfb03a6071439084c5179d37ee3968eb50e16345c3948d350e363cbc6b08dfb0cee384c83b8fb904b6094c6ef905d1fda352c61187211a66388c1b18dd91f9e049408c811f20c23eec5de8ea90e6e0c945fa802f1afe2f6c6e24e239a6a1c6c75a870b1c26352c33b90771e5e35847f68c231a66345c394872d1bf63ee46ef8ddd0e563fac62b85c5006e388c2d18c991df2065438f4e239a2a1ac45e98e6ba06e1c7a699ce511a65308e3968eb50e16345c3948d350e363cbc6b08dfb0cee384c83b8fb91bba1cac82e8fed1f7e30a46a58d0d179e0d8c6118fc9009e1c5c6d18d9d0dca170c64c85a31cd61ac26cec6c30d8a3672611ce210cee3bfc0b08e5118463a34723866519f61cd46398e2309f213dc1618c9d1ae21b947f48d410b8a33325e7c6771fd6315c75d85c51b3b33346e04f2f9d6a1c2c68b87290e5a0a2c750871f006e025469a86771c2641dc38d905d1e5e07143ad87211f7612ec6ce8c851fda3d845e787b11f5d3cbe3968eb50e16345c394828b1a6a19dc70990771f72096c1298e2120ba2f7c5df8ddd0e561c7c01b8d4b0e362ebc3908f2f20c6011c7cf85c30b8a3b7c7a18fbb1afe40dc25f8d0b013e2f3c67a8d411932182c6238dc5172a1cdc043811901163b2c81081e5058d3e7e027871719ba1cac69a86770dca3a1c7cf8c5f192215342a58ee7206e12f48278cf49e5f1c8469a867720ee352c7f58c571ada17147978edf1afe40dc25e8bcf19ea3e8c30585fb1b8a32745ca86b90e6e1cd408c81e51d952ebe69a84bb1dbd384e396870b1a2e1ca47e6cd350cee3ca431a872b04aa0a2c7dc4d0d9b2e3432750c0371871345e75a871b1a2e074c0e2875b0e423a8469a86771c4a34d433b872d1c961cd462b90771c5a416415b8fcd1b16384a7e6ccab098a3ccc64b8fed1ec21ec45e7871700663eba750cd350cee389469a86770e36345c0e58ea3038a1d6c75a8ea11cb631be6a68d350e461c8433b871b032a1d5438f80950d1a367428684bb1e063d846378fed1dfe3f345d78fbb1fee404c60d8c0f190e02ac6718c9d184a3962750cd350cee3ca43964d178342345a83bd07706ca3faa65dcf4d0e35345e69a86771c4a345c38d8eb50e4632ec396900b1d4133463958d350cee3b7c7088cdd009e1c5c73785411f3e17142e19037032a1c7a81bc68f097e3262750c72d1a6a19dc7518c671dd6312c0ca871f0e5634d476f8e11097e33740278ea1206d402e7a6871a9a2f1cb468b86350e55345e7a6871a997734d433b8f290e5934ce6998e109be734d46b68edf1c2213e4699c1311d953ad60c08d349c071c446ea4c678e22384a6ebcdd70e6934ee6fe83729d133a2469d4ea997fa3aa25ccc737005e04545fe8b9917e637127b4ccd7138a37c47b78cc5169e3da46338c651c063ad46994f6999ae27146f88f6f198a3da46f98cbb1a2e402c668895f1bd6270c6d48f5d175629b47b98cd31a36250c4ad900f13823e447c58ed3169e394c6638f7918d233c26efc2550e5638843868dde97930a9402b80c29a6b067438e4e53969e3ad47298d349b0f19cc6c34f9b993a38247cd4d359a6a380c5e44cc7993a3ad46634d3b9a761c4c75e4d23853e0d0c6da4f6786160d241b94fd38c6e3f4c38d4cd799ae3d9a630cc611ecd334666889449cab39544a24d1b9a36348a7b3cf6719dd37ae6f58e7e980f1c646038fbc99fb33f43954ba99c422ea2781cf030e453d367a6871897632ec438c4ef589563bd27eecfdd0e653d2e7b08f4a9bf73d846fd50739c42097a6d1c3eb1b45407680e87209f773eec38c4ea78e263a9a715ce2b0e6534c66988732a0073bfc8014e478c0218c43324f038a1a33ea611c51119f5377e31a8dd49b47169c6d14e378e560a94395805704aa38da7a6c0571e9934ce7bc8d2a9e631cb41528255173933166628f30998f331c6994ec18e6a1b2c39a851d1d81309e0ca871e9867068438d87130e4612ac6194df98b5237e274dccdd20ee418a619cc331b76065438f4dbb9b761c8a619c73518660e343964da58cee3efa619c19d18661cd4391871b0e3a3524396838b0e6618dc33b8feb20a6369474d8c271cbe3ce475c4c33833a30cc39a871b1a5a1c742298fbf0cee1ccc1c5872c986730cc0e187211b86063c38f4c338e2e1c8c38d8d2d0e3a351467d8d491866377c33b8fed06c201cc33b8e57184618dc7818e4718ae3a9c27c90770e421dcc7729073202e324c2388f5b204617ec3468cf49bbf1cd4399838b0e5934b669687911bbe3ab43898d2d1a3a3d2438f86870c1234243594f499e92358438e818b1a593476696873307261cb2756cd2d0e6a0e3c3965007a0ee3a6a696cddf0e4612bc6964f0f9a9a05147688e109a5b3d246b08d2d0e261c8c78790070a2a3ab438f4f0f880e3d22696cd2d0e26377c39184af1a9134b639a8d2d071a1cb2696c8c90e6a1c4c75e8e891bbe3d243918a2b1ac226e47b48ce516c634b439089f51d1e3c3c68e8f0919a23b1c3998b6d1e1a1cb42578ced0e3625b46568bb119ae1cac54f8f671ab633bc53a89c51ee232ec756871f13963b3c6f8892d1ede251c662895f1e62) (ReplayFast.packedGroup 6 0x1acc63d86709a93068469a84ab0c6e19dc3878d491dd61cb479490531c223c8469a870f034a19dc2558d491d361cb4794863719f6414c7758e111e9a337470c872b093a1c5c6e58f971b0e11cc27a84fb1b3e370427286e50bf630fc1f38f9d0d653a6e69a870f095618dc77586770e4235243968f2920a63a6c39a906319ba332c829872d0e4212ac69a8cfb1cae35248318f4d02761cac6b58ecb1dc205e47f74e9b8e1e12ac6dd81950e3d410e6398d069adb35b470790429adb0a740538fc09dd734d40d286771dd618dc255870f1ada07146ff87209adb12ac6b687211bff06540d08dfe9adb414c69a81c71ada3fac74d8daf1996324c6b785fb0d6606547d54ec38e5a324c7618ed11f713bae255870f0eea35225cec72d1e522e72797c1a51b17362c797500b9a6a327479d8cb50e2e00d477a8bd305ea358a6c5cd8b1a6a402c672867700ea3efc039871708ba3fb4614807700da1c3477587290e5a37841458fb91c5a388473387351c123e6c35c8e17032a1c7a775cd350e2e11746148e250e5a37847758e2d1cce1cd47048f069b17402c69a8ce50cee01d47df80730e2e1c343118f3b0bf61acc34681950e3d402e80581a10e45402e69a86770e1a402c6c58d611bb61ca4386872d1bbe3ad26b0cd352016358433b819d1f7e3fb46148dfb0e1a1c6c6ce871b1a2e402c6c58dfb033a2f547098d351ac219dc7df8fed18523f54820870d1e0a1cac717835d17c6170c2e286d91c22013c09c871708ba40f479c85a31cde32646868ef31d961cd472b8f9b0c8641fa81ec70d0cee36e4358860b206e1c7c3aa8bd297c71c6c709900b1b1637ec69a8d610cee06747df8fed17aa345c3868f050e5638bc188830b20ba1cb46148fd520821b945f18f390b4e168c7dc8e6f207a18042fd8c9d19221b047438e7b19323f2c5e08c719df21c7a81ecc291a6a1acc81e866f191631ec64e8f3b18e21c5c7ec804f1dea317c5e08e6a97c734d46b086771f7e3fb461490410e1a36e43588dc10d721b0c36087350e420adc5f1871f206e32bc6bf4e2fa0ba1cb46148d351ac21c3433b8feb18ae35b42e28e2f1f76384402781390e2e11745f28e6f1d76168c64c8c671de617ec64f87349d7738bc38686770d62370481b8ebb0d723b8c38f4e139a6a402c6b08677033a3efc7f68c290e3637ec3868e131b3b074c0e28d6d0e421b0c2628dc10b4e3672709c71b1a2e402c6c58dfb1faa2f5469a8d61033a1cb433b8fed20821c347e48e131f9e32ec023804f00961cac38b85c30b8a3eec5de837303621c8468684bb19321c7c2d18be31b712ef669a8d6120ba2ef43968f270cee3efc7f68c2920821c346b68be51f7239bc1298c970b46326477c8d0d18ce1c7c390860b210d325e38686771b721ac46e0860b206e3aec38f8721210f2f4c08c908697ab34d480586770e1a396c3944be597ca2f52633c6b30cde322c63d8f3b18ce32725eacd351ac219dc1418bd51d02325c3908cab1c1a3672709cfeb1c261b927eacd351ac21c3433b8eff02c23f5467d819d1fda3944708813f1a75394669a81d3038a35b427c87209a7734ec7284dfb8e1a37ec3948fcd0e5937ee69a900b0e1a19dc72d4d8b8e1a34d433b8f290e59402e8058d8b1e7237ec7998e031c423ee26fdcd8b1e7206748058dfb1a6a19dc38d80371d42025438f8f33182e074c0e2875b0e42392c6cd84bb1f761cd47b08fed17661ec4396905d1cce3f9438b4c178e3634d433b819d0e1a37ec6c58f391d421c7c01b81a11e662ebc3908d172016305c7b38f03012a1cb482e8ddd1f722f7c5df872b1c42094c12d906319ba011c0278f9f0e2e30fc36c85c31e4e3b7c7db8d7f097a40dc11a854f1cf233d47ed8bfd0bf6045464e8f0f191a3c041b94c179a6a19dc3868ea10e3e00dc5d78721012a3fac6b68c17200e33d482e8ddd1dbe38442fd86011f1e2f7c39584bd009e3edc64e87171922307a781c70d1dfe33ec7818721038a394476a8373027e3842728cd350e1a394433b8d6d1c5e37ca799d00b0e1a34d433b8de10e59362e69a8db90c12362c0ce900b1bf6345c38d8f33006e34d46dc860b0cee1c346268601182a074c0e28feb18ae35b439086c3193a130c7f68fef188a3d846128bd31d2e314a60ac70d1a6a19dc3588c150e5a0a2c7508ddd0e3e1cac76f85c50b8640da60ac70d1a6a19dc3588c170dca35941b98313032a1c7c396828b20fa3e7c7084c178e1a34d433b8feb18ae1cb41458ea11bba1c7c3958edf0b8a40da799cd350cee1c348058de10e59362e0ce900b1bf61c6c77f870d1a6a19dc358816119f6362c79981d30e5a0a2c750871f09ce3b7a799c70d1dfe34d40b08cfb1ca219dc6b68e2f1be607140ca87211e061c7a6c5c70d1a6a19dc6f0872c98cf1324272500b9bf61cb43868fcc9bf737ec3868d350cee1ca40ce871b2016074c0e2875b18ae35b43908e4b0d861cd4390872d1bc234d47518c671c4a181c7758d8b1c5a41643378cab098a3ccc16082b718f63fb47b08f3b182e305438b8fbb006630e404a8cf917422e3c0568087181202ba805cdfb0e520674396871b20163342637c1a71ea5334669a86770e1a38946f08cd11d4537ee38d8dfb038a1d6c0e5819d1a6a19dc38687291d4638943968f2918dd37ee38d86350e5a3d343954e139aca)))) (q (q (ReplayFast.packedGroup 6 0x40ee1a2903a9f5b1c7c7d686870a2a35f2806c71b038a4032725cf6101c23c7a6a3c72d01a2351c7258d351bba362c25d81950e3d362e6c58d2d1a6a19dc0ce8fec9b730e2c7a387350e56382461d4e4b9c9636e47978ddd0a1a18d4395862f0c4635343968d470e1e34d4696838d1bae1cd477f86bd1fa6323c78f84492062359c38b4db9832e1c7a725ce4b1e5f351c7974e4b9bba1cb469a8391071a392c39a4dd7872a0e346eb4ddd8e5a03443968d351bba3ce41478db90c0e0a2c3944ddd9a8e3cbc6ee87290e5a3b9431a872b054a351c38d80570c5e188c6a68721038a1c3c69a8e371ec23d3c7a88dd91dfe046467d86770c0e396c751908d0e2e01cc5e4809919fa2e7467c8211012a2e3c6428e711f692e7669a870f1dca188c3178e371a8e1c6c39081c51ec23d3c77f8cfb1bba1ca430386771d4642340198716a11b34d433b84491e7642343418e21173a1cd267dc70f1dca351c38d8721038a38dc7b08f4f03fa3bfc67d872d071a1cd428a81970e3d38de6968ee50c5e188c6a3871b0e420714396870f1a6a38dc840867709ca38fc76650819a5a18d4395862f0c4635343878d35072a0e3439a85151b7642047df8ef10dae360271bcd2d1a6a1c7c33b818f1f7d37763968ee50c6a1cac1528d470e36015c3118d4d0e42071469a8ddd1c6e385412a8f3104061c5c7da8c291ec23cec65b900098531cd46968d470e361c840e2870f1a6a30a428a8e7319f6066c6d24e738e6a145431a872b1a9a1c3c69a865921023efc7788681097e39ca614cd2d1a6a1c7c33b818d1f7d3b9669a8677033a06943968d471dca03446c54ee58e5a034469a87211a5a3fb47728fbf18523d8475389b7034a1cb43878f291a8e1c6c0e28e9b1cb61ca481c873507163fac62b8d691dfe12bc7e08d4917623b2c70f8125023e046404c8e8120c23cc45ce872b04b6094c2e28737192e00bc2d18bd318e232625d8c1e10e3e2ec471d8ef90e56171464c4fc18e1e396c3948d350e423b943968f291a8e1c6c0e28fc1203a3b2c70f8125023e046404c8e81016a41845ce8fc904b6094c5cc4fc19a8e1c6c0f08fc10e3e013c02b8e3b1df21c5c775872a9ad31c3c396838b1ad23fac7538d470e361c840e28d451c3e3a047988b9d1d721cac74686651c8e410a81cc70f034a396c3948c291ec234b46a3871b0e4207143968d35207241bc7be8eff20da38747e78fc9207e1c5c092811f024e015c22e8f3b20c21cac70486b91b4635a43728fe70716170c2b78c7319321c7c60e90031ae541b62578eff0e1e41bc7b08d470e3607141af8d690d7241b480590511f413df638781a51cb61ca469a87211dca30a4753872d1e52351c38d81c51a8a3b2c09281271efa34cc65d8f611a6a32d47d0844f08ba1a1c38b871f009e2f027bec7290e421cb46a3871b038a34d4753870f1a8a387c74080a7024e3df47b08c9f024a1ca408f9061196a31ac22e8d631b121c5c01a8ffe993f351c38d8721038a3a9c3878d451c3e02d43968e81203a3ca47048c9f1c8a354471b8bd11e893a6e69a87211dca30a47b08ea7034a2d8c396870f1e52351c38d81c5112e3a6c77f84af094e12cc49d8eef1a92364c39a8e8907162db47f58d6918ae3c3466b8ecb1efa387c08c80a7013236fc5ce8eb920ca196c6458db90d66341461f8c4b18f61b5481b90271a054196783866f0e52182c832825b04a602545c9811499af1cb45a7838f1456378c7b08d4712da1c6c3908cad19ae271474781c513ea2c4469a81e106ee1c7c4e58b47097e37c469588c91c223ef45d88f6f009e029c04f81a70e562a7c66287171b7e3f3c2e28f7908ba326465c8cb117e22fcc7db4d938e1e34d46c9906f193a1ae46b4838b1bd2309a6c9cfa118d611743438d930e2e1c7c0198c389ddf3a6c77f88971a6a1c847728c291ec23a9c0d28d470e360714396870f00e601dc38b845d1dde387c7a280b519620a047e4835f1fd635a462b906d0e6a3ae46af8e3f097e3cec64c8c8b0b8a3c1c3958f310e51357e0ca871ea0db1ae47cd8c9d0cc641b2777cd3500e61c5c22e806d0e5a01dc77784af127612cc2538eff1ec206945b1870f1e52351c38d8721195a3a3c0e289f5162225b40f98d5f1456341c39a8e89071607840f38b6d1fd635a438f89cb1e1a38fc4648e411e76015c0258c8b0e562a7c61d85c50e5229d4774828b1ed2094c5ce4d079a6a0de463981950e3d31ce3878e3f1bd21ae479d4c3b8afe3c1a74dcd350e423b946148ea7034a351c38d81c50e5a1c3c6a28ecb1c3e049c0538e9b1efa36fc61d873507162e746b48e210cca19a46398c6b1a0d30ee65d8fa10d0e065438f4cbb9a8e1c3c7048d5119761caa6a8cd511876327435c8fe70ada1b9274dcd470e361c840e28d351d4e1c3c6a28e1f203a3d840d2872d1e5201cc03b871708ba3d1405a82811c8a1cd47148b9d1ad2388484690430cd13916396871b0e1e327c7e481fd02c630ec6dd8e211c8a3ed264fc35f1ad2354464f4d459cae07cc67d4eeb9b4632626a4c1c5008e028c0614e739fc639ca7e0c71b038a357c7e04d47834234d40d286770e1e1cb479484ab1a8e352477586371a8a3a6c6d78c331c2136be712828b0e5130ce69a84530e2e013c6198cdd1b5e1cb46a38ec320fa35bc2fd8f209d3734d433b90529e43) (q (ReplayFast.packedGroup 5 0x1c842458ca2a0b3065438f4dcd9c522fdc305872d1a8e1ccc1c58dff054e03446e690591a9a3ee47108f3e9c53351c399872d01a20a9c1c58d3517ee38a468a8f391f72388438d8d231baa06544e58a2b1a7a06046ff833917de182c3598e2d06b23abc5d789f5136e25b449d830b17ba395463089c50e4232b44af8deb13863dec7b78cc51d1e2dbc5b18d4d0cde1bcc7448f0d0cca12cc2538313153e1cac5a78d711bc62c447a98e57070a40445a3840f1a56225c4648f789ea71c6c7a98cf71dbd3abe0ca871e9a47351c3968d351c5234f40c0871b1c561c845d781950e3d38a638d8bf71a8e1ccc39682a701a238a41c58dff1b6a37346918eaf17da383c3958fdd1c5a3ee45e38dc9180e3e647088235174e013c39490730a86098466a8cfe9b93065438f4fdd9a8e1ccc39680d1054e0e2c6ff8db51c52348c7078287180e065438f4bf797ee37fc6a387330e5a0a9c7ee87211b920e2c0688df91f72389469e90531b8635347108d351bfe351c399872d054e03442558cdd1cbd370e15381491c213f767ee8e250956370a7eec1950e3d37e65fb8d3d0e5a3ce4147828b0d56181c3944bf79c4a351c399872d054e37fc1c58db5068a1c840ca871f0956370a82ccd470e661cb41538dff071636d40688e291a46383c1438c07032a1c7a712cd470e661cb415380d11c520e2c6ff8d350e3638947168fb920b22f1c1608e0f17ee34f40c08df9175e1c846e483451a9334f419d87551a8e1ccc38d8e211baa0c446a680d1054e1c846a48fdd1e962ea408a8bfd04b6012c3948bd7201a3f2c7838e9117d62fec6374ba9828a38427a5c13f1c212ebe6ff8d470e661cb415380d1175d37e60ca871e9bab35346ea4bf79a8e1ccc39682a701a238a41c58e2520b2383c7dc8e211c5a0b045e3871b1bfe36d46e68eaf17ee35341888dd51bf2301c76a8f991c223bfc7a580470096013c5fe8ba9022937e60ca871e9c4b351c399872d054e0344714838b1bfe0a3c143828b0e5238941a18e0f180e065438f4e258e660a9c6da8d3d1c49301e6a387330e5a0a9c0688e291bfe34d46b28345180e3b726ffc7111a8e1ccc0e9871b0956351c39981c71bfe1c8266eccdd1c2137f669a8d470e66060469e81d3054e034425d8ede9aff383c6bf4d218e6a12f425f8e091a413c7e0ce8f1ea03f34f40c08fbe98031c7c28a868718023e8c704872d0e66407c6fe8df9071636347d68d3d09aa3a2c75b4df98e3e1a1c7d18e091bf21ca428a872d20ba38047ac8d3d1f5a38fc82a4e8b8e3e0fc434385150e6637f42008e010d620e2c33e8d8d1d1535f67b080e11f7d339667280751f7d) (ReplayFast.packedGroup 4 0x38b47378dfd04a60aec16282b30cde383c3058d489c631c6c6a3873301a238c438b4e4b9dfe1cd428a86870e3634d46a387330e5a0a9c0688721097637f46da8d2d0722392c78f8fa31b421c5c6748db91c121ca47608def1b1a0a2c01b8f3b1f3606548378c831c42300433e8c4f1f6b3ed474f8c990566383c6bc4da181a2351c71887329acb1c6c6a3873306261cac39a85150d0e1cb41538d6506aa385c6d086430c96196c76e834b17ae1c5c6cb81a51e69365e69a864b0c863cec39680d10cfa06746528d971fc635fc7164bd781a2351c3998073009e2f5c77a4edd9a6a03446a387330e423b7425d8c5d1c621c5c7938f3b1f4e3c7c27983ef1b0935e66bc80949c3b2fdc39a8e290a2a1a1c38d8dff1a6a351c399872d054e36ec77f8e1d0e2e373c72e8d311b6236cc69686b1030241bc79a901f1fda35f4330865b0cc63cec81f84bf1e8e3f246f78d8d1d62311c7438bd91fb5373e70e87170e6a34d46a387330e5a0a9c6b28e170cb6190c3258f3b1a6a06940ce8f35194a34b46e74ce9889206746744d7f81a20a1c1408d7e9c53065438f4bd783622f5a5fbcd470e661cb415380d107162fdc3058e291b9a345479c8fb91c4241646a68f3ea0b3416469a8d470e6637340c08d3d1c521cb41c58dff054e39747158ed52076))) (q (ReplayFast.packedGroup 3 0x6746524db58e6a14543438d351a8e1ccc39682a701a236d469e8181203e33947f783ef1e8612f46908d7f1c1238b42e88dee9b1b1c6c6a3873306261cac69a872d0e6a1a1c6a68311061635947188f270a2a0a9c06884491c1237bc61d8d8d0e520a2c01b8fb90722065479d8c0118ca41bc2fd8f9b0cfa13546db8e21188e3ed279dc7350d0e145479d8eb10e5200dc396828b0e563c9c2248e091bde385c3d884a7095e3bfc0ce819518023d847f68f350d62198c6238e7b187e34827b0cf610cfa135462d8ff31dee302c08a8c4f08d2182c2358db7205616b27dcc72d05161c6c6a387331a9a0a9c0688db51f72) (q (ReplayFast.packedGroup 2 0x36f40ca871e9a8f1c6c6a387331c3a0c4c395830b062235345fb87351c5214546ff8d350e5a39a46dd8eff095e35947258e311e4e36346da8d2d0722329470b8def18761ca401b8cdf033a3efa66fc72b1a6a3c9c39a86870e5a034433e819d19be34846588c470d5a182c0ca8c5b1db635b40a28114994b) (ReplayFast.packedGroup 0 0x1c640d087230e22351c5fb87350956))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x202000100000000110000001000000000010000000000000200020002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x202000100000000110000001000000000010000000000000200020002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x202000100000000110000001000000000010000000000000200020002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 41, 57, 112, 156, 184, 188, 224, 241, 249] 0x202000100000000110000001000000000010000000000000200020002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 20 ≠ false
    have hv : Q7.OrbitH7.ext p d 20 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 78 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 13 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 92 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 94 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 120 ≠ false
    have hv : Q7.OrbitH7.ext p d 120 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 124 ≠ false
    have hv : Q7.OrbitH7.ext p d 124 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
