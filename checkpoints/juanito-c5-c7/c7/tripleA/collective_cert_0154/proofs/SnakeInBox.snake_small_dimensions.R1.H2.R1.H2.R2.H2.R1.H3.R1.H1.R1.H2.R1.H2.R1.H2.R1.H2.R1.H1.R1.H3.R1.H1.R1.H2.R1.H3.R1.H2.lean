import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0xb2d5e2ba)) (leaf 0xfe1f43d85b)) (.fork (.fork (leaf 0x10ca17) (leaf 0x10a60d418)) (leaf 0x1be35c698c7))) (.fork (.fork (.fork (leaf 0xc60cc12823) (leaf 0xdedb636a)) (leaf 0x1ce2a453887)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x137e6827e)) (leaf 0x4007c8f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xcad8e240)) (leaf 0x1a62cc4a893)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x12163b272)) (leaf 0x1ee39c718c7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0xf4de2258)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x165ec4298)) (leaf 0x12223c0880f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0xbdd742e6)) (leaf 0x14624c42883)) (.fork (.fork (leaf 0xe214427849) (leaf 0x114e2226a)) (leaf 0x1fe3846f8d7))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xe9dcc252)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0xe21a432829) (leaf 0x14685c)) (leaf 0x54028)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0xd5da4346)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x12c6514a0)) (leaf 0x1fe3c4778af))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xfddf425e)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0x105175) (leaf 0x181efc2a8)) (leaf 0x1d638c35863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(prev h 0 6 (by decide))⟩,(up h 61 [62, 63, 45] (by decide))⟩,⟨⟨(conC h 5 (by decide)),(prev h 25 6 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 25, 49] (by decide)),(prev h 13 3 (by decide))⟩,(up h 83 [84, 67, 115] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 38 6 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 7 5 (by decide))⟩,(up h 73 [74, 89, 105] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 32 3 (by decide))⟩,(up h 115 [113, 123, 99] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 19 5 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 51 7 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(prev h 3 7 (by decide))⟩,(up h 65 [66, 73, 81] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 28 6 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(inc h 16 4 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(pinD h 45 0 (by decide))⟩,(filled h 19 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(prev h 10 6 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 35 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(inc h 22 2 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(bitC h 57 0 2 (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0xb8569236)) (leaf 0x3f04007d0f41d03603c)) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x134838)) (leaf 0x1f23846c859))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0xe45c124e)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x142e7e284)) (leaf 0x4007f8f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0xd1d9c244)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0xc216424819) (leaf 0x127e48276)) (leaf 0x1e23a4648a9))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xf8dea3d2)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x173ee02a0)) (leaf 0x15229c14827))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xc3d8023c)) (leaf 0x15224444885)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x11b62f26e)) (leaf 0x400708de1b834050060))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0xf05d9256)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x1576a754c)) (leaf 0x670ae13c24045086)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x12589a)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0x13165b27a)) (leaf 0x1f23d45a875))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x104e02262)) (leaf 0x1c2344678cd)) (.fork (.fork (leaf 0x106a0b) (leaf 0x2b5)) (leaf 0x1a2334648c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(inc h 2 3 (by decide))⟩,(low h 62 [61, 64, 58, 54, 30, 126] (by decide))⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 41 7 (by decide))⟩,(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(inc h 9 5 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 34 2 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 20 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 5 5 (by decide))⟩,(up h 68 [66, 72, 84] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 30 5 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(inc h 18 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(prev h 47 6 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(inc h 36 7 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 24 2 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(start h 2 (by decide))⟩,(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11402803) (leaf 0xb55632c4)) (leaf 0xfa1ec3a86d)) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x10ce12266)) (leaf 0x1f23846c8d5))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xe0dba372)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x13be704de)) (leaf 0x1fe3ec7b8df)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xce595242)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x124e42274)) (leaf 0x1f23c4748e5))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf6de625a)) (leaf 0x1822fc5e8b1)) (.fork (.fork (leaf 0x10616f) (leaf 0x16ced229c)) (leaf 0x13a2540e815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xc0d7a2f2)) (leaf 0x3105208c11021441004)) (.fork (.fork (leaf 0x1a21c430851) (leaf 0x117e2826c)) (leaf 0x1c237c6c8d1))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xecdd23a2)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x153ea028e)) (leaf 0x6604c)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xd85a9350)) (leaf 0x1c230450899)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x13d8ca)) (leaf 0x1e23bc76871))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1015fb260)) (leaf 0x19a32c6284d)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x188f0a2ac)) (leaf 0x1822f45089d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 34, 66] (by decide)),(prev h 1 4 (by decide))⟩,(up h 62 [61, 58, 54] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(inc h 26 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(prev h 13 7 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(prev h 39 7 (by decide))⟩,(up h 127 [125, 123, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 8 5 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 33 3 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 20 2 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩,⟨⟨(bitC h 54 0 2 (by decide)),(inc h 53 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 4 6 (by decide))⟩,(low h 66 [65, 68, 70, 82, 98, 2] (by decide))⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 29 5 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(prev h 17 3 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 46 6 (by decide))⟩,(filled h 37 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(prev h 11 4 (by decide))⟩,(up h 80 [76, 96, 112] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 120 [119, 118, 56] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 23 2 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [78, 80, 94, 96] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0xbad6e238)) (leaf 0x3f84007f0f41d83703e)) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0x1358ba)) (leaf 0x3e86f0dc1b63284d05a))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xe75c7250)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x148e8a288)) (leaf 0x2023fc788e1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xd3da0246)) (leaf 0x1b22844c819)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x129e4c496)) (leaf 0x1de3ac718cb))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xfb5ef3dc)) (leaf 0x19e32463847)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x17aeee2a4)) (leaf 0xf21a42c849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0xc758730c)) (leaf 0x19623c45883)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x11e635468)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0xf25dd3b8)) (leaf 0x1f22e45a8a9)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x15eeb6294)) (leaf 0x11221404805)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xdcdb224a)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x13466127c)) (leaf 0x1fe3dc6b8b7))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x108609264)) (leaf 0x1ae34c49853)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x2023fc7c8f7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(inc h 3 1 (by decide))⟩,(low h 63 [64, 61, 59, 55, 31, 127] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(pinD h 28 1 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 15 6 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 43 5 (by decide))⟩,(up h 128 [127, 120, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 10 2 (by decide))⟩,(up h 76 [80, 108, 12] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(prev h 34 6 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(prev h 21 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [36, 44, 52, 60] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(prev h 6 5 (by decide))⟩,(up h 69 [71, 65, 101] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 31 4 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(prev h 18 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 49 7 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(inc h 12 6 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(inc h 37 6 (by decide))⟩,(up h 123 [127, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 25 2 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xb3d60234)) (leaf 0xfa1ec2d83b)) (.fork (.fork (leaf 0xca12422805) (leaf 0x1338b6)) (leaf 0x1f23846c8d7))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xdfdb836e)) (leaf 0x1622a453829)) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x13a66d280)) (leaf 0x4007c8f61e83a05c078)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x121892)) (leaf 0x13225449885)) (.fork (.fork (leaf 0xf21842c857) (leaf 0x12363f272)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf5de4258)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x1696cb29a)) (leaf 0x3a06c0a813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xbed7623a)) (leaf 0x18a25444885)) (.fork (.fork (leaf 0xe218428849) (leaf 0x13683c)) (leaf 0x1fe3846f85f))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12a824)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x150e9a28c)) (leaf 0x60040)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xd75a7248)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12d6534a4)) (leaf 0x1fe3bc7386f))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xffdf825e)) (leaf 0x1b63346584b)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x184f022aa)) (leaf 0x1d232454889))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 1 1 (by decide))⟩,(up h 61 [62, 45, 29] (by decide))⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(prev h 13 5 (by decide))⟩,(up h 84 [83, 88, 20] (by decide))⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 39 4 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 74 [73, 76, 66] (by decide))⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 32 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 19 7 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 52 7 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 4 2 (by decide))⟩,(up h 66 [68, 74, 98] (by decide))⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 45 7 (by decide))⟩,(filled h 31 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 11 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 35 6 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 22 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [68, 84, 100, 116] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0xb9d6c2d6)) (leaf 0x1fe1fc3783f)) (.fork (.fork (leaf 0xa212423809) (leaf 0x110e1a268)) (leaf 0x1f23644c859))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xe5dc4250)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x145e84286)) (leaf 0x4007f8fa1ec3b86f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0xd2d9e244)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xf216424819) (leaf 0x128e4a492)) (leaf 0x1de3b4758e3))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xfa5ed25c)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x1776e72a2)) (leaf 0xa213424845))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xc4d82302)) (leaf 0x15222442809)) (.fork (.fork (leaf 0xba15429845) (leaf 0x11d633270)) (leaf 0x400708de1b8360680a0))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0xf15db256)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x15b6af55c)) (leaf 0x790ea1cc390610a2)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xdbdb024a)) (leaf 0x16a2a452825)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x13365f27c)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x106605262)) (leaf 0x1c234466891)) (.fork (.fork (leaf 0xf21d434859) (leaf 0x2bd)) (leaf 0x1c237c6e8db))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(prev h 2 6 (by decide))⟩,(up h 63 [55, 31, 127] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(inc h 27 5 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 42 6 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(inc h 9 7 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(prev h 34 4 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 21 2 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(prev h 5 7 (by decide))⟩,(up h 68 [66, 84, 4] (by decide))⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(inc h 31 2 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(inc h 18 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 48 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 12 4 (by decide))⟩,(up h 82 [84, 90, 18] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 37 4 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 24 5 (by decide))⟩,(up h 104 [102, 112, 72] (by decide))⟩,⟨⟨(up h 60 [58, 52, 44] (by decide)),(start h 6 (by decide))⟩,(cycle h [109, 110, 111, 112] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x11b806)) (leaf 0x3f04007d0e81b02e03c)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x10de14266)) (leaf 0x1f23846c8c9))) (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xe25bd24e)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0xea19431845) (leaf 0x142854)) (leaf 0x1fe3dc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x122894)) (leaf 0x16a2744a885)) (.fork (.fork (leaf 0xf21642a849) (leaf 0x126645274)) (leaf 0x1d2394648a9))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xf7de83ce)) (leaf 0x1822f4588a1)) (.fork (.fork (leaf 0x1e21c437831) (leaf 0x1706d929e)) (leaf 0xc21741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620840880f) (leaf 0xc1d7c23c)) (leaf 0x12e23c43883)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1378be)) (leaf 0x1c2364688a1))) (.fork (.fork (.fork (leaf 0x1520a412809) (leaf 0xeedd63aa)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x148860)) (leaf 0x7c078)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0xd95ab354)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x13065927a)) (leaf 0x1e23a458871))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1035ff260)) (leaf 0x3b06e0d019a3284604c)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x18c711620)) (leaf 0x17a2ec5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 62 [64, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 26 6 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 14 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 127 [123, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 74 [78, 66, 90] (by decide))⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(inc h 33 6 (by decide))⟩,(up h 116 [114, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(prev h 20 4 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [14, 16, 46, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 16, 24] (by decide)),(inc h 5 1 (by decide))⟩,(up h 67 [65, 71, 75] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 112 [108, 104, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 84] (by decide)),(prev h 17 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(pinD h 47 0 (by decide))⟩,(filled h 59 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(prev h 11 6 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 36 5 (by decide))⟩,(up h 120 [116, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 23 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 62 7 (by decide))⟩,(cycle h [89, 90, 93, 94] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xbc571238)) (leaf 0x14621c42883)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x113e2026a)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x129822)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1458da)) (leaf 0x2023e4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xd4da2342)) (leaf 0x1b62ec4d81b)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x13c8c8)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xfc5f13e0)) (leaf 0x3a06c0c918c31044048)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x17e6f52a6)) (leaf 0x1b634c2d853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x120890)) (leaf 0x13a2344280d)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x11fe38270)) (leaf 0x1de3a4738e3))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xf3de0258)) (leaf 0x1822f45d8b5)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x1626bd296)) (leaf 0xb21240c809)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x12681c)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0x1c218428821) (leaf 0x13f84e)) (leaf 0x1f23dc6c879))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x10960b414)) (leaf 0x1ba35469895)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0xb0d5a2b2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(inc h 3 4 (by decide))⟩,(up h 65 [66, 67, 81] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(inc h 28 4 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 128 [124, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(prev h 10 4 (by decide))⟩,(up h 77 [93, 109, 13] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 21 6 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 70 [66, 78, 6] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 31 7 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 19 3 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 50 7 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 124 [123, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 25 4 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x11a804)) (leaf 0x1f61fc3e87b)) (.fork (.fork (leaf 0x18a13424845) (leaf 0x10ae0e41a)) (leaf 0x1be35c69897))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0xdf5b736c)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x140850)) (leaf 0x3e47b0f41d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xcbd90240)) (leaf 0x1a62cc4b893)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x12263d272)) (leaf 0x1ce38c638a7))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xf55e3258)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x14d8ea)) (leaf 0x15e23c1780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x11d88a)) (leaf 0x14621441803)) (.fork (.fork (leaf 0xe214426849) (leaf 0x11562326a)) (leaf 0x1fe3846f8cf))) (.fork (.fork (.fork (leaf 0xce0dc13807) (leaf 0xeadce252)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0xf21a432829) (leaf 0x14fe9828c)) (leaf 0x5b036)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xd65a5348)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x12ce524a2)) (leaf 0x1fe3bc758af))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xfedf625e)) (leaf 0x1d636c668cb)) (.fork (.fork (leaf 0x10c175) (leaf 0x15587a)) (leaf 0x19231444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(pinD h 1 0 (by decide))⟩,(up h 61 [62, 63, 125] (by decide))⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(prev h 25 7 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(prev h 13 4 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 7 7 (by decide))⟩,(up h 73 [75, 89, 105] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 32 5 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 19 6 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(pinD h 52 1 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 65 [66, 81, 1] (by decide))⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 28 7 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 51] (by decide)),(inc h 16 6 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 45 5 (by decide))⟩,(filled h 26 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 10 7 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 35 5 (by decide))⟩,(up h 119 [117, 127, 87] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨⟨(bitC h 57 0 5 (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e05c07807) (leaf 0xb8d6a2d2)) (leaf 0x1fe1fc3b86f)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x10fe18268)) (leaf 0x1f236464899))) (.fork (.fork (.fork (leaf 0x2482903203405009411004) (leaf 0x1288a0)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x1438d6)) (leaf 0x4007f8fa1ec3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0xd259d244)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0xf21842c819) (leaf 0x128649490)) (leaf 0x1f23a464869))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x12e82c)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x151872)) (leaf 0x7e0ec1b833))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xc458123c)) (leaf 0x19226444885)) (.fork (.fork (leaf 0xea1642a853) (leaf 0x11c63126e)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0xf0dda256)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x157ea854e)) (leaf 0x790da1ac35061092)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xdb5af24a)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0x1be1842f81f) (leaf 0x13e84c)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0x105603404)) (leaf 0x1e2344668c9)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x2b9)) (leaf 0x1f23a46c8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 35] (by decide)),(prev h 2 4 (by decide))⟩,(up h 63 [59, 55, 127] (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 27 3 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩,⟨⟨⟨(low h 18 [17, 20, 26, 2, 50, 82] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(pinD h 42 1 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(inc h 9 6 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 34 3 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(inc h 5 6 (by decide))⟩,(up h 68 [66, 76, 100] (by decide))⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 30 7 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(inc h 18 4 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(prev h 47 7 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 12 3 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 47 [48, 15, 111] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(prev h 24 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(start h 4 (by decide))⟩,(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09404805) (leaf 0xb65652c8)) (leaf 0xfa1ec3685d)) (.fork (.fork (leaf 0x107145) (leaf 0x10d613266)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x12789e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x13ee764ea)) (leaf 0x1fe3ec6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xcf597242)) (leaf 0x1aa2644a885)) (.fork (.fork (leaf 0xf21842c855) (leaf 0x125643274)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xf75e73cc)) (leaf 0x2023045f8bd)) (.fork (.fork (leaf 0xe21bc34851) (leaf 0x14f8ee)) (leaf 0x14226410819))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x11e80c)) (leaf 0x11e22443883)) (.fork (.fork (leaf 0x106151) (leaf 0x118e2a26c)) (leaf 0x1c237c6c8a1))) (.fork (.fork (.fork (leaf 0x1520c414825) (leaf 0xeddd4254)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x1546a128e)) (leaf 0x73)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0xd8daa352)) (leaf 0x1c230450891)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x12fe5827a)) (leaf 0x1e23b474871))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0x1025fd260)) (leaf 0x1da3346284d)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1578fe)) (leaf 0x1f23a45c8a9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 18, 34] (by decide)),(prev h 1 6 (by decide))⟩,(up h 62 [61, 54, 46] (by decide))⟩,⟨⟨(bitC h 33 0 3 (by decide)),(inc h 26 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(prev h 40 6 (by decide))⟩,(up h 127 [125, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(inc h 8 7 (by decide))⟩,(up h 74 [76, 66, 106] (by decide))⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(inc h 33 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 20 3 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 67 [68, 65, 71] (by decide))⟩,⟨⟨(bitC h 39 0 2 (by decide)),(inc h 29 7 (by decide))⟩,(up h 112 [111, 108, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 84] (by decide)),(inc h 17 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 46 7 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(prev h 11 5 (by decide))⟩,(up h 80 [72, 96, 112] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 36 4 (by decide))⟩,(up h 120 [118, 116, 56] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 23 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [84, 92, 116, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xbbd70238)) (leaf 0x2003f87a0ec1b82f03e)) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x11361f26a)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xe7dc8250)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x149e8c288)) (leaf 0x2023fc708c1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0200320580a008) (leaf 0xd45a1340)) (leaf 0x13a26c4981b)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x12a64d498)) (leaf 0x3e8770ec1d63285506a))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xfbdf03de)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x1538f6)) (leaf 0x1aa34c2a853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a805) (leaf 0xc8589310)) (leaf 0x19a24446885)) (.fork (.fork (leaf 0xee1642b853) (leaf 0x11f637270)) (leaf 0x1da394718c5))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x12c8a8)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x14b8e6)) (leaf 0x5a09406805)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0xdd5b324a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1c21842c851) (leaf 0x134e6227c)) (leaf 0x1f23dc748d9))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x108e0a412)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x119882))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 3 3 (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 31] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 28 3 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 15 7 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 43 7 (by decide))⟩,(up h 128 [127, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 44, 76] (by decide)),(prev h 10 3 (by decide))⟩,(up h 77 [78, 73, 13] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 34 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 21 5 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 2] (by decide)),(prev h 6 7 (by decide))⟩,(up h 70 [72, 66, 102] (by decide))⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 31 6 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 50 1 (by decide))⟩,(cycle h [2, 6, 18, 22] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(inc h 12 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 37 7 (by decide))⟩,(up h 124 [123, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 25 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xb45612c0)) (leaf 0xfe1ec3583b)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x10c611266)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xe05b9370)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x13b66f280)) (leaf 0x4007c8f61e83a06c0b8)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0xcd593242)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xf21642b849) (leaf 0x13a8c4)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x12d82a)) (leaf 0x1fe3045f83f)) (.fork (.fork (leaf 0x1de1c43782f) (leaf 0x14e8ec)) (leaf 0x420740c815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0xbfd7823a)) (leaf 0x3105209411821441004)) (.fork (.fork (leaf 0x1a21c428849) (leaf 0x116e2626c)) (leaf 0x1fe37c6b85f))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0xec5d1254)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x1478de)) (leaf 0xc3)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xd7da834e)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12de544a6)) (leaf 0x1fe3bc5786f))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x130830)) (leaf 0x1d63346584b)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x1568fc)) (leaf 0x1822e450899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 1 2 (by decide))⟩,(up h 61 [63, 53, 29] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 26 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(prev h 13 6 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 39 6 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(inc h 8 3 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩,⟨⟨(up h 55 [56, 23, 119] (by decide)),(pinD h 53 1 (by decide))⟩,(cycle h [10, 12, 14, 16] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(inc h 4 4 (by decide))⟩,(low h 66 [65, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 29 3 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 17 2 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(pinD h 46 1 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(prev h 11 3 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(prev h 35 7 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [76, 80, 92, 96] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x11c808)) (leaf 0x3f84007f0f41b82f03e)) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0x111e1c268)) (leaf 0x1be36c698cb))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xe65c5250)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x144858)) (leaf 0x2023fc7c8e1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x123816)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x12964b494)) (leaf 0x1da3ac718cb))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xfadee3da)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x1528f4)) (leaf 0xc216428849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0xc6585308)) (leaf 0x1922a44c889)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x11de34466)) (leaf 0x1ca38c51863))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xf1ddc256)) (leaf 0x1f23045c8b5)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x14a8e4)) (leaf 0x3205404805)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xdc5b124a)) (leaf 0x1ca2d452885)) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0x133e6027c)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x107607262)) (leaf 0x1c234464851)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x63e)) (leaf 0x2023e4788e9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(pinD h 3 0 (by decide))⟩,(low h 63 [64, 61, 55, 47, 31, 127] (by decide))⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 27 7 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(inc h 15 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 128 [127, 124, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(prev h 34 5 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(prev h 21 3 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(prev h 6 3 (by decide))⟩,(up h 68 [76, 84, 100] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 31 3 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 18 6 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(pinD h 49 1 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [90, 66, 114] (by decide))⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 37 5 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 24 7 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(finish h)⟩,(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xb7567236)) (leaf 0x3f04007d0f41b02e03c)) (.fork (.fork (leaf 0xce15c24847) (leaf 0x10e615266)) (leaf 0x1c236464859))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xe35bf24e)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xca18c22825) (leaf 0x141e7c284)) (leaf 0x1fe37c5f87f)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0xd0d9a244)) (leaf 0x1aa2d44a885)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x13b846)) (leaf 0x1f23c4748a9))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xf85e93d0)) (leaf 0x2023045e8a1)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x1508f0)) (leaf 0x1c628c31823))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xc2d7e23c)) (leaf 0x18e25c47887)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11a62d26e)) (leaf 0x400708dc1b034050060))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x12b8a6)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x156ea6290)) (leaf 0x7f07e)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0xd9dac356)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x130e5a27a)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0x131832)) (leaf 0x370680cd1943104604c)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x18ff182b0)) (leaf 0x1f23dc5c8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(inc h 2 1 (by decide))⟩,(low h 62 [61, 64, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 26 7 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 50 [49, 34, 18] (by decide)),(inc h 41 5 (by decide))⟩,(up h 127 [111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(inc h 9 3 (by decide))⟩,(up h 74 [66, 90, 106] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(prev h 20 5 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(pinD h 55 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(inc h 5 3 (by decide))⟩,(up h 67 [71, 75, 99] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 30 3 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 47 5 (by decide))⟩,(filled h 62 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(prev h 11 7 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(inc h 36 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(pinD h 24 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [91, 92, 123, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xbcd722e2)) (leaf 0x12622c42883)) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x11462126a)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0xe8dca252)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x14ce9228a)) (leaf 0x42004)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xd55a3344)) (leaf 0x1422744d88d)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x12be5049e)) (leaf 0x1fe3c4778e7))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x12f82e)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x1548f8)) (leaf 0x1ca38c32863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0xc9d8c240)) (leaf 0x1a625c4a893)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x139842)) (leaf 0x1de39c718c7))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0xf45e1258)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x14c8e8)) (leaf 0xd212414809)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xde5b524c)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x136e6627e)) (leaf 0x1f23d46c879))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0x109e0c416)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0xb1d5c2b6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 3 5 (by decide))⟩,(up h 65 [66, 69, 73] (by decide))⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 28 5 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(inc h 16 2 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 44 6 (by decide))⟩,(filled h 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(prev h 10 5 (by decide))⟩,(up h 78 [77, 80, 70] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 35 3 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(pinD h 22 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(inc h 7 3 (by decide))⟩,(up h 73 [74, 75, 105] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 115 [113, 119, 99] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(inc h 19 4 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 51 1 (by decide))⟩,(cycle h [4, 20, 36, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(inc h 13 2 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(inc h 38 4 (by decide))⟩,(up h 124 [122, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 25 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xb355f2bc)) (leaf 0xfe1f43d83b)) (.fork (.fork (leaf 0x9a12422805) (leaf 0x10ae0e264)) (leaf 0x1ee37c6b8d3))) (.fork (.fork (.fork (leaf 0xc609411803) (leaf 0xdf5b724c)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x13866927e)) (leaf 0x4007c8f61d03605c078)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0xcb58f240)) (leaf 0x1a625c49883)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x121e3c272)) (leaf 0x1ee39c718a7))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xf4de23c2)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x14d86a)) (leaf 0x13e23c0f80f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x11d80a)) (leaf 0x12621441803)) (.fork (.fork (leaf 0xe21842884f) (leaf 0x114e22442)) (leaf 0x1c237c6b85f))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0xea5cd252)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1468dc)) (leaf 0x5602c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xd65a5246)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x12ce52278)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xfe5f525e)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0x108175) (leaf 0x181efc5f6)) (leaf 0x15229444885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(prev h 0 7 (by decide))⟩,(up h 61 [62, 63, 29] (by decide))⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 25 7 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 17 [18, 1, 49] (by decide)),(inc h 13 4 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 38 7 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(inc h 7 6 (by decide))⟩,(up h 73 [75, 65, 105] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 32 4 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(prev h 19 5 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(pinD h 52 0 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 65 [66, 73, 1] (by decide))⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(prev h 28 6 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(inc h 16 5 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(pinD h 45 1 (by decide))⟩,(filled h 21 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 10 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 35 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(bitC h 57 0 3 (by decide)),(prev h 59 7 (by decide))⟩,(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xb85692d0)) (leaf 0xfe1dc3785f)) (.fork (.fork (leaf 0xce12423807) (leaf 0x10f617268)) (leaf 0x1c23644c859))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x128820)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x143856)) (leaf 0x4007f8fa1dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xd1d9c336)) (leaf 0x16e25c49817)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x128649276)) (leaf 0x1f23a4648a9))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0xf95eb3d4)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x173ee05be)) (leaf 0xe21b41882d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xc3d802fe)) (leaf 0x15226444885)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x11be3026e)) (leaf 0x400708de1b836050060))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0xf05d93b0)) (leaf 0x1822e45b8a9)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x157ea8290)) (leaf 0x3905a0ac15021012)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xdadae24a)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x13165b4b4)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x105603262)) (leaf 0x1c2344668c9)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x2b7)) (leaf 0x1c2364688c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(prev h 2 3 (by decide))⟩,(up h 63 [59, 55, 47] (by decide))⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 27 2 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(pinD h 42 0 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(prev h 9 5 (by decide))⟩,(up h 75 [73, 91, 11] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 34 3 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(prev h 20 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 55 7 (by decide))⟩,(cycle h [22, 24, 54, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 5 5 (by decide))⟩,(up h 68 [66, 76, 84] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(inc h 30 6 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(prev h 18 3 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 47 7 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(inc h 12 2 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 36 7 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(inc h 24 3 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(start h 3 (by decide))⟩,(cycle h [100, 104, 108, 112] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0xb5d642c6)) (leaf 0xfa1ec3a85d)) (.fork (.fork (leaf 0x105145) (leaf 0x10ce12422)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x12781e)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x13e6754e8)) (leaf 0x1fe3ec778df)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xced96242)) (leaf 0x16a2644a885)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x124e42482)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xf75e725a)) (leaf 0x1822fc5e8a1)) (.fork (.fork (leaf 0x108a0f) (leaf 0x14f86e)) (leaf 0x13225c0c817))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xc157b2f4)) (leaf 0x2904a08c11021441004)) (.fork (.fork (leaf 0x2a03403005109c13024010) (leaf 0x11862926c)) (leaf 0x2023846f8d9))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0xed5d3254)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xf21a424829) (leaf 0x153ea053e)) (leaf 0x70060)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d815) (leaf 0xd8daa248)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x12f65727a)) (leaf 0x1e23bc74871))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x101dfc260)) (leaf 0x1a23346284d)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x15787e)) (leaf 0x202384608a1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(prev h 1 5 (by decide))⟩,(up h 62 [61, 58, 46] (by decide))⟩,⟨⟨(bitC h 33 0 2 (by decide)),(prev h 26 4 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 40 5 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 8 6 (by decide))⟩,(up h 74 [76, 66, 90] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(prev h 33 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 20 3 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 4 7 (by decide))⟩,(low h 66 [65, 68, 70, 74, 82, 2] (by decide))⟩,⟨⟨(low h 40 [39, 38, 36, 48, 8, 104] (by decide)),(inc h 29 6 (by decide))⟩,(up h 112 [111, 108, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(inc h 17 4 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(prev h 46 6 (by decide))⟩,(filled h 47 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 46] (by decide)),(inc h 11 5 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(inc h 36 3 (by decide))⟩,(up h 120 [119, 116, 56] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 23 3 (by decide))⟩,(up h 102 [104, 98, 38] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [80, 96, 112, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xbb56f238)) (leaf 0x3f84007f0f41d83705e)) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0x112e1e26a)) (leaf 0x1c23746d8cd))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xe75c738c)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x14968b288)) (leaf 0x2023fc788c1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xd45a1246)) (leaf 0x3605c0a01322584a088)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12a64d276)) (leaf 0x1f63ac718cb))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xfbdf025c)) (leaf 0x19231c43847)) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x153876)) (leaf 0x19a32c2684b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xc7d8830e)) (leaf 0x19a23445885)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x11ee36270)) (leaf 0x1d638c51863))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x12c828)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x14b866)) (leaf 0x3a05406805)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xdcdb2362)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x1346614c0)) (leaf 0x1fe3dc5b877))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x108e0a264)) (leaf 0x1b634c49853)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x119802))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 3 2 (by decide))⟩,(low h 63 [64, 61, 59, 55, 47, 127] (by decide))⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(inc h 28 2 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 15 6 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(inc h 43 6 (by decide))⟩,(up h 128 [127, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 10 3 (by decide))⟩,(low h 76 [75, 74, 80, 68, 92, 108] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 34 7 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 21 5 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 6 6 (by decide))⟩,(up h 70 [69, 66, 102] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 31 5 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(pinD h 50 0 (by decide))⟩,(cycle h [2, 6, 10, 14] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(prev h 12 6 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(prev h 37 6 (by decide))⟩,(up h 123 [127, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xb4561234)) (leaf 0x1f61f43d83b)) (.fork (.fork (leaf 0x18a12422805) (leaf 0x10be10266)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0xe05b924c)) (leaf 0x1d22a453829)) (.fork (.fork (leaf 0x1c619431823) (leaf 0x13ae6e280)) (leaf 0x4007c8f61e83a06c078)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0xccd92242)) (leaf 0x16a2644a893)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x13a844)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xf5de43c6)) (leaf 0x1fe3045f89f)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x14e86c)) (leaf 0x1a624c29813))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xbf57723a)) (leaf 0x3105209411822042804)) (.fork (.fork (leaf 0xe214424811) (leaf 0x11662526c)) (leaf 0x1fe37c6d85f))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x12a8a4)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x14785e)) (leaf 0x43)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xd7da8248)) (leaf 0x1c23045089d)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12de54278)) (leaf 0x1fe3bc6786f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1005f925e)) (leaf 0x1d63346588b)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x1857032aa)) (leaf 0x1722d44c895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(inc h 1 2 (by decide))⟩,(up h 61 [62, 29, 125] (by decide))⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 26 2 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(inc h 13 6 (by decide))⟩,(up h 84 [83, 116, 20] (by decide))⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(inc h 39 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(inc h 8 2 (by decide))⟩,(up h 74 [73, 76, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(prev h 19 7 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 53 0 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 4 3 (by decide))⟩,(low h 66 [68, 70, 74, 82, 98, 2] (by decide))⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 29 2 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(pinD h 46 0 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [78, 96, 112] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(inc h 35 7 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 22 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [74, 76, 90, 92] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0xba56d2d8)) (leaf 0x3f84007f0ec1b82f03e)) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0x11161b268)) (leaf 0x1ba36c698cb))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xe5dc4386)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xee19c31827) (leaf 0x146685286)) (leaf 0x4007f8fa1ec3b86f0be)))) (.fork (.fork (.fork (.fork (leaf 0x13216410819) (leaf 0xd2d9e33a)) (leaf 0x1b22644a819)) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0x12964b276)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xfadee25c)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x152874)) (leaf 0x19231c24847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xc5d84306)) (leaf 0x19222442809)) (.fork (.fork (leaf 0xea15429845) (leaf 0x11de34270)) (leaf 0x1ce39471863))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf15db3b4)) (leaf 0x1822e45a8a9)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x14a864)) (leaf 0x10a20c02803)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xdbdb035e)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xfe17c2b81f) (leaf 0x13365f4bc)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x106e06262)) (leaf 0x1e2384688c9)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x2bf)) (leaf 0x2023fc708df))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(prev h 2 7 (by decide))⟩,(low h 63 [64, 59, 55, 47, 31, 127] (by decide))⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 27 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 15 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 42 7 (by decide))⟩,(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 44, 76] (by decide)),(prev h 9 7 (by decide))⟩,(up h 76 [74, 108, 12] (by decide))⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(inc h 34 5 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 21 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(prev h 6 2 (by decide))⟩,(up h 68 [66, 100, 4] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 31 3 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 18 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 49 0 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 47 [43, 63, 15] (by decide)),(prev h 37 4 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 24 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(start h 7 (by decide))⟩,(cycle h [111, 112, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x11b886)) (leaf 0x3f03e87a0e81b02e03c)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x10de14426)) (leaf 0x1c236464899))) (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0xe2dbe24e)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xea19431825) (leaf 0x1428d4)) (leaf 0x1fe3bc6f8bf)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xd0599244)) (leaf 0x13a25442815)) (.fork (.fork (leaf 0xb215424819) (leaf 0x126e46274)) (leaf 0x1f23c4748c9))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0xf85e925a)) (leaf 0x2023045e8b1)) (.fork (.fork (leaf 0xe21b434851) (leaf 0x1706d95b0)) (leaf 0x1422741081d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xc257d23c)) (leaf 0x14e23c43883)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x119e2c26e)) (leaf 0x2023846c861))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x12b826)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x1488e0)) (leaf 0x7e07c)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xd9dac248)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x1306594b0)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0x103e00260)) (leaf 0x3b0680cd1943104604c)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x158880)) (leaf 0x1822f45c8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(pinD h 2 1 (by decide))⟩,(low h 62 [61, 58, 54, 46, 30, 126] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 26 6 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(inc h 14 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 127 [119, 111, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 9 2 (by decide))⟩,(up h 74 [78, 66, 10] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 33 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(inc h 20 5 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨⟨(up h 56 [54, 52, 40] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 5 2 (by decide))⟩,(up h 67 [65, 71, 83] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 30 2 (by decide))⟩,(up h 112 [108, 128, 48] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 47 1 (by decide))⟩,(filled h 61 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(inc h 11 7 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(prev h 36 5 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 23 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [90, 92, 94, 96] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xbc5712e0)) (leaf 0x10e21441803)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x113e2043e)) (leaf 0x1fe3846f8db))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1298a2)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x14c69128a)) (leaf 0x2023c4708c1)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0xd55a3246)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x12be50278)) (leaf 0x1fe3c4778eb))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0xfcdf225c)) (leaf 0x360680c918c31044048)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x154878)) (leaf 0x1fe37c3f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xc958b240)) (leaf 0x340580a012223044010)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x11fe3846e)) (leaf 0x1d239c718c7))) (.fork (.fork (.fork (leaf 0x5a0ac1280d) (leaf 0xf3de03be)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x14c868)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x12689c)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x13f8ce)) (leaf 0x1f23d474879))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x109e0c264)) (leaf 0x1ea35469895)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0xb155b2b4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(prev h 3 4 (by decide))⟩,(up h 65 [66, 67, 1] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(prev h 28 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 44 5 (by decide))⟩,(up h 128 [120, 112, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(inc h 10 5 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(inc h 35 3 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(inc h 21 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [47, 63, 111, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(inc h 7 2 (by decide))⟩,(low h 72 [70, 68, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 31 7 (by decide))⟩,(up h 115 [116, 113, 99] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 6] (by decide)),(prev h 19 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 51 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 124 [122, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 25 5 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x11a884)) (leaf 0xfa1ec3583b)) (.fork (.fork (leaf 0xaa12422805) (leaf 0x133836)) (leaf 0x1c23646b8c9))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0xdfdb824c)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1c619c32863) (leaf 0x1408d0)) (leaf 0x4007c8f61e83605c078)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x121812)) (leaf 0x1a62cc49883)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x122e3e272)) (leaf 0x1f23c4748e7))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0xf55e33c4)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x168eca29a)) (leaf 0x19e23c2780f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xbe57523a)) (leaf 0x12a23444885)) (.fork (.fork (leaf 0xe21842884d) (leaf 0x115623444)) (leaf 0x1fe3846f89f))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0xeb5cf252)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0xd219424829) (leaf 0x15069928c)) (leaf 0x5d03a)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x124898)) (leaf 0x1c23045089f)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x12d653278)) (leaf 0x1fe3bc7586f))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0xff5f725e)) (leaf 0x1b63346588b)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x1558fa)) (leaf 0x19a31446885))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(pinD h 1 1 (by decide))⟩,(up h 61 [62, 53, 29] (by decide))⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(inc h 13 5 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(pinD h 39 1 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 73 [65, 89, 105] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 32 6 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(prev h 19 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 52 6 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 4 1 (by decide))⟩,(up h 66 [68, 70, 74] (by decide))⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(prev h 28 7 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(inc h 16 7 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 45 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 80 [79, 96, 112] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 35 6 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(inc h 22 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xb956b2d4)) (leaf 0xfe1dc2f83f)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x110619268)) (leaf 0x1f236464859))) (.fork (.fork (.fork (leaf 0x10b125) (leaf 0xe55c3250)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x145683286)) (leaf 0x4007f8fa1ec3b85f07e)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xd259d338)) (leaf 0x1b22844c895)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x128e4a276)) (leaf 0x1f23a454869))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x12e8ac)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x176ee62a2)) (leaf 0xfe1ec1f83b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0xc4581300)) (leaf 0x1922a444885)) (.fork (.fork (leaf 0xb215429815) (leaf 0x138840)) (leaf 0x400708de1b836068060))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0xf0dda3b2)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x15aeae55a)) (leaf 0x3906a0cc19021022)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xdb5af35c)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0x13e8cc)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x105e04262)) (leaf 0x1e2384688cd)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x2bb)) (leaf 0x1c2374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 2 5 (by decide))⟩,(up h 63 [59, 47, 31] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 27 4 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩⟩,⟨⟨⟨(bitC h 17 0 5 (by decide)),(inc h 15 2 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 42 5 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(prev h 9 6 (by decide))⟩,(up h 76 [74, 80, 108] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 34 4 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 56 6 (by decide))⟩,(cycle h [29, 31, 61, 63] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(prev h 5 6 (by decide))⟩,(up h 68 [66, 84, 100] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(pinD h 31 0 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(prev h 18 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(prev h 48 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 12 3 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(inc h 24 4 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(start h 5 (by decide))⟩,(cycle h [102, 104, 110, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a11412805) (leaf 0xb6d662ca)) (leaf 0xfa1d43685d)) (.fork (.fork (leaf 0xae13c24847) (leaf 0x10d613424)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0xe1dbc24e)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xd219431825) (leaf 0x13f6774ec)) (leaf 0x1fe3dc778df)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x122814)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x125e44274)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xf7de825a)) (leaf 0x1822fc5c8a1)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x16fed829e)) (leaf 0x13a26c0e81b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x11e88c)) (leaf 0x12e23c44887)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x13783e)) (leaf 0x1c237c50861))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0xee5d5254)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x1546a1540)) (leaf 0xf3)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0xd95ab248)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x12fe584ae)) (leaf 0x1e23b458871))) (.fork (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0x102dfe260)) (leaf 0x3b06e0d019a3104604c)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x18c7112ae)) (leaf 0x1722dc5a8b3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [18, 34, 66] (by decide)),(prev h 1 7 (by decide))⟩,(up h 62 [58, 54, 46] (by decide))⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(prev h 26 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(inc h 14 2 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 40 7 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 33 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 20 4 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 54 6 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 67 [68, 71, 75] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 112 [111, 80, 48] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(inc h 17 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 46 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(inc h 11 6 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(prev h 36 4 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 13] (by decide)),(inc h 23 5 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0xbbd702de)) (leaf 0x12621c42883)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11361f43c)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xe7dc838e)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x14585a)) (leaf 0x2023e4788c1)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xd4da2246)) (leaf 0x1b62744d81b)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x13c848)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xfc5f125c)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x17def42a6)) (leaf 0x1ae34c2b853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x120810)) (leaf 0x19a27446885)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x11f63746c)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xf35df258)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x161ebc296)) (leaf 0x11e21c07807)))) (.fork (.fork (.fork (.fork (leaf 0x420740c811) (leaf 0xdd5b3364)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x134e624c2)) (leaf 0x1f23dc74879))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x10960b264)) (leaf 0x1b235469895)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0xb0559232))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(prev h 3 3 (by decide))⟩,(up h 65 [66, 67, 73] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 28 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 15 7 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 10 4 (by decide))⟩,(up h 77 [78, 109, 13] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 21 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 70 [66, 78, 102] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 31 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 19 2 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 50 6 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 8] (by decide)),(prev h 12 7 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(prev h 37 7 (by decide))⟩,(up h 124 [123, 116, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 25 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a09402803) (leaf 0xb4d622c2)) (leaf 0x1f61fc3d83b)) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x10c611420)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0xe0dba24c)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x13be70280)) (leaf 0x1fe3ec5d87b)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0xcdd94242)) (leaf 0x16a25449885)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x124641274)) (leaf 0x1d239c648a9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x12d8aa)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x16c6d129c)) (leaf 0x1322540c815))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xc057923a)) (leaf 0x3105209411021441004)) (.fork (.fork (leaf 0xe218428811) (leaf 0x11762726c)) (leaf 0x1c237c6e8a1))) (.fork (.fork (.fork (leaf 0x1520c414827) (leaf 0xecdd2254)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x15369f28e)) (leaf 0x64048)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0xd85a9248)) (leaf 0x1822844c891)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x13d84a)) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1308b0)) (leaf 0x19a32c4584b)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x1887092ac)) (leaf 0x1c236450899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 18, 34] (by decide)),(prev h 1 3 (by decide))⟩,(up h 61 [63, 29, 125] (by decide))⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 26 3 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(inc h 13 7 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 39 7 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(inc h 8 4 (by decide))⟩,(up h 74 [73, 66, 90] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(inc h 33 2 (by decide))⟩,(up h 116 [115, 100, 84] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 53 6 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 4 5 (by decide))⟩,(low h 66 [65, 68, 74, 82, 98, 2] (by decide))⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 29 4 (by decide))⟩,(up h 112 [111, 110, 80] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 84] (by decide)),(inc h 17 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(inc h 46 5 (by decide))⟩,(filled h 35 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(inc h 11 4 (by decide))⟩,(up h 80 [76, 72, 96] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [76, 80, 108, 112] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x11c888)) (leaf 0x3f84007f0f41d82f03e)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x13583a)) (leaf 0x1f637c6d8d3))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0xe6dc6250)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x1448d8)) (leaf 0x2023fc7c8c1)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x123896)) (leaf 0x14226444819)) (.fork (.fork (leaf 0x1b21e42c819) (leaf 0x129e4c276)) (leaf 0x1f63bc758e3))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xfb5ef25c)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x17a6ed2a4)) (leaf 0xe21a428849))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0xc6d8630a)) (leaf 0x1922a444809)) (.fork (.fork (leaf 0xea15429815) (leaf 0x11e635270)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xf1ddc3b6)) (leaf 0x1722d454899)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x15e6b5294)) (leaf 0x9211404805)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xdc5b1360)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0x1be1fc2f81f) (leaf 0x133e604be)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x132834)) (leaf 0x1b635c69853)) (.fork (leaf 0x1f21e434859) (leaf 0x2023fc788ef))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(pinD h 3 1 (by decide))⟩,(low h 63 [64, 61, 59, 47, 31, 127] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(inc h 15 5 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 76 [80, 68, 12] (by decide))⟩,⟨⟨(up h 44 [60, 12, 108] (by decide)),(inc h 34 6 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 21 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 57 6 (by decide))⟩,(cycle h [36, 40, 52, 56] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(prev h 6 4 (by decide))⟩,(up h 68 [84, 100, 4] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 31 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 18 6 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(inc h 49 6 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 12 5 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 47 [63, 15, 111] (by decide)),(prev h 37 5 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 60 [52, 44, 124] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xb7d68236)) (leaf 0x3f04007d0f41d02e03c)) (.fork (.fork (leaf 0xae12423807) (leaf 0x10e615428)) (leaf 0x1f23846c899))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xe3dc024e)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x14267d284)) (leaf 0x3fc7d0f61dc3785f07e)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0xd159b244)) (leaf 0x16e2644b893)) (.fork (.fork (leaf 0xf21842c849) (leaf 0x13b8c6)) (leaf 0x1f23c474869))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xf8dea25a)) (leaf 0x400608be1702c050040)) (.fork (.fork (leaf 0x1e21c434851) (leaf 0x1736df2a0)) (leaf 0x620b414825))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xc357f2fc)) (leaf 0x15222443885)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x11ae2e26e)) (leaf 0x400708de1b034050060))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0xefdd8256)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1576a7290)) (leaf 0x2702e03c04005006)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x12581a)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x130e5a4b2)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x1318b2)) (leaf 0x3b06e0d019a3286204c)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x2b3)) (leaf 0x1fe3dc5f8b7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 2 2 (by decide))⟩,(low h 62 [61, 64, 58, 46, 30, 126] (by decide))⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(prev h 26 7 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 41 6 (by decide))⟩,(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(inc h 9 4 (by decide))⟩,(up h 75 [76, 73, 91] (by decide))⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 20 6 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 56 [52, 40, 120] (by decide)),(inc h 55 6 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(prev h 5 4 (by decide))⟩,(up h 68 [67, 66, 84] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 30 4 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(inc h 18 2 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(inc h 47 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 36 6 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 24 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(start h 1 (by decide))⟩,(cycle h [91, 95, 123, 127] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xbd5732e4)) (leaf 0x14622c42883)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x114621440)) (leaf 0x1c237c6d85f))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0xe95cb252)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x14d69328a)) (leaf 0x4e01c)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xd5da4246)) (leaf 0x13a26c4a88d)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x12c651278)) (leaf 0x1fe3c4778cf))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0x12f8ae)) (leaf 0x1b633c668cb)) (.fork (.fork (leaf 0x2e83d03c0750e41902a034) (leaf 0x1816fb2a8)) (leaf 0x1ce38c33863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0xca58d240)) (leaf 0x1a625449883)) (.fork (.fork (leaf 0xee15c29847) (leaf 0x120e3a272)) (leaf 0x1de39c718a7))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xf45e13c0)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1656c3298)) (leaf 0x11e22c0780b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0xdedb624c)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x13766727e)) (leaf 0x1f23a46c879))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x10a60d264)) (leaf 0x1be3646b8d3)) (.fork (leaf 0xfe1f43d86b) (leaf 0xb255d2b8))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 3 6 (by decide))⟩,(up h 65 [66, 69, 81] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 28 5 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(inc h 16 3 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(inc h 44 7 (by decide))⟩,(filled h 13 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 10 6 (by decide))⟩,(up h 78 [77, 74, 70] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 35 4 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨⟨(low h 58 [57, 60, 50, 42, 26, 122] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(inc h 7 4 (by decide))⟩,(up h 73 [74, 65, 105] (by decide))⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(inc h 32 2 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(prev h 19 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 51 6 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(inc h 13 3 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 38 5 (by decide))⟩,(up h 124 [116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 25 6 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x35466a8873f08f21cf402887429aa301543a14d499a9e35244a34d4f9272346449d4d499a92351c6a18935124635546a788d7117e230445688a1012e225a6a7cd4b1a9234ec69f8bfd1a8634e449a8d55126e247c6a9890b11e2353c42e886f1aa221fc44788a29aab24944918795118d354e492892311f21e6c47d4d519a7634fc5fe8d39124a248c47888f311be238446988bd1a9e2174437887f111e227c44b8899019612ec39f4d4f91c2237c492892310aa215c06684bd0e7d35266a58d491241352e4898d11122935266a48d431a8e243c48888f911f6352c45088c117ee23c46a6c8df0f2e23825fbcbf711ad352e47d88f9112e1e4444c4d479a86351c4534d439a8634e44484d439a862ff44404d439a7e350c4384d499a76352269fcd3b1a7e217a69dcd3b1a1a212a69dcd3b1a8a34dc41a8837105a20bc40f880b100a1dc44034d499a9234fc6a18d471a722ff447b8bf711ae23d447088df10be21c44408891114e230445088a3112e2264447887f10de217442a885701a212fc39f4bf79a8e34ec6868d3f1a862ff469c8d3d17ee35044528835117e212c46c885f117621c445088811121351e6a38d391125351e6a38bfd1105351e6a18d4710e5350e69f8d4310c534fe69f8d0d109934fe69d8d3f107534ee6a28d3b1041351640c8d0b103535066a088c69a93352469c8bfd1a8e350c6868d3f11b623744638d3d117e2fdc4528893110621cc431884d10723506416877b105d2fde46388970f1e226269ec8c7115a1e4c4574d499a92350c6a38d3917fa343469d88c3118a22b44578d3d109a218c439888311262294453889711222204438885f10962fdc4108835013220b25fbc81917ee206a69ecd3f1a7620e441d882f1042328c40d4d499a9234e45fe8d471a86343469f8d3b1a6e22a445588971126220c439886110c621544268839107620b44118013100a202a6a1cd0d1a86213a686c8431a1a21126a4cd391a92225269cc8871a2e22226a4cbfd1a9222125fec8771a1e21e26a4cd471a9221d26a3cd471a8621944338855109e210c5fe88449a9335246a388689a93352469c88529a93352469e88409a9335246a0882a9a9335246a288169a932fac5f488029a8f34e46a188509a7334f469c883e9a7b350469e88289a8335146a088149a8b2fa45f388009a8734e469f883c9a7334f469c88269a7b350469e88129a832f9c5f287fe9a7f34e469d88249a7334f469c88109a7b2f945f187fc9a7734e469b880e9a732f8c5f087fa9a6f2f845ef87f89a6734cc5d44d35974e34ce3aa8ba49a4f349c5444d319a4e2a1a697cd27150934b66938a829a57349c5404d2994fe349e3a58a7c9a4b00243e0800a9a4700243df800a9a4300243de800a9a3f00143dc80069a3b00143db80069a3700143da80069a3300243ce800a9a2f00143c580069a2b00043c380029a2700043c280029a2300043c180029a1f00043c080029a1b00043bf80029a1700043bb80029a131d5c3a687689a0f1d543a587669a0b1d343ab87649a071d2c3aa87629a031acc0054cff8d62002a67ec6af001533ee356800a99f31aac0054cf78d52002a67ac685001533ce341800a99e31a040054cef8cfe002a676c67d001533ae33d800a99d319e40054ce78cea002a672c00b0ce60022671c00b0ce20022670c00b0cde002266fc00b0cda002266ec00b0cd6002266dc62f000d3366316800699af18ac0034cd58c0a001a669c603000d33463008006999f17fc0034ccd8bf6001a665c5f9000d33262fb8006998f17d40034cc5800e17cc0024cc3800e17c40024cc1800e17bc0024cbf89ba002a65ec4db001532ee26c800a9973135c0054cb7890e001a65ac485000d32ce2418006996312040034caf88fe001a656c47d000d32ae2388002995311740014ca788b6000a652c4590005328e22b8002994311540014c9f86ba002264ec35b0011326e1ac800899330d5c0044c9786aa002264ac32d0011324e195800899230ca40044c8f864e0022646c3250011322e191800899130c840044c87863a0022642c31b0011320e18c800899030c5c0044c7f862a002263ec313001131ee0048311001531e6004830f001531de004830d001531d6004830b001531ce0048309001531c60048307001531be15b800498db0ad40024c6b85660012634c2b10009319e141800498cb0a040024c6384fe0012630c27d0009317e13d800498bb09e40024c5b84ee001262cc2750009315e139800498ab09bc0024c5384da0012628c26b0009313e1348004989b099c0024c4b84ca0012624c2630009311e0028261000d3116002825f000d310e002825d000d3106002825b000d30fe0028259000d30f60028257000d30ee11f8000987308f40004c378476000261ac239000130ce0cd8000986306640004c2f832e0002616c195000130ae0858008985304240044c27820e0022612c1050011308e0818008984304040044c1f81fe002260ec0fd0011306e0788000983303bc0004c1781da000260ac0eb0001304e0358004982301a40024c0f80ce0012606c0650009302e0318004981301840024c0780be0012602c05d0009300e02d8004980301640004bff80ae00025fec04500012fee021800097f301040004bf7804e00025fac02500012fce011800097e300840004bef803e) (q (ReplayFast.packedGroup 6 0x1cec788c5eb0cb93c3e3a1877503193c362c085850e8e06bc3a24f0b8096044c0c44f099d560fac70a4f078e8211b4351850e9bc30d246f0874e9e0b03ec2688ef301c93c0e05f80c51a053c063ac861f1bce1c1a608c74703d630440f74eff826e04ac6834efd883a1d6a76dc7590aba3b6c3a283cb07e53bee2e085cb0ec13be60fc85830e8d3bde3a986330c7e198277ac4c909a23a84779c2c70ea53bc60ff87491ddf161c3a24eed80a6037a667c7530cc2333c32e4eeb8b1a16143a2812b036a3952774c131026a1d7a773c1ed0e8d3b963a28ec103a20234098875e9dc71cfc070878d01c53b8639e84530f8a1132766cecd0de61d1276fc73f009a038276ec2370ea13b6e2b682a50eb13b660a48d069daf012c16380de9c570ec41048e2a9dab3b54207875c9dab1c3c3ad840b0e8d3b4e3ac869d1bce1c22768c3010ea53b3e38487589d9b379c1ea87589d97039c39f4ec98e8a3b0429781b90e8d3b1e3ac86271d453b1638087589d8702bc3b680b29d83073c3a24ebf8b0a16043a287470372073a75ec3f30eb13aee293852d1d7307b43a34e0f9c1e1d6a75bc5210a4a1d0c3a08eb5822e0622759c2d1058e0b343a9865d1d63179c3a84eaf88c6143a756c75d0e5e1b9c2c287269d570edc37087589d5335841d58e990da63812753c203046d3a9630786071a0932663a181890322309464c8d069d471d6434d87009d43037c39f4e9f80f201bc6814e9d99c633741c48e950eb93a6e115874e9d331af435d8d089d2f07343a24e958d8e1b246844df389e237ca749c5eb0bda0e8a72ece5d0eb53a463a9865d0fd61992747c75b076a1082746c74106960582745c5a508953a2634e869f1d053a1e08d84e90e813a1635186a51d0705843a04e819cb20eaa73fc74102c2320419a8d069cfb189c73dc2ad0e9d39e60e587449ad31d643968d689cef39641d64e758e9e169423386a30bc616d2736ce6d164d39ae7358b769ce739b45944e719cda2caa737ce6b16f139b65918d1d164939ae5b98d2316e938be7178b3a9cd338bc59e4e679c5e2cfa732cb4b05c62d32731cb9307122e52730c3a3074e31fc72c4e5f8802107272ec7350eba0db420184209cb7348418f4e5986fa0ddc6834e5786da391a72ac1d30e89394e31c875b059e1d42728cd1b076609c2714c75d085638a41be8d069c9f0dac20e4e4d82c61d02725c6e11c9310643ad4e478e5e1d6c3ae8e4588061072721c2310e9d39063a984cb0e7218dc2f1865c9c7f1d3c11787af046538f6117874e9c770a6c1478d029c730a5c1458d029c6f107c3ad4e358dc238ce20d875a9c6313fc0a087449c5f2cdc68f8b389c5b138428b4e2b86860c7a64bc743192e327c0c74e298856326c2174e27835e0712712c7070eb1388e3218d049c4306a429187409c3f1c943ae4e1d8c3e384a70dcd5b0926124470cc0df1c2f012c39e4e158e0a1fc43804e138c4a18a43a7824905f53846396861f0e0d383e1d984189c0b348435c8e049c1b1d743908cdb0e4d382e3a0815f02c23074704cc911a0d381e01a84690e7938162d686769c071d041a98e018076057a6ffc24d074537f664c8c9d075537ee3a285570aa214ac66a8d049bf318ec6824df78e8a14a428285569beb3414295849f0aa937ce27e8d089be3128c2aa4def8d1a1a5c6844ded86da37ae0d383a29bd317b412887529bcf1bbc374874507ba1d726f2c2d1059a19746f1c5e30ea137861a5834d0e82377e236850e9bbb0a941578ddb8cbe1d4a6ecc743024606226ebc07501bd3756202870f0eb9374e3a1818f1ba305b40b98d069b9f046c3a14dcd8c42187c30c80ad00761d3a6e5cd5b00ee150a6e4c4310eb9371e14a82891a053716217875c9b871d1427885290aad370639b87489b7f1d6438387ed0e0936f611a874e9b771d4c3ac861f0e5a1c1c37287530916125c6658d050c76198a6dccbdd17d9345668a8b029b6f34545804db59a2a2bfa6d9cd1515f9357e6af89ca9b63357c4e44daf9abe271a6d6cd5f138936ae6af89c29b53357c4e04d499a9225626a7cd4f1289369e6a789429b4b353c4a04da39a9e24fa6d0cd4f1279352e6a5891e9b3f352c48e4d9d9a96246a6cdcd4b123136666a589169a8f351c4864d979a8e242a6a1cd4311dd36566a188ec9a7f34fc45c4d939a7e22da6aecd5d113936466ae889a9a7334e44464d8f9a72222a5fecbfd10f936365fe887a9a7734ec4364d579aae216a6c5cd5710b1343668688489b1334344234d459a8a207a6c3cd45103934de69b880c9b0b34dc4054d8397be1fda6c0c755077d35fe3a582109afb1d2c1074ccb999618cc6824d7b8ea6197432f8ccb0fd234126bcc01d0e7935de0e887449aeb1d6c1f5833d066235ce683840706c210826b8c1690e8135be34b87089adb13bc27b8d089ad71d642b48d698dce1c0a6b3c2fb18ae0bfa6b2c09100ee0a440594d6389e6140c6844d6186f60e0c6834d1595f2345457d4d5f937a344c4df4bf785fa1d4a6a3cd4311e6351c5fb4d59812602543a28d03094a346c6824d439a7e350c6ac4d479a86351c4604d3f9aba34fc44f4d439a7e350c4514d5d912e22646adc07b0e7e126c03e873c9ab322f446988d51a7a22da69fcd3f1a72223a69fcd3f17fa21fa69fcd3b1a7e21ba69dcd571a7621726abc85510ae) (ReplayFast.packedGroup 6 0x1cfa76dc56d1db539fe73f8d709bcb0b1c6f24e139c261d4a7d2c46d1f493c2e78587429c5734847154f1b8d363c6a850c5790e913c267a88f089d7f3be475f4e119c221d6284fc3f10eb13cb679687429ddf3bbc3a4509d9a2e01b2685cd0b0051426e692835ea13307c43a3509783d61d1a84ac1c90e89344e689851aa127167c3a44d119a22130a848c18b0e85423e116874ea11b0fc43ac508b8e421d72844c71f0eb9421e00d873ca10b059c3a0508382ca1d02840c15f0e8141fe2a88744a0fb1c0c3ac507b8e161d6283cc5590e8941de2ab8744a0eb154c3a250738cca1d4a838c6610ea541be3338752a0db198c3a9506b8bba1d42834cd1f0c61419e69286b49ab3021c6ac50658b721d3a831cd1101e5418668e8284a0bf10b43ae505d83d21d1a82dc4330eb941662ed8750a0af16f43a750559a4219da829c44d0e7941460c78742a09f06443a1504d83121d0a825c5150e8141261fd8758a08f0fd43ac504587f21d6270ace150eb1410e1818752a08310843ad503f8a221d0281ec5170e8140ee2878740a073144c3a0503788a61cf281ac4510e79359e6b38752a067038c39f503181ca1cfa817c2fb0ea540b668d8270a057038439f50298cba1d4a813c0190e79343e687847aa04b16ec3a750238b6e1d3a810c5b50e9d32063a18f9b031205cc0b68c811a0d407e2bd8748a03b091c1d1501b8eb21b743488ecea033175c3a84dd5806602b276aced51baa1d1a80bc6990d1e342280ac0850122340a809cd1b0bf9404635f86c10ec1403e36686cb0ec13b363a0855f1be614526f3cde71d9940363a0834b02bd402e691832ea013348c19a83d9065d401e689819ca00b1d4c162824705f535166a288329f2b3e544e850039f2a274a800cf9513a93ffe5108a249ffb28845134ffb9442288a7fcca4914993fde5248a4e9feb29245254f939f2629727f9cf9314bd3fc67c98a5a9f233e4458e4f8f9f1e2d127c6cf8d16dd3e2e7c58b7e9f133e245c34f659eca2eba7b3cf67176d3dae7b58bc89fdf3e544eb4fed9f2a27627f5ca2114513fa65108a2a9fcf28845164fe5949229427f1ca4914a53f865248a549fbf3e4c5304fdd9f26298a7edcf91163d3f667c88b209faf3e3c5a34fd59f1e2d227e9cf8d16e13f467c58b809f9f3e245c44fcd9f2a276a7e5cf9314c93f267b58bca9a9f353c4ab4fc79eca2ec27e2cf67177135266a489709bbf1d042b78dde9f8712746824fc198ce31640594de7879a379c3ac4fbf8e8605c40238f2c9f7b1d6c201836d084138b6019803f1c5a1cf27ddc7590c3e15a43834fb9887e10e43b04fb7807600f42da4fb58e86014c1ba81889f673c0c0f64fb18e7e0afc06280e49f5f139439e8743009637627d6c4e50e793eae1fb87589f5313b42718d089f4f187415387529f4b119c237873d1f4701d40564cb98e82144465c850e9f431d0434e8f9f8a42143a7cec18103893e6e0c687429f331a7435383a29f2f1b9c3924d9789ca13a439e87430096062a6a3c04b0e85361629485429a6f1d7420187469aab13ac7024d4b889e1cf2686c2ff0ea5355e18087529aa703246814d419a82233a6a4cd491a9f353c6a98d3f1aba34e45fe8d3b1aae34346a28833105a352c49889231b26026c4564d539aa6350c6a589311aaa233a6a9cd4b1266367c4988d53120d35066a08d3d1b2623426a0cd411a8a20cc6868d571a762ff469c8d5d1a7a22ca6a2cd451a6e360c3fa87f31b0a20143b588069a97352c6a38d9511c2237c6cb88f90f2e23ea7cac743139a38844e74f938e92296477c8a569f232c6468d8b1a9f1f1d6c7c7873f16820b445a14f8f9686394c5a04f8d96d634845b64f8b96fa3d445bd4f89970634945c24f6b9ed61d1c3ad8bc71baa2f127b5cbc71daa2f127b2cf650eb53d9e5d98bb51ece3b36766875c9ecf3d9c7b587589f0f12246824f859cb237227c1ceab08313e0623384e50a1d3c563a183a3031e0e9c64081111e29313639f80e301be1e2417d82ff1ace31346368d029eff04ec099875e9efb2a2c2d38a8c9ef72a7454f85b30b621d827bcc16902be0d0477f4f77811202343af4f1f8dce3892623cc47188a310478f4f758aaa1d127b9c4670e793dc603a873c9edf0f441fe4f6d8a5a06e43a24f6b97660f345da4f6997aa2f5a7b3cbb31bce2ed27b2cbab1d562eb27b1c759054a0fca7b0c1ef0e8d3d7e09681290ebd3d76111875e9eb704bc09e8d069eb30dcc6834f5786da063a7a5cf4b0eb932261d38c8907453d564ad84ff12b93d4e27d87609e1f1d0c787818e9e73014c79c4f51869a0d443ac86a50e9d3d3e3b980e29e9b112c39e4f4b8dce3d027a4c75d1d9a3d027a3c22d0ede36f27a2c21f0ebd3d0e6868d569e831c9c3ae4f3f853e0bea79eca8b0b5e2a3279dca9d153e086c113875e9e731d446a8804b0bb63cde2d2873c9e6b0bec625836d08313c7e39f8f031a0601cc0724f239e463c7a799c747036602fc0f84f318eb60b1c1b6841c9e5f127c2508d049e5b062c3d181909e5735440298f1e9e530a1c1498f029e4f1ca43ae4e219c421d22792c743035a0db40c64f238ea21f1c2ef4f218eba1c8c3ef87289e3f17643a84f1d8e461d7278dc6a50d4637b43a04eef8fa2167a77ccef91ddd3c66233850e9e2f0e9c1d18c9b1e2b32246834f138ea6))) (q (q (ReplayFast.packedGroup 6 0x341a87bc64b1a0943d664d83aaa1a71d4c39f82c7049231326e7c7411b9e02948698d70a1e70b84172875ea1e32b442e48acea1cf2ac455690b321cd43be3718ecea1db09241a783a2a1d73c0c84c4c099812300c84a50e98096014c3a8873d0d6e3ea286dc73f00a63ed486d9090a1cf2b1c5618add15b2400485bcfef161a2c2c85b8bfd16be3572872c7411b9e0db40d39051193e331a871c3d31d7934de2be85851a6d331e6638740a1c311cc3b050df87fe101c86ec75d0b021d1a86dc17903ce40ca629cc531a053ce679c904ca1b316242bf8d36a1af3094683833519220eaa79fc75304923cfa66bc0a52101331e77f9084a0b3406482c8cc719ae341286ac4030eba3a647a050d39b9e325c77f8f5b0ea641fc6f38f62a1a3179481050cf9aa24062866c07100fe340a865c3d31f5543266e38ed0a18f1d0401d834f210133ee8358cfb203143166ed8cd31af5430e15586210eb13a4e7498d3b849a1d3a7e3c7431bfa0d8c8284fcd9f9a2b5a7e7cabb15ad368e55d8ad29a532a445514d8d9b1a2aa2696ca9115513fc67f88d2c9ce739cc6944ffb9fe234a27fec9f31ff93e3e7c78ffa9fa327cc7fd4f959f2a278a7c5c979132539be4bc89989faf253c4b04da1929e259a6a0cd411b4136666cc8da09f9b3f347facff51b1b36347efcfdf1ce739cc733ce671f1f3e3c7eb8e6f1f163f447c4cf891b4635047e74f0589923c12709c61f1c2535066a08fc69a8b351469d4d939a8a364a69fcd451a7d42ee6a290ba9f9b35147e64ff59a8a3fd26c6cd451b193f7e6a28fde9ce735147394e679a8a399a7c7cd451f1d3f5e6a28fd69cdf35147374f8b9a8a3e2a7e8cd451fa13e266a28f889b4735146d14fcf9a8a3f3a7e3cd451f8d3d0e6a28f429ecf35147b34d419a8a3502860c201078942fe1c98214a17b0f841e04d4387c2084a69fcd3f1a8542ee69f88e89b27364c85d4f439e8623927b3cf6711c934ee69d88e4a17734ec4754d419a7635027e4cfc917a134e669c8bd09a672e6c69950b9973234ca6c8cb9b1b21362e5cc8d909fa73f4c5c84d5d9aba2e427eccfd91b1536a66d48d8aa16f3f645aa50b59b522d5268acae31a29400e5719002a1672b8480150b1956a2b2a857cab315953f8655a8acc9a4f349c54d4f939f262a6a7f3cfe71fc139c67388fe09fbb3f9c7ee50ad9ce23f72855c9ed14053d964f68a049abf268c6af4d499a92262a6cfcd49131136566ca8d9e9a87350c7b24f439e86232a69dcd3b11953d9e69d8f669b072f4c5eb4d87900a361a6c4c8071b0d3f164028fc49b1f201c7e24f8d9f1a2e3a7edcfdb1b1d362e7ed8b5697fb3f6c5a84f919f222d3a6c7cf9116a534ee69d88b29a7f34ec69f4f439a763d0a7e4cbc31f9134e65e08fc89ed72efc7b54d33974634ca6c8cba11a6534d65cf8d349fa72d947e94d5d96c63f4a7eccb111fb136a65878fd89a2b2bdc68a500395ea34526dbcaf31b6d40065788db69b6b2bbc6da4fef95da36d26d9caeb1b653fb65748db29f9b3f3455e4ff59fea2a927e6cff5154136366c68a929feb36345474d2794f6349a7c9ca791a4d34c653b8d309fe729d46984d2f94e634ba696ca711a5934ae5378d2c9fbf3f7c6954d2994d634aa6c6cd8d1a513f7e6c68a6c9fc3291c7f04fdd948a3f827f1ca431fc53f2e5208fe29fcb28fc7f24e6d947a3f927fbca3b1fed3fe651c8ff69ce739cc7fc4ff1946a3fe26c6cd8d1fe139ce6c68a369fcf287c7f34e71943a3f9a7f4ca1b1fd138be50c8fe89fd7285c7f54e69942a3faa7feca131ff93ffe5088ffc9ccf399c7ff4ffb941a3ffa6c6cd8d1ff5399e5078d8d9b1a27c27c7c9f51b1b36344f04fd79b1a27926afc9bb1abd36c64dc8db09fab26dc6d84daf936a36ba735c9b31b5d36b64d88dac9b5726bc6d64e6f9cde36aa7cac9ab1b5536366c68f949cdf26b46c6cd8d13213e2e4ca8d8d9b1a25da7e8c97b1b1b36344af4f8992c636366c6894c9b4736344a84da7925e369a6d2c92d1b493f3e7e78da29b4324a46d14d8d9b1a36827e7cd8d1255367e4848d9e9ecb241c6cf4d9d920a36726cdc9031b393f1e7e38d9a9b3323fc6cd4d8d9b1a36627e3c9011b1b36344714d419b1a239a69fcd3f1a81364e6c98d409b1b36344644f67919a36366c688b09e87363445a4d459a8a3d0a6dccbdb1b71361e3f98d869f8b1fd46c34d339a663f1269acd351ecd34ce6998fc69a6b34d47b24fd39fa63f3a7c6cf8d1f113f4e7e98fd09f1b3e347c54fd39fa639ba7c6cf8d1cd53f4e5b48fd29f1b2d9c7c64fd99fb23f527edcfdb1fad3e467c88f8e9fb33f647334fdb9fb639a27c8cf911c5d3f667ec8b349fb73f6c5994f919f222cc27eccfd91ce13f6e7ed8e729f233e447364fd9962e3f627edcb151fb53e465898f909a5329a46944fe19fc23f2a7f1cfe31fb93f967f28fde9fef3fdc7f94ff99ff23e4a7f8cff114663fd27fdca0b1ff5357e6af8fcc9b6336c47f64daf9b5e3fba6d6cdad200136ae6d590029f2b3e544d48da89b43249c6d04d9991fa366269dcd3b1ab936366c68d909a7734ec69c4d8d9b1a363a69dcd3b17f936366c6886b1b1620c46c44d879b0e360c40450a98546429e7d3874ea14b3aac3ad50a397b22f6c6dc4dbb8f9636ea716c03b1c59313662687529deb134c77a4f059e0a) (ReplayFast.packedGroup 6 0x42de6968ac515be40046948ac115b642da8add15b0eb145ae68e8d04a2d31a1c8b3c6eb1d9d41ee76287dd20f5459601d8e3b0159458e5a586491699458604a8d02a2bf1a3483e515d9bf2387a8adce250faa41ea8a9c50722a545660a28d0aa2af1d042b38df32279455662f8ec0a1ff00ec87f9080a2a7141468451518b4a40628a7c7530bc61864814514d8ea6448c3048d04a2970dfc1bc8d06a29302cc3bc80b6a28f024414780b2a28b12dc25a8d04a28700bc3af5141891e150a89fcdcb00ea3eb270cc48f1c3144f63a0904b0f8640fa89dc747036244e60b68f60a26f0dc43a84cb5a0fe32d483b5135951608145464cad931e05d44c650db8d46436a658ccb119593d4e27a8f52995b32b47ba51339ea23a4c7cc4cd58e8a1bb466a907ea26307946bb4e219c421d0a897c73f1e0640c270dce1b09221cfa896ce591ac23ab2895c119021a3bfc87f8e82a2530b1c759861f0ea53d1e7a3874e9d4f1d441228ea6a24f1b7c31a91258b56404a891c7531bf23022890c1a7069e0eba88fc4110755300e6018c671a0544761a7874ea2370d3c1248deca23312442498e170e7d445e416803d105d44564ee8f6d13bd444e1248c88a2232e546b08b92a21f2b4456790e90b861d82604cc090ea544364ae813912b5442e3a3816d036a4262884c73d1aa2014c7a685af0ea13d7610c8f5c98a71d3c8478e9b043a314a794c74302e23ca26fcc6411bf1441e7558e489db338c476c51059a323a52881cc8d1a0d42f635190db1f3132a674d908f18a232a46c090bd072132a66478c39071d409681581792131373e04e8ec09d4f1d440278ea6a0b31d6436e86971d893ce647080c711bd43a656885cf159d3a2e54f822515393c1e04e90d39d82324c72a4c09a0da1f9c6ed4ea79d4e1d42603cc1d1db13c162598cb31c393ca602390909acf3bfc73c4e1d8e7a352c3e390369c8f1b9c7ba4d0d9be640fa613cc271c1144066a8904c9b8f16948104c178d161a546844f87892a3e1a872d0e506da1d0a872c59921c93136198833d1a0d3d3e1e88ebc980b1adc6844cd7969643dc5a64f3f972a3a545c950e589a2134c3a984c90e7e0b1c8728f3f0e9e335c3e6859d0af2164c7248e0f0e861d1c1da8eab1c36150c7b68c050e7a012c7a78c4d0e8211b481e4c058e861344269875309921cfc1638f3f0e9e1f3423290fd1e9e313481e50fd9aa2014c02590fc989b1024201874309a21d4c264873f058e134c76a8ef5206631346028c171e06079c06181df0486093c6e391011f363b4470f81a118c2317c2a5875f212a051c3a250e5a1ca15e43a350fd9e9a16943a850e58b32439286dc2490e9d4396268875309921cfc16387591c96100c3ae8cd70f9a1d0c87290db0e7a43f408b87411f421a742568e14a1b7439426884d30ea6132439f82c70eb21d0c66b8e1b1c96164c26884d30ea6132439f82c70eb21d0c3e690db1e9e014c3a890d11a1a011c024804b1aa2100c3ae8e470812101c76a8e1d034e09241a78ec51c4a40bc6b383af0da6379c37286e705263ca461d8f1d0e8a340c782864b05ca345c6038c031dd2341460485ab03ba07cc7a6905121e600f408c810d1a16088c68350e58e8613443a984c90e7e0b1c3ac8e4b1c8e335c3e684d31c3a3b147a890e50e7a43f4025811721a63c1c3a750e589a613443a984c90e7e0b1c3a18e1b19ae43947a78ded1aa2012c02982490ea21d3c2328e8aa1cb134c268875309921cfc16387cd1e0e1d3c12482a1205d43de32690f6a1b71d042318fa09eff04540e250ff868e0cec6835011972a1b0c5c94e058dba1a447024cbf997a10fc65f84391f7240446894f4f8e8640cc0f390910f3e3e6a66bc74306da13443a98cd71e9e15e43a384030eba10243a18e870b261674264873f058e134c76a8e0f1c9243f439e84e309da43fc74c8f1d220202fc26884d30ea6132439f82c70af21d1c2048cd71c1e3b542c984030b3a1d0c74390fd0e7a138c276875d1e9e39247bf90ff1d323c748808d1721b60ec42cc84cf0f9a131478290331aa23b5420184e309da1d7474c8f411e3a334c3a887410e863a1c3a982c71e7e069c1a590e50e9e41446e987450bca11942d281751a463ea48748f3920b2373c8128ca90a9e344c77d51018ea6340c6e382df1da143fe1d88741080e1d0c743834b1e693dfe2bc87470e863a1c87e873d19ae13443a984c90e7e0b1c72483b11e9e101c1f58f7f1e6943f63a184c921fa1cfa79ac7410e86069c82890d72109335e3a1836d19ad3dfe26484d309a21d4c39f82c70e863a1c2bc874721b61d447a7874108061d7420485930b32167476a84e309da434474c8d0d1d5a3c747a08f4905c20b7c17287450dc63ea435b8f7f04923c148198f350092011c6818ee9181207740d3905099af13443a984c90e7e0b1c3ac8e491e9e1d042bc874708061d743a18e870f9a134c70e81a71e1241440f38cd71e093d3e2bc87470e863a1c264873f09ca1cf47a7804b03ce3cb287ecf4f009643e60f390909eff1d4c16384030eba3a647bf87531e5243e2686c7531da21eb468650fb84123a6a87cc249205d43261048e5a9e9f13443a984c90e7e0b1c2698f4f1e09350e6a18254982f1d4c60b80bb21913dfe3a7869b0bca1b6a868c74f0c4a1d3c2d2869b08ca43427afcf5f1efe)) (q (ReplayFast.packedGroup 6 0x2c2c933cfef1b6a469456a5265869e1d02931c6e50c1a3892930c2df24c1391e7238744a4c30b5c87b8d171a0545566309154a4bf31746de4c0b9816340a678c75304920a84817520fa41e1d62676cced19e23d0292ec97d12fe25cc8868fd6a4b7405471d80aea4b31cfc7508ecb05963c0a732ce07015d3f4e122834907593f668598add20022c3456c8fef16163f6456a8fed16123f6c7e98b5f16c22d647328f90a4af34d492acb5d1b1f3e345cb4d898e7a36240068d8ea4a722b404388aea4a3369491851c186624702927d0151d81430686081269977405c65d918ea49b04fc683520f8692483a923cb0d1fb22ff4923524ba352351289ac6090c2234128dad1b5226a1cf2924cfd91fb6491e5af8d5ca48b25748a9895a9f4700c47d150759f4e186475e511593ba277c88a852f0e8d41ee83d8758a0f31d1483c87df20e948d62f19234a4870dd4724524196be36445ae8f8c9df713d427d8efb1be548fe5ce8e631b1548f676c895aa477044c0b68192a473012c39e84e521f948de6ad84911c36446476582c31e0548d61b58750a4671d6435186251d8932762be85810e8a0f2c3ae4f5986ca3d62612cc25193940761b5901c9b4f15e43a3875b0e86100c7984d478af6351c39f4d5f806602d27fac033202a02e28d0cf5107d63b1285bc41f0eb548463a982d31da1445e88b9211216d439e88b921121cd3f6e9088fdaa31346248d08ff49fbf46248d08fde9ccf46248d08e669f1346248d08f889b3f367c6af4d45a34235126c9d1a11b253d0e8d08f429ecf46847b34da1a31236826a0d1a11a8134fe69f8da6a177468485d4fcda31246847e64da9a42236a26c6d189234236327ecd2111fb13f4e88b8fd29faf46247eb4d5da22e35727c6d1171f1942d690890b497fb48445fe4f91a4223e427c7d18923423e3a739d1a1231239ca918d18912a548be8c489549a9f353c4b74e758c3239d2916cc6118d63a7a7d0c5751f4148ae3a084e51f414036233846b2019440e08e8742a1bf1d6c1b090df2081381e703803d0e81326e64d9102a4533aac76a8e369be337c43a252279bce1b9c73c52258ae21d143738dc2a3b31d3c2d291d8a44741348288bfb185e1d7a910c7530bc641ca90fc04d059a3a8290ecde70dce372281bc5c70b7e1d8260ccc1922853e1e39e863b0c823e1c81b8f4d096616ac6598df8a4371d74373908a9c13324464583ae993b327470452198e721d2290bd1e50e9d48561be83350755484e56885cd159d432619f90c89b2b043408c8d069a9b16848094d499fda36cc6d1d1a51b453a9e76a8efc9bc70b1c1668de30ea544de89b8ea69b3f353c6cf897512e635244ad87a112b934fe8d08d3f11f623e46a68d94a34b2b948d28ae6a4232cb4908874f165e484c8618752a4272cb48548b2ea4232cb47d38b2ea22f2e349018b8a9a9f353c8c4c9492312252a8d0c82f23421d3c88b874108de20b28d0c82f007e20b26a4c96d1a91365685d8d94a26b44d48d0874ea41f0aa475e520da10a1df46b8520b8dce3eea904c7b12089481e3ad8ed5059a3bf2902c75b1daa4102901c36f0eb54806545820b15193ece7d98746a3ff0924126902897f33a845fc9030a29709048a551fd855242328fdcf03212d47e61f68ec4a3ef02b405b8c5b23eb303c6814f859f0a1d726b1cd63209547ce1658d02995f40d46578f4ca3e31d4c2689028a3df1d6c724904121ca3aca8f6c75309a23a4a779c61f1de6384a8f5cc89230e0e9a5f8cbf10ebd47a61a491e784920e8a8f2c3a70f5e0eaa749ce930745478e1a4874e9bff1d3c1a48dfea2bb1d7465a915ca3c31d647e082911d79477e76787e51c49477602381711f35476e80a91d4a3b3119c81051d7857e0b2c80a51d5a29202cc3108e74a3a7463c3a751d185520abc8e7cde50e9d47367a8903a9ddb0b347764e938ea63a4c8145199868a46628e5c1731f3547261a283391ba5471e66d87110e2a37ea8e2c75320e21f8c83651c3991607528c7c741231e412a7a7c3371e9d47061e38ebca2731d1c0da9138a37f09141b883a2a37b362c8ddcb95172644168828d60a37305cc7b051b7953e1eac54e51b59516083454651b3981e02ca8d8cdf91e4146be4f389f6a35b2d2c5a691ab85da0b9c68151a9915a024c45751a7805e023c05751a595a21ecc5674d558d2635528d1cdf920e13d267e284431b0d411e82386bb1e91468654585a91519467e3a78353007602bc6328e3da11e1ea471e519d8ea63a94809919a9afb1d4439e85af1af9466e3a98df91d4a41ba8ccc3391a0d45f601d917ca32f0f4c76051958d121a4c684519392ba358c4ad5191953e088454e517ba2f63c0c819518f8f9240f28c6cff9161634ac7f78a9515b62a9c55f4d59894635628c5cfc5088a361a8c4ce870e85461e64e8d06a297452c1d651858e8240f481d86931be5460e781905ca303011c0618eca9a23191c688517f88ce381c3a7917d855202b28bdc2bd0592340a643c4e709be34228a0c52b2281313e0438d0297eb023c5fa8d03189e38fa8a1c039228530e63a782410752452c61c8c871b7945e63a08e0700663eb481d4d698c3235a28bbd015016545d63739076a2e722b425188aea2e34054869516d93ee45b28a8c7510bc645426b4c6a31ad145be6b18d251db145b67ff8ff91a55) (ReplayFast.packedGroup 6 0x32666f38f510dee411270cc73f1ab6386295fc7590aca4afa6b3c745202a359a743ce870e8531f6645904d18fa3262968d1990762396a967c69b0d3a1d3c01d87409cf72a9c7f78ac515b1358e6b187409f4f3e9c73d4c03815a300c05750f58eb60d8487a8efca59b1d6415492b09d573aac3a452c588123bf26e0c753251637042f3902898330d942038efca5971d4c3969122a55718643a751718eb24864947c61f1d893aae1da87591d561cbc39c875d1f821d4a927c16f1a0d4ae63a9828b257140963a980f9204a02ca7e0c57b1b4e1cfa71cc7451aee3bfc76c904a9af335e43b790869e6709043af4d3b896234ea623c7431f8e0db479a51dfa3be1d62812c7530e7e0b1c8188c6d1da139f6265913aa2cf1d6434691669eaf38847ab8742a2771d4c12482a1058e40ba964c69d1d9d302e1b691e49a17342c3af4c6d98da3184605520d8e823bfc9064eab876a1d642b681bf03820ef40e18eab0a6a15ec2bc87430e8e4b242088413080610243ae913b1cfa42448288e21204a44bc8188c4703be3ccc71c90e5212538e671c8c2fa52202ca799c4090eb234dc8aa8f33185e3f049274f339c4a379c95d4c2f8c3e4a3476850259c421d1c39f928b019a424c95e90249cfb44ec2bc87472592104c2bd873f0386079c07c9030a27715e43a392c908061d740e0857b0e7e1044794840908261d0c29f85350a760ed43ac856d037e0ef40e183bb1d561d4c89d861f0c321d3c73e8c2f1e6637440b581e7206240ac94580f701ea3d7494790931a6e45c43a2528f8e9e164494880b106664a3a799c74721223ccc84c8d03019a4aaa617d2bd03be0774818905125164b0a89dc5790e8e15ec3ac856d1c4a44ec0ef81dd206240ac8288e21251615ec39f874300a61d4460487192125431e9458ecaa28f388484952b98ea60b6c76852c98af21d1c2bd873f0e860ed43ac856d037e07040e18eab06da4b24798875325723bf48a386191cfa1d3c863869d0a4245e4056928b019e424c95e8eb8a28f1d647628ea30d3a1d3c863c741034e431a95cc7430af61cfc798875325920db41da875909a244a477e529788c63e1a948d01525224a5a947c74f1c0e450c88482411b794aae7e09149249e161494b513b9c4a4afc6f3924ea59315ec39f85790e8e07047df874306da0ed43ac856d037e0ef40e183bb1d563cc477e8753057e4b2475c8f61227602f478180d5019e37440b592ab209a38840d38741251e4afc95c92750e8a13448a3874ea51f186430f874f251e0ccc8a59142a593394c3a9873f0e8e3efc3a18759257a4b2482e8dd102da30bc96586190c3e1d3c15683332296306494580d7212638848264c19a292306405652cb8e8605cc6e892bd0ea61d648d08e2525963cd43ae92750dce1d3c3a292c52516134480a9148a5974af4962928b1d9605e41be83aaa593076c963c0d521214b1674992c39c42424a960c7391e621d4a95fc7590dce1cbc71252bd83f23bc43a2858f0eb94aee3a290151d814ae60df83bd07761d647558e251bce15ec2bc87430e7e1d1c95c86e70e8a3b04849901521ba031475c52b98e8e1d74201913b1f094ade38c8c08a56b00c405652a7a54e3d6a959c49900621cf2926c143249949ae1c2926a9a7739f40594de99bd234ea958c75906a63af2957c03b01614ab672c8f8518be417a955c75d0eb639647de905f1b920ef462f8f02a51b42a43118752a1131d7470f87ef2111394e729928d0e7d4aa608781b103894a9e69291529e233c443a950779dfe3d6c83b52358ea640a491a8e92989337448274c6f9ec231bc84c529f957246dc55b4c6998d234cc94f8c4901594a9614e91f6a54743f475052a18a421d2294fcd33251d4a767e082911f553cde01d8f370e9d3d2e2018f4aa1bb100420490dc9e6f381c0188f371e994a6e3ad84d109921d4c39f82c721ca38da94cccfd1c3d4a5e6819015012a391a8bac13d026e45d294ac0311e6e3eda949c6191cfa1d3c01d80aea523021c723528f816e316c6054d338062381c81d4f8d9f1a34ca6c8cf8d1b21353e6a78986a45f353c4c24d3f9a7e48ba6acc8ad115e46a46ac8744a51b0b443ad528b81f61cfc266874898d731ac3a94bf581062fd28bdd17b0e7d44ae8958740997732ec3a050ffa1fe1d02938d2710eb9498e9318758a43f487c39f522b8ada48aa8bcc03b22f145fe231917ea213012c88451278c22449a804c37d2011468685291a0a41b48343a051019d0e4402702c4ed1c09462e8c5873ca5131b7c80952879eda3d82635c2b91dfa31ac76852858a9240f2941c73d08ee3d32940d2191d8949fe34e8e14980b1ae4602518d8bc6466a936cabf158249b455c525d97762f3469c5231854a42a470a4da5a176366c6d292310e8a28248d48e691a8a39b46cc8d2f1b42497454b8997155636ac56189e715be27dc8008fff231a491a938c1f724e1426e1ff909a9c4718fc7114f7da36a3df43a8527d8d461d3c86d8245049a1d4c3a8927b899618dc814527995ce17545724e018e82045470052779ea20fa483d52758eb21a8c2ba8ec4a4e71d747788dc4a417482c3ac4c5b815a316c05b524f8e8a06bc9274d679ace1d12938c3cb1b9149be6f383e71c4949b655b91b71a5149ae1c3875ea0cb41943f09022a2eb45d43a24d538182354a934cdb7248e)))) (q (q (ReplayFast.packedGroup 6 0x32b47c552e58e8e3c0c97253258e921d6c1638d5b0922124c39e8d4701f23a82991c2c72401413e710904e9d6b1d0c0258eb4a62b2b248b5513b81f244ea8b5cd2d158a49b4934cadf1a2a49a2972cfb31852425a6a9c8df1aa64b948b5525796be495a932d2650e9d413e3a1804b209e4c5275ac743034e3ad2990cfed26194ba69748f68a63f34bc97052f78c36178c3344d5391c2354c46f52519a56494288bd1171a5a4a7c56292f6a63b36ac988531b9a562afc9878aa6a63335146cc5317870e401a98acf0b1d014c4e695930e993f3c3c7858c9f189942ae3d3905a9b4b374496d81131e5948de249873d009612446ad8289052a48dc781879920554b6e6e88d0706c63e6a928d30f248d41ce05e8ecaa35f27bc6c98d9b249e34fc4c0930b12ca25f44ce8db1260e27fc6cf8e2f1fce3e4c3a38a311e7232b47e58d451fe636649318fd7216246ba669ccd320e542ce7378dab262227dc7ff8fe51a5e4b84923930f1a563fe47fb8a2f1fa232b470dcf8b1f2935e66bc873ca16f012c826504f8242413275bce23181139ee6968ac524da2b649338ad51b7e3fb45fe930d16be3e445ae8f8d1cc6363a981d303092612446ad873d0e92351c3ad82c701f23a82981c75326061cec3a453038e861d4c98184930e7a1f2c24884970916356c0258e7b0eba1d6c3a48ef100963bd42bc8747212638842908eb70e820dcc08b904f03b6374481591291d66105c3ac861b0c4642dc3a75303a6061d6c3a182c701f2386a7becf7d216546be7be91aea4db3df4936524fa49e494288ad115249e3df496d8da49fb34b6c7ec51179efa4b6c88b5189a22a493c7be91889fbf44549278fde9ccf44549278e669f13493c7c44d41a49e35026ccd24f1b31349e7be8d269f9b3df488a924f1f9934a67be8d289b534b6c6d44d8da22a493c6c64d2d9efa34b285ad2db21693e3e92791151f1d39ce88a924f1ce53e4e7be8f929f2b44547ca4d9f9b3e44548554f65a22a367c7b25311a22a279a987cf7d15294c3696d8b089a9f353c4cf4d3f9a7e25aa985cd4f13414c2688a89e8a60f44544f552e19efa2a5a931cf7d153136fe96d8b0aa2334b6c58650c59a7e25a273dc7530bce356c73d90c51ca64a2c7505303a60644643a152ff95862a9c97bcadf25ed4c0e3a993030e761d22981d3030916125c6ad849125fe3a8494590c51b7e1d72728c2991ca136fe3a4875b080615e43a352ff8ea64bfc39d8748a41348247d552ff9ca61d4c2f39303092e122c73d875d0e921d6c20192fea5cb238479c92e4a16f0f1c19b90489cb70ec41a1820906e6048472d53018ea63bdc7118d050c16376a728c2071ca143163a985e7218a468a665c60b19954316665860b22454c0e3a484930e7a351c98187531ab612443ad82c701f23a82981c74909164c0c7298ccb218a34743ad873b0f9612446ad93011d4240ac17990b7214a36fc78092631b8936fe1d98f030af21d1a862c48b2606332c3058d1d1ca61d2439d84d10bce43143ad84911ab64c048158dbf216e0ecc78185790e8d36fe3e5853d1b7d4c1608b9080a30f0ec41d98f031a063ae484b81bb230d336e8388ccf19b63412981c7490e7613442f387cb0922125c2458d5b26024c0c3ad82c71d420be417b82f3260a1d6430f86691bf2371478090a51c6d4c169808d5b092240ac3e584d10e76124c39e8497091615e429b8747216e0ecc78193050cd237e4970875ca60b187c30d84a90e9e4c141f18c631e8d4c1675e92b11ea23e7a64ecc9d1ba21d1a981c7490e76179c25591f0a603124c6a3873ca5ff15e43a34e7b9bf2468c253906ea1cf0ec482051a3a3461d4a60fcc1f18423d828d1c73123453b7e1668edea48f4b6c5588aad15922b748008d15248e439c585929f1cf534ee9458d3aa5fb49d430c87589c8b39143ad4f9f9f3e1d02744d2cf1d114bee7068d049ddb3be48494eef9dde424c9458eec9d47186475152f98ea62d648b19268a47b48f44ae52f7957e49a297ac8c71a8949a696d92689a933f3c6a452f39a7e493c88a8f7d25b625a44c0899b1cd627a44fd8e691b26366c928896512fa265c6d589e713ee3ffc7f28d2f152e1d1c5188f391ff235146958d99152a3f5c5568f8b15863e5456f8fd11a2a3fec6968abf24d32b6c93452f18e8e06cc917c747017e3ae279ec7bb086938f671e874e9b3f353c4d38d9e9a9f34fc6a789691e7a1d14917910d12e53cf669f8d4f12d248bc8dacf5512e93df67be874f236a3cf43a852019c8a1d6a8f5d04d1f36307c8f54d3f9a7e493e492928b124542ce96d8ab915622b1c3a7911513de42cc8738a9515ba34ac8008ff9248e3ffc58589f71fde279c56c8dab1586265c555898f131a3a2c92751afa5b644544f789971b5e27a44fd8e691cda34bc54b90e7152a34ac7fc8f8b1ffe36b48d74f3d9e7a480439e52ef979e458c7b58f9124ad3b5e39f80751dad4a063ac861925014bb68529040a5d7348488852e9a47e34e267fcd0119fe3d0283cc52920f14b9e5a58e2316994b9625c8746a5c726946568996a36f2ac45638ac9156e46dc555525597fa3e445af9254a5c30f246e25243a4861d6a96fce5323d94b7663d8c731b0634e48888d8aa5b72c1c6f48b04a5b3379c3738ebca5af379c70f52d58bc61d3a969cf210e89335666a8cb51a09) (q (ReplayFast.packedGroup 6 0x400488c8e63173a3f6294cc75d0dce4a6490d515f8dc6457a993cf3f1a124c9c6c54f67a002446292acff324c535265568aa7155e2b245619269957e49a27a4cf490e79499e9338d4924a934f69818f8a9e873d0c69e8f66a4ff15dc93f4f1f8ac23c7a8cbc091232d3106620803b264a01bc92d4d1580f24052801d0031a2a469456e5337812a3a7a620cc3f188201e48b25335a2e6341445684a5115d4cce89a8e24a663265c98e4cd383ea418a7f6cd2d24da2b1456d8ad524ce3fb492acdbf261a495298acab11a563f8498a5301812a02d267cccf719f23ab26acd2f3248e43c46ac50dd9df2340c86e8fb29d6f410c7654e778c6618d46825327a426491a81bcb9d1b154bae9758f3ea31b46343a94f6b987a3daa96ace0708ce3a6a816d02d225d43be6848def21dd41960618171213139ce35186190e194c6e7fc931a9f1f491c6c58b951b162e4c79f86c72316464c7c78e731fee34ac9878aad1a5a2b0c55f90649f4f1d4c7d382a925aa41ba64fd2671a5236fc6a48c9e994f356c65350c982424322653cfa70c3244d405a874f091e00cc39e50358ea241ac81a8ca7206d4066223844920313d166e88f451a0d41ce07a90729e8b10347b050dfa352281a6ddcf732071492677d8f22a467366491950b7a00236dc8d28ad8a2071d0c7109103216d363688c91891b1a2b0456d92671a9236fc98692489ed70a448bb52578ea6186c788523f92ba4a9c4ad4e019c021d0a811cd9b249d415e82b87c52045342e3ac85651a153f667ec8ad5247e3fb469c930d21463da47ed8bcf22c6495a803c1a3200d495e7c892571ed5371e39e803b1c0e4b3c6e3874e9827304c9175319a6323f5a665c73b0ea5413e4cb931d13ed35c68789246a3eb47d47d94c7d809631f28dcc407237131f63a08743022e00c49828c7d1ae14c163a08031260939363a08e830f3e3932938c7411d06420408c8efea6571d0c19c83451b2a3122751cea30eb14c968a4808522c9416e73c87a51d2d30ae3a0802d026a3a0a843c48f0e7940fe6f18edc9a171b9c8ef4edd9ca60b1c837504385220a747815237a35a345c9734c018e8e07dc65c4c1581aa4172908c7530576484277ac04b265d3d7e7af9084a2df0ec48b75137a26e3fea919cfd7226f386c7e84e579fde36fa981cd991fad3c1e3a4853d1e0e1d64249873d26061d443e585790eb61d1c3a182cd06ea395c3a191371d6a1d3c91987409dbf13443a44f078e923c1c249873d26061d442488d5b0eb60b341b58edf1dfa077c2bc8746a50f4a1c3a3521f9ea236f2783c4930e7a4c0c3a8804d0f9612446ad87490eb60b3478385370af2487c76f8ef50e8e1d0c60a80c306ea3bf420184071a6e079c3ae8f9b2122388460081130242424c68387350e661d4c91b82470342378470790431dba0eb478182d918c2317400780151922342a783d3030ea21d6c166874909261cf402684911ab615e490f8edf0e8e1d0c1ba8efd080e079c0f29091022604847838d0699731d1c6688fb29bbf302c3a75315a61e2ab498a50279906409a721cc8f1c8535ee3a9861f259545b6988916d261d33460db8d02a30f461c3a35171a51a187c75e4da79b4e1d4a832cadb15aa3fbc7f68dbf193f4c34920cbfd1f224902614d09718523ae26d3c73522454c0e9818f510e921d6c249873d0f96125c2458d5b1b4e1d4c2688c9f0e860db475a874120ca0d2429e9170a0cb1d4c3a7861b08da178c604906519a235ea64fc75309a23d4439e87350e721d641a583490e821d3c3a1861b08da178c025836d20ca40842d185a7193e38846ef8cb9207e3a1c6cb8cf5210e34246158d251899327e1a4874f067a1d743a98c9f1e163bf48208e591ca60f8c82d8e232441369e981875b09261cf43e582c71b4e1d0c025836d1d6a39248508741214a31fc3a3932f1832341c626833324661d3a6d3cda70eba4c0c7a887490eb6124c39e872f0eb20d2c1a4874f0e863cc41b68c9f1c4214dc6ef4da79b4e1d22981ca670e921d6c981849111f6124c39e87cb092e122c992875309a24cac29f85330a7a351c2bc89ef0e86269c3a38a3106da3ce475a90bb12e6366c927932f24e2413c3ae9123199636ec946860b0c3637a4682874f07460eb47a38d1f1cb6452c71081a10356323c8498d071ba23be420390df212e461c06180bd1e89413e24584970f964c0c3ad874914ce4c9499585330a7e27bc3a189a70af21d1c51884930e7a0db475a8973092223ec79c90bb1b36493c6a3932f24e214f43a984d1209e39147de9093057e3be49938ccb1b7637a41d88e76a64f1d1c2018753264e1d64780861f1d6e49ca993c3b1264e39649808de9075949c66568d4f1faa4c1c4ff8d3f1302266c735930913f63fa47e58ff324c6367c7ee8f9306da36e43a984d125ce2d645e687350e72165472e875d1ed21d645de83b11c8a100c69c8e53059a48fc5728e59075a49c46f48745140e3d5473489651cda25f4697899725c236ac55893111fc227dc7ff8ff91a564c3c92390f11a0a3cbc3058cd31ee94cbe3a1811302da3cb2910d2210ea54c9e3a3875d0806371482f83c7264d4cb6695930f155a45aa8fdc3c7079237448fd532b8eb6124c39e874126531d0c1b68eb499971d4c6fc9123199641c2910c61b24414c9e1e491869b5b4c446d58dad134a) (ReplayFast.packedGroup 6 0x3efc04f8cd29a4f305c94a51539eb634848a95239893a37e2705c0a71c153bee3a18d9526ed49ae1d58c8d1bf9331e6ca8cc69bfb1d0c8268f9b1bfa36526eac2a91ba92ffe1d183ab17fe49aa6d2c7430242369280cd0191df640f27b9c04b1ee648e29b6c5e120e1478e3ac90c30c36478c84f51838e8e0f448c18dd126d9385e3a18e8709ca385c9864d3d9f4a40ea6f0c3490e9e11b43a18f0724720cf41988dd11902365c7108de09ffb3ffc7fe8a091f2a3d5469e4fd794ce34c299ad0c5261e27fc7178fcb24aa367c7f38f93133639ac4fd8e691cda4c7c5588fe121763d0c6ce896512fa265c98e89f71ffe3fe49898aad248e2b248b590f11ff64cd47eb4d319a9e27fc7178fcb1b42266c73589fb1cd239b46988d9f215a349c98f8ab11fc236644be8997263a27dc7ff8ff926262ab49238ac922d6484c7fd924524653efe3a18741034e4c1439e8e8726d63efc7e380371ebf1d040d38f5f18660da41d553798f1a02c28bdd17b00f20b2475053778e8641341b4930ca2f745ec781806f1d954dd608981211a0d4dce74f80ac989331243a14d49a63e3fe46a4537185ae0b7c9b7ce9f22ed306e768902f186a306c3af5169a2d21d629b6c7a5212d465e8cb87449f3f3e7c3a74df59bea1d129b5ce8709ca42029b4d0970f4a417282bd0570e9d4d9e3a0856b09ca119c7cf53518e9e1a84029804b0ea24d4439e53658dea3c9a9b1cf6d0e8d35666ac91f4a6c30a3c0564db18c7e18ec6e281f70eb946fe1228743237e31fc6d8535d8eb214ac9ae9332a6bf1d7c1c08d94a6bb1bb42958d04a4eb42a493a81a70e813d7e7af8740a6b74b3c8bc4eaf8e8215cc7574c97992e331a7cfcf9f0e814d667109050a6af3af464d83aa9f3f1a847cf53559a72360a9a9c75926a61d4a9a1c74318ee4d0a9a9c2891d7a317c76853518bca47629a7d1fb0eb9460e3a383d107a637448c1534d86e639229a5cd931a8a36744b2897d132e4c744fb8fff1ff24c4c5538abf15aa3f3c8788d291a0a3fec7a48fd6a69343c48594d49a62635229a3c72f1a1548a69148e1e9b73078c8284c478e86069c62352e9a5d236e27f7cfef1b714b7696e8db89ed33da46dc4d839b0636e25fbd26117ed4d1631286a31ad54c5e0d0816b262d4d0e1b18dd2a6830eb43d183a49faf3f447eb8e1a97e337a412490db23b218943a74c33a10a42046198bf0a67f49d43a7533d93364c2a99dc9651a7d35c632986130c162d346b88d04a67330a47c250a7a186429a8e7d0c30f62473a94ed29d0eb1469606784131d71496e05e82eb20c5458662291ad25fd494e45688af24a64582992c07723ae45226accc6118ce49ca7cbc36d240a3ef47cb875ca5c3357c3a74d2f991a417a7f9cab924cd2fd620b8bf4a58b40548eb92c497eb394c927cde5249d397e15f8e5e9b8f00c46e3524f8e9e0d3c749526d9bd23982696cd2d24d94ba6974875ca32b46543a04f879f0e3022984c74f157246446948fce9a1b17147915195a32a3432947c7590aee4a3a8fdd1fb0e8d38a63d3905ca1571d7472c90ab1c5136ce6a891509b474c846d18db2a14f37a417a9028a187430c85353079fda34d2931d1ab1a2e388a6dfc655243544662f191d89fab47a474950e18e7a438424492ca9b631d0c029837123d54c363a18dd11e5935763ac85651d4536a66d48d5ca16b42d46ae4db39b664c32985d30b1b61353e6a78fd4a61f4c2c7ea4d3f9a7e260a6d0cd3f1301431686289809a8335046d04d999b3236827ebcd411fad3fc67f8930e9b6f36dc88c4db59b6a36fa698cd3124c536c66d893069fab3f549834daf9b5e4c22735ce6b261136766ce924e995342946545025a04a1cfa91acf11246943be87787589e8b3d143a34da59b4a1d0a96dd2db0e85329e30f8ca698fb31f43a152d198ea4b42956d2ad0eb931ae635875aa527187c9494bef97de2fd293dd27b0ea549fe93f87589f4f0a947d35073a0e61cfa77acef50e853cf679e8dc89a5715ec3a44e19891a386260ccc190eb539f69458e7ca6233a1c0924dab9bd2094a7d0cfa10e81416e82d8744a1930da48645065a0ca1d1a991d3230eb544ee89d8752a41348243ac5277a14a49da8e0d1c10eb1449e24e9126a01304dc8044f839ca63e0a6c0d0a51b01366e51887471e7242ec6cd924f12ca25f44cb8dab262227dc7ff8ff91a564c3c86289812616266c6d8930713fe38bc7e58ff324c639ac98489fb1cd239b469792e115622b1c6cf90ad1f2642c46ac4d0f88ea343a6c6d143016142de5188d4f1faa4c1c4ff87471e7242ec6cd924f1a7e25944c1899b1cd64c244fd8fe91f963fcc931897d132e36ac98889f71fd639b469792e115622b1c7ff8ff91a564c3c5568ac315be42dc6cf8fdd1f2642c480192f31b1a3d2497352ff8e9e2ae48c892fe9e5f3cbc259533193ee25f4998516d996e387297ccd9f1a9e3f5498389ff1fba3e4c69f8981133639ac98489fb1fd23f2c7f992631cd239b469792e115623f84563900318ee3a2c91e8aab12ca2b0c4be8adf25f2265c55f8dab22da2a9a7c7cab1158e2ab45618adf216e44647c750e18ea6187c87052519ff24942870c73d096638746048ca50c8e19148708f86a36f2b1c8db8ab89fb34a2c8495301a602313a800cdf925314c0614793009fdf2b647f78dbf15ba))) (q (q (ReplayFast.packedGroup 6 0x4c8a817c78d255d44968928df8a6473a7c05b52118ea64844991872f1f821d72991d3230eba48443ad8753058e1d0c817913b200a446c798836d034e1d3c7258ed50af2342c756874726fa0d2c60c83ab07064e02802c7430eb60db43ad8753058e3bf43a185790e8e15ec991902f24221d743ad85851e961af43a980f91dae1cf435d8fa9058e102480286e71daa387c2b68e491c963b44755864d05be45ec9cb87511a36381487b92fb1c32150a89dd3230eba40bc2c292110dce1d0c2b6875b0ea60b1c07c874122763cc41b68e4b0e9e3b5499f8d0b0d46387c6ab8e0f0e1a1854930502f8e861d6c1b6875b0ea60b1c77e902f17e24c8c3ae92312421401607c829705164e5a918c75b0af21d1c203857b0e8a3d442b68753058e03e47248e4b07d631fc9188ecf1dfe3b446f3905b245a44c681881df226134560568d15015d40be3a1875b06da1d6c3a982c71dfa25cc3a08bf11ea21d148d48a09134e1d0c9918d830eba48442b6875b0ea60b1c07c8b5b14ce2f342bc857b0e8e28c447d8ed71e7232b4203873d2176353c27290231eca3684856899b1f2639ac5008e2f1f9649547248e4b1d5646841f58c7f246227bc5dd923d205e27ec69c89651cd225f47368997263e4c7455889f71fc23ffc7fc9313155a2b241cf8b9d227640141ca839d1de61d3c55b875117263ed4463861508ce16946c58d5125e632bc66b4bf18e861d6c1b6875b0ea60b1c77e8bf10ea64844991875d272a42943ad90db24ea1d143a182c701f23b448178c6b186a15e42bd8747080e2fec0d3824f18560eac7da80471e524d7c7af4f2981f202f416e92a39d3e40c25fdc5790e8e15ec3a980f90eb60b1c768902f186a31ac3a290a50e861d742b68bfb25461e7c0d2819f1e523ddc60d8e4d1dd202e260dced1205e30d43a28f77214a00b4967814d1836416c91383e51d9d4a8e3a980f90e861d6c76b873d080e0b1c768902f186a1d142b692711c0e00dc01d92cf0e9e4a8c7da804721fa356c818902503be02f40f28e0f1dca379c7674fb59dc6079c7cd52a39c0e3c1c05292a297f703e43a1875b0af63b5c39e85790e8e069c5fd4ee99d3e0b747744bfb8e8a1d0c3ad840724e200ec01b8c2b1daa03e47438bfb1e5241447da8ef903c605ac3a891551eee434474f80b297f71d7474384e309da4144842904d1d322fec09890f31e392fc63a9921126461d749ca90a50eb6436c93a8743058e03e42bc857b0e8e3b5c39e90051e62355c8178751186a2fc49cc81510e8a1d0c01b815d02b23ca482881dd03c605ac7bb8e54a4eb1d143a1856d0eb60b1c07c82a5052e0a841459231267e1d3c7639275203a31f43a8873d1e3643d42d282f1048649c47df85790e8d3efe0518e0718fa1cf4781912f1f7e4acc94150db8ea64e5499192110eb60b1c07c8efd21b633c43a750db8e821d4c07c87430eb615ec76b873d09ca0b1c2bc87471832429499f8ed1205e30d486d8de90ada4d9c233903b207244ec802824f1c4216443a8911f0b4a476430a92b91ab63dcc7928d3d83ce3b8a95cced50e8a1d74750903117f235440ef81e703ca32bc7ab90f7190a301c78e8e1f071a379c7bb9094a67f42a415282a1267d4e563a1875b06da1d6c3a982c71c914c8e3ad874306da1d4c99185790e8d4d4e70384af015948463ad8753058e03e43ac82a5205e48449a98f51272a4ae463f85790b361d1c89d834b06621d3c3a08e171a794ae61cd8e48a72b1d642b5834b0e814d4e3ad935306da1d0a9a9c75b0ea61d6407c82c7054a383c63585790af61d1c9a99396a4231d0c3ad836d0fb61d64908875b0ea60b1c15280f918d64df470793951da215e42bd92b90e8e1d7460c939718c2359c3a0833923324e0477591469acf1d6c3a9875901f20b1c1528ed11c1e4e5477e8c6b242215ec2bc8747272e31846b387451a6e424c710852123d23784198874f1ec640926b3c75b01f20b1c707937d1dfa39241f1857b1dae1cf42bc8747272e30647a88d671c4214848f48de106621d3c7b58f639902356c7b94d67a1263bb469b8d671cf23b6489e5211a4220db43ad52118eb61d4c3ac82a501f231ac1638e0f26a63a7c85087470af644ba9cad3950eb60db43a14cc787a2331a95cc5790e8e15ec3a982a50eb60b1c07c92b924224e5e74f912ea72b16743a980f90eb60b1c3ac82a5272a3b447078efd1daa4e5c2b5855d0b2e1d043a2834b1ec63b6c9b892d6a72f1d6c89d874f0ea61d6416380f9054a40bc9cb8f5106960e743a08fa51f5e166481d53978ea603e43ad8759054a0b1c6358e0f272a4e5a9ccc0af245a02b29cbc7530eb20a943ad82c701f24d4c74f84c120494e563ad82c70eb6439477e539381aa3e6a9c8c339068a4e025fac75b20822fd477e538f834e1d0a9c6cf6d0a852fd61638bf4a7070b1c9c15387a70e150a9c5cdf91cee41c26c2c4df1b094e2660286daa70f14ac6fc538586ee0df49c051838e8e0f4c7819182a707394c1668eb120e13d1e6478f46a5f71d74294852b1d324bea9c0c7431b2a374a9bfc75b06ce4df27a5ced51e954df63ad83b11c914dee98c8f8a9f8f265c981897e993b0f4464e523380fe3942917c747036e48ba669c75b06da39227bdc4c709aa3dea77dd28b229e1d3a799c24b1e6545ee029917aa397472c77d4fbfa6d6) (ReplayFast.packedGroup 6 0x36543a790851bee305a86bc7450eba1b9c2b0921b270e32c46fc4e038eb61d0477286090c3218446e6874f06a600ec701901f1d061d0c63e81190e7a33a43a8836d0e861d6c3a2875d0dce158477290d71f36035c60c8ea71eb6457286bc75d0dce15840b990d725f641da674c7430eb60b3402983751f6a3bf2700c75b0e824e2c3a2875d0dce15846ad878d00ea1cf43a18e0119d21c34861861f0c12186430892930e9e02641a98e0326d6043408c85430a5644d468f8e0d1d3e35848cf8c0b0ea24bee70292fa99d338043a285610e921d0c03a873d1ab61d6c3a0938b0eba1b9c7728f511d120db41d593870d8e33a4841838306f63ea470393812396365488492d0a70f1d6c3a1836d0eba1d142b08ee524363d2c75690e7240e311c3a88e87224e4e1a744cf510e821d143ae86e70ac23a243488687259e1a6c6fb90810e9e3a64684810d02320aa490d8e0d1a4a341c9538c951bf638f48544e018e86069c3a0538b8e8a1d749c587410dce1584700870d23264aa60d38742a327464c3a18f511dca1d0403b92a90eb61d143ae8561022a0714842852d22ea3d646dc4e0180ee1d0430c8dcd0e9e3f641a98e00a71701dc3a086e70ac2477c78f8ecf0e9e37347a88fd91c0338847004d6f8dba35ba841c74107060dec9c08d951a42420c6fb8e94a1a31d243ad836d1dca1d0475a89a71c421d143ae85852422458c5ac8bcd14ce3ce4868938b140e32b43a290bb204646d499e899b1cd6280471789fb1cd23f8c92a8a311cda4c7c8db89750e82360c69c875d22e632d47a48d411f1225f47378f8b1b5a44dc7ca89f71fa23ffc7fb9313155a45ac6c592dd172a2e4c1c186c71b2a454c8415283809601d47504d0d8ea2179c294935d180a34243198d0c9c6b4b3c01d874f1d4618642f592950ea20b3471a52b38f3e42427dfc57b0e91407656d8db4a1e7012c8664e3586ea38d2868c5790e9149968529264a4670b2c919530185963b74861861926021d3a772cee50e8d4556940874e9dcb15e43a450258af21d2287ec5790e9138c64ad8e3112b93ba666f8ce52489371e66e8ce124894a7e556929e9ca30aa4025803300ea02e40748e5118d935c632d8b591ae14c0698080b4a55700ec9558dc69d630b1c1668eb10ea53ca6794873ea397472c3a14c35986a1d628c0d1810e7d35fe3a8873d0b5e35fa97ccc7125f1311e62387409e530b5479451cb834e472a9cbd3970e7d331e6638740a6bb1f5c9ae5161987a4582866d0cd0e7d41ee83d87589ef33de43a04fb98d9a3ee26d2cda526ed30d63968c34a3c7187c8f1517ba2f61cfa9a1cc7326854d169a287589cbf397c3ad4d5d8e7635728afd15f0eb13c7e78f8758a5a331cc9684e299c521d1a98bc1fb262d4d4e9459352a68f4d1c3ac4e4da14a48127b5cc431ed549be861926ea4ef430c93b533b8af21d228dacda1236a4cea920c5710e814e36017808d015d45166c990231b3a451447d4f0789223c1c39f50a9a24e1d42861d0c321521d4a978cd551d314bbe1d89182a147362c69c90a325de3da27e3ce691fd628244fb8f551f8e4c726bcd09718263b9c0bb84e51af13b9e3a38ee725e24e32932ceab0a85433692c807f219a3c0c15f90329bab01d46ea507b9ea241ec76786190ace499298aca310e8e32b46a789ff2176408c6d0899b1cd627ec7f48fcb24aa231c7b28fdd1f261d1450491a9247a39a46a28e6d26624c0c98f8ff9226e4c5293ad1111e7649d29b6c7530c8a4db2964c7590dce4b22998cd9926623ff28a2d1451a89368e146834307f93d3e7a787589b6b3f3c6da8da32481493e0d083870755386e3a28a0923523f447c48e1a99431d4c7248ca1249d306e39c87589a4f1d4467d8d26a1cf1d6c1b390e6a6bf3a0c8408c1d190a42aa615cdf9253234225fdc1df1d913ee674a86cb1f7130d636f86111e3d32867298e489e9b3d346509052a38f1d642b08f1f0c22471a964c7590ace4b2262acdcd2526315480a4c6b9d5627ba8a2c8e1228a237a93ad2691b15413e7368fe5145e3ffc656904ea4d32abc5538ac724d1436e9818ad5226e34b294fcac515864a7c55353959fda42e266bcc8b1d2d468e39d873525d1432e3ac829121953c4e3a98f130c1e468a60acc151f354dee85d90231b42266c735896512fa265c98e89fd1cd23fac50389f91f2a46a49bd4ed1a60644de3a38a31195a44da996cffb1fee4cb2886c75b06da3922939c7530bce49ea5fbcb5d1f1b36447c68b9d2022363a7cbd23d1a424912946c61f0ea61d6c30b928d1c263e5c12482c117ed34be69792729f330ddc1b083aaa4fb1d64762927d1f3146e68dc87469b7336e48205319918e4c628c9c3b50eb538a67149098a5634ac43a74c318e8e05ac61890969bd70d2c6f55245a48a464c3a2910d0e8138c60978e310e81465604180b2a36f2ac48db51858e82158c29091850e82137c2739194a30b1d042908563230947f63ac835323f9415e3a785eb20ad48469088748a56b356c783849d256a1cf287bd0f71bf23b42918c2911d3d2fc677c85850b0244e43a252618eb638dc20492a29aaf195c70f50e38eb20a448714d0ba06a3a928e7c7590eb642348e78e48a547410c14892a2a39f0b1c72990c3239e3a4a802c75d25d248dc8b5513b8c321a6c2f58fb6a6470a6c3bc828f202a)) (q (ReplayFast.packedGroup 6 0x392c2b88e730e9e36bc71085211f5e46fc8f287430ea20e0c8a0873d1fa7012c6d25141a24e45046fc4daf8e921d6c77e8d3724121d1c201875d0e5e15c47ec90931dfa1d6c904874708061d743a4872f0ae2392c3738e730e9e34dc76a8e1f1d5a102472490e50caa1c347128daf0d3a383c1d883ed1baa441439e8fd30ea2449c87b91c70a5644fc8bb5185a4121d1c77e875b08061d743a492110a421a7439784091c9639242b88f0709a24a3c93290931c1e0f9480a8ebe9c2b430c70a52098af21d226c6cd9702f21d0a906c7d9227d43fe87f8c7524194ac6861861b2561326664c86cf1e8149066ad849920614d461658e0ea25f356c78380b2a4c3410c148829d0552430c93092a3225e3b8c1f4840901464d4477e81872101313e9b1905c9f6302cc8f08fb1189d4d6e9ad803b24813c5675893830f9e3b7278bc6411ced4a369798fdea68b4a7c79f93271b1633ac54f92689b5f1b9c39686dd0d2e1c3280ec6d50dae1adc76650798e8a13c483c5307a60e3f227efcfdf23124072971ce6b25c636ba6b4cd690eb135ae7de875d1ad64d14946874e9b73389c3a4501d9a5a4072713c75b1d56389a786c75b1d56389e2bd873f1c4e39749084e279c4e1d6c78681bd06da36e2786cf0d0a7e150429d8e270af23c5c78a4c399872363278ac75b06da410278bc73f00ee071408e873d022a1d04088811f0fb61d6c76a84070806341c3ae836d1e2e1d1478a8f730e9e482429092c91fb245fc1549185066e3e8482352098e8a1d6c76a91e5191a44b49044f158e7e48443ad84071daa1f6c7cd8fb503ce394c16682c71d961d449458fd90a423c543ac8c4d239d3c568a7912d1bbd3c5e39f8077038a1d6c08a87410fb6484478b81dd1f363dcc3a78e4903ba3e6c2038e5301ae4c942688eed0a423c548f191fe9e2f1cfc908875b08061d7403b81c5023e04442038d07081204543a087db1c92394c16382cb23ae46e484c817b1d964a2c7ec85211e2e37a48538e9120e218ec3248c951a06345c75291351e9e1d3a64ac3df03aa325483051b983ce4e4a786c73f0a7e14ec03b8e270af21d6c77c8f0d2372071408a811f023a04443a08d070e7a44343a290d323ae021404890dd187e38cc1b68fb502f63dcc84c874f019a38ec816910908c6381c9b94e339ec205f4719510d8b0a3ef43ae4f0d9e1a3ef43ae4e278af215ec29a85411c4e069c3a052a5a54a02b2713c73f0eb63aac9088e5d1c4e1f6c03b8e21221a31bc95e8fd91f3a34ec0e281d71d9606148204d3b830641027cec1df03b23e74765510d8eb63aac9088e5d0fb601dc3ac910d057e0b2c1b69041080634dc3ae9093252234ec95f4c6f8eb61cfc75592111cba1f6c7108c6f1fb216147de875c98df1d6c39f8eab18de01dc8ea90311d4207940c28e32a3ab1cfc03b875b1f623aac9088e5d18de06f40d987db1c420b2c681829123aa05e406a9097080634dc3ae9093253630bc94e51d59d9607847964c6f8e7e3aac03b81c50e7e3aac9088e5d0fb601dc7108177023a06047b08c6f0e7a100c69b875d1fb2424c7778ea124b213443a882cb253a4a448ea4e278eb61cfc75580771c421d140d78e27023e060c08881811cce1cfc75580771c4e047439e81af1efe1d049088e5d0fb64af47768fd91dde13447d88ea124b21d441658d6523b61d62733c75b0e7e3aac3a291b91a0e434c8eb8e48a65b25f44bf89751eaa4c0a7cac40306fa10d27c5c5c31ea549ce09e84ff0e81332e66592729a7f353c85d90231a8a366469f899b1cd628047c4897f132e4c744fe8fe91f9649547b28fdd1f263e2c7ca89f91fd639b498f8ab11fc246dc998932d1fa33e247c58f951fa2399c7aa8a089cf339e46138ec09d8b3d441a48ec4a307460c3a28ef90b0a4d3a8fcd0a523f143366a3857b21994d8e2979362a1ab3b5486a4c5b98b64962668c3d319a1347e3a1857b09ca4a0c39e51f9a18647e270ac3ed1c29471e3a2852b227e37c48a4538b8e8a15843ae86e7271639cc3a791c706a63b943a4901f0e861d6c68f928b1fb203e48a385210a1214346748ded196a1c343a88de90c12184473b8cdb22b9471e3ae8745186a471a68fc7490e8a15843ae86e7271639cc3a78d1f2126134473887450ac21d743a1938b244a1d243ad836d21261b9c739874f1dca01d489f873d1eda14c499b8f1f0e1a1a746f78deb253233fc67c8de9048a193c79153378e8a15843ae8743244a1d6c1b6909326761b9c739874f1dca184432a91c71c3e422c1a98ed5240a481c75383b10ea2034c82e81a71d5305b47544d1f8e8a1584284850d196a41fc38691351b9a4a4c68f93369ce337348be8f1ea38f1d7491287450dce15847678def0a164a648e3915ca7171d0c5338a07271627bc6cf87451dca3ce485d8561203e23ec81191b5195a4cf44ff8e2f1ce23e4c4cd875b1c021d043ae86e72552477c3a7803b1d9e3d4478f86092416231c55c8c351776269c6748e6b0ea227ec7348fe324aa42c46df8b9d1bda446c605836d1bd2420c90d865521a2424a6dfc75d0e8a1b9c2b08ecf1e3e1b643698dbf212538063a081a70e854aa63a092a90e861d143ae86e70ac21d247008e030e1a3d44982873d1d121d6c1b683ab27163b9460b9387093a435a60bcf510e821d14373856121060e0c1bd86c70076) (ReplayFast.packedGroup 6 0x101c3ae87490e5e36bc3a292110e863c9c35192fd1c1e0ec41f292c520b615ec77f8ed91b763ed47718e2103ce365c8254dbb9ee6012c29b8dba9e4f3bf43ad92090e8e100c3ae87490e5e3c9c945874301ea03dc07c8daf0e8a48448b18d830812101c7248c6b0ae22f343a78ab91b9e3544025804700a61cf43a884e5224e3e1c96592af013640541d983b918a22eec71f8d39249a4e3c9c08eff1eba323c0f9816b200d4b2e8618e3b1a2e4b2a957c5710eb61d1c201875d0e5e4a2c07c8d510e86012c02987510e7a13947c39127008e03d43c691631daa4abc0588e071f4245b46d3914d1bf218cc8388de918960eb41d18c2d1c42450c8bc838b26c9312e3ad87470806360c6358bcd07d631fc5dd924d1a7145b639e875b091e45b49324f878e7a187c2318f869b9f1d2479380f916b2299c77e875b24121d1c201875d0e5e03d407b8daf2422458c6c18e491c9615c45e6857b1f6a3b8c9c781e503be25cc6e78c4b1a722eec70791971e05373e6e783e51e01312e5188a090eb631ac3a38743195a269c6a789ff1c5e3f2c92a8f3921761d148d488c71a8a36746d0899b1cd627ec7348e6d263e46dc55c874f080e23ec7da8ee3266206840f380c31ff23cec7969313154e321494f8abf247a4c5456f8adb260636dc89b87430eb6100c3ae8fb51dc606840618f3b1c2a34a47d2cb9d2022499c85c524d8eb61d1c201875d0e5e1d0c0298ae514ce28c45048cad134e353c4ff8e2f1f9649544b98f3921761d148d488c71a8a36746d0899b1cd627ec7348e6d263e46dc06c88fb26623fe4989929f15be3d9c556804b0e7a13943a8804701f22d6407a80f7080e15c491e9315260644dc6968adb1c2a2e7480885211f4242e47ec845f08c23fb42c590d9221d38566c58db5172a2e4c694838d1e753c9e90487470e9236bc3a292111dfa1d6c201875d0e5e392c72485711e4e1d3c35192fd1c2a49347d24f27a4121d1c77e875b081239247938c4b051e407c9cb4f27a4121d1c77e8f271f7e4cfc6cb8d8d1a794cfe90487470e9236bc3a292111dfa1d6c201875d0e5e392c793924d25fa2ae45e68d83177634e479c90bb0ae238847df88fb20464cfc5ac8e4918d6367c5188a09215a299c7c99163235210242038743134e32b40d381ab0342353c4b989ff1b4238bc4cd8fcb1cd649544fd90b11cd239b498f91b720063b246f38f011da63bcc6b788c7173a3d446a293311ff24c4c55691bd0772320c9cb8c6325fe36f46c58397172546f698a91bc9d934a0c39e87450eb610242038ec90112023404890151d3e0ee4628903117f207940ef8f331c7235dc7a88ed925aa40f2764c7450eb6102489792651d92077c0fa8eed206240cc8728e9f008e4e3468a8e650ebe3ccc8bc9109042e487a926d2090e8e1d246d787450ae238847df875b1dfa101c7248e0f07620f949628d1f20b61d0c0a78ed9250640f439e84631cc93c9e90487470e9236bc3a2875b1dfa101c72485711f5e3c9c70783b107ca4b142bd912f20b61d0c7da9265249a011c76481dd03ea414460e8d07028a3ccc7044f279f5e4cfc90487470e9236bc3a292111dfa1d6c201875d0e5e10247258e490ae23c9c68a84d11c264a3c93f927d22661d0c8df8fb51bb64a0c3a88d51252e1cf2793cfaf24121d1c3a48daf24223bf43ad84030eba1cbc7248e4b0ae215ec7938f071e020294050926517f640c2793c7491c961d6c90487471dfa100c3ae872f1b5e1d147d28ab9118e48243a387491b5e1d145338a31141200ec4b98f39217615c4725875b1c9200cc2bd88fb204636848d48d451b3225f44ce930b25c628047178fcb24aa31ac4fd8e691cda4c7c8db8d9f215a3e4c8588e071f5e3e845ce8bcd1dfa100c6c18bbb1a724cfc5ac875d2422458c39784070e86269c8df8cad0ea22b949988ff926264a7c56f8f671e4e1a5c34693271dd2462c9464f279c0e1d1476790391bce1b8c8988ed909e634849935131a0b60264898533fa4121d1c3a48daf0e8a484477e875b08061d7439784071c92392c2b8933f1e4e379c7288faf217a3e943a78249060a46148f291e923ce444c8768c3b251e31fc683938d273206d470380390e8647ac6e9857b2072011c6038f291aee07cc3af51859c9648243a387491dfa1d6c201875d0e5e36bc3a2933f1ca23e943a78faf081214849ad91851a293e969088efd0eb64bf470792c50af644bc3a18f731f6939467938de70e923bf43ad92090e8e100c3ae872f1c964cfc6d78745242215c47108e510e9e1a8c97e8fa51c1e4b1468f905b029e40ea728c7491dfa1d6c904874708061d743978e4b267e36bc3a29211081215c412483051ca21a8c92f4e519c421d6c8bc8d15251e1d0c9c78e511a3e3abc39e525fa4121d1c3a48daf24223efc77e875b08061d743978e4b267e09241828f290c923c9c6f38409080e3b547248eab1ea21a7434b86f7075a30ec616925f220a32a478e91431df22fe49168e789e4f1d2477e875b24121d1c201875d0e5e392c99f8daf0e8a48442048ed51c9215c4739874f04920c143248f2721ee38847df8ef31ea21a7434b83ad220a497e1dc8c8324be4e5a779c75b0e1a45e47798d14a1ef092485e8ecf07d647a436183ae9b5f48443a4875b1dfa34dc904874708063b543ae872f0dce387c7568e491d56))))) (q (q (q (ReplayFast.packedGroup 6 0x77c1b68efc9c6f42746ad875b24121d643a48743269a15e43a3857b0fb648447718d511a8e014c7b9873d0ea21d3c272920f1bce38dc76a8403224a1d7471085210a3a147c2cd8c0b1e82387c365910519a60db41a486470c8216b493283a320a63d342958de90ec239dc655906a9c6f1d6c71b8efd24ca05fc62751258eb648243a492110af21d0c6ad857b1dc6351c39e80530ea23dcc3a7920f1bce3d3c3a387db1daa100c3ae873506da424c7ec8e1f220e439432a864f238e44927a7d09d1ab61d243ad92090af21d1c3a1857b06da3bf47a781df038e3b8c7b9920f0e9d3d3e3ad92090eb21d243a185790e8e0db470792c51c9242746ad934d18321f6c7a78d071ba206d48858d971e0649941e990e30a9a07547a88153183a4d648254f4f8eb648243ac87490e8615e43a3836d1c1e4b1477e8d5b0af63d3c1e8874f1ee63b8c82181e523863af284ec75b24121d643a48743269a15e43a38c190e8a0db477e8e0f258a42748cb8d071922434c0f18d96a32f1d143a3816d036a465a84ec7490eb648242bc87470e861d143ac836d1dfa383c9a68c19257a077c0ee81d91b2e324468387490eb648243a18d5b0af63b8c7b9874f242215e43a3875906da3bf4201875d0e6a102470792c50fb60d2487193971a063a7c7ec909d18463d5a6adc75b24121d643a48743269a15e43a38c190af61f6c9088d5b0a6e48043a2836d1dfa383c75392c5080632443ae8d071ba21cd40da9197257a077c81590311a8e3f6439e8f57091e127460e8df925ae3a5a8cbc747232e43aa900c75b0e860db43a4875b24121d0c2bc87471c4e27bc4d38cad0af623ec79c90bb204646d44cd8e6b13f63d544b28f07118e14f49008f2716b248445de8759179a3bf47078ea70806102469b875d1b06494c39a8d391a8a4c0c7e3932d25e23c8477a873d091e12746fc8e1f0de23bbc710859919d21d4473b8dffa38a37fc8384eef8eb61d2490485790e8e1d642bd8743240214f47078ea71dfa100c2048d3725e23c9c5ac8bcd177a360c69c8f5511f63ce478388c724a635149818e2713de269c65690bb204646d44cd8e6b13f625947e3932d1e423bd439e849d091e1d7490887351bf2387c3788d051e3a2e745338a311a9e27fc7f48fcb24aa367c7ee8f931cda4c7c5588fe122c614dc6ad934d18321f6c8498fd91dde131c26a92a3206245dc3a88ae526ae031c5038e7721e225cc83490b30b8e16fc6c58f53172640f422f900ea5e31d24908875d0e6a356c3ed875b0a423f64777928325461d4439e92f125a53c863a487430eb615e43a38c19269a341c5338a31134e32b46a78e2713de27fc2bd88fb1e7242ec81191b5133639ac4fd8fe91f9649546cf8fdd1f2639b498f8ab11fc2484477e84030eba1cd48b18d370812383c7838d5b0fb62e7462691111b163c8471081a71fb23bbc4b9928325464e5c70c91770ea22b9439e8d1d140e12749a48d049e4315e43a3875b1dfa100c3ae87351d4e15ec7da83ab1a8e0e0c39e8f21091e48e2900c75b24121d643a48743269a15e43a38e2718321f6c68c84df1a0e480485283b326fa324466b8d8499231f6c3ac875b0e8a4b141e88f4f20b61d3c77f8ed91922322c8c78e210a420eaa66bccd70e9248443ad92090af21d1c9be8efd08061d7439a8ea71a32337c3ac8743269a30642bd87db1a6e3f6471085211f6a351c626873d0756123c24e91052361335e3a4875b241215e43a3937d1dfa100c3ae84090eb248041d990a50e86306468c934d1a0e137c2bd87db25464e5c1e78cd71ab63c1c7b59078a6fb1d6c1b687429e9f1d641548f4ea403334c3a1534d8eb60ec49a64f278e921d6c90487430af21d1c60c857b0fb61d6407c82a51a3e3c9c9018e491dfa441c707920126fa10243ae939719ee346468383cf19ae356c783917720f341e404a912e99af1d243a185790e8e389c3ed875b24ca36149b18745258a335c75e4cf799ee1d6c904874901f2347c79392031c921f6c3ac92110e860a942bd8ed70e7a36bc7078ea70af21d1c9008efd08124b4c9329363272e347462f84671f863dcc7718fb503be069c8cb903d1a6e152c7a052d38eba356c7838e19093a45dc6fc92d29f871d742bc87470e8615ec71085911f6a3c747b9863b1c323f0a67bc74901f21d6c90485790e8e15ec3ac8f272406383c77e8409272e3474900875d26fa3a9c9088daf0e863b5c39e8d1f054a30643ed8cf718be1b44233901726ae40ec81c8e210b22166428e851f19de3ed46748d091aa23dcc3a88ce7195e356c7839241093a178c73b9177018e37e468287451c3e40d42a78d10a6af1d0c3ac834b034e4e0463c93569e4f1d2490892091b5e3c9c62fc74f0e921d6415280f90af21d1c3a1857b0eb6334c798824906920ecc2048305272e317c75e4daf8e6a3f043ae4f278eb61d24904857b01f21d0c76b873d1a3e15e43a387db24221d64669836d1e623f0485283b31d4e10249cb8d1d1e4e38840d3918f1b5e3b8c75081df03ca44fc8cb85450a96355c8494daf9aa2014c6d74f278e9203e43ad92090af21d1c2bd87590e86334c1d98f3108124e5c68e836d1dae1cf49088fb519d235446d7cf730ea2454470c8e76a2af1cb42b89141253237bc8ab5209a4121d6c1b68742a41315c43ad8e491dfa392c90487470806) (q (ReplayFast.packedGroup 6 0x42bc5578ac715562b0c56f8f6718b61cf4893857922ce28c47fc9313154e2afc56d8e5722ca28c43ad82cd0ea20b1c3a9873d224e1d3c8c88749051e34744638ab918d6269c2b8901f11f62eec7728f390e8a3d5450382cb057e494c5338ae516b22f344b990b726964c847ed8b5f015a381c9158b9d25d2428c37392251ade3cfa62dc74f0eb63b9402580750066316a8b3d0030e921d6c163875325fa1d3c8c88ab922ce2eec53382cd15ca1d445ac8bcd00ea483489f873d1462269c295935d1cda4c7497390f1263e27dc56e8aab1ffe3d9c5618ff915b24c4c72b92ff154e2ff455f8b5f15aa4c847c88b5d18ca2e747f78d9126a931963a88d551a192fbe3a7828f016a46045f78c651e66423a747c75b058e1d4c90c836d0c3e3b148944d3799621d1477287490eb60db469b4d5981a63aec89f4d378eb638dc15f82cb1df215f42c28d371ab20b1c3a9921925da4bf43a790410ae2394c74790c3051e1de471d91f924ee3a7c7818fb323ee304434e91ed1e0e05e46bc4e8f8eb60b1c3a98e8f0a8e3aec7dd80d301653a3e89f8fad8eb644bc05c926500663eb2658cee50e8a1d243ad836d1c6e32c4873904107ca3a3c77c857d0b0a4ce47c28c1f01aa05b48484e8f8eb60db4658904107ca4bb48738ee50e8a38dc1638753243215c41668751203e3a3c3a786190d4639cc88c903f0dce1cf43ae90f305da3bd48554e8f9c6e15c43ad836d058e1d4c90c8cb120820fac89483e507da4bb48738ee50e8a1d2416687511baa1cf427291271d1e15e423386190d4639cc81f916d25861b9c7118cc321553a3e71b85710eb60db41638753243232c482083eb22520f941f692ed21ce3b943a28749057e394c2bc8e8f0dce1bdc37c875d2586330c8558e8125423ac49ad906f05da4dca661c75b06da05b46618f571843308460a4cc3a2f202b406e8f9aa58738840d3913d22f2152c89f80aca2531d243ad82c70ea6394c30f84d122524b0c8f64e8f8eb638dc166875106da1d2465892ed20820fb41f582c70ea615c480f8e8f0e8a13942bc9127198644d487892e71572299c4f78ee5195a3ce485d88fb204646d499e89ff1b3e281c7178fe71f2628c47e592552162266c7aa896521ce0b2c15f925315ca2d644638d45265a4b8c4cb89fb1cd239b498f91b715ba3d9c6e180d300de3a7c89f8ebb2322469c4d3936315564c7482e8ac313ee05ac0b8816d02e6374456c8fff22223df472b8ff917fa4c4c5af8aa7157e2b549908f9116ba363c85c8fa11c0e3994629808b1e653e8677292190eb60db47d081fd1cb23ccc9a0912124553e865e68d8327163f247d08b9d1a69370e3ad836d0e9232c4976904107da0fac71b82c70ea648642b8901f09ca15e41668751224e330c89a8dc321ce3b9416582bf22fe02cc8be80ad1f422fbc927875d1bde3834948903b26c638847548c14a49f46043ad836d249e303c04591431e660e149a04c0fa3021d6c6818f03181e496289ac75b1c6e0b343a882c70ea6449c7728745243215c416582bf226a34143868d1d0d3a3a7c6818f0324b246048bf8f2f01664dcc8ca8def181f02046078bff02f238a2797cf0709a23cba661ccc3198a471a658cee50e8a1d243ad8e37058e1d4c90c8571059a1d4476a8413080634dc3ae901f0dce387c31d8641196239cc3a782a906920ff4723873d224e37e48e3cdf5238d391e3ad8075006643cc63380b899633b943a285710eb6100c3ae8e37058e1d4c90c87491a6e3b543738e1f0c8218ec16582bf059a1d4436f8df91bea345c2958cb11be2340c723829119664c467328ec30e7a139470e50018ea6187c8f84def8eba1d142af9127244a4a446f7852b200143066c090c1262138de3ad87490af21d0c3a38e370eba100c1b68efc9c6f38dc53387490eb648242bc8a31134e1d0c3a38cad1a9e389c4f789ff0af623ec79c90bb204642748da899b1cd627ec7f48fcb24aa367c7ee8f931e9e281c7348e6d263e2ac47f091b720063d544b28d5b0eb24d347938b5918321f6c9088bbd179a458c39a858506da424c7ec8efd220e383c8728d1f2506100c2048543118e1cf46c1925325464e5c6a28d3926064cb44cb931d13ee3ffc7fc9313253e2ab456f8cbb20223b8c3a78ab925fe464485c8aa7157e2b6c6db92671a5244dc4b9803b18064b32771c7431ee64d9c7718fb502aa43e265dcadf0e8e269c3a18b9d26ae25cc89b916b1a5a362c56d8b95172636dc3638c9f19763c6264fc74f1572464464f4e379c6e299c3a4875b241215e451889a70e861d1c6568d4f1c4e27bc4ff857b11f63ce485d9023213a46d44cd8e6b13f63fa47e592551b3e3f747c98f4f140e39a4736931f15623f848db90031eaa25946ad8759269a3c9c5ac8c190fb648445de8bcd1c421664290859b19d22e743a88ae519a60db472290a507663bf47d78fb50eba360c2a184091a8e01240238f7322c634e49b1852b24a61d3c55c82a906924d5c1d189731bd225f44cb931d13ee3ffc7fc9313253e2ab456f8f6724ea4bfc73b8d8b20a205b488852758e8e3c0c9cb909901ea05ac0b692749cef458c55c874f2176408c4b2897d132e4c744fb8fff1ff24c4c5ac8d1d23224bfc73b8aa71b1640a48388abf222237e456d8c230c2636d46c388c7231138de3a4875b0af21d1c95e87431c6e) (ReplayFast.packedGroup 6 0x37e468b8f491a0638ec7c48d3f015a44dc8bc935b1a5a1a8c5ce8adb193d3ba63ad82cd15ca299c51887471e7242ec8118da1267a266c7358a011c5e3f2c92a89fb1cd239b498f91b7253e2b7c7b38f65215a3e4c5588fe1058e1d4c8b182cb057e494c3a88b591d62378c5ce8ab9264e3ba48c58d9b1fbd436639e87490ea647c426884630bd2424c86c90e0a713299c5188747195a3ce485d875b058e1d4c7df88fb204636844cd8e6b00ee27bc4fd8e691cda4c7c99e8a011c5e3f2c92a8f65215a3e4c16687510e7a39d415f8e9f23222abc7f091630596494c90c8ae516b235149988ff926263f346729327173a1a747588e9927113f365188747195a42ec8118da1267a266c7358a011c5e3f2c92a89fb1cd239b498f91b71a8a4cc47fc9313253e2b7c7b392451a124c0c8c591371a7e34b456d8fcd1cae4c845fe8f9116be2fda88aca67146228243a38cad12e63ce485d875b058e1d4c7df88fb2046368499e8f65215a3e4c4cd82cd0ea21cf473a912722c60b2c15f925315ca2d6430c861f0c122ae446393251a8a27bc6cc89ff12fa38bc9718fcb13f6495473490b11cda4c7c8db9003197a3a7c8c88aab15862b7c7b389a7266244547fc9313154e4d2e55f8adb1cae2ff45af8f8d16ba3e449908ad52696484c7cb4cbd94ce1d6c1638753059a1d4439e8e750c3e4c944f78cad12e63ce485d85711c423efc47d90231b42266c16582bf24a6231c6a28d9912fa4b8c4fd8e691cda4c7c86184e523ae2b945ac80ad1c0e45e49ad903d0d1a1a5c5ce89a70c322ae485d90231b424cf47b290ad1f2627fc7178fcb24aa42c430f88c71a8a1cf4272916326623fe498993271f1e32f48788ca71c3939d673a874ea4771d6c2038e371962475c163875324320db42b8804b00ea4b8491d8e21034e3efc76581df03ca079c6cb8d690e9e1a8c8c7907d1bce425476c8121212135a63ad8fbf21e601d416582bf051e3fd2970d0c30c32187c970523b8e9201d40258e370eb60b1c3a9921906da0b343a8923b0e9e39048dc8ecaa4771d6c1b6804b2476101c2098749059a1d441638e532192341c1998d69199639f47494d6980ea012c8dc8eca986b38dc3ad84131daa2f346c18bbb1a721d743a482c70ea648643738585186a387c6fc90a10eb638dc16387530ae235a43a782bf0596345c681919124321d242c2901f11f62ae43738d6f134e3d548b18cb123ae494c533836d0e8e28c479c8cad2176408c8da8965133639ac69b89ef13f63ad44cb931d13ee3fac736931f15562b0c85a8d6b118e31046a2897326624c6c6af4d6b8eb638dc163875324320db42b88d6b1ea244a26afc75b059a2b9455c874f057e0b2c68b8d032322353c85d9023236a266c7358a0113f63fa47e59255155e2b1c56f8f671c7614ac163875322c6494c3a88b5915b6395c5fe8b5f1f1a2d747c8932115aa4c249098ffb1be6156c24f88c71fa23d2403a8d5ea16b1d6c1668ae515721d3c15f82cb1a2e340c8c88d4f2176408c8da899b1cd628044fd8fe91f9649545578ac715862b7c7b38f651fba3e4c85790030a561d441638b5925fe4c4c7fc90b516be2ff472b8ad9242637cc2ad849f118e31046a2897326613ad64be932d12e63d0c75a8f489a6f389c3a44cb18eb638dc16582bf24a6299c1638753243215c41668ae50ea22d645e68745140e3b947aa8cb1177634dc80f88fb18b63b542018f4b0eba360c8b186e7186a35a49128d391ade43548ae8e1f0e9e2ae479f8e95173a37cc31d86411816362c9098df5034e231c99d89731b7246ba62dc75b1c6e0b1c3a992191a6e269c7728cad0e8a3ce485d8571203e23ec81191b5267a3d944cd8f5512ca32c45dd8a0705960afc3a4925314ce0db41668ae50ea22d645e692ed20824bf4635874f157227fc7178fe71f263a3c4638d45265a4b8c4cb89fb1cd23f8c92a931d209e27dc98f8fff18b642c474f8d031e06496487991811a2e012439e91270af24b9c5188ff9262645944b990b721461d746c186e7244a4b2469c8d6f1d9e304e5ce9344a147299c6568f392176408c8da899b1eaa25943ad82cb057e1d249298d45265a4b8c4fd8e69209e4c7c4cb931d13ee3ffc5188ff926264a7c98191371a5a2b6c1668ae5267a27fc7178fe324aa46dc56f8f67058e1d4c97e8ab90e9e2d645e68e631862428c69491891e76361c0fe8c12a147395c5fe8b5f17763f3c93393212172428c69c8b9d25923da28b2ca67140e1d6c1b6904118d63b9465687451e7242ec71b82c70ea648642b88d37203e23ec81191b513363d544b282cb057e1d2492992ed19624bf43a78e8f118e351499692e313f639a44d3904f263e265c98e89f71ffe316c879873d0af228c47fc9313253e340c68b82cd0ea2449c9738e9f24b201248c08f0315724cf44ff8f651c5e3f9c7c98fe324aa42c45ac8bcd00760d3c9c581a722ce30c48b281fd0102418c17780b5218647e48998edc986330c498b516597761d7c79d808324d202d486191f9257e1a749745167870a09041d74c5b940e1d6c6358ee5195a1d147aa8f3921760b1c3a992190ae2407c47d902312ca0b2c15f874924a6231c6a2932d132e269c98e89f71ffe299c8da899b25c627ec734904f263e4cf44ff8e2f1fc649547b28fe71f264bf455c874f059a2b943a88c452322))) (q (q (ReplayFast.packedGroup 6 0x1d1c62c87592582449c7128ecf23be3c043a78c6318e61a7475892cf20361a1c3a08d2f18821d14686905f0caa164c7ba930101ba3a7c1eb91caa0bf1d4c84990710b0a498c82f4d2f8eb61d0c1b682c70ea60b2c72987db2516035c7ec907123961c749318d2e98e71f6c3ad82c70ea61d0c1b69041214a0b2c2bc8c591bce1d649608ecf1ea238b49a08de91e020afc7298e4f0ea2302c0d3874118e64ccc633928b1981319e3a98ef720e218ec82f4c59a1ce47ea660ccbd1d3e47d48a44cbd87b60f24658875898c7388436c91e49c5b38b43a14e4f8eb60b347274e2d8eb60db477e82cd0ea20df471690411cbe3cc43a98c63197a43c4165925315ca3aac8528b5908462d2c2128de70fb62f346608c5907b60f246338745140e3b943ac8bbb0e723c048ef88c70e9e2ae47d2874112e615ec7698f550af223ec9748a67235d3e968e580dd1f4933063ad836d1dfa0b2c82090a51e621d4c72f837d1bce1f6c8f98e9f1982306c3ac87391e02477c937874f1dca15e478191f51dce3e94272874099831d6c1b68e5f23e63bf4166875106fa38b48208f310ea6318c65e8cc10596354c9298423169610947838499118e23ec8a28d45230e3f5c2bc8c009faf1f6c3ad836d208242946f38f310ea61d6439c91df0e9e49bc5dd8e9f134e3bf41668ae50ea20b2c6358b59179a1d145038ee50af232b45188c1123ea37446908fa50e8225cc7698fd725d13e9601d91cb01ae02d28c3c75b0af2461a65ed0a51bce1f6c6828d1d18364cce3ac87392665306e60d875a98c71d6c89387590792306e2bc91869c5b1f6c3ad8d1718e61d04716874306da3cc48f987530792306c63151f38eb6397c8f98efc98c742946f3875b18b20f246318ee523be1d3c01d87431c7e0db40d38c83270938b63ad904106da1d0a639c7db0eb6123c68b8e3709ca0afc1658d0307b61d14772852b24ca3ef43a14c55855202e290cc7490eb60b1c3a99219059a1d4426892b71d1d430671b875b1962475c163875321821cf43ad8e37058e1d4c3a48cb123ae430415f836d186a410462a86090c3e430c518921925da4bf455c8eab179a360c5dd8d390eba15c42bd88fb18e638847168a09197a034c89f89a726c63e940b9905c997b1d6c1638753057e31548eb90c1197938b6272875b058e1d4c30f874925fa1d3c3ae8571059a1d4415f86e70b0a45046b7909322ae196427885291c5a156a639c75b06da30d497685710e924104755857b11f6139471b82c70ea632c48eb90c10c3e486497e8ab90e9e2f346c18bbb1a721d741668751057e394c6398a090dce16148a08d6f1d9e4a6487791331be614a4838855b0b3238b689f8e2d2601430603a92e098e71d6c1638753057e3154304861f21863aac16589a71f4a31cc63d90c1268530d65e68d83177634e43ae8e370e921d6c65882cb057e494c163875324320b3457287511ca630d450490a10e8e28c479c8cad080e48ec39e91271cea44548dd90c30c32187c3048ab9118e3104992897313de32246a084cb11f6269c7d2ca6714621d6c1638753059a1d4439e8e75264a27bc3a38cad057e31044b982cb24a6231c89391451b424cf44ff8e2f1f9649544cd8f391a8a36644be92e313f639a4736931f236e367c8568f932162458c8eb8ae516b24cc47fc9313253e2b7c7b38fa51a0a43c49238ad91cae2ff45af8f8d16ba3e3c7c88d21264248f486d4f8f94ce28c47fc93130eb60b1c5ac875322c60b345728d9f215a3e4c8589247236e4a7c56f8f67155a0b2c15f874924a61d1c79c88c71a8a1d4439e8e75195a15c47c78b9d0d3a404429090b922f23fb405a91372712371c9814fa58e8e32b45188d171e92340c7c48d3f232244dc6968d2915b63e946da4d419572299c6cf90ad1f2645146d0933d13fe38bc7e592552162266c3a9873d1cea458c5ac9071134e37e47358d171e9227ec6818d411cd246444be8e6d155e265c98f8ac7263a2aac80189f715863ffc56f8ff91ece4c4c55392ff269532263ad8e37058e1d4c30f90c30e8e101c76a8cb124320db46f48eb10ca20e8c1d38c89067e32048dc8d0701ba011c88580ad257a07cc0fa914307163c728ddc75b1c6e0b343a882c70ea61cf489384e50e8e101c3a492190ae2394c8dd91f109a2118c86c85e90a3a43828ddc5710eb638dc16387532432457c82c82cd0ea21cf473a91270e8e3ce485d8cad1462458c65882cb057e1d249298a6715ca2d6472988c718824c946a2897313de36746cf8da1215a266c99e8f9313fe38bc7e59255237641bc93d8df911f6345c7a48d991a063e244be91911cde36b49718aaf13fa27dc7f08e691ffe39b47fc931f2626269c9ad8fcd0a4233945ce9326a37732c43ad8e37057e31044b99325118e0b1c3a991630596494c533836d059a2b943a88b591bd23ac46f183a319122e7455c833f247a46ec6838d8b1a32342490991af1f7e23ea88ac75b1c6e0b1c3a982cd0ea21d1c91d873d224e13942038a09196248642b88e531c42069c4b9911520b2457c86c89a726b71d6c1638753059a1d4439e8e75264a27bc16582bf24a61d1c79c88c71a8a32b485d85711f7e23ec8118da1267a266c8938a3122c6299c90c8ae516b2394c7358a011c5e3f2c92a9389266227ec7fc8e69262639b498f91b7253e2b7c7b38ee920de) (ReplayFast.packedGroup 6 0x409c72f87db019e425c6e88c1f24de0f5c78091f50161409e6429026983f15e43ad874306da3bf40679097251647ec9608c590e7a4ca43a08fc10ea61d1c7de90a51aea4bf43a78e53183e374479e833320e24e0c6f493409aeb1d0c3ad91fb25820db477e82cb1ca6397c2bc87471f7a316439e8d47265e3f0403a8e4f0ea2439c1f283ed1aea307c79e843522e231840588ec300663bea8fdc75b0e860db477e82cb1ca615e43a38c590e7a351c9978fc10ea61d6487391fb183e3e1479e87351bb24a2c8e2907127061d3c6f48dc89bb31d0c62c873d1a8e15e43a38fc10ea61d6c1b68efd0eb2439c99782cb23f63e1460f8f3d0e6a394c72787511f4e397c21a8c611bb206ac0d0857b00ea41cc83690cd22021d7c01580b89bb31cd43ac875b05964ca43a0874306da4cbc03a87db1bb2369463b833119223a042c28f150a423f6405a8e0700663e7a994d3290eb531662bc874320da1d6c727875118b23bf416387531c5a0b2c82090a50fb630043a2901720de37a47588de31b921d649609127243a0e141c38c1f18ea320c63f8e611bda38843a08cb1251603d47ec91430b0a3a6c6e290c324c6302290ec7592682487483d4dc9a1ce0d2460f83aca0df1d0c3ad8c591dfa0b1c3a98e2d20de439c60f8dc90e6a1d6c62c8e5f1dfa0b2c716874320de439c60f843518c23cf480b82a9069230043a2906d0e8e0b1c3a98e531dba41c494587cf1ec205ac6e88c6d0b32132c0578c592082429477e87db1c0e00ec3a084e51ab240f476584ff02f2402c11483ae98db1d6c16580bd01a63c0c63680b52202450a7b0c75b21ce307c21a82a920da1d1c77e82cb1ec2304484b91f3017a034c9c98c6d220202d40d09142983f1d1c77e837d1cb2374460f92c7185141be80b8c010e8a1d1c3a1875b1c9e1d4462c8efd058e1d4c71682cb1ca6410475590a50fb61d649609127200241bc2c28f1f0dce430c680863b1bf24504931935d1be213947ca8fa50e8134063ad8e4f18b2410485287450e861d649608efd058e1d4c373907b1e3e430c2c28e5320020b2c72f87db20e24a2c6588741034e00ec68092151bfa3e9406a8ebb252134063ed87590dce3b3c78f90c30b0a1d4489391691c0a1b543698d0d1e461cac9488d01016a3ea46e5506f8e8e1d6c77e82c70ea60b2c7298e5f1b8a3724931837d1dba41c4861928b19621d047d28c6198c247d280bcc010e8a1d0c3ad8e4f0ea2316477e82c70ea638b41658e53208242943a78de3202e1d649a392c1224e18646e2926320dd405e3ad8c591dfa1d3c3a38743058e1d4c71682cb1cbe439c80b8d0325ca304472c8f8502e63cf439a8c4d20ea40fa80bc75b21ce299c5188e4f18b2410463589a70e861d1c6568d4f13fe30045038e2f1f9649546cf8fdd1f262adc8588efd0e9e378c3a28f392176397c1659253058e2d643a98e2d1ca61f6c5e68c45052246b480b8f7b1cb23e1479e84350e6a40fc8388c5d203e186430d84d5098e2a7447d8bbd118e2abc81185991a8a2b1c8da8d99265a266c4cb92e3263a27ec4fb8e691ffe39b47fc931f26264a7c5538abf227a4d9c1a58ebca27b2b943a88e811fde3d441a58ad1159e43a489e8f8b0e813dee3a38c79183e374a80bca6714621d1c6568d4f13fe38bc7e592551b3e3f747c98ab721621d443a785a51e7242ec3ed8ae5179a38840d3874112e64d9c272857b1eaa39d4233918f11f643145de903b09e213d4811899b202e2594735921319f625f44fd8473132e39a498e8e6d13ee4c7c7ff91b71ff24c4c94f92471fde468c9748abf0b0a2a9c7bd909298031d0c3ad8e4f0ea2316477e82c70ea60b2c72f87db18024bdc71081a7034206ac3a084e5239a1d6c7278c591dfa38b41658e5f180244043a391d724b61d0c89c922f20da0b1c3a99041214a38ec8d3875922b24b0497e5101870a0ba421a525b81ea496a8acc75b1d561d7c8a1821f1c7e320c6c083c3217e35f402580170022456498651a78eb6316477e91d7058e1d4c7168e5321ce39647c28f3d086a1cd417482eb234d41b63a381710186425a8d3d1a70ebd47363a0874f1cea119c8e690e2a34f0a441a4914322e24de48d351718ea613448b8906ca5ef1d1c3a1875b1c9e1d4462c8efd058e1d4c7168e53208215ec97b8e8709ca138c88093430e8243fc7bc874f1bc6169467d8fa91a464e041d88c7f0eb241d469352f7a5ee1d6c727875118b23bf41658e5f180234743a1913923ae1d1c16387531c5a410485287db24ca372c783848f093a34146d88eb92726425c61881711dee012406b817b18ae10d483183851cb231fc6198f6b0eb2318c1478e7498af315c8974ef78eb6393c3a88c591dfa0b1c3a98e2d20823b2c826928b190a39647c284350e6a3bdc9c1926ca72707849c94eb98eb644e477e82cb1cbe30043a382c70ea6410472787511d72305483291a5017a03540b5904d190a39647a2843505d2317462b900918c61d0297bc7430eb644e4727875118b23bf41658e5f18021d1c16387531c5a394c8209363250e3ae483291a502d602f406980d5209a321472c8f451f0a3cf421a873505d2317462b90090e82318c2688f1525ee377a631cf6b015a1d648a18e7498b31d6c1b687429c5b38b46f387db0eb6393c3a88e53058e0afc16587530e860db482090a50af2)) (q (ReplayFast.packedGroup 6 0x40042908fd9212632c426a84c70eb235548bf80dd1d3e472c14891c0a2ff45f48bf874f0d421462718cc590e8e07dc3ad836d1dfa31340d392151842472c3ac80d719613e2662c92110e923bc48d1901f11f61d1c0fb874503fa3ce439e875b06da397c77e82cb24a6394c82090a5189a069c7988e4f1d6240044638d451f1238c49818d8718e20ec408c834112b62fcc8e58d5d00921d3c8b39222a0031d6c7588e530e921f6c90884d120023c5492b91f12126333c3a786130dae483c7918de719b237d2718c73d0ea235147c49303231625744ad8dc71c6248fc602927325b616b486752f5a176408c5ac91271c0a400491b92f51a6144a63a38f392176316490887490fb63bc48d1901f11f6408c0fb8a070e8a32b4518875b06da397c77e82cb24a641046358f3116b231340d38a671c9e2b943a892152396035c06e8c210eb2449c91b8f991a420d04698912925e93e6690a875b27023e646e691a098431d1c3ad836d1dfa31340d38c20a3471d1c3ad836d1dfa31340d392110e921cec39c87591843439c1a58c20989b31643a487db2422299c3ad8e4f15ca1d445e6874112e638dc72982c7057e0b2c5ac9253189a1cec39a87390b361f4c5de857b0af2468c3a189a711f61d1c5188e5d1e7207dc65690a518d642ec3a28a071a9e367c8118f55215a27fc6d089651f2638bc4cd897d1f9639ac4cb925513f64c7473489f7209e3ffc98f8ff9236e2ac49898fe1155a3ef439e84e5200a44dc9818f431a8a3d244638d711e0e118c259928524c940165e6900522d612742d58b4d0ca6404a7decc5914ce1d24626857914621d1c0fb8a070eb648443a18e5d18d6269c6568d4f13fe38bc7e5925512e615ec47d8f392176408c3a087451eaa25944be8da1133639ac4fd8e69209e4c7c8db8d9f215a3e4c5588fe12006265c98e89f71ffe3fe49898aad179a1ce45de91a30eb2439c3e987351f7a38dc15f82cb24a60b1c5ac8e531c9e1d448668ef5188a32f48b090ab235a46ac8b59221263244da626cfbd0eb61d0471b82bf18b21d241659253058e2d6472989730fb648445338ef11c9e2b943a88bcd203e23ec3a189a706da31348208eb10a42429463590931b3e134426a84c70af2231c3a38a311b263ce40fb81fb03fa32b48118d450e8a281c6588d4f1b324cc47aa90ad0eb22ef44ff897d1ff24dec9818f9321ce38bc9898fe3209e44dc92a931f1a5a46dc558929f155a2b6c7f08adf1b6e4d9c6cb913f03ae035405f8f03182a42448d68cbd07420e6472c916b09e213d427d84fd09fe30148878e7b1a723da46aa873d265e41546f98e991a4a1b6c68386a1201608743a750558d26415469985a3204d35563a884fd09e230146aa9248a27f1d043ad836d1b2e42943a8905d1fde4d8c39e913f24ca3554765901d20323caa9b3c7410e8607dc65887590e92076c6e883c71fde1cf49b3920f0e9d3fbe03a804b1d953136772875b06da41046358d9f18b248443a487db1de2407c47d8fbd0e8238dc1638b5905960afc729897314ce393c5728751179a3ce40fb8cad21761d145038cb120463d543ac8da112ca439c2bc933d133625f44d38a3113fe39ac4cb90ad1c5e27ec98e8f931f9639a44fb9255209e3ffc98f8ff9236e2ac49898fe1253e31346cb8fef1e4a38842cc851f0a3a354402580dd18421cf47a8834922fe1d3c81c916d1bc637948e285a51d4a18f481a4fef977a1d643a08f5524a625cc53387492126134426a84c7118e351498191371a5a3fbc5688acf21d2170c7a9903d231e381c3a7920f0552300a626c7590eb60db40b9816d1ba2313474091c102f248c475b4e599c423a1c0c08177207a463c70390271d9641749b18dcaa04f1d6c16582bf1e06034c5f74c219d0231e40b68c211ba53ef63ad8e4f15ca316453387491de2269c3a185790e8e3ef463581f7140e25cc3a08e3701b623ec06788df2176408c3a28f5512ca25f46d08cad133639ac4fd8e69209e4c7c5188997263a27dc7ff8ff926264a7c15f82cb24a6409c4638d45260644dc6968adb1cae353c4ff8e2f1f9649548db8adf1ece2ab46cf90ad1f262ac47f09003214a0b1c5ac8e530fb648443a88bcd1cb238847ec873b0e6a1ce45de91a3200a445c6d48b4b169a46b45af84270ca63f6c90793210e9e2adc7e78d4d231212746c44e5998b21d24778928b0af21d1c3a18fbd0eb60db471b80d72422393c3a88f9b209a05cc0b68c851a0e39648a78759238231348618e810e763aca8a7d28b0eb638dc1638e530fb61ce47ec914f0a42485a813c7490af21d1c3a18fbd0eb60db471b80cf01ae1f6c9088e4f0ea23c1c055902724ca4d8c82e817302da4c348268c851a0e470439c861f25161d6c1638e531b824684749530d98b21d2477885790e8e1d0c3ed92111c4205dc7ec87390eb24704873930ca04f31643a480a901561d6c778874306da15e43a38e3701ae1e343ed921109ca3ebc6cb90271c4237447ec87392381316662c8748a04f1d6c1b39027208131663ad87db18b21cf403a85791f82351c3a193290e8e1d4c997836d1f7a1d0477e90a523f64b046ba92fd0e9e00cc8138c1f219a32c4956828f012202b497092191c21307e2bc87470e8635d47de875b06da3bf41658c590e7a01d46a391fb25824ca43a08fc10ea6429497e874f0066) (ReplayFast.packedGroup 6 0x3be46dc88fb153e46a485689a713de408c7c98e6b13fe27ec4b28e2f1cd225f47e58e6d132e495498f931d155e46dc4fb8fe11ffe3fe4989929f154e2b7c6b1875922be187c30c88c7157235149798abf26062b6c89b8db71a523fca6b1ccdd19c23b343a287db1ac61d043ad93511c6e4b1487e8e55057e33427f9cce3189a1d7466e8f3f22c6360c5e687591776457c69c86191fe642e26d6c9731b8e43143a08ee5195a4cf47b2899b0eb60db4626875d0e921f6c98590a114623ce485d8f2719c6337479f8d232422299c71085210a3e14744d38e6b14023f747c98fd30af636e447d89ef204627ec4b28fe912fa3f2c4cb9255263a27dc7f58e6d263e2ac47f08dad25be231c68d87590c22457a68dcd1b1e7242ec47d90230e7a269c5ce8cad0eb60db4626875d214228c43a08f2716b248448b18a6712e6360c5e68e3719d2394c15f875115ca494c9b691271a8a2ef49988d391ff2362c9898d3f248e361c7e290e908761d843238dfea5bf1f6c626875d0c26457c6f092df1c6d36b63a485911a461d047728e211fa61cf428e851f0eb60db4626875d0fb648446d68f0708c640e42808cf319de422c7a086470c8a37e476a8761087a38743a882cd1df936b63a08ee51b7227bc3a4857b11f616446918e211fa6269c2908cad0eb60db49858f391e4e338c626875d19ba3cfc3ed88c71b5a1b8c9bb8e6f2186457c38682a907de3e0c91a874ea6ef31343ae86e30e921d0477285211c421d6c1b68d23189a38dc06e8f2526ee32046e883ab190a3a749028f409b5b2e74626875d214228c43a08f2716b248448b18a6712e6360c3ad8bcd0eb22ef49a88d391c6e362c72982bf24a634fc7a48df91bfd39be98592110e821d6c73786191bca38da737cd231dca3f4c39e875b06da48443a4874f1cde36b43a24e6f8e9e231c3a08ee51e7242ec47d902313de348c7e9873d134e32b43ad836d0e9242845188f2716b248445338973235235149988ff9262639bc6d68a089e4f1d6c1638f269b5b31343ae86e30fb633a48f287511d3a422c7a08e4d228139be5338a311b8e4314656933d133639ac50089fb1fd23f2c92a8f392176408c4b2897d132e4c744fb8feb1cda4c7c8db929f15be231c8d48d4526062ae43a78f651fba3e4c5588fe1173a1d6c1b68ce3189a1d7466e8f3f2422458c6c18bcd25e644dc6c58d2d1a723f2456d8bbb1a6a36dc9a8834924ce4b1405883a31a5208a454e530b92e6371c86287411dca3ce485d92110e92132c47d902312ca25f44ce930b1eca4b8c50084d1118e13542638ce3189a1d7466e8f3f22c61f6c5338d83179a1d6c71b82c7059a0afc1658b590ea22b949298d45260639bc6d689fd1fd23f9c7c985790b321d0c4d38a31195a36e47e5937b13de49547369331263e3fe455893131fc23dc45de8d391ada1a3c3448ab9182535b65188e6d263e46dc94f8adf1ece2ab466e8ce112e61d048258ecd0a0235b4504910f226e42cc9ca4f718e921d0c2cc87411c6e4844268928b0fb61a34658903b1c0e4c8e908875b059a0afc8eb87511a2a02dc9918f709ae735cc3ad53079b164c1a7d5c6410c7637d27b8ce751ee1300e3c68dc1218602c28e4c75b02320dcc8264dd78096375a895d12b21fd3e8e3a18759068a0ce46e8875b05960afc1668e531f461cf48e48c03015a3eac06e841725664caa8e4c3530e9e0d1419c815702b6472462492031b6543f63ed875b1ac63b343a291d720b54cae3a1875b26560ce41b28c80989b1d6c626840321fa1d1a626cc4d0e864ca43a485790e7a1d6c1b68efd1ca6397c7988c4d18b248447788e4f0ea21d1c0fb91a31c624854758900118d6439c1a591cb1aa2035c06e917d0e9e16948a8906b0daa408430c90c30eb60db462681a7270a4844727875123c247cc68b8ea5238217249c08dd12135408606b80dd22fa1d3c2d281a70eb60db48109295201a4a940bd8c14a3971d6c62681a706960db462c90e7270a0ebc908901f1dfa394c72f91cb1f36076c74691c10522429c863ce9f218d3a3662c87490fb61d6c1b68c4d034e3e6c0b891cb078e0d2c8739385075e3bf475881f70e8a07f40fd82cb208242949088e4f0ea2449c95583ed1d1a04ec799874f0c321a6c3868edd25b2498c9af4c6b8eb6393c5728c5914ce28c43a381f7140e0db48208c6b195a3bc43a487db2346269c6a789ff1c5e3f2c92a87451e7242ec908901f11f6408c8da899b1cd627ec7348e6d263e46dc72f8efd0596494c6268f310e7a485480088c71a8a36649968997263a27dc7ff8ff926264a7c56f8f671c6225d47c491371a5a2b6c75881fd03f6394c75590a5034e1d443ac8d5d22d238d48938e0525ea1d3c6869237069e459c8e5904d1f3631c41be8e8703b605c46c083af1b963ccc1e18ecb044642fc9458d7d214e38fa8b3c75b06da31343a7834f034e459c55c8bbb18b207dc3a281fd03f641048528f3116b23bf472f87491cc62f34024804701ae03743af8f3b17de34a48f99267010642e405a8d3921864afc7b452159c6225d462c87490fb6468c4d387470eb60db477e9041189a069c9088bcd242a308489491cb0eb22eec06b80dd25d23e642148341075538c662c8ef10e921f6c8d1874703ee1d143ad836d1dfa394c82090a51cbe31340d38f312422393c7d78e311d62)))) (q (q (ReplayFast.packedGroup 6 0x40943a387db1f7e31343ae8fef21e631540f3828f25da02b490c8e249cb705cc3ed8c4d1b061d745e6875b25163f646e08eed23fe161438d8b9d172a362c69c8bbb0692396c9a08c9d1cf141ce3a08e370e921d6c98891d7057e0b2c92982cd15ca48443ed8fbf009640943a3807520e600cc55c897311f63ce485d90231b4232b499e89ff133628c47678f2716b231343ae916314ce360c5e690c30c3e231c6a28d9912fa4b8c4fd8fe91f96495405690fb26f203dc7ec865117763cec2c2871b0e3234e44d38aaf14122e546b793311f8e2b1c6c590b91fca3fe45ce931f26261a7494f8aa70db62b7c55f86b71ece2b6c93392451da14c463ed8c4d0eba1d1465885851fb143ee30f90c30eb60afc729803300ea31346c18bcd23ae02b49bc928b17764e0c8388d39173a37a46c59111067e43ea7a4d30f204a1d1c3a0874302da32b43a487db242231343ad8f492622187c71b82bf1dd24a2c8608cb123ae4de2774d0250e8e3ce4908861f118e1d6c3a08e37057e1d2416592531a8a394c39e87db1f7e23ec85d902314623b3c7938dc714ce25cc6268d830eba2f348499071134e1614998874514123fe48eb931326f22eec69c8e051dd14de686186fd0dfe1be48bc93791de538166908e05222240da988cf490e92484476787411e4e3024268928b0e7a1d6c6e3874306da40943ed8973189a360c3ae8bcd1c6e32c476e8eb11bd24c445dd9059186a34e49768f1f1412269c9ad5311a51632c43a4875b1c6e475c15f921109aa131c26887db189a1d741a482a90b264d0489793111a2a45e434b86f71f72422a7a4cecf24221cf4893874109ca4c3c55c89730e921f6c7df88fb204a1d1c79c90bb204636846e38743195a4cf44ff899b02ea1d6c1b68a311e4e2d64626875d22c6299c6c186470c8a3d246fc8f43091e36644be92e313f63fa47e592551e0a231c70d928b09aa38742208437087a32dc65987610b2622bc6dc89a70a864cc47e38fd10dba3f947fc8ff11ff63cfc684931f253e34b436291b715be2b6c6898db709ea13e4504895b2312499c85c925d0df645e49914e1d8e9248443ed873d09ca449c626875d1bf2123c7828e1d1c0e4c8e71b93231961386e3a0874924221f6c767873d09ca449c626875d1bf2123c78288c714ce409451889731f7e23ec3a38f392176408c6d0933d13fe266c7a48f431b3225f497189fb1fd23f2c92a86450c8e3c9c5ac91632126269c2c285890e361c549988fc70e8a282470d8b951fca3fe48d48ff11ff64c7c94f8aad1a5a46dc56f8adb1b6e343c703845f08c21d848878473087a414c2d68d9f260e40a48618c031fda499c5729279231217448339244980731346c1875b179a42e469c8fc9177634d45ce9351258a300c9885307989a1d748b18d83179a179c2e98b9d15ca4c1a6cfce531c6d343e39e8e1d086e10f43b085e91a1d3c1639e84d10c3e118c782530f957240943a387411d9e1d0c0b8816b1e7228c490887490fb63efc47d8f27189a1d749878d21134e367c46384d10c3e424c60485890e32432439e84e5224e118c7c3847521c14326626875d0eb6396c86490a51c213d26626875d0e7a3d248938df89b3f2ae453390251462367c4b992110e921f6c7df88fb0e8e3ce485d90231b4232b499e89ff1fba3e4c4cd8e6b13f63fa47e5925521621d047938b59189a1d748b18c3d22f603dc07a8fd91e7616143a28a09235239a46a28e6d2662352261ecab91b3e25cc85d90231b424cf44ff8fdd1f26266c73589fb1fd23f2c92a90b10e8230f4621919124a62abc6a28ac71b324cc47e390031fca3fe498f931315564bfa8bdd0250e8e32b479c8a3124221d247df88fb1d9e1d047938b591b8e31343ae916314ce25cc3ad90cd22f61cf45729127216e3d542c28c2b266a437c69f4c2b8eba3d248c58c2aa16f299c5188d9f12e61d1c79c90bb2046368499e89ff1fba3e4c4cd8e6b13f63fa47e5925521623b3c3a08f2716b231343ae921122c61d1450491a91cd242dc6a28e6d248a4cc498f921324a14c3e4d38a671b3e25cc85d90231b424c3c4ff8fdd1f262d648b187490e8232b46e8899b1d1639ac85789fb1fd23f2c92a92f91eaa16144b2909312fa13444cb88c7263a4dec4fb8e6d263e2aac561926926263fe47ff8ffd2496281a97cc9730e821d1450492f89d9f1d043ad8751059a38da768ced11a5140962bc8748a5df104c9774dc79a461d04626875d1b8e409434686e3204a1d6c3a1836d09ca1cf474387490fb6484485087470a72385c7678e731c561d3a812c75b0e860db46cb84e50e7a3a1c3a492110eb240942bd8e370e8e385c715833d21ce0ec43a781e71fde4a2c6f290c3213d371e3a08f2716b225cc6e390c519ba338c626875d2422458c3a48a671b061d6c5e68ee51e7242ec8508a310e86269c1b68cad26164c3c4cd8f510d1a1a3c3448ceb1eca39ac3ac8bbd0e9e2ae45ce8a9f14024d4469c857b1b720aa47ee8e3711f627bc7c982cd057e408c4fd90af0ea22b944b28fe912fa3f2c4cb9255263a27dc7f58e6d263e4d149898ff91ffe2824503909f241e438c20981c719714c2e626875d0e921f6c98590a114621d047728f3921763c9c5ac89731b8e431466e8ce12422458c533875b06da32b499e899b1eca36b48258ecd212634ac67a87451412) (q (ReplayFast.packedGroup 6 0x4c7c7e591371ff22aac694925526262b0c8db8d2d15be2b6c7b38e151f9234d49759266a2071d24658928b21421d1c3ad92830e860db43a085211c423c9c9088f0f0e9e38dc88180d706663202787c75b1bca38da785c7471e1a1d0a881ce371ca63a4a6cec74f189a1d2485087471e7242ec46391a91a8a36749418743195a1d6c1b689a70e8214845ce8e2112e6360c5e691031e163c3c7e9803313de05cc638923d222225944be8997263a27dc7458d8b1a722eec15492329d172ae43a78e8b14ce31343ae90a11462269c3a18747195a25cc79c90bb1b3a36844cd8e6b13f63fac736931f15562b0c6a78a011fd23f2c92a8f651fba3e4c85787411e4e2d64908916324d24c4c80f8ff911f63ff2658c75b0e924a0c3a18ecf0e823c9c9088cb10e9e39d430c8e410e7a375c2cc8de499631d043a492830e8632c471085211e4e1f6c9088c0b09a2187c8d04ec59d8a187c2688f070eb61d0c1b68e53057e37948ff83a91e0a449c944873d041600cc7218fd29e0b1344783875b0e860db47d787db189a1d7478292cb1e8e3f4a762c61f1e0e1d6c3a1836d1f5e1f6c626875d06663b147e986df1e0946863ad836d189a38dc7298e93069246847b74c0b989a1d7460586e70e821d6c9418e210e921d0c1b68faf0a423b3c79387db242238dc7138e53264a15e42cc8c3506923f541d18dd50dfa37a439e914120e130d63ad836d189a30d486092ed22b5302e71387411c6e394c3ad874925061d0c1b685211c423c9c3ed8c4d0af216646058c3521824bb47628e929817302c71387490eb61d0471b91d705960afc72992831c421d0c1b68faf0a421f6c1a482a91faa4dbc73286ff07a640e41fe916f20b5302e71387490eb61d0471b91d705960afc94187431c421484605836d0fb634842bc905905524dbc8a483d301ba416c6128f9aa0b3313486090589c4f1d242bc8746a5071d248128747250627bc7138742a5071d0c9418f8115723d244c692110e921f6c7df88fb204a1d1c79c90bb204628c476787411e4e2d64626875d22c6299c3ad836d1b2e4c4471b82bf0596442c77a928b1fb2035c0678eed0b0a269c796909721324be420381b726ea340c39e8c3d224e231c7838f049deb1d043a493110eb638dc8eb82bf1dea0db49418f49204a1d1c90887db1f7e3b3c7938c4d0eba4da406980bf1c764364019936125c202b462a92b7186a4bb470850d98e823b3c7a492831dea4da48858e370d2e1d6c1b68d97204a1d1c79c92110e921f6c7df88fb1e4e2d64626875d22c6299c4b9873d21b2410497690271d56346463a8c7b17e23a3c8ab89a72629442e3a0874926221d6c71b82cb057e394c77a869d173a1a5c7a88f4906da365c94190250e8e3b3c79387db242231346c1875d179a442c9b480d3017e3c0c8978e3b1a3206d479f8d8b1a722eec37d917707a636e47fa84d122e21cf4776914125754da63a493110eb60db46cb90250e8e3efc7f7936921b3484439e91270eb638dc16582bf1ca63d443a493111e4e1f6c626875d082630d415486ff07fa43641e9936ea25f40947a492830e821d6c1b68d970e924c4477a869d173a38dc885912f05961d1c6268f03204e104c61a8d7307a6368a813c74925061d6c3a08e37057e40943a380bf1c76034c98891d71dea1a747a88f4906da3e043ed8fbf2082409c9438faca04f1d6c1b692ed2082030c05e80d50e921f6c77c81f31d1e409c7969143190a452a897c7490eb6475c7a887470fb631346c1875d179a31c463c91111b1634e45dd82a90df60f446dc912f07fa150c20993631d7e417474780d32291442e3a0874926221d6c71b91d705960afc7298ef51ea24a0c7c08f49204a1d1c79387db242231343ae928b01ae033c7768f2d212e42648858407036e38ec6818ee900664dd41ef821d20c2423c32490fb23fd3ba63a08749262240943a387db25163bb47a4875b1c6e033c84c9363221636e47ec8ef50d3a2e741b68d971d9e48446268d830eba1cf48938ee90e3637e45ca848f1b16150c37d925c9dd34a0c7a4898d1d9e1d047938ee918113c162688f051af53bd63a087491e921d6c1b68d9725063b3c9088ef50e7a449c75787490fb645e43ad836d1e4e31343ae8e37057e345415492cb23f24a2c7b7cc35208134563a493110eb638dc8eb82bf1a2a1e340584ef58e921f6c94191791e9240943a392111f7e3b3c3a08f27189a1d7403a804b26c2424c7968ef50b0a04843a28f6f2186187c058875b23ae38da919c0750eb648cc96280b09edf31343ae87490fb6424c2c28745204a1d1c95b907d0e1a0d2415490a51ede35ca7c0d0250e8e48443a487db1f7e1d0435186190e863e0498793610e794a0e90887490fb63efc7a48ecf0e821d6c3a78e750d46186439e930f00ea4a2c268874306da4a0c7f78d9718d13d263a1874924221d047678f490e9e186498784d1251639d439e8075204a1d1c7df875b06da3fbc87981e726224bb47b592fca61f4844987875a9e9340943a392110e921f6c7df87410eb61d0c7a486a30c323e0439e9361261f379471b4f819f021d0295bd2b721254d863a4803300ea48443ad928b09a24d848794f499e924c3c81287470e823b3c3a1817102d605b479387490eb638dc729931123ae41cc90c928b1cb6302290cc7490eb6475c019807506da) (ReplayFast.packedGroup 6 0x4142642c7431e4e3214086814b193644b489851238e8631343ae80f901ea448c7af8e8722d93b3e7248e210e9215ec2bc8ce90e8d40968128e371c9238843a487430af248443a3861918323b3a812c7490fb61d6c7248e211c6e1d0c626875d204a3c249388c1921421d1a812ccd30e85392672487430eb640941b68efca04b40947938e490e8631343ae875b058e0b3415f91d70ea61d44949872d1d624ca41b6873d20822fd4893928b1dbe1d2462087db0e9e39d4784903f1a4e0eac6fc91c91bfa3e6c8268c2518ee31e47438e7f007a45b2758cc4d0eba1d6c16387530e5a3c9c8eb9293059a1d4415f8e531c921d0c7588dc11d664aac3a484d1015e02dc3ed8c411d3e1d3c148836d25da3b1a812cf27034e1d0a724c7431e4e1d6c72482c70ea6475c3a490250e8e3efc94981a71fdd4a4e79390c30c32187c949902f0e9d3fbe626875d0eb60b1c3a9872d059a1d4420a84131ca63c9c7f791b909a247bc6504fef989a1d743a9872d1e4e1d6c9458dc1194146e63ad84152372101c8eb8f27189a1d7416387530e5a0b343a882cb057e1d0c7f78c410e7a1d3c893903f1bf2345c6818d271f3641348e481dd03c6365477f83df03a9349e3ad82cd0ea20b1c3a99127189a1d74396903f1bf2123c2d285e31ca63c9c6a880dd016e3cdc2718d269c931d243a1875b06da3c9c3a181a70eb615e43a38407242215ec7248eab1c963c9c626875d0e5e1f6c71b8ed518fa33a439e875122560fac1d983b107ca4b1464b8eff20b63a1c37385852282387a895c7430eb615e43a3857b1f6a01246a88ce90ea23c9c71b8c7d0e7a101c9088e4b1c9231343ae872f0fb641447438c851dfe44ac79b93471df2077c7ec9240a25749c48958f5122a94d1e626875d0e5e1f6c793803b0e9e4d1c8ef8de7244e026c8985051a3ba1d6c2039211189a1d7439787db0e86414487f816b03ba078c3a7861925023a8c9a391df1e123c6c1d58de7186e3ddc7604ecfa2561d3a7d5cc4d1f561d72793cc4d0eba1d6c3a08f271c6e0b1c3a987350e913c9e3a08c4d0eba1d6c3a492110fb63c9c76792830eb215e471b87430e8e394c15f82cb1bc232b48eb903b23a2427c1a4833d06621d3c6e88e171bca4714307863b231a345c68190cb0826399406b80cf1e4a3bb484b4e659cca3b0c8b6503b8e821d6c94187591c6e1d2465691d71bc20b2c15f8e530af21d1c3a1857b1d9e1f6c908928b0b32496484f8e651ea20cf41988e1720754966626875d0eb60aa47d3904305221d3c7f78e9f1a0649647b9873d1a2e48e2656c75b0e824a0c3ac8e37059a2b9453387490af228c44d387430e8e32b46a78db913de27fc4b9857b11f63ce485d90231b42266c73589fb1fd23f2c92a82bf0596494c6f088c71a8a36647e393311fca4c7c8db8ff926264a7c56f8f671eca3f747c98ab11fc22ab45e68c4d1b062ef469c8ecf1e4e2d646e3875d2422458c3ed8745140e3d54981913722d634b456d8e5717fa2d7c7c68b5d1f224c8456a8ad1159e484c87485c3190e43c426384d50b32463c7a982a923a543c68788c4d0eba1d243a285850eb61d0c1b68e370fb648448498e931c420d241988c810e9e3f4c6f28f73210e3a928c7c7411b8e3b3c5338749250615e4518857b11f61d0c3a38cad1b7227bc79c90bb2046269c4b9875b1c6e0afc16592531bc2231c6a293311ff24c4c50387451eaa4c0c89b8d2d059a2b94626875d2422458c6d0899b1cd627ec6cc8fc71fca4c7c94f8adb1cae3c9c5ac8d4f13fe3fa47e592551eca3f747c98ab11fc246dc556916b179a360c5de8d3915be3d9c5fe8b5f1f1a2d747c8932115aa484c6438acf15a2170c87487db2516131c26a85991ea6463c81e8ab92612381c7e78e9f1a0643348c480b5181a361a749cacf15a2170c8748c4d0eba1d243a285850eb61d0c1b68e371ca63c9c3ed921121263884290851f0a3a3a4c1d183ab173a37a46c59071172a191c38b87130706443c7a98fd322ba41fc39e85ab199232946518d4a9bc31d6c3a4874306da1d6471b8e530af21d1c79387db242231343ae8f0709a237848e8909f0e8a16148498e210a423a4c7d783a30c16184c6f490710c7637e46fa852b1bce499482451d1a3a21d6a84fc75b05961d6484f92ef1d794a0e76787411e4e1d2490892831c421484658928b21421d1c881861f1e1e1d3c7628e36a3bb47743a151038e9242843a08e3722063c2c4f75103979a31346c18749250638843a085210eb61d0c1b68cb10f1a03d488190c32422186480f91d701ae41343ae90a10e8e3e6c0b6817102d630e45dd8d3915721d3c07b8f3b14ce28c44d38cad1a9e25cc46386090c2246a48a28da1133639ac5008f391a8a036c47d8d9912fa265c98e89fd1fd23f2c92a8aaf158e3d947ee8f93215e0b345728d9d0e7a2e747678f2716b2458c7e393311cda3fe498f9313253e49a45538adf157e3d9c56d8d8b1c0a385479f8ffb23163f4261cc74f069230e280fd2112206186455c874f118e1d2494189a70e8631343ae8cb121421d1c6568d4f1e7242ec51880f501ee1d6c1b687410a422e747108ecf1e4e2d648b18a6712e6360c5e68745140e3d542c28e37203e48946dc82cd057e0b2c06b88fb13de2b946cd92531f36408c9bd89ff1a8a05b40b8816b1cda38bc98193311e76))) (q (q (ReplayFast.packedGroup 5 0x4dfc9ab8efd057e41349358ebd20870a4482190c723a141368268e870eb61d0c1b6937f26ae41048528efd057e394c3a48e210af63c9c0d385790e8e33a43a88f0d0eb21f6c908935126521cf41a58fab189a1d7406e817b01ae30549b185431e0e127424791e11bf2340c7d391b2a09b1d6c3a1836d26fe4d5c77e82bf1ca61d24710857b1e4e069c2bc874719d21d443ac921106960eac9a88fab209a311c6e980d7191a496475e537fa6fe1d24710857b0e863c9c0d385790e8e33a43ac875b06da37ac1a583ab186e4d4499491c907620464968804923fa35fc6a18daaa6af1d2471085790e8e1d6c20484071e4e1d642bd8743034e0db41a583ab27024d5c6469045082638dc70592a2a6ff1d2471085790e8e48443ac87431e4e1d6c1b68deb0696069c163937f1e620bd487a93569c9731343ae875b1ca63b7431d8df9093a46727d5cc4d0eba1d2439a92109c43484471087430eb63eac3a882cd06ea392c9c587489f571d0c79381a71f5638843a4938b0dbe1b74626875d0e8a16148f2861924861cb437385610eb6334c15f82cb207e379431d8df919aa345c2958df11a064a2c626875d0dce15843a18f27015e02dc14880dd20fa47249538e8499a738843a4938b214a334c3a14fab9c421d249c586df189a1d743a2858523ca186439686e70ac21d6c2688fab1bca48a28f2c7490e9e4794710938b0dba31343ae87450b0a490c39686e70ac23b943a18f270eb60db40d392ed080e435468c92251bee39fa8f2d243189a1d743968e210e8a1b9c2b08ee50e863c9c3ad932906da069c1a7873d23ca449c95586dd1c9a1d242c28ead22ba420c3638df2a55738843a4938b989a1d7439687451e4e16149c552438e863c9c3ad92430ea24aac6f485e30bce1d3c3be8deca48731343ae872d1c421d1437385611dca1d0c793875b059a0dd492192071c6e306472592950e9e18648ef8f090e1a0ec434d8f350f3e04341d5912d0e914a5601d8f26a5573c9c955803b0e9d4aae9558743034e3c9a955ce210e8a1864626875d0e5a1d0c793875b0e921614955929527161a8c1b68f511c423b943a28743189a1d743ad92ed0756305c7a54e218eb638841668751058e1d4c3a18f271d6639246f485e3223a37b2724c75b1c420b1c3a98e490e92475c9498e53189a1d742cc8e909d6739243a48e210eb6475c1638753252631343ae872f0b323aca710cf270eb639247108e3718fa1cf4812803b0e9e3b3c3a885a5006e00f4626875d0e921cbc3ed87430af615e42cc92110e8e186489385e3227630647db8f511e36334c1b683ab214a3bf475391dd186e448c6428c470762) (ReplayFast.packedGroup 4 0x388479387590eb64dfc3a48ebd1bce1d0c2bc909f057e0b1c729873d24221d442f387470af61f6c7d58c4d0eba348c1e78d031a2e37e49c18edd1e2a422484584c709aa4d4c8be8fb119fa1b043a7907f1f5216946854df9a6fe38843ac92110bce3c9c7d58c4d0eba18ec6fc92b50b564674809874f0c2645f29c8ce371c421d643ad87490af21d1c793840708264e448464e378e864724025873d1aa238843ac875b26fe1d242bd85790e8e33a43a893511e4e4844626875d1c6e4d3477e8c191d4e10249c09391210a3a1c9308ebd1bce0f3c6638c931a061d147418d170b0a3cdc91c9088a4c34dfc71087590eb648443a4857b0af21d1c67487510bce3eac3a18c4d0eba430c93082a9054a0a44945874f1a063c446ee8d171e2d421671b8e210eb21d6c9bf87490af21d1c2bd8743210a42046498ebd014e49828e4c75b1c421d649a887490af21d1c2bd87431e4e47247cd8dd126563ed477e532b9c421d643ad937f0e9215e43a38f2726561d0c8e492110af633a43a885e70fb63eac626875d1ca60b1c15f9043211a3af42099183079e324c7818e9f1a063b2c68b928b1fb23c4c290874f00763a0a821c75b057e38843ac87490af21d1c2bd92111f56410a9bfcfab1c421d643a18f270eb60db40d3834b0e9248442bd85790e8e)) (q (ReplayFast.packedGroup 3 0x1cfc3a1875b06da1d0c79381a70eb638843ac935126fe1d242bc87470af648447d58743189a1d7467487510bce47246a8804b0e7a38dc72982c7057e4e4486182a9052247447d3874f1a06131c26a85990b26191431d85a522a2345c8cd8cfb0d72392c66690a51c9a14e47708c99197e415c6768d08a723472471b80d70eb60b1c729937f1c421d6490887490af615e43a38ce90ea2179c7938fab272241046dc8fa307c64ac48f84db99c421d643ad939120820ec485291c91c6e035c06e8743009635443a4857b0af21d1c67493511b721f6c75e909f1bce460c6918dd31ba23a1c60a93630a863dd47838fb09a47) (ReplayFast.packedGroup 0 0x7490af6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000202010000000000100020000000000011100000002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000202010000000000100020000000000011100000002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000202010000000000100020000000000011100000002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 56, 60, 64, 113, 128, 172, 181, 189, 252] 0x1000000000000000202010000000000100020000000000011100000002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 32 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 31) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 31 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ false
    have hv : Q7.OrbitH7.ext p d 56 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 64 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 86 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 21 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
  · change Q7.OrbitH7.ext p d 90 ≠ false
    have hv : Q7.OrbitH7.ext p d 90 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 94 ≠ false
    have hv : Q7.OrbitH7.ext p d 94 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j2.mp hpred)
