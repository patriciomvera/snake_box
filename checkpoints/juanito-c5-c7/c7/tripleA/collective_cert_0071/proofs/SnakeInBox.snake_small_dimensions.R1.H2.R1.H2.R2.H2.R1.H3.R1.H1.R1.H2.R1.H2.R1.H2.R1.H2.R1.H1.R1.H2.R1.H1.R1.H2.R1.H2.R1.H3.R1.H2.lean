import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x122894)) (leaf 0x1422744c891)) (.fork (.fork (leaf 0x18a13422805) (leaf 0x13c8c8)) (leaf 0x1fe3c47786f))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0xf85e93d0)) (leaf 0x1ae32463887)) (.fork (.fork (leaf 0xfe1dc2b837) (leaf 0x2b7)) (leaf 0x7a0d416825)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0xe2dbe24e)) (leaf 0x1e2304588ad)) (.fork (.fork (leaf 0x1b216424819) (leaf 0x14fe9828c)) (leaf 0x1fe3dc7787f))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x10e615428)) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x15226444809) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c0780b) (leaf 0xd95ab354)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0x1a218428849) (leaf 0x13866927e)) (leaf 0x2023e47b8d9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x131832)) (leaf 0x1b635469853)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x1e23a4588a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x12b826)) (leaf 0x3e85f0bc1762c85503a)) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0x14e8ec)) (leaf 0x790da1ac35061092))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x11de34270)) (leaf 0x1e23a4648a9)) (.fork (leaf 0x1b22844c895) (leaf 0xc1d7c23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(pinD h 9 1 (by decide))⟩,(up h 80 [78, 76, 72] (by decide))⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(prev h 20 5 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩,⟨⟨(up h 59 [63, 43, 27] (by decide)),(start h 3 (by decide))⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(inc h 14 4 (by decide))⟩,(up h 88 [86, 96, 120] (by decide))⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(inc h 45 5 (by decide))⟩,(up h 127 [123, 119, 63] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 26 7 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 37] (by decide)),(prev h 11 6 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 40 [36, 48, 104] (by decide)),(inc h 38 7 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(pinD h 53 1 (by decide))⟩,(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(inc h 31 3 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 76 [74, 80, 108] (by decide)),(inc h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0xd4da2342)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0x1961342580b) (leaf 0x13165b27a)) (leaf 0x400788ee1d83a068070))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x12f82e)) (leaf 0x1da3344684d)) (.fork (leaf 0x1fa1f43d875) (leaf 0x1021fc3085f)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1298a2)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x14a8e4)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x11562326a)) (leaf 0x1ee3bc738e3)) (.fork (leaf 0x1a626c49883) (leaf 0xbc571238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x12681c)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xb215c29817) (leaf 0x1438d6)) (leaf 0x1fa3ec758bb))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x109e0c416)) (leaf 0x1f236464899)) (.fork (leaf 0x3105209411822042804) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0xf45e1258)) (leaf 0x400608bc1702c050040)) (.fork (.fork (leaf 0xd219424829) (leaf 0x17e6f52a6)) (leaf 0x15e23c1780f))) (.fork (.fork (.fork (leaf 0x1822042083f) (leaf 0x125643274)) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(prev h 10 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 36 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(cycle h [47, 48, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 49 1 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 28 7 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 125 [126, 117, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(inc h 19 4 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [7, 23, 71, 87] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 33 4 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0xd2d9e244)) (leaf 0x1c629451883)) (.fork (.fork (leaf 0xd214424809) (leaf 0x12de544a6)) (leaf 0x2023c4778d1))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0xfb5ef25c)) (leaf 0x1d63346584b)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x19231c24847)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0xe5dc4386)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x1546a1540)) (leaf 0x2023fc7c8c1))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x1358ba)) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x15a27446885) (leaf 0xb9d6c2d6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xdbdb024a)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xb215429845) (leaf 0x13ee764ea)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x107607262)) (leaf 0x1be3646b8d3)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x1e23b4688cd)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xf15db3b4)) (leaf 0x1822fc5b83f)) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x173ee02a0)) (leaf 0x9a11406805))) (.fork (.fork (.fork (leaf 0xfe1041f81f) (leaf 0x12163b272)) (leaf 0x1f63ac718cb)) (.fork (leaf 0x1b226444819) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(inc h 9 7 (by decide))⟩,(up h 81 [82, 65, 113] (by decide))⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(prev h 35 7 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(prev h 15 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 46 7 (by decide))⟩,(up h 128 [127, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(prev h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(inc h 12 4 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 40 6 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(prev h 18 5 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 55 7 (by decide))⟩,(cycle h [2, 6, 34, 38] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 15, 63] (by decide)),(inc h 32 3 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 76 [68, 108, 12] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0xd75a7248)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xbe13c2580f) (leaf 0x1346614c0)) (leaf 0x1fe3e47b877))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x130830)) (leaf 0x1de3446788f)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x13a25446885)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x12a8a4)) (leaf 0x1f22e454899)) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x14c8e8)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x13783e)) (leaf 0x1f23c4748e5)) (.fork (leaf 0x16e2644b893) (leaf 0xbed7623a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xe05b924c)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x149e8c288)) (leaf 0x1fa3ec7687d))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x10c611420)) (leaf 0x1ba36c6689d)) (.fork (leaf 0x15224444885) (leaf 0xb3d60234)))) (.fork (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x12d82a)) (leaf 0x19a32462845)) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x15787e)) (leaf 0x16e25c1b817))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0x128e4a492)) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(inc h 11 2 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 39 [37, 47, 7] (by decide)),(prev h 37 6 (by decide))⟩,(up h 123 [124, 127, 59] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 51 1 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 4 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(inc h 13 6 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(inc h 43 7 (by decide))⟩,(up h 126 [125, 118, 62] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(prev h 26 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 68 [66, 72, 84] (by decide)),(inc h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [11, 27, 75, 91] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 34 4 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0xd1d9c244)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0x12ce524a2)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x12e8ac)) (leaf 0x1d633c668cb)) (.fork (.fork (leaf 0xfe1f43d85b) (leaf 0x2bf)) (leaf 0xfa1b41e82d)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x128820)) (leaf 0x1e22c454831)) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x1478de)) (leaf 0x2023fc7e8f9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x110e1a268)) (leaf 0x1d639c71863)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x12589a)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x13ae6e280)) (leaf 0x1f23d4748d9))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x105603404)) (leaf 0x1ba3646a8d3)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x1f23dc5c8b7)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0xf05d93b0)) (leaf 0x1822fc5d8af)) (.fork (.fork (leaf 0xc217c2c851) (leaf 0x14f8ee)) (leaf 0x10a20c02803))) (.fork (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x11f63746c)) (leaf 0x1da3ac718cb)) (.fork (leaf 0x1b22844c889) (leaf 0xc3d8023c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(inc h 9 5 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(prev h 35 5 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨⟨(up h 61 [62, 63, 45] (by decide)),(start h 7 (by decide))⟩,(cycle h [22, 30, 54, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 88 [84, 120, 24] (by decide))⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 128 [127, 126, 124] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 27 5 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 39 5 (by decide))⟩,(up h 124 [122, 116, 108] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 24 3 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(prev h 18 3 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(pinD h 54 1 (by decide))⟩,(cycle h [1, 2, 65, 66] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 31 6 (by decide))⟩,(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0xd5da4346)) (leaf 0x15a2a452825)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13365f27c)) (leaf 0x1fa3e47a875))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xfedf625e)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021f43a85d) (leaf 0x1021fc3e87b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xea5cd252)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x14b8e6)) (leaf 0x60040))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x11762726c)) (leaf 0x1f23c4748e7)) (.fork (leaf 0x13a2644a885) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0xdedb636a)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xae14c23817) (leaf 0x144858)) (leaf 0x1fe3ec5d87b))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0x10ae0e41a)) (leaf 0x1ba36c698cb)) (.fork (leaf 0x2904a08c11021441004) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xf55e3258)) (leaf 0x400608be1782e0580a0)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x1558fa)) (leaf 0x1a624c29813))) (.fork (.fork (.fork (leaf 0x300400410780e018020) (leaf 0x13b846)) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x1422744d895) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(prev h 10 6 (by decide))⟩,(up h 82 [84, 86, 18] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 37 4 (by decide))⟩,(up h 122 [124, 126, 58] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(inc h 22 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(inc h 16 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 50 1 (by decide))⟩,(filled h 31 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(prev h 13 3 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(pinD h 43 0 (by decide))⟩,(up h 125 [127, 93, 61] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(prev h 25 7 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 19 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [9, 41, 73, 105] (by decide))⟩⟩,⟨⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0xd3da0246)) (leaf 0x1c62cc558a3)) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x13065927a)) (leaf 0x400788ee1d034058070))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0xfc5f125c)) (leaf 0x1da3346584d)) (.fork (leaf 0x1021f43d86d) (leaf 0xfa1b42e84d)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xe75c738c)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x157ea8290)) (leaf 0x2023e4788c1))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x11462126a)) (leaf 0x1ea394718a5)) (.fork (leaf 0x19a2b44e88d) (leaf 0xbad6e238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0xdcdb224a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xea15429845) (leaf 0x141e7c284)) (leaf 0x4007c8f61e83a06c0b8))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x108e0a412)) (leaf 0x1f23646b899)) (.fork (leaf 0x1021fc30841) (leaf 0x2023fc7c8f7)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0x12c828)) (leaf 0x1fe2fc5b83f)) (.fork (.fork (leaf 0xea1b432863) (leaf 0x1528f4)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0x12363f272)) (leaf 0x1e23b4758cd)) (.fork (leaf 0x1762744d893) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(inc h 10 2 (by decide))⟩,(up h 81 [85, 89, 113] (by decide))⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(inc h 36 5 (by decide))⟩,(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 21 6 (by decide))⟩,(up h 102 [101, 118, 38] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 47 7 (by decide))⟩,(up h 128 [124, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 28 5 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(inc h 12 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 41 5 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩,⟨(up h 64 [63, 48, 32] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(pinD h 57 1 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 32 7 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xd85a9350)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1a214426849) (leaf 0x13f8ce)) (leaf 0x3ec3f87b8f21cc3585b076))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0x1025fd260)) (leaf 0x1e234466891)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x1822e450899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xed5d3254)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0xc217c2b81f) (leaf 0x14d8ea)) (leaf 0x7f07e))) (.fork (.fork (.fork (leaf 0xfa1041e835) (leaf 0x11b62f26e)) (leaf 0x1f23a4728a9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x12781e)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xb215424819) (leaf 0x14ce9228a)) (leaf 0x1fe3ec7b8ef))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x10d613424)) (leaf 0x1fa3746689d)) (.fork (leaf 0x15222442809) (leaf 0xb55632c4)))) (.fork (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0xf75e73cc)) (leaf 0x1aa33462885)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x158900)) (leaf 0x1422741081d))) (.fork (.fork (.fork (leaf 0x9a12422805) (leaf 0x129e4c496)) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 11 4 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 38 1 (by decide))⟩,(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(inc h 23 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 17 4 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 47 [48, 43, 15] (by decide)),(pinD h 52 1 (by decide))⟩,(filled h 62 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 62] (by decide)),(inc h 30 5 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 44 [42, 36, 12] (by decide)),(inc h 44 6 (by decide))⟩,(up h 127 [125, 123, 119] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 26 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(prev h 20 3 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 63 1 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 34 6 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0xd0d9a244)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x12c6514a0)) (leaf 0x3dc3f8778ea1cc3385706e))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0xf8dea3d2)) (leaf 0x3a06c0d019231844048)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x2bb)) (leaf 0x7a0ec1682b)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0xe3dc024e)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0xf61742d853) (leaf 0x150e9a28c)) (leaf 0x4007f8fa1ec3785f07e))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x10fe18268)) (leaf 0x1d639471863)) (.fork (leaf 0x13623c4688b) (leaf 0xb7567236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0xd9dac356)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x1408d0)) (leaf 0x2023e47a8d9))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x104e02262)) (leaf 0x1b635c69853)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x1e23b4588ad)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xefdd8256)) (leaf 0x3e85f0bc1762c85509a)) (.fork (.fork (leaf 0xc217c2e851) (leaf 0x16ced229c)) (leaf 0x790ea1cc390610a2))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11ee36270)) (leaf 0x1de3b4758e3)) (.fork (leaf 0x13225444819) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(inc h 9 3 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(prev h 35 4 (by decide))⟩,(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(prev h 20 6 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(start h 5 (by decide))⟩,(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(inc h 14 6 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 45 7 (by decide))⟩,(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(inc h 27 3 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(prev h 11 7 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 124 [122, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(inc h 24 2 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(cycle h [86, 88, 118, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 18 2 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 53 7 (by decide))⟩,(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 31 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0xd55a3344)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x13e84c)) (leaf 0x1fa3e47a8e5))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xfddf425e)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x1fa1f43d83d) (leaf 0x1ce38c33863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0xe95cb252)) (leaf 0x1722dc54899)) (.fork (.fork (leaf 0x1ba1f43085d) (leaf 0x15eeb6294)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1368bc)) (leaf 0x1ee39c718a7)) (.fork (leaf 0x13a2644a893) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xde5b524c)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0xee17c2b853) (leaf 0x145e84286)) (leaf 0x1fe3ec758bb))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x10a60d418)) (leaf 0x1f23644c859)) (.fork (leaf 0x3105209411021441004) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0xf4de2258)) (leaf 0x400608be1782e050040)) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0x181efc2a8)) (leaf 0x3205c0a813))) (.fork (.fork (.fork (leaf 0x18210418821) (leaf 0x126645274)) (leaf 0x1e23b4728ad)) (.fork (leaf 0x1b62744d81b) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(prev h 10 5 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 37 0 (by decide))⟩,(up h 122 [124, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 22 2 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [61, 30, 126] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(inc h 16 3 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩,⟨⟨(up h 46 [48, 62, 110] (by decide)),(inc h 49 7 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(inc h 13 2 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(inc h 42 6 (by decide))⟩,(up h 125 [127, 117, 93] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 19 5 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [9, 10, 11, 12] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 16, 96] (by decide)),(inc h 33 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x123816)) (leaf 0x1c62cc538a3)) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0x13d8ca)) (leaf 0x2023c4768b1))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0xfbdf025c)) (leaf 0x1a2334658c5)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x19a32c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xe6dc6250)) (leaf 0x1ee2fc5b8a7)) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0x156ea6290)) (leaf 0x2023f47c8c1))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x113e2026a)) (leaf 0x1da394718a5)) (.fork (leaf 0x13a2344280d) (leaf 0x11c808))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0xdc5b124a)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xea1742a853) (leaf 0x142854)) (leaf 0x4007c8f61e83a05c078))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x108609264)) (leaf 0x1f23646b8c9)) (.fork (leaf 0x1021fc3e861) (leaf 0x2023f4788ed)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xf1ddc3b6)) (leaf 0x1fe2fc5d8b7)) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x1776e72a2)) (leaf 0x11e21c07807))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x12263d272)) (leaf 0x1d638c658ab)) (.fork (leaf 0x17627c4e89b) (leaf 0xc6585308))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 81 [83, 89, 113] (by decide))⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(inc h 21 5 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(inc h 15 5 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 47 5 (by decide))⟩,(up h 128 [126, 124, 96] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 28 4 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(pinD h 3 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(inc h 12 5 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(pinD h 41 0 (by decide))⟩,(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 25 2 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩,⟨(up h 64 [63, 62, 48] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(prev h 18 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(inc h 56 7 (by decide))⟩,(cycle h [3, 7, 67, 71] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 32 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0xd7da834e)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xc214427849) (leaf 0x134e624c2)) (leaf 0x1f23dc6b8b7))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1015fb260)) (leaf 0x1e2344678cd)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0xecdd2254)) (leaf 0x1f62ec5589b)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x165ec4298)) (leaf 0xf3))) (.fork (.fork (.fork (leaf 0x820f41a82d) (leaf 0x11a62d26e)) (leaf 0x1e23a4728a9)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xbfd7823a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0xe0dba24c)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1458da)) (leaf 0x1fa3d46e87d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x10ce12422)) (leaf 0x1ba3546689d)) (.fork (leaf 0x19226444885) (leaf 0xb45612c0)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0xf6de625a)) (leaf 0x19231442845)) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x18c7112ae)) (leaf 0x14226410819))) (.fork (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0x12964b494)) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(prev h 11 3 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 37 7 (by decide))⟩,(up h 123 [124, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(inc h 23 2 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(inc h 17 3 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(inc h 51 7 (by decide))⟩,(forced h 56 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(inc h 13 7 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(pinD h 44 1 (by decide))⟩,(up h 126 [122, 110, 62] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 26 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(inc h 20 2 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [12, 16, 76, 80] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(prev h 34 5 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0xd259d244)) (leaf 0x1c62ac528a3)) (.fork (.fork (leaf 0xa212423809) (leaf 0x12d6534a4)) (leaf 0x2023c4778ed))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0xfadee25c)) (leaf 0x1b63346584b)) (.fork (leaf 0x1f61fc3e87b) (leaf 0xfa1d41e835)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0xe55c3250)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0x153ea028e)) (leaf 0x2023fc7e8c1))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x111e1c268)) (leaf 0x1d638c51863)) (.fork (leaf 0x19a24446885) (leaf 0xb8d6a2d2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0xdb5af24a)) (leaf 0x15229c44829)) (.fork (.fork (leaf 0x1a616c29813) (leaf 0x13be704de)) (leaf 0x4007c8f41d03605c078))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x106605262)) (leaf 0x1ea3746a8d3)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x1e23a4688c9)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0xf0dda3b2)) (leaf 0x1822fc5d83f)) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x1706d95b0)) (leaf 0x9211404805))) (.fork (.fork (.fork (leaf 0xfe1041f837) (leaf 0x11fe3846e)) (leaf 0x1f63bc758e3)) (.fork (leaf 0x1722844c819) (leaf 0xc458123c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(inc h 9 6 (by decide))⟩,(up h 81 [82, 85, 113] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 35 6 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(inc h 15 2 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 46 6 (by decide))⟩,(up h 128 [127, 126, 96] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 27 7 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 70 [72, 66, 102] (by decide)),(prev h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(inc h 12 3 (by decide))⟩,(up h 84 [83, 68, 20] (by decide))⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(prev h 39 7 (by decide))⟩,(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(inc h 24 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(prev h 18 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 54 7 (by decide))⟩,(cycle h [2, 4, 34, 36] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 63] (by decide)),(prev h 31 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 76 [80, 92, 12] (by decide)),(inc h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0xd65a5348)) (leaf 0x1ca2b452885)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x133e604be)) (leaf 0x1fe3e47b8d7))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0xffdf825e)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0xfa1d43683d) (leaf 0x15229444885)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0xeb5cf252)) (leaf 0x1f23045c8a9)) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0x1626bd296)) (leaf 0xc3))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x11862926c)) (leaf 0x1f23a4738c9)) (.fork (leaf 0x1aa2744a885) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xdfdb824c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x148e8a288)) (leaf 0x1fa3ec7a8ed))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x1338b6)) (leaf 0x1be36c698cb)) (.fork (leaf 0x14e23c44887) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0xf5de4258)) (leaf 0x1ca334648c5)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1568fc)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0x128649276)) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1ba2844e89b) (leaf 0xcbd90240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(prev h 10 7 (by decide))⟩,(up h 82 [86, 66, 114] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(prev h 37 5 (by decide))⟩,(up h 123 [124, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(inc h 22 6 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 62 [58, 54, 30] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(inc h 16 7 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 50 7 (by decide))⟩,(forced h 32 1 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(inc h 13 5 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 43 5 (by decide))⟩,(up h 126 [125, 122, 118] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(inc h 19 7 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(inc h 34 3 (by decide))⟩,(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0xd45a1340)) (leaf 0x1c62cc51883)) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x130e5a27a)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xfcdf225c)) (leaf 0x1a23344684d)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x1ae34c2b853)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0xe7dc838e)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xfa1842e855) (leaf 0x15b6af55c)) (leaf 0x2023e460881))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x114e2226a)) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0x1a22844888f) (leaf 0xbbd70238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0xdd5b324a)) (leaf 0x3a05c0b015229852088)) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x142e7e284)) (leaf 0x1fe3f47d8db))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x10960b414)) (leaf 0x1b235464899)) (.fork (leaf 0x14621441803) (leaf 0x119882)))) (.fork (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0xf3de0258)) (leaf 0x1822c450841)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x153876)) (leaf 0x12223c0880f))) (.fork (.fork (.fork (leaf 0x820fc18821) (leaf 0x13a8c4)) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x1762744d88b) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(prev h 10 3 (by decide))⟩,(up h 81 [89, 65, 113] (by decide))⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 36 6 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 21 7 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(prev h 15 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 48 7 (by decide))⟩,(up h 128 [124, 96, 64] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 28 6 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 72 [71, 80, 104] (by decide)),(inc h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(inc h 12 7 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 116] (by decide))⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(inc h 41 7 (by decide))⟩,(up h 125 [126, 127, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(inc h 19 3 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 58 0 (by decide))⟩,(cycle h [7, 8, 71, 72] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 16] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0xd8daa352)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13766727e)) (leaf 0x1f23dc7a8e9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x1035ff260)) (leaf 0x1e234464851)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x1622b4548a5)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0xee5d5254)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0x1696cb29a)) (leaf 0x670ae13c24045086))) (.fork (.fork (.fork (leaf 0xfa1041e81d) (leaf 0x11c63126e)) (leaf 0x1f23c4748a9)) (.fork (leaf 0x1b22644b889) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0xe1dbc24e)) (leaf 0x1de2bc5388f)) (.fork (.fork (leaf 0x1b21842c849) (leaf 0x14685c)) (leaf 0x1fe3dc778df))) (.fork (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x10de14426)) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1922a448889) (leaf 0xb65652c8)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0xf7de83ce)) (leaf 0x19a31442845)) (.fork (.fork (leaf 0xfe1dc33857) (leaf 0x2b3)) (leaf 0x1c628c31823))) (.fork (.fork (.fork (leaf 0xaa12422805) (leaf 0x12a64d498)) (leaf 0x1fe3c4778cf)) (.fork (leaf 0x14227c4e899) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(prev h 11 5 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(inc h 38 5 (by decide))⟩,(up h 124 [123, 122, 116] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [100, 120, 40] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(inc h 17 6 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 52 7 (by decide))⟩,(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 14, 62] (by decide)),(inc h 30 7 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(inc h 14 2 (by decide))⟩,(up h 87 [83, 71, 119] (by decide))⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 127 [123, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 11] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(prev h 1 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 20 4 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩,⟨⟨(up h 59 [63, 51, 43] (by decide)),(start h 1 (by decide))⟩,(cycle h [17, 49, 81, 113] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 42, 2] (by decide)),(prev h 34 7 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0xd0599244)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x18e13c24847) (leaf 0x12c651278)) (leaf 0x1e23bc6786f))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0xf8dea25a)) (leaf 0x3a06c0d019231044048)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x2b9)) (leaf 0x15229c14827)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0xe35bf24e)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xbe1742d853) (leaf 0x15069928c)) (leaf 0x4007f8fa1dc3785f07e))) (.fork (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x134838)) (leaf 0x1ce39471863)) (.fork (leaf 0x1922a444809) (leaf 0x11b886))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xd9dac248)) (leaf 0x15229c43827)) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x140850)) (leaf 0x1f23dc6c8b9))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1318b2)) (leaf 0x1aa34c49853)) (.fork (leaf 0xfe1ec3783f) (leaf 0x1f23a45c8a9)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x12b8a6)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (.fork (leaf 0xc217c2e859) (leaf 0x16c6d129c)) (leaf 0x3906a0cc19021022))) (.fork (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x11e635270)) (leaf 0x1f23a4648a9)) (.fork (leaf 0x1b22644a889) (leaf 0xc257d23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(inc h 9 2 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 35 4 (by decide))⟩,(up h 119 [120, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(inc h 20 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(start h 4 (by decide))⟩,(cycle h [19, 20, 83, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(inc h 14 5 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 45 6 (by decide))⟩,(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 11] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 2 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 11 7 (by decide))⟩,(up h 83 [84, 67, 19] (by decide))⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 124 [123, 108, 92] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(cycle h [84, 92, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 53 6 (by decide))⟩,(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 31 4 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 5 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0xd55a3246)) (leaf 0x15229451885)) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x13165b4b4)) (leaf 0x400788ee1d83a0680b0))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x12f8ae)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x1fa1f43d85d) (leaf 0x1ca38c32863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0xe8dca252)) (leaf 0x1f23045c8b7)) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0x15e6b5294)) (leaf 0x5a034))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x115623444)) (leaf 0x1de39c718a7)) (.fork (leaf 0x1a62cc49883) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x12689c)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xbe15c29847) (leaf 0x145683286)) (leaf 0x1fa3ec6d8bb))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x10a60d264)) (leaf 0x1f236464859)) (.fork (leaf 0x3105209411821441004) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xf45e13c0)) (leaf 0x400608be1782c050040)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x154878)) (leaf 0x19e23c2780f))) (.fork (.fork (.fork (leaf 0x1821041e831) (leaf 0x125e44274)) (leaf 0x1e23b4728cd)) (.fork (leaf 0x1762744d81b) (leaf 0xc958b240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(inc h 10 5 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 36 7 (by decide))⟩,(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 22 1 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [61, 46, 126] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(inc h 16 2 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(inc h 49 6 (by decide))⟩,(filled h 25 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 28 7 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 42 5 (by decide))⟩,(up h 125 [126, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(prev h 19 4 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [7, 39, 71, 103] (by decide))⟩⟩,⟨⟨⟨(up h 32 [30, 24, 96] (by decide)),(inc h 33 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 7 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0xd2d9e33a)) (leaf 0x1c62ac538a3)) (.fork (.fork (leaf 0x19214424809) (leaf 0x13d84a)) (leaf 0x1e23b4748b1))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0xfb5ef3dc)) (leaf 0x19a32c4584b)) (.fork (leaf 0x1f61f43d83b) (leaf 0xc216428849)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0xe65c5250)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x1488e0)) (leaf 0x2023f47c8f1))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11361f26a)) (leaf 0x1da394718c5)) (.fork (leaf 0x19a27446885) (leaf 0xba56d2d8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xdbdb035e)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xb215429815) (leaf 0x13f6774ec)) (leaf 0x4007c8f61e83605c078))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x1328b4)) (leaf 0x1ee3646b8d3)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x2023e4788e9)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0xf1ddc256)) (leaf 0x1fe3045f8af)) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x151872)) (leaf 0x6a0940a805))) (.fork (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x121e3c272)) (leaf 0x1f63ac718ab)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0xc5d84306))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(prev h 9 7 (by decide))⟩,(up h 81 [83, 85, 113] (by decide))⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 120 [118, 116, 88] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(inc h 15 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 128 [126, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 28 3 (by decide))⟩,(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(prev h 12 4 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 40 7 (by decide))⟩,(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(inc h 18 6 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(pinD h 56 0 (by decide))⟩,(cycle h [2, 10, 18, 26] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 32 4 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 6 2 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0xd7da8248)) (leaf 0x15229c51887)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x134e6227c)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x1308b0)) (leaf 0x1de33c6588f)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x19a31446885)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xec5d1254)) (leaf 0x1762cc5589b)) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0x1656c3298)) (leaf 0x73))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x1378be)) (leaf 0x1e23a4728c9)) (.fork (leaf 0x16e27c4c897) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0xe05b9370)) (leaf 0x1da2b45282d)) (.fork (.fork (leaf 0xb215c24819) (leaf 0x14585a)) (leaf 0x1fa3d47687d))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x10ce12266)) (leaf 0x1fa3746d89d)) (.fork (leaf 0x15226444885) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x12d8aa)) (leaf 0x1ca32462885)) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x1578fe)) (leaf 0xc216410819))) (.fork (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x12964b276)) (leaf 0x1da394668ad)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xccd92242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(inc h 11 3 (by decide))⟩,(up h 83 [84, 81, 67] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 37 7 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 17 2 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 51 6 (by decide))⟩,(forced h 56 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(prev h 13 6 (by decide))⟩,(up h 86 [82, 118, 22] (by decide))⟩,⟨⟨(up h 44 [43, 36, 12] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 126 [122, 118, 62] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 26 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [12, 16, 44, 48] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(inc h 34 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 8 2 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0xd1d9c336)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xa212423845) (leaf 0x12d653278)) (leaf 0x1e23bc768e9))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0xfa5ed25c)) (leaf 0x19e3346584b)) (.fork (.fork (leaf 0xfe1f43d83b) (leaf 0x63e)) (leaf 0x7a0ec1a833)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1288a0)) (leaf 0x1e230458831)) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x15369f28e)) (leaf 0x2023fc7e8f1))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x11161b268)) (leaf 0x1ce38c51863)) (.fork (leaf 0x19a2744688b) (leaf 0xb85692d0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0xdadae24a)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x13b66f280)) (leaf 0x1f23d46c8b9))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x105e04262)) (leaf 0x1ea3646a8d3)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x1a2334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0xf0dda256)) (leaf 0x1fe3045f8bb)) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x1706d929e)) (leaf 0x3205404805))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x11fe38270)) (leaf 0x1da3ac718ab)) (.fork (leaf 0x14226444819) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(prev h 9 5 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(inc h 35 6 (by decide))⟩,(up h 120 [119, 118, 116] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(inc h 21 2 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩,⟨⟨(up h 61 [62, 63, 29] (by decide)),(finish h)⟩,(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 88 [96, 120, 24] (by decide))⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 46 5 (by decide))⟩,(up h 128 [127, 126, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 27 6 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(inc h 12 2 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 39 6 (by decide))⟩,(up h 124 [122, 108, 92] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(inc h 24 4 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(inc h 18 4 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 54 7 (by decide))⟩,(cycle h [2, 4, 10, 12] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(inc h 31 7 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0xd65a5246)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x133e6027c)) (leaf 0x1fe3e47b8e7))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0xff5f725e)) (leaf 0x370680cd1943104604c)) (.fork (leaf 0xfa1d43685d) (leaf 0x1fa3ec3e87b)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0xeadce252)) (leaf 0x1822e454899)) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x161ebc296)) (leaf 0x43))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x117e2826c)) (leaf 0x1e23a4738a9)) (.fork (leaf 0x1aa2744c895) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xdf5b724c)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xee15c29817) (leaf 0x1448d8)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0x133836)) (leaf 0x1ba36c6989b)) (.fork (leaf 0x12e23c44887) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0xf55e33c4)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x1857032aa)) (leaf 0x1322540c815))) (.fork (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x13b8c6)) (leaf 0x1fa3c47686d)) (.fork (leaf 0x1422744d88d) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(inc h 10 7 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(inc h 37 5 (by decide))⟩,(up h 123 [124, 127, 115] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(cycle h [61, 62, 125, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(inc h 16 6 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 50 6 (by decide))⟩,(forced h 32 0 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 13 4 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(prev h 19 6 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [10, 12, 74, 76] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0xd45a1246)) (leaf 0x1c62ac51883)) (.fork (.fork (leaf 0xb61342580b) (leaf 0x1306594b0)) (leaf 0x400788ee1d834058070))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0xfc5f13e0)) (leaf 0x1da3446684d)) (.fork (leaf 0x1fa2043e87b) (leaf 0x1aa34c2a853)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xe7dc8250)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x15aeae55a)) (leaf 0x2023e478881))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x114621440)) (leaf 0x1ca38c628a5)) (.fork (leaf 0x14224447889) (leaf 0xbb56f238))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0xdcdb2362)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xea15429815) (leaf 0x14267d284)) (leaf 0x1fe3f47d8eb))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x10960b264)) (leaf 0x1f23646a8c9)) (.fork (leaf 0x1021f430841) (leaf 0x119802)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xf35df258)) (leaf 0x1822fc50841)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x17aeee2a4)) (leaf 0x11e22c0780b))) (.fork (.fork (.fork (leaf 0x10613f) (leaf 0x13a844)) (leaf 0x1e23b4758ad)) (.fork (leaf 0x13a26c4981b) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(inc h 10 3 (by decide))⟩,(up h 81 [85, 65, 113] (by decide))⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(prev h 36 5 (by decide))⟩,(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(prev h 21 6 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 15 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 48 6 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 28 5 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 3 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(prev h 12 6 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(inc h 41 6 (by decide))⟩,(up h 125 [126, 127, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 64 [62, 48, 32] (by decide)),(pinD h 0 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(inc h 19 2 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 57 7 (by decide))⟩,(cycle h [5, 7, 69, 71] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 2 (by decide)),(pinD h 33 0 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0xd8daa248)) (leaf 0x15e2a453827)) (.fork (.fork (leaf 0xc214426811) (leaf 0x136e6627e)) (leaf 0x1141f7))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x102dfe260)) (leaf 0x1e234466851)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x1f23645c899)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xeddd4254)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x1be1842f857) (leaf 0x168eca29a)) (leaf 0x2702e03c04005006))) (.fork (.fork (.fork (leaf 0xfa1041e82d) (leaf 0x11be3026e)) (leaf 0x1f23c4748c9)) (.fork (leaf 0x1422644b819) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x12789e)) (leaf 0x17e2bc5388f)) (.fork (.fork (leaf 0xc216424819) (leaf 0x14d69328a)) (leaf 0x1fe3ec778df))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x10de14266)) (leaf 0x1fa3746685d)) (.fork (leaf 0x15226448889) (leaf 0xb5d642c6)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0xf7de825a)) (leaf 0x1ca33462885)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x18ff182b0)) (leaf 0x10218420821))) (.fork (.fork (.fork (leaf 0x18a13424845) (leaf 0x12a64d276)) (leaf 0x1e23bc7386f)) (.fork (leaf 0x17e27c4d88f) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(inc h 11 5 (by decide))⟩,(up h 83 [84, 87, 19] (by decide))⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 38 4 (by decide))⟩,(bitC h 58 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(inc h 23 5 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 17 5 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(inc h 52 6 (by decide))⟩,(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 30 6 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 87 [83, 95, 71] (by decide))⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 44 7 (by decide))⟩,(up h 127 [125, 119, 111] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 26 6 (by decide))⟩,(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 20 4 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 63 7 (by decide))⟩,(cycle h [16, 32, 48, 64] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 34 7 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0xd159b244)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x18e12423807) (leaf 0x12ce52278)) (leaf 0x1131ef))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0xf95eb3d4)) (leaf 0x3a06c0d019231862048)) (.fork (.fork (leaf 0x106a0b) (leaf 0x2bd)) (leaf 0x820f41882d)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xe45c124e)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0xba16c2981b) (leaf 0x14785e)) (leaf 0x4007f8fa1ec3b85f07e))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x110619268)) (leaf 0x1ca38c51863)) (.fork (leaf 0x19623c4688b) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x12581a)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0x1a615429813) (leaf 0x13a66d280)) (leaf 0x2023e47a8b9))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x105603262)) (leaf 0x1b634c49853)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x17e2ec5b8b3)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xf05d9256)) (leaf 0x1822fc5d8b7)) (.fork (.fork (leaf 0xc217c2e821) (leaf 0x14f86e)) (leaf 0x2a04c02803))) (.fork (.fork (.fork (leaf 0xfe1041f83b) (leaf 0x11f637270)) (leaf 0x1f63b4758e3)) (.fork (leaf 0x1b22644a819) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(inc h 9 4 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(inc h 35 5 (by decide))⟩,(bitC h 54 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(prev h 20 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(start h 6 (by decide))⟩,(cycle h [22, 24, 30, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 14 7 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(pinD h 46 0 (by decide))⟩,(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 27 4 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 69 [70, 71, 101] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(inc h 39 4 (by decide))⟩,(up h 124 [122, 128, 92] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(inc h 18 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(pinD h 54 0 (by decide))⟩,(cycle h [1, 2, 9, 10] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 31 6 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0xd5da4246)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x13e8cc)) (leaf 0x1fa3e47a8d5))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xfe5f525e)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x1021f43a86d) (leaf 0x1d638c35863)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0xe9dcc252)) (leaf 0x1f22e45b8a9)) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x14b866)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x116e2626c)) (leaf 0x1ce38c638a7)) (.fork (leaf 0x13a25449885) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xdedb624c)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xbe15c29817) (leaf 0x146685286)) (leaf 0x1fe3ec6d8bb))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x10ae0e264)) (leaf 0x1be3746d8d3)) (.fork (leaf 0x3104a08c11021441004) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0xf4de23c2)) (leaf 0x400608be1782e058040)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x15587a)) (leaf 0x3a06c0a813))) (.fork (.fork (.fork (leaf 0x18220420831) (leaf 0x126e46274)) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x1b62ec4d81b) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(inc h 10 6 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 122 [124, 126, 106] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(inc h 22 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(inc h 16 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 50 0 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 29 3 (by decide))⟩,(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 13 3 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(inc h 42 7 (by decide))⟩,(up h 125 [127, 109, 93] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(inc h 25 7 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(prev h 19 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [9, 10, 13, 14] (by decide))⟩⟩,⟨⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 33 7 (by decide))⟩,(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x123896)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12fe5827a)) (leaf 0x400788ec1d034058070))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0xfbdf03de)) (leaf 0x19a32c6288d)) (.fork (leaf 0x1021f43d875) (leaf 0xc21742884d)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0xe75c7250)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x1576a7290)) (leaf 0x2023f4788c1))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0x113e2043e)) (leaf 0x1ea394718c5)) (.fork (leaf 0x19a2b446885) (leaf 0x11c888))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c40880f) (leaf 0xdc5b1360)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xba15429815) (leaf 0x1428d4)) (leaf 0x4007c8f61e83a06c078))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x108e0a264)) (leaf 0x1b235c64899)) (.fork (leaf 0x1021fc3e841) (leaf 0x2023fc788ef)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0xf25dd3b8)) (leaf 0x1fe2fc5d83f)) (.fork (.fork (leaf 0xea1a432863) (leaf 0x152874)) (leaf 0xb21240c809))) (.fork (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x122e3e272)) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x1b627c4e89b) (leaf 0xc6d8630a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 36 4 (by decide))⟩,(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(prev h 21 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(inc h 15 6 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 47 6 (by decide))⟩,(up h 128 [126, 120, 96] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 28 4 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 3 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 24, 40] (by decide)),(prev h 12 5 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(pinD h 41 1 (by decide))⟩,(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 18 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(pinD h 57 0 (by decide))⟩,(cycle h [4, 12, 36, 44] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 32 6 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0xd85a9248)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xc214426849) (leaf 0x13f84e)) (leaf 0x1f23dc5b877))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x101dfc260)) (leaf 0x1e2344668c9)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x1422744c895)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xecdd23a2)) (leaf 0x1762ac4d83b)) (.fork (.fork (leaf 0xfe1842f857) (leaf 0x14d86a)) (leaf 0x7c078))) (.fork (.fork (.fork (leaf 0x820f41a81d) (leaf 0x11ae2e26e)) (leaf 0x1f23a4728c9)) (.fork (leaf 0x16e25c49817) (leaf 0xc057923a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0xe0dba372)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xc21642a819) (leaf 0x14c69128a)) (leaf 0x4007e8fa1e83b06e0bc))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x10d613266)) (leaf 0x1fa3746a89d)) (.fork (leaf 0x1922a444885) (leaf 0xb4d622c2)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf75e725a)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x158880)) (leaf 0x13a26c0e81b))) (.fork (.fork (.fork (leaf 0xaa13424845) (leaf 0x129e4c276)) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(inc h 11 4 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 123 [124, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 23 3 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(prev h 17 3 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(pinD h 52 0 (by decide))⟩,(filled h 59 (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(prev h 13 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 44 5 (by decide))⟩,(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 26 5 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(inc h 20 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 63 0 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 34 6 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0xd259d338)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0xd214424845) (leaf 0x12de54278)) (leaf 0x1e23bc748d1))) (.fork (.fork (.fork (leaf 0x1521a414825) (leaf 0xfadee3da)) (leaf 0x1d63346588b)) (.fork (leaf 0xfa1ec3583b) (leaf 0xa213424845)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0xe5dc4250)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0xb614c2581b) (leaf 0x1546a128e)) (leaf 0x2023fc7c8f1))) (.fork (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0x13583a)) (leaf 0x1da3a4728e3)) (.fork (leaf 0x19a2744888d) (leaf 0xb956b2d4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0xdb5af35c)) (leaf 0x1d22a452829)) (.fork (.fork (leaf 0xba1642a853) (leaf 0x13e6754e8)) (leaf 0x4007c8f61d03605c078))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0x106e06262)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1f23a46c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0xf15db256)) (leaf 0x1fe3045f8b7)) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x150870)) (leaf 0x11221404805))) (.fork (.fork (.fork (leaf 0x17e1041f837) (leaf 0x139842)) (leaf 0x1de3ac718ab)) (.fork (leaf 0x1b22844c819) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(prev h 9 6 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(up h 36 [34, 40, 52] (by decide)),(inc h 35 7 (by decide))⟩,(up h 120 [119, 116, 104] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 52, 84] (by decide)),(prev h 21 3 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(inc h 15 3 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 46 7 (by decide))⟩,(up h 128 [127, 124, 120] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 21] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 114 [113, 116, 118] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(prev h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(prev h 12 3 (by decide))⟩,(up h 84 [82, 116, 20] (by decide))⟩,⟨⟨(up h 42 [41, 44, 46] (by decide)),(prev h 40 5 (by decide))⟩,(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 24 6 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(inc h 18 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(pinD h 55 0 (by decide))⟩,(cycle h [2, 4, 66, 68] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 95] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x124898)) (leaf 0x15e2a4538a3)) (.fork (.fork (leaf 0xde1442780f) (leaf 0x13466127c)) (leaf 0x1fe3e47b8b7))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x1005f925e)) (leaf 0x1a233c6588f)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x19231444885)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x12a824)) (leaf 0x1f23045c899)) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0x14c868)) (leaf 0x64048))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x118e2a26c)) (leaf 0x1f23a4738a9)) (.fork (leaf 0x13a25442815) (leaf 0xbe57523a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0xdfdb836e)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0xc21642b849) (leaf 0x14968b288)) (leaf 0x1fa3ec7a87d))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x10c611266)) (leaf 0x3e86f0dc1b63284d05a)) (.fork (leaf 0x1922a444887) (leaf 0x11a884)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xf5de43c6)) (leaf 0x19a32462885)) (.fork (.fork (leaf 0x1da1f43684d) (leaf 0x188f0a2ac)) (leaf 0x13225c0c817))) (.fork (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0x128e4a276)) (leaf 0x1e23b45686d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 83 [84, 81, 87] (by decide))⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 37 6 (by decide))⟩,(up h 123 [124, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(inc h 22 7 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(pinD h 51 0 (by decide))⟩,(filled h 35 (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(inc h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(prev h 13 5 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(inc h 43 6 (by decide))⟩,(up h 126 [125, 122, 62] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 26 3 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(pinD h 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 19 7 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩,⟨⟨(up h 54 [62, 38, 118] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [11, 12, 75, 76] (by decide))⟩⟩,⟨⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 34 4 (by decide))⟩,(up h 118 [120, 86, 54] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0xd4da2246)) (leaf 0x2c8550a614828c41022)) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0x130e5a4b2)) (leaf 0x400788ee1d83a058070))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xfcdf23e2)) (leaf 0x1da3346284d)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x1b634c2d853)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x129822)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0x14a864)) (leaf 0x42004))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x114e22442)) (leaf 0x1ee3a4738e3)) (.fork (leaf 0x340580a012223044010) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0xdd5b3364)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x143856)) (leaf 0x1fe3f47d8bb))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x109e0c264)) (leaf 0x1f23646a899)) (.fork (leaf 0x18a29442883) (leaf 0xb0559232)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0xf3de03be)) (leaf 0x20230450841)) (.fork (.fork (leaf 0xd219c24829) (leaf 0x1538f6)) (leaf 0x13e23c0f80f))) (.fork (.fork (.fork (leaf 0x1821041f831) (leaf 0x124e42274)) (leaf 0x1da3ac668ad)) (.fork (leaf 0x1b62744d88b) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(inc h 10 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 65, 17] (by decide))⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(prev h 36 6 (by decide))⟩,(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(prev h 21 7 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(pinD h 49 0 (by decide))⟩,(filled h 1 (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 28 6 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(prev h 12 7 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 125 [126, 127, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(inc h 0 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(prev h 19 3 (by decide))⟩,(up h 96 [80, 128, 32] (by decide))⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(pinD h 58 1 (by decide))⟩,(cycle h [7, 15, 71, 79] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 96] (by decide)),(inc h 33 3 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0xd95ab248)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xc214424811) (leaf 0x137e6827e)) (leaf 0x1f23dc7a8b9))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x103e00260)) (leaf 0x1ae35469853)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x1722dc548a7)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xeedd63aa)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0x14e86c)) (leaf 0x3905a0ac15021012))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x1388c0)) (leaf 0x1f23c474869)) (.fork (leaf 0x1b22644b819) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xe25bd24e)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x1b21842c819) (leaf 0x1468dc)) (leaf 0x1fe3dc778bf))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x10e615266)) (leaf 0x1fe37c6d85f)) (.fork (leaf 0x1922a44c889) (leaf 0xb6d662ca)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0xf85e925a)) (leaf 0x1ae33c648c7)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x2b5)) (leaf 0x620b414825))) (.fork (.fork (.fork (leaf 0x18a12422805) (leaf 0x13c848)) (leaf 0x1fe3c4778af)) (.fork (leaf 0x1822844f89d) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(inc h 11 6 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 40 [36, 48, 8] (by decide)),(inc h 38 6 (by decide))⟩,(up h 124 [123, 122, 92] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 23 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(prev h 17 7 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(pinD h 53 0 (by decide))⟩,(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 14 3 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 127 [123, 119, 95] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(inc h 26 7 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(prev h 1 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(inc h 20 5 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(start h 2 (by decide))⟩,(cycle h [18, 20, 22, 24] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x202a632c7ff1002318e03986a1075e01e434f4c61904a20ec41e8b8f103d312e6258c450fed312e6258b170fcd312e6238c4b0fad311e62f8c470f89317e3de87bf18b3014c3508395009e1a7a62acc5118aa22b2628c89f1852228262acc5518a6313c44d888918ba314441f88271052205440480970ffd31466108c55188e312c58b8c4f188a226c62e889d110a316c438885918a21f143eb8c590fce1fdc4054c5d9116222437a882e98b7222c44488610df2218a62ccc4718962c5c622888b1112216442d8847109220ec4128c510f8a1f5c3f387f7100e1ffc40080b907d21a82628c849108e222c44487bd0f7e02ec1f586a098ab308462a8886984321e4610887a98ab31546278c5310ea21dc430886318a220244148b1310b2315e42386f710912c4e589883e98a3218c43087ff0dda2002629cc4f18a6203a627cc4f188a1fe2627cc4f162e1fa2627cc4b189e1f6262acc4718a9312e6238c4b0f8d311e6238c490f65311e6238c1b18861e743cf87950f2e1e1c3b9876d0d9e1dba62acc551896313c6298c45162e217c589883f10ba212442387c70fb21fa43fc880f1052202440587ff10021fdc3f387d70f8a1ef43df80bd07de1a82589cc53188e31246258c4f162e31145c78b13189a20343ce88270f6621043e388230fb220243f487f898a7314c62287fa98a7314c58b87ea98a7313c62987da989f312c62787ca9897312c62487b49897311c62587a2988f306c623878898371e0460d8782989b31344174c5598aa311458b8c53189e31246258843108a20bc5c78827162620343fd87eb0fb61f2c3da87a1189b1e5436c8796962720bc3ff86eb10012e3e41788150dde205a62acc55189e314c6228b171892311c415882d102a205c5c787b50f961f6c3f587fb101a203c3ff87f90fd21f643e387b316261e243ce80990f292c4e3c08b130f052e3e6258c470f421e8c3cb8789171e1e0a62acc55188a2c5c6298c4f1892312c6238c431022204c3ff87fb0fd61f6c3e487cb0f7a1ed43d087a30f2a1e2c00a876d0ee5313e6248c4f0f6d31263d58c1d0f5931566228c550ff931163f78c270fe1315658b8c550fd92c5e3ef8c1f0fc131566298c550fb9314e6298c4f0f9a1f3c3de87b70f562c5c3d64c5598aa314c3e84c5598aa31143dd4c5598aa31243d44c5598aa31343c94c5598aa31443bf4c5596122c1c3b54c53988a313c3dc4c45989231143d34c49989a31243c84c4d98a231343be4c51960e2c143b44c4f988a312c3d24c45989231143c74c49989a31243bd4c4d960a2c0c3b34c4b988a311c3c64c45989231143bc4c4996062c043b24c47988a310c3bb4c4596022bfc3b14c4395fe2bf43b04c4195aa1acc5694c37986e276261fcc3713ad30f661b89d4987730dc4e94c3993a230de35589ce986b0024393800a98670024392800a98630024391800a985f001438f8006985b001438e80069857001438d80069853002437e800a984f00143748006984b000437180029847000437080029843000436f8002983f000436e8002983b000436d80029837000436a800298331ad435686c4982f1acc35586c2982b1ab435a86c098271aac35986be982317540054c0f8ba6002a606c5d10015302e2e7800a981317340054c078b96002a602c5c90015300e2e3800a980317140054bff8b4e002a5fec5a500152fee2d1800a97f316840054bf78b3e002a5fac59b00152fce2cc800a97e3165c0054bef8b2a002a5f6c59300152fae2c8800a97d3163c0054be7801616340044be58016162c0044be3801616240044be18016161c0044bdf801616140044bdd8016160c0044bdb8ada001a5ecc56b000d2f5e2b4800697ab159c0034bd38aa6001a5e8c551000d2f3e2a68006979b152c0034bcb8a92001a5e4c0070a8e00125e3c0070a8a00125e2c0070a8600125e1c0070a8200125e0c0070a7e00125dfc53300052ef62988002977714bc0014bb988fa000a5dbc47b00052ed623c8002976710740054bb18836002a5d7c41900152eb620b800a975710540054ba98826002a5d3c41100152e96207800a974710340054ba18816002a5cfc3fb00052e761d1800697370e840034b99873a000a5cbc39b00052e561c3800297270e140014b9186da000a5c7c36b00052e36173800897170b940044b8985c600225c3c2db00112e1616c800897070b5c0044b81852200125bfc28f00092df6146800496f70a2c0024b79851200125bbc28700092dd6142800496e70a0c0024b7184d600125b7c26900092db6133800496d709940024b6984c600125b3c26100092d9612f800496c7096c0024b6184b200125afc25700092d7612a800496b7094c0024b5984a200125abc24f00092d56002824d000d2d4e002824b000d2d460028249000d2d3e0028247000d2d360028245000d2d2e0028243000d2d261188000968f08bc0004b45845a00025a1c22b00012d060a38000967f05140004b3d81c6002259dc0e100112ce606f8008966f03340004b3581960002599c0c900012cc60638000965f019c0024b2d80ca0012595c06300092ca60308004964f017c0024b2580ba0012591c05b00092c8602c8004963f015c0004b1d80aa000258dc04100012c6601f8000962f00f40004b1580760002589c02500012c460118000961f00840004b0d803e) (ReplayFast.packedGroup 6 0xd1435c4e218102097270fc8c10882230a70ec43d0d79386e35885270e96149270cc2bb1bf1385e13d8e15806e028a709c3610d3d38460e381c503921ae43528e0f8c5e3822706c5bf0d6d382e6248c5e9be31a840258df09c131a1c35c4e0786e60d826dac6a302a636d2702c6a301d2375a701c9db09fa2772700c9e913d6080c10386ba9bff13bc34f4dfd8d423744609806d018537ee6fb8295053a37646098df984de0b326fbc2cf059609d46ec4ded9bda37aa6fac06d00fe37626f9c3b1076a30526f8c07d1ad137be0a884870d5137b635887330a5937ae29386b09bd31a0c35c4de79ad201f434f4dc1866e0d141674dc59b8a37026f2c2950665378e212837708a1378635882270da208a26efc4cb099e1a9c6eec1530d49376e040806f1bb30ac415b8c129baf05d43514d3d86aa34f26cfc0db1b7e341c6cf808d01493756351806b1975374e1bf85c308a1374605780b31825373e353819d165a06826e6c10101ee305a6e5c5e90bde0cda6cfcd8101461b946cf4dc98d46054c0ba4dc78a12143c35e4dc583aa13343534dc383a6075c3548dc189a21a926dfc08300d202aa6dec6b70d26195a6ddc4ff0a02356a6dcc5570aba30526dbc6a901b206dc0f44db5835a03a463a4db381f603fc35d4db18d3e0da439783629b5f18843a286189b5b357c30c861b0b5236ae2ed8c189b53088c3584da78c3e1d3430d4da58212305a6d1c3f90d4136860348d9f80ee304a6cecd9d062a1ae26cec66906261a9a6cdc6b70b7a335432a4d99844a1ac26cbcd910d9a31b26cac6550d6d364e66a86b69b231a7c5918b2b0031363e29e82390d5d363634f8b23165600cc6364b5f96be2ddc5918c129b171adc2b18d6a9b13193435b4d87856e32e26c2cd5f1a9e33026bfc2b7059a35fc6c1c53b0d61360605286cb015135fe11e82cc9afb06243524d7b8d4a2c9459081889af3067c3534d7781da03c434f8d7586e611426b9c6b90d2218bc26786869ae306f415183329adf07e41114d6d8d420fdc39883f49ad71adc2dd864c9ad302fc3504d67839a07140e786b90d4e197c3434d658d420fdc39a83f89ac706a40e381f49ac30bb419b4d5f8bf217d460c4d5d830e1a92697c2ed1a5d356e1ea83dd0d7934be0dd8d2e99b710c466d4d598e0e07aa6abc69f072613bc1b04d5586761c6419c4d5383560d5c6a8c1c703dd353e2fd85f7183134b614a830906aa34b438483389a5f0a5c6974d4d8ac60a043574d4b830a1a926a1cd4314c535066a08aaa9a93350c5324d479a86299a6a2cd411559350e52f8c2d14c135065538c33155133b62328cec9a7f0a5419c8b7b05a134f6158829505a134066808a769a77340453c4d399a0229ea69bca8705822a2269ac6b70d2a1934699c6291a6305b43514d2f86120cda696c29506aa0c2419e4d1599aa18bc68a86b89a571a841f2857107e934a6354869d06aa1ae42428d278996139a692c4850c2d348e25f86a69a4306343524d1f8afa0ab43584d15985a345268ec30702c9346e1f180b70d4d3466354840309c1345e61683011a2b0adc1364d1386160cda688c2150d5d343e13c8273182534362f686170a6e342e13d86ae9a1332d43268bf70b623062683c27704e2304a682c6a90d22133c2734c778d4e1a942478c769a07110408386a49a0329cc6178a7499ff0dcc67ec42308b532fe2348cbe99f707340fa4cf98d52036c0f44b8997122e340a14cf78ca61ada67ac6190c2e2fe46008c1899e71a7c03a80ed002d33c62b88575182933be34286b899db118460c4ceb8ca21d643264ce99642337c5af82ca99c330c42f18ce099cf0e4c2914ce58ab6155460a4ce380660de434f4ce189f6167266fc2cd05962db45b98c1299bb0b4438b82cc99b710fc60c4cd98b5e16e460c4cd786ce1a7a66ac6370c621a9418186b899a70c2c19c4cd185460a7c35083990d61333e0178ccd80ea028a665c42708423062664c2a1059d331e18686690d7133160a18119023a305a661c0510d6133061a786b8997f11b408d8c191866305a65ec5f90b52187a65dc1730d4532e61a686b8996f13843544cb58d6e194c3a9865099670bec3514cb195f62c2a612cc25148132be6128a3e995b309451e4cab984a28ea611cc23125d32a6611892c994f308c4954ca5984624a2651cc23124d3286611892498ab315445f4c5198a222aa64fcc511151327662888a6993731444524c9998a2228a610cc211109325e6108882992b30844404c93984221fa648cc2110f9314e6298872991f314c4384c4f989e215a646cc4f10a9312e62588209917312c40f4c6598ca2012644cc651005311662287f4990f31143f94b17962e1f92642cb170fc5311e62387d498bf317c3e14c8398be1f02624cc490f61320662487ae9837306c3c34c7f98361e12621cc430ee931f6621877298f72bf43af4c798d6a18e263bc6b302c531d60bb86a298e7139c3544c7186e60e04636c01d0d3d2ed60c586a497732ee45da861f0bc2175c6364c6f838a062a636c42f08723062635c6a9036e07ba5b2c2cb16ca0b3a634c435088a3062633c62902e52c4e351807102e5309651b8c251471308e4908c231245314e627885b18a62c4a630c08f01221a9460983b918563052627cc4b189e3182629cc4f18a620a2625cc651896201a627cc4b189e)) (q (ReplayFast.packedGroup 6 0x3b1c5374e559caa29b2762cec51a8d3b1e7638d489cab39546a14ec594a63b12763ca511d8d39565278e549d9b3b3475b4ecf9d9e3b22768ced11d953b7e76f8edc9dc33b8472b4c2398463ae2654cca91db1329e6538eda994b32947734ca399463ba272cce591216328264cc88d193132464328c90988f311c6324c85990a3222623cc47188932166428c86988f311c58b4c85990a1f4c6418799190131fe63f8c7b0ee1316e62d86a29ba306046e84cfd806e33f2758c42d1d6134a61ad8d289a13342435b4dbf86fe36fa710cc2b1c41379e1cc8de69d03069c7404cc38bd2330a6bbc0e91aed3d7627386a89aa7354c3544f5b83461a9a7acc19d0d4d3d5e0cd86a69eab0d2435c4f5389861a9a7a8c4e50d513d3e27186a89e9b12e43534f4b89761a9a7a4c4bd0d4d3d1e1fb86a09e8b006434f4f4389361a927a0c64f0d6d3cfe32b86b69e7b13043534f3b89421a9279cc49f0d493cde1f986a0983b30741c44f358a561ac2799cc2f0add3cc629286b09e5f30a420f4c61810a3182796c34b0d713cae1a886b89e5314a43584f278a5a1ac2792c5070d5d3c8e618859c9e430d8c34f4f1f82e21a8a78ec16f0d4531e66c98c789e3707cc3544f1983e21aa2675cceb0d6d3c5e32886b69e2b07a43544f1383de1aa2788c3f50d413c3e1f886a09e1b0da434f4f0b81821a82784c0c30d413c1e11386b09e0b08a43584f03802e1a7a60fcc1f073d3c0628286ae9dff140c3574bfb98162fea65fc123197d3bf60ac848f0d493bee3538ba91756130277cc1b501da04f274ec14d1d393bde29186b0998f01d401880a29b3b367466386a69b7f338c1bb8dbf0d3d3bd6041808d18253bce615854e9de307140e686a71ddf197c35c4eed96e62de46f04e7b8bfa17fc35e4bfb97f639ea619cc3305b93bae23285df08ed306e60d879a9cb3396449a4ee99cb224da773ce5912713b964c189849dc7260c4c34ee1934a269a76fc9a51351395e72b89b49dbb395c4db4e559caa2962729ce53150139467288aa29c9f393c5594e4d9c9a2aea76dce5912753b6672c893c9daf260c4c44ed59306262a769c98313193b464d289aa9d9f26944d64ecd934a26ba765ce5713713b2672b89ba9d8f395452d4ec59caa2972761ce5315053b067298a849d7f39445524ebd9c9e2ad275dce4d15793ae672c893e9d6f395c4de4e4b9c962baa628cc51117938ce7198ada9c9339245704c5598aa235a75ac6991c4933f6018803919fa1a7a759c2f305ea305a661c5eb0bce330c09e4eb189e617942ce4eaf80a20bb409e4dd18d4e02340c18dd1033d3ab6659864c9d571a8c0b68cb30c993aa629e8e749d4f122430b4bd18d722f445e986849cef114c5d084509d4b17a424186169d270c6c19186b71d261a847528def0d2616f413e80d90596090411b8e770c2d3a9635b86930d463a4c350831b064609f406c82cb1d4a08dc73b4ea581b236dc16582411a4b16f46924ea39bde16f430b4ea18b7a3a7e24284509d3b37bc2de84509d3718bc6ca4e9982fa1a926f3c6a118b20e5c6f34e938d6e3a4c324867304fa1a4c18d8323064a39d406d82410c2e37bc24281e89d2f1a8c63183a91d2b39840b64e9384fa1adc349831b0e560c8c73f86b1046e39d2748cd5f1c493a3e31786b89cff15e473f4e8d99b6306421184549d1711fc30b4e8997f63062743c1cd0d713a1603d8c129d07377c6eb4c6f98de1a92740c1c503e139fe2f386769cfb033c0548b3303e939ee5d48c189cf3192c32484509cef179c3584e7581b60b2a739c3e11a4539c66058c189cdf1ae418586a69cdb034c03880a29cd712946ba4e6980da304a733c3410d72364c64786849ccb0f641f08c149cc710ac6704e5d82b63972730c0ed0d3d397e244848503e139760728dd69cb70d9434f4c8f839e13643524c53885234c263ec21704361aea621c3090699317634f80170d8e006a610c37306f20ddc357807101aa312613d80a298bf054c0af86a5094e18bc66d849e98b705b40ba806b1bbe376435c4c4d989a20da62acc5518a3314462d8c4b18ca311458b8c4718be312460d879b0f2a308444b88891916026c40a4c5b98b6313c610889718ba20da62dcc211132325c44b8c5b10d931366268b8f191620e2626cc4d18361e6c6248c5f188e2c5c6228c65171e206a60dcc1b188631ec3ae875b18fa1db4364876e984330846298c8d1092211c64788610dee218a72cc9311bde24ca72bce570d4e396435489b3039226c272bce570d7226cc26b89b09cb326cc6e289b09caf26cc6e189b09cab29546158a569ca7394c3508a7f054e29f2729ca7f1a3e29f2728ca9f18622a82727cab11c1a2aba726cab7186a2ae2725ce4b0d4e2ba46638ae69c972ba46ce8ae69c932b746c98ade9c8f05b43514e3d996638f25adc6a1018202fc37382cb059e2d945ad8e4596fa304a66accd50c5e32e2721c10501fa1aea720c9db09e227726fec6a116aa2d4c5a781af1bf938fe24e86a49c7b19d41994e3b83da1aa26f5c3eb07da37aa71ccaf315e938de6038c0b1b06186c3a086209c6b03a43514e3395ae32cc56c4e3183421a9a717cb2d182538560388e149c5b03e407a86ba9b0708f46c14e2b85d6305a714c6a302da31d417c81571825389e03680c3165a05ba712c5bd0c3d383e70786b89c47) (q (ReplayFast.packedGroup 6 0x9fc7568e269ee73dcc30f4ba7974e335a7cac5e905de0cca7cbcf9709021adc34c86a308061a841518739081237c434f8f9519660c5c7bf86af16b61ac46f385ed1bfa1a9c775847708c2342413f83c907820b2c7098d8309f63dd430b4dfd9f2e100c20486a105463e5418b87390d6e1a646598f7f0d5e2d6c35885ed0d4637c434f84811bfa2e546c18f9b0c2d3e567ca86b69f33360c11b86170b761aba7cbc6b70d321a8c20186a105461ce42048df10d3e3dec0748f97063a32cc18b82f91efe1abc7b88b7b1f3208d411f8f0900da05a46fa8c130d722db415c8b6b1e16010c7cd8d950c5e36ca785cf0b027a1a9c245814d1a4d3c2639c86b70d323e5c6598f7f0d5e100c20486a105461a8c6f8869f1ef60c5c5ad86b11ee22dec17c80e91b3a3c2435c8f9b1d5a365467083c9078218bc72d86a51b6a31d471486a71bbe3bf415d8f3d1bd22ec46af4f9b8b7a1ada784c6a105463c2435180e91bb22cb463a4f998d420a8c7bf86af04f60b2a5adc6a100a208dc5ad4f978d6e3e5620184090d420a8c3518df10d3e1ce47bd80e900e234c25cac6a105960b3c5b28b5b16f6304c0288275172a1ac272dc69f1cb61ccc7864f938c5e38fa7c8ccdb08a5389e3518e270d41326e62c8c9a9f1f36247a086270c6a30527c5c5ad1f153e360aa8c749f1716dc60c4f8982aa375a7c3c62f0d493e167378c729b671a946d98d5c97ef1ae42ec85e31832357c30c8bf71c113e0e2ec8c189f032a1c7b28a889efb30646af8f7c9eff1adc2b08d6a9efb18ac7044f658b023d92690cb711a413dee1b98ea09ef30b8416f8c169eef2b243008ac69eeb16a460c4f0b9e16065c09f86ff02813dce3a886189ee30b4438982ce9edb0d541ad8f6d0d713dbe29b86b09edb132c7214f6b9abe37a2721c69118e52e5635785610d5e13bc2dd8375172938b67168e43182d3da667a8d949ecf16b43198f169ecb15fc60a4f638e523d8a6ffc6b1009637fa623ca150a1a284a63dc9f913ea31ec6234f639bb20b42626c5a90c563652757c6a100a23abc626813e988f282c5038a1d14323b9c76d8a4b14923d7c6508a971d7d39be26384cf1cdd39366af86b89d7b1ae426586a6989b049c0cb8f0a993711c409e4bbf89a613247374bcb9dee3ca45e58bd718292e5629b8efe9e6b3cd46028ef69e4f1ac430e8f271dee2e545df8d45871e1af2735c42b1cd535064ef89ec9873277c4f84ee19dc230e2771c9571dc5351e4ab8d469cb339644a34ec191ba23da69dc8dd11f9340645a88c6993322d44664c9199223262642cc851a0234ec7608d411a8a393e7278c9b189a3af2758c5b31d6131366268e4c9d033a043544c1b9836311a645cc1b1915312e60d8c4a9ec3306c7b04c8598363212680cc1b1a0134ee60d8d3a9d83306c7604d41983635026a2cc1b1a89393e60d8e4e9937306c64d4ebd98363af2726cc1b1c99382e60d8e0a9d77306c75d4c4d98363132627c6090c0d312e6258c4e9ec3312c4284c8b99163d82705ce0b10993aee75d884c988f311c4264f61988e214a626cc471899392e7258aee9c932b347244ec79596392275fcebf15893b167628ec69ebf3b145474c2594463092774ca231dd131ee5108ee8990327f45074c8393f6283a766c9fd142130de61b89e69db33b644f34ed39da63b3275bceb71d99395e7698e56962f3adc72b4c8792a2259a649c95112d1308e4838c229a73241c69c4c5598aa23ba64bcc5511d932366468c96989f313c6494e0b9c1620ca623cc4710653aee6238eba988b2bc457a4c7f8eda31fa644c76f18fd31063b68c4098cb1dbc6204e519ca22b0a763cec7152132867638a8c9cab39545454c47988e206a625cc471895382e6238e0a9c972b947254e4995a2392275fca991d7d3b165268ec4984b28d46124ee994663092657ca31195d3b9e5178cae995b28b46564edb945632b2655ca29195530de4e68c369db3272c61b4c3f939230fa75cc9c7187d30f64e28c3c9877270c61d4c39938230e2766c9a31d99395e4d08ecc9d9f267c7674edd933a3b3a768c99b1da13b2e4cc8ed09dbf265c76f4ec9932a3b7a770c9931dc13b4e4c08ed29d6f25fc7694ed592fa3b526a1c97b1da93b5e4bc8ed69a9325dc76b4ee392ea3b8a772c9731dc532166428ee49a8f25bc7724c8592e232144aa4d0192b2321664289449a7732144a44c23923a308a69cc91f184532a648d8ca89ca724646544ca7922e329a761c915194d32964898ca4994724446524ec19d82328a72cc90d194532166428e589d83243c642cc8511e9350647c8c85990a236a6a2c8df190b32144624e4f9192321664288b29937321445b4c9f912a327a64ec89319393af675e8c9a9933223c64d4c85990a326275ecc851121325e4378c96992721b464b4c9590d63252726ce4d192532464338c92990b32146484e4d90d23216642884a989b32144274c4b98963132645cc8b1899321664288309d7720d4642cc851031382e642881c9837306c7054cb195ee32c2719caf9196131fe3ad8c7e98831d7463f4e499c9231047194ebf9d7e3aea728ce511c993afe75f8ebc9ca339447274ebf9d7e3512728ce511a813afe54e8ebe9ca32a6c7284ec59d8a3b02763cec71d85395672a8e529d8b3b1469c4ec79d8e34ea72ace551a013b167628a709d8f) (ReplayFast.packedGroup 6 0x385635b80711a9a02a470a82d10d5e0d145bd85bb0d723bd47c38d949e170d6c178906920c206dc0fa80e902862d0409e8043008e01c435b8f0b1a9a39f4051802905461aec1688b451ce93c2e35b85bd036e03a478550779dfa31d283ac6a719da3cf2839c0e9198541c66a680a2a0df36543a78cf6a0d341a435b506d88de01446b48f48a0d312b48345061a0c21ada805c45908a2336c671900b0d4941ae6938d309fb7056465d5061a0d201c40db84ad20c211fc2de85ed0bb61ac4155835b1f2a32cc7568d951a9a028c6668ce317fa332c7505061a0d212b403885bd20c22fac5f78fdb1d4141860db807120d20d6c0fa90650b7a12141788ff70d3e41847ec86a4a0cb323c6008c07180617647089064a0c306dc834835b03ea12b42de82f11fee1a7c2428fb100e236cc6b882f91d5a353415182d10152418419b4db3991e175c8074fdb99c63f6c05150659e921ac41559064991f370c6474be997d236ca834c1b706b63c52833c3771dfd41960288d68a0c7353416880a920c32dec77a505f88a22fbc7ec505d8c663d0282dcd4d059941662118d5e9df3013477c505797261af282aceb31981414e215905189f63c8a7c4c0e51f11413e03a8d30a01f3bc40e2900ea09b410c609504b99d20292819c57920661ac2718c11d1c6141260958908a08f27ac38889e8a08b276c10089dca08701ac63a8b290151410603a80ed1a613e7667183771f3a028a81fc1cd1e2540f60e28f12a07721241f18846a073230c61a88c0a06f23cc65f88f0a06b16f435b4b3b831e2cea819c2371ffd403e8078efb1ace2ff460c4fff9ffe0b2a818c815011e205a817c02b01160292816ca150e2a284a731c5b51cc540ae35180eb1a6140a64ed84f513b9409e2d9902589e63c8a811ca151426088410c86baa0431a8c0748d3097f337a45fc8ceea03f16ac2da8c1898ff230c63488c098c30edc6304c4198820d7463f501d88ae1cfc2284d699ad21bdc062501b98d2357280cc423085630646af85ab0c3d405e22d84510b6a336a80acc1302ba32ea7ddc6610cb63eea809c1c70d71404677881cf1f8d403e77d8e889f6700d47d9500d98b23c3a805cef50155402650a821f1425401e77a80a89e5f2ea45d68f2e9feb256c7fa500598523aca801c6a51dea35f41808c12a003122435b84a70b7a3eb47cf4fff9a3e15ec35082a10d613ff60ab8dd49ff718bc2538d949ff3179c3584ff780963be261acc69186a379a7facee51d9230ea7f1cfe30d6d3ac66188eb09fe718cc6ca4ff19b121d2479f4fef808a012435d4c53884a3e746294fed8122304a7f5c6a118c601d478783910d3d3fa66a6827b1fba3d027f3c6b7094e365422c863319953f960ab8c749fc733dc3a18f3e9fc3336c3198f389fbf18ac79f4fdd8b861aba647cc8f0d7131de2248c76974f1a7c2778ba71aad3e7e35b8f9f199a3f6e6a68d889fb3129c66d8fb09faf285410e8a129f9330645d48fc89e5f3d2c79784331ab53f562de84a71f5a3ec27e9ccbf027d36661d383ad182931f63588c7d1f961c3c6cc4b6b96d635f27e8cd8f1e0d3f3e35c8d231e922ebc7be4ccd9f62114c34f8ce319993f167e28c189ebf27d45038a1f1dce292c7af8ebf152e32845248edb1432286c50a8a13140608744f78c1313d608244f44d1d950e2a2415982bb182531de2238c1896772d0459d81d918ee34740ed4fcd84f638527e5c6b11e0e36a40fb8c7c968736646d48b1b16861aea7e4c15902a63d2a7e3c15902a6348a63ec089010e31f477a4fc59e922ebc6914fc395923acc5634fc18d721adc3168bd119ed3efe3508c151cca0e9c6d14fbd81523ee46c586ae9f771ae40e386a69f7302a436b80aa9f6f01d40768c749f6b0f941ed8c149f6700ac35d4fb188b21cb42294cf38d3e00c40fc804d19e53ebe353815b023238c27d6c5d70bc2336a7d0c6a300ea3e827d5cec71c953ea61eb83df0d793e9e4ed81fb13b93e96479811f11e13e8e3548dc306b23c4a7d0c0ed1a653e7e351845908a6349c3968d331f3b01d434f4e1d886e38725d8c6a51be630542468f3a99c311b42348c189a4f03c43514db397d636225adc4511cee2d6a785c6a300e23aaa7aac6b91b863d52784c6a11cca35927cdc09f1a613abe50a8a131d5e142c35e4f759592353c5634d099186040c4604eeb812a024c6094dfd9b06185a6f3cd031b493c76211842b1abd35be358804d1add389e35b85af1e822ff422c4b95909202d44234eaf942a144c5094f9793d608144f44d6f9ade1ac259ccb391b4937c620484030d420a8c3518df10d3e3e5c0788eaf0d6e1a6439c84850b7a108c2158b951b06389c6598f689c4f100c20487390d6e1a643518f9701e23abc2de8b951b061a841518df10d3e10ac21184851c4e357c30c4e278806102435082a30d463e5c0788e270e721adc34c8eaf0b7a2e546c184851be21a7c21584230d7234c403f8f6304fe33d47a04eaf9f2e1adc34c86a308061a8439c831706aa0d6c35c8eaf090231cc6ef86a3084a10a434f807d1e393abe7cb86b70d46100c35082a30e7210240788df11d5e1a7a5d1cba517463cf25adcbf31abd3abe1aa86b906321a6435082a3090a34a42de842308561a9c6af8eaf1ee61ac2748c42708423a42619c60118652e5635082a30d4637c434f82cb172a)))) (q (q (ReplayFast.packedGroup 6 0x393a64bcc97184534e664b8d38983740a460d4c8ba052322a705d0291c153aee8148eba993341ec64c4c4b9896327a7b0d0291ec13b168268ec49a0341ec6804ebf9f2a3afa728cf951ca132868268ca09cab413472a4fc9a0f622e2713d07b1175314662888d49ef73dec3514e238d321a3c1688e231e252d766478cdb201e1a925abc4ad1d4130ce6318d3096233bf40c890749a7f0d6c69f50678d5e13bc8334b8d827a050c58a8b410d7541a66928bef1ed141ce671802f08a53f4e178861ea0171a847328f469ae308dc6c18efe9fef1adc2ac84a90c6a32d2800c46308be1af258cc65f1f0d3ece5998fb298e312142744fef8d4e3d243a38f4a9ec731641cc813c966b07fc27886ae966328542888a12a0ef41dc3514c8d89e23bfa62bc4eb1de531560d38dc89dfb057c77e86a6992f314464b88d918aa230438188c2989740a4625886310c2315c646502d944a40b4513504d94d209fc5354f9595820bc455f4c5198a241ee4578d27116140a63cb90290d5e0e0c3ca50298f2e00e43ca4c5591a63152646cf6119193e9e7d390290d5d363e1b9842508a1330e6618fad1a4e115281bcfa5206e1a9a5a1c3771c252d8604480871dea2d845a14f0b836e3c2c1ad82f11b1e1a9483d85e90e8a17b42ed85e50d620aac7ca8dcb0d6e16f465981b71fce052c82686b7196612a47bf8b311d59413635b82f919660aac038904d1d5a36546a6862f05960b4405480a30d7208cc59a8b0d1ec63fbc59380c4a09b1adc3a48f3f1a9a0b4405480a316f62db4086904c9fcf336c7f3507b85e20d6c0db907b18e219c47c34c71a0f60bc41ad81b718e21ac43388b18a0f741ec2de86b6a0f741ec6c786a51e1605346f782f106b640047fb8d70a003363c3528f0b029a1adc2538def05e20d6c0db900100e20ccc7ca829905521ac42ec85e32016349c698507b9e1605346f78d8f0d4a0bc41ad81b718e21ac4028907b19660bdc15586b7066e16f42538d891b2a18bc35c830b1fa6363c3528f0b0d6e129c1ad907320d13f4e35384a700e235346b480a3199a338c249849508a23d346938bef1fa541ee83d85bd0d6d41ee785814d1b1e1a946f781b71fee4002638cf0b029a37bc6c786a50bb21d442f18cb30d6e16f42538fd91ed21a7c03e8c711c59363e6c782f106b606dc83d86b10ce22c666ce82ab066d41ee6c782f106b606dc2f38d9d05460cda7cfc5d91d123dca6c7c0711b1d41a60a68def0d6e32cc2de8e9d1efe362473b8bef0d5e3da48348f9e9b1f363c83d82f106b606dc58c85e90bda1ac47ca8cb30d6e3dfc35790690b7a3622834c56520d12c6658c8f0b1bde363c83d81b70d6e16f46bb8d309663159483486ae9633363c83d8c719e1605340a78def02920bc41ad81b70d6e32cc2de8f7f1b3636246bb86af0aca41a435885e70ea2178c7b98f6905ee0be41518c291cee0cdc7b882cb07020dcc11a869f0096031409f8f0318e2363458c8b31171a082c1078f630d76305c35c8b111865363e78580711b1e2d5c671907b036e1adc2de8b5d1d3a349c6984f9f8ea21ac25abc0a301562d5c7cf4b5d8d6e32cc5ae8d891a9a02a47cfc2991de9363e0db835b1e1601c483d82f10d6e16f46c783330bce17842eb86b100a235a47cf8d271a613e7e0a68def1f3e1adc74e8ce3014635346c48e271f92319a6c7c14d0d6e16f40a78def02920bc46598e2d1b12353405480a319c63a745f78f690ea23aa435886af00a2363c7e5507ba0f606dc1ad85ed0d621adc15584ad18d601c464781c520d941ee83d84b10d6d396e72d84569dd720547758816a0f70bc41ad907b1ae21adc2f386b100a201c41ad81b7095a31ac64781cd038a41e283dc0711e1605340a7814905e20d6c0db907b19660bdc17c86b7095a129c6358c8f039a0714353907d0d62014415580c5066e415c6b48b811dea02a40558d4d19c63f8c6c990651a4e2fbc63a813f02b232fc7a650659a9a01c40db86b1055601446b481c5039a323c785814d0b7a37bc178845720ca3f1c7e78d5d17da379c77f8b8b1fa141f635b85bd1bde1d445fb8ba30d6e12b4635907d1bde3bec22b507d80e2338c055817d1f6e3086610869ea0f7179c35880510d6e01c41ad81b7095a31ac64781cd038a41e62f386b10bae17841558d691f9d3e1e6ce833a99ff336c67f4e1593b607fc4ee4e5b975a396a7cac2ab066538b66598e7719c6028c6a68d889ef3028c0558b6717132ca46094f7b80fa34c2839c05106e639848394ff78bce1ac40288fad094a114c6bb907386fe1abc1b9869f00fa41ca830ccb31b3541ce1c083730d3e07e47814f8d81ca3e32634cc6908b1415e63e8fb89e1706dc785835b0d6e415c83982f120c23c540fa8c8f1fee3ab430982a3066e37c42744ff785460cca839c2f1036e17a466190731fee349c34f86b720ae3dec78a5061836e1adc2b285610d5e41a435885ed0bb2178c2f38d7105460bdc19b82cb05a2367411a823f1fee1a7c0db90571e2a07d46478b37068a3df4614906101d204f40a18b8900863de45a08e2d0d7600b408a506188463dea834c23705420b2a5cecb0f0d75415e2578f149efb3df435c4ba997522eb45d584331e1a415c7a64b9b97362e746914f0b9e1606dc1ad81f520d241842f686b105563e546e58cb305f238546b58fcd0d5d) (ReplayFast.packedGroup 6 0x4116353815d0d4e02bc6bc4df9856e37e269ccc511a7241143538c971d7e2422822cc511f4a34e2628cc4b18a2233c82286a51c4e342446c50459896314470f88ce96cf2d9c3514e419c821abc8228e030d6134e64818d38a27b0d546ec8f709a270d54689513b846608ec35d4c4b989638564458b431111380e7018e150d3d44e66168e64a26f336c5fd8c070c3944d615180c4a26719bc7c3513187ce1a9a62bcfa511f5411e4fc8a0b141a27fc82389f29b7336e462b8c1499873eb46618def08a539a603f8e68a25f14dc2f38616a0ab415435c512b8d46054c8954e058d4606d4702512d948a360c521512b835a3812894cc8f1de233ba893c6770cbe06ac3534ccb88a2332c7385125a2121a7a891c1b921a9448617886711f0d447e88486aea23b0e4c85c4f438d4a18d45e38bc109523d0a67bc6b7094633da7e6c0d51f9940a629b9029053e1ac2815c6a300ea40aa76dc9ef1db6282450c4bff8a6e18747808bff1f05446e0dd90d6a2330c2c0d5833aa07b40f4354511784fe1584357835b053e43ea83acdaf0c2e19e42f29074a22b1a3c2de8f72a227071478d4e9b8d1e3a6a888c5371d453a3e0e281c71d1e1a92838cb430792338c838510f9816302479e4c5799e2315a7b3cf670d6d443613890f6964f2c9c6bc510b86120a5419b4c0f981e3d4a884c27b198d3d1663686cd1e89441e5a180db196d35361e78d4ca20b0a5c358506fa0de1ada881c3931e6d440617885e7066d3fce35b85af1fe543fe2de8d94a1fb3be4358509396fa2db484950fb846e0b2a7a8c4e91ea237bc0fa50f984fe0b4287bc355056e0b427d9cfb91f66028a67bc6b70c5e1a4467b4dc383aa370c35284d90d7143d61848295067143ce2428ea10b7a10ac61a8fb0a1e3128c31a8f40a1df0b3c16582771bb135366a680a8a1db1c2c78f50eb880613a2874c5f91abe3e0c2d886169eef16ec85d4c458d7231147bb8faa9a8b0e2c6a250bb85e242ea846d08d0d51347e68f82af0d41439e6788f0ea1cb33441518f0ea1c70bc42f690e1a1aa1ac286fca01208e27fa86ec5c10d5d436e7d686a4a1b30bc43368f86a1af0bb486ac29f0665434e5a184db21a3323c7894e738d4e198c73950cf89fa1a7a782c0811e09433622890cb9bde121478a50c98d52037484650c7a18a01ec0358ef51a0e029275ec30906223af2862c0a30156020c68350c386ee3a82860cdef1e2942fe29a8d5aa07f0d5c81f50bd8b76185a85dcf6f0c2d42e617686b0a16300c47ee802f2153338c2284e498d42347c8054ba997422ea2834c4ad20d13cbe5d08f2e9ca339447244c5198a223aa713cc5111d1312e6258e269687035c350840701ba1aa25fbc75117ed42be1b990ae9f3f178c7cf500f991e403a748c73d1d2142061b99080a087410c35150a3805e428a6a8cd510d513f6e6598fda9f1b3e343514f9d86fe3e727c4cf890d453fae0388fea9cbb39743514fb79f6e1a8a6fec2f11bf9315662a86a29937349c64d4c4198821a7a85ac69f075242d2703cd270d62381c35784eb0d4603b45a14e079c0e09ec8544e0786b61aa2854c6b121521a8c1d58d2701da381a854c6a901b61adc35490a91e2a1a8c0a685bd1bde04c4358857518562f0c5e090a91a4e03b434f83931b3213e470990b106f2028c0b590af1dee179c2f185d906663f643528ef516ea0cea858cd8121161a7c27c90b0a16f0a5419b8b7b05a12d0e5e18bc10d3e0e4c6cc8b429c0f1a7c1c98e06a16b0dcc85850b38a761872858c69f0726384a857c53b210142b630e87570c2d42ae2de8cea9f07178c7c14c4981b63122703c4f91c0d42a638086a29a83280c5028d411401429e14a829d1de9429635484850d323d72851cce3006e355c35750a197a6365284fc3771aad42761c98f0e9c83411472086b09f173e2c77f4d4f8d6e170c2568d88a00b40146a7509b8d72370c65c4b6792823bf44a150878d4a054c8434b59814602ac5ac8b67212535064ff90471a8132be6578ec5149232b676d8cad205a285a84cc2d30e420b2a7a1cdf31e85425e6779095857642527c9cf930d4942561598f65184e304a5b5cb6d16d53cd615282a3053e1a8435883931e69339e35884ef19cd424e5938c12a1232fcc5d08c189efb1ae43478f7c9f9f3f3c847c68f0d7142360a68f149a1f3bd468780a4a117338c05250898d3e32240098c649f9320540428816993b32747e450879dea35f2842cce301453afe479846711e135460d38d509d8b292c7628ca11d7d420e1d58c1497033e9c83c8d071701332e5fe8ccaa103338c1bb86af04f641fe82580a29ce3114c39e8454a0cb069c8324fa785260ac416750799826341c14d82ca9ddb1ac47769078a08b41147d3869e9e0b01bc6094ebf952e3afa63bc8c318ee23027f8cff10d6d37866f08f071e0a316470984f50d3d2fe65fc8e711bd13f4617683329b8f10dc21e8dc719b536ce3aa8db29bcf379c4604f6f85da3dba65fcbfb1e9141960e281f497030adc16650579bb20b3283ecd330cb141e614982cea0db1adc2e185611b1138ae1748e2a9f9733c47884c9f80623bd40564c238d5212b465b4c85896235d2814c53d059531ee35c862d0b02197c677504d9b060b2a7bdc6a301da3dea7cacf95209a31ea7afd04d1f2a3d7a83dd07b20523212727d07b2052)) (q (ReplayFast.packedGroup 6 0x45b675c916c991b32346c84b7f9b061a8c7018b7f0d5203647858ea31c5d2dfe6c18cb105461a8c0e18e0316fe0ccc1788d2496ff16f42568eac99631a4c65886a901b20a8c7018b7f059636f43518f0b0d46070c701807119f209ec6988cbb1bde3a8c357812f0e9a44bc66486b096ff1a4c3518e0319621aa406c8d831e163a8c7174dbd8d460cbc65981c31c0632c435480d9054631ac78a8b3f1bde053c34985bd1b7a3c2c30b8ead1fe2364c6c184b10d4a0b2c16781cb00e209ec357912f0d6201445be8cc91e0e36a45bf8b6116922c6c5ac8b9d1ab932c6658917f01aa1a541518e03059609ec25686a30386380c35785bb1d5a3dec34f908100e234c46938b56a2ff1a8c07484ad0d2a070c2de80711d553a8615186a3038637d469e90f71c5132c665886b11b063a82658c695046e1abc2428f990ce6353a622cc45196138e671c8cb09d4f360c753517d8bea17e47464f2f846e3cbc3584dd18cbe132c6774f2f9b063a8634a8ea096fb0a8402880c499cf1ac42bc8ce6a2cf108c8b34cc981aa1a8c0388e0305423e6466482cb16ca031413b8b7c993b32746704e339a9e1aba658ccb122ba38ca8a3c8cb189545160988d309e8b2cbc7a24fe18d4a2f8c7f050558bda1ac284dcd1f066540fe81f86a89f93205440b8fc91fd92dc65b68b7121352e1e65c8b871e59453e35c914f20a9308e2428c22a2f3128c8bc4de79a4e115a8bdc8d911f634ec8bd8de722a1394e6af865b1c11307e358902d06e2307a7c8d0551c49407e80f8f909953071c0fa514f85fe305a701d15d06b6380c8a786a5090a0d5435b86b90946133c7ae5149a29232a2628cc511ca545068a48e529897312c4734c999896239276dcedb11c932466488c98987f30fc8a04ca999524512729ce532289329e65391469d873b0c8a35069a0d21ada5d5cbab1e5d2ffe5ff86aea1e712b48794f519ea23c4a711d15d1c4536ce2f08db2a2f345e435450aba1561ada894c1cd225143c687886b6a2330d5c88c4bb5a07e1aa27a7cf4f0d512cae5918b2a9ffb3ff43514e3d9a3e38f286cccb321b12c4e68390069edb16c42f186169c07453c242835b1c06457435b85bd095a36547ae8d9b092e37147b686a3037e1a9c0a98b131afa2ed418b82f91ba1307e1c68c1ea2f723cc09188f0a2f3131c6394d7392b623846b951779bde35da8bac5b5085611428b9ca87212a2a22750c5e71a49453e1ad86a8a08f282c8238a00994b32948a74e039c061ada82ccbf320b140b63588ded1f61380e7018cb30d4640b46104e038d4601c470184ad196606fc69890211a4e3a82816c6a3037e03b403e8d309c070d6c3544d8f88fe363a5d8c5bd16b638925d4c5bd0d3e389430b85fd0bfe17d46af8b9920322ea422e4f439e862ec2773cee71c053ae675c9140995f280c6575009a0123b128abc8fb22ae30ea75dc5bd19092e3e8a88ec09c17382c5c78ebaa15712c48554c258d7213547075169a2d245027efc6b70b523f7a774cee9184a40b450e4fd78d62289c7eb4d7391f6328a601cc01180635ca8b8c5bd1fb130a67e18c291ee945be6c18616a2db3204650516b9e7a3bec5fc4c3b8d4e263c6a08ec9187545a676e8eb8a2b7456c7645157a2ae3b92829c62520a5459e2ee85f11831459635180ef22c70bdc698516188561a7a780c5c106ee4072829c5b90be2414a6f6cdc71bd934066488d00962706bc5894e898c2e186473b8453180217847444e1599da11da7a7cc730e723d3a64acc951c29417635b85ad20b93c96792872f1e013f5e7eb8ec4a04b16dc812515f8b7644ba8aec69b0d6d456e772915991f6455e651895a9c630c3c718513f8cfe1ae2717c6a9037a3c525becb7d1c5d3406680913f1a8d455681d8c1aa2a7419c34f515199223402656cee1195932266008e88a29b23cc08d88f098773b0461d8e59229a351c4fa8ee119113fd67fa914ca0db41b43574c87987645344fa8c38a0f7453c6528fa51d813d7e7628ec69c83304c6ec826f05a932265068c3898cb1a7c6328c89001a003c35d4c39987228247208caf943e30946574c9d9862305a8a1cecb187b30f48a14d4191e633844784ca39946453a728cecb1d92452e61e8c3b2286452a72acc3b2299452e8a68ec4972b2e544234ca19a76328c8a7895b1dca3b4461e91431d8a453461d8cab9d923b7c4c78d471f4a44fe7608e589e8b3d1434f4cad987228247208a19195a285c89f8cab1942452c54b8e55152a2b3c7284e419c82350270ace15193944b68968f5e96cf2d9c70a907a9c9f38547274c919c2a324261bce41186d30e67208c389db3390476c4e5996ce396269ccd3916ce321a649cb671a72324a8a7cb671295453672089e0a29744b45234c5198a2240a625cc4b11a145266288904a28f2d9c4a6514596ce253a8a1ce4113c5450672089e4a27f44b45244e03a25a292a76dcc4b119d3e5629b85c10c3931165678c449be32d0c6f88f12a263185c73b8f9f08a52e564248b952261365e0088f4496571a7c5958d969f0b3e143544e8580d63a12762d12d13f227d45068a1d1dce30947628f951492437c76d4d4d968635326e6cd271b9a2ce424284589627054c5894dab8bca36aa690cd211769389e40a86f1102d379e6f388c2995f44b465750e38bd2438a64bcd831a3e0b2a657ca1b195d) (q (ReplayFast.packedGroup 6 0x452a6d4c6b1053608dc0fb8da89ef7282450390df13dd42e685c83369fa32d0c1684e31836638c28b9cd3722e61ae2646c6671a45363625686b69beb01ac7144e699b0a187a717d0ef18f60b3a8b2c0db1cea0b3c5bd8d069b7f09ec11b8e169b230a7414a8b1298870ac46214fab9eea3eaa6e8cefd1bad418e34c86b6a13f318c03a909f0d3d41165a1806b1c85321e5e28bc3190d3f366ce8cee990f1adc2e186b719ca3e3a7f4cfe90d6d3b7e7708edf190d390e683905699870be414e8cd29adf1ac411b8d6ea1070e948414f85890a3a845de8e2499a706c46694e2183fa09d47104d61853e35827e5cfcb0d4138c671886a69adf1ac414f8d6ea26b2b3c76382eb1f853f2e7328fcaa1db43b4698509389961a342744f059e0a34c26f0c6d319752e2e5c58de0967f17b485e4e6d9d9232ac4c8915522a142763508579213931ae0d68dc89b6301d478f4bb380d63762825c1b11b9135e61c9869e9c8b37146ec86b9099e377c2658b6b1c8a35e270bce17006e412a86ecd83046e437430c4ba59dfa2e945d98fb71b613c961bf8e769b771abc6dd8f249c4f389c60d513b8e2e44ec15f82d09e9f0b3415f8f4ea08f27e482351798d2a45e287ec2f10bd2179c87e501fa2ea108c80f4b2d8842109c80f4f4fa2761aec15e82cc9eaf35e43828f56a2db3b648b64f0b9eca0b42719c27f04f638ca680cc77090a2e3c685904c98ef0bc46924c3799c60f2c05150bd8a6e42f25c7c5c121753b8e7728ee312da396470f8b8e987f31444b18d431dba326447f8ec312be35247658c3f1a722c5c61b8c3d13f23b3464888e111f6328c4ad8ee51d9239544fa8ec5141a30e45988ee118ee3402658ce0d1b06185a6dbcce3218d313662686b6968b0b441658b45166e1aea792cf250d5d2c7e58f86b699ff129467f901e9aeb12ac6ba4c1198223cf2701c53720cd2c7e2de8b1f1bde1a8c7018db7090a2c7e06a86a300e22c7a610cef518261a948218d2720392c7e58f8c21196209fc1518e030596360c35181c31c463c2c30b4b1f996209fc1518e0305961a8c0e18b1f06720cfc3498dfc963f3084658827f0546380c1658d8305a21a8c0e182f9163e445c35891010c2e1a3c35c8dd9196209fc1518e030596360c30b86a31c063d3c6db869319621cec13f8d7716592c7e7a78c21196209fc70182a305a20b2c5a286a3038633e458f8c6b1cda02a459b8b3f161a424c35d804322693d3e6108cb104fe0a8c70182cb1b061a8c75086991e15308635180710d5212b461086a51e9e1a647c24f4f996209fc1518f4f18421a9470182cb0d5212b46c18cb105461a8c0e18e030d3237f430b8cb7066e41c46614ea18d323492610c6a91e9e12b461086a9196209fc70182a305a21a8c0e18ea118ea1ae46ef8e4298431a8c69380ed184211427a7c6a300e21aa4658827f0546380c1658d8305a21a8c0e18f4f0d4a128c68286b91f9a39bc8228dd90d320be419f82f10c2d3f36354869918e53d3e35180e90d5232c413f8e0305460b440e18db51a6231d475086a705f2055c35c84cb0d223d3c6398fcd1626418c32186af056642ec6e88336a08b37142639044a0a310b48284db9982a0eac6dc4cb181aa32c415186a30386380c6c883331b7e45940988e2ea2cb0a8c70186a3038632c46c8916516ca0b3c19c8b7b1cd234c26dfc2a31c061a8c0e18cb11b220ccc2de916505961a6424290bb04f61aba6c8ce031b2238bc35181c31c063644659916519620a8c2de8dbf19d61ae46fa81311b8231aa6facdbf0d46380c6c88cb30b7a33ac35c916505460b3c17c8dd9059609ec35181c31c06459415182cf1bea16f46588d8d1b8231aa6c6c6af1b1a0bb409b8f6f0d6203148338c8c9b7f1a8c0e18e031b22423435485bd1bde0be417b8cb3054645945b282cf059632c42538c6b0d4a0734038827b0d721abc34790bb1fc63c2c19b8d9316f6304c7148ef502ae36fc69380ed1aba115c34f90251869364625685bd0d323ab25bfc4ad0d3216f47564d8d86ee1a7c0258d8d018945966588e0305461a8c0e1916506722dfc6c886a91fa21ac42de80d91b060a8c35181c31ef61c4c7114f7b8d46070c8338f7b0d3d459635181c31c06364435480d922ca12c42de9145218235da8a2c6a30386380c6c8914519f135a6731869ea28b1a8c1518d910d5203647019165228a12c42de8cb319d61ae43898f711bea0be489e8b7f19622cb615186a30386380c7118c75066e2cb409b9134a28b380c6c886a901b238bc6c186a30386380c6c886a901b242342de91650d5e0dfc77f84b1196633ac35c903f0d4a3c5c6588def1d3a114c5fa8493092a336c89b86a300e21aa406c82a30386354c8a28def05e204dc30e8d6918123d328a2c2a30d46070c70183371b3a3cf28b2c6a30386380c6c886a901b242342de8b7f19620a8c0388cf918d61a3c35c903f0d4a129c8b291450665459635c81d102921a8c03880d90546070c7018cb305f232d46c99165046a1c4c7b88fb91f66424c0219134a2cb37bc35186af22ca349c0768f010d3d459606c82a30d7244340a781491bde1a8c0e1807122ca360c7018c7516fa0ac488583091a5e0bc409b8f2b0d6218740628b471d66419c05886bb167a1a7c0138c6c96fb1abc6098f79165a338c5be91351bfe3bfa6c8c69916fd) (ReplayFast.packedGroup 6 0x114c73b91850d321a9c6938d891e8234d46598bf30c4e1a8c6c98bfd1bae2c6c60c8efd0c3e2ec4330910f0bee302c6c28f551e962dec7908e64a28b05346f781e303ca079c5a886b71d3646142de8d8d0e5a1a7c2258b1f0d6e1a9c69386a3228a09fc8428ccd1f3a15642af83c90d5e40cc805514580ea34d274dcdef03c607940ef81e7029a2d443538e9b0d6e1a642de8d8d228a32cc6cd86b1053e0b2c6c1823720d21abc73b8f9d0d45366e35b86991b1a16f46598d891b2a2f4c6cd9161079e157c1e38b1f1e1145862de9161199a1a8a8b0c5bd1ee6112c5d08f9f226242f46c1904d0d5e41fc18f803122c236128a2ce9b0d6e1a642de8d271b1a45146c48d9517a643b46318d30a1db446c3588d3f0d3216f46c690ed209e157c2ad86af1c9b3dcc69386a31a623a14666910908962e8434f913108563932827c2a30d42347c88d86b10d4e349c7328f3707261a7c82786a2a28b1adc34c85bd22361ac474d8d8d228943b634c8d010665451669386a31bae34c4592914500ea1a7a8a2cf730e5a416489886b91b0640a46fd86ae9d371adc34c85bd1b1a09fc6c48f41196609fc34c85bd1a4e1a8c7558dd7164a364c65980750d3e1cb46838c431bca0bc45d84e4d9afe393272ec0751a612c8e58f86a10d2e43ac83f504b9b0641fa5a8c14d0d6e16f45a886971a4e079c0ef81e503c63634351904b19660c8417c82f717c6366c6ca8b231cba3a6c66a8dd90d7139763518d270d4a054c63a8c6f1cba01d434f4e5d8e5a43ca825c14d0d6e16f45a88d2703ce077c6c6904b0d4a397435c91451d3539763518d2703c6375c0ae904b0d4a05346988e5d0d6e16f45a88d8d1bde01d4876869f089610ac7d686a31bde36340f3814d0d2e1adc2de80750d3e0c2c0ef8e251c023d5c8be8f2c9eaf01ec6ec4f45964a3d125a8cdef03c607940ef81e716a21adc34c85bd1a4e36343518f570d723a0c6c48d9b1d3609fc3528c5502a631d46be918d05f235ec609518da16e37f46744e838d461a646938e829eaf1a8c6f781e303ca077c0f38b510d6e1a64693830b19863d5c659918d209634c488c8cd30d4a04a45af90d11eb13d5e18586b70d3216f46c68d891b3609fc5918d3d18252c8e58f86a10d4636340ae904318ea100c6bd8b231ea243447ab4b518d6e1a646c68b4b16a22d4c60186b906163e446598d9b1bb232e27c8c6b90616397488c8e2b05e20bac17e8f9098071a8c35b86991a4e300c741ccb31d064632601c6b70d3216f46c68d9b1d36421a8c6c6a31a4e32cc5f9904b1a62375c3528b25231a1ae46018c5ea31b44647bb8c770d5e360c6fd4c038bea300c71250178b7a30440518be384fe3622608cce302224332606cc0d1821340e4608d0311852f765ee8be318fd3d3e67180311dfd434626390d0a08b01ec8224bab97561a9a5cacbc317293d7635484c71eb942161e1827f18c6421276dd1551db52ea63478ba8a1230a7c848513ba2763d3a5d8c68f17612eae2178baa9f8b2fac7e24f8f9f1e1ada6fdc3551bf5407e80f90169953069c6544b7d96fa1ada621cc430d71412e82586a298d731ac3514e9b9d361ada7f0cbdd1fc143ae66490ea9e3f3c7c3514e319c621a9a7abcf570d4d45e68bc86a8986f2d0c61b50518be64142899ccb322652e565e38b94a317128c35b5189895a1ada8c3ce1f228d344e0d58d129b533c1c6d48b791825349606d8d250d461a4c0da8f151b1a16f46c44d258d2609fc06d8c970d4606d46928f14993b048c64e5185963e1a828c1c403219146067328fce9713360c6bf8e75059a0cc41588179053a2e228bfcb4304fe0f3c0514b9d96862c7c35084031c66028a8a2c6a3228a2e747d884590d3e349c0da86a300ea34ca5cec6a3228a18943498fad0862357c71250ed8d463ec422c869f1a4e43b26d8c6a31ca63ec422c8f390d3e349c77e8db09ca710c47298cdaa28b06d472f4e939d260cfa5cacb95228a1a828b6cecf22d92d6664781c71ce52c6e2eb85e1183139a6354835b1e292f9e35b862f21fd444e88986a89ae732446b98ee2a1db01d48764cff86e612948ba8cfea0071a940a9900296932d247358be70bae39a25a4c3731cd633fa700c5bd0d4617dc7598c3101de0bdc7ec8e009bf337e4609501981b6185c30f8d830bea420480c901ca16b1a7c21584fb2169342e35481c51d021bec78d4e0198aa1a92792c5c11e49327608d8c9c9ef73dec61c8caf1dc2351c72c8ec111e623c409081171c01303e6078d229cdb1a8c0a98e6c964f2ca45934d8b9b16342a6ffc09d1bfd2d8619b870d06793fb65948fec999312bc35b50e78d420e648734dbd85620a541674dff80f601ac050905696fb18b42aa8f409f671aa40dd8cf898fb2dec5ba82d0a20b316488e8393220a31f2860d11d21813d366318fdaa18331641c8813c9e4330b474250ff8d6e129c87f50098d62289c80451578d4e40e46a0915122ad4246358869f1a3e3cd477b90911f062eb4790514590923ed4423514b8d52036c1ac8d509f8b19b42eb8fc49b7733946dd4f1f9e3e1c3463a4e6d835a3eda8aacc8b192a232c47088fb1a763e948a891550d4d45667658ed1131e3b947d29158995f27dc4f78a0b195d3b6e76d8c8b192a232c47089012292258c6a18ca712be35247678eb91946256c7728ed11cda))))) (q (q (q (ReplayFast.packedGroup 6 0x1a8c837869f21fe18d45ac907f173a3cbc631806b00f61abc6ec8c8719ba0b4473286b11a3e440a5acc69f06b21a8c34a8e3316b22c7c3508b4300d601ec6ff8dd91b063cbc66e86af0d62339c8b3909e96b32c7c350835916a22d0c67d86a519c61a5471986a709ba363420180a916b2124c83b8d271c6a116a5accce30d3e2c7c350835916a22d0c67d86a51b1a3ddc26e84db0d2a2d647ff8c610bc2306466d842319fa3f7422e4c618d2a2c7c3508e330d4a100c5a18d3d18c23cec2188cdb19b2414c21586b1203a40946df86ae9fff3eec6078f3d07da301c33b506f963e1a8435b86951686100c6c684db09ba31bc81a835916a233ec71986a50d4e1a8c07680752212333c8218d3120ee028c35790b120de170c6438635199a39946078cdb17de2fd47ff8b8106621ac482690bb1ec63bda637d03506b22d445a18ca90d4540d60dd8b1f0d421adc34a903518de363426d86b90d4e197c7e08b511686393c0f08c250d4a349473f85e10bae1ac48c0829f178a2f0c87d8d6b0d5d309635c8c6f0d4e197c81a84dd1b1a2d0c35b86950c5e309467b860b1b2931be35c90350d6e2d0c0d48c6f0d4a18bc6c686951f4d31be0e28e4ea06b0d6c81a86b70d4606d43138cb318de1ae426d8b511b1a2c7c350840316861a547bb90651de21a9c8948e05202205f473280a50c5a2f4401b8f410b861aba894cb5116861adc351903520ca1a9c0da8f771de218943138c6f0d72137426d8d8d163e1a842018695225218b431e8e65199a40447a4900f1df6319c71b912717f144a65a88b430d6e1a8c81a90650d4e06d47bb8ef10c4a189c63786b909ba136c6c68b1f0d42100c34a91291ace2df43578f2f1c3239d41668b731eca3a141ec901118cd2df635386b70b862df46668e65197d36c670b86aea06b1adc35286250d7218bc35181b51966363481a84dd0d2a136c6d880e91bae3bf47298f3899ef1adc34a8cf70cee09fc7ff5127859a01ec84a4d2586b6349433b91271de2393a637c6b909ba136c6c68b1f0d421adc34a827f04f6362c3578cb30c4e18942dd8b7d0d463d046c9862f0d4a31bc6d385d70cda44aa637c6b90c5e1a946c986a30bea19e4895d181225631ac0a98c6f1a4e31a28c0d1810d4d45be26e84db16a21adc351862719662c7c3508b430d2a462c1ac8ca90d4e45bc13f827b0d5e16ec82e915f21e21ac47328fc5170206d46138dd51f1e3bf4739516f86b213745a886a3168645bc2f390fd0d621a7c0da8cdd1faa0adc1588edf9d0a40828b7c5bd0d2a2c7c35084030d4645bc5a1835909ba185c6c18e7519d23b7c59481b519753b7e6c1829d19bd45be5a180a9014a16f41ac84dd22de37fa649c0a70de602aa7d3c6b70b7a36526fbc2371bee0a6c7d34e4f86b63dda7d7cfaf1c55343e1638cb89b87370c0e390a49c230ddc3578ce301b63ddc7088d0f215e17d43528f6d19b540567429014989731447b08c951836324462588ff1d86259472788e311f6328c4b08ed51dba3ae46498e571db23b0472c895d1dae3b2c61e89f91d9a411c6b98edf1c9e3b0472c8d4716ce387c4b64b8197021a4c7cc4d75969e2d540359006989b1adc3478c4c977307440688f779eee07d2850d0a11b1135ae35b8ce51ad53a7e6e78dd8a09712148c4870905e231cc2748b51168607d46b181c50d721a9435b8be70c5e2ec41e58ce31fd2412a69ac5bd0d6d3dde5a88f12a1cb347c8724b5196a21a6435b4ff999662f8a753cea7046e3fe25a8c14d16a236346f78f771a6a11627bbc5bd0d6d34d669a869f1eee05340a4814f16a2079c0f281e31b1a37bc74f8bb91aea0ddc3578c110d6e09ec58f86a10d460ddc35783711722422c05190331642318c03d8f471e5e2c8a7a3cb1f0d42136c7a38f0f173e2e4c35e8f851f5a1a948828d0e9a6b1adc7bb814d16a207940f18d8d16ae37bc2de845917222ee458f86a11a6a0f441bd83c5079643ac3538d890cea19cc7a38f851ab534d66f790b10b7a1a8c03a80ed014609fc69a50eb8b7a11645ab8b1f0d420f44875907d1cda1a9283ec6a3092a35dc03a907c9eef36340f18b51029a1adc6f785bd1eee3aec5ab83d10d3e2dfc3518d771cb93dde0f38b51029a07940f18d8d0d6e16f46088b5703be3ddc65990171b2a2f8c5b1908b20962c8485b8ef518261a945b682d1063e33527bbcf770d3e430c3578b51029a1adc5ab85bd03ce07940f18def2102446c13d8d831bfa1ac48458ea31eda0ccc2ec9171214e1a927bbd0c30d5e079488486a2a187079c5a8814d03ca078c6c686b70b7a30446f7845921863ddc34f833306762dd42de911b1b3e1ac435290bd08623e7a74dd07f19ba32c47cf86b0a097412c63b4df99f3a114287dc27b21f52c9e5938c129f4f3e9c6fc4fff8d2a2c7c35085791ffe3e643584b5183ce077c0f281e31b1a37bc0a68b510d4e1adc2de86991d3645147448e7708a64614351827f1b061adc34c85bd1a4e363484984db059a0b2c5b98d33208a01d474286b90d3e0aec32f842b1ed534ce6c186b704fe3ffc6a68d331b2a2ff458d867717123bba849c6b704fe3ffc34c85bd1772349c6c690931ea21ae486886a5176634cc6ca8bd317fa31e458d863b0cee187c7c28c4f0cc236743028c1905e630c47c6914e976709fc03d8bb30599461635b85bd1b1a) (ReplayFast.packedGroup 6 0x2940518f0d1d0a2eb45b68e9a9a9b2e7426f8403168645fc1ad91231c1a06ec6c684251a9a1144089902b170641fa815cb9d0376448c70684251b1a45fc6a68451021e30cc1ad827b206a1abc88d86b12056355a6a6cb9d09be100c5a1835b19c60ddc357827b20fe2e0e7068d8321c6185a8bfd0a906b638d48918e0d037636348bf869f01b62e0c831842509d23fe481a90b71a9a42041bb8d830d5e08dc82a86169a9b2e7470686a308063fe417c845108ba043c0899043218e029460986a516da10c474d4b83973a45fc34f86a30d6e0be48918b83196642a41ad8e351c1a06ec6c68b5101b6331c83184e91b2a36247fc840307fe101481a8d93216e353467d86b90c5e1a9477a90c71b6e3574089845108a610ac61a4cfba15236340dd80db198e418c2749035224638347fc835b19f635841a28cdc99f71ac45ce81bb0d462d44854835b01b633ec3528d631b1a1adc8918e0d1c6a331c8318ff909d240d485b8405080632cc6c48d95214245fc34f82f91cc642fc087904318ea304c6a78bab0d5d42fe5ce86a71f6245c421b843d0926443c2ec8c0f217e188a6a6c0db0d4632cc706816702d23de40a1813d208635348388e7d200e044c5868b1d16822c5466f8b3b08a61a945a2913b1b06347c6f6517f973a1a8c35b82f9196642a41ad8e35224638340dd8d8d16a203b48bf8ef90d62418c2748d951ff22d0c2018ccf1b023334821807517fa337c7168f83196145fe35186b705f232cc854835b224638340dd8d8d198e3edc03a906309d236248bf8e991a9945fe5ce86a31f6e3bf403a80db01da1adc6598d8d16a213a46ca8d891ff2100c3178d4d22fe41c466790430d7242c46658cdf1bb2358c2398c0d181e360c66e8deaa15306ec6478cc786b6036c7bb4e35890a38d45c786af05e2448c6588e0d06b60bb435881bb1b1a331c06d827b1c2e42a2663cb9d090a38d41ad81bb1b1a100c2748c8f01b63dda854c35b01b639d483f8295065642a271ac6990d6d448e35b835b224606ec6c68dff191e31c26ffc0db1eed448e35190350d6e0d6c26f8b43037636348918cb31c6637fc71a85bd1b2937fe14a90b71bfe0b2a71acb9d1b26137c8918cb31c66100c0dd8b431c6a410c17c82f70d6e0d6c6c68cc718261ac466e8b6d16d23ef484580a51b0234540b4869f0d4a357408590f29c6b137c8918cb31c661adc693816b1c6a30dc5ab4cc7973a331c34f84df224632cc71982f920960d6c5a181bb1eee40d435b84db09ba10142018d8d16a2410c6098c2d1d2a05a46a786af0b7a2dfc7318bab065634025d5cb9d205e30b41c98d930d4e2eac68f9139178a13e45e58d83215e0b3483f8e1716ae2cdc15a8035084a2e325e5cb9d053e0e4c5e58f350bda406c83f80a5046a08fc5998b8ca037026401b8ccd1fb2406a5d5cb9d05a22d84886904d16da367435c8f7319ea02942fe8bab19f9353e5ce8c630d3e0e4c3538d4f1d423e74277855b19ae44e468f8cf116c236745cd4e95973a448c17c84df196638cc20181bb1686410c6098cc70d3e0d6c26d840507fe36340548f1f200e3fb466f8b6d1dfa1a9479d8d8305a2337468f8dec998f2e7426f9123196638cc5a186b709ba100c6c68075198e333c61b86af0b8614dc8985123a06a1adc1ad84df0376363486b86b1224609fc1388e331fd209ec31e86af1d4214dc6f290671d0a3a52891cb9d06b606ec81a90d70d62412c3538b431eee1adc26d84df09ba100c6c68b5118fa448c63b8ccf01d21a7c8608c332042375c7428efd1d0e3f4c851909f1c9a029427e8b6f1a213f4e0748dd71dfa108c227842b1832443c7e98f8718a53a1e3158e871fc139365ce8ccf2146384c86380a5089a024479d4c77973a1adc82586a7224613742018d8d16862d4426f835b037640d486b86b118ee16f46668bfd0666347c7c38c7d09b610141ff8e4d18a611446718c37211636dc7ce8c6300ea3a145b786a50d3e34441c984fd212237b2629c6a71a4e314c6988dd7028601d477e869f1e7a10ac6704e4d9b0614dc83f86af19c639345ab4c7783760d6c63e8d8d05e231dc7508eb51b06183c357907f215339348545123973a06ec5a184df06b631f481a90d70d6213742018d8d16a2448c1788c771d423ad46c1860f0d5e3e9c83f8f411c2e39346718e78a2472e7486b86b1168616f419991231b2a3d0468f8ccf01d22f3434f8d31218244e2891cb9d0b7a0ccc6ca8f411a3e2f3489180751af244e2891cc371a62349c73c5139963e2e746318e8522723cda825cb9d06b62d0c0dd8f77206a1adc26d84df09ba100c6c68b51195243fc35c86a50c5e3fa482585bd216e36547a08cb322463e1c19d83330d62064414e8dd51f6e375c34f8d2701d211647088e78a09731dc750904b1b0636c263ecc7d052a0b2c19f8dff9b0631da638c69918e1440e185835506753a7e74f86b8990f2c7c4304b9d963e1a825accbed1dfd2dc62678b709bdb1ac421f84311f06398c6f64ea185e23dbc75050ff838a3dda675c27f19d541be3478e249d3f3a7c65c4c5798ae329a7f9cd8d09d145be0dc835b19f131be7618ca712123afc47d4dbb87b20f846dd8e64a06b2d0c5a8903506b231bc35181b519f645bc3524c6f83762c7c350903506b22d445a186b70d2a31bc67d86a50d4e36342018e331fe6)) (q (ReplayFast.packedGroup 6 0x1a7c0738d96a073387c81c50a588a606d4865516da05e329e71a8f369a7734e469d8ca712be3b547698ca312b63b5c8b64edf95120acc5434f819a6e3e0435c4c23a1521adc6118edf038242a435b8b431a9a42942de869f01da01d47db9063090a462417c8cb30d6e3fe46ca8ff318e637746c986a51b8a377c3538c43200d3b7e0e086b71dbe4294820869e9dbf1adc8548c238d32308a61bcd611c352d361ac8dfea14b1a8c8528b4b169a09dc03d82f9186e07048358edf16ad429634c8d4d0d462d0c2428ff30d4a16f48549189214a38cc6ba81c11d421abc62d82951d7a3ff47228dfd05a5316e6a68b43090a3fcc35285bd215246248528e331aea37140e08db718263bd48639007006e11446938c5b1a521a9c843906118d534a68c48b431a52132c16686b9041a345a750cd4d0d462d0c2428ff30d4a16f48549189214a38cc6ba8dc51d423e747fe8c131dea431c6908d931afa421c6a58ddf0d4e042c35c8d2922ea39dc6bf8cf49a432d0c6a68ff30d4a3ff480390c71aea304c6e281c11b2a3d046598bcd1a421ae41aa8d7f2006415c71e86170d4e084c33981c1199e0cec86b8bbf1b761ac2690ccb30d4a37140e08ddf099634847188dd701de37327fecd4d16863fcc3528d7503820a5469e8ebd0d7239141698d830c32185c33f8d95196619cc19a4e339fe61a940e0918904f609c47198fe91ff21abc7508ffd18260a5475e8335067e19cc1aa913f1d69316e6e28b6b02d2316a81cd0390d492eee85386b0994b34ec6524edf9dbe1a8a6facc1b22a12d565438d1d058635d27b3c27f04f63d9c3574ceb996633aa6eec6a31fe6377478f4c439a52310a5a9c6a316a62d546fa4ff39fe642a45dd4f5d853e43ea7f9cff31eba133c2638e6f21313d767ae8ff32316441c35b8cb3038240d48bc8bbb1a0a1a9c88186b906aa36f48228cbb02ba43bc14e8e429ebb462c88386b7196607048548bbb1eba341488186a70d720d5487a8cc31c862d4c80a4ff3a3163fcc6548cb6a207131c35384cf0d72070435b8d83196616f430b8dfd0ce6440a84cc6b906aa2d0c6e286b72316070484c8cc9058a33542de8d94999333246c58d3d06aa1adc8868e851f7a2dc42de82f91bfa0cfa84cc6b906aa2d0c8c581c11b7a41141aa8dbd1992362c7de9099053a2dc25ddc6a9231631ca70ece1d19b62fc477b8bbb1e612dc66e28ef50d4a39bc5b88b269bf3170c6fc50018bf244525cfcd831ce932363538e3519192e46353845108b22e445cf90011e792e7e5cf8bb70d793ed67da8f5a98970d5c0e68f769bc332cc68c8efd1bc1321e6438c4aa30346045ce4d73990e35ca88ed11d1739460e8c18b9ca16b42d45ce5157990e455a58fcb1f21cd3ed67da8b9ca107420c5ce509d963e42727e5cb1f1f953b6e5ce8c871db545565ce8c8722a93b8e6438ee2987f321c61f517b990e45ea8a8cc8722a132466438c90992b321c64a4db99b722e726a2cd451739381e7038b9ca147428c5ce4e49963e3922739ce7317393d8e7b18b9ca0172c7c8054f0f963e3c3a81dd03b17393ea67d48b9c9f7f2c7c7df4ba7974e2e726cccd9917393c9e7938b9c9cff39fc5ce4e979d2e2e72732ce65173935b658f8d6c9acb2c7c6b24d5b9ab62e7268dcd1b173934ae58f8d2a9b7f15d45ce4cf199e22e7279bcb1f1e6d2e361cc8b9c9fb315dc5ce502f8ae62e72853c39317392cce1c88b9c964310045ce4f2f87fa2e7263ec3ab1739333e2028b9c9a9b100c5ce4e0d8e6e2e726d0c3a9173937961ee8b9ca1630f545ce517f87da2e7271ac3e11739368e58f8da29e232c7c7884d199ba21a8a75fcb1f1e1d42e65ce8bc1178a347c2bb8cf121712cb65968450994b328c65289091d7e3b02654c0db16a2131c26786a70d720d646544dbb973a2c7c3578c6300ea1a7c1c98dbb1e6d415e6ba90569a1f0c7c6874cc9a1522e7466484851a31448e0dc8cc698e307140d48dfe9d273a4c1994f878d46375c19d8f871dfa064479e4d8d853a0be419950a9890a42a2806cb1f1a6204f4631900ca1531adc8548d8d18e22e74891869f08062d0c71a917f014601d4351517f8376448c34f917f1b1a42c43658d271a6138d65ce835b168606ec891869f080645fc71a8d8d04ee09c481a8de51b4238348588d271a6138367bc8cbaa2472e7426f8403168645fc1ad8e35224638340dd8b511a9a333c1bb86af04f631f47bb9081186e422c6c18f2f046e08d411f8b211666185c19986b10bc6176414e90a718261a948178fd9021e2e32667cb9d1a9a137c2018b4322fe42a41ad8e35224638340dd8d8d16a23ddc667827b18fa1a8c6df8d27084610ac0a18d311bae410c742807b1dfa063c5b682cd1b06084467a90c71d363ce26dfcb9d04f6137c2018b4306b638346c68b5108a2117408782e105be36fc70b9035196233143588f871df63e7a667c6a30d5e45fc1ad91231c1a333c13f903522361ac429b9066999f2e7435790a906b62d0c0dd8f771a9a137c201917f1c6a448c7068d8d16a231f46678d271936108c21581431a62375c8218e8500f63bf40c786a721ee1ac45b68fd1059a347c6c191390ab6419a5b6c6a71c1a2db46ec82bb014a1ae40898fb1163245aa87bc29f19ba0cfc87b8ea919ea0aec7e64ccf973a3834228845d021e044c66790c11866) (q (ReplayFast.packedGroup 6 0x2f240e68b4c9df31aa463886a6979340bc32e86b70d1219dc2eb85e118461aa471a8bc918e23f3a5e4cc230d52323c6ff4edd9c6a3cda633cc670d52308c35150e98d3e44542fa900116862ea46db8be521d23062633cc6715c61a9c35181bb21523b741ad80db1bfe2ed464786b9188a199c576868b179137861a9860122292f263538e35178e2f2467885e70cee37847394edd9dba3be40e686b920261a3c35b4ef98d52308c35150139dba404c0e286a918461a8a809d0130d52308c35150138d4e38d476e9013178e2f246788c2f1786073464786b90cce3be428c85210a36147c7998f6506b60a7c7a48d231f963cdc6038baf168638346318f0b1ee2431413f86af19c63e2c35b4ef98d4e3b740e686b90cce323c8548e3520262f1c5e48cf1185e2f0c35181b91f8e3be47e58f371686318c7068cbb05f239a477a86b71f7244443574ef98d462e34853851d0d3e3be475186b69bc337846858fda9dbb3b743548c230d453b7689186a29ab31aa46ac8f769caf2d346d24b959a722e547b08c9511b232648a089631cae3b6460d8c911a122404637895f1daa3b7475c8ecd17922f0c7c08d4922b230f476d8ec5118623045ee8e5502123b246b988f3193a23c2809c6a31846070435490130d72036c81f4ba99e5e1a7c1b990b50b7a12c45d450138d46308c35481c1185e036c80980ed00ea41045a98cb305f2341c35b8b13193e1a3c258906ca0271a8c61186a901b630bc34f901306e636da809d013178e2f2467886a30d3e429c75f8c230d520d6c06d81c121fe1a9c3338fb3029a331c6478def17ca34ac79783cd0d6e16f45d4d001175239dc7c14d2b8d46308c35480db06b63ecc6f781c1029a43fc3538a9311b2263c81889bf12a634ac4178be11abe445435b4be58d3e429c27d842b1c252f865e48bc31f022e545f08be51882350464350e98846396a809c6a318461aa46178bc7179233c463386a7202643a41ad81c118c63e347158e351ada1a7c0768d3118ea38a418e8efd060a361c6468c8f198d361e35c81cd1b0d43a663386a71c6a318c3518c2303822d0c5da86b90cce308c35481c106b63ecc86981311f8e31d2633c6a318461aa40e081c5198d404e35b86a30382308c354901316862ed435c86671c1a38d46318c2f0b7a1a3c633835b1f66363486990ff1bde401c6468f491ee609ec5d786af0a6e43a2633c1c118461aa45da86b90d1e39fc6339011198d404e63186a30382404c853869f01da34c465986b71cc2198c3498e7e9cc31a8c7309152a0272f245e18bc71f95454e61186a90d72070406d903e9cc31a8c61186a906b607046318c2f178e363466380db1dea323c7308b13200e3ee45a9827f0d5e03b429b85c122a539867308efd2025342e34f8c63214e3cda6b9c8d91ae5342647088e311b234248a84d2b944a2a4c69589bf1a1625b46da88c11a561aa48678b430d4606d44848b8d178e2f246788f1b1cd2312c8ae8f771fe605ec3539189194d312e48485ed1bde32cc46088c3088610ec5a181b5171a2f1c5e48cf118960bdc35c86b7207241bc7518b3f1cc62ef45cc86af0d3e3ea48848e0d1e6d3c6e35186a9036a242478d8c631e6e38d43538dc90266444a78dc6a30d5206d44848cbb1a6205ec0998f1a9a57308c35150cf8d4606d44848b8d178e2f246788bc31d7e433c63186a702a607146958c75025a3d6a685c6a912122e345e38bc919e22f0c1ad8d0b16863afc8678c6320c61a9a685c6a30d5206d478a8f77207a04cc0bf86a718ea38d46318f36a0c71a8c0d681531212418c6854db59b6a254c3518909171a2f1c5e48cf11d96054c0d690491d7e39848a450498d4624244a98db51d9606b40a98b8d178e2f246788bc3168645246118e0d0d52444c79b81c5209238d47da4db58d4624245e38bc9178623646da86a7219e2d0c0e086a318462c7e354814d1cd136d635188d9121230bc5e38bc9035a36d46318b1f1686315c736869f084a428c8634c579846460c1ad86a8a293254c5ca8f61192a451c46588e1120245244b18d391a863b4c76c8ecb18ae257c6a48ecf1d723b347d288fb0d4606b40a98b8d188e2f1c5e48cf117863e04617882f2062306c8a8907b1da2256c61e8ee51d8a39547648991219e44e45a18c750266308c7344ecb972a3d8464a914711962384480914912c634e46a18ed31db22e346238bc7179233c45e18f810d4e263c71a90cf18de3b7479b895f1d7238346a48ecd105e3b2c8188c1b187a45447628ca51fe93b9e7608ec312be352476791591d7230f48238a1d1dce35cc6558e591caa351c4fa8cac96af1a8c854916ea0271a8c61186a9210607146464f5388ca3d4a6a6cb431a9a3c527a9cc8f098a3d4c332901298871a7c78181fd1e8a304a6efc55f1cc937164708900a1bf0d6c19982f1209a185a707c6b90d1e0d6c0da8f7720de323c8908e0ea1b703b403a8d8102fa31d26d9cdb321b533a606d8d8319d132066a48ed712d6256c8189155194531c61ad8c709cc336847308c6318e93b367668c8121be27da6eec4a70d4a31ce0e68dfe9fe71aa40d3903ca313318c0998c74a0c704cc63a4ef985da3be2867cb8d1f952cd659a90ce9da33b2c76889911dca32944ad4da58d52308c3514b4f969e0a748774d03918623046818da4962336746478b109b2f) (ReplayFast.packedGroup 6 0x1a9c32f868b191e16f431286270c5e18b431586a51cca07347e28c4d1f9d39467d58e50a2c703cc8b14c8999122fa475150d9974206ec86c4ef79a3e0a7c77b4fd79dbe3f5a684c1b31bb2376c0ae8c74992332446844fab984626fa5d0c6a91847308c3514f3b95c62b3c7c98f3b1c722e847d5508d8d5206d48464ecf9d9e3ae276acc992282258c6a18ed512da257c70f8ec311963712644cdef1d46322430c4c21984202a25a8cc631cb5378e3588619053e2e7a70acf731cee357a7ddc42b1909443e6478e77214a357c5ae86b9038e443a64bc693037636cc7518b9f192e0cc414f86770d623eec5ae8e630d3e41043514b2d88fe2cb2854c35b215205347d94cb583563a3c7bb4c4d8bea187a7b3d07718ea34c40bf82f91ece18cc6268cb51c7e1ae41df8d3d1fda02a26d2c6a31b4a45be611916f0d5136966d281351c2a32cc6f18b511fd612c41e58e9c96a338546598feb16a23fcc099813b026a37bc6f18b970c8e129c31f8e471a32375c35186a518c601d40a9869f16660d6c81f913321c6434c35c8e091d4611dc8878cbd1b06118460c908117e2384a6f1c4250d3e41043514b979fd63a745cb814d0b7a37bc22c8e1519662d447f98133027604d41ad91331c7a438c78990d30d4634c468c8dd72082064c34f8d231e7a2ccc6f190b11bca1194357827b211633a40be8e8b0d4a1a4c86b8e1c9c2b0d6c7f5814d0b7a2d447f98133026a37bc3518e150962363c34f8f1321a635bc3578dd306fe109c23984711ce23a4435c903f1aa21a9403a8fb7171a336c21f907716221a4c7a98c0d22fd3a463478e909adf053425885bd1b1e1a7c7f581351ade2e3635183cf1d5a41026b7c35b026a3fac869813b029a12c42de8d8f0d3e35bc2f68b8d0d462d447f98133027237bc349868f0d7240fc6a8910b0d4a0f2c03a8fb704f633cc0188b2d20ee3c0c6218c0d166a35fc7944e158d460d6c0a685bd16a23fcc09a8def1c2a1ae46ee903f0d4a448c34f8b33084a378c7d88c110d5e10fc2188c491b5601ac23b8ced20a237dc3585123826a3fcc5a886a31c2a1ae481f86a5229605341ad8ddd1fd6434c89185bd026604ec6f79109208201d47db86af05f241dc7f08be30d26442c7bc8ce318222cb4213847308e23d4c6068b1122ff45fc61b4be38b7a2f8c7168df92052109c7b44e1586b604d47f586a321a6448c0a685bd16a23fcc099813b027237bc3478e150d5e2cfc358829f1d621a7c7db8efd03262f9c3528b5321b63c1c13f8fe31fbe41d2758c68f167e1ac414f85bd084a3ac41bb8f0108ae1a945a9903d1e0e3a2c6d68dcb1b3a3bea783c6b11b062d941678f0716f241e270ac35b1bde442434f8e150d620a7c87d4e15884a2ccc2f690011cc638527f5c14d0b7a3fcc6f786a31fd636bc68f829f19a23c4435890b11bca17b471a868f215a40047488b3f0a6a14e423b86af096a12dc2598ced1722414425891249c6b3fac6d7829f0d6217b46688d1f1e2238d48728c63053a0a541ad86a3029a16f45a88ff3026a37bc35c8ddd207e1a946338ff722963e8c5e48f7919c630445968425181a1a7c70d911e9fef3fdc8414daf9fd60d6c3518ff3026604ec09c81351b5e1a4c3478d8d066e1ae48858b510d461a3c35c903f0d4a0d6c6ee85bd224644347428e23182631d413d8f67165e2c4435784271d6230446364daf9fd60d6c2de8ff3026604ec09c81351bde36bc6c18b9f059e09fc6868ff11e0e1a945bc8b531a0d36be7f586a3026a3fcc0a69123191e0d6c2de8b511bde36bc7458c0108ea372c2f6846f0bca3f9c6ce81950d621a9479e90fb207e3bf43578f7d17922e927f5c35b19661a8c2de8b511fe604cc09d813520823c4c698869f191e318c0358feb16663b7468f8bcf1f7e0ccc3498ea51b0638ba7f9c0db1b49319e3518efd06ae06ec8548bc998c631d40998fb2a13706ac81e516d8d5206ac81e4edd9dba45b484d4c2f985e1aa41ad8bc8985f308c3514bc98d462f2461186a897932f2461786a318ce1ac40da8ff31e2a06d463386b121ae036c8178bc3178e3ddc87f8c8f0d4e39cc7a6900a9e2b2d0c78a903521ad3fce35b8b511bde1a8c0da8bc9185e319c35890d70c4a2f0c5e380db18e637fc7f986b9191e3bc48c085d70bea41ba5e4cc2f0d46319c35881c118461aa486b8c710d4e31cc5e486b8985f1a8c0e086a3185e1ae46398c230d5130be5498cb315c61adc4a986a318ce289c3588c2f18460a7c17c86a9137e3bac77c8aed1ac236747bf8bd917aa2f5c50a9139105e036c6ff903d21f62ed458f8b13191e1a9c4c78c450d5e3edc347869f17ce37a44b685f5172a24247588fcea2731a8c35b8cb318461aa463386b12272445c85551398d46308c06d86a89eff1a8c61186a91efe1a9c0e28dfe9eff319c35886a31df2358457686b71966308c3548ae31efe2d0c8648ff31e2a3ddc81f898f188a1a3c5f39139222e42aa89cc96d0d46308c35481cb0292053c6ce8c2f05f23bac4df8a9312a6319c51386b1105e431c5898ef51f6e1a7c89c8909172a28548118bdb161e399c6ae51398d4630bc5e18b33026644e478f4f7f9c6a319c35886a30d6e32cc61186a9185e0a7c06d90fb0d5e1a3c7bf8b131f6e35b434f4b1385f2055c0b48b129eff1adc2588f7e9df332cc61186a91df2)))) (q (q (ReplayFast.packedGroup 6 0x12c46e88bcd0abe36fc6c48f59223a410434f4f598962348c5a1918321960f2c5d84bcd9fd62f3435282ed0d623d4c7ac898f12da254c7f9903b1ec20ba41758d03228e3694484914112c6350c8b48d39162e2e5c7b78a011a463e2471586af1f2e320c6c18d3515263a5c4658c2f1cca30546138f931686460c6a690d321963c4c6fd88d9026204a488a88e11bae23c44808c6f202223ec4af8aed19463524622895b22863b944f98ec9140e39546578a891dbe45cc33d8e2121d13e4e7f582ed0d62348c74b8d649ba315643168f40972f348c7a982f119d242b25e6cff31fd6348c2528e9705da1ac435b85bd0c5e1a3c7a08dc5179a2e5c73282f11ea637445a18d649ba316f431784a50d1e3d046e284d51846432c7898d77176237446eb83bd02fe3e4a856cd3521593fce7f986b6a15b432c8564ff38d463fcc3538f190d721a3c2588feb0b7a0bb43588f531eb21a9464a8dc517d237bc88a83d116b53d6662a81311d013c6635186b70d4e3c646f7830b036639c40948f591b9e0bb435881310b7a38247f58faf16ee0ce4349912f1e263a5c6988dfd0d5e2d0c6b2807b1a3639025bbce0916ee0a746098dd905fa37845c34f198d4e39c470481b31e313ebe3538e71061606cc7d74feb8d6e0cb41938cb3096216f47f586a71b861ae43478d951d1e37fa6e1c4b11fd61a9c6e1832d198d3fae2de84b1065a0c9c6598feb0ab23ae478b86a50c5a31cc35c4feba0763d847f582ed0d6216f42588a25121230ac1978aed12a634e4196831d170a0cac1938cb305e2376c78b8d891b261d6454986b91c7234dc7258cb90d4a25ac70f86a3230e232c17c914112c6350c75b8ffb1d1e263c8b48ecd1aa242a46f781310252236447888e111fe23ec6378ca312be256c6a48ee521de309c0358c1518ea311c0b08e51226943be67486b90b7a12c46ec90ef227a3cac6c186af0c3a0dfc6e9900517ea3bfa7fdc32d198d32e635c8c2f17e2305465c8c271bb20be43514ddb9856399417686b10b7a0cb4195832719660bc413f8ddb0d721a3c7fd86a5185e420c8268d649f673ecc5cf8ea29bb732cc35185bd09620cb419382f11bb61a3c7fd8d950d4a1a045f88e5f1c49376e1978aed1c72392c7f582ed0d622a4c2b08a010d5e40ec4848c2b12a60cb4195832705f233a487c903f227a1a946138e1f19e230546238ddb079e44726edcf611846236464c88cb11c224048a08963207e25ac69b8acf05da289434f90891bb6382c8a88d3b1d8e44d45638d97068e04dc71d511da23a368475f4feb8d6e36943538feb05da1ac2615cc2b0b7a1ada615cc2b065a0c741938cb30d6e157c7488c7d0d4e12c478b8d891b263a3c3ac81291d3d31f681d8f611d2237bc35b855f18fa30ac5e18bc1178a0cbc57689531a720cb418e8b8506560c9c65982f105da42e4703813b21c635bc6c78129026e1ac45128acf1de6242425888d911e236e474584f91e2e36245498c991daa314435790391b261d6447f896311961ae471c8ec31da623846148d371c96257c47d8ec71946256c76b8ecf1d9a2cd465c8cc1057e0af46ec900518ca2cac7a2861d1c16069428a8d73131e28547284b358abe31f46598ef309f21a7c5e28bc3178236e43578b351856384c89e803118b93a468b786a2a09b2d0c6a6904d1bde42b2745cc7d1b7e32cc27b8ef30abe1ada840cce921013fae7f586b69b8b16f43478ffa9fd73fcc5f48feb1b8a1a940d98ce90d46452c65a86b919d216f46f784a7222a17b434785f51d163a447f48f41165a360c60883d120fd308e611908ca21f443c5d04c97992e2e82854d0a9174132d665a8ba09c1f383c5d04b5796ae2e82639cc73174135666118d589bbb37745d04fab9f563b9a5cfcb9f174136ce6d98ba09ea70d6c5d04c7198e22e828b6cc2322d9426e5d08c232135437e86f8ba09a773eac69d4e8f9d1e2e82624cc49174142968528ba09bff37fc5d04e939d262e82663ccc717412ee65dc8ba0990f3eac6434b1181b62e825c6c0db1741455e7d591569ef73eac7bd4fb398463eca8a5cc23229543468688ba09a27344c5d05019a0322e8276dcfab1db545968b28ba0987f3eac61f503f984640fa72acfab1ca930ee7d58c3a988b2b8c6224ca19f56328288dd11b1741445e88b8ba09c0f308c70350c998464322869d0d3174133e66118cf89a7f34fc5d04b5d96ba2e8262acc551741323e6478ba0a02340445d04ef19de22e82725cae31c953b867d58ee09d3b3a745d04e8198463a0273ace751741397e72f8ba09aa7308c6a94d2f9a5e2e826a8cc2319f139c60e38ba09adf053c5d04d8f82922e8270ec1b5174133a606d8ba0a117072c5d04e1383ba2e825f8c1cd174138ee6118e3a9e33308c78c4e0986ae2e82871c14d17413c4e6118f12966706ec5d04e4786b62e82710c29d05f238825cbc5590c6a3d027f9d16f0d453fae1ad8ba09b8b2e840e281b31bfd378e6598f170eb23ab27b9cba11ee6378a75cc5590c6a3c5a5f4cba1029a45bc3514c958c5e12a47a04d0f8652343a8b1cd2322c5410682086a29db3348c63a4ed39f563b4c76c4eb79f563adc76c4b179f562c5c76c4c8b991632527b0cf6119293b3e7d58ecea2d33eac8b451439f56450a626ccb31a61348e0dc8ba09eef2e846ce8f7721a206546914fc59742) (ReplayFast.packedGroup 6 0x33a48a590411bde1ae434f8c8520b2383a62acc5522ee3a025a4cb330d4e16f42588b491d1e39c48478d9496932ccc35381b3198d2cce59986a316921abc1bf86b70962170c72385611d5e3fac74b8b432192434c6ac90cb219a3c946bb8d1917e62fd46c48eff0d2614dc8704d199a321abc2e190a52196443c86a8f870d622fec5ff4e9796921abc1bf86b70962170c7238eaf1fd63a5c58890412152331c865869f08a63eec6bb8bbb1a32443e3498db3221e38925a4c6a31a46391c5a486b71d5e3fac2de84b11a3e44cc71e8da10d620a7c86a8e930d2636226d0c69f1c8e1adc1b984b10b7a36847578feb216a42745a190c91d761a9481f86b90d1e385275dc69f1d7612c47d88b211e5e42d41b9901f086e10f46e385d9205a43546aa86930ced40b62ec8b211e5e1a7c853902d1e6214d41af8d5b0d7a11ac60e4e3d9c8e37bc67c51339fd6391c8998eaf0d6e2d2434f8e3d096216f468f83731b42438c5c68b431ee20a7c35890b5214e3cdc6ef8f130bb2417c352909b207e434c8658ba90d71417e82f8e8d0c2a18cc7a04f138d6e3fac7578e4716921a7c71e84b10b7a347c5c68f71053e1ac485a90e31ee20a7c3588b431fd6391c89986b706e612c42de8eaf21a63c4c86590cd214a35dc5d8906b1a32375c35c8b25032637ec79e8bfb21653dc65a186b71c8e12c42de8eaf1fd60ccc19f8e931ee21a4c6f88f41068a432c65a8fc50d712e367238da11d5e3fac84e86b1053e2e3487d50e3a1c603a4864900c9c7b369435b4d1f9a3e38f4349833296931a8c6918eaf208138f668f8e3d1d263622816c4a50d622c84797869f216a40b284ed09d17753c160768f049d5f3abc1e78cb30d6e3abc2af855916923d7c35c8dc50d4a30bc8418e489ebf33a43518b491a3e32cc35b84b10b7a0a7c3588f5f0d3e03b4757829516663fac1e38f0f18b23d8c6f78b33207e1a947238c230d3e03b42b086af04fe331c1e883bf1f6e01d401890d120ee39dc7b38c431c7e3e0c6bf86411d453abe5a48d1f19661a8c35b84b10b7a0a7c3588eaf1ebe384c6b78d8f1c8e343c61188d920763d845998de30d7240fc3528e1f1196238475c896b06622bb471c8e4b1a6e3c5c6c982f9052a289418f8a93159e369448482f712a6354c5dc90d1131e382c8a88c290bc63a2c75b8c47210637cc7874eb79a723b5475b8c9912023b0c4af8d491d9e3b346508faa9be71a942588a15188e145c6f98f431e46112c1e94e0b8d72382c8448dd918c93d7e6d08f5e9d5f384c6f78b330d461adc25885bd1bc61ae4687903f12d6254c69c8da5121240ec7b08cb31c8e308c46c8ed51d6e32643528e1f119623844808ec312be35247678ecd16920cc45768e391c963c5c6c482f9052a0a7c51286b1063e347c5498acf05ee354c868898f22863abc7358cff206e456c72a4eaf8d722ee45908f2f1ade363c6f7896b1a723d8446c8ed51d6e32643528e1f119623844808ec312be35247678ecd0c6638e47258d371b2628943588a930b7a12c41e58e9d08a639dc1dd8437092610f47c18eaf1e4e32848a88e0b211231946ecce431bb22d1c7954f27959e3b1c79d8ac917ea18447934e13a2de1a8a687c6b7096216f46598f171b26378c5a48d0f1c262d5a5a4c6a3169245ba7d5cfab1d8e45347e14b4999661adc25885bd1c8e2d243498d891ff215843578ea71ce92d2635186b7096216f46f78d7721c62d246598e4716663fac5b08d9d1a26371435c910b21f236246748cc7221a388c8688dc11d0a09ec6c190770d5e3cf46e9837f1dfe42945fa9136a1f333a47238b3321f20d146634d13a1c637bc35b84b10b7a391c3528d131c262fc435c8ceb1bc61a3c16591171b061ac41e891309a272ccc6634b4999661a8c35b84b10b7a391c6d28b331fd645bc6f78d7716922d84689819503321ae409f8dc51bc61a3c6e88c590d4a377c61790831be2368a5a4c6a30d6e12c42de8feb196645bc6f78d771c8e0be434983211b1236547fc85610ab2157c6ef8e8f196a1abc5a18ea705aa2d243528c2f02a6420c60a8b6b1b4635946138c591b512d262de84b10d2636547478d931c8e2fa46e28b490d72342434f4bbb8666446c68f8bba9ebf429c7874c3f9b3a197c19b4bbb97763c3a6efc5591bbd3fae7f586a29aab36743308d54985330a481b8c3f1d8d33fe69b8cff1f762cc46148f5e9fd733a47f58f531a6a3fcc72b86a5094a2f3435c8d23219635dc5c78dd71a621abc6fe8b251bf53fce7f9903b1ec2395c3528e1f1196461c252896b179a38e435c82ed0d623d4c5678a2505d6348c7f582f10d6e36942de86931212254c5498aed228234e44b18e4b1a863b4c6968b4323063cbc5908d4d1aa62364094898f11c223c48b4890118de23ec766895f194635244ad8ee50796354c4c78d231e2634dc86690a5087a10dc7578e511d8e2b245638c290c220d0c3018bf50672351477b4d2d9a463d4c696813119f134b617686b10d6e16f472b86a51ea6348c7f582f11a5a1abc1bf85610a6e33c2696cfeb1a461adc6988bcd0d721a4c6968dd7164a3a145a58c1f223a347c7cd913c983f3fac69190410d3d33c674b84a50d620f4c7cd9041076a0ec41d98c2321961a7c85a8cf1183d395e5e686b91a462fc472b4bcd8d6e1a3c7f582ed0d623d4c6918d3505e2)) (q (ReplayFast.packedGroup 6 0x1adc3478e390d262bb47258b331a4638747048c7312d6254c69c914b131e2c5c353903b1ec236944848ce91846236476a91691d9a1a948b78def1c8e37747d8843f08622a4c5678e1f1a6e20bc178860d1f06442c6c68ac90d62289c7e48ec71eba3b6c3578a1506ee301480f4fb39c3a38245998ce904fe3ecc3578d231f3a1adc2ad914b0d4e155473290291bba45bc74e8d271bde391c6118ccd1a7a31cc3528cc7191e44dc34f80751db236048208c4d20ee0be464b8f77181e3fb46b08cdb1c7e1ac43208f6ca26f38747048b3319d209fc7d986af1a463e7435b855b22961a9c2aa8e65205237748b78def1c8e308c6668c730d4a331c647901f22ea303c89b848d1fde19ac6724fb3966633a47d0869f1c3a38247ae8a250d622a4c13f8d2318e61a9470f914b0d4e40ec7b088cb230e25ac4a98d39131e2c5c8b78def0d6e37747238d37105e36946118909159e23646668ed511c210c421f9169120231bc766895f19023ecc34786450d2638e45768e4b1cc630647ba8d4116623b1c7718e509f67348c5998ce91c3a382463986a50d6e37748b78def1c8e308c666843f1eba1ac42188f831f421a7c69e8fb31d460a746bf90af1d0a30827d0cb332211391e2de86b69db301d40768ed89c3b1adc35c8e1d0d1e16f47238fa121be3f94659904121ae1a7c35890cb04fe09ec70186aea1971ae470e86b70d1e3e8486f8fe51966410434f8ce91c8e432c86b86b1222a41642fa8cc7191e45bc8548b330b7a34fc80c90d917d62fdc8b886a5200e36dc5a850199c3a1adc67490cb222a1a7c34785bd1d46406485786a5200e318c5f28e5b1abd437e70e8ce91c8e432c35b85bd05f209dc14e90de9fcb387435c86b719d2391c865868f1fca38942fa8cbd1b8a1a948b6898f12a642a446c8b33105e40c464586a71b4a242476a916912da326481d8c1b19222404637895f1a92450c4fc8d39162e3b34663908b1f422bb4622916f152616f468e8c7f186245ec651895b1dca3b2472a904722a22304681817b20123edc6b4504792a633a4723916d131e311435390a911b22ccc41790311916326481d8c1b19222404637895f1a92450c8238d39162e3b348bd8ca312b63b947648e5513ea30e47708d471cb21ae43478ea31ade3b04478914d024a2d4c85e827b1ef640a450050bd8d721a3c35790bd1dd131fe35388d91a8231fc6b99151187534765448d1d0cfa35d413f8f3e9fcb1adc70e8ce91c8e1ae46e286a522da1a9c6d289092076263c8188fa115da311485488d921962ccc4178a930d1e16f44a982f11b1a3f945f78d9d1b0618642fc8d5f1a8231046438a871a3a0b246ba4d9d8d722a4c7d08e1d15da311435b8dc50d4a25b46748e4722da1a9c6d2890917de36747f2869f05e2363486590a916661a3c2de9081185e1abc13d8f5d1ee642dc80386b11abe3c745a84d9d9c8e38741788d8d19d245b44c7895321522364599882f2062322c76a91690d4e326481d8c1b19222404637895f1a92450c4fc8d39162e3b3486586b71b3a448461f8d6105ee2d54358900122ad30be5f786b91f4238745768c451fca391c1788d8d0d6e37146638c8f0d1e16f46748c2f1e7e33bc2ad909520b530be723869f210238747d082f11b1a33a4352916d131e254c85488d9166620bc8188c8b0d6e1a9c6d289091daa45a481d8c1b185e2bb46228cc7191e432c54986b90d1e364c315862d1a8236646b98ec91caa2e9c3588fd7053e39d25d3c69f17ee429c5d34fd799d2391c352916d131e25b44a986a721522364599882f2062322c64c903b183632444808c6f12be35248a18d39162e3b3470e90cb0d6e16f43588fd722363bd45898d0705ee35745a98c351bcd2fbe35c8fa11c3a2bb46228fe50d3e391c1788d8d19d21adc6e286a522da263c4b689530d4e42a446c8b33105e40c46458c992076306c648890118de257c6a491431a722c5c6d289091daa45a47668c2f198e323c865916f15261a3c2de8c310bc62fbc5f6917b0d62328c88d8d61053e3d744ad8d9d0d5e3b941bb8ec91d3a115c72a8fd7218e3bd458990971e7e3bfc6b88d930c5a2e7c5b28d5d1b3202847148b8b1671425e35c827f0c86156c84b8cdc9fcb391c70e82f11b1a33a435b8dc50d4a45b44c7895321522364599882f2062322c3538da512123b548b4896d193240ec60d8c91120231bc4af8d49228627e469c8b171d9a331c549868f0b7a01d4076916322123edc7f290db1b2245ec0be817b1a3a09fc19b8ca31926230479f916512b6338c8a8862b1b063b945ac8c3a9f4338746638c8f19d2391c86590a916661adc35c868f0b7a3e846e286a51de231c473f86a70d620bb47ae86af1f32175c2f08db31efa3f3c5d190b11bca115c1bb837d06de36dc34f8e7b21ba3bb27ccce470d6e1ae470e868f1f42331c6e286a51de239fc3588f5d0d5e0a7c63886a7191e33a486586771c4a3e647ec85f5059e31ec8c08e651f8e3edc34f8f1d204d3e8670e8ce91c8e432c66390a90d6e1a3c2de86250ce63e848568e250d3e360c2fa8f1d21022d7422b4ee39ec2387c46588e111f6328c4ad8ee51dc6389c4b54ee9a08e3ba451386b113fe3114549912d2012305a7f2c06f1fc92cce59986b69ebb33a47ae4b3396661a9c5f484b10d46391c5a48cb30b7a315435281b319f2) (q (ReplayFast.packedGroup 4 0x348c63986a51c3e461c46588e1120231bc4af8c81228627e44b58d39162e3b346ee8e471f66322434f90411d5a1a4c5768a9319663c5c6638c8f1db23bf47f082f91b0601d48b78def1a6e3f247bc8c1b22aa41cc7a78c1122a2328c24c8bf512b63cec7728c3a9b072ccc6748c890d3e44243578fb31c3a382469186b71bba391c6638d83205214dc6de82710d623c14176829f1d5a1a4c6e04c899f662ccc6918e1d1c1231cc3528e1f22961a9c81d8f611196461c4b589531a72263c58b8cc7191e45bc6f78ce90d6e37747238d37105e2a4c6d28c231912242446c8fb11b06238476a843f169e42046de890118de45a47e48e9d22ea390c4af8ecd1836349c6a0806b190245446b98eab189a41dc8a186931e2e27e4576849918763cea644ca93159e3ecc5998d231c3a382463986a51c3e452c353903b1ec2232c8c3896b12a634e44c78b17198e323c8b78def19d21adc6ee8e471a6e20bc6d28c23121223647d888e11daa10c421f890118de45a4644895f1d9a1a3c3498c811c722bb48a18e4b13f23e0c30e8cdb17be30246058d411eea3cf47718ec7092230ec40b8df499b72ccc6918e1d1c1231cc352916f1bde391c35b8ddd1f6210fc6748cdb203e338c1bb86af1eba3e8462486b118c601ec03590a71cc613ec848913c9f07) (ReplayFast.packedGroup 2 0x1a8c6c18b3319d2322434f91090d5e01d48b18fb322de37bc70e8e091a461adc6ee8e471db241040768cb31d5a378c78b86931b26452c15882951a5e0c2488586b11e56440409b8f95200a3acc2768b3d1e9e31b28a5cb331c3a452c4c786a720763d844a986b71b4a24246748e091846236476a9169105e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000100000000101002000000000021010002000000000100200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000100000000101002000000000021010002000000000100200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000100000000101002000000000021010002000000000100200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 56, 97, 112, 120, 125, 169, 180, 188, 224, 241] 0x2000100000000101002000000000021010002000000000100200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 60 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 59) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 59 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have heq : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using heq⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 62 ≠ false
    have hv : Q7.OrbitH7.ext p d 62 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 90 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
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
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
