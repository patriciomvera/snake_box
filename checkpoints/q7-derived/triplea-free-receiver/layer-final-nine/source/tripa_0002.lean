import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x820e41a829) (leaf 0xbed7623a)) (leaf 0x17e2dc59837))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x64048)) (.fork (leaf 0x1aa2744c895) (leaf 0x1468dc))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0x12b8a6)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x1f23d46c879)) (.fork (leaf 0x12621c42883) (leaf 0x12f6574ac))) (.fork (.fork (leaf 0xca13424845) (leaf 0xd85a9248)) (leaf 0x118a2f))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x19231444885)) (.fork (leaf 0x1be27c4b88f) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x105e04262)) (leaf 0x1fa3746a89d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x107109) (leaf 0x1fa3e47a875)) (.fork (leaf 0xfa1d43685d) (leaf 0x126645274))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x121892)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x13a2540e815)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x12e8ac)) (leaf 0x1c236464899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x19626c4788b) (leaf 0x13b66f280))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xe1dbc24e)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0xb4561234)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0xf21dc33837) (leaf 0x10e615266)) (leaf 0x1d639c71863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 4 2 (by decide))⟩,(up h 91 [89, 95, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 11 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 79 [75, 71, 111] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 24 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 3 (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 62 [58, 54, 46] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 108 [112, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 14 2 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 1 2 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 59 [60, 51, 27] (by decide)),(inc h 26 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102201401802002802) (leaf 0x1e23bc768b1)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xc4d82302)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x5209404805)) (.fork (leaf 0x16e2644b887) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xf4de2258)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x10911b) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x13466127c))) (.fork (.fork (leaf 0xce12423807) (leaf 0xdd5b3364)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x108133) (leaf 0x1c2374688cd)) (.fork (leaf 0x16e29c43827) (leaf 0x158900))) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x109e0c416)) (leaf 0x1151df))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0880f) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1021fc2f83f) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x1021041c831) (leaf 0xd2d9e244)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0xda0b41580d) (leaf 0xa213424845)) (.fork (leaf 0x1ba2744d895) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xff5f725e)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe3bc6f8bf)) (.fork (leaf 0x1a62cc4a893) (leaf 0x145683286))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0xe8dca252)) (leaf 0x1de37c6788f))) (.fork (.fork (.fork (leaf 0xee0fc1b827) (leaf 0xba56d2d8)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0xf21dc34859) (leaf 0x11462126a)) (leaf 0x1f23a473869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 34, 66] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 5 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 19 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 12 0 4 (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(prev h 12 7 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 3 (by decide)),(cycle h [102, 104, 110, 112] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(pinD h 63 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(prev h 25 5 (by decide))⟩,(bitC h 46 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 71] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 64] (by decide)),(inc h 9 7 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 54] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 22 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 127 [119, 111, 95] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(inc h 16 2 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 59] (by decide)),(prev h 2 7 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(up h 60 [59, 52, 44] (by decide)),(inc h 28 5 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x103103) (leaf 0x1fe3c47786f)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x11de34270))) (.fork (.fork (leaf 0x7e0ec1581b) (leaf 0xc1d7c23c)) (leaf 0x1ee2fc5b897))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15369f53c))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xf1ddc3b6)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x14a22442805) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0xca13422805) (leaf 0xdb5af35c)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x17a2ec5a8b3)) (.fork (leaf 0x1c62cc51883) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xda1942682d) (leaf 0x132834)) (leaf 0x1fe3846f8cf))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x1021041f839) (leaf 0x122894)) (leaf 0x1fa3045e89d))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xf21a41c829)) (.fork (leaf 0x1b62744d88b) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xda19431825) (leaf 0xfc5f125c)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e07c0d80f) (leaf 0x1fe3ec778df)) (.fork (leaf 0x11318d) (leaf 0x1428d4))) (.fork (.fork (leaf 0x19a1342280d) (leaf 0xe5dc4250)) (leaf 0x1da374668c5))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x11b886)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x1021e43b875) (leaf 0x111e1c268)) (leaf 0x3d0760e81ca31052064))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 1 (by decide)),(up h 119 [120, 127, 55] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 13] (by decide)),(inc h 5 1 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 18 6 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 66 [68, 82, 2] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 12 3 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,⟨(up h 81 [89, 65, 113] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 111 [112, 103, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 64] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [20, 28, 52, 60] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(inc h 21 6 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 31] (by decide)),(up h 127 [125, 119, 111] (by decide))⟩,⟨(bitC h 5 1 3 (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 38 [34, 6, 102] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [98, 110, 118] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 64] (by decide)),(inc h 27 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x400788ec1d034058070)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x12363f272))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x120890)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x11e22c0780b)) (.fork (leaf 0x1b22644b895) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x1ba1742681d) (leaf 0xf75e73cc)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x1fa3d47687d)) (.fork (leaf 0x19222442809) (leaf 0x13766727e))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xdfdb824c)) (leaf 0x38c3986b0ce19031c61086))) (.fork (.fork (.fork (leaf 0x16a1d41a833) (leaf 0xb155b2b4)) (.fork (leaf 0x1e230458891) (leaf 0x2bf))) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x10c611266)) (leaf 0x400708de1b834050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x12d653278))) (.fork (.fork (leaf 0x18220420821) (leaf 0xd4da2342)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1ca38c32863)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xf21a432829) (leaf 0x102dfe260)) (leaf 0x1fa3846e8d5)))) (.fork (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x4e01c)) (.fork (leaf 0x13a2644a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xec5d1254)) (leaf 0x1e2384688c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0xbc571238)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0x1021e434859) (leaf 0x116e2626c)) (leaf 0x1f63bc758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(low h 120 [118, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 14, 110] (by decide)),(prev h 20 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(up h 126 [122, 118, 62] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(inc h 13 5 (by decide))⟩,(low h 99 [100, 97, 103, 107, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 58, 90] (by decide)),(prev h 0 3 (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(inc h 26 3 (by decide))⟩,(low h 112 [111, 110, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 32 [16, 64, 96] (by decide)),(prev h 10 4 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 23 5 (by decide))⟩,(up h 110 [112, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 17 2 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 3 4 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [64, 52, 44] (by decide)),(inc h 29 3 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x7e0ec1982b) (leaf 0xc0d7a2f2)) (leaf 0x16e2cc4b837))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0xf3)) (.fork (leaf 0x13225442815) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xf0dda256)) (leaf 0x1b235469895)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x18a22442883) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xaa12422805) (leaf 0x12581a)) (leaf 0x1822f458841))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x1b23244c889)) (.fork (leaf 0x1c62cc528a3) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x106e06262)) (leaf 0x1fe3846f8db))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x127e48276))) (.fork (.fork (leaf 0x10613f) (leaf 0xce595242)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x620b414825)) (.fork (leaf 0x13a26c4988b) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xfb5ef25c)) (leaf 0x1c23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x13a24446885) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xda14426845) (leaf 0xe3dc024e)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0xb5d642c6)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x10fe18268)) (leaf 0x1d2394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 21] (by decide)),(prev h 4 6 (by decide))⟩,(up h 91 [89, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(inc h 18 4 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 66 [65, 68, 98] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 24 6 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 34 2 (by decide))⟩⟩,⟨⟨(bitC h 30 0 2 (by decide)),(inc h 8 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [18, 20, 22, 24] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 21 4 (by decide))⟩,(up h 108 [112, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 54] (by decide)),(inc h 14 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(prev h 1 5 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(inc h 27 3 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c03803) (leaf 0x1e23b4748d1)) (.fork (leaf 0x1021f43d86d) (leaf 0x12163b272))) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xc758730c)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x5a09406805)) (.fork (leaf 0x1ae2644b817) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x12d82a)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x13222443885) (leaf 0x13f84e))) (.fork (.fork (leaf 0xa212423845) (leaf 0xdedb624c)) (leaf 0x1ca35462885))) (.fork (.fork (.fork (leaf 0xea0d419825) (leaf 0x119802)) (.fork (leaf 0x17e2c45788f) (leaf 0x2b7))) (.fork (.fork (leaf 0xf21d432835) (leaf 0x10ae0e41a)) (leaf 0x1c237c6c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x12c651278))) (.fork (.fork (leaf 0x18220420839) (leaf 0xd3da0246)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xfa1b42e84d)) (.fork (leaf 0x1ba2f44e895) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xf21a433849) (leaf 0x1308b0)) (leaf 0x1fa3746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1a626c49883) (leaf 0x1448d8))) (.fork (.fork (leaf 0xa213424811) (leaf 0xeadce252)) (leaf 0x1c2344668c9))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xbb56f238)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0x1f22043c875) (leaf 0x11562326a)) (leaf 0x1f23c474869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 35] (by decide)),(up h 120 [118, 116, 104] (by decide))⟩,⟨(up h 62 [61, 64, 54] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 6 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 68 [67, 66, 76] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 40] (by decide)),(inc h 13 3 (by decide))⟩,(up h 98 [106, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 58] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(prev h 25 7 (by decide))⟩,(up h 112 [111, 108, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [28, 64, 96] (by decide)),(inc h 10 2 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(cycle h [38, 46, 54, 62] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 110 [109, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 8] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 3 2 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 64, 124] (by decide)),(inc h 28 7 (by decide))⟩,(up h 116 [120, 124, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1131ef)) (.fork (leaf 0x1f61f43d83b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x760cc1581b) (leaf 0xc3d8023c)) (leaf 0x1ee2dc4b837))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16e2644b893) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xf3de0258)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x3105209411822042804) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x107145) (leaf 0xdc5b1360)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x1660ec19823) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x1161a5) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1de1fc37867) (leaf 0x108e0a412)) (leaf 0x1c237c4f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fe3e47b877)) (.fork (leaf 0x1fe2043f87b) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1021041f821) (leaf 0xd1d9c244)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xf21dc1c837)) (.fork (leaf 0x17626c4981b) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xde1a433863) (leaf 0x12f8ae)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x240280300400420780c010) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x16224447889) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xe75c7250)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0xb85692d0)) (leaf 0x17a2d452895)) (.fork (.fork (leaf 0x1021e43b869) (leaf 0x11361f26a)) (leaf 0x1ee3bc738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(bitC h 54 1 3 (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 13] (by decide)),(inc h 5 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 19 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(prev h 12 5 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 89] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 55 [51, 63, 119] (by decide)),(prev h 25 3 (by decide))⟩,(up h 111 [112, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 63 [64, 61, 127] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 64] (by decide)),(inc h 9 5 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 16 [15, 12, 8, 32, 48, 80] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 15 6 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(prev h 2 3 (by decide))⟩,(up h 90 [94, 82, 74] (by decide))⟩,⟨⟨(up h 60 [59, 64, 52] (by decide)),(inc h 28 3 (by decide))⟩,(up h 115 [113, 119, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a404805) (leaf 0x400788ee1d83a068070)) (.fork (leaf 0x1021f43a85d) (leaf 0x124e42274))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xcad8e240)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x13e23c0f80f)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x10aa13) (leaf 0xf85e93d0)) (leaf 0x1f23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1fa3b46e8bd)) (.fork (leaf 0x113189) (leaf 0x1408d0))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xe0dba24c)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xea0d412815) (leaf 0xb355f2bc)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x10d613266)) (leaf 0x400708de1b8360680a0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x1f23dc74879)) (.fork (leaf 0x1021fc3c841) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3004004107c0f01c030) (leaf 0xd65a5348)) (leaf 0x37c3f85f8ba16c2b84f03e))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x1021f43c875)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0xde1b435863) (leaf 0x1318b2)) (leaf 0x1fa3846e89d)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x5d03a)) (.fork (leaf 0x16a2744a893) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xba15429815) (leaf 0xeddd4254)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xbdd742e6)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1f22043c859) (leaf 0x118e2a26c)) (leaf 0x1fa3c4768eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 68] (by decide)),(low h 120 [119, 118, 116, 128, 104, 56] (by decide))⟩,⟨(up h 62 [64, 58, 46] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 7 5 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 20 5 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 126 [118, 110, 94] (by decide))⟩,⟨(bitC h 3 1 3 (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 13 7 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 58] (by decide)),(prev h 0 7 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(inc h 26 5 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 64 [63, 60, 32] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 64, 96] (by decide)),(prev h 10 7 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(cycle h [58, 60, 62, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 110 [112, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 3 7 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [64, 44, 124] (by decide)),(inc h 29 7 (by decide))⟩,(up h 118 [117, 120, 126] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xf20e41a829) (leaf 0xbfd7823a)) (leaf 0x1ee2dc598a7))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x78070)) (.fork (leaf 0x16a2644a885) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xf05d9256)) (leaf 0x1b2354698c5)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x12621441803) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xd95ab248)) (leaf 0x1822fc5e841))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x19a31446885)) (.fork (leaf 0x1c629c528a3) (leaf 0x15587a))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0x106605262)) (leaf 0x1ba3344e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x13b846))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xcd593242)) (leaf 0x1fa3045e8bb))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x13a26c0e81b)) (.fork (leaf 0x17627c4e89b) (leaf 0x14d8ea))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xfadee25c)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x13a23445885) (leaf 0x13be704de))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xe2dbe24e)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0xb4d622c2)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x1348b8)) (leaf 0x1d638c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 4 4 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(filled h 55 (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(inc h 18 3 (by decide))⟩,(up h 106 [105, 108, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 11 6 (by decide))⟩,(up h 96 [95, 94, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(inc h 24 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(inc h 8 3 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 21 3 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(inc h 14 4 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(prev h 1 3 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 113 [117, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1e23bc748b1)) (.fork (leaf 0x104a07) (leaf 0x139842))) (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xc6585308)) (leaf 0x17a2ec5589b))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x11221404805)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0xf55e3258)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x14e23c44887) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x18e12423807) (leaf 0x12689c)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x1fa3b46e8cd)) (.fork (leaf 0x1762ac5182b) (leaf 0x2b3))) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x10a60d418)) (leaf 0x1c237c6e8d9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0xfe1ec3b83f) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x123816)) (leaf 0x1822fc5b89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xf21a42c849)) (.fork (leaf 0x17a2744d88d) (leaf 0x151872))) (.fork (.fork (leaf 0xee19c31827) (leaf 0x1005f925e)) (leaf 0x1fa3846e8db)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1a625c49883) (leaf 0x146685286))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xe9dcc252)) (leaf 0x1e2344678c9))) (.fork (.fork (.fork (leaf 0x16e1dc1f837) (leaf 0x11c888)) (leaf 0x1ea2d452895)) (.fork (.fork (leaf 0x1021e43a869) (leaf 0x114e2226a)) (leaf 0x1e23a4728c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 120 [119, 116, 88] (by decide))⟩,⟨(conC h 1 (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 6 3 (by decide))⟩,(up h 93 [94, 85, 77] (by decide))⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 19 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 67 [68, 71, 83] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(prev h 25 6 (by decide))⟩,(up h 112 [111, 110, 108] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 63 [61, 59, 31] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(cycle h [36, 44, 52, 60] (by decide))⟩,⟨(up h 78 [77, 70, 94] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(inc h 22 7 (by decide))⟩,(up h 110 [109, 112, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 16 4 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 59, 91] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩,⟨⟨(up h 60 [58, 64, 52] (by decide)),(inc h 28 6 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10b103) (leaf 0x1fe3bc7386f)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11e635270))) (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0xc2d7e23c)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x13e2644b893) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xf61742d853) (leaf 0x12c8a8)) (leaf 0x1be3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x14a23442805) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xca15422805) (leaf 0xdbdb035e)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x1ca2d452885) (leaf 0x188f0a612))) (.fork (.fork (leaf 0x1da1f43682d) (leaf 0x108609264)) (leaf 0x1fe3846f89f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1021fc3d86f) (leaf 0x12964b494))) (.fork (.fork (leaf 0x820fc18821) (leaf 0xd0d9a244)) (leaf 0x3783f05e8ba1682b04e03c))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1762744d81b) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xea19431825) (leaf 0xfcdf225c)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1fe3ec6f87f)) (.fork (leaf 0x19e2bc4780f) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xe65c5250)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x7e0dc19827) (leaf 0xb7d68236)) (leaf 0x1ea2d459895)) (.fork (.fork (leaf 0xf21dc3a839) (leaf 0x1358ba)) (leaf 0x1ee3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 5 (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 93] (by decide)),(inc h 5 3 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 66 [70, 82, 2] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(prev h 12 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 82 [90, 66, 114] (by decide)),(prev h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 22, 118] (by decide)),(inc h 25 2 (by decide))⟩,(up h 111 [112, 127, 79] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 63 [64, 61, 55] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 16] (by decide)),(inc h 9 3 (by decide))⟩,(low h 94 [93, 90, 86, 78, 126, 30] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 21 7 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 127 [125, 111, 63] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 15 4 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 19] (by decide)),(inc h 2 2 (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩,⟨⟨(up h 60 [59, 58, 28] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5204404805) (leaf 0x400788ee1d834058070)) (.fork (leaf 0xfa1ec3685d) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xc9d8c240)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd20e414825) (leaf 0xda1341680d)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1be1fc2f85b) (leaf 0xf7de83ce)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e815) (leaf 0x1fa3d46e87d)) (.fork (leaf 0x19226444809) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3203405009211822008) (leaf 0xe05b924c)) (leaf 0x19231444849))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xb255d2b8)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x10ce12266)) (leaf 0x3846f0dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0x1f23dc7a879)) (.fork (leaf 0x1021fc3e879) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xd5da4346)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x1d638c35863)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x1538f6))) (.fork (.fork (leaf 0xf21a424829) (leaf 0x103e00260)) (leaf 0x1fa3846e8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x5a034)) (.fork (leaf 0x16a2644a893) (leaf 0x1458da))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xecdd23a2)) (leaf 0x1e238468851))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0xbcd722e2)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0x1f22043c869) (leaf 0x117e2826c)) (leaf 0x1de3ac718ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 8, 20] (by decide)),(low h 120 [119, 118, 128, 104, 88, 56] (by decide))⟩,⟨(up h 62 [61, 54, 46] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(inc h 7 3 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 52] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 111] (by decide)),(prev h 20 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 78] (by decide)),(up h 126 [122, 110, 62] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 52, 4, 100] (by decide)),(inc h 13 6 (by decide))⟩,(up h 100 [98, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(prev h 0 5 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 26 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 64 [63, 62, 60] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 10 6 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 23 7 (by decide))⟩,(up h 110 [112, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(prev h 17 3 (by decide))⟩,(up h 104 [112, 120, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(prev h 3 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 60 [64, 52, 124] (by decide)),(inc h 29 5 (by decide))⟩,(up h 117 [119, 113, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2042082102202402803003) (leaf 0x1fe3c4778cf)) (.fork (leaf 0xfe1f43d85b) (leaf 0x1388c0))) (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x11e80c)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x7e07c)) (.fork (leaf 0x16a2744a885) (leaf 0x1478de))) (.fork (.fork (leaf 0xf21642b849) (leaf 0xf15db256)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x18a23444885) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x18a12422805) (leaf 0xdadae24a)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1c62cc538a3) (leaf 0x15687c))) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x107607262)) (leaf 0x1fe3846f8d7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x128649490))) (.fork (.fork (leaf 0x10ca17) (leaf 0xcf597242)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x720dc14827)) (.fork (leaf 0x13a26c4981b) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xfbdf025c)) (leaf 0x1b23244c859)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fe3ec7b8df)) (.fork (leaf 0x13a2344280d) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xba1442680d) (leaf 0x1288a0)) (leaf 0x1a23346288d))) (.fork (.fork (.fork (leaf 0x7e0e41b833) (leaf 0xb6d662ca)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x105177) (leaf 0x110e1a268)) (leaf 0x1ea394718c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [3, 5, 9, 17, 33, 65] (by decide)),(up h 119 [120, 127, 103] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 61] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 60] (by decide)),(inc h 18 5 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 66 [68, 70, 98] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(inc h 12 2 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 24 7 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(inc h 8 7 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [19, 20, 27, 28] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 21 5 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 127 [125, 123, 111] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [104, 98, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 31] (by decide)),(prev h 1 7 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(bitC h 58 0 2 (by decide)),(inc h 27 5 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1e23b4688b1)) (.fork (leaf 0x1fa2043e87b) (leaf 0x12263d272))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xc8589310)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0x620a413825) (leaf 0x11e21c07807)) (.fork (leaf 0x16e25c43817) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0xf6de625a)) (leaf 0x1f23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0740d80d) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x19226444885) (leaf 0x13666527e))) (.fork (.fork (leaf 0xb214424809) (leaf 0xdf5b724c)) (leaf 0x1131c5))) (.fork (.fork (.fork (leaf 0xea0d419815) (leaf 0xb0559232)) (.fork (leaf 0x1de2fc5788f) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ea1e43a835) (leaf 0x1338b6)) (leaf 0x400708dc1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0a813) (leaf 0x1161f7)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x18210418821) (leaf 0xd45a1340)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1ba2744a81d) (leaf 0x1528f4))) (.fork (.fork (leaf 0xd219c24829) (leaf 0x101dfc260)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x42004)) (.fork (leaf 0x1a62cc49883) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x107151) (leaf 0x12a824)) (leaf 0x1e2384688cd))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xbbd70238)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x13683c)) (leaf 0x1de3b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(up h 62 [61, 64, 126] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 6 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 24] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(inc h 20 2 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 46] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(inc h 13 4 (by decide))⟩,(bitC h 33 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 58] (by decide)),(inc h 0 1 (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 58 [60, 26, 122] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 112 [110, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 25, 41] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(prev h 10 3 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 36, 20] (by decide)),(inc h 23 3 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(bitC h 39 0 3 (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 112, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 3 3 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1e23bc768e9)) (.fork (leaf 0xfe1ec3583b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xc458123c)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x2a04c02803)) (.fork (leaf 0x16e27c4c897) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb614c2581b) (leaf 0xf45e1258)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x3105209411021441004) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xdcdb2362)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0x2642c8390360680cc11012) (leaf 0x1c2364688c9)) (.fork (leaf 0x16e2bc53827) (leaf 0x18c711620))) (.fork (.fork (leaf 0x108a0f) (leaf 0x10960b414)) (leaf 0x1fe37c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0440780b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x1021fc3785f) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x1822042083f) (leaf 0xd259d244)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0x1021e420839)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x150870))) (.fork (.fork (leaf 0xd219c31847) (leaf 0xfe5f525e)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1fe3dc6f87f)) (.fork (leaf 0x1a626c4a893) (leaf 0x1438d6))) (.fork (.fork (leaf 0xa213c2580f) (leaf 0x129822)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0xb956b2d4)) (leaf 0x17a2d452835)) (.fork (.fork (leaf 0x1021e43b839) (leaf 0x113e2026a)) (leaf 0x1f23c4748e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 120 [119, 118, 116] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 5 6 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 13] (by decide)),(inc h 19 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(prev h 12 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(low h 25 [26, 27, 17, 9, 57, 89] (by decide)),(cycle h [100, 104, 108, 112] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 25 4 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 71] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 64, 96] (by decide)),(inc h 9 6 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(cycle h [28, 32, 60, 64] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(inc h 22 3 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 127 [123, 111, 63] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 7] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(prev h 2 5 (by decide))⟩,(up h 90 [94, 82, 26] (by decide))⟩,⟨⟨(up h 60 [59, 64, 28] (by decide)),(inc h 28 4 (by decide))⟩,(up h 116 [115, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x1021f43685d) (leaf 0x125643274))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0xcbd90240)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x19e23c2780f)) (.fork (leaf 0x3605009912c25044018) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xf8dea3d2)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740a80d) (leaf 0x1fa3b45e87d)) (.fork (leaf 0x13623c4688b) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x12781e)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0x11a884)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x10de14266)) (leaf 0x1d639471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x1f23d4748d9)) (.fork (leaf 0x3004004087e0f81c030040) (leaf 0x12ee5627a))) (.fork (.fork (leaf 0x2002083e0780e018020) (leaf 0xd75a7248)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1021fc3e87b)) (.fork (leaf 0x17e27c4d88f) (leaf 0x1548f8))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x105603262)) (leaf 0x1fa3746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x43)) (.fork (leaf 0x13a2644a885) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea15429815) (leaf 0xeedd63aa)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0xf21041c837) (leaf 0x11d88a)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1378be)) (leaf 0x1fa3c4768e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(inc h 7 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(prev h 20 6 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 78] (by decide)),(up h 126 [118, 94, 62] (by decide))⟩,⟨(up h 69 [70, 71, 77] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 26 6 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(up h 124 [122, 116, 108] (by decide))⟩,⟨(low h 64 [63, 62, 56, 48, 32, 128] (by decide)),(inc h 36 2 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 64] (by decide)),(inc h 11 2 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(cycle h [61, 62, 63, 64] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 24 3 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 10] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 60] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 118 [120, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1fa3c47686d)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xf21041c835) (leaf 0xbf57723a)) (leaf 0x16e2cc53897))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x6604c)) (.fork (leaf 0x13a2644a815) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xefdd8256)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x14624c42883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xd8daa248)) (leaf 0x1822fc5e8b1))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x13a25446885)) (.fork (leaf 0x1be2fc4f88f) (leaf 0x181efc5f6))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x105e04406)) (leaf 0x1fa3746689d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x126e46274))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xccd92242)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x16e25c1b817)) (.fork (leaf 0x13e2744d893) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xfa5ed25c)) (leaf 0x1c236464859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x13be70280))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xe25bd24e)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xb45612c0)) (leaf 0x16a2cc51893)) (.fork (.fork (leaf 0xf21dc2b837) (leaf 0x10e615428)) (leaf 0x1ce38c51863))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 4 3 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(inc h 18 2 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(inc h 11 5 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 79 [71, 95, 111] (by decide)),(prev h 59 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(prev h 24 4 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 8 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 21 2 (by decide))⟩,(up h 108 [112, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 14 3 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 1 2 (by decide))⟩,(up h 89 [90, 81, 73] (by decide))⟩,⟨⟨(up h 59 [60, 43, 27] (by decide)),(prev h 26 7 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1e23bc748d1)) (.fork (leaf 0xf61ac2d83b) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xc5d84306)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x9211404805)) (.fork (leaf 0x1ae2644b887) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xf4de23c2)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x110a1f)) (.fork (leaf 0x12e23c44887) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0x12681c)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x10a133) (leaf 0x1e23b4688cd)) (.fork (leaf 0x1ce2dc53827) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0xfa1e43a855) (leaf 0x10a60d264)) (leaf 0x116a2b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x1fe3dc738b7)) (.fork (leaf 0x1fe2043f83f) (leaf 0x12b64f278))) (.fork (.fork (leaf 0x1821041c831) (leaf 0xd2d9e33a)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x19231c24847)) (.fork (leaf 0x13a26c4a81d) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xffdf825e)) (leaf 0x1c23746d8cd)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1a626c4b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xe95cb252)) (leaf 0x1c2344678c9))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x11c808)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x1f21e43b859) (leaf 0x114621440)) (leaf 0x1f23c4748e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 120 [119, 116, 104] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(prev h 6 2 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 19 5 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 4 (by decide)),(cycle h [102, 104, 118, 120] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 42] (by decide)),(inc h 25 6 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 123 [127, 115, 91] (by decide))⟩,⟨(up h 63 [64, 31, 127] (by decide)),(inc h 35 2 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(prev h 9 7 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 22 6 (by decide))⟩,(up h 110 [109, 112, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 16 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 44, 124] (by decide)),(prev h 28 5 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x107103) (leaf 0x1fe3bc7586f)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11de34466))) (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xc257d23c)) (leaf 0x17e2dc4b837))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1aa2d44a885) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1b21e42c849) (leaf 0xf25dd3b8)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x18a29446885) (leaf 0x13e84c))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xdbdb024a)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x1fa3d45e8b5)) (.fork (leaf 0x16a29451885) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1328b4)) (leaf 0x1c237c6785f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a07406805) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1821041f839) (leaf 0xd0599244)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x720dc1a833)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14f86e))) (.fork (.fork (leaf 0xea19431845) (leaf 0xfc5f13e0)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x15e2444780f) (leaf 0x14167b284))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0xe5dc4386)) (leaf 0x1ba3346288d))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xb7567236)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0xf21dc3a869) (leaf 0x13583a)) (leaf 0x1de3a4738e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(bitC h 0 0 3 (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 5 2 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 74 [66, 90, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 108] (by decide)),(prev h 18 7 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 66 [70, 82, 98] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 12 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(cycle h [90, 94, 122, 126] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 111 [112, 103, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 38] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(inc h 9 2 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 21 6 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 71 [72, 87, 7] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(prev h 15 3 (by decide))⟩,(up h 102 [98, 110, 70] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(inc h 2 1 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 60 [59, 58, 52] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 115 [116, 113, 119] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404807) (leaf 0x400788ee1d034058070)) (.fork (leaf 0x1fa1f43d875) (leaf 0x13a844))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xc958b240)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0xd20c414825) (leaf 0xba1340e80d)) (.fork (leaf 0x1b22644b889) (leaf 0x14b866))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xf7de825a)) (leaf 0x1c23646a8c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fa3d46e8bd)) (.fork (leaf 0x19226448889) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xdfdb836e)) (leaf 0x1131c7))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xb1d5c2b6)) (.fork (leaf 0x1e230458831) (leaf 0x63e))) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x10c611420)) (leaf 0x400708de1b836050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x300400410780e018020) (leaf 0xd55a3344)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x1ce38c33863)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x153876))) (.fork (.fork (leaf 0xd219424829) (leaf 0x1035ff260)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x54028)) (.fork (leaf 0x13225449885) (leaf 0x14585a))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0xecdd2254)) (leaf 0x1e238468891))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xbc5712e0)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x11762726c)) (leaf 0x1de3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 20, 36] (by decide)),(low h 120 [119, 116, 128, 104, 88, 56] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 7 2 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 52] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 20 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 126 [122, 110, 94] (by decide))⟩,⟨(up h 68 [72, 76, 100] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(prev h 13 5 (by decide))⟩,(bitC h 34 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(prev h 0 4 (by decide))⟩,⟨(up h 88 [96, 120, 24] (by decide)),(finish h)⟩⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(prev h 26 3 (by decide))⟩,(low h 112 [111, 110, 108, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(low h 32 [30, 28, 24, 16, 64, 96] (by decide)),(prev h 10 5 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 23 6 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(filled h 19 (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(inc h 17 3 (by decide))⟩,(up h 104 [112, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 3 4 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 4 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1e23bc7386f)) (.fork (leaf 0xfe1f43d86b) (leaf 0x138840))) (.fork (.fork (leaf 0x7e0ec1981b) (leaf 0xc157b2f4)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x7c078)) (.fork (leaf 0x1aa2d44c895) (leaf 0x14785e))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf0dda3b2)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b807) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x14a23444885) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xca12422805) (leaf 0x12589a)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1c629451883) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x106e0640a)) (leaf 0x1c237c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x960ac0780b) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x128649276))) (.fork (.fork (leaf 0x10813f) (leaf 0xced96242)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x720d414825)) (.fork (leaf 0x1762744d893) (leaf 0x14e86c))) (.fork (.fork (leaf 0xd219431825) (leaf 0xfb5ef3dc)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x19a27446885) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xe45c124e)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0xb65652c8)) (leaf 0x3643c85d0b616628849032)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x110619268)) (leaf 0x1da394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 119 [120, 115, 55] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 13] (by decide)),(prev h 4 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 18 4 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 75] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 66 [68, 70, 82] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 24 6 (by decide))⟩,(up h 111 [112, 109, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 21, 37] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(inc h 8 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(cycle h [18, 20, 26, 28] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(prev h 21 4 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(inc h 14 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(prev h 1 6 (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(inc h 27 4 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1e23b4748b1)) (.fork (leaf 0x1021f43d85d) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xc7d8830e)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x9a11406805)) (.fork (leaf 0x16e27c4b817) (leaf 0x14a864))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x12d8aa)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x13224444885) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xb212422809) (leaf 0xdedb636a)) (leaf 0x3883906a0cc18a30842044))) (.fork (.fork (.fork (leaf 0x16a0d419825) (leaf 0x119882)) (.fork (leaf 0x1de2c45788f) (leaf 0x2b9))) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x133836)) (leaf 0x1c23746c8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x1141f7)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x10210418821) (leaf 0xd45a1246)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1aa34c2a853)) (.fork (leaf 0x17a2744a81d) (leaf 0x152874))) (.fork (.fork (leaf 0xf21a433829) (leaf 0x1015fb260)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1a62cc4d893) (leaf 0x148689288))) (.fork (.fork (leaf 0x2a0340380600a213826010) (leaf 0xeb5cf252)) (leaf 0x1e2344668c9))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xbb56f2dc)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x115623444)) (leaf 0x1e23a464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(up h 62 [61, 64, 46] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 6 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(up h 68 [66, 72, 76] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(prev h 13 3 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 90] (by decide)),(pinD h 0 1 (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 112 [110, 108, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(inc h 10 3 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 23 2 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(low h 40 [39, 38, 48, 56, 8, 104] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 3 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(prev h 28 7 (by decide))⟩,(up h 116 [120, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x114a27)) (.fork (leaf 0xfe1ec3585b) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xf60ec1982b) (leaf 0xc3d802fe)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x13225c49817) (leaf 0x148860))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf3de03be)) (leaf 0x1be35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x3105209411821441004) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xdcdb224a)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x1a2334648c5)) (.fork (leaf 0x16e29c51827) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x2dc3b83806f0d41982702e) (leaf 0x10960b264)) (leaf 0x1fe37c6d85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1fe2043f877) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1821041f821) (leaf 0xd1d9c336)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0xee1a433863) (leaf 0xfddf425e)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x109121) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x1a625c4a893) (leaf 0x143856))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe7dc8250)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0xee0dc19827) (leaf 0xb8d6a2d2)) (leaf 0x1ea2f45a8a5)) (.fork (.fork (leaf 0x1021e43b859) (leaf 0x11361f43c)) (leaf 0x1de39c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 29 [25, 21, 61] (by decide)),(prev h 5 5 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(prev h 19 3 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 12 6 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 55 [56, 53, 51, 39, 23, 119] (by decide)),(inc h 25 4 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 63 [64, 59, 127] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(prev h 9 5 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 22 2 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 15 0 4 (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 15 7 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 59] (by decide)),(prev h 2 4 (by decide))⟩,(up h 90 [94, 82, 122] (by decide))⟩,⟨⟨(up h 60 [59, 64, 44] (by decide)),(prev h 28 3 (by decide))⟩,(up h 115 [113, 119, 83] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a408809) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1fa2043e875) (leaf 0x124e42482))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xcb58f240)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x15e23c1780f)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14c868))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xf8dea25a)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0xba0740a80d) (leaf 0x1fa3b46e87d)) (.fork (leaf 0x115189) (leaf 0x139e6c280))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0xe0dba372)) (leaf 0x3a06c0d019231862048))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x11a804)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xfe1e43b837) (leaf 0x10d613424)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1021f43c841) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x124818)) (leaf 0x1101bf))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1021fc3c877)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x154878))) (.fork (.fork (leaf 0xf61b435863) (leaf 0x104e02262)) (leaf 0x1fa3846e85d)))) (.fork (.fork (.fork (.fork (leaf 0x14a0b414825) (leaf 0x60040)) (.fork (leaf 0x16a25449885) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xea15429845) (leaf 0xee5d5254)) (leaf 0x1aa34c49853))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x11d80a)) (leaf 0x17e2dc598a7)) (.fork (.fork (leaf 0x1f22043c839) (leaf 0x13783e)) (leaf 0x1e23b4758cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 36] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 62 [64, 58, 126] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(inc h 7 6 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 20 6 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 6, 46] (by decide)),(up h 126 [118, 110, 62] (by decide))⟩,⟨(bitC h 3 1 4 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(prev h 13 7 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 59 [60, 63, 27] (by decide)),(prev h 26 5 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 64 [62, 60, 32] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(cycle h [59, 60, 63, 64] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 24 2 (by decide))⟩,(up h 110 [112, 126, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 82] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 74 [73, 66, 90] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 91 [89, 95, 83] (by decide))⟩,⟨⟨(up h 60 [64, 28, 124] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1e23bc7586f)) (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xf21041c829) (leaf 0xc057923a)) (leaf 0x1ee2dc59897))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x73)) (.fork (leaf 0x1aa2644a885) (leaf 0x15069928c))) (.fork (.fork (leaf 0xb215c29817) (leaf 0xf05d93b0)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x14621441803) (leaf 0x13065927a))) (.fork (.fork (leaf 0xca15424845) (leaf 0xd9dac248)) (leaf 0x1822fc58841))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x16a2944a885)) (.fork (leaf 0x1c62ac528a3) (leaf 0x1558fa))) (.fork (.fork (leaf 0xfa1b43584d) (leaf 0x106605408)) (leaf 0x1fa3744e85d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1f23d45a875)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0xcdd94242)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1c628c31823)) (.fork (leaf 0x1b627c4e89b) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xfadee3da)) (leaf 0x1f23846c859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x19a23445885) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x9a12c2280d) (leaf 0xe35bf24e)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0xb55632c4)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x10f617268)) (leaf 0x1ea3a4728e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 119 [120, 117, 55] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 28 [32, 20, 60] (by decide)),(inc h 4 5 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 11] (by decide)),(prev h 18 3 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(inc h 11 7 (by decide))⟩,(up h 96 [95, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(cycle h [66, 74, 82, 90] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 54 [53, 62, 38] (by decide)),(prev h 24 5 (by decide))⟩,(up h 110 [126, 78, 46] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 122 [124, 90, 58] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(inc h 8 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 21 3 (by decide))⟩,(up h 108 [112, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 70 [69, 66, 102] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 34, 6] (by decide)),(inc h 14 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 1 4 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(inc h 27 2 (by decide))⟩,(up h 114 [113, 116, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1e23bc688b1)) (.fork (leaf 0x1021f43d875) (leaf 0x120e3a272))) (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xc6d8630a)) (leaf 0x17e2ec5989b))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x3a05406805)) (.fork (leaf 0x16e2644b817) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xf5de4258)) (leaf 0x1c23646b8c9)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e81b) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x12e23c43883) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x18e19c2b847) (leaf 0xde5b524c)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1c237c6e8db)) (.fork (leaf 0x1d62ec5582b) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ea1f43c875) (leaf 0x10ae0e264)) (leaf 0x1c237c6e8d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x12be5049e))) (.fork (.fork (leaf 0x1821041c821) (leaf 0x123896)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x19a32c2684b)) (.fork (leaf 0x1ba2f44e89b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x130830)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1a62cc4b893) (leaf 0x144858))) (.fork (.fork (leaf 0xa213c26849) (leaf 0xea5cd252)) (leaf 0x1e2384688cf))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0xbad6e238)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x114e22442)) (leaf 0x1f23c4748c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 120 [119, 104, 88] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(prev h 6 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(cycle h [2, 6, 10, 14] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 19 7 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 46] (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 67 [65, 71, 75] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 35 [43, 51, 99] (by decide)),(inc h 13 2 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [109, 110, 111, 112] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 58 [60, 62, 122] (by decide)),(inc h 25 7 (by decide))⟩,(up h 112 [111, 110, 104] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 78 [77, 94, 110] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 16 5 (by decide))⟩,(up h 104 [103, 112, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 3 1 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(prev h 28 6 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x3dc3f8778ea1cc3385706e)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11e635468))) (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xc357f2fc)) (leaf 0x1ee2dc53897))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x790da1ac35061092)) (.fork (leaf 0x13225c49887) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xba16c2981b) (leaf 0xf35df258)) (leaf 0x1ee3646b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x18a29442805) (leaf 0x132e5e4ba))) (.fork (.fork (leaf 0x2883103205409812022842) (leaf 0xdc5b124a)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x760cc11813) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x15787e))) (.fork (.fork (leaf 0x1de1fc3786b) (leaf 0x108e0a264)) (leaf 0x1fe3846f85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1021fc3d85f) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1021041f831) (leaf 0xd159b244)) (leaf 0x1141bd))) (.fork (.fork (.fork (leaf 0x10712b) (leaf 0xf21d41c835)) (.fork (leaf 0x1b62744d81b) (leaf 0x16fed829e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x12f82e)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1fe3dc778df)) (.fork (leaf 0x1a22444788d) (leaf 0x14267d284))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xe6dc6250)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0xee0fc1b833) (leaf 0xb8569236)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1f21e43b875) (leaf 0x112e1e26a)) (leaf 0x1d239c718a7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(low h 119 [117, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 29 [31, 13, 61] (by decide)),(prev h 5 4 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 13] (by decide)),(inc h 19 2 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 66 [82, 98, 2] (by decide)),(prev h 37 3 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 50, 98] (by decide)),(inc h 12 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 9] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 119] (by decide)),(inc h 25 3 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 63 [64, 61, 47] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 9 4 (by decide))⟩,(bitC h 29 1 3 (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 3 (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 127 [123, 119, 111] (by decide))⟩,⟨(up h 72 [71, 70, 104] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 15 5 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 59] (by decide)),(inc h 2 3 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 60 [59, 58, 124] (by decide)),(inc h 28 2 (by decide))⟩,(up h 115 [116, 113, 83] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x920a404805) (leaf 0x400788ee1d83a058070)) (.fork (leaf 0x1021f43a86d) (leaf 0x124641274))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0xca58d240)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xd20e418829) (leaf 0x12223c0880f)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1be1fc2f857) (leaf 0xf85e925a)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x1fa3d45e87d)) (.fork (leaf 0x3103205409011221842008) (leaf 0x140850))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe05b9370)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xb2d5e2ba)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x10ce12422)) (leaf 0x400708de1b836068060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a05409805) (leaf 0x1f23dc748d9)) (.fork (leaf 0x1021fc3e841) (leaf 0x12de544a6))) (.fork (.fork (leaf 0x3004004107c0f01c020) (leaf 0xd65a5246)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x7e0bc1380f) (leaf 0xf21d434865)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1d21e434829) (leaf 0x131832)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x5b036)) (.fork (leaf 0x13a25449885) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xb215429815) (leaf 0xed5d3254)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0xbd5732e4)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x11862926c)) (leaf 0x1f63ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [2, 20, 36] (by decide)),(low h 120 [119, 118, 116, 128, 88, 56] (by decide))⟩,⟨(up h 62 [64, 58, 54] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 7 4 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 52] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 47 [43, 63, 111] (by decide)),(inc h 20 5 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 126 [122, 94, 62] (by decide))⟩,⟨(low h 68 [67, 66, 72, 84, 100, 4] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 13 6 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(prev h 0 6 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(prev h 26 4 (by decide))⟩,(low h 112 [111, 110, 108, 104, 128, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 2] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(up h 64 [63, 62, 32] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 28, 16, 64, 96] (by decide)),(inc h 10 7 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 31, 7] (by decide)),(cycle h [50, 52, 58, 60] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 52 [60, 20, 116] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(prev h 3 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 6 (by decide))⟩,(up h 117 [113, 125, 101] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2041081101201401802003) (leaf 0x1fe3c4778af)) (.fork (leaf 0xfe1f43d83b) (leaf 0x11d633270))) (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x11e88c)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x7f07e)) (.fork (leaf 0x1aa2744a885) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1b21642b849) (leaf 0xf15db3b4)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x18a29444885) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xdb5af24a)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1fa3745e89d)) (.fork (leaf 0x1c629c51883) (leaf 0x1568fc))) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x10760740c)) (leaf 0x1c237c6b85f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1fa3d45a875)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x128e4a276))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0x122814)) (leaf 0x1fa3045e8b5))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x820e418829)) (.fork (leaf 0x1762744d88b) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xda19431845) (leaf 0xfbdf03de)) (leaf 0x1be3746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x3182b04e09011a2284200c) (leaf 0x142854))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xe55c3250)) (leaf 0x1a23344684d))) (.fork (.fork (.fork (leaf 0x16e0e41b833) (leaf 0x11b806)) (leaf 0x17a2d459895)) (.fork (.fork (leaf 0x106a0b) (leaf 0x11161b268)) (leaf 0x1ea394718a5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(low h 1 [2, 3, 5, 9, 17, 33] (by decide)),(up h 119 [120, 127, 87] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(up h 29 [31, 25, 93] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 18 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 66 [68, 82, 98] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(inc h 12 3 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 24 7 (by decide))⟩,(up h 111 [112, 107, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 122 [126, 90, 58] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 94 [96, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [20, 24, 28, 32] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 34] (by decide)),(prev h 21 5 (by decide))⟩,(up h 109 [110, 111, 105] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(low h 70 [69, 72, 66, 78, 86, 6] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(inc h 15 2 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 91] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩,⟨⟨(conC h 2 (by decide)),(inc h 27 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5202403805) (leaf 0x1e23a4688b1)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x122e3e272))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x120810)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0xd212414809)) (.fork (leaf 0x13225c4a889) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xf75e725a)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0740d80d) (leaf 0x1fa3d4768bd)) (.fork (leaf 0x13222442809) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xdf5b736c)) (leaf 0x38c3986b0ce18e30843046))) (.fork (.fork (.fork (leaf 0x16a0d419815) (leaf 0xb0d5a2b2)) (.fork (leaf 0x1e2304588af) (leaf 0x2bd))) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x10be10266)) (leaf 0x400708de1b034050060))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1181f7)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x18220420831) (leaf 0xd4da2246)) (leaf 0x1fe3045f83f))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1b634c2d853)) (.fork (leaf 0x1ba2f44e81d) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xf21a432849) (leaf 0x1025fd260)) (leaf 0x1c23746a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x4c018)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x14968b288))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x12a8a4)) (leaf 0x1e234466891))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xbbd702de)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x11662526c)) (leaf 0x1f63b4758e3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 20] (by decide)),(up h 120 [116, 104, 88] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 20 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 6, 78] (by decide)),(up h 126 [122, 118, 94] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 13 4 (by decide))⟩,(low h 99 [97, 103, 107, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 10, 90] (by decide)),(prev h 0 2 (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 26 2 (by decide))⟩,(low h 112 [111, 108, 104, 128, 80, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(bitC h 58 1 5 (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 64, 96] (by decide)),(inc h 10 4 (by decide))⟩,(up h 95 [96, 127, 31] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 78 [94, 110, 14] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 23 4 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(filled h 11 (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 3 3 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(inc h 29 2 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1e23bc768d1)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xc4581300)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x10a20c02803)) (.fork (leaf 0x1ae27c4c897) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0xf45e13c0)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x2342682d03a03c06c0900a) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x133e604be))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0xdd5b324a)) (leaf 0x1aa32462885))) (.fork (.fork (.fork (leaf 0x105133) (leaf 0x1e23a4688c9)) (.fork (leaf 0x1ce2dc53887) (leaf 0x158880))) (.fork (.fork (leaf 0x10c16f) (leaf 0x109e0c264)) (leaf 0x3bc3f86f8da1ac3384f05e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0880f) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1021fc3783f) (leaf 0x13c848))) (.fork (.fork (leaf 0x820e418821) (leaf 0xd259d338)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x1021fc2083f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1508f0))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xfedf625e)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x1a625449883) (leaf 0x144e82286))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1298a2)) (leaf 0x1be33c6588f))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0xb9d6c2d6)) (leaf 0x1ea2f45a895)) (.fork (.fork (leaf 0x1f22043c877) (leaf 0x113e2043e)) (leaf 0x1e23a4738c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 120 [119, 118, 104] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 5 6 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(prev h 19 4 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 13 [15, 9, 5, 29, 45, 77] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(inc h 12 7 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 2 (by decide)),(cycle h [100, 104, 116, 120] (by decide))⟩,⟨(up h 83 [91, 67, 115] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 5 (by decide)),(inc h 25 5 (by decide))⟩,(low h 111 [109, 107, 103, 127, 79, 47] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 71] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(prev h 9 6 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(cycle h [31, 32, 63, 64] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 22 4 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(prev h 2 6 (by decide))⟩,(up h 90 [94, 74, 122] (by decide))⟩,⟨⟨(up h 60 [59, 64, 124] (by decide)),(prev h 28 4 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002403004) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1fa2043e86d) (leaf 0x125e44274))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x121812)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2a03403005209812008) (leaf 0x1a624c29813)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x1656c3298))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xf95eb3d4)) (leaf 0x1f23846c8c9)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3745e87d)) (.fork (leaf 0x19623c45883) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0x12789e)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xb3d60234)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xf21dc33857) (leaf 0x10de14426)) (leaf 0x1ca38c51863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a805) (leaf 0x1f23d474879)) (.fork (leaf 0x10c181) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xd7da8248)) (leaf 0x1171bf))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x13225444885)) (.fork (leaf 0x17e27c4b88f) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x105603404)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xc3)) (.fork (leaf 0x16a2744c895) (leaf 0x14685c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0x12b826)) (leaf 0x1ae34c49853))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0xbe57523a)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x119e2c26e)) (leaf 0x1e23b4728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 12, 36, 68] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 62 [64, 54, 126] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 4, 52, 84] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 20 7 (by decide))⟩,(up h 108 [112, 100, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 126 [110, 94, 62] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(inc h 1 1 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 59 [60, 51, 43] (by decide)),(prev h 26 6 (by decide))⟩,(up h 113 [114, 81, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 2, 42] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(bitC h 63 0 5 (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 11 3 (by decide))⟩,(bitC h 30 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(cycle h [66, 68, 74, 76] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(prev h 24 3 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(inc h 4 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(inc h 30 2 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3d9e5068a0f1ecb016c47884cd00ae23b27b1cf5f1ec62baa7afcadd1e662b7a7b1cf63159a2b6a7b1cf571ec62b2a7abcabd1e562afa7b1cf631eba3d8455c8abb15462a947ab8a5914ea36ec54d8f5b951225145454dbb94f62a127abcaa51546293c4a08a509ec33d747b08a5e9ebb3d746e08a489ebb3d747948a389ebb3d647ae8a289ec73d547b14f599eaa3d6450b4f559eaa3d4c5014f559eaa3c947a889ed13de278c4f289d5138226ec49289bc9ec73d8c7ac8f5d1ec237047948aa114f62a1454f8a8b1512285c5148a391492297c53a8a5914b6293c5288a47146e289c50a8a0d141e02ac2af88f09ec33d846e08a4a9ec33d847948a3a9ec33d747b08a2a9ebb3d647ae8a1a9eb33d647a98a049eb33d547ac89f29eab3c947aa89d69e4b273c79289d09ec73d8c53d8a869ec73d8c7ae8f611b823ca47a98f5514ee29e45328a671eae281450d8a2b1476292c52e8a5f14a2292451c8a29142e280c6dd89d713da279429788ee9b77273c6dd89d09eaf3d647aa89f113e627944eb8e6713a13d8e7b18dc11e523d847ae8f531eb23d547a88a6114c6293c5258a3b1456286450d8a0d140a27c44f989e313b2005c4dd89c09ebb3d4c7ae8a069ea727ec79389fc9ec737047b18a4c9b8328fc7988a409ec73ca47b18a3c9e5328bc7948a309ec73d847b18a2c9ec33d847ae8a1d143e283450389fb1b8227f27b1cf631ec228827b1cf631ea6282a7b1cf631eae27e27b1cf631eb627827b1cf631ebe27327b1cdb11b5e26e27b0cf531eba28227a9cf571ea627da7abcf5b1eae277a7adcf5f1eb6272a7afcdaf1b5a26da7aecf531eb227d27a9cf571ea627727abcf5b1eae27227adcdad1b5626d27accf531eaa276a7a9cf571ea6271a7abcdab1b5226ca7aacf531ea227127a9cda91b4e26c27a8cda71b4a26ba7a6cf4d1ad13d3e6b38f4d920e35927a0cf4118613d2e7a08c2e9e933d046164f479e8230aa7a2cf4118513d0e6138f4191fa309279fc00912ea002a79ec00912e6002a79dc00912e2002a79cc00512de001a79bc00512da001a79ac00512d6001a799c009128e002a798c005127e001a797c001127a000a796c0011276000a795c0011272000a794c001126e000a793c0011262000a792c001125a000a791c90911fe246a790c90711fa246278fc8ff1212245a78ec8fd120e245278dc7f700153c663fa800a9e2f1fcc0054f158fe2002a789c7ef00153c463f6800a9e1f1f6c0054f0d8fb2002a785c7d700153c263ea800a9e0f1f4c0054f058f9e002a781c7cd00153c063e5800a9dff1f240054efd8f8e002a77dc00b0f8a002277cc00b0f86002277bc00b0f82002277ac00b0f7e0022779c00b0f7a0022778c00b0f760022777c761000d3bb63af80069dd71d740034ee98eb6001a773c759000d3b963ab80069dc71d540034ee18ea6001a76fc751000d3b763a780069db71c940034ed98e46001a76bc721000d3b5638f80069da71c740034ed18e36001a767c719000d3b3638b80069d971c540034ec98e22001a763c70f000d3b1638680069d871c2c0034ec18e12001a75fc707000d3af638280069d771c0c0034eb9800e1c040024eb7800e1bfc0024eb5800e1bf40024eb3800e1bec0024eb1800e1be40024eaf800e1bdc0024ead8dc2000a755c6df00053aa62d680029d4f16ac0014ea58b52000a751c59100153a862c7800a9d3f16340054e9d8b16002a74dc58900153a662c3800a9d2f16140054e958b06000a749c58100053a462bf80029d1f15f40014e8d89da001a745c4eb000d3a2627480069d0f139c0034e8589ca001a741c4e3000d3a0627080069cff137c0034e7d89ba001a73dc4db000d39e626c80029cef135c0014e75800613540004e738006134c0004e718982000a737c4bf000539b625e80029cd7129c0014e69894a000a733c4a3000539961c280089cc70e0c0044e618702002272fc37f001139761be80089cb70dec0044e5986f2002272bc367001139561b280089ca70d8c0044e5186c20022727c35f001139361ae80089c970d6c0044e4986b20022723c355001139161a980089c870d440044e41869e002271fc34d001138f61a580089c770d240044e39868e002271bc009068a002a71ac0090686002a719c0090682002a718c009067e002a717c009067a002a716c0090676002a715c31f000938a618e80049c4f0c6c0024e2586320012711c3170009388618a80049c3f0c240024e1d860e001270dc3050009386618180049c2f0c040024e1585fa0012709c2fb0009384617c80049c1f0bdc0024e0d85ea0012705c00505e6001a704c00505e2001a703c00505de001a702c2e30001380e17080009c030b7c0004dff85ba00026fec179000137ee0bb80009bf305d40004df782e600026fac0e7001137ce07280089be3038c0044def81c200226f6c0df001137ae06e80089bd303440004de7819e00026f2c0cd0001378e06580009bc301d40024ddf80e600126eec0710009376e03780049bb301b40024dd780d600126eac0690009374e03380009ba3000403280029b9f000403180029b9b000403080029b97000402f80029b93000402e80029b8f012c0004dc5809200026e1c0470001370602280009b7f010c0004dbd805a00026ddc02b000136e601480009b6f009c0004db5804a) (q (ReplayFast.packedGroup 6 0x8cc85990e98b6a23e2873c13b11e5439607b80fb11da14342f650e3837a211c2f650e183d623da845d08b11e53dfe7bf890aa1bf114448650dd91e21ddc2b84fab9206240434e8faaa1a3434467050dba1a2337a867d0cf1a6d43668688ce2a1af434467250d5a19e34e2869c8f10ece154c2b950d199b63cdc66e50cf9a663cf469a50cda1623c7c2dc85f6a19708e447b8239046608f447c85b50c3d41de83b8cf8a19341dc67b50c7a0ee33ea862d07719f9430e82e8f8aa183070447a50bf881a112a85ec8f302fa3e2a85dc4771f02243a85cc54d2146418479b8f1ca16f3cec1ab50b58cbe1a4a859c63b11f142c627c85111e3d42be0f988f6a15b1e1c3c2890d065e240a855cf3507460bfa854c8f5074a0702853c3cf033d429609e88f2a147155404e88f8a14323c43bc8572a13f1a2c47d509d907e211c84dc4471219426634588faa12f0ad448050958eee424e37487aca12315642ae8f1ea11f0acc480508d8cb21a4a845c7e9027942267fa88831e121f8c7914e17921e385c70d846e9f073e0c4855087889a2432842c83f108e420e224890c9f4f23e447b85c91f4d4206328868aa0ff053c1c58166a0fb3cec1c88356a0f705bc10c8f9ca0f31d943b88f1ea0ef33cc79c8cf4a0eb0eb4839c84f11e9401e2d29006a0e30dbc1ab506f847209f2836ce591cc205b2835ce5b1cc605b272fc46b1cbe11ba834c37711e5419e443890aa0cb03ec0de85eca0c71e3c78f50618ed61dfc78f505f91e603b40878f8aa0bb0604479505b91ea20fc2f95059907a1df438950579db6149476a88f704724156473890ea0a716d447c82331f2941467b5850509fe0304821c05111d93c2e3a28886a09f0e8c22350459e761ffc822503b921e238c77388e8a07f08cc116903f2075412e4798139027637ac823ce531e41412626586d4a08b1a943e8503f921e20fc47b8857120a1f8c446874511dd40ee11a822d046640ec81f88f3121e20fc47b8857208a412444890471e46412c3f08375111a1cfc480504d898a15e2825d045121e412444890471e46081c47b904b0b7241348274f0790662412827c90f107e23dc42b8f1f209e22347838f0b2086238a827c90f11ee3b3c765861b1e1e238a826c8f7121e41244489045208e3c8c41f88570e6a22343ee8904a097243c41f88f710ae18842d18141027603ec490904b11d9411e103890f107e23dc42b85b72072188430f8e97208e41340a0813b1242412c476504d86ee0dd444689011d9e1ce478f5049a08a243c41f88f710ae23a48248f230b6e40e43108e97209a0ddc1ba888d0e7e2402826c207028204ec49088ed209703d447785050be141264048904a08f14644775045921e23dc42b888f11d22014482504391ee188430d85b920833b5478f503f82fa23ca81dc90f107e23dc42b903b110d40f63c48f1ea0771d14477503991ee16dc2cd8620a06f3c7c2dc85190c3d40d648788c90f4a239a819c89111cd40c611682411f3540be24f88eca05b1e243b387b2a057217c42c88f70792243a814c333065a1eb4813c6e91205409648287eb0de220c2811c90d107e231a810c3a5075a407e463890ca03b2044482501b8212059280cc4111142243a80bc16d202b05240a78f20a027048c1b58140a02323e444c855d0c75403e478877b0eea0314806c0591205402e477851909ea14ea804c471121d401e2d3814b1e463cf47905005920a20243ee8836a007071447a500191de00dc01e88ed0a0a14d27ffc46f121d3ff63788f7b061a24027fdc8f703f6046c0f84ff98d1623ea7fbc68b11f53fd6443890a9fe70adc4804ff1908e0ed447a4fef9b4636ca6ddcdbb19693fb66dd8cb29fd736ec6584fe99b7632ba7f3cdbb19593cb67968b649fcb3cb45b14fe39e5a2d827f0cf2d16bd3f7e7968b5c9fbb3cb45ad4f639ec62bf27afcf5f15d13f6e7af8ae69fb33d7c5724fd79ebe2b8a7eacf5f15c13d5e7ab8ac89fa73d5c5634fd19eae2b127e7cf5715853f367ab8ac09ec33d8455b4fcb9ec22ad27aecf5d15313f267ae8a969eb33d645384fc79eb229ba7b6cf6d14a93f167b68a529b8337045224fc39b82290a794cf2914693f067948a329eab3d545124f679ece284a7dfcf6714213d4e7a98a009f7b3d4c4ff4f259e4a27527ddcf2513a53d467a889c29f733d444e04fb79b4a26b27dac90910d13ece47f86b09f6323fc3574faf9212172a7d6c90707953eae47e82969f53241c0ce4fa7920e066a7d2c8fd001d3e8e47e800c9f433b1c3b18f1e9f3f1eb43d78ec7134e3c7a7cec1c911e93e6e34988fa9f33008c4764f978b6a3e4c1dd88f69f2b23e42078149033208a27c9c5b50b823e460f888f69f1f08b40f84f8d920a1bc44194f8b828623ca7c4cf6b00fa14d47c3c4ad11d93e164858f83907e220a7c0c90b1eff215c4424f7d91fe23b448182930d553dee48086ed0dea240c14182ae9ef308044794f77907e21040e24f758c963dce44988c29ee3200c7b7c0f51ed305f40b24dbb99523cbc6554f2d96ae3cb45ac4f619eba2a747b08dba9ebb3d647ae8f689ec33d747b08a749eb33db47ac8a569ebb3d647ae8a5a9edb293c5288f6b9ed623c428188ee9ed70204476850911dd3da65398a7b15053d667ac8dc1148d3d667ac8f29146d3d667aa8f59144d3d567b38f551429) (ReplayFast.packedGroup 6 0x9e2919c0f324654a1e216843312160c4c92c88f2a50b23d42dc84f50bed4a0e0288166a5031e243d8527f9e323c8a93ec5b70be149ee487840f11f149e63959078a43f23d42dc921ea27344e423388eaa4ef3a0485952759cc63c82939ce831d0e42ca938c6ed1206014c934526f80f23c72936c5b50bed49ae232890f2272496c47352698dda4544933c283120549962a585531e3d497e0c5925ea4c7040c4765261820623d292fc0ef2329497624e88eca4b708ec33b88f6a4b3242c103837507f9495e100820711ea20fc48552558eea46aa929c2b9057a2442928c90b07fa41a4418524f8bee23d2926c8ed0032247400f4f61895e23cc07a8f60a4971bb44824fb991de14d429f87310e7a3ee27e5d1d720d223cc7b0c17d02713ee67418f1e9ea3026478e4f5794f62a027b1cf631ebf3d7c7ab8acd15b13c967928f511f6e26ac4d48fb91376247c4de4f579eae3d847e48a8b15123f2c5518945154949265b3905d16d1491e92388f9249223ec5fe823517f5491e923890f17fa19cc5fd524997fa45f45fd524797fa45cc5fd5243999e3cd46685245a48a240c921890d0eea3402921d24311e233fc1998d00a48b490c4788d01066233fa921cd01215a33fa920cd2b1e7634b291fcd3d120a41a469d523d9a863cfc6a25203a40623e491e890d1b0e40646c2523d9b0a361c901923b913623e2901cd872286361291ccd6b2472242c901890d20ea35b291ccd6b1ada480c420890ca40b35cc6ba9205241f44e44875205a40a483c4855237838a252c0e1523583ee060c0e252338316070a918c4f31e3d47de02c91f6a42f3fc490b522f920a1f9c41c522d803e249c00e522ba056215c7ff5229823e045c488522798661a7461a522590ae419a911c10302cd48868c490e6a43f13d42f9521d880e25641fe521b8c3e23da90cc8f90ab216fc8595217916a111a90ac27511f5481e47c8659240d484e79c8f1ea42316ec0ca88f6a41f35cc1de8d74a41b17dc47a520b9b32366a904c1ff07761012903c5b52165439607a90e511e948166b9902b1ae9480e6b58ff11ad948064868783235547fe48581ff078210028fec22911f147ee29c88eea3f304440868910a3ef0e4c0b451f5854224428f9c8f9047e065411451f183ee47b28f7c8f301ea0ec48f6d189028147ae08981231e4147a61c78f209c4b243447888f5089a389478e8079018e377c0e151d9a3b2243a8f3c10300a205ba8f2ca650a4e299a8f1c207121547860b7893502d946768ce816ca3bf241483491d2a3bb240c36c899b0dad476e24c88eca3b3215c8e851d7840223ca8eac8c912193d9e43891d0a0d31fa4834890a9ea73d4c7b351d3906e24128dbc8f100a246da8e8c8e9121d41663519058a39f23d40c181f722c9473647a80f503ee46528e5cc330d4e30d28e4cc45188e0a741528910a38f05ec488514ba29624128e2c18303ee3e728d8d1b12351387670e9128a38723e40c6809104554706478910b018a020c8c651bf8a32149478f51bd883e3c728ddcf6500b246a28dcc053236f01f488551b591d6243a8d9c18b01d6070a8d8c903130a1b728d7c90f11ca265447551ad906a24128d5c8c3121946a636c8902a34f239448751718a6e23ba8bed17d22e146961d683a52347231448651a18de21eb28cfc90305ae24ac16d519d925205a28cdc65f0cce23e40c188f6a333188447b51978b4a05f40b65195838e23d28c9c05101e205928c8cff107d6220a8c7c7910f61463604880951e39462e48587452056221a8c4c11b021e3c828c3c44b121946161039174a307060c0ca85f6a30323d40c181c6a2ff1afc3638912a2fb090433088f8a2f7240c76e8ee50db945e629a9001096a24028bbc7630f161ec28bac8fb0c9a1a428b9c23d048623ec8b8c66911ed45be02c80c0a2db242c42a888aa2d71cbc39d8f1ea2d31d343a583fea147026c8518f1ca2cf1ec476587aca2cb03d47ce51638cde199c47b810f032242ba8b0c115023224428afc64122bb197c348515b844e23e28acc4fb0b7e17ba8abc8ed0942260424d5139a272219c47b515591e2014c061515391ee06540f851518dda1bd48a7c2d31205453672b8f20a29720dc4cf8834a01f1de480751498af223c28a3c3950726446441851459eca014402a90dd1205450e8a08421121d450644a88a1121a106447c513f921a223c3fc88c6a27b0b54481513b9112242a89cd02b078a242a89bc0c911e144d629f88eea2673bbc78f4e239c22388c6eb8f1ca26323dc89485c1032a23e2897c30d061e44b6441890aa25744048779008a25307bc47b51278cce197c47b88f9032a07ba892c40312ee0ffa891c3ff121544862da85bb223f089c47c504fa09e24327b4c0f71ed144762d988f301ee059288dc333065a1eb488cc6ed1205445e48788570cce23a27f8c3a71fe2242a88ac90f04720eec7ff51138e661c9c78f511191e215d44c18572a21f05940b78def1cba3c82886c90b0fce220a885c0c111e1412e09c80f9209544261578900a20f23c42ba898b0af1441623d8272a20708cc13e51019012201479150ff8f5a1ebc3b9878d1e3d43f60f688f6a1f7204c40a8f22a1f308cc13c50f791da132c87ac69b093143ce4868477081e43c62278969089943be40588071e4543b607d88f2a1cb03d487250eb847a))) (q (ReplayFast.packedGroup 6 0x3f927f1cb4f1fc5433e5a68fe29fc32d2c7f04fdf96923f8286ad0d51fbd49265a28fde9f833f0492450d5968e3f067e08b2ca47f2cc47e0cfc1162d4b2e58d8fc19f822c0a91ecb071f833f045784fd79f822bd27edcad71fb53f6656a8fd8a5934b247eb4fd595a23f5a7e0cfc11fa94b267e08ad29fa72acc7e9523995623f4a7e8caaf1fa13f3e5568fd0a5834b047e74fcd95523f3a7e0cfc11f994b065558fc19f822a327abcfc115213d667ac8f569f8f3f1c7ab4fc194fa3f045344f539f8229b2792cf251ea54c0e9818f529fdf367c7f752059b423fba7ddc9a91f754afe4d58fba9e9b3d3495f4f4f9e9e48127a6cf4d25813d3e7a79238a59b4b349645241a48248f2966d2cd25954906920923ea59b4b3486a5241a482433a966cd29259949066939240a5a74b4c96752d5a5aa4b42921d24324894bb697692eaa5a74b4c86252d5a5aa431a921d24320ed4bb697690c8a5a74b4c67852d5a5aa33ba921d24319d94bb69768ceaa5a74b4c86b52d5a5aa4362921d24321a14bb697690daa5a7333496952d599964b52921ccc924854bb666392ec9e87303c7a152dba5b64b1296ed2dd25ad4b7e96f92d8a5eb4bd497852f7a5ee491a977d2ef17ae4bca97ccbaf25f13cb679692c69fcb3f949734fe39fc64ba27f0cfe125fd3f7e7ef9300a49349245a18fdc9fab2b3c7ea4fcd954e3f327aacf551ed93f067e08fc49eab3d546e04fc19f823f0a7aacf551e513f067e08a231f7e279c7de4fbb9f763edc4df523ba28648ea9e3c74312014f1642093c39fe224329e0cd9d1b423fba94bc059252d4a2e94588f0a06b40d448650cda19a23d2825d04b11e545e68bc88eea1ff40b487f5089a112242a95ed2bd11e5498e27f9262a77f13fc4775235a46a23d292ad255121948ce91988f4a36746cc47a5159a2b223d28afd15f11f546468349190a0b33cd482c5165a2ca23d2893d17d224d441688288faa1f343e447d50719e7641c285dc47b2175404e80988f29e173c2c4854f759eea24327bdc6f11ef544e67b284cea45b48b4476521da43a242a8a0d141227148de91b88f4a24b449448553bd8d1a23ea72fce5f121d3cbe79782e4a77708ac47c53b9844a23e29dbc1e911ed4ed6235890ea76718fc47c53b18d2223ea9d7c83912094eb634a88faa7571a3c47d53a98d1a23ea9d3c63511f14e9631b88f8a74718e447c53a1856224029cfc3fd12154e76471890ea73715d44785399803e23b29cbc01b11d94e560a088f2a72704fc4795391827223ca9c7c61b11ed4e36442890aa717222c48553898c7a23e29c3c5f111e94e1631188f6a707188447b53818c3a23da9bfc5f511e94df62f988f4a6f723044864fada0563eb29bccf2709854dde36b8902a6eb3cc42774f2b9e56034a9b9cf3706154dc6236890ea6df088c47c536d88d2243a9b5c473121d4da636d8902a6cf1b7448153658d7624029b1cf3b0fa14d8624d88eca6bf070c47a4fb5a0563ed29aec27b11f54d6e13c88faa6b3101c48553578802242a9aac40512154d4e441890aa6a309cc47d534f84ee23ea9a6c44f12194d2e2b988f0a69315c447853478aee23c29a2c4a111d94d0e06288f0a68314d4477533f8a7a23ba99ec5ef11e94cee2f688f4a673031c478533785ae240a99acf3505fd4cce16d8902a6630b64481532f818623c2996c53b11dd4cae01088eca653006447653278d722402992c6b712014c8e47887790ae9401e0a99006a64306242e488f6a63f040c0b24e3d82d205940a781491c7a3c8298ec17d11e54c6e47d864d0d214c6625788eea62f242c42193158fc644ea989c6d512054c4623b847b121e242c4298884a033450c80c88f8a61f243441f88c0a61b3cd4389530b845a08e447c8893121d4c26406880f12254c1e4858479241f0eec952502ba056483a982c57122923aec771928c9e4b3c944f553039e4a27a2924d24916d54c069248b6ca5ff49245b752fd978a2f2297dcbc517954be65e28bc6a5ef2fb45f852f597da2fca979cbed17dd491e9238c00a5e3491c60152efa48e2ffa921d24319a94bb69218cd2a48b491468252eba48a340a920d2411a5d48fe91f8d3ea47b48f46a35239a47235ba902d2051aed480e9018d88a5d349245b852e7a4922dca972cbc517994b8e5e28bcea5c32f145e852df97da2fd296ecbed17ed4b6e5f68bf8a5b3491c60252d7a48e301a96ad24319ad4b4e9218cd8a5a3491468352cfa48a3422966d2411a614b2e91f8d40a59348f46a452c7a4922dd2962d24718114b0e9018d8a9ebf3d7c57d52c1a47235c295fd2051af13d8e7b18b12a57b0dac08d8140a57703ac07f8f20a0570ef4815890aa573242c3a28886a56f0e5c1cc8f20a56b3d9402c8051120623b434d87750da940364018801201a059a959c803100240340b252b180a2443a957c05907260592956d18d044d4aae7f883a511054aa647a81c121523fc4441500391ea020c80152a7921e3b2c76688e6a54b100c48552a38b2a164c79152a18e8223ba834d06912094a7e42b913aa50f4a1c3a288eea53b410c0b2529b9062241294cc0fd11d9498e47a8f6b09fa498c0e052979eca4a448a4876d25194a569488f70a527215c48752919eca01642b84f8f9f1e23da947c3bf08114a367458f1ea5171ec42b885731dd242c2944c1f5045a) (q (ReplayFast.packedGroup 6 0x4d7aa3bce9b1d324e228e9ce9b1d2e4e0aa26d44d23a551d674e902ea0833a0c8205473a82623b2a38c7e71f013a7e74f938ea8df01340b351c7a0d203d40fb916121164e5401991c6a8db4624870525d91da49744c29344a8d7215c90d546991ea07dc8c054679eca0592a32c901095a1a6c9925463830a3e72a30cf6b00fa476aa2fc185232948c62839230a8bb44049d74f67904a3d9aa2dd42711ed51661e09122a8af1fec79154439a16510c68650fb9aaa43ec6a950f5920643d44765455a31223daa29c0f502c93c268968f0920cd50a6485874b221943d625690f4a8871e74a214f559c3e42ba968c0f528813ef61b9836d1e41513e9b086a7289d3efe6aa88111aa54b264798f2123120db49c94f25a47a3c947e78fd915ee4b247ea8b1d248e3f7c7df8fdb15f22c345918f5f1ec62c445928f2d16764b3c7de92d1166e433c5c58b871eaa2e8c5cf8b9b21a24b8c97292fb25b2436486b92f71f6e50a2a28d319212e395c9c9504590861f8c8225429a5ae4b147a28c41187e30f462b8c53189e31c46368c6925fe32346449428a89f455c9a29319221151364d18f06a897443448054498e7a3c7aa05c73d2815511e3758902a88b44048d65229a202469aa09c9010e96240434d87e7095a504a8fcd1f924523c82a21c79b1e3d51060fb81caa87f081c0be827ca87b046c790543b91f250e68039388a86f23cc07d8f330b263c84476836d006e4e4aa1ac5171e3d50ce63d86c518f150ae62c8c55279650aa837c1fb20dd50c63ee8853227550be0ff88f6a85b014402c890311da1fec951542b98e231b46458c8728534ba49738cc1197e4f3c9768d1f1fb9509e32c866724f5506ea0d88f2a84b24143ee91d31e1a4e32a11c40b082a5086487865f11f1507e46c938ca83b19ac32d927aa83746240ff9394a833103c487910123a1505e479939312a23e2aa0ac03711d93e1e7c38900a8271bac9925411a0ba23cc861892f2729503e207890ea63300e498c88eca81b01dc03f8f1ca8171cc478f54098f5e3b4c7cf540786261d1c4854fe79fce32eaa02cc651909500e6328c7ea5f330e46254fc19f8231427a3cc3918a143268648f46a5df4bbc7a34f43a5de3d0a97dcb9725f5491692292f8a8032e5c97c50d5a1aa2df2924d24916f93d5686a8b82a5974b2c59753d396322cba86dd2cb1669491e58c8b34a5e72bcc5824fd79fae2c2a7eacaf316154b069608fd49f9b3f347ea4fe79fce4bcc92392f1a5e23f067e090db21934324975d2eb248b4914968d2d121ab435491fd23f25974b2c91ecfd724794a2e8b3928a9faf3f5c964d2c925833d5c9605289a51223ea792cf2527a54c0e9818f549f8f4c0c7e34f59a6063d629ffd30327a53f9e9818fe6a5e74c0c9795247a606491a978d30325e13f069818fc0a1b74c0c86d50c9a6064322975d30325d549169819244a5a34c0c96850d5a606435291fd303247d4b2e98192caa47b4c0c91e4fd7a6063f5a964d30325914b0698192c09ea74c0c7a94f57a6063d5a9ead30327a94ff6340886ea7f71e8c3d053f98f4612ea9fbc81b10314fd640d86b2a7e7206c35653f1903612e29f7c81b09a14fb645185cca7d7093423f53e9849a0e7a9f3c33901b54f9619c80a0a7c70e7417653e1873a055a9efc39d02514f761ce8040a7b70e7400953d9873a0a629ebc3cf07993d7621280109eb33d647ae53d39eb22a4a9eacf5927a93f1e7e393d29ea73d4c5474f559eaa2a3a9eacf5315294f4e7aa8a949eaf3d547ab4f6d9eda3652961d2c31b254f467b68d929e9b356c7a64fc39ab23d32966d2cd1aa13f767ee8d50a5a74b4c7e15301a6023f0a9e7d2d31a2d4f369808d169b7732446dd52ff99224bfa9e5cc8f25fd4f2662e8c749f6f316c63a52db98ba31da7a0cf4118854b6696c8c42a5c34b8496d50d1a5c2434283bd07721a13ef65c78ba6a4732e345d34fd3971a2ea2796cb3f1e593d8e7b18b269f933f247e94f5d9eba48e27dfcfc924713d4e7a98a7e9eab3d5453f4f299b2e366a7ddc9bb1f754afe4dd92be9f8b26f495f5241a482353a96ad2d51f893f0e96a8d18a5db4b546895243a4864bb26e0d2431a1d3f169218d14a5db4bb46884f559eaa29aa7accf551eb13d4e7aa8f52a587360c9614f6d9b024b0a901cd7f24053d366b18f4c9e9f35847a752cd9a4a4b327eecd2325994b4e66292d2a603330c9694dbb994e36ea97fcca51b753fb66518feca5d332847f64feb993e3faa973cc9d1fd53fa664d8fe8a58f32647f44fe79fce4b1c64b52f3a5e63202963d2f318f9491e9238c66a5e7491c63152f1a5e23132923d2f118913f067e08c3aa5e33f0461b4f4198463d0296ccc211e813d2e60f8f4aa5af30747a54f4998363d22962cc191e913d1e60b8f469e8b30547a350dba1b63d127a1cc111e893f067e08f42a1b73f0460952db97d64b6a868cbe925b54b765f392dca1b32f9496e52df97c64b7a86bcbe125bd4bd65ef92f4a5ef2f7497a50c9a1924bda977cbd925ed3f067e092eea1933f045ed52e197864b8283bcbc125c14b8e5df92e2a18f2ef497152e597764b92862cbb925c94bee5db92faa5fb2ed497d52eba5d64bf297ccbb125f93f067e092f8a5d72ecc7e0cfc1172949165cc8fc19f822dea968cfc116fd3cb65aa8f2c9fcb2d4c7f252cf96a2) (ReplayFast.packedGroup 6 0x2432b00d6010406580c48683a50e8a1d243a0939f12020dd44795603abde23cab00c745121557fe48288f32bde243423d890b11de1d14af4890313461eb2afec0bb210557ee545855915113a367448e8d216553ce34294f2abf324043749464abef243ca789538abeb46fc8fd55f3a64216d47ce5311920a11ec48587dd262157c602c8170abdf03d495955edaa4e4e0aaf5c0eb28c557a607a92aea4b745cc92d55e7850a2402af2c64111f1578e196916eabc30f047c855df9da6432aabfc3712afd57761c5814f02d156f61b595bcaa2f0dc41b595172bad576e98491d0abb316f488055d786e20dac80b55d588f2243aae9c14901de05baae8c7b1133a1ecaae7d3491cfa4d2aae6c055263d572e75f8ecf24c9572695b9008ab8f46b446887b0ab8b18cc99e55c3a07a52f440f95c2a8b30da4a2c55c39d9a46d2a2fc0ef28bd57061b483b7224553de47c819129ed56fe1b4836f2b7b545c71e53cf98b231c497f953d1a363154aca8c6d18f631e464682c125d23c84660947f279d56ee3d888d1275d56e63d4939d205621ec89155b7a02e23e280ecd55203a354aacacd1b2b2956d66348c82ab67053c8fe55b192224424700908eab2f0e44acb55af988e258c62255ad98660a4c61a55aba8023d0a9a7c8fb08f208e49a755a9845a4d3aa6dcb7726422de29e7cc4f279e31a47ee8c8929b5569e8159356ab270f04ac955a59516155454455a397022e6aad0cb2b200e2ca2acfc285261956760b3907f02923c826fcc2091bf1566e6858d0d2b330cdc19a8f1cab2f0dbc1d48105299d5656a9e942aab270da49ab559198f6259c63c558fa07a1ec2ac6c90f1e46440443191d0ab174afc2428fbaab1323d407e90c0ab0f30cc3508c34ab0b241479191010fbe4eba9d0d3a112c2423aac1cfa51f753ea647a92111f513dce48686491ee5560663d8c7905860aec488557f86d63c82abec8f501ea4302ab5d56b121d55ee8d38f0d20a955e61e19128aaef1aa49b1556baaea55ac81e91a6aaeb23e44049101299a16f49c4557385264d92ab8cc47053e3112ab7d18d268555b62408912aad723e42df9438aad31e9c8d754cb8756532aab3d2bf090e3eeaab2d18d2ac1558e7308f20aac344dc4999338aabf46349b7555d8ef61dd43bc916f1205556e19183291e3955667b29348aaaf3b943c58c7b1a1650aaaaacc7b058231e2aa9c6712aa3215c9c1554f9e723c72aa3c5572a8d5536486937b13324752aa5cb85173d5526028931eaa8f428c2a695459e6e3c7aaa1d39d104e1edaaa0c7dd10b644eaa9fc69f261954f668587971a1954ee4768053120554e681e9054aa6f214c9c5525ba4b6243aa93c5a32a4d409e81392b4aa3f547c4865535a0d24e52a99cc7b057e31e29fec67f27fa3ed2a98c4f70a1e3c7aa90c90f0a965484932552faa423c7aa96cb0123d62bfaa95cc5518da32349748cc1279e3f7468f92ed197e4b9c6438c8918f631e463482bf189e3c7462382a7188941067749040aa533ef49c855278b363c8a6fccdf91be609147d390a704915496888934b11da3d947b455239eca0592a90d03d10aa4152a8fc64b1126468aa86d50d1219547678f87292979546e0b28391120554666aa92b71aa5545e1c58f20aa2b194c40088031206059402a92912a271434476551191e23c7c93284f72291543e3ba8902aa1b4c2c11691a30c9623e2a85c90f2a1308cc47c55078e7e4682a82c90b0e524e3476987b2aa0723343d955019d164e6aa7fd26511f23c7c0c1854d223d53f62ab854d1e3d53ee7b29346a9f323e40c594f7829247f2a7ac8ed11e213dc9a38e892689538e2a194e2a9e7496c9ae54f1a71e3a1c9c154efa6ba257c9a854ed9f864f42a75c15923f953764818c9529ce5372a74c5470aa2244aa73cc33050a30d2a72cb2b02a22ca2a71c5491225537e141805526513a0674094dea9c33ba478f54df9cf6486aa6ecc3d25d231546608c6d279e321c7ee94dba5ce347c65f92eca2a73e4c8a988f8a9b323c48c69338a0a3414427f88f0a9af23dc8df8f1f0b8e4e12a6ac65f233623e41208f90a9a703e407491891f7a439aa68cf6b2681533e14090b6a99b169c2d28f22a99709fc99a54c98e8a446aa63c8450ede5316351930ca98740f4a3d54c189fa4d22a5fd05d296152f681e87b2a977086c8ca4e19a12e386488454b9a8f61ba4a5bced51f3d449e8989127296b45cc4875221924204049104e1f91ea23dc0fb8417030646047ce83b1076646248578f911baa387c78e54b3a632439aa58c26d1fed52be478864324ca4522a56c8f10c86499488354ab89fa23b2a54c6ed2811529e27f8505208623c2a52c9e326322792a51cb7724222de2a50cc7b18f2520436285150a3e3c7aa4fc5bd286e493aa40cc7b18f252043608912a93b35548778d52a93741a43f3949520022402a4cc65d0cda49ea735c8ed095244d4735925ca92f2c0408e8afea92b4e444a69392a92703d407d80f726761414476549191f205240c893baa91f0ebc14390b6a3eb0a6c8fa546f829a51baa46c505095a4d0281ec78d2079522e47b93b729134cb4a43c08d010e3c72a42d32f02b64eeaa41ca8b012e2a22a40cc7b0d9631e2a3fcc4705463112a3ed1291caa42baa3dc7b313421ebaa3cc90f1216215c88b882522754d7e47a90c112a6)))) (q (q (ReplayFast.packedGroup 6 0x394c80456cf91e21944b6756d98e8a23bab6bc8f1221644dc195918c9c374e7c70d9354adab23bc3a096aca0eb41d441f9354ada71de43d956d18ef223c2b67c77926914b4e9e58c8b25d2330464392e7197e4b4c64192c7197a4b549668d1b1a3d5b365458a892b4a428c47c56cb9e9e5b2668e9687a482355a7eccfd92d0d58661489618aa970a4c47654dba1b24b745ea90c529b6552ab5accc125a64bb4b5a56c78a023c7ab62cee90f695b0e2de924eaa07540c8d156c1921607ec47b962b11dd5afe294933eac1723d407e960aad7b41a4b5dd3192721539e8c481851f2156b6ad694e711d95ae603d8f1cad6f4b4c96a96b59a3e3f72b59d02b24355ac6580952715fd5abe48788932a715ab69a094b722e15aae9a08e7b22e14cce3bc87aca9472ddc5bc94a30b8223e299bc8f7270a26549c0519fa33e4cdc9998f6523b61a8447656a9a90e55e2b53c3c126a955eeabd927f234d5a961c9909aad47347c7a68d1d24815a860fe930b26b55a7e47784ff2681511e1c994471209484e28d9212ad3b07f4116827ca02323e42da9010ad37152c2a9916aad3359dc1d2937aa42714a49099486ad2f1bd44825695ab1223b2b49c8f92d23196432f88f70776243a8f4c38923d15a3e27e88f0ad1b4d24b3f9148ad1741849a554b79cf652daa98ce7b0de252dea5b87aea08f37bc82350d3a1a623c4a9895110ee6592ab44c64d00a223c2776d06907d644b28eec9030dd647749898eed0d323c7a7edc90f121a102c8048e5926993cb68b982392761437e486840b070e437a792c44d121952964869427210d4f3e47d864327615a0e0b7968302c95236a4688eea0a323d4081960aac7358e482893ceab2b58e48289594a8574144b1c942aaaaf58e48289556a9bb4144b1c94dcaa5758e4828952aac1b5834b1c94a520a23c9296ad63925a9490eb1c9242a5e35834a5292f0a5d75834a5292eaa47f5294b06923ea47b5834a52923c9ec73d8c7965303a94a4c0a7e3d4a51f8d3d4ea528f529eaf52947ab53d5a94a4f5286dd4a52c1a436a7f3d60d294a3f9a7ebd4a51fad3f56b068fd4a58352949604f599eb23f6a9ffd4a527fd4c06b1c9300a1935834a5290c89f835834a528fc0a5a758e496952cda0a24b32979d60d25e53f768288fdca483414492053cdac724f32976d63925d93706b1c8dc0a5975294b0692caa48b5834a529244a1ab5294b0690d4ad0f583457b5685ac1a2be27afcf5f1621582eb0588f4ad0739746f98f20ad0305f4479567f9d063b8c78f567d86264f1a849c775212559ee9908183233623dc42b91bf243559e6b028164acef4f141d6890aaceb3dac28690c0ace740ac1ef938ca06345cc48786670cbe23dc81888f8ace33dac03e939aacdf3fc44549019210d59b681e8f1f113e4152b35cedb24c959a627f937caccf23c4932939aaccb01547b4566392161cc442e8ff4acc3496c9859056ac07580c486565f8dda2412b2ec053065a442ab2dd02b10ae4022b2cd0792979595e8d896558d861af448956538c2245c2b28c8932c3d593e48788572739411e7309046ac9b23d41d282032329592e4789347131a4d22b24c20111ea23bc2da864709fe4df2b23cf6502c959168df8f1f10ba432ab21c8ef01ea03dc47a948d11d9590663d86c918f157ceaf985b511e958fe07480f91e4158f634c930cac774b1c7f49403ab22500a6f6cded1e41518644c91aaa8eb07d48c04fc991e21de49cd90410f653d6e7b585eb2af94c860c7932111f13d8e7af8b151ec53d66a528f59154a2a8c7ad8fc8ab23324cac88c94ac73339cb1c8901280e33a2b1ccce70e8633a2828c9051a9a58146a54f5f9ebe583657690ed15dd5296a5288f29f934ffc7e455879602166c57f54e7a9ce561c480533987625842b1ad1d72c6a05f44795601a4e64cfab01c3a5213558d6b1a88ef120a5814aff827d2c065804b03890d074a3fc41d883331216461c99c92aaac6b58d410088f2ac6b23bc48296052bfe58d445d833308ee11ec487890b11e605f407a95e92a92059448188ed1eca1b443fd87ff28261dbc3b196372c1a41a43ee8f611e464144b1c8f6b28ea5182b1cc90b0e8a43047f88ff510aa48c49a050519eca4144a1691daac1b05f407a816d1bde552447695e9120611ec485941302ca3d943a28477121e4aac988960d271a420c791885520d63c7c7de84831ec240bab1bd395125e3e2ab1ac905121a200448180591ee223caad0d4e52b4223e2b19c0990ab23c7479b9078ac63235c3d7562f8cbe1a5ab16c855271958ae42b92b8abff57fc0be88f2ac5325949aa5627830a3c82b12c90d20320cb48c3562392fe4cb2b10ca65290e299ab0fc90d20324d32b0ecc33051a30d2b0dc28b2c33042c85b52ada55a23e2b0bc20d08a55856486832d2135584e8c693b8ac2303fcb07c373299d58367b585052551582e03e90c0a7ab29ec9ea4ddb9bb644a2b04c8ed05064ca2a31c0ef28c5535e89e8961266d465e1958f1cabff23bcaff89052c0a5804b01890d232e0e94b03519791de57fc48589052c062434b0296012c0e4aac41487aca6734064479906924b65814aa495e901ea23b4481816d272a3d843fd90891cc6084c9a0917129a246248f588f90a0e13f482b933911ee17148cb94d70aba4e9ab03c90d2236426ab02c3951006) (q (ReplayFast.packedGroup 6 0x16c42d7890f112e0eec79188f72706167c78789130dca4ebaba8c5e311e6437442580f5040a17ac2eb9751209205bc88790151f1623e4b4894390bd6178c453857b1dde152c477916b22f14126824893512055d460b297512092229c9488902a1bb41740be8ff6aea3405c0b688f92d2250e2824c8010dd61e0c94893492092410abb0c8f301ea59dc102974f254a4e7c2f585d70bc62434bb0817d2ea23d9486e575191e60dd4480836b06e205940b7910f071240547c5957f11f2052cb4888ef22f24ecc75f872f24c94376479974f2cee08149cf92a52ec205f448680f506ea24042f585e90bc65864792909b20d60e4c48190dd017a0144ba888ed096243da86ec90d2e9e59dc2f185eb2c32426c1c990dd1205586685680bf26915d8648680f506d60dc42f585e31fee4ec482e969111f25d8480a839302de240cb0c8f65017e4372781d01502dd586648283751202240c375890d01ea0dc483482050bd617a42f196771e4a426cb0283892afe3cccb0c890f1fee4ec49d7915f20ba16c4a1394992336440447c95d311ee072c7818f65017a46249b49149218639c400b8e6b26115866792890d0776103c47b971311f15dce9dd8e63223d54567e4932cae9f17ac2f485e32cee5d3c47982052a2a1de4486847b08ea3fdc9d8890f20ba457cbb9961911f1545647980f5040a4a44a8a8ff727625c9c82e95d102ca2404bb7837511f25a449ab551591e6241407a820508f611e4137890d121e0594a8a8f752ede23e2b93c8f301ea08147fb93b120ba05941c9960507220e2cbb796e111f2234cb899691121e23dc8b992bd23125a0c7c8574f92061ddc47982052cee5d3c487897b120a4d5c37683750f5a24043a088eeae9f23cc07a974f0eee23cc10285d70bc64ec423d847904de09744868905109a212c40086ed2e5a55943d691670f6248ec46695bb20d24e549c888ef0e825d7448094ff006e5c9c476574f91e603d410296772336072c482865f11f2199c47b82410cd61ddc2f585e90bc61bb43d691670f623afc46987910f1240f4b96847b1fee16c4ba788ed2e4e39aca71574fae9e59c421494feac3323cc07a82052ede5d8480b81652c32565c83e82cb059e0b1c476890105a2467c25688eeaee7199c47b890b07824d5c72794d4aee347fc790576f91e603d44858391071624d4ae995bd1e424d5c72a9394aedb3184ad78c5eaed748ec8d5575faebe23e2bb4c3c3061a4d5abb3d1bf11ee484c8c490aeaecb4174479805928a55d8e10288f2aacb24343b288912355470647891c12ab60ca403c9564aec303d4aeb575f9126197c859575d921e23dc90d9039237e440481d575b91e612b425789012eb30dd49c856b9810a5ae2ba7d05d2e9d5d5e20791d8aeab243c47b946b10ae410482a5753a0ba591c265810311d95086206841728415d46479838f01ea072c9c88f8b1c9e37c4790574fa28a040c0b255518246046caa8574d88ee11ec7bf890eae971f9c94d5749a88e4a6aba3c39312055816b028904ad0b23c485696669e9b23bc39885252659527ea4f88f4a48349047a64f5f9ebe2c927accf592d093bb60ca8183267952e63bd8333121956f61b895bca89f513c476566dacda243a70fc4151c3d534ea6988f2ad435a8447d5633812658caa6ac66729a9488691088f29cf739eca5c4e6b9cd623baa12d42512155116a228904a60b4c144785737ae6e23d2b82d705121d5c96b9288f0ae3f5c7c47856c1840e5b02b74d6e911dd57aeaf588f4acbb59744785669acd223d2a31d46311e9517ea2f88f4a9970c44a655553aaa623da92fd25f11e95706ae0890aa98f1cd4a635057a4b6415a9e2d3c51dd95b7e32196dea6730e3499c5637ac6e23caa3ad47511e95586ab088f09f533ea47d35495a92a23caa33d0ed28cd5136a268904a08b16548225567aace23b2ba2c511108a4c32ba1c41308a55d06b2588f8ae7f48448fe573d84264d32b9dc3c11e415ce61c4841526995cde323926ca8af1ffca2b573592061dfcb2f87ad0e6e23bab99c80126f55cc644990b2adff31a463596ff18c15cbe4858d7b107e363c9e855b5989e56d2b96c90d100246aab95cecd22755b9647b86592dc95ca641f907325495c1611f9704adcb16d4b7257278a1a132c2bd50638f16418ab92c50d2e47132c9a4572181ee23b2913d5ad244e240ab8fc4ff26915c76481971b8eee1eb2b8cd10f1c7e0592b8bc6f125664ad2b8ad073086648ec80f5073acee41cab89c8fb0cb24ec2b88cdc11a415c3e479817d29264e42b86c90f22e63ffab85c8fb0cce4ec2b15d62b12155c263bb8902ae0f2ddc9908b78aacb5594478546da8da23da811d0231dc24deab82c3bb20115c0e81583e320cd5c069e2883f23295bfe62f95af25f15bf647b91bf2701376e6ef8ddaadf732fcb5a56f98c224e3274fc8f710ae3a7ca355551aaa223da93bce7d24ed5bde0498f50adeb3fb4b5a8cbf2de74b9c7f5959119055bc6486876928c15bbe8df938ea8d751ac47b56ed91f2224c9c451b9a37223c29f5d3eb00295bae47680fd00a600dc141807d26515ba627e9340acfb242c102967d273d5b9e48582051c354126481869b20913d6eb3b8f5a9e0b3c1474b8f22adcb4e0c76d9384adc742b48b356e1921a1de48d556df91f6191c47a96dd840205f49a856db9caa) (ReplayFast.packedGroup 6 0x347cb64580187723ffabffd3c11e9e480c6c856a5ad4a2432bfec3932c29424e3a09092aedf4a84b5657f9a0c2240ab9cc3b7202952e69509340aa172264448950aae130e4480a5603a542424aba8d75111ea0dd4480890506e20dac47797df0e824684b56948d215a5f044769603121a421c84d96051cb64094abf905d01da505c95883932e1223c2b01c8ef0e82523447696ad2f82424c32789032c86437402a910f282d5d461ba890111de5f7c3a096ad2f8212b447680fd120a0dd44808741234242b41b8836b12a25d4484396032c0a396c812905d212a52e4be388f124c65ce48a2575181fa0dd44808741120a5d4484988f112060154bfd97f92edd5f867b597e0aff71d047c457f992a2193c328864511e223e402c925f20fe55fa937c08324dd5ce648680f512a21934321919511f2062cb9c957eafe75fcc48654b99f120144a5c57f791e2191447c805923815726ae4890eaa971a84aa557f591ea060c8e656fb990e320c7f68feb2df55fce835838926995fc6a718904afdf24343c0884926f55fb665c9697196d539e1b888f729ce55fa9d6c8fb2d224eb2bf5d25b26164152bf4d06906ea4d4abf3d02b10ae448abf2d02b20a95f7e1ba97deafc741cc1d2954cafc313fc86057dfafb224128b7d16f11e15f762659746addf23dc42e8eb51d5e5bbabedc8f3272224141ba97d98de22402bebd02b20d221e49aa57d5a2321eb2be9c8f101aa023c9a157d1a6f63c4c8d157cf91f64ec4b8986611f215f3648691a3134a407abe5c997284e23e4bc88e1eaf934d24762968caf8f393c0b28e39221d5f160fd82072f873e0447b577791de5ddc3a296acaf8312d44775795989e4b9c6378c86af7f41a443f939ea173441c9a4809b217156a6ad488faa5173e2c9c88e4f11e65e2c1b889012562443c37888f11eca0154b84928aa78723bcbbb96d4a0e741cc9e156458472591447b579791f64a249ad88f7046658ac4874ff191e63fc4bcb817d11f53fc61d2890b036e06f47f889052f7e4434bca8900af7f5b6448557bd8c8e599abddc4ff11dd5ee6a0a9608af6f5e3c48057b5af621ddcbd9c6ed0f595ec63a288eeaf5f0e2420a9186af5b08b49ae57ab91de242c398932d1db63fd2949c22d04664a4c47b57a992161d148964f159e323c549c457a7a0c258f2bd2c8f7215e256c87e57a382963c82bd0c23927593e667cc8923272d5c96b9288ecaf2f5e5cbd090dd11e55e861d2890b2f4206dc0de97a32f2a2402bd1c3a512165e847f8912d0fce2412bd0c3a512161d14477579fac0a20048c3579591e64f14bca579dab9a240aa58d05d29615e3e47991892c6d5e6683591eeaf1340044795795a0024e42aa8d06720565e32bcbc64111f25e5c207890f082e17841d2890b036e06c41d98ff12aa2085cb6c9794aaa323cc32088f92f2e103c4878415086210bc32685e10ba20e9448581b7036206f40df83b12aa2509cbc888f7292252148f7918929aa392c790555191e65e6c80b95511f1658dcbc48900af2f0e94485979711e606dc83485e1037a5b64bcc978f2f3741740be93a8af3323cc9c888ef2eee5dfabcbc3a512163fc4896874511dd5e56833979320565e32bc9c90b10ae419abc7c64111f25e3cbc8c24122e623dc33b890eaf1f3fc41d290672056190447c864d11e217840db81b10766447c04a978d0c224cb2bc6c8f7291244a2bc5c8f3006e5d62bc4c8ef2f0f1d2c8bc5049a09247aabc2c4ff11dd5e0e12d93b0aa273d9402c805511e2544cb675781921e41e442a878d23695dfe477874526815df64a48166ad1f3d9402c968f26915dee42e938caef31dd48d55777895e12d4476803712015dd625785052269467e3288696ace3242c1ba9122ae931f9cba454e3921e3ca47df94eca9af13cc27a96eb11e939964818e5d1cca535a9ebd3d704915d26b029748adbb5b7447d576f840a0dac1b880f521ba52e6b4181caa15b42b4a5c88f09fb740c447b57278eda599a818c8ef237e4cb2a2ac7792341412679f9526a12b23cc10290e71f1603acabf5619a31247ac9c15677ae9e220447982050bd6175c2f1967701ea4374b0c83f522f24e42b0cc88111e62414b0c9001212a2402b0cc8f321ba20fc486887527223e2c1b8836b221e3d94b0c909d071246248f588f7294a4e0a84ac83f121a468484a90ad12060e4c84e50f79eca5862ba7d74f21ee1d0c82488f30bd6178cb3b94551fee1a5c81890dd2e4d4aee32c88f69c47388c88f5727921a11ec479820522f25c9c1b8836b07c24aec7c58fdb23123c8447b8def1be21964a1391fc9fb72434a118fdb269a197c8cd8e5d23f94aee0d5812f25763e443338fdaae4f23cc07a9390aec358149a65455ae9e43dc3a1904911e608142f585e32cee417407a88ef291a45e499688ed27223e2c1f8837106d64ac48878f652c3245249a48f251d8a3b8c83591bf28a943deba7890111e6081487b80f52ec143de47985e321b94126ba788f30bc603d447990dd209150e6b758902a09323cc102976112021d0cba889049e1f015448157518ef24682bb0c8f306ea4e44a039000abdb57b447b574f91e608142eb85e32cee5d3c9cf92a520d20dc41ba836b2056241448080f52ec2212c86e97511eca05940b79679202a397447c957f2d22401c79993b30d2e5bb49c485450a9e))) (q (ReplayFast.packedGroup 6 0x103c213821f0426086c20b9343265e3dac70a9387309641a440e882b309e23dcbe9948928fa23cc0ff918920ce40aca4557d391ee41a447797d311e64624adf94b3215e521c89a55bf83fe3c2abe9c74920d240ac43b9123121607fc479584f91de243c80c942723a24ea43038267265a1d24bf3584b9eb23d7c7b18acd2946489cbf6984311ea610448692af21da41cc02c864d065a190447c983723ea087c9978f6b270e385453d88ef2686103c48784271fde105c10d82131c8e405479e8bd5172248e45a094e516764b3c5c48ba321a22a94a4193ff1f9e3f64587814f028e05246c797a9309635f4c2791e50b6e5f4c98194572056182c30286071f9a32545d58b01265a44d47ea90c725e61d244c48b2321b22c7c4808c61166e3d04c038b332b7e51fc5c28fdf22463edc5cf8b8104ce43145cd8c0b21ae4bf496b92c525ee310461f8d5d1e8a538c61e9638b09f391c47b83c12b7a3e440ff88f2ab7b462447957d39eb23d7c7b18acd29465fb49138a7b11de103c48790191e7a48e45a094e516764b3c5c48ba321a22a94a4193ff1f9e3f6458792af00b20cb4a1391e50b6e16e48e890552606515c4108fcd192a35749d48fd529c65f4c13380d71646346c59b953d207a433c39b8b8526824cb45cf86090c064b8c5d58b0111e6436486292f32b7a590c7a090d7163e24046308f4b166652cca3f8c411fbe2c5408f8fb718ae2e049e9958118e22e6c92493cb191656b4a0092f725de3d2461f94dcb097243c83983d707de612c3a2888cb09721ec42b978ca3eb610c47a98370c8223e4c20890d255e391c80a8f3d20e60cb48c3897923ea23dc477890b21da23d448697a90fc6207441588f301ee23b428293870b6e3c8c789911708ee4ae42ff93a8a3eb6104486832d23ea20acc2588eeb09b534c48051f5b08623d432088f93082243447992af01ee23b47239837029e462480a8147029a052487688ef121a0cb48c38979121641cc47a94290a0a24049c38fbd309647d43a29066a07740ec78f51f591f20654486832d230e25e4485902b10ee182c8fa82691f1d47d6486832d230e25e48399429120223e49d4978922fa447c9db8095011e52247068e132742442417491f4b09741cc486918712f25ea2c24d17d2751611e37887ae9eab3d547c858458e7e4432c21d841121a57a447958418c9e23d402c816501ea23cac1fcd1b2a7a5bd2c1eca651286299ac1dcc4f307331a4b7ad7ed2de960de02c8168ad875b0c47a583591f608040be935cac775014b1d583391de1de4816903109e252f2c18cf59159a528c91397ed161a2c8459b90cf170a2e7c8628fc71f9e3f645848b1d16663f7c5c08b9b25fa4b7c9628c3f11f22f54a4192f726063d147e68c3d25e631549e98c6d24923234a008dbb1e863d1c63496f599125bd2c17c8f9305b06347a8c8f90122447aaffc8ad2bfd5bee8f2962111ed472e7ac8f631ebe528c91397ed16764b3c5c48ba31fa6434496c8b15161e2c8459b90cf170a2e7c97190d925ae31049e48fd5163a2ccc7ef8b8117364b9486b92c5187e316463888f32b5a4bdc7a28c3d18aa31b46468dbb2396313cac88c692df556b6a5195ac9bbb3d5c9818fbb15162a24b668ddd1ea223c28e5cf591ebe3d8cbf69227294648e459d92cf17122e8c86892d91f6e2c545878b21166e433c5c28b9f25c6436496b8c4118ae31c497f88f31faa2c745998fdf17022e6c97290d7258a30fc6298c6d191a4ba4b5a8cbf25ce32246348c4f187a3d1497b95ada5fa4bec5d59249292e5c1e97993d2a7434e844804f639ebe2d047b14f5f9eb22c547af54a3a9465c1c47a5227a44e2404ad691cb12053a867508ea323314c56485883b262960aea4a905f2afd609690990e0a2bb23ec322915cac134c64a4a4f59959a3d6280dcfc71f9e3f44551948326055e8ebf68c6118b231c448088f529462e449e5942b187a322c7a292e925ee5ad497e8cbf17364b9c5c08c871fbe31b45998c5316562ca4a3f97a2ab475fb447a94a317222ccc7f18b85173e431486b92c5187e50ac61e8f4525ee4f4c97e8fe12b4558764778f1f237e1cac8b851cba3965874476532ba656377478e581d91ea16d43239668a9bf537c4765829b05260744809287120a406c10388f2a037406447a890b1fea23cc4a781fb11ee23bc42e8857121e103c47c86492c9216d4a49921f11e24df4959850b11961d9478f5829b052242c10388f2ad973644a9e92031b825b2a787d279206160a6486923b303a2404479894f040e07ec47b9829121a23d478788ed130e5ec48058f4d1e1241e495191d50ff22412787d0ed1e1e243432985d911e2014480d96052f6247548058f4d20f160a647781fb11ee081c48688f530523daca53850511da03dc01b9609120660947b4582991de4e1cbd892b9304f181c9965825ac0a608e3ba91d49e1f5f3480f8f0f120960862da864926f93c3e7879678b03b6074477581f9de6205ac0ed81928522412c0dc8f50ca613fc99d5819840e23cab98c8f90ce25cc2c0bced31e3d6056454961eb0273c6c78b91d0b02323e42da92650c8e42cac07cd0b20c63432c06c55d11f1602e1db890eb0130ee49ac58079fc66016a728b32ab5f31646388c7318be56bc62955f591de45acafa5803a0564d62bd3d16b2f4e3c7ab64d2ed1b82) (q (ReplayFast.packedGroup 6 0x242c3a286ed0a0a23b428584f529921eb4a5487631fea4e342ef85d5213a41a4b56838f11e64c6486e80f72726526c82954a7a94e616ac1ccc6d189e3234c1c585b89ea142c728890f2d26616cc3388f7260e103c47c9855040e23cac33c1ff11e5616e7b584ff30b65a4c27a850b1ca2243c983840f11f2619cc2a897d20324cbc28288ed11e605f407b935b240e19042ae961d26324a2ac2ac8fb0c825c4ac33d69309ea142c7b584ff30b6442c728890f0dda619c28288ed11ee0eecc2a84791cbe44947d0872b241e5ab2855c3112155483e47b88ed11e605f407b93193055449637687ad2b7e1d043a489012ce223ca983c90d0eea4c1ac2ac6ed11f66164207840b11f21904a5888f301ee5e2cc1593c31201616ec2d90ad0dda5a4c28288ed0a1613d4ac7890f260e103c21a88f930aa23dc89288fb040e23cac04c30d30114496a13911d0c821a5ac2ac1ff11e54c1e486923b100246ac2ef91d4ac5358a4952585bb0b623dc85686ed2d26142c27a958f121e1ec48c991671e3e3ba498388fb30aa4d6c0be88f2a60f6164c31c40f240d616e85686ed2d26142c27a985b30c656fc053958f121e11e41dd890f215a1eb48c998670e821d2472f8901260e4494ae0907308623c848d1890d0c925242c31d69330b642b4376850b09ea563c487934f0f5a618c3a2874908624c1ac2dd0ad0dda142c27a88fb30b61eb472898590e8a1d244878431241d6036545948330195b5e1db836926b1617e1d0836f05160e3c08390b6ad275a4cc2f96d7294e5d82b44c477121d5d86485874511f613fc27a9760b02f3b9cc0b57618dda3dac3d69409215a1dd47fa910b20e6099484356d7ad2623ecc2f820711e5619e8bb90631e3e1cac3d750ab851242aab49d69330cd56f6b6d9392b0cf242c28288ed09fe142c27a8f6b30b21bb43a294c90f5a50243b18ff5271a177c2ea908520d21f9c02888f31202442c01b94b12f2a5ab41c480f72c124e4c829d1eb2df95a4eb49985f20a6142c27a86ed1ca2619cade820711e556f6487850511da13fc7b594a72b7a3fdc82e911d11e60e3c0ff80f711ee05bcb8988f92dae051c0a690152db60edca0b90091ffe00d40178e051bce2442aded4a709fe3dac320864f11f25b5cade864111f2193c48784ff0a1613d42828f6b215a446c1958325014e1ec48b387410a623c748ad90631e3e24040c98fff20560f541db97612d11619e4878f3707723c7c8bb8ffe9ca31bb4728958eb0cb1cac7d056938a1613d4c2cc90d0dda615c3ba9192a0a7414c4ae985908ea5a4c48758598a1613d4c2c890cad275c2ca1788f2b0b31dd4c2c50538a1613d4327890d08ea61644878e519f421caca615861a0ba5044be39390b09f2994981585f89ea617c7d0872b1e6e1dd448690ad309e1bb428288ed09fe142c7b594c328f65024a5b890f20c6618423b9187210e522c7ff93711cb241cc7288ff51e4244541d188f700a2414c997921b231a5a4ac30c90f121a13fc7b594a722164cbcc3084751e4a3ffc1d183bb231a23dc47c86412e25618628288ed12163fd49c687e70bbe41a448094bf11e6400407b9390aac70e841d1918d1e3a447c9dc81972ac55a26476968930c1618e376850b09ea615c8c9c7b122ce3b9c78f585fb09e529cc2d86ed0a0a23b427f850b09ea3dac3d891670f5a563c8318f1f0e8a1d043a48531121e3ffc9b88ee71dd2242c480902b076e0ee41dd88f730ae617c90396d730c25814bcf9193269a029ca5883a10c8240549dc58619dce3ba447b92072dae6184adecf252b7a4cbac30cee71dd223dc9038f3911da029c196832b224245ec78e921b051a19648ad93b91bc240540839396a40f23e43209206a32758149a6919d23260e84ab1585f9216200432788cb20e623ccc2ed751273d616e28584f530b31bb43d891670f5a563c78f8745121e3b9c485847530af2434400864f2ef1613ec27985511f6142c27a87751f42243439584772986243ac2ac8fb0a1613d437695bf2b1e5754485585398b24b6ca1558518e821d2492c8900ab7f5ec4bd9548ba10e38fc8c357d3806e4ca2c27c8fb26b605f4479584b88ee11ecb15890eab7b0e8c8c651f5865a45529bfd0ed01fa4dfa723d6051ed15e56476828b02024ca2995c8ed207a530c3d789031ef63ff41418311265550aebf68c5918aa31cc64592e91b765ad4a158cbf2eda5e52c21c0f5202d61064828acd308224341968d8f308623d45c8864d0c822d049579837154a23e45ea80590292520ca72814f27fe3f3c7ec8e472136420c4be9019043e243c9a1932f04e223bc53d9205181647d480a95bd284e47949d4930310423f3447991d91aba35f4a718d1b2a7a38543a096429c2b2404630947f239556f67ac94a3244e23bc8fa827118163dac5878d8f11ee2eb4ade8aff16122c8c59b90cf170a2e7c86290d7258a30fc70a88f31ebe3d8ca51922724722cec9678b891746434496c8bad218e436496b8c4118b24b6c47b9205121e03dc98c88ed095a2c544808c61163a51fca698c711666314c0ff8fdf18da35ec5c08c8d173636ec97e92f71e8a30f46278c69307e3574a714e1591ee23bc9a088f30e8223bc9a0874912023ef4bbf91fea3eb03e44794e47b08623d432088f90c9a60dc0a79841121a4abc8768059065a41cc723901523ea) (ReplayFast.packedGroup 6 0x49e499851f5a07a563ca5e95d12fbe1d244808f7b806e3dea865cf6b09fe6164481850511da62ecc57850b09ea432c48691f507265892865d8bb315e08e447b823311f23dac27f985912061414476890524b6142c27a90cb065a47d48088f1f2bbe1cac3d987af11561bc48758901215658ca865d8bb08f23dac27f9859120614144768053315e142c27a88f3040e432c7239692a19723cc103823311f208e447b85b508f242b43b292792216577c8df825521964bc43d7902b2fb65f7c83a937ead2708e447b890d0a1613d49bd91ab261e542cb4995df237e1edc86597df205641d2b12c23911ee08cc47c890d08f60cb4b12904f2a8a43aac5ed1eb282d55162ae95452ded62eec57850511da6164481805309fe3dac47d917d317662f432091f511f24ea41088e50b17b23ec8be97832bc562eec5788fb22fa243432793b0aae723eca58957311e562e68d19847b02e1ecab9fd73f11f14f0e82e8ff6b15f141447698591206014c28584f51ed662bc9e18479120a243c81e984711e54cae48687652655611e47680f72f7224043a09846a78762bc28288ed30b2240c02993c3121a0e4c7b488f2a78762bc9e1864f251623ca995c89123a94a2e103817d26b54f0ec5788f330b2240c28288ed120a014c7b580f72f72240437880f702fa081c9e1928ab003243c20798009c530c4499a5331a07a23b448180530f5e4554b4b86f12fbe24041418037266238a49954ddb9c4e376c78e58b7afbe45cac59d3551c1a448ac57d859120662bc19688fb0a0a23b402984ff1ed662cc320864f23ea23e41c998b5043e059c07b88f2a94f529c48258b5a10625e48c358b3b0b2240cc57850511da62cc82e8ff6b16723ccab9c0f7255d625664a89031c6e5554a8c9894b15f23ec486864f315e41747fb4f9f94ca484c53350b5a16a23eac57d8af0a0a23b4c2c890300a613d47b5890530aa23dc47980f703fe5ee448086f10e821ebc7cf93c31da24e4499490692ae562c61c58391283562be47d890d0c9e141447698591206014c27f84f51ed623e47fb8905223a3944479815f2f722404378874127861eb47cf9329215a3cdc147918d22a962b63a08900b0b3616448258a591f262949565891a7a63d149249869280231547a19890b147628c47b58ab8e8a530ac54cf3b23d5629e1e1830d224562960c98f1cb1471d2429897e7243540a63a09028aac7558c47c58a18e921d1489156a3a5da3704b51589fa77237cc88f589d876e0ee480a9612b0cb40f4a6198650f61626e01b931912021ba4b6a5899b0d63f84a7293d2b12f40acb0c5895a8563f0ac49c28926516246639988f9e8e31bcb7f988d991a36ecb7a580d951261ecc069544b117603478f58899bde37c48fe5887a58e5d82c42d0d731074b14903588196565334594587f8e821ba43dc587d907e242c1dd81ff20e961ee54596f71511614e58a88f316663f7cc358b9b25ca56b486b92f7258a3d14903986930a561e6486877526f561de7ef986ab0eb23cc0ff9220af9b243444997ccb0e73f348e5587194ca14a4533586f877607fc89156e5a3d65b92c36cf4530d148e680a973ea5e300dc98c890122d645c2b5ac8f924224ab2ad1cb911f8e3f3c7ec8f591642483c5848b1d16723f9472f8ba31ec6431c97092d911f22f54a4194e521b24c0c96b8fcd30ce4bcc9e495a2af4760345445645a48e3f7cc358b9b25fa4b7c9629207285661a47a292f5a5ee4bd45e9940129ca39ee9e99248a95331eca154fa183fa0eec83a4f999f3223b2a70c05102c9542647b88912a1145ce834929aa4833d1c63796ff190e5bcc641985b258e4bb4bb08d1f1b8234746ae9240aa133c7c8df95089ca341740b780f711e55a4e48582070e821d2429889012ce240ac86555df847223dc78f91bf2bbd6166c2c96930a1613d4728890f22e64ec411988f9047223dc2da91730dda142c27a94e11f421cac29294a8a9c308e447b91930f62459ca7090eaaa13219490d58598bbe173c37696930a0a23b427f850b09ea3dac0288e51121e45ccc2c950911f608cc11c88f911ee23cc07b817d1ed205bc1c78e7b12165ea4b3196450e8a1f8c7d087b7200e3b9cbd14e7b91f623cc0be80f7040e5e2c48092a11cf652a6a54921aaf473ba49d35509a2e6014432088f904664ea482e911d11e60e3c07b816f0422405499794c9223610f4220890b0e821d24b6b8900b0b32434c2c86492a1223ea913d2272f45568e91395a2adff489cb7f4fd9959a3f62bf6d7ed2d694b4ebf692d2ac735fb4b1c5595afda5652aabd7ed2aad5376bf694dcaa575fb4a95560d959a489cbf6960ca947528c566922725e14baea518acd25d548fe566923ea47b2b3491e50db959a436a7f3d7ed159a528c9138fe69faf2b347eb52c1959a4b027e6cacd1f993d069138f40a5f3489c97c5301afda4c02864d4a3159a43227e0d4a3159a3f027a3d2271e8d4f36bf693cca5972b349655245959a528c92252d9a44e4b6286acacd29464352924d4a324913d8e7b194a324713f4ea518f631fa561aea518b80b0d3489c61e5761afda32f27afcf5f16753d667ac8b0ea41f3d7c59e5125a9462e1272fd4a31711481e9138c3eb0cf489c620585bafda32fa829d7ed19814c1e7ac8b0ca94f3574a715693ad26529c98384f50a163944487840b12fa))))) (q (q (q (ReplayFast.packedGroup 6 0x23cc7b588f531c6243447b92371d9223bc8f28bab240a36346bd8b931ec62c547ad826914f6302c7fb93a91f8e15ac32288b323362a9447c8bd51682482c7e7948329ca41dc9e88fd926063d7c96c8f591f9a4b3c5908fd51cbe2cdc58e8ba3219e2ccc86391251fbe43645cf986b25ae43145cd986721ae4bf496292f7240e3d1462c986925b6578e6ae890512161d1468d95070f5a1ecc4808c610dda240c64a96eb29ae25fc8b8961d0c22555c9c68fc310463552c6ec905121623dc47792b910ba1d1489698451202242c3a298e3121a637c47a88f331ba240cc77c7752f6563764858745121a5baca6b850731ba41e441487b3302e4752c67d07b226d39f6a3f960ca7bf37dc9f093df02aa38cc09258e3b1c62412c7bc90f24ee54e2c71d8df11ea242c4798f6b31c615ac4778745299263dc48086f10fce6114b6a977725564e3445b897f246e50244768f311cfa03f49af88f710ae243c4be90832c0a633c82e98ef31a657a40b08df32bc60e3c99793291f4e378c6e281a103464f649f28fab1c12027ac7bd8f7255163e68be825d27514aa648588ef0e8a29ecc71856b154a346c90298df11ea35ec5c988f31ed62d0407a957d1eb6578c7ce92a9087610dc1d883b3084e50a483382710fc6363cc7c8c0b2b424ea44cb917d233623e45ea94f9121e482ca4191cf031a3574a8c93d127fe23dcacd8fc31f9e47943088fd9260645c47e6897f1c2a23b480a9282b1ef637c47a88f303ee252c134890b11de1d14c718f6b31ee23e44cb93a92f3657a448186ed2eee5ab4a5b897f11da0144c6a98d32f2a3e641c484371bea3ef491b9393264247ac9c258f784d2302cc6f8b93162a638c2b58aa514f623bc47a88f303ee23dc8f28fc71f9e3f647ac8b21241e2d049678e5f17463d8c5d590c725c24b644a5890b29921d1468d92051af63daca4194e526062cdc7e690cf1faa4494a6d8b1d173e4b5c59990c530ce3f7cc358b9b25fa4b7c962920718b24b6cc7b83b3246e46ccc7793a92f96265c8cd866331ea2f5432a890f2416363c84192f70cae4f44b028389071e0e4cba48f4527ee3574a128f212a32240c6498c6130d251fcc788fc30dda51ec6388c55189e342c8d68c6d18d211743c992d32c82205ac7bc2691816637c5c98b1531c615ac5528a7b11de23d447981f711ee47947e38fcf1fb23d64590920f16824b3c72f8ba31ec62eac86392e125b2539459b90cf29b64b5cc339125173e4314a4193031f9a3f5458e8b331fbe61ac5cd92fd25be4b149038c5925b6242c3a28d1b240a35ecc7b9073087610dc1d88427034a4aaca1492b92c56363c630890f24164f446388d5d31f24ea44cb917d0c1e53e47a88b012a32566c9bf58f992161d14c6a882f31ba23b2c7bd8e30ad62a9447798df11ea23cc0fb88f723ca29eca4193031f9a53947e38fcf1fb209a4605894b121653243a28d1b240a2e4c7b5923723660634c7793a92f96265c8cd8bd5121e482cacd8d5d31ea420c1c7951931e163d648588ef29921d1421f88bf116e1eb495c92710c2223b4c79c97f22e163c65a08d7b1216363c84193d107125d247e18e151e4163be4778f6b20ba57a448186ed2d5a25fc476805131a663b610c932eaa576254a958f20b1d761ec98158e9a0ba4f149c858e3b1be23d448588f31ed6638c13888ef0e8a5324c708ff7296257a407a89030dda5ab44bf88ed00a26354c69932f086e4d7c91b88f704325c4c47c58e792fa420ac72d2b726d9638ec6f88f5121623ccb6c88ef2bc663862b684fd0f5a541c3769439a8722402af1d11b11de3dacaf191b7120623b4376897f2d59637627998dcb1bf616447758dda812419ac6dd2fd31b32cccc6bd87717356356028911ca19343247a49869240e56527d8c85720a956ce20a95b29c9b39347d858d380a23942c68c8f321ce252485258cf88ea4a6c3f3890ab19b0e441c59188b19723cc873939101f24622c64c36b06e2631eb1f8f02a8c324343b29460b08b611448558c5b10e3702b49d03d2d25630e0c88f90b18323ec33393b0a1c343844aa90fcb17f40f483c95d0a09f42b4aad8f3129794dfec188fc2a5e345f432f9129032623e2b49c90f234e4e7444888651e3d391e85687b6a15740f4ae855dfab363cc4c0753319f9a4cc28facb1d248d40468088f42a6633d0cb12d2f3202339eca0050cb9fb259767e78fd1154a55cead29302b1774b9cc2d58af9f9a4bcac2ccf6b0a0a23b4c2c890300a662bcc5d85df120a50a448088f301ee5ee2c5dc50511da61644818053317655cc1c98f6911e555cec57890b0a0a23b4c2c890300a63dac486883f120a50a448088f301ee5ee2c5dc50511da616448184ff1ed662ecab9965cb1773dacc2c89030a0a23b402998af1216243441f8905285223cc48080f72f7162be28288ed30b2240c27f850b09ea3dacc5798bb24b6241486590112c4a2434196847b2cba093c99888f2ac4b13d427f98590a0a62ec28598af2196404448789052c4a23ca808c8ed1206014c11988f90c9224341c98f6911e5432e7b584ff30b2240c28288ed31762414c57925b0a1613d48659011121a0cb423d965d049e23cc998c90f207a23b47b5933123ea1d243a292a10e56240478f96711dc25f92808c4f509fe6164282850b2196243c48288f32c4b3dac47691f5215a) (q (ReplayFast.packedGroup 6 0x243448295ef11de4dec3ba890300b205941c8838b31e250a448058f18eea240c479978f29ae23dcb319078b1bb637c47a88f31ed6637410298f112f255f2c78c90531be23d447998dd040a03d47b5890d31e2243c7ce919b11de5f34c7088f72f3647942b58f5b31da29ec9f558cf8e5648c29f5c8f511e60814abe83e501ea4e549c88db51f3a243432288f9031653940c6948317aa63845d58aa507d235f41d4890f240a36345c98d5d29c64fac34482712aba633c8ea80592232571a9f5c90f2a7a346c605847d27d63d8c83b8b411ebe4b3c72f8ba3218e43647a08b1527fe3f3c7ec8f5916422cdc8679125173e431486b8f4b30ce4b149038c5925b64c0c7e68fd5163a2ccc7ef986b17364bf497b8f4530d23154639988f1e86500492493d325e648f458090132d064ac40269582b1db5e6caf757cdb1e2243cc6f88f511e663741028f6b1eb65f3447b98ed2e1563c647798dd08f2302c68d8d5d120a25ec48692051b1a637c47a88f3040a2e4c58a8f6b168203d4abe8f5b1f3a0f941f483ab075235f4c7893c30ad663843228aa511ee2eac47c8bd523ca520c0c694e503164ffcacd95191f9e3f648a58a7b25524f44905866726565e6c9c8978b263223b427985072c394aa67af92cf1cbe2e8c86390d925ae619c9ff8fcf1fb23d645908b37219e44945cf90c521ae4b149038c5926063f347ea8b1d16663f7cc358b9b25fa4bdc7a2986918aa31cc7b1907725b24b6c68d890d1f86623c7a1940124924f4c979923d2a5a62543ba86ed23aa1eb43d891671dce3b049188f1f1cfe3f12c72c7750dda1eb28a5cf630c8a2f5483b92d911f253947af92cf1cbe2e8c86390d925ae619c7ac8b21166e433c8928b9f218a435c962920718b24b6c07a8d1b240a22e440087fd2bde40346fa979b202a2c24333947f163a482c6298b3327a231cc7ef986b17364bf497b8f4530d254ac63094638e8246829e1c8f511e608147b5957d075603d47ce8f5b121a578c48194d72dd613f44bf85072bbe60349e1818311ee4374af7961d0eca4dea9e1cb93162a2a949ff8fcf1fb23d64590920f259e397c5d188f511e608147ad95e31206016464a8f6b2afa0ea41d580f51f3a302c9028d8d121a3d8c47c8bd321a24b649e1937b204242b483c889314f64cbc79b987124164c0c6ef8f1d27a23f34a998fd5163a2ce48679125173e4b8c86c92d730ce5c4c5c988f7175a525ca3190c525e6546486b8fc3258a59149038c5925b54f0e47993c32bdd63c647a88f3040a3dacabe83a9075603d47ce8d1b1aba24144808c5f0e821bc484993332a621eb43d78903154a299c8568059265e377cacc98f131c2191445c88f711f2062c83d820b043a4174bcd914b0cce6392c78c8f511e608147b5957d07563b1caef890300b2557407a8b41240a63c481088d524164f4453d92a9296241ea954c8f511e6081407a8f9d1bbe55f41d58c0b17263d8c58a88f917a658cc54593ff1f9e3f647ac8b21241e4b3c72f8ba321a24b649818fcd1faa2c7459c90cf224a2e7c97190d925ae619c9e49713192a240c47a88f3040a55f41d480f518162e4c58a88f7175a525ca3190c525e6546486b8fc3258a591490395552b5e506c95494b6b1e352c4af758f592063254ac0942aa367571c8ea514d80b24e8483f914c9beb2c048248afea3f331ec63c955505860aec8fc585397aa4f2458a88f33062614caaa952ca96f41749d5528381ea243448288f907525bb444990210ffa401c80656f791ea0814abe955d2d3149de20f92acaebf108c8c457cd921a23d41028f6b01ea473cabe8f5b1f3a23e41d597cd2642466c44989032ebe469493b80590ac642b47638ee31e3e4cbc79b96f69c2b4174c589764a55323d41d483ab240a2e4c32f920b27a254acc348f4525ee4bf45cd986b1fbe2ccc59595a10c5a1ff4810552b992a4bfca8c8fc31206566ca954e099f9e3f62c71d36513024c9ac6ecf6b11e6637cc6e88f503ee3d6cabe80f5121623bcc71890d31c21d14bd498ed1fee43749e296092d5a20bc4824fabab363cd4c07565d9f8e5972c76c90d04e25574b1a937aabc724344009878b1c319148e788f8ae0f3bac78f558798aa3d8c83b8f5f259e397c5d190c721b23d0462c92db1aba2414a1592411f863d0ca4e94012b0e5c1c924577b851256649b653d98f124152764d19b121d6376c6e8ec920e623bc47b8bab31c624349028d8d1af6637c5c988f5162a23cc7b593d920ba3d6c91b826918165decb8597132762482c47c8bd527a23d8c83b92d9168253947af92cf1cbe2e8c86390d925ae619c53d91e520363f647ac8b21166e433c8928b9f218a435c962920718b24b6ca41930301ea241448587451ed663845528fcd1faa2c745998fdf30d62e6c97e92f71e8a61a4af190ad0eea240c02c98ed02dd5dee47b88ef23ca637c47a890527b223ccc6e8a7b1f8e3d6c1348c0b31c624345a08d5d175636345c98f63162a15ac32288b3154a23e45ea8fcf2906539483b8fd926063d7c96c8f591f9a4b3c5908fd51cbe2cdc58e8ba3219e2ccc86391251fbe43645cf986b25ae43145cd986721ae4bf496292f7240e3d1462c986925b6242c3a292051af6346ca8387ad0f66240463086ed105e209c4818c951efe5dec6aa96eb241648c49e895571f854f66c6e907331be) (ReplayFast.packedGroup 6 0x3d4c6e946124aa240c02c816f02ca0e44c669683287642f49ca925b2632392cc12933eb25711ecc95592fac0a58d4c96c0b102c964ae48588f3040205f447780f52bd2241448187452cbe504cb1b811b324e02c4b1a977728f63f2c9c6992991ae4ebac93c165071e5a0ac46cc693119562eac588ecb24b22049a05923920a1bc4ba55875aaaa50aac15d05f305655fcc3a592181fa5e2ac29cbd5162a23e4a4193ff1f9e3f647ac8b21241e4b3c72f8ba326063f347ea8b1d1672433c8928b9f25c6436496b9867218a435c962920718b231c47b190d125b2240c64a9852b23f1d04a2a55e191ee4624af08f20a997020ca65591d8a523c7ac8cc8f711f223d4a3a9235030603ac07f80a31ff6646274fd1bf1d3e3c8ac1dc51920f1625662c8c7125fe54647e18c55312a31b47908c8d28fe60eac8dcd0b1a1a1e643c98912b2335dcc79059179e6a61c65328a6730e2146c78f59159a1634343c59030b22720bc9c658d79666635cc485911904646bac87c6670d2d643647b98dd297a3ae4818590baa7a346c3d787ad0ade2a94c188a6514ce146c81e8f350ede54cac45c0a3223d57ee54495fb31153d4e53d8f52b1ff243c44e98feb1e3069cc7859099e0e41a4c83d7772929641628e932cb20710548c45901a0d24e42c7fc90f0ce24762753cea730cd54de48587dd2a6d470e8e18f1cab234e44b1b8373209158461d496109b7703ac0c58f9ca5ff4bfc6dd9591191563f6909933eb1f71e4437187aea96f1d2c7c452a9af1623b28a5d489276d537648685250a3246fc83c91ab2d933b9c3d9547192161d2ca3852c78dda234c3d855c78eea1bb4ae356f39e8e5bfc6378c8919065bcc963985b2ec25b22789c6671e2623da801c1f711f2060c80190730766554470593c2a00723e4a349003025a3d549e1553397aa3d8c7af92cf1cbe2e8c86892d911f2520c9ff8fcf1fb23d645848b23166e433c8928b9f25c6436496b98672792325458e8b331fbe61ac5cd92e521ae4b149038c5918e24bfc48192fd30624bdcb108f452a66322ca6e4f138782046ca6a4f119e223c4c88b53c3a2fa3c74a1092aca86b148ca1a5583a23e0254aa8552b98b2315463989032a565bac62f53eb8ec61dbc78f58edaa323ccca4e553f8ee254faab0d56104164d72760c72b1d822434279923124f24cac414958e9efb208c8da5825a37e6092c0fd3c92c8958b648587312c59624647c8bd331024bdcc4853f391f6466c9d44ea7a1b24b5a85ac8fb0c8a42d2a04d18b1f21613e9ff8fcf1fb22c247ea8aff1f9a074cc2758dbb1b64bdac6bd8d725f938ee79a9598aca7594c9c657cd8c2223dac23c6ed232545be102957ca72f354ca8c845529f13cbe1f483fb20a141ee7af92cf1cbe2e8c7b190c725c24b6498393ff1f9e3f645848b23166e433c8928b9f218a435c962920718b24b6c58e8b331fbe61ac5cd92fd25ee3d14c348c55285631ccc478f43280249249e992f31f9a4c0c5328a670a5614b4a405331a6064cc2c32c88f0ff24752a6cd23b085a407a99ad33529b13b1e5c89830aa9323d408283b121814a9e9538f1eb18b631468e56b7a02a3c8420e91fca9c3040ca7056259f9a58929fed3fd0cf158ee9748fed2b22321a7e0d05329463f046358c892de658ecc2d97612d6d5b663ba97b29ff323ec7fc899727516036afd980ca8e751cc48158eba5e655c4c758fccb1bf23cc47d820102fa60d4c78c1d52c6d6376c6e88fb31e211ec4858477121e637c47a8f6b11e65b6410080f52afa05f421b92af2a92240c476965f0f5a3b1c47784f330c939fe39594bcb1e3637447d98f1120a481423c890f2a7a346c6ae8d8d121a637c47a88f3040230345c98f63162a3dac5a080f52afa3d6c0be8f9d07ca0fa41d583a92bde4c846be94e311de494ca4191cf29ca23dc5d58f5f23ca4b3c72f8ba3218e4b8496c8e7f04b229ec80d93031fb23d645908b37219e4494a6d8b9f25ae4314c33907b2d325f8c8ea856b17aa48ec55290d71f9a4b147ea9207163a316459992db1fbe61ac5cd92fd25ee3d14c348c5518e6623c7a1940124924f4c9798b012a5a404c0a79683014a4ee283dcf6b215a15b43ba890300b241ec9974e7f91ea23ec0be95ef04023dac07a8f9d2dee4d742b582090416479cab088ed120613cc28386ed30c9494e479817d272a37c49c88db5265624347b588f92a9a42b42b6955d0eea035406b890300b24cbc0b781652e32377c6e29633208e37dcc5890131cae244447b8fa70ce206840d1919927b64f94432809f20f248c49298e271cfe3cbc7d182c9272d63c648298df11ea637447d88f304023dac07a8f9d02fa3d6cabe98f10ad6243448595ef11de45bc8ea942912021d14bd492b91f9600dc47684f30a0e611a8b7c8fb11e605f4af782011eb603d44858f6b215a3b1c8b797b101aa035c3ba89032f9a016447b932f02ca38ec1c598cd2d065e3c85e93951e7a240498c90691c921bc4812938b0f5e4c949d794091d5a3b4c75388d709e63ed443593f327ee607c7be516f9d8e42b447988fb02fa08047ad80f512163dacc1a91b722de23b448184f30ed2504c78f96372cc6075447b57cdacc641e4a1494d7120138ee481805911e60e4471d8e452be24e5489e914f1b8a37fc8b058f1b1be23d4c6e88fb11e6080407a817d1eb6))) (q (ReplayFast.packedGroup 6 0x41cc47988ef121a57f4c6e874530265e6c48294272992420c1c9890322c25ecac09d5fd11ea23cc47798dd0e8a2434af4890322c21eb437689049e23243c42b86671e22604c9bb51619d8a1d8c818564591ea23cc07a88ef28d207dc8e6935f03ba23e4bfd865912025e6cb1b55fdb25623ec47a907311e603d447b946911f257f448686452c8a41747fb4f2b8e924d5ab22d6452bfa243483988f511e623dc0fb80f526be473447792bd301a240c7959161121e25ec48298e528771d043a4977792020dd49ab516191ea23cc83980f5325623dca3491cd03ee57f4b2292bd301a240c47d890d11f2224c32287752e5a2412b22c8f311ea03d483988f728d223e4c9588fb2bfa243432290dd11e623d407a907311ee4d7cafe890d12163cac8e654a1a86a5282795c8ef01ea63743a297fb2efe5824480890506da6394c068902abfb41cc47a88f311ee4734c9588fb2bfa11d4487919b2f3664ac47a907311e603d447795fd08ea243c4828c0b11ee51a45e98bad17262d0458a9497260e2c8490792cf1cbe2e8c86390d925ae619c7b1907725b207dc82888ed26be020c8e68a7b240a6374af4975b257a240c64999271eca013402780bd016202ac5528a8927fe3f3c7ec8b09163a2ce48679125173e431486b92c5240e316496d977f1afa3cac48083752c6e59140ed94a726ae363c3a498e49e5723bc476874123421a6c99f8ec5205e3a14a61564597262c544799497260e2c8454493ff1f9e3f645848b1d1672433c8928b9f218a54f468d8dd911ea07dc07a83752c6e63c4bb481d903b63c74532935726061d247e6947b25e61e5cb228f2b18f631e41629160abfb23cc47a80f520e623dca3488f926be07dca2f992b11f623bcc6e890b2bfa243c4be89050e8a5fecbbf94c912024c64bbb9825af36265c86e577791e603d4af4939112063ef4c728389210557f6c9588fb11ea41cc47988f7239a466cbcd907311ea23cc47b992b01ea51a447c915d11ea23cc48580f511ee07dc9af945f11de23cc0fb80f531ba5fecbbf89012c1258dc7de97c7071241acafe592b91ea41cc47980f511de63740be8201218241448ca88ed32565ddc4869825121e11e4482890b0e8a5fecbbf98e528753e7e7b08f9f1201609647a907311e603d410090c1232a4144476992b2eee24340be932111de6374c1284792eb66494c6f86672ff644d448093410a320dd4b1b87490e6e07749ab9509207a5f92c6fd2051b1a11e46be94a7120a23d447980f511de05f4100905111da5d6c48691e5218264bc03c919514f63034c6f94db26ba496c701890319261bb46da89010e824ad4afc816f20d208246f98df927223e9c6e88dcb03424f7401f4db5921a1dd448286ed24b62eaca9e8d1b08f223d447980f502fa64bc03c820116822c545c98f6306ea58dc9c88df11bf636d401d9873041e59747ba8bd31f4e3f6455290770342429c7ac92d927b609245908245241e373c6f492cf1f4a2a2472f8fbb17463f5c91e90c7163a491c86c8b391fbe3f8c96b986b224a619c5cd8b9f25fa431496f92f7258a3d14903986918b2315496d8c73311e59147a19641280249249e9923f16562ca458096b102a662a2c39c8f511e603d40be82012c6e37ec5a08b9311f22f54a4194e5203608c410493031fb205bc02680bd256a47245528c6130e5380e47788ed2eb624344798059301a05bc71a836b041237e49c8939511f23e9c6e88dcb1bd239540d0900f26ae4f747ba803f26860c34aad54db91ea23cc07a88ef02fa08048ca98df17563034a9e89051a364144476975b14f647947e390c116822c545c98f6331ba035406b80a3016a02c49a08a89154a05bc0b287410e921cdc9818fcf1be639744808c611f9a3f64abf96371faa3d649c893571bee2c745908db51caa2ce4907980d2d063f9486789031926390472f91250dda1dd45d18b9f2b1e431c862958b25c2536c91e92d925ae619c9e4964518f2371c4888e031bfe3fcac6fc8f301ea077495e9637301a24048498902b04b637448588ef11e608043a28f8120d23d849a0577791e603d40be88ef08f611dcaf4890b120a243c48187452cbe3dfcbbb8fcab25741cc47a88f30402414447680f5232a43040be88ef31ba64ac487847708f22414486890b0e8a5fecc729341287724044818f611f3f0db4c06592b91e623d407a907311ee51a447c817d04024304c97905111da4654477992b121a224c7cf92bd120a603448192550dda1914a1d982531be4d7448081d50e8254d2c12c775257a23cc05896030f5a5a0c480874906e258dca8dc1db26ad50ee44098eeb01b01640b283912d053e7e47988f501ea41cc47b946917a62eb45c98b41162a525c9838b21241e4b3c72f8ba3218e436447c8a7b11de08048608083232a4144476992b121a242c41e8f9f2cba3f645848b1d1672433c8928b9f218a435c7a59867301a4c0c41d8d7b112636347b190771e8205f4c9792052a7a1d14a1d88b30c8a192c6068aa5258a3f3490392f318b2491c96d8fdf30d62e6c97e89052a366094c6f935d29e624044af8f670de2529c9d788091a366242c12c8f302fa02c4c77946302ca240c48098cd2c6d54d6a9a95f8aa3723cc07a817d325e08044829923120258dcc6f811b016263bca8d9682a87723e44868893264223cc100817d11de) (q (ReplayFast.packedGroup 6 0x550cc0998dd11ea23ec479817d04022434b22932b311660d4c1188f729da55345ea8bab17262c5453d88ef23ca3f1c7e78fd91eb22c8447c94e5166e520c9818fcd1faa2c74c039125173e431486b92c5240e483c7f28e5f1746431c86c92d730ce3d8c83b92d9046208bc482986524b654f468d84791b1a03d49028903192a0164ab091c100fa23b4bad9135237e1cdca9f930d12023184354963706ea55c49e4939118ae00cc01d8c712b024bfc6298c8b18da4ba464392e730b65fb4a538d7d07d2215c8ca93212bd953b647788f301ea42b43b891b7237e23b4bad9134b047243447a88f30402604c9c0930b3046240ac45d8132656243447788f511e608040be80f531ba622c47b8f2f206246fc3a0913512024c64bac4f2f91de23cc3b8873726821eb498c97daa58723bc4799031237e1d0489a89012eb65baac45c259121a23d4479820101ea604c9c089030eea55348ea88f9247647140c1988aac8b23d447d88f3040203d4c0996bcaaaf23ccbd487752aba403c834890301564e54c668164ad7b242c479817d31ba5ec49a096bd2259550e47788f511f623cc07a981331ba11ec48589050e8a5ea47e593192681642647a88fb11e605f4c84890d2bde2412c84c8ef11ea23ec479817d01ea604c23d890b120a612cbd488f7105620744149908abfb3b6c82a5561aac23e729c0c05911ea23cc0be80f5257a4e041f283a9221e4e529c0d80d232956be63895af18c14e2e482890b0de21f9c91787af11ae4e2aaf8c90300b23994af84fe19fc261aaab6d92312015aa6705917d0cce466cb5488f69cdf240c3ba92810f6246c478f87950f2239bcab65229a07a48a2946d0411dd24a349c0592b8ca24262975cf431e3e562c975535f91ea040c03e935ea067243c28c91bf207a40cac09c905302664ac47d88f520e623cc07a88ef2bfa47946058b4114f62e4c90298dd2a86243c9059557121635f4102847512f6430482891951b1a346c6ae807901065fec47693d12c8a566c4808c6117560dd49ab8749061a63949a0932d1e3a240c98c975b0a4a146479c959731a25e6c86e8f1f1be2196432888492a322a94ad098531f85555ec0988ef2aae240cac3c74531c9555e47995571aba4174c09883d10764814aa1920b121e64ac47d88f520e623bcafe91e518162d0453d8b151726637468d96450e8a3fdcbcd9031265a2eacc7288b70c8a19444598eb92f46183464a8d8d11f22f5455294630f66603c9818b0129ca406c4808c611dca3f3498392f31ebe3f6463d8fd516422c7c92393d3259e2cdc7ef8fe32492397cc35912528022e8c5cd8b9f1e86431c97292fd21b2435c97b92d7258a3d14c33920730d2316462a958718e231b49e892c3191658ec6bd8f4f20a6565cc7696f2aaaf23d447980f511de6374aab82051e5e23b4bad977eaaaf555c6bd88f3302620f441d92052a86482c487992b11f641ccafe8c0b162a4ea49d888b70c8a19446c688f917aa4f44bfa8bab29da5422ac3cf5f259e397c5d190c721b24b5cc338c5918aa31cc64595871e574ba48295509920623bc3a298e4a9db2e4c5a094e51ebe4b3c72f8ba3218e436496b986714f623bc8f2901b1fb23d645908b37219e44945cf90c521ae4b149038c59154a520c9818fcd1faa2c745998fdf30d62e6c97e92f71e8a61a462a8c731ec641dc96c92db11ea0164bb295d31aba0e44a8c8df51f864bcc9e9924928023d0c47798dd0e8a40c475c980f1a36623aaabd92b181623ecafe865920e623cc47c97f51756604c41e92052a86482c32c8bd517263d8c83b92d9168223e4a728f5f259e397c5d190c721b24b5cc338b1514f623bc8f2901b1fb23d645908b37219e44945cf90c521ae4b149038c5925b635ec47a88f301ea63743a29031265a1844306938d16021f9c5848c61163a2ccc7ef986b17364bf497b8f4530d21d9468d98e50f5a1ecc4818c9510464abcaab8d5d1aaa3634a765543b25623ec47a907311e603d447795fd31ba199caa1845b2a12242c10290c120a223b4bfd979b12025d6c1ba8f2b26815426c9588fb2bfa199c479979b11de1d1483988ef2bfa5424afe9813107a64acb8588b33219550ec9588fb2bfa199c479979b11ea41cc47980f511de6374aa1890b040a4144476975b31be3afc9a05377a5ae619ac6fc8f511e6604caf798df2a86242c9bb907301ea23bc102905111da5d6c8ca9321325623ecafe866731ba5bc43a49013301a57d648188fb11de1dd43769135275246c428e8521237e16c42d79654a027242c479901306d6569c8cc56f191ea23cc07a88ef1216081482888ed2eb663749a0537791ea41cc47980f511de081482888ed2eb64654c9588fb2bfa199cc0998dd28d207749bb92bd11f24e54480980d0c8a224c1b8890323565bc4b41869b1d8a57d47b28e8d205d550ec09992b2bfa6374aa14e9f9122223c74f57e58f121ee2aa1c857107a23ec33388ef0e8a5c2c9d4903111661e24aa1550991ea23cc07a81f7239a07749bb939512020fd4a3858dfb02664acafe88b72e156496481851d0a4246fcb2a8edd23614dde47a88f301ea07dc8e681dd2c6d604e486992b11f623d483988f301ea23bcafe98dd3026242c102847520a2241448788ed0cce5e6caf4975b120645869a091350dda1cdc28c958f0ec646fac09d92b11f6) (ReplayFast.packedGroup 6 0x24046308d7d06ea4f449ab83ab0752577c8e5905d2bde4e445a0931914f644d4aa185190eca5a64bf191d50ca24e5c8c98aa51f861bb4c2951cb921e5f3c941873711ea25ec3a2874911e608143a0890106ea4d5c1d595df075248149058d8d1afa4f4463096bd1a36357493b88f723ca2eac6e38c0b17264bacc7c8ff7272e19447e18b41154a29ec5ea94e51ebe4b3c72f8ba3218e436496b9867162a520c9ff8fcf1fb23d645908b37219e44945cf90c521ae4b149038c5918e23d8c83b92d9279223cc98198311f9a54b48e5841d029e55c4b095283af9e23cc47a820501ea2414c6e98e512060164941905d2bba63249c8931926814a0eb5e8905121e5f3cc728903162a3634902920b24ee23dc6e392eb275263e47fb865116822a949418d7d27a2371c605927717562e4c7b18bd520ee4b64a728f5f259e397c5d190c721b24b5cc33948327fe3f3c7ec8f5916422cdc8679125173e431486b92c5240e316496d890531ca240c68d8d5d11ee479447a98dd14f64cb429285190c1a41e4580946312023184acb8c71272e3f0cc188d0b1f56115cc16528391e623d410280f531ba0fa41fc83f52182497cbfd934112024c64acb914d31a160eea939392a72f354c22f9396a6ff2c5447998ed1bea4dfa975c65925d55f3e93b88f7120a604cb31890b31ba5ea43a297cf105e1eb4c1d932caf9f242c6e3927711ee604c3a292b931ba4ea4308932ca38f243444891c6b00f1cac39b8f1ea4ef23d493b81f711e5400e89a93410e6e484a93bd27711ea23cc07a900312f611d4482980720ba4af4be788f903064a0c8e757cfad7a417448688f501ea371cc0986452bc6240cc83980d2f9d601e902980724165af493b90031a3611d46c6890d1aba25ec479949711ea03d46e38c0b172663747fb93a931f2194432298e1154a2d0447c8bd523da01e403e80832ff6520ca729469307a184c53d959b120231841f483a920364cb46be93971fb21cac39b93d12b5a3f0a8f6c8f501ea23e40c1823f28d23e4485a83a9083a4622c03d6bd24ee400c4bd88f511e603d42318459300e23e485a818328d2199c8fe83e507525e6c0a791ecb00f49dc8018475121a24146e396bd0c8a601c9c050b591ea03d447c94f9030651a48fe8f910752053ca1e5283a8d20f94c11c3a93045400e4799277121e400c94190b511ea03d403e88ed20ba5d6ca8d890d1b8e5fec8ae890111f20dd40c194690752608aa8dc8f501ea49dcc6e8979239a5fec9a089010e920dd4a8d9410a16b371c487927711ea23cc9f990b4b04723e495e9395283641ac80a9823221d42d66e388f5239a25e448690b511f20ea41e8928301ea5af49d498f91e26535480a918923fa4eec8358e5b01565df2c03c8f511e603d482e92bd121a4a0cc0995ef203e536444988f9030651a41f283a9272a4054b8c982381564dba9c0c65f25d719147cd528391ea03d4b5e957d239e42a47ce88f9121a4c848cd86452505400e47a80f51b8e63741f483f5239a4fcc82e96092efd5286a1994a0a38f1da48ea5277a4ee471ac83d8cd2ec949de82e88f511e603d4485981331ba1d14bd4934120d25822bc0c73d20b1471e8e39781121e23cc47a890d2d7a371c9d498f91fee265cc70808311ea23e40c1890b302663748c5874520ce4cb430a91292aa2023493b5781ad7a604c47a91c7121a371c85a88f9030663749d498f90cce242c8c587451e1644a499688df11b6233c46c851b2f021eca8e3c90b302623d448297a920d223cc07a91c720ba20bcc8351c7b026471c487890511e65af4485984512021d14833897d1b8e23d4c6e8ff7275263e44cb8615305e23e480191cf11ea23cc07a88f9030651a421b8427076223e4bc7814f26de02ac0b855ad962a4c1c590920f259e397c5d18b09163a2ce48679125173e4b8c5998fdf30d62e6c97292dd25ae619c47993031f9a56b496f92c5240e31646388f6325c24b649e492f723963d14ab898691e3a3154c478f3925d546cebc78e33202d471e47a88f301ea471c03e88ed00f25af4485981331ba58ac3a297a92efe41a4257939120ba5e6cc7c865f2005471e47a96bd11e603d47ce919b2afa242c6e398dd0e8a4ea4c7493192efd371e47798132d7a371c13888f504d22434b1a91c708f2243c8d98903265609bcc6e938111ee23cc07a92c39e5e4b0a9c0d8132d7a371c13888f504d258d48e38479121e46cc9c08902a367241448698790eea1bb434491b2a38f604c47a98dd311624126e3d81311ea637423d890511de622e485874511e644b407a8fcb26324d02b5ed6bd11dd6426485873f27155af6c0988fb2d7a11e4487847b321224343bc951f11f22414c8f890112ba23d4c6e88f301ea05f4af7837526564e4498c988b306a08b4aa188f6b11723cc47d96bd02fa23d4482847b121a11e448795ef31155af647d981311ea23cc07a82012d79642647a981311f66424487847911e603d47bc96bca27b240c02c88f301ea1f9cb22890105020e448a7913d02e20b9c6e391c6ac8b240c47990690fce4e5448098cd2be24622aa1c8ef226a4d0439b91beb21323d447d88f3040205f407a981331ba6424aa1890d2c8a4cacc459835304623dca76954d11f2601cab088ed00a201f47ce820b226d5586477975b226a46fc35187372619601e6069909154a)))) (q (q (ReplayFast.packedGroup 6 0x24348ea923b1ffe54aeacc87b29cbf20a445c87ac9b77363493b8fef241635f49e888f911ea23cc4869165031a4b34abe8dbb2c26243cbc889051cbe1bc468d98e52d5a12b46ae952a9cbf243cacd88f91202397c20e841f1e423c7418695c09cbf31844808fef2416243cc4e91231aba397ac51d06911e6241447a88f9121a49dcb5e98a31ed601f4bfd88ed1202604c48780f502fa3d84881939529a25dfc05894072cfa5704b8c5813a6563d84aa158a39d8241a4c5152a991ea243448288f32d7a03d47e593192a61628e47c98a3046623d4486890511e65af493b80f52c2645940be92cd031a4e4498c9531302f6284a1cd89d077246f2a98c90d22e24d04c7296c92a6250e2c51c8f5121a241447996bd121e643c99598e111e623d407a817d27224c648b29321121e199c48689052d7a49dcaa198a330b623b4c9089010de25dba760d06911e6241447a88fb04023b0448587e7120223bc3a2981720e6582c47697bf9eb63d849a04e3ba06246fcc795817921623d448688f9120a23cc47d96bd24ee58ac3a296632572243c11998ef12065bacb64897f265a146483c91d50f6648ecc0b922b305e38ea760c8f5121a23e448288f311f65af4100906924ee3b047b5807d11da23bc9458f610466550c9a0890f280e5efc9954ec191ea23e447988fb040249dc76080f522ca4a2c0be8059041205ba760c90311f223d447988fb040223bc48689052d7a41a493b80f52afa4a2c0be939120e6580c11993192db224044878ec125515b26b6488eead7b05f4af756c9921a4d04b5585072c3a1d94b6491d4b05b565c7905809b012242a7ecd8a1267d44968a191d4b09308b4c244e5f9b1a24341f68d7d1a366394c4a93d0b13b627447c4ec1a6563b04aa1555b831a556a903c8f9121a46ac9d8923b2f22622270ec8f712160f0c70e9122b0cf04b447b8ded1f21616e487890d268245c428391bf20664cac815885720e64d529ddd4a3191250147f68fe99fd63f7468f92d52807621ca018fe8a79b240c6499481279937b647c83c307824634bb98ded2775414e47a88f924ee060cc5392aca59f448c4ab93589fcb48c4aa153c789e6550aa03d407278d418eacc8f3120c54b3647a810507524302921d17d04a64ea2c62d07320d221fc9aa53cdb176320c9769711b10e5c449e651f9992a240c8fc8e57190e3114c5d8c4f25da31a468f8c83318a5a1a7f3cfe724854c0698092cca79b4f349664fdda6023f72bb0d3cd1fb93fa67f49760a41f483c7f24f5f9ebe4b3ac34d20f259d3d667ac8b229fab3d645905307a60e2c82960d2c11fa93f367e68fd4a5e74b0497952efa5de61a27f6cfed20a53fae7f5985a9e973d2cc334f499e92481a7f2cfe51cbd4b3e9678e5e9fc73f8c89250cfa19e44927e8cfd11fb15f3e8d08904ab23564447953df9bde4f7ab5bd6b711f142e685c88f0ad53381cb54582b83fe60aac78c1cd31e14bc697888f69f4311e47d054e792a2539ac35d86b120964aec9588fa9f8349b447a5921b24223cac82d90511dd36ee6dd88f4ac771d144775865b0ca2432bb4d769121547168e288f4b14f629c485586fb0de242a945d28b11f55fde32897f6afd708e4bf556d7adae242abbad77511dd5de6bbc890caf5f5ebc486574fae9e242a871d0ed21c53d168768596a0cb41cc83252c5ad2e0baabc0c5072f01532e19494caa1c3438447b58e18c9e6382c5ad8b512196106b029840ac134174b045629ac52242abdfd0732f7d5e0e8be9782a98f144ca635217a15a485ac35c7e30ffe4a6a70ac8f301ea3852b99c90d0f065cca93bd27711dd3f7e59581531651624662c9890a5af395480a4fcf97aa3d7c9678e5f174623e4a4193ff1f9e3f647ac8b0916462cdc8679125173e4b8c86c92d730ce2c745998fdf30d62e6c97290d7258a481c62c8c7125fa4bdc7a2986918aa31b4646963b1ec6434496c93c925fe60c47e0958b301d49de47a98dd24ee23dc48297cf121a60b447980f52d7a4174af48903302608148f69160b027604c93b88f72c5660b2b5ed6bd24ee23dcc1686671b8e4ea2c16d7cf121a241493b88f7302623d4c6e890f08ea242cbd4874511e660b482e882f2bd21eb4481932d0ec61dbc8df582db0265f3c486890f08ea49dc47b890b0e8a4ae46e398dd2752184499657cf920a5af493b88f71b8e604c47a98dd2f9e199cc16843b2eca23cc07a913b040a4144b8588ed2f3622f4bad95e91e5e57d289dc8f70cce242cbc988570e7a44ec98a87dd1d3e51e49d451ed91e6417498c975b2722430c47680512f8d60b648288f5305a47b4bb1905d11e657bc07a97cf24ee23dc6e3981331ba4cac8ae88f9307a6394a8b890300b2574ac1ec8f30e821cdc48091bf06ea5aec89a55179b8e5f3c8ae88f9120a23d4c1691ed2ec623cc07a905d31ba6394481951727224c649a051eda4ee23dcbe798132c5560b6b5e927711ee5f3c3338dc7275160e64808c612ae260e2b09c8f5040a03d404183ab21815f3e93b88f72d7a371c48797652f9e23e43229712a3973ceca965765920a49dc47b8dc7302623d4c6e843f08ea242c95c95870e8a240cbb29283a65a18449d457cfa9ca4814905890f1aba241493b88f723ca5af45d58dc71816604c47a8b9331ba363447980f52f9e25ec1028d1b25061d043a287490e6e) (q (ReplayFast.packedGroup 6 0x363448692771fde628c83997bf20ba57bc9949861040a242c6bd8f81271a482c81593d1245623b4c6998d500fa48cc91b82090436639448196eb07222404ae486f1245d48ae47a88f930c208149c68f81121e242c41e883b0402302c83997f5175629ec07a8b4120ba57bc5c99165259a4ec402c8651116635740b78aa52456020cbfd95df120231848de522b91ea49dc91b818d0412086c10c922b265e1ecc1949598b0c341cc47a80f520ba57bcb058f5b2afa23b49a097fb263247b448098611216016441e92cca65323d447c88f3120a2434bdf905d2bde628c8398ec124ee23ec100960b26b623b4bc88233121e3dfc9948f6130b54ca61ba97df120212b4b5657bfb14623cc48288f5121a5efcb5e88af1fed5efe76088f3120a23d448697bf040208144a593a91216594c8b2931911da01f402898e52652240c141956caf7f628c8398ec111e6241447a890d2c1623b4bdf80f51eb64d0498c98171216459441e93a92f364b347b090bd00b25f1ac0bc8f520e623e4abe97fb12023d6c9a0931900f2020c92f80f52c1623b4c5b975b31a25e6c94d97910cce1bb44878903302e565c8a6883d061a553c8185165a71a1844b119652a59b240c37687752d933b943dc55318a4212a48b857bf9d8223cc47c927711f65efc7c0890f046605f49ad57bf91e623ec47a98a320e6582c47698b72f7d628e76088f3120a23d4486912d040a628c82e95ef01ea47b4a985465a8ca23b2c51c8f311ea3b04896890511f22434c51888d2056216c42b96c910021fe43fe96bd12063c8c9d480f500b23cccbc88611201a41fcabf88f5040a49dc8b8932d26323dacc6892cd22ca411c10d9008b147628c47988f51d8244b48f2890511f22f546c6890d24ee3fbc6be8b4101ea4b0c6058ff727521944333890f24164f44b6488012bde1fe43fe88b9201a240c64a96b102b635743d68a7b154a584ca7288f5040a520c93b8b930de2207c4808c611aaa565c7e190151e7a51fcae08f23225e346c8c6955b00fa01e4ab3959b162a5832aadc8f522ca556c99756c9b1464b0c9d4866711f25e4448688f31d8244b4b0988f5120a5b24481929b0de22404acb8dbb0ee263ca6ddc8f5121a49dc8ea8dbb247660bab64d8e512194b0e47a88f31d8244b41028905121a5af4c5b92c312064a6c37889012dd63d84b6452c3b1ca2432c51c90d120a23cc76088f5225a0814b6c890311f223ecb5e927701ea4a2c0be8233121e4cacc518f6b2585628e02c88f511e603d410288f922ca08240b74ec191de2414760882f11e623d448698a3040a242c3f387451202535c41e87ad31e71d943ba98f2a9af241447988f53146081448587e712023b043a2882f121a598ca6b87ac9fcb1a8c77254d78eca1dd43b890791206535c81858a391e63b0482e906911ea49dc07a93912632628c8398f5b25524d02c51c8f320d23b0482e88f5120a03d49c89319272a49dc417882b121a628c3a287410e566284954890b12023954bc5971911da0164481877523aa46ec7758fe4b14723cc8348ec120ba23d448280f527224c6441796aca5331eb4b568771263240c49c8897f25313b06479890511ea363448692771fde3b04c5190731dfa4a0c0fb8201040a252c5d58c0b121635ec3f3992b107a240463093a90cce482c9e88667121e2d0455288ef0e8a2e4c71d8d5d11de1d1453d91bd301e535cc8a4e3bb1ca240a772c8ef23623b9471d528391de23d447c98a320e623ccb0588ed1dfa3b0483489051b1a243493b8fef17264aa407a8f5b2fea55f453d93411756020c03c97fb1ec224046308c0b1fee4ea432897910cce35745528b41121e482cacd981710fe35ec8de93d0acaf240c3769656a37b2f5458a88f929064ffc8f293031fa23f54a728b37241e2e8c86390d926ee433c5cf90c521ae620c62c8c711ec641dc96c93c91a36561c9bf89032dcf0e44b07581791ea23e4abe8079010649dc48598172dce46f49aa52a98e8a59f2c51c8f3120a243447a98a304020814485984511de1d1448092b9275218448b8932d12fe5bacc728902b14723bc48288f53146242c95c874525523dacc459282a55323e447a88f3314645940c680f52c562414a14890112161d1495c918b121a49dc95493a91fee5e443088e5f22e24cb498c897f11da5bac028890326521dd41449812b147628c6058bd517263b044868ff7168223e4a728f5f17462c54a4193ff0ca22a947048fd5166e433c5cf92e321b24ddc47996132752199c487979123ca41a447a927714f64c0c7e68b1d166661dc5cd92e521ae620cc70807922061d14b3e98a1075250e28ded1bd3139440e47a8ec13146302c9d48ff717aa2e4c4868b4111f253947af8ba3162a520c9ff8651154a38247ea8b37219e2e7c97190d926ee479453d93031f9a2c74599987717364b9486b988331c25fec03c8f6b0cce5e4499685250a3241e448088f32c2623d4482890d24ee605c6dd88290f5936ee487890d23aa604c91d989cb02f565cc728902b1c32f545c98f63121a2d0447c94e51ebe2e8c86892d918b24b6c47996130cce243cbc8906911ea49dcc709165259a2eac0c692fd25ee61b4c0b88f911ea23cc4869165031a55f4b0986672f2241a448292771cbe36ec3f383d71202604c3b287750ee263ce4819031237e63ccb755813921e) (ReplayFast.packedGroup 6 0x60343d783b72b323ffabf5c8ef02fa5d6c9e398b111ed4f1e9e388eead3b23cc0be88f501ea2434c5196b30c8a5184485820524ee09f4b7b8f6b00fa23b4477975b2a8623dcb4e930b2ef240848d597eb120647341b5980ca2ab01f48aa56b391e6243447a88fb2d665af448256b391f65accbd888ef11ea23cc10098a3121a49dcc9197d901ea05f49ad925b2a9a55f48ca8f6b041e3e7c47b98f726160754c78890f1f16240498c933f20ae2414c8498bf28c622cc9394f9f91e623d447d82012a9a55f47b5960b11da03d48ca817d31465accc9197b111de24344829341296e3e7c966554d91ea23cc47d820102fa03d4bec98a32d66648cbd8890d20e655343ba890300b205941c58391120a63cc47b98f72f1e243c9c58900b1e723bcc79944aabe341ccbd888ef121a63cc480942912095f6647d96b32f6223bc47a88f3040203d40be97d92c1655f44768f6b2eb64d02becc8f311f605f447a80f531465acc48697e307d61d943ba890300b25f64c588164b24724343b8883d2a995f6648687712d665ec447788f311ea23dcc7997d912024174c9156b391ea23cc47d890d2d665af448256b391f65acc47b9277121623cc945817d11ea03d4477820131462434af887751206016491a91cd03ae4d541b8836b2d0548d64869277314623cc47d88ef2d6623dc485928b2be21dd448180590ee2584c0be88f501ea08040b298cd071648d41ba836b07a655fc480980d2bd61d0487e8f6b00fa484c476975b267d48d64869277314623cc47d88ef2d6623dc485928b2be21dd4481805911ea03d40be816507160ea4a0d55f1921623d410097e330a247343d681d72fbe4d52bf5d35520560784a5997eaad6723ec47a88f3121a5accb5e8904ad67242c47d88ef11ea23cc10098a3121a49dc07a928b02fa496cb5994070e82614448083a92fc659c4856877524f240ac0f289030b8e4664b1b91eb071657c2b59c8f311f605f447a80f5121623bc10096b32c1655f44768f6b2eb64d02b59c90d12165acc3ba890300b21d9447d88f302fa23d407a8201075248d4834837506d65f7c3d78ed111da01f4b418f9c9da323bcbad8ed0a46b23d448588f3246a23ec48696b30eea240c02c8779215a49dc945925b2c2605f407a80d50402628c9c893952632078c6fd93411ed6619c7ce95f3265e083c6ef96331f4e068c85393e504920914713809f1b8a05ba713d27711e64a2cc5188f511f6080407a8f6b1f3a083c0be9395075241cc02c961311de38ac713971924a60edc729936aad6723ec47788f511e60804c51954d2fc61eb47ad960b2fbe4d047b088ec9da34d049938ed124615f6647d927711ea23cc100935b24b623bc4868771237e628cbec92793142171cb59586791ea03ac7ce92999be24e52becd8f3120a5f6494c507fa6324d0291ac8f511e649dcb6e5601895a4d02c7bc8fb24ee23d40fa823926b55fae3b8823924b65facb5798f70f4a5802b10d3ff1f8e2a2c54480992c41587681597eab19f44d4c6791709ccb240c732838b02d15986b308f1ea78f4f1cb0e5639921e58e4a5358a391e6241447a88f9121a628c47b8183246a2004af796bd1206417447d805901ea5fd4806907f20e605244778ff711726124c33890b2f521d1441487acb0cf23dc0fb83a92bc148d647798a311ee23cc47a88f9246a242c3a298671ed65dfcad480f52fea4f14b0455a991ea243447c88f3314623dcad4923530ce242c3a28f6b265a020c0fb81833092608cb80918b2aa244a47059213255a1dc4892582391ea03d44795867a39e23e291ad5a911ea23cc47c98a311ee07dc0c192351ed6020c03c97fb12020dd4c3380f530465fd2c33c8f511f223dc0fb818320ba6124c3394690752414c3a283d7216a3e44baf978ca0a70dd447a88f703ee23e40c19277314e414c8c68f1d08463ddea4895e0a46b23dc8e788f8ab5323d447998a311ee07dc47c8183121a49dc47d95a9251208b491a890b0e8a3ddc7b5808301464cb488f914332325c048c591d522521dc4909591992161d1447c88f511ee08b47bb8f6b265a020c0fb8183037204b4c8c90af231620f49094f77921623d447b81f7030647147bb812d281148d693b88f511f223dc944905d11f607dcad4822d030662dc91a8f6b0106028cbb9986728d20ea48c490af20064c64852586791ee07dc47c818301fe619a91ac8f711f223ec116927711ea4a240fb8183246a47141d483ab30cd628e47788f3120a23d447c890d24ee628ca0387450e82242c480820506ea59c49cf83a9206a3b04b0288012bde5af4481905d2752016407a866730165672760c8f531461d14485927711e60814a03874112020dd49cf83a920e659c43958905121a3b0482e992111da03d4a088e55221e016448186ed0eea46ec8ea8eeb24625582760d03531461d1448588f524ee23cc10294070e8224041ba939f07560ea4b3888f91d824ea4bc88667121e57041dc989d202a107c8e14ec191ea23cc93b88f93146501c3a2890b040a1d04480967106ea4e7c1d480f502fa3b04481805902de405472a96369d83241476086ed253540d647a890d11f2241447988fb2d7a628c3a2927712160814a03874112020dd49cf90732ce240ac395873701ea4a2c0be9791045a08cc81a950b1e3e3a04c1e58a39d8223cc48288f511f2))) (q (q (ReplayFast.packedGroup 6 0x37dc6e1932f085e41246db965b1bc608849ef824b048d64963768745324a08047b096acb24b1bb43a288fb1ff216bc2d8882b324a25fc996851927d61ee4a628ee4a9c347bca7058f1920a23bc3a29155223663dc83988f5074a50a448092ab28e649dc07a96dd304a1964af498f131d223b401b91b71f964f3ac74d0730e8a03d4b3186ed31d2622c27996c98a0e4facb6458e98cb21bb43a293a9279e16bc2d89925263225fcc74932d036a146488593eb1eca3f963dc8fe5262564963a2977f2d5645c428393eb324a1ee2c78d63510564ea2a39d8f711ea455448191ef29c323ec32c93a920ba57a2c7bc8f501ea63da8f7c17d2bd163de47a88f703ee4554c7b90c111de24148ca960b11da47bc47d94e128e60954c7894132bd2240aa39d1ef11f623d447b81f724ee05f49ad54e191ea47bc93b96dcb1ef23d407a98f722aa23d48f788fb11ee23bc482842f076207dc0be906b2bd25384bc79472b1ef23d407a98f711de1d148aa9277120a446c8438453072663bc48158f7920a45548f788f711de1d1488d88f507620e9483988fb03ee49dc0be95e931ee240c487979f31de461c1c4938b2f6d47be477874522aa23d48f7979911f203d447a88f703ee47148c08e1f1ed64f14c24960926815e6647a80f523de23bc47a88f703ee1d14bcc90c1232a3dac7c481852682240498c9529b04a41aca945799a3de23bc47a91550e8a4f1447b81f7304a5e628f7c90511ea03d447788f511ee07dc3a2915523de23e48e2818323023dac0419073074a4f149a096093092560a8f7c8ef0e8a455488d88f511ee07dc93b91ef2182114c7c48901304a0e3c1c4978ea3df23dc47788f522aa0e94839984512021d149558ff5278a0ec488d81f724ee60948f793912c6e5914af48e3307124c6401b86ed2f3e5c648c396ab22e223b47b286450eea5e0476d91a92e0e232a85fc325217d588e4779623319d45568aa96b311e652fcc5193ad227a648c486864528c25bfc477874520ba23bc47a820101ea55f48ca8f6b1f1240c448088f731e257c28aad8a3275a2434b598645297e23ccb7f88ef0e8a1a5c32c925b2be223daaabc8ef286a12a4c6755f191de23d4100960b11da49dc07a817d2afa517c13e8f6b1f1264b40589341120205bc7b08e5d1f795bfe48698a32d66191447988f52dfe52fc9d6890d31465acc32288f311de3fdc3a297132762457447b917d20ba23bc93b88f501ea55f4a2f91cd1ed63e249a089012c1258dc7de81db25d741ac836d06d20115bfe0fb971311ed64b647a80f5325a55f289ed13d12093d1e7a396fea27b2434c5196b30c8a23cc47a95ef20ba05f47fb54bfa75a52fc1f5906920e644b43a288eea97f2414a5f913d11ea23cc07a92eb20e64eb448698a32d661914af195ef120601640b295f101ea5c4c47b81f7319a4e52a5fd13d121a628cb598645297d44f647a92eb20e62434c5196b30c8a44f4b1a937b2aba3dac482988b11dd44f689e88f511e64bacc5196b3120a03d4839890d0c8a57bc9bd955d036a23bcb89955711ed44f6479890d31465acc322905d02fa3fdaaf8d073121a19149bd90ad3246080406b80d52f6257c447b913d22594bae48688f311ea4bac8aa95ef120945568aa900d20e62434c5196b30c8a61e4c598902a2ab23d447992eb121a4554af78904a2ab5acc47a88f3040a41cc9d6890d31461914bf1987922aa42b43bc89032dee46e47b588ed2efe3d84477500da5d62434c5196b30c8a3fdc47a88f3121a4034af78904a01b23d44798205121a628cb59864524ee455413e917d0d2d4bae479890d31465acc322905d02fa3fda9d6d6b311e649dc48593ad2ea223d49d69069121a5acc479890b2fbe241497595ef0266403482e8f0702fa628c322927707a65a749c094e722fa4eaaa73c37129ce38dc73195c8ad3b191432c93aaa75b4bac47988f5121a4eb4af78904a75b23cc47a890b040a2434c5196b30c8a49dc82e817d275a4d54b488f9aa75b2434c5196b30c8a52c447788f5121a628cb59890b20ba4bac479817d2702243c1d480f5120a4034b0982050c8a49dcb898f9b275a23dc8be98a12d3a01e40d68e1d1f223c748c4904708364022b4ec90f11e6584c47a80f5040a2434c5196b30c8a49dcaae8f9d234a1ecc0c3923b2b325c32975c8f311ea242c102890d31465acc322946125d65a741ba837106d65f7c48092b501ea584cbe39683282e46547ce93192fc640847b587711126550c477890f11ee5e943a098fcad3b5a7447988f51216081448698a32d66191493b8e1726aa5a449d597132e2a23da70bd69d12162434c5196b30c8a41ccc3c890331663fe2b8ac8f311ea242c102890d31465acc322927726aa0eec487889324aa385448158b3b1465acc48686452e2623dc70a88f4a5d72434c5196b30c8a52c482e88f3121662dcb4e88f5040a2434c5196b30c8a49dc97593811f3623dc487969122fa61bc9aa98b32fc65c54b868e171bb6403ab4ec8f311ea242c102927701ea05f4b4e88ef22aa582cabe985111da3dacbad9340a2ab23bcb59825b11e605f447a80f5121a628c3229461040a41ccbf190212e2a61e485687790ee2224c481805902ca0e2c8aa975b2fd64f1c1e994e6a2ab23d4482890f2c2603d4102927711da5bac03e915512023e746ef87410de2) (ReplayFast.packedGroup 6 0x23da81bd03711ed5b2647796c9120151ce996898922695b26aae9462ae33016486e971927295e5e839883f273d43a6876963f241a577487457c7af8e3e2aa95c05907160592776d0ed27214a6e82e929aa24723e49cf912308860e841e090172abe43b477658e3b1c62402c10d21111f15e06485978111e623ecb6e9820af035aac47798592f0254ac4794f83a9363e0aa95c64f121620fca498fe512095e064779781120223cca9596ab0c9e242c41f949330b25ea43a2900120d2419c48294951f9623dc9d8932f8c224cb2bc0c8ef2d56242c41f9429120954aeb55864f21b960be77591b09c57242c9e29067292a38ac47b4fe59216193c41f937d2f521d1486e9067293623dc303932cb25f242c7fb97a90e8a20bc3d65821ad5620fc0be9351242a07ec81f88ef11ee23e4c2c9820a96f16d49be4e2b90ba38962dc8f1e9fdf5c4c47b57c782625f1a7c4d42727515c6672a9718afef5f9c9c758eba0d6506a6f6c1e51bd947be9cf8e4b25494da68bf9368a2df45bc47a58f791de14642799134aabf23e41e083c3202a557a979cfc726063f445848b1d166661dc5cd92fd25ee61b46278c6919065014a1992f91e3e3d0cac592f2af4f3c7c28097a6a32f4c6401b9196a70307dcbc7581fa6ee607ac3dd79b2721481610d816c9ecf5e4c7b38f80ac7358e490254a7a94e4812bf8d7f12409538ea719204a417482c9024f299e52481293bc9050dde16c494d55f9a02a4dba73dc659279d4bcea0092f31cf564b63a58900ac2703d44795197add223b27cccf99232e421a907cb37241d45565848f589f330c9420690869bc337847cc4fe9a80a3fa2b55c8f52d56242c8aa820511e548c647792312a85582e8a38904a2ab23d48aa96ab12160e94479960b11da23bcb09905d325a41a41ba89010e8257e4af48902b25b23d4c96961320ba23bc8aa96ab12160e94479960b11da49dcb3e987b01ea46529d5ce5529664d02c96c8f522aa5aac48583a52afa23cab09d61312095d0e1c39742b0f73dac0d3975b2681584e47988f522aa5aac48583a524ee55f407a961300f24654c3d80b1016664b4c5b967d26aa386c78e93ab02fa4e0447d53aba72a3954c93538191ea0e949c0890331ca421ca1093a8a7030e4cb528453081a105c487938111f164b647a91552d56242c1d288f32afa01e4b0992772c0a64b40be88fb275663dc78e587b91ea4554b55890b074a23ccabe80791ed629ecb098b4111de582c4768d7d24ee5b74c7b987b1e3a0c948f798b72cfa63ac60597f712063e247f758eb9ec24d027f7c6ed1e3a3ce49ff88f311ea03d41d28fef172624046308d1b0f5a6394a3d971b31d61dbc6c78e25210e2a941c7838930e2342c20684171c563824a96890f294e2f4c9a1878d02c22ca4ad657f787265a94bfb845328423e6a8f7c8f524ee58d49d558f791ea4554b55890b074a23cc93b97511c354eaeb02832508a6426ca1088bd27555aaeb5588f2b1d742b43ba909aa51f0c349474fe1a60e2cdc9078ba3218e43649bb8fe3173e431486b988318b231c46458f2b1ec6434496c93c9279650acbb0986d1a3e4bdc97692fd31762e6c6438fe118da4f4cc758c52b1e3060c95656ab91ea4554b5598f10402582c47688ef31ee1d148f780f502fa43044818f6b296e64bcb2f9623268224047f28f612c6e3d94be358f1ad5623d407a88ef11f663c447c98f70e8a4554482911b305e54acb8588570cce4ea4bc09019081e4764412888d1f0208148f68f5b2efd5e0648188ef0e8a455488d96ab31ee23d493b90872f3e22dcbc092b911da0814b05552ba4ee4554477874531ee63c4b558905223660bc48188f9121e103cc729086af03240c3a29781259960be47a92772bd20e4cbcd942708a55aae48288ef0e8a455447a927731e223e483998f7074a58ac487911b28522404207918b278a0ecc1d880f52d5608040da88fb305e240c376979f2a563b9447691e7006e014480a93932db60844b8d932e9dcb240cb118fe50f722614772850726195aae47a9155074a41ccc7888f911de49dcb5588fb02fa5e5ab55c8f501ea2414477874522aa49dcc7888f920e663dc1d2962b121e446ca148901081e4ae442e918b278a0ecc1d8982f12061bb4bcf952b27224c6401b977f2d565b24476552ba0ba5e6c8d6917d29f25722c17c8f9121e103c47a92772bd20e4cbcd90dd230e45f4b8688bf305e54aac78d8f1120a51cc47798f70e8a23d48aa927701ea538488d953111da582c03e935f00a2080491b88fb2e263fe4c1286450c86634c84397f3265e086c6f98ddf1bc637147158fa70342068c9f093e527ce027c31281551b9a0362a98c7452c4656faa70d8f1120a23bcc7b874511ea455493b96dd0cb2446ca7088ed2c1646dc10093cea9c32414477874522aa23d493b96dd223663c4c7b94e128e61bb4a0996230f7254c410096351dca54a4bc09086aa631bb4b1187b92a621964b8993a90c8a16bc2d8909b2c0a46c47f28ee51d56131c28399051225588e3b1876f237e588aa94d82511ea03d4abe91952c6e3dac6f8977f263254a2c78c90511de1d148aa98f1223663dc83988f5074a50a448092ab0fc64ae4b318f09278a0ec4a39927701ea5384c9288ed00fa00dc0288fcb1f3223ecb898ff90cb26094c69864331aa4e4ca4a9047299a)) (q (ReplayFast.packedGroup 6 0x240432790dd2a5223b48a6890f06ea318453d987d31ba520c9ff8d7d109a41cc4818c9310021bb43ba935f2ed646c49ab91ff2b8e16bc2d8912708f609748b387b12b1e4a047378d8d24721e543c8958b30e2555ca5396372eb64e444898f53290204540ed925d00763c9c2638e711fa237142f4857b1612023c5c88aa5163a47245cf8b331f6e4314c3b90d717363d2c97e92f72191449e47996ab107e23dc48592071b6e24041ba907312064d7c8ff93570c9e1dd4c3e88012ed61bb486e952911da5da4c6e96d511f24ec48be92392c6e449c0ed8f651b8a4c4c05580ad015e1a9c99a523991f203e491c943aa24f23cc9038db711ee5aac32793b1107e242c8a6890f120624041ba907326be47fc3ba86ed21ba58dc6fb972d11a61ec2ae3cff708f6571a916d1ff1cbb58fcb84514dad5620fc48588f3240e36dc48083750c9e4374c3e98dd2daa23e4839897b08f24d5c9d89529280e4d7c4769001265a4d04481975b00b25774a1d94d32a61481e47996ab0c9e4374c3e98dd16825b5447c94e51ebe3f4ca4193ff17aa20fc6be890b109a212c0ff8951040a081c1fb88f717562e4453d8c0b2e16479483b8ba325b22c54487920b2606431c23a8fd121b2357468d8d8d1faa4ddc9e88b37219e2e7c86290d73106316496d93df1202318463892ff240e43a47168e3528fe63b46fa8c531f862c246368b1d191a2cccc07d87717364bf497b986d189e31a4b7a8d0b1a1a603c3c592852a8643b498c914d282d481eb55864f109a61f4c6e88f3107e242c0ff88f7040e5c2c487847527be3fdc2d893b122fa0f741fb820512a24374b6a88f91096240c40086ed0eea615cbb587b123263b9c79892852a8643b498c9417240e4db4476977baef60144c69814d028e3972bbdc901121e395c729977b211d3976876816f02ca397498c910f1c8244248478e011b7a48b29b6c48b091e4c4a916d31921da240448784912f2a48b403f959926da449c092812b024e4fa47ae839b1f463a7487753df8e82518ca3988ad29b961f647996d511f25aac41f890b20e6193c86e987d27be0dd4b149797280e4d7c800890331a24e4402c95dd1caa58fa9efd87d11e623bc4808db78e825aac32790dd30b220fc485964322f260ec9599343b16e4e42c1dd6ab30b2590c8aed1ed268161f647996ab0c9e5b5447c88ef21ba616441f890b109a41cc0ff8205040e23dc9d8970b121e61f48ae90e92dae501c9968ff98bfa50ec95992af29b943a602c96ab21d25c228aed6d511f223bcb55864f11e620fc485820703fe23dcb85890f12a241ccc3e98091fee16c49d8917d0cc6199410290dd30b22134425890310021bb43ba935f1b9a5b5c815915d0e563fbc942920d1e3e48442fe8eab226a4c649c98ff900a246ec73596549ff337dc8c991aa9fdf240c37688f72d5661642e98fef1eca014498988ed091e44d491885212cad3fbe87696ab30b223dc7f790dd02ca3c0c1c791ab1ff223b48d88eeb1e3646fcb7e977530753fe67fc8497092a4c4a7fcc03711ee5aacc2c9795281a3ce4aa196fd224f3a5c7348f45096e4fe42cc515db1ca240a9afd40731c93fbe481874130fe4d0481886b522f561f647796ab11e620fc48581ff11ee616442689010e8240c43b29462ab8f2004ae39254adab23bcb55883f121623ccb6a83750c9e61f47f794b120e661649af82711fee45749d89713121e5a4423a9357280e449a9afc83f121623cc1ba90730c9e58a4bcb902b2d22501c9d8900126be50ec9c856d5920223bcb55883f12165b54c3e827122ba243c23a864f2e264ec4b488ff911e61d0489356d591de1bc4b55864f107e242cc3e88f31fde1d046e196910d2e5b54b2191ec9b8720fc48590732ea241d27f7c1ff04ce3fbac3ed87d11dd3e6e2d7865b1f3561f647996ab107e242c426884b20e6193cc2c90dd30fa243c32f889322ba48a4a1d92b31b86614423d8f732dc242b493c955d201e02ac9a14dc3b0fa243c8ae96ab107e242c327962f11e6081cc2c884b109a197c4499229287647b49a0543ba1da03d4906587d91e65aac41f890b20e661f423c897b30aa23dc0ff943b1b8541be1ba89009b875aac479883f121661f44bd847930aa193c9d88dc308ea449eb55883f121623dc0ff9859265a4d04893906f01ea47b2837d6ab107e242c0ff98590c9e483487691eca24f193c2df8629224e14a483c91ab105a1eb2c3ed6ab107e242c4798dc30c9e4374c2c907330fa081c837985111ee49b48f69340a4db43b407a926cb0fb23ccb5598552d5620fc839890b11ee5d44c3e4dc3ad56193c7fb869708f245f4a1f5229921e16f42df92289f073e0c4854df782ca0e3c88754e183fe0814a704dcd907e41cc6e69728a6d3240c24784a926d14d0e0b7934304424862c92d12b1e665722a39d47311dd3aae07c80e92d6d510603e9440aa5323cc07b978a9b9b25449ac53e7a0fa240a9f2c90b03fe07949ab53e1acc63892a18d431121548be375922eb05f240c3b4982f11953e9e91d840f203d5c2602c816f2e120592aa0d54112153716807976b223d378ebb489009bbf25549dc576b885a5daab49d1012d254fb6bad88eca1eb5aacc2c8f6500b2014487a4faf9d2223e490885fd1d0e19e47d793ed0cf54d7e42685b50b7e23dc7d096aeaa6317f447b54e1a96e) (ReplayFast.packedGroup 6 0x524c7f25783ad56193c9af978304e223ccb6a98dd267643b47fb93b126fa52c4477942f256624041ba976f11ee07fca4a96092a5245e489a88ed0e6e1cac74390791e3e4dec957982eaedf23bc9d8937d3182487c2fe890f265a11d493c937aa743395c9d0578391e65aac327935f29625b54477985929264df49599783040e5dbc48083752a5258dcb8788ed22f25dd439b872b31423a1c83c8f1f1caa232c44c88f92e1260be48186ed305d5dbe378976f2e2e538698c97c6af0723ccb55864f2daa23bcc2c937d26764d7ca58949325663a6cbc193b11fee16bca17890106ea53848f69341226a1cdc39598a11d0e41e478f9691119622447d754e1a7625aac477985926fa524c0ff94e111ee23e4c60921f0bfa243c89a932d1f4e4c6493c9121282e4dec05296db1bed50beb5588ef30b251cc3a085fd285e60ea9afd6d52d564d7cbc098dd1e1e23ccc45c0f50c9e437448588ef31161d149d890671f065f349964f0fadaa4d7cbc098dd2d56193c99d90ed11de3f94479535fad56193c9af88f321ba57bc78780f5040a5b5447798592d923b24bfd807d010601e40d7890111da0dd4bad977f268244d4a03935712f6243ca76937b119611ec44993b12d524f0a764d6ab0c9e4d7c47990dd2bde3c3c07a82052daa55740e5937b08f611d476493b0ad935aac47798590c9e4d7c47990dd2bde3c3c07a82052a560dd448097fb2d9154ae4779391255245e2a76d6ab11de6164479935f01ea081432790dd0eca1dd43bc955d120653b4bfd952b11ee2404acb93809e1f5aacb4c81bf2ab95f1ebe39390a6bf5aac32788f321ba5b54477985929264df4959935f29b23c3c103847908f6097448795e3203e224c995890311f25cfca9592112e12052471695e1321e47b4aa14f0fa1ba5aac477949325664ec4787937b119611d4957890f258e240a787cf0f2ab94d7eb55864f11e64374b6a88ef292661649be92b326be081ca1f917d0d2e47b49a091350e6e1cac7438f1f20f2542c465535fad56193c47996d511de61649be90dd29264acc99d93b122fa4d7c787937b11964abc91d862912065cfc47c86ed029e48440a4915b2afe02ac0b2838f283623dc2fe92cd28e62402787d6ab11de61649be949321ba1d943b88775201e240c05592af2a56059480f862911f26324c5888f7243e3c3a9afd6ab0c9e4ec48be8ff711e64374b6a88ef29264accc2c955d2d924dec4658375255e48ec31489032e7e23e4376935f029e4b3447b81ff2c12506cbbf838f291e448a966c37527625aac477985921ba63042fe913526324db49c988ed2db60144c2f8f02a40f0a0483e56d596825aac32790731096213441f890b1afa5b5447c8bd5290653949ff8f5f1fa6481ca5892cd00b257747fc98dd04e2302c9d88d1b11e62c5472e98c91c5a38d4a969307166e433c5d290d125b254c48ff88f71756199c863890f2416436423a897b31da4ddc6ae8d8d26ae4f441028fc3172223bc53d8b9f23ca4f7c86293031202318486b8fd128fe4f24c418b0918ae314c58e8c7118da2ccc97f8c8d301d54c6b6a88f9259a0164b55883f1216193c90394b12bba3fe413888f331923fdc9d898dd280e0fdc47788f32d564cb49a0917923da632ca98943a9ff35aac327920729625b5447c92cd00b2577441f890b1ff223cc6e68e5d31920edc1e09797121e23dc13398c09ff323bcb6a88f9259a0164b55883f1216193c90394b12bba501c47998c91cba61648bc932d1ff2370c72a98d09ff35aacc2c92cd0c9e481ca58883f121621340ff826711ee3fe49d852cd91de5aac3279207259a09c447989030eea1bb43d893b110025dacc6e98e52f0652c4b6a883f121621344259073212624041ba98572eee4d5c48798c111a623dcb9691ff087e48e40b29637014a076c8ad5857ad5623cc48083751fee16c448186ed0f62637447c81ff040a0f7447b970b121e11d4c2b91931dce3cc42dc92852a8650ec98c936d282e23b4c44977aa59b23bc48188f331ca5aac41f890b259a5e5c1ba8db712014b36b55883f1216481c48198e511e6373481587751002193ca5896d511f2213442581ff04ce254410288f727623fdcc6086630cca16c448783b70772424c96680f731aa3fbc735c0511e053fbe48088f711e6240c37696ab071e615c8b391931fde4a12966c90321262404b55883f1216481cc7288f31b9a193c0ff88f704ce630448783b9076e3fdc2d893b10cca198c102895130b240ac3ba88012daa23e4426884b11da4b343958fef1cd64a14b2b8f1eb1cb501cb6c5207a40e23baae3c5b70b26483272ec0592bba39728a6d43512255dde485897b21265ddac3ed4072db1481e90388f32d56193c86e987d31ba5b5447c883f1216213442590731b6e24041ba914d121e571cc87970b0cce11ecc72890300b238548279357205640cc89a938f23da52cc07c9048a09f501c1868311209e60ccab74e1580b2577448596ab1c2a632c8749179224f501c8ff58e58c9e437441f890b109a2004376877531ca5594ac7983d245b16e4a1d55c7ad5620fc48588f3240e36dc48083750c9e4374c3e98dd2daa23e483988f72b8e0164aee98cb22f2501c91655c7adaa2f545a088f929ca3d7c7e98bad20ee23cc47b9497162a4c1c59b90cf174a431c86c8f412d5620fc48592071b6e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x243c68d8fd320ee4b6496d98592e1a45d49d48aa531aa23b46ae937f0b2a1ffc352938722f638927ccc8f9121623bcb6a890d210e4d34856832b22360e241c794632ea2501c48098092dae3e648c68f21202a065c9b75063a23643d439b9062ae0b3cb4b5588ef30aa23e448797fb12166164b6a890d2f460eecb82823f07420e8c7a894f71ffe5724acc90f5230e5ebcb0283931e42240c72496db0dda45dc8d68e6b2a853cb64828f2d2d5623bc8af88f911ee242c47981ff2daa2434bd183a307425fecc2c98a7230e5ebcb0291892abe4384801931931a20dacc5b963f23d9557e47c83c3231a557ac53c90b03fe42b4192911b21ea518c39b903d12023cc41ba98a71e393cb648288f71216243c1dd88f303fe5b5448697a307465fec4778f2d11f208fc7a894f71ffe566487a91872f5e0e4cabf8903314251ea796c8ef2d5623dc485890f077623ccbd197fb30b21904c128ff727623cb4832906d285d458eb9f9386a1eb42b419691190f615e8ebfd890b2daa243484390ad065a240c47981ff2ea24e7ca0387ad0dda2412bfdcc0b1afa242c47796ab30b229ecb6a890d2ff64794a138fc72f463fc4a0683a1085e2e4447c8bd51ec6520c20a93031fa23e248ba905d154a2d047e694e51eb23d7c59b8ba3219e43445cf92d925c643649bb88f3162a54b47648b1d315e2ccc9e9987724922e6c97d92e525be4bdcc41986d18b2315496d8c731eee2eaca008f432daa2434207890f2a7a363ca538d1b311d3dde479836b11de07fc1e08f773195521e8769386af47241447988ef2ff65b5448694272032242cb5598551f1223e42078415121e5e8c1c9838f12061bb4a43837512a243d2a43c90f2d5623bcc2c948722c6501c39b872b26b240ac9ec9036a2c7240cb5588ef30b2402c996852527d61eb2a43c8f32312521abd1c90b11de5aacb6a909b2c2a581cc2e97a3215a240ca0387370e56254437693592b1e40ac75c9036aff7241447b890b11de5aacc2c96d5121a5fec32088f9082a458cb02842f07260e3c48186ed11e607fc8c49251290e53b61ba90f5920245ce3a0983aa90f242c47981ff290e4872928c90b11e607fc9289173290f501ca435163adaa2434b5597fb0c8223e420a88ef11ee242cc2c97a30742458c82e88f303fe4624764836b0782439c7bbd8a122f1458e48596d5121a23dcb5597fb0c8223e420a840f121e5e8c1d0841711de61649d4984911e6458c0ff918907a6630cabf57a392165b54b039407243a5d4447957fb91de5aac47b890b30b25b544868ff7276223cc82e917d284607fca17985d071e4624bfd88f92f46460c7bb95e1043e03a40b7963721ea2402bfdc8f7121607fcb48975126a950be47981ff20ba23bcb5598592daa24348398ff1074241949be978f285e2402c2ec90b2daa581ca03985ca07740ec4874e6b91e64c64b0498d102be39aa81dc5b70b72440481d4ec9ac7e405aa20c0fd28815b268398ff1267544e61c4838f2f1e5e1cba48900af0f23cc8c488ef2f1e430cbc38900a96323cc477874b2c8652c2c49d6d5121a23bc3a5983b2e913dde47b81ff1eed5d5e80c9756b17b23cc89a9385263262f2734c8f711de148489a8e6927095cee47c94e516825aac9bf8fc30b2a5ceca8c540da0e63fc4a5b573b91da0524c6954b78c8252daa43d17931a1458e47991890cce45f40ff916307466344a43973a9c0f381c4768051006e5034c4957d391da0144be9573ba63244d28b1c1ff28da458cb9d57a391e607fcb6a890d081e243c20a90ed255e63acbc789032bae55fc48086eb2c0a3cccbd157a1a2fa5e828eec731265a526c76d938ca7df242c48196ab0c8223bcc2c87e70e9651ccc45974b245e52349c68edb11da18647868fb531a621ac80393ef274a3a0cb3f92651e3e47742ad9138b22f3fc49be4e6b83a2073c8fe550f806e05249644fdd990e4f4cc5d92491fba500468f8f432a1e4b52a05d6412866502c84457a391e607fc87696ab2f463bfc2ca929b11da4af473557a3a88a440482e93af20d2506ab10ca7b11de4ffcb108fc72f46645abe6cdc1280a621aba5c6eb2e953e0ea1386969ea323e40c98f509e1f084c9db56d5adaa24127d3d03d22261ebab8bd6d512095dbe87680f526753f963008baaa04f0164813550fb10e3d1c64155e3ac7e506ac83d23b284e468ac17c8f311de242c3a2932d20ce4e44a4a88f7304e18449be820127615c669968e87297952c68bc9494a3e347c44794ddfad224022aafc8f90782557c80a8ddeb04f609c833562591de45e401b992ca8573d7c5d190c721b23f5459b90cf173e431486b8f4b1ec641dc7a0988318b24b6c7e68b1d166661dc5cd92fd25ee61b462a942b18e6623cb208f432d625892c45c8ef09664d026f6c1e703be4e5407c8decaf0723848d6535fb1620592b6ad6ab2daa4d7c479978311de6164c45535faf065aac327935f29625b5447788f3040a03d4af793430e8224041ba95292c6e4e4447697752e3209c49d88ff7305e146447b990712061bb43ba95e30f62232c23a88d3121d60be39587372bde49e478f937b2bd260bab8cc8f311de4d7cb55864f29625e0c10280f52bde4d0c3a0890106ea1d14a0398592a5659c4b4c97192a1d4d0eb5588ef30b24d048bc91ed26855e0e47796ab0c9e5b54bc188f330b2) (q (ReplayFast.packedGroup 6 0x29ec6c798cb292a03e4b1f90652b4251fc320864d166e3edc47c8bd5154a433ca41840f21b2613c5cf890f294e4ddc58e90c518ae2ccc86b8c7130ee620c97f8b9b18a64bf463692f7191a61b46278c69307d624eb5596d5121a42fc47b97a391e607fcb5588ef30b26174bbf93190e8a5b5448689052f46581cc49838f120246241ba98d0af4723cc0ff83eb07424624c6850bf882a508c47c864127616176482985d217e5e8c48588ef2d566164b6a890d11e6081c79683a10746629c333940d2686501c3a087370e5624041ba96712fce557c81b8eb90f1243d48c3839312061bb49f5958ea68723bcb5598a72daa2434c2c985d2236461c1c989030dda4cdac53c90b2daa243447797a330ba42fc4798f2d07460e84b55820730b223dcc53918702fa0e249a18f770e8258fcbdb5343adaa617448688ef11e6242cbd190bf1e5a0e8cc5391872c0a0e249a1585d920a242cbd188f3040e5b544869019217e23bcb55985930ba199c0be983b280e61443a087370e5650341d1890111f20dd4b38840f1bda5f9c81b878920a960ee47997a3217e23bcb55985d0cce05f45a08a7b23ca3f1c4858207162a5b5448690191afa61646c7932d22f260ec8398ff1281a0e842178b9111f22f547b19483081e1054a728ec9260654b47af8e351eee0dac7e8930717462eac9c898d12e1e2c2459b90c721a243b407b96430246395c3268b1d219e43649c388ed120231846228aa516662e7c7a085b70c0e3edcc579877218a57dc8e893d31736435c880924925fa3d2c354940125ee4c349778f492c46240c64a9638b07723bcb6a890d22365aacc2c96a512061bb499b585d92165e8c4798207217e23bcb5598592daa243447b985d20e60e84218983b280e1d0439b872b12020dd4b38986f20560f044798207121a4064477817d2bca4c6489a9903082a578ac81c8f90c82197c939966cb07723cc47796ab30b245e4b6a890d30ba10c448583a120e623dcbd18207217e05f4af28375120260ecb21962f282e640c47c55e591e605f4c65970f2f5e5792c2ec8f712165e8c479820711de6144c2e96051cb64d0e48597a311e6081c47796ab30b205f47bb963f268558be320962ea17f2414bd1890b11de23cc10390bf2c0a44541ba98b722e6240288ad0bf2f465aacb6a890d11de616488a88f31f063cb4a06890b07460e8448788f9046623cc10396ab11de61640be989d07124024c509179209542febd1890f2d565b5448688ef30b244544798f831e5a503447c823312160e8c10390bf316a42b488d906328c6501cc00937112025704ab14f8392165e8c4798207222a243c47796ab30b25b54486840f1f0623e434485b5281a50ecc28915c9f07103caf28f82a22b2414479890f121623dc1dd97a303fa08e447796ab30b25b5448691151f32402472c8f2d20e63fc41d083a3231251b48a99003270e4c6487690bc9e5b2434843985122353e6647b890b085e5d44904511591e65e8c48588f703fa243c11c88ef2d566164b6a890d30ba0e8c7cb911520c662d27cbc3a11fe241cc205840f231223e47cb864126f95e8e48288f312165b5448697a307425aac7f8907311de3e647968667275241748af88f930b216bc2d897fb2c0a0e4c1c489030dda4cdca0387410e6e1cac4808375317a1ec4ac787890b72550c9c39655263243b4a4a58bd91e623bc9f587630b721464aa19387263243b4a4a98bca66f23bc805932d0f5a4d9e29293eaacab5aac4779859270e43b4479890106ea240c37696ab11de616473498bd0a3a46fcb2a965723764d9c4768f03051a00dc8478e57282d5fee479890b2daa2434bd183a32d563fc483988ef1f323cb433393a92ff66164c5a98d5215a0cb4c53911b21ea23b448187370e561e243d4903d2a8640dc8df85b910c64cdc9c38e9728ae4db2bd1c8ef1f323cb4b5586672ff6242cb6a890d210e5e8c856832d12062414376911b21ea459ca03873711e61e24ba89803206d3e66482890f1e5a5fec48596ab2daa2434c2a88f911e63e641d083a326fe0e24b8283d507720f4c1db989d231a4054790963f22fa4dbcbcd9298ae0b302c79696ab11de61545ea970517562d0447c94e51ebe29ec8f28fc729064c0c7e88b151faa2cdc8678ba5218e43649bb96d5121a5fec48788f31f323fc45c88b9f218a435cc418c5912160e849bf83892a5a2c2458e8b3330ee2e6c97e92f730da3154639839312061bb46ae8c931fa641dc96c92db074641cc6c78d7d24164f44c2c917b280e1d0439b872b12023184aef967118da323479595c90b5e16c468d970d22ea2a94c57907b27a65cec9249387280216e47a18f1f28664902b86c6832e1a487c8bb8f1eaf9b4bb4a8c8f211f8651fc98092f92f9a3482ae4c39312061bb4b02890f2c1646b492195c91e663e548958eff270d45ee47796ab2daa24349bf839312061bb4796985920164cb429293eb0f594dfe48596d5121a5fec48788ef2d563cb4c2a88f31f320e8c1d08ff120e65c145d588f91b1e35f490593d130b262d4856832d223643d483194630e6e1cac3d48c6126fe0ee41db989d231a40548be936f2f364844a439016a6ff302cb5588ef30aa2f545a088f929ca3d7c53d91e51f8e520c9818fd1162a3f5459b90cf174a431c86c937717222e7c86290d7310631646388d0b1206) (ReplayFast.packedGroup 6 0x4d5c580820517223f3aacac90b23fe07fcb1f8ec91cba5da4a4789031e3a1bb47989594b13723bcb55985926821d0463089010e6e501c89a985d2daa24344be890b1b1e35f4a538b1511e62d04487915f11f2539420b8415181610a42138a7b1fee3e2432688f7175a2a94a4b91ff03fe58fcbb498931206324c376989b1dbe2e449f9926f25a1626eb6a890d11e6626c028982b30be4054bbe589380b2533cace5595a7d6563a76fcbd511f2520c9ff8e091faa2cdc8678b9f218a435cc418f5f1fa641dc96c8ba5218e43649bb93c91a362c247e78b1d14ca61c4599851b30ee563c5cd8edf25fa31ec97b986d2b29489e5ea88f929ca520c9ff8e091faa2cdc8678b09163a2cccc3b8ba1218a435cc418c95120631847af8fd320ee4b645d290c721b24ddc9e48d1b120254f45c892272a663f3c63d827f30e23b7c8a89280b0bb23bcb6a985d0e8a624ca4593c52f462412a45d48b1209579647981fb1c85522eb5596d5121a23bcc2c985d31265e8ca4594c9230e5dfc47993192bca23dc3a2839312061bb499b55e591e641cc0fd95e4a9172414b6a890d30ba5aac477948b11ee1d14c2c98932992461c1c989030dda4cdaa45d89311de61743a296d529164f1448297a3921a5324843548b920a5aac477985930ba5dfc479931931261d1499696d5121a53248439187291641cc7f8960507120e4c8c497a32f56240cc688ff523161bb48f99609292a4ea48d6982511b257228f9d07321da419407b815f270e19044768e8723e6531c9f5890f2fca3c7ac49c90531265b5448696ab11de61743a290bf30b20e4c48186ed266d618e80c903d2082618c4875893920a624cb6a890d30aa42fca1396ab11de6164c2e977f11e64c643a294c92c0e42749e2940d11f205f42079757121e215cb60888d21ce2094411881d0fc640e4a225893920a23ccc2a81fb2daa2434b5588ef30b26174bbf93190e8a5324b03909d278a5792c2ad6ab11de61743a290bf20165b544869427203261549d488f9081e5d5c487885720aa40f4422888d104a241285fd0bf11e623dcc4981fb2d5623bcc2c985d2efe4c64796817d1cb623cc47b8e39231223bc3a28f8b309b61344794f2d91e64c6472d81fb02fa390e479939121ce390c8c450bf920a23cc47b989303f65b5448696ab11de6164c2e977f26321d14a649607213a4f14af25893b12635ecb5596d5121a23bcc2e90bf18162c5447988f7292e4c1c5d698592efe4c643a28a7b1b1e24145a098691fa63cb4b02838f072646244818c930dda588482e816302ba4374c12979b25365d2c8d6986b21162ca432688f917aa240463081f7166e2a94a41840f20ee2e44867984f121e529c96c8ba3173e2c74a9e88d911c2440486390c516663c2c3dc8f3321b2435cc3b88450ec63c849bb9883173661c4a3f93c918b24bf49818c5318e24bdcc578c6d25fe61b49e98c8d189e49247958c69280232247a198bb25f24bb4a029710ac435b544868f2d071e2414c498d7b2d5623bcc2e90bf11ee6164bbf88f326321d14b109069228e49dcbc3984dac86613293bd85d2d5623bc3a298931af63cb4b109069225a210cc2c932d271a3b6c81589052daa24341c989030dda58149d79147217e23cc47b838f23125dfc98c81f7026a49dc207890f2202235c79987b925924faca09851b11da634c10d8f0ea4ef23bcc2e87452d56624c6bd8f2d2c4241a49c689052daa24341c989030dda58149d78f0d228e16bc8968845108661649968edb24ee42fc47988f7071e4624bbf93192032399c47c864122be4ec47da917d293221ac9f893ef120212dca4f8f231e3245fc8d893eb2cfe16fc9d253ef91f25aacc2e88ef0e8a44b4422884330b24cb49c68edb2056241448186ed275e4fbc74385bd27d63c7c877987f0f164ed2b10d6d5121a0e4c64989032d5623bc85f88f311ee0e3c8c49605162a525c9838905168261a47e98c0b2c422eb4c2c977f26321d149968e6714f6363ca5898d1292a240463081f701ee58fc0af8b9111da51fc5948ba30956531c59b90c7219e4b845cf92d9218a3edc96e937718ae31c497f904511f22f54a41840f21ae243ca5398832a7a314c6368c8d1e564f3498d93a9154a16bcc2794a1163a321c59998bb30ee4bb45cd930125fa348497b8dc130da56d4c4353cd99264c1cc348ba3218e2cdc8678b9f218a4b749bb8c5718e2435cc418c5318da32347958fd325c24b647db92ff12065264a0e9481190e4f346348c4f30da4bdc97e8b9b30ee2ccc58e8b09309e3f4455293030eee595cc385045920623cc07b88ed208a42fcb1f8f3d0dda23dc8c4864122be3e6ca4f93b12876243c791917d29323a1c2e083c722fe4edc8d8852927d53cb658a88f311ee525c98388ef2d5624145a098691fa65b54486985d2992624c6bd8c0b175a6164bbf93190e8a4cb453d8d8f2c0e42747f893c528525eac78497a91fea2e446308ba3218e4b8496c8f2d21ba05fc0bd98252f36252432688f917aa45f4a4c941d284251bc552840f29ca43649fe94a7166e4ddca9e90cf27922e7c86290d7310631646388e0d14ca346cc184e0d811252240458e0d1c2656c2796cc0b162a23cc47b9497260e23bcb558905168261a4b6a890d1fe22e445d18fd3175a431c97092d90fc631844808745278a42fcc2c977f2632))) (q (ReplayFast.packedGroup 6 0xebcb1c4e7398c22f543088bad11f253947af8b911746431c86c937729064ffc7048b151faa2cdc8678b9f218a435cc418c5918e22c2458e8b3330ee2e6c97e92f730da31546368c8d1fa6434496c93c925fe3a4473396ab30b2363c487920b1f6a4ff49e8886b1ce639d47548d1b27e24fd46aa84b71f663f0c6238c4f18d25bd46858d0d2b363eac3c58f351d0e61c49c384911f9d50f647996ab11de6164bc1977f263261747fb8641275263e4c4d96d5121a0fec23a83f5120a243cc6894c90cce6224c5a88f707120e3ca1e578391e65aac477985d1fee19049d498f931365b54486890b08ea25e4487866711ee5e0c83483752c16240481498b4af07242c0ff890d29ee24146f198b52c0a0e241c783931e42240c8ff86ed280e5e0c3d74de3a15a0c9419594631bc66292c4dd6d5121a617447796ab30b24064214897d313609bc134847b120a242cbbf8745265a618c47b96310d121a1cc6a88f311da4c6425689011f120dcc1b697e910862114a0f84151d91507e47c956b245250ec0b64f8991e64064c6594952e1e1054a1d8843108a3e3691488f8ac635aacb6a890d30ba25f4c4d847b11de61644858745265a618c47b977f120a09a4137890f2c5e23e420a88f326326134c65949b1f164e340878fbd12021bc4b188f8cb137626c482586391de242c3a2890f2032509c42b900b2f2641544229862b1375b54486985d2d5623bc4be890f22be23e420a842930b2626c7c4890b2efe507c82e98d511e623b4256890106e60db4764541f9f125aac477985d313641a44858745271a5b54486897d121e457c47c84291fee4ea4a0f88d91202477ca26890300b26104479894906e60db4ace4f89b1365aacb6a890d30ba25f4487915f11f210542148f8920ba23ccc61c36b06e23b227c4d85d07e60f64b6a890d2d5625f4487915f11f21054c7c8f8911ee23ccabf810f3185626ec2e96d5121a25f4487901911de5aacc4d874531263d9c47b942710ae445c8059055104a40f4422888c9ecf23bcb55985931365dfcc2e96d5121a10a4c4998d511da12b4630890120ba1d144799319162a25f4487915f11f253945a08f5f1fa61054a418bd5181629ec6c794972c12622cc6593072c7e03d46bd894d166e51fc5c890cf17462e7c86892e325b243647db937718ae31c497f8f67175a431486b988318a631b464698ab26362a94c278b1d166661dc5cd92fd25ee61b46278c69307e529ac55d0ed11de5aacc2c977f30ba5b54486842931aa23b425689010e8a4cb420b897d121e10ac8be8683292650ec8c188451d0e62ac81e89030f5e01644139151228209fc8a54f67921e4064a138f66b12723ccb5588ef30b2626cbbf93190e8a2c54c2e96d5121a25f4487915f11f253945a08f5f1fa6520c9ff841517aa302ca9e8429084e10ac53d8d8f1fee4ea47c4864d11ee2eb4552949720ee38249838b0925b22cdc58e90cf16662e94c3b90c717424364862937721ae620c62c92db312635ec68d941d1202318463894a72efa240c02c927101ee03e407a9226a4e3240c02c8c0b2d56457c5ea88f929ca2d047af8b1511e6525c9838b37219e2e9486390d926ee520c9ff8e0916122c7459998771742431486b988318b2318463889011a363f4c83b92d925b654f4a4a9271299e4624c6881f7244f2e4491394419e6a54cabbed6ab0dda51ecc8588db1722178c7855271a92e5aac5a0915f11f25394605805124e25df4c85821b28822e42a0ec8ef0e8a5072a0fc6f10fce507c783589391ee6174b5588ef31f261643a2932d11e65dfc98c96d5121a105c20a897d121e10a421383fb07f20f7cc4598d11292046c8c490b7283a2404c2f9893291e23b448194892f1a531c37698ab28f64bc410d8e8511c21e5c78e977d1e0e46b49b98f650fba0aa4a16944ea83b1bc43f387af11c23c1ac4dcb1511e66174b5588ef2daa24344be890f22be23e4a728b411ebe3f4ca4193ff082a2f54605953d085229ec6c7890b1afa529c68d989b2632507482e98d511da12b4630988b11ee2eac8f2942720ee4c0c8ba92d91fa22a947ea8fcd166e2c748678b33174a61dc8638ba121b243149bb90d72792620c62c8c7123da03e407a952d1d8d47b65ea88f929ca2d047af8b1529064ffc53d88ef23ca4c0c7e88fd5166e433c5d290c721b24ddc7e68b1d166661dc5d090c521ae620c62c8c711fa641dc96c93c920ba5b544868d1b11e647b495782051206324c5c8942b239660c2c45c8f303fe632aa0ec8f331364c64b6a890d30ba242c68d897d1b1e35f4a538b1511de5aac487915f11f2105c20a8c0b2a7a10a4213842b14f663e47fb93a91f121934a4c941d11ee2eb4552949703fe632cc6889490236462485b988b2ed2624cc2f948f1e3a46344818c9311da5bec0c984ad095612a4a428c61290201e4ad1588b91e6525cb6a890d30ba346c4be8d8f1afa529c58a88ef2d56243c8af88f9082e302ca9e8429084e616453d890118be1d04a39988b291a518c476805105220a54bbe890319265bec10d876f29425104ad1589badaa2434c2e890b1a3625f46c78d7d294e2c5447988ef2d562d04487915f11f2539420b8415181610a4213901930b229ec89a9341280e1d0439b872b12023184c4d905d31aa565447b8bab23ca509c28c917530c62a9482a902b0c2e) (q (ReplayFast.packedGroup 6 0x20b47fb51a5874a41cc48696d511e21de432891a526f658143d891671dce573c78f873711dd573e07a96d511e21de432895cf1eca059482e8ff6a01359c44805047a312411c7319008a147428cafc5585920a56143f293aea447015491154c191e2132ca604ee59eca05aaa58c8f11d663adc2789666b1ab146429297a6ad635ac447b949711e5377e8be8ddea8372434b6a88f10ca25ccaad7cc592b5d4c8e47886512d9e39b4991526191da3dac27f926129bd5e76b0288012f393be6c2e88f12bab5754486847508f6243c33393bcabab1944840990f2ba94a3e1b4928e9def0154b4788ec9e13242c3a28f089de33bc477b8ef92b19638e48086f131c539e681d975ca4ff176c438938928ee49fc9d7581fa5b2607a765cecb1daa4cfa99bcecb1daa4cb2a7bd17d0cce197ca7b88f6abc723cc1c783892bc55c761c9971ca187430c47953758b7e4dd2861d1892c7e430a871cd1b1fd143d63788904b1f324bca69978eb13740ac82a55e38782578ac2ed6d5121a5aac477985930ba626cc7c905d21ea09a423d8689120a242ca64977f0e8a23cc98c90e307120e4c481965f266e23dcc269138a1c7242cbbf88f32632420c84290e2a1eb63e482e96d5121a617447796ab30b243d4bbf87451cf24cb473388f328366354b028389071e0e4c48289030b5e1bb4a5888f723123b9483496732f524e349d788451db63c34a3d87ad1d26235c75690411dba4fac489890f1f6a3cc428d8e8510d621b49fb93f527f61e7c22e8461066a566440b93b728da3c6478b813526f23d9426386d32d06381c7269364a96323bc3a293369dcb302cb5596d5121a23bcc2c98f920ba43d43a2932d11e65dfc98c98d50726240c48286ed1dca2f5458a838f071254b49838b4130d223e4a728b37219e2e94a4185af19263574a0d8d7b1cf2626c53d8d8f1c865254a58918903ee43b407480f72c7e24046308e6b172223b4a3f8bad173e531c86390c52942436486b93773106315c6298c7118da322c6438f2b3176346ca3d971b0f5a3b545528edd27d661c4ac58e8725e63f3c9c39887294e4b547f395191a3e34747e196872e5e5ffa772c7450c825c4c47b9495287651ec3d68e871daa4faac6ac905283635ecb5588ef30b243d4bbf98f911e62c5498c874518164174c4d96d5121a29ec6c794c931aa420c8428b4111da3fc49e2912d28525eac7fa8b91105620bc412890118c23d8c6ae8d5521c6190432688f917aa2a94a4194e527fe3d7c7048ba31faa434459b92d9219e2e7c97190d926ee4f2477288f7175a525c86290d7310631646388f510f5e642c46e94a69ea323e4a72941b1af65aac477985921ea5dfc479931931f21d149968c0b20ba626cb6a8a7b1b1e243c90593d11a361eb43d78fc31dba3d42772d6ab11de61647729827290e4aba7a8c8f917222c54a4b94950c3208fc8768bad1ea24e1c7438fab27d6510478f50e391de1d149e290e3305d506eb5588ef30b243d4bbf88f3263263e43a2905d31365b54486985d07ea2414a6498b507120e4cc45890311ee1bb499b50f5981663e4b6a890d30ba23bcb5598591b1e242c6be847512f2241448794a722be2d0447988f9290643d41c4838f0726240c649941b07e653b2a0dc8ef1682457c47c94e51ebe2c54479952d260e2cdc8678ba50dda2f54a9e85b10b5e346c4858c0b20ba29eca0d88f717565c2c3339337218e1934a03874121b22a94480937720f62e442e8976301ea4d5cc4b9410a83723cc48581ff1c86506c8bc91272c7d43d6c2e88f929ca3d7c7e9948327fe2f54c7c96d5121a242c4828b1511e611d4487953d0b6216bc6be8d8f294e346c4bc989b11de29ecc5a98d5215a0c94196832b223643d447694632df6240c64994070e6e1e543c49557120231849819481207a0dd47e88f312b163f5478e92c1166e55c458e90cf16662e94c3b90d117424b649718fb721b24f2c9bb8c5718e2322c79597611a3e4bb4c5d8c8718da314cc4190d7218a2eb45d593e503fe378ac7cd89b2daa2434c2e88ef2d566164c7c943d04de09a423d8477120a242c48794c92efe1d14b1788f32632458c1c48393228e240c834965f1c864cdc47b516391e623e4486847b12161d1484190851fe24f14c2598d1272223dc08d90ed01f240548b1543da87a5aac477985d27526164bc187452efe23cc7fb864111f2520c5a0864d181663e4c4d96d5121a363c4828d5d1ce658141c4838f0726451cba494252a5a240c64987e3120231843768b15235a3a44470947a9d2319045ea8b4111f253947af8fd30c9a2a949ff8e0922aa2cdc8678ba521a24b645848b1d166661dc5d092e321b24ddc9e48ea90dda35ec477932d1d2229ec487920b31da4f443d793370f5a3f0c76a8ead11ee2eb433c8edd0ede4ff4a7b90c50cfa61c48338f21256e435c9fb93030bc651fc40b9883315e2e4462b8c532c824f4c5cd8c7118da4b4c92492fd18d2500497b92ef189d39ce477890d120a53246ae8d7b2d5661643a2932d263223e4a728f5f1fa62a94a4193ff1c122f5453d8d8f210642147f894292f563fd47848b91162a2404630861117463f5447b8bad21a2431c59b94f71ea2525c96c90d9219e2c249bb8b9f163a4f248628b3321ae61dcc418b9b25fa4bdcc368e732a7a237c46d94a71a3651ec4818c952a66) (ReplayFast.packedGroup 6 0x40cc9c7921b2a4e40ec479963701ea23d2bded53720e6257c487925b11e2242c42b97bd121a476498588ef28623fd498a873d1d3d5ef68399537309623ba8ecc95f121e242c92d91d922da207494f516d921a407c4c791d4aa6f23dc11688f920e6257c12b925b11e2543423d843708722414a9b916d11dd61d64818c9530e945b6485890f11e21d1447987ad205a45b4a8396970dda5b1c48089032c963d940b2914f050a03d498697bd11e954de47b88f120e6543423d890b2a6e1d14477553792be496c12e8c0d11ee2eb411688f120e6543423d8437120a10ec6c78d7b1aba538c8b687670ee63c7c47c8777120648dc68d890b121e54f455195a52a6e624489658d797a623e4c408f5f1746431c86c93771ec641dc96c8c5925b623cc58a9497163a62bcc6b589196822f4c7b1907725b24ffc70488f90fc61f9cc4088f3162a31847af94972cca4c1c5d18b092b162cdc8638b1d1ea6433c86c8b33315e2e7c9bb9877218a4f245cd90d725fa620cc48516d9216243c75b87290f1a45b442a90ff10464e72a86c90d0ef2543291bcb931fe22e42711ca8b29fa2a229cbc83d0f024dea786c83d0f02468aa28c83d2619490e3c09374aae73f1c7048b09163a2ccc92394e5315e55cc47c58d9a1ae4b7c5e992fd29ca6362c46cc57189e31c4c46504d91e21524826536198de31b4bb68c4eae8f5d1c8c34ea1a2ce599a788c7731e21474ea33933ca1f7015488e51a191e24e6c3b98efcaee3242cabf9770ad4f242cabf96a71e4157465ea8b4111f253945518fc71c123f5459b90cf173e431486b988316122c74599987717364bf497b986d18aa54f47af8ba3218e43649bb8fd320ee4b6462c92db2b5e346c4789331311e57448d090110f12444cc57958b1ead3c4639991a0a8a73d9482e960528a55d4e1908452a7eb3d940b457b7a15a40644559086ae930e24ba497b6a9e323e4746966726eb1db478f4e8d91f23a34939926526e95b46b6a96d0addf591cb90c4cb2e41407647d817d26b5586e1938f1c9dfb23c478f87672ccd4826904890aaf274c848ca53b7adaa1944478501191f22f54a729010b1cf2434c73909a9cf71bb4b8d5587ab0e23ca9fdc65f279d561eac3890f27f66174478894b040207dc60588f71cf65c2c333864d0ca24ef49db88ef28e224129dbcb151e5235ec6c793d111f2539482e8b9316822f5448788f70cce242c42b88ef23ca2eacc2e88f1154629ec48093b71f025e4c8cb90691dfa4e4cb0d8df5203a4124b7794f11a3640b487f953d1e3e20bc79a8d5f27e9586e48788f72f2623bc4858f811dfa41a44808f291af6363c9e8890d0cce215c8f28bab30ba23c45518a7b26720e3c85b948f1206586cba988ed09fa1a9c7a6932d0a32418478896b11a361eb4a9e93310dda357c7e190fb23a63a849b053b792161d144775587a7f66174478890b2b0e24349db864311f2103c48288f324864174a285197b0ba465c478545191de584c486985d11e21d14840908302ca05b48568149029e46843d689012d2e1bb47de8903267201541678ec911da5144b7450999cae425a921c8f303ee2eac47b8201121623bcac393fb30ba23c49db8643120a19345a08aa314f6490c9de8b1521321d2c78696f8a133363c6bd866724164f4448688f9081e4794605890b120a3574a728bd51726240484c8d1b0e8a420484190ad0f5a1ecc376890326720c9c9cb8fc31c46342c9988b011bea183c3f1938c9c4723e4acc8337031a388c91b5099921a2414207934d0e8a4202786c56923414cbe997938c9d533aa478693fca76f4edc82e826321314edeac3890d27f6617447888ef12162414b0993b711f2103c3a29081210605948568ef72fa942061c991192e394edec2e88f111e608040fb8e7b11ed5be6477890b0e9651cc3f396f8ad8f13c4b635587ab0e23dc0fb88f2ab0f2414c2e88f1121623bc3a287790f5a19448d095871202240c9db9081276223cc41791652ca64c649c69261265d4ede10088f2a7f706cc0da907311de6174478890b27f623dc9db890d0ca22414a0d9429120624047bc93b111e6577c7fa861122e24cb498c84fd29bd577e3a288eea76f4fec47b9073121623bcb15920b121e4ae43a297a91a360ecc1d891e5175606dc5c9985d11e22a8c53d8d7b120a3574a1487e323ae23cc58a98ed2b4237d46058e7b16822f549db95df26623f0c9e88d8f0ca21de4c9753b791de14043b9932d0f5a184441793bca7f707dc479568bad1623c2ad9d5b311f14fd67e193319f8e38247ea8b37219e2e7c86290d731062c2458e8b3330ee2e6c97e92f730da31547af8ba3218e43649bb8f6321a24b6462c92db2b5e4bfcc1c988f2d9a4cc29fbd20526993ed6a3988f311e223bc88387830aa63a0c9a4916b1eca53849a057279d625c9a756d3191eca5f1ab45d2652d153a4e10197e0aa8f551c54456738ac244d49a08ebb1d9e59faafcd6ab11e1573e80a91e0ae4723c43c19722a34b240c3c193489dcf3b9c482534b9dde4d2a773c8f3074a243477390732836240c8d28f712daa23c432895cf1dee23baae7c3a5121a5b543bc88f09dcf0e9448696d511e219443bc9698a6673b3cb4651a591e646941d29073121a5b544788779120a19449bd9333105a3fda8d2c3a520e62434b6a88f10ef22414328937b234a)))) (q (q (ReplayFast.packedGroup 6 0x53d610388f2a47b3ee4b55890b276e57e44c994ab11da2414b6588ef30b2243c47c88fb247a23cc07a817d2bde5d6c944932b2b77550c47b523da76e3034afc8bd5168223e4a728f5f1fa62e445d190d125b2346c7dc96ab29562414b65890f2a7a35f46c694a71216194c552948327fe382447d88f3162a05f49458fd526a208b4118822f166e035c47b8bab219e29ec8f290c7173e4c0c86c90c51f9a4ddc86b8b1d31062cccad78c5930ee4b6c5cd92fd25ee61b462a988f202262bc91e8b0115fe562c09098f51f931bb43ba907ead97242c47c88fb046611e494588f2a7833f0c9e893c12d96482aabcc8ef26821cdc89a8f371e3e550c28d88f7030655e283fd07f0f5959d6479817d2a5164867f89386a957242c9db88fb2956081c47954aba956242ca9493b711f605f4479507f8e6e563aa55d4ab01ee23caa55c90b12024edc47d98191f720144b5592a111de6164479817d22f25f1a7dcc90511e23ee4480991f11dd3ee647886531f7224149db88fb11e2194c47a94ab1216080cafc88f928a20e9492f907f08f64d6cb26820902da47848f4890306d263949cf4fb991ea03d44795455ac524a94480874328a952aea55890f2bf223e4478865311ea4edc83f945111f63ee423d928911ee215c101935b24b60e944c789052a0e2404479992101ea55f447688ef2eb659d43a28fc90a813ee6a2888b72956243c7dc962b11dd3ee69db945111e2194c47a907f2bf223e447b8183251210ec8e688f2a38f58ac47757cf8e7e5f3a902c1a9240939f647d93512a6e4d728b6c82123a15eb647d81f52f5960b67119302a31f1b9c8c74f7992023184b1c54bba9764782a28d4511206241483f88f10ca623d4afc88f9276e23ec47980f5040247840a4814f1ef255f47b588ef323e2404b1b8fbd27224c649a094070e8a4d5c4858e5530593de6478898f2956243c482907330ca3de43fe96b10ca623d483f93b711f65e74afc88f928a2240c47980f523c2053c1008b15192a3634a9e8d1b17262a8ca728bd5168230344778a7b323e2404630963722da1d1473e890b1afa3ce41d583a9294e5bec8c48bab266145b69db88fb11e2194c47a8201120a41fcbce88ed11de57e447c9451120603d48f08149029e647c4808fbd1ec213f49a04f79a0e657e447c9451120641fc478865311ea23cc07a91e1029e05249db88fb04022c5464a89051b1a52ac4878d1b17262a8c5ea8c0d265623bcc8f890118c23ef453d9391263200dc47684fd268239f607a890f2a7a53945a0872b0e8a1cdc4858d7d1e3e388cc3883a9294e562cae7952d1cf951464828d8d20fe52ac487953d1a3623c43298b9311ea263c55195f911f253945ea8b41276e303447d88010dda51448398f7930ca45b48e388ef323e3ee4b6c91672b762404630890b1afa1cdc47999210756529cac78e2330e203d44768f3127fe5f542658a7b1c1253d4ad68eff2d6151464788653131e52ac48789050dda23bc9db95f911f223d447988fb040203d4b6c874528d223dc48592812afa3dac83f983c9f731d14b6c507fa76e23ec0be88f2a9574edc478865311ea23eca55820111e552aea5593b711f6241483f890b11e223bc3a296d912060e4432988f5020a647c48088f302fa0dccb32939111da4c6427e9340a95757e447c93b711f6241483f890b11e223bc3a296d91206647c480865311ea23cc07a817d2b9e0db49c89319006e52ac9a0507fabf223e49db88fb046623c432988f5040611e480e88f2a8b35164485516991e623bc9c8916920fd3f267b588f10ca623d49db88fb11e6080407a898f1f924d1cb6691bf1f721cf441e97d5111957e632586492bf13f269db88fb11de3d94479817d04025f1c98c8745268137be7b58def11de23c43bc874526925dfc9968fc9091a51429bccf651e2f3b6cbe44defa76e23ec6f7817d11e537be9db88f10c9623e447d8f6b11de1d14479820101ea2414a2a96d91202240cb1b91e11bde053c7de8f6126813c6698c88f2b25f23ec11c81f526b545c641e9514ad4750147f594032d455a2e7b280552d16240aaefc6430c8257e2b9bd7372ca7143447a5165a42e4d227f2cfe517595f5698c906927215b968c496e4b12341cc77390669d3f03ac0c28f9ca3b3240c649942aa6974d2c46555d1ad1a44d2c19c8550e5a4e32b66cee91dde4152aa3d547151549164228735244960e685696d12135549e77388f4aa3f24347f896a4aa1b5f74bde552faa5e243abdecf6502c954de482953720e6257c12e8c0d04a2095c92d88f12f7a25e4a8688ef12f241cca8f890d11e21de43fe937b0ca623d4487932b323e2404479952901ea23b4bad84fd2a85547e4788979121a647c8f29073121e1de4a8f88f930ca2eaca9e8d8d07d235f4a538d1b07ca0f9cb58952710c63c8ca728c6112022f5455188f1162a4c1c5a08b37241e54a48678fd32ace2e9483b93d5218e4b6470490d916124ddc58e93c9166661dc5d090c521ae620cad792ff14f63d5cc5793d324922e7497e92f730da3154c1c988f20223d0c5c8924507565b32a93c90f121a23c43bc98652d62647c48091e51756549cb6987ad2db240b43c6969712065b1cc198f35261a0a14884890d11e21de43d6951f11e62c548008f7b172629ecae85833b066243aa93c90f121a1de4c32872b0e6e) (q (ReplayFast.packedGroup 6 0x44cac14d82911e544ce9db939b11963a2c8995829849e242c9db81fb040223dc47a98292cc657e447884ff2cd2609c890873d29fa4f843b6939aabf323d448598592f62609c9be53b7a76e57e447d88f91f725aac4c9923d207e5c0c7c294f52742520cbd8825f04ca4d04c148f19287e44b483488f324225b04ade543f840e23caa41d23d2bf223e47dc96ab276e23ec81f94832f0250fc4795483a47a24149db8c0d2bf22f545a088f929ca3d7c7e993a117222e8c86892d929ea38d47198e2d2e063ee4b558653154a520c9ff8e09132623ec1fd88f3162a07eca968fd511ee2eac4778a7b16122cdc863942923ca2c7486790d9120231849818b33173e4ddca3f93c9315e61dc8628c5720222e6c86b8c7125f24bf4c4192ff25ee314cc368c6d1e8e32346448fed280a3faca0192d51aba35ec68d984b2c563fa468f8d8d121e54649e053a1ae064edc47d820111e553d6a7a9703276e23ec9d0820711e54e86b81923d1f7257e447c93b711f64e84bd8825f120a63bc4818e5d11e54e864829703276e23ec9d088f703f623ca9d0cfb91f0a4e84bc09703276e23ec13095f911f223cc72e8c93276e3034afc8bd5168223e4a728f5f17222e8c47d9703247a3ee4b55899311de23cc0fd8bab218e43649bb8653154a520c9ff8e0914f647949818fcd1eb22cdc8678b9f218a435cc4195af162a2c74599987717364bf497b986d18aa4d846468f2b285231847e990d125b24f2497f826101f24acc4818d5d2a8224046bd8f3b1f0a346c3a2984b2c561dd43768d8d121e482c8ea87b727a23c6c84496b124fa3a74c5792a31f8a404447694a31e8e014401b828b19125e549268fe900fe566cb514f1b9926240c07c8f3b16823bec78d949d237646c47e1816511da50ac72080371a165f4c926807f2b313e167dc96ab30b223baa7ad703276e23ec10088f2a7c307ec47b93e111dd4e86b818fb9276e23ec9d0825f04c253d4bc053a1abf223e480a93a11f0a23b491e97031f725aac9db88fb207e264c7819709202e240cb0287751ff65cfc9dc9387014a16542c9921507f610fc47791d51e123c8c4828f1b0dda46ea7fdd7031f725aac4c993b7305223ea9d0d23d2e0657e447c8fb92d564edc47d903f132643b49c398292e7d3e16b8195f911f23ee4b5593b711f648f481f89931f0a43b49c398292e7d3e167dc8051276e23ec0b7817d11e55c0e9db88fb2e0605f4479570391e64edcafc88f91f725aac47d923d207e4d6c47797b130b24d0478c89932e063e14446847907ea241448798ef10ae240c47b80592bba632ab81d7031f7223bc91e97b12d5661649a08f192bf223e483497d52c86634448298ef12064e8472e5211a76e23ec7dc923d2f625aac4779859265a43b44c980f5270e3a1cafc88f9242203dc47680e901f240fc833918b304e3b6c7fd90791cba5adc3d98903121e416481e5703a76e23ec7dc923d2f625aac477985926824cb4afc88f9207e264cb818e0726b60fe4833912d1db623ccbea90ed01ee03d447693872422609c7438ffb1d5641e472e890f2e32531c4814e07a76e23ec0be88f2a47b23bc48593b711f6393423d88bf1afa3ee4b558653154a57e447c8c0d120a357491e88f717564794703925b046608c4117890f1e523efc9958d1b28c654f44808c6111e605f41ba935101ae29ecc1886ed1f9263948b392811d665b2ac18cbd5168223e4a728f5f29064ffc70493031f9a3d6459b90cf174a431c86c9377162a2c7459998771742431486b98832b5e3f4c83b92d92792240c64a8059255e3974aee95e901f251fca968b9118a662bcc188b9b202231b47e192fd191a3db497b8f2b240661b47a791f92de6439c0199580a6574edc47d94f51215381e48593b711f6393423d928b11e548f648593b711f6393423d95f911f208b494588f2ad975f9c81b4e4d920a4edc47d8fb92d56264c48594f511e605f44778e4d2bf25b2c4878d8d247a6374703932b1afa529ca5596d91f9260f42dc90ed01ea4e1aa55cfb92d5647949db88fb02fa346c48594ab11da53d4afc96cb121e54f43298aa511f253945a08c0d1206016472e95dd319238b453d9543095a12bc630988b17563d845c898529c9b3ee4b558993276e57e4a5588ed2d96243c6c688fb121653d491e98dd11e605f44778e07265623e447b822d1c9a17740c180f52eb64d04c6787370e563c7c28d8e8528fa497472e89029c9b4edc47d8fb911e605f4b558993121652ac476890529ea57e447c88f7045a525c5d696cb121e363491e98dd11de346ca9e8d7d294e194c5529483168230345c88e4d2b163f2448180591cba5774c648f3d02360f04a59915321c24d94c3292792d7e41e29b2cfb92d56264c95193869c9b2f5447c94e51ebe4ffc7049155166e433c5d290c721b24ddc7e9907725b22e7c86290d73106316496d95af16123d4cc578b1f166661dc5cd92fd25ee61b462a988f162a4042703d3b711f605f448294ab1afa3ee4b558653154a57e447c948327fe38244c98b4129ca3d7c7e98bd5181a1ff445c87f910025af495996b1120632545c890ed01f203a48aa8b091cba2e8c59b8f3d21a2433c79192d9173e559c9718f5321b262bc9bb8b1f166661dc5cd92e521ae620c62c92db24fa2eb497e92f730da518c7bc55ad8ffa3c8ac78d8f111ed) (ReplayFast.packedGroup 6 0x5d6447b96ab121a23e47fa88432dfa11dc85d9689121e3a5c88098feadfb23cc87688f9121a05f4b55975911ee3fd44778845255e240cb7e938d2d56210c48690ed11e605f4957890320d24e4c824838f242e5ecab7ec8f72d5616d4b7e87632b7d5d6647982072eb15b76c2e88faa0b73c549d75681920a23e447b90ed2d0223ecb6a86ed20b62434481905d255d5a06b4096dd24ae23e2a81c8f90ce25bb292bc9050dda240c02c88f711e653864869829276e5aac876817d25665184477924329c2550a8ebc17d255d44661969118ad03241487686ed2d02240aa78d4f111e14da624593689d1b13e47465245a48a242a786cf0d12194fee9fd88faa96f52dc47a5023a0e60e948d15661921a1de4726505b91f619649de582dadaa23c43bc93b70ae9541e47688f3120200dc25b5717921e23dc47c86710489407e48693b7203d468e48693b72345393648693b726f546ae48693b7235538ae8398e2aa757392c9d554f1a76e53c29b4c4ab26d154569db9514a817502c48555b9a80e56e294bd3b7252d5a2e028968aa6974edc9a54e8d9d663a32c7cd8f911e53aa646c8ea8b20f4edcc8357c7af8e23ca9c0d38111e53a7e74f88f4b06760cc485526189fa4982786d3b71e194e5e9cb890c9bbf197c6ef55c7ab8e23d2917d22f120961463a29850ae870c84ba15225a44a242ac15d82b11e55a86b6a96a0a85b50b4b5555458ab25512b91d3b72e454076c0d901ca59f4b3c485576ba76e5daac0ad07330295cc69db9730addb4edcb764f5bb0363d6a850d3b7214140169db88caa6475b5499154d9a76e5362b67d6d52d9d4a7ec2e88faa1973f1c865564fa8a22432b40d681255d5b76b6e88f911ee2414b27881f104e55a423d84771216243cb44929f200a20147825569ad5623e42da890d276e57bc4858479121e19c4b768893100a3a6480f884b2b19593eb6e90ed11f223dc48296ab11e605f4b27890d2bde4acc4858479121e224cab48f72ac9f11ec23b890b121e19c47bf87a92c9d5a2647b96ab0b6a57bcaa996891219423647c847908f6243c48686712dda224c2d3958cadbb23e447b89052d56267c4118829105e2404b6e908d1c9a23ca846c8fb0c824232726ceff11ee5aac2da8e4d12ba242cb8b98ff08ee3a5caa9890e9c9b43b40be88ef2d5641a4c6e8eff2faa4e4401b88ed0b2663fc485847908f6243c4868e4d28c244d44498f73237e3b1480f58ffabde1f744868f2308ee63fab6ec8f711f2617447d96dd120a41a487696ab0b6a23bc92186ed2a0e4edcaf7982d26fa242cbcb940726823c64479817d2fb5541e48188f3121a23ec876817d255d5b76479890510525b74c0d985d20395b76c2e88f911e6606cb5585e70bba41a487688f711f65b7412a97d52a56550c7f89460adbb5b7447950ebad5660b49db985d0f6652f4820890f21d64074479552daa5a23cac77cb151fa95c5e48697172bde23eac0dc2052b0e080447d505f91e600dc0fb905f1f7a5252bdac03711da13f44775859a4b6197c9ad5835a21a44b4c1a8900a07f40fc9ad5345a1da4e42af7d5ef11e65aac41f9345305261649db97b511de240c3bc937b119605f4b55883f2daa4d6c81f930b11f223dcaf4981cabdf23ccb55883f30b25814400817d120657bc02c816521da606c477585991e223bcb5598592f624d0478c883f268a60a49db88f331de41a4b8758efa76e23c4b55883f2f6223bcc779507120261649a08f19268a60a489683752e1d63bec7788f12d5620fc9a298292daa1dc43b2905b26b605f4479505bad5640fc47c93b72f6223bcc2c905b265a40c42df966111ed63be47896ab107e4d14c1488f302fa03d4bd898ef11de240cc2c805922f25f1a751d3451d4658ec47b843b2046475ab1dd84b11dd408e751902311e21de423b890f08f64edc44988cb2c76495a8ebc8f92fea23ca751cea323ae243c811950311e160d647990e5232e3f2aa81d3b70ef24dec3d6950310522232751c74511dd475e81188f1276e11e43bc937b24ae1d144775257a25a20a43d65345a04623c49db934508f211dc3bc937b24ae44b441487aca4af1d144775345a04623c43bc93449fbb3f7caaa8fdca68b4d149db925726f611ec896874511dd4d163ee87e3204623c44879257268a3c8c3f38901276e475c92188eea3af63348eb88f302fa3a8ac66d33b1d364df2751c8f321ca41a4bea9391272a00dc47692a31d4617e426597bd0b6e23dcc668902a68b4edc447877911953a8e47685930bf23a8c9a25257ac0a23cc0be9257204623c49db976f2f7a1de49a45257a48623ba811d02324ae243a811c95f08ee11e4c6e96d52d564edc479817d11de1d14a4997a928524acc834890120464dec3b89789306a4d749f0937caf130994bc49390a4af6374b5593b711e605f4b6097b111de524c9a0917927225f541fa912cb05360a492b88f2ae0723bc9db87452a2960b6c14925711e53f467e38e091fa260b4552581fa5ba607a921c4ff248560a6c14820711e548f64788fb98ef24d22bc0c05100aa23c4b9989029b7323b44808031273236e4847513391ea4edcc0d933b24876164478582991de4edcc1488f111e607ec10088f73036487cb3496632a823a6cad6924311e223d427f93b72cd2242cc13873d226556b63fc95acb05360a4bc055f98eda))) (q (ReplayFast.packedGroup 6 0x4cb49c691071db653f49329490ac1f4374c2e8ec92c1d547e4778731284e23dc8be985d11e20e4c48194ad220e53f4a48550f91da0e3ca875381a0ba58241b99380b22f41ccc8b51a1881e23e447d95df30ba23bc9218627220e240c9cd90ad0b7e196447b88f1081640644be909f20ba2414b68977f0e8a4684a8f9319265a4cdc76d96e50f5e07fcc89560f91e223d4477924311f250ec9be8843108a583c9d291dd24c9401e76d932cac1f18ac8a491071eca240c0b5960f200d5b9647a88f92dca49b4a6988f6adcb23d447c963727220dccc7c96e511ee1964a5b8845302145b623d8479235645b44824ea982fa23cac10c5c13041506680c9418a65f23bc921932d265e4e3476d8ea8aa035404a5e53bfadaa4efc4269797280e5452a70c8f524864ceaac4c8f52d725622878d0f1121944668c48f2111ee509cb6d53bfadaa4efc47854adb0ba23bc39894acab97572c9a05527a486549c9314de19bb23782778c23904665a028d7d1af30ba23eab1dc37306da04d409b9016a35f46bc48695ef120946be8d796ab11ee11dc487847b248a40f44778745201546be8d788f72c762414bd88ef1104642ea8d7c8f72c7611dc48291af20323bc4b5586ed2232240c1c99084ad0323dc47c929f2d022434b5585b529c223bc92199212ffa240cb36890b08f658d4c2888f2ac6b23e447b929f11de5aacb4085b529c2243492199212ffa240c9259366b24341ccc905367ad5623bc921932d20164d9c3d6566dad5623bc92197b11e9a402c9f5924b0f595ff6b5588ef248623dcb40890d11f216d419697fd0726639c23d890f12164914338885728d63d3428c966c9de35aac47792432f622114a81d0311dbb1eb476e87aeae6316d4921951f270d5ff6bfe890ca1d72434b55832d2a3d5a06a7096ab11ee23e42da93b72daa23ecb40890b120a43acc6e847b08f2243c44997312a063bc4b1a884d2bfe3dcc807955d2a8a23bc0418fc0abff5b5447d93b72bfe4832b1ad6d511f64edc99e9635203d3bc6b6a88fb08f2243c33888931de2257423d98dd276e5aac2da826b11de3f04b6e884b299a479c47688f32d7a50eca30975b2a8543ae48296d511f64edca7096ab11ee23e42da88ef2dba41cc42690eb30a223ca875d6ab2daa23ec477924311f24cb4818900b11321d9487556dda48617e27e0d2431f815a0648295efabde5b5447d4f05ad564d0492188eea9c323cca708f052d02241487696ab11ee23e42da96dd2daa23ec0be95ef2566242c23d84792ad2243c9d78f73112619c477f877528ee42348f08902adbb241447b890d2dba3fd423d84771216243c3f3873f1efd3c1648296ab276e176c48696dd1fea11ecc2254e1a9c24edc78254e1ad02241447996ab11ee23e42da929f11de490ca7098812bde242c76a985120e64df4b5e97e30eea01644815881ad5623bc92188f72d026204996900b0f5a56fc29293eb2a75538647b88f92d025382c40d2a11fe956feb55948d1fe95386b55929f11de490c47989050b6a53843a28f4d2bde4cb480587ad0f5e42b49f58edd120646fc422951f26f95386b55929f11de490c2da890b1daa6144839937d074a538276ad6ab11de490c996900b0f5a1ebc76a9079215a4fac76e8903237e3b14a8f937ca6c331549b04f05921a43b4b6e88f302fa4abc4818f051fea5aac48288f725425234a39900b22f223bc476852527d60144adf91e32f8d3fd6b6e890d11f223dcb5585b512023fd448588f328af5aac477985d08f643b40be928b24b6515c8009758a8af0dd4103817d11ee11ec876985131420e8481593832c6e59d42d1961911da3cfc9514ff59fea23cc782931928ad50b60be82072209515ebd893409feb3fd43a288ee9feb5b7478288f7120224147fa945728593c16b55924311dd50b648696dd11e605f487692af120624144808ff511ee216ca168f052d565a0447c85b531024e144778e9711ee2434479817d1fea216ca1690ed2eb24abc8fd97a9320a42248349393024616746fb9369208562065d58bd316822c5447b89052dba24047fa861716024c1cc348fd320ee2434479817d21da4abc481885b285a3c146c797591af6215c90593d1121e217464996ab18c2357447c912d20d23bfc7e5939131022e44a5b88ef14f6592459b8ba3181a479428c90cb154a433c86392d916122e7c86c8b1d218a4ddc59990d7279261dcc418b9b2b5e4bf497f92f730da31546368c8d1e5650045458a892bf6024c04c8f351e3a566cab88c4f18d23224c5d940b1e663a742c98fc511da3d5c02898af1ed24f4c1c4838f249256acbe6540b9aba2414a4e940b21c5500687688f302fa4abc6498b41162a4c1cc348ba3218e43649bb8b37219e2e7c86290d7310656bc6308c5518da32347958fd320ee4b649e489031aba241498198af27a64924a008f431e8e3224a518efb2c825274871d2d31f85528e4798b41162a318498398691fa641dc96c8ba3218e43649bb93c9166e433c5cf90c521ae620cad792ff2d5635744828f2325463a744768fc500a2528c7b4838f31da438c7e14f0591ee215c487847710b65aacb4088f90b6a176c42185e5108a21c478293af28ae4e1493f8f152cde3c8c7238e9920824ecaa2bc611265950b68769605285a0592782c9050c1e3a5c782945720b53fd687688f302fa) (q (ReplayFast.packedGroup 6 0x2c543f18e7b2102465c3088df512064c1c930922329be2cdc2a090cf173e431486b9883312a61b497b92fd173661dc5998b1d161238249ff93d51516551c95f856709124c32a96d4e51ebe2e8c86390d926ee3f4c86892d9029e405410c952d1512346c9ff98451c12240463098ef161251fc9e48b37219e2e7c86290d73106314c636988d30da4bdc97e8b9b30ee457c59954eba9d63e726ebc1ad121a35ec4858ea920ba2f546c794e5275245f433394272b66482c88f93d11bae1d144774dd79d5241749d481b907660ec448592ab11e641a4333890f1bae566ca8c952d1ed6561c4858ea9181624146ae87e71f862c544778a7b23ca4cc485293192efd4cc6790811b1756346c99856f996822f54b7c94f711ed5be6ac396ab15462e4c7548c0b20ba23cc58a80f52afa46544828d5d1bb24ea4b7c946917555be66c78d7b0cce482c9e8890f2b0e23bc931890b2df23184480890d29ca3d7c5d18a7b23ca3f1c70498ef166e433c5cf92e321b24ddc7e990d125b2431486b988318b24b6c3a2932d0a3218347d58b012ae661dc5cd92fd25ee61b468d8e7b12064ce4c4a560ba77a1934754905d276e2434773960b275223bc3a294f711ee509c6f554f78306473447952cfa3d24d32b05cea920ba4ea4b058ee711ee060c8e688f2ac173b9c82e890d0cce509c4878475269a24148f4960b21020edc8349407259d4ef60778ea92bbe193482e93b7121a4ef448793a922fa199ca7b8e1f11e54ef620794f92f224ef2c37d41b1209589e9db890ca15f23dc8c4946d215e392cb13515f962a2c72933c9012d2e492c9339096a73f21449865809ad4a240a7fbc1fd2c515a5692196ab11e23dac27e9694a40b048c479541591ea490c2f955d78c9a3a92b8ec7452f653ebe8769473226a4fd4480506fa0de242ab24c1fb2c9223dab00c4fd2c015cde87680f701ea5cdc4765315a63200dcbda913511da23bc9a098f70a4a1cdc77e5375abde2412786cea904f93a9647d817d26b55caeb95912ca86323bc92197ab11e2242c48694311d4a189c31485bf27363c349ba5431921a50c489f95ad1e46407c46793149d4b23bc9218ea51f5e1d14996544991de3d34a2457259206467490b9724a503485c422939b20821eca88cd18911ee45f4a13866731124462bcdc3892afe23d4c0d91e901ea5e6c47b97f5023623e4aef88fb02fa4e52bcdc8f5303655f47b589050726240cb5588f12f3611ec23a987b121e550c3bb86ed25015e6e482839312064edc47a9087215a1bb495487acaf97577c47c88f5303655f47b580f5232a497cb5588f1082a5f2c10d957f2f3610a49549340af3703d4bcd816cb0f761ec480960f30f624041ba931911ea606c47d80f52bbe23e4bfa88f724be4edcb5588f131a24e4482e95d5269a47a472a8409280e37aac3dd31911f6577c47c97f511ee23d4c0d925f01ea5aac478898930f637ac9c897db2e3a575a6f5c8fb276e417448295d521024d32c3dc8f501ea577c47c96ab11e2606c20a97cb2afe61eac1cc22d206d3a7e1ba960f040e11ec477985d11e23a7c47a92430c9a60e4832935524b2501c6f55839b0ba23c474f88f50c9a23bc921960f1d520dd41039839322e4fd49a091351d9e4c14a86941527214fd698c9758b07361744788e9f11ea193447792432c1e3aa41ba820708f64d5492c9407232e5a7c0a2975b1caa23b4c2f9145221d37aec2e88f12d3e1934477924320ca3aa4103847b30ba23c432688ef248652cc9d58deb2c7e47a4731983927ea5c7a74fd60f06ea11ec1d2967d2c1e465c75480f52eb1583e477960f248623d4c0d8f6b11f6617447884fd11da03f47ce8e9f121e466c9d895df2f36430447c842f24093a7e477960f248623d447d985d11e213f447680fd30365ed47b5840f081623e4aef93b1284e23dc74f8fbd2a924624852560fac1e242c1ba88fb30ba23c44778ff711ea606c07a83a5215246546ec9809121e466cbcd93fb11f252ec10d890302da10a49548e7b12096026485897d081a60249cf83111e393fdeb0788fb30ba23c43268ff711f2457c487986f2e2623dac37c40b12fa6174478864d12160dd40ff986f2412501c7cb98c32f413fde47d985d11e21934b07890b06ea23bc2078415121e3fdcc60905d11ee07fcc6194070e561cdc9c0842723fe58fcb04950f2ba1630e82e919731954e0648581ff06ea4874a2c842f20ca0e8480b560f91f66174478960f2762577c32688f911ea103c20a890f277a5e6c48288fb01ea606cc2e88f111de5dfc3a2931927025f54840939111ee630c7c0560f91f6617447888ef2032508ca1388f72c1e5f2c84f90dd120a417c47a91a1121e4fec47c963b2c7e0db4bfc93370e6221548da9197104a622cb1657f991f6617447888ef2846509c47b960f2f96427c86e905f11ea468448793fb11f258ecbb788450e8a6174478932d1d0e40b478f563b91de4374c2e88f12a1e5c7c8a48e8b2ce65824834837306ea63e4b1d962d07265fe2a87cf652a1a05bca878164a0bf617447888ef01ea417c9c088ed268254343989304ac1f23ecc2e88f12c1e5f2e32688f501ea5f2ab07c8fb284e23dca11909f2876583c9c0977eac1f50eca1388f7284645f4c2e88f1203223d49be9917108a5dfcb04906906e60dd41b68fbd120a583c1c9951f1206) (ReplayFast.packedGroup 6 0x240c02c96ab2266212c3fc96b1192a35744588d8d107e35f445288ad109a41ccb6a88fb1cba57bc0fe919f2c0a30349db88f3162a05f4b3296bd256660dc5c880e901f250ecad0934f28c6346c53d890118c20dd47d09769121e538cb8c953d280e5dc47329555029e0ca419180b911f22f4cab596fb1bba2a948658fe5315e3f348fa8fe0a69f23ec0fe934f26ba496c116956aa2675b5447d919f276e23cc0be976f25662412af7c90b2bde24128cfd6ab248623ba72ec9051cba5b5447d96bd11e5473e3d687712a05397648296ab1cba490c4774e5d9002240cb6a88fb2d0223dcb0293b711e605f4b328e5d11da3cf4ae395acacd321548da590791f608cc23b935aa8631bb43dc590f9682433ab68d6d1321e23dc9db9431213e3aa4b6a990712163a8cc14966911f2473c9a48f65233e23d489990ed2cf24ea4726519fa76e5b54c8788f72862467c84f9907121659a447c91cf26923d949cd942912023aa48be81832c2660d4b3c873d0e623934a7e9287223d473e7b59243239e23cab34d431233e4edc84f990712163aa4b34924309fa23d447698352f3a1cc480288992d8d59a6b6a93b726924e6c7b2862f0c4e40149be96132cf1641e9db9431213e643c47b81fd1d525b54a939349323e24047b293b711e659d487288ed2cf25434726590fa76e50c484f8ea9233e1964c8788f9121e641c899966921da3bdcb3c96d11c9a11dcc1494b69def4edcc8388f524865b547b28fb8b20f23cc9db9431213e467c32c990f121e3aa48be90e53036647cb688901320e53e477b967926f611dcc66941b06ea5b6c9ca4ef7ada23d9477b96cf2a4e598a77bcf652daa4edc77b934912065b1c400934ab19b50a4480981b1d52506c1b696db2729506e8f48164a8635b449db88f321ca4174a18941b1c9a240cb028ef702c950c6a1888f9319a4edc47990e520ba5b549d488f51f6a4d249cd8f652a1a514c0b297c711da40141c98443263200dc77789032fea44d448098d511ed3ed6c6693b711e6439482e8f6b24c6549c27e9549088650a44769017120200dc7275431b19a4edc47990e520ba5b54a5894311f6a498ca93850109fa110ca1488ed02ca2404b45803732025caa7dac8f320ba5b549db93491eca54340b297c711da0e4c01b89031f6a2402a18d3b711e6439482e941b1c9a240cb028ef702c952deb6a93b7275223d49908f9d232a3dac221952326914ea647996d5276e490cb8f8f652a1a05bc0b297c711da053c0a4843f071e110c8bc962527523c82c66d3b711e6439482e96d5303623d492198cd26fa6084a5b81fb03fe4ec4a14917d120250c4944971f2736189c47c95b32a1d4a263c19289120552de479981b276e23dc90f88f524864df4c6696d5296e242cbd59541304e1cf4a2495ad2bf152de479981b11ea490c47b94b7276e4df4872905d230a25442fe866728e644d4487890126324e4c479981b11ea46148be93b724864df4c1096d52512240c3c1941b298211d4ad9911930be23b2944c8f330365b449445431b03623d40ff9430a51323d49219133276e23cc872905d2daa5c7c94894672cf20e4c7265353920a4d4c480928911ee23ccc0d93bd11f605f480e9073297651d487c91c7121d51d69a98901251223dc9de88fb276e243480e9073309623ba944d3b7121a40741d893bd11f623cc0be80f530364a2421b91b2a6a7407483994bb12161f9c39f912ca03b52ec48593bd11f623cc0be80f530364edc48688ef2d2a40743a2935328ea23dc85d97d526814d4e48588fb276e24343a28477121e178cc22962b26a6240447b90692f125eb280ed4bb12164ef447d88f302fa03d4c0d93b7203a4a2487c979111ee243c42b9471120258dc9c185d10bc6489498b975ca7075e4407a981b121a497c8ca9383041a481496754bb91e64ef447d817d276e243423d928911ee0e9447794bb11e243ac481985124964d9aa5dd3bd11e603d49db890d074a23ec23d901d11de05f49e2946912055d7639e975ca8d311ecc2896f8a78b43c410991e0adf31ddc92587aca753501c8f753bda77a03d447953bd91e64ef4773890b120a561c83993a9308a5be448093c5232e4e429ded3bd12094e0e8c0919526424e0ab7cc74511dd4ef69de864d2df2497c9db93a9121a23bc93194691216584cbbf8745232a430473d818d120647841c994bb029e059484182cd00aa42b47088321059e23b4a318f1d095e240470c8fbd11e551a6b7c93bd11de498c326925f276e5aac9d4890d11e603d4a34919511ee4c849fb84751df211ec48786830b5e16c4c3d8e692a865f2c3b3979b231e0594a7494faa7ef03d4477890d27ee5d4495483931cf6240ab7cd81b11e5393e9c88e4f1f154fde9fb9194a77b6174478560bab163d4a9d4d3a930ba23c29d4d3a9276e582caef864d277a5be4486905d0762242c6eb8f6b11ee060c1d99587309256cc790947d1baa23cc8c48f551f223c748158e4b1e726244c68931911de44d439e97669baf23dc8e788f2a7534edc9de960b2b0e2434aef864d2df20ecc754905d12164ea4333942716822e4cb558aa31bae45f4a75818d076224146c78d7b24164f4448795191aba3f0c68d8bd5181641cc0c18bab2b3654b4a728f5f1746431c86c937703523f4c86892d9308a240463093c911de5ea43a292b911e6))))) (q (q (q (ReplayFast.packedGroup 6 0x93cc0c89012cea23b447983752d5623bc92194d922664edc07a8f612c6e3f6447b95432a56542c81052a1adaa23ec9ba890b2aba403c1279819120259d447688f306ea23bca6c90712d564edc950927301ea58dc7ec98f711ed3f664859133276e5a840f090212c5149ce47983752d5623bc92196d511f6496c83893b729c243b4b1b921f11ee5a8411681e124e63f62950c8f326325c3ac0cd4d92daa23ecaae925b29de4dd4485907122665aac9db9819254223bc81392431e0a424c47b88f312065a84116901f200a23e43b8876521ea3e9c93985bf267e5f048e795e92679473e87697c69e0b5aacb6a88fb26ea242cc0c88ef24864a844798f052f82473cb2197daa9b35574b6a88fb04b2403aaaed4ef2daa23ec9ba890b20e244ccb5593b72aba4d749ad98dd29b211ec4828e4d203e559489f87710eea224c48180592f164a843788fa10f5e3e9c47b88d1275e561483485c329ba4cf4876935ea9bb23cc47c80f50306537495e91fd07524052bc5c90311f64d6cc6e890b12025e2ca6596eb21da55e49fa88f2aaf323e4abc954331e15bae48194cb11de23cc1ba96eb1ec223e4b5595792d6a17e2bc5c8f911de538448196ab21da5e2c47692a31e7a5c22bc5d0ed12025e2c485555dadaa23ec9ba890b040e23ca882d6d511f64dd448584791f1e60a448254efadaa23ec9ba890b121e11e47c798291209403eb6a907122664dd4485900f29de44143b88e4ca01f5b5447d820711e553beb6a88fb20e244cc9db935129de4d74c6e890f26ea242c8828e4d203e55944778775201e224c985890311f223dc10891bf2aba4cec87691e0aabb5b54899907126a24dd4485910511de5aac726955d215a5984c6e91b703764fb489a5071a2665b5447d96ab276e41cc41f884d1096242c838895d08f211ec487956511e605f4bb491ab24aa240c02c8fcf11ee51b49ae900f2aba496c7c6822d243254e447c96ed216640f478f902b10c255eca6695451e6605a4707838b2afe4d5aa36cfcf11ee5b5447d96ab107e242c8388479226611ecbb491ab11e605f44ae884b20e651b4a0387ab0f4a569cb3f9090a8db41c489996d511f65aac41f890b08f2243c23d93b72aca2134477987114f609644798fcf11ee525c5d697692dc22a9492a8c95120605f458a8d7d1b1a529ca9e8d1b120a2574c6e884b181a4cb48bc991d28da50ecb2180f5309a3a1c8988c612aaa40f481595a32bb246d2a36d6ab2daa23ec8389133107e242c23d93b731ba23cc8bc976924aa240c02c817d12ba5f1a7e7d0712daa23ec479817d22665aac41f890b08f2243c23d93b72aca2574c6e884d11de48b68df983d26595da683896d511f623cc0be91332d5620fc4858479121e11ec9db956512ba637442688ef2ed246fc996983d91e61cacc1e922d1e3d5da6b6a88fb2d5620fc485907108f2243c44988f908f648ec47788a711e605f489993b72aca24144ae98dd109a41cc47b822d26ba518c48083752ed23f3c9dc814f28da622c07c963703b64d5cc3e82ab27cd3f3eb6a88fb20e65aac41f884d20e244cc4858479121e11ec9db95652476224c479817d12ba23e447b822d26ba229c477890528c62404a6e8b912cea318453d8bad29ca61c4425888f2d622c546be8d8d294e346c60680a9154a2d047e7576991ee242c4ae88f306ea5da447c822d02fa637488f91fd255a028c053814f1c520a1ca3654dd91f2060c88f80a325a13e36b5589051f1a23dc2db85b929b93e36b6a88fb24b65aac41f890b20e2241423c884b109a08b49858f8ca4335b5447d925b2d5620fc485907108f644cc9db822d2616486480791aaa9bb5aac425884d2daa23ec92d8ef12d2554e6a9c890eb00b60147f15071a0e65b5447d88ef20e261444795071920a41c4b55907311ee23bc9219681109a44cc9db903120165b649968eb50eca240ca6e9659065a243c812839308a5409691d840f23555a4eb49890e9f435aac9508edd11de46fc921932ca0e35aac41f890b20e644ccb6a88fb03fa41c41dd8fa11f1e58a482e9025120141c648796d511f65aac41f890b03fa212c8399133276e41c4b149355318a2404b019025120a240c82e88f30de24d6cb5093af28ba496c1168f332aea55fc1c59836a0e35aacb6a88fb107e242c83896a102fa23ca838d6ab107e242cb6a88fb20e2496c94588f2a0e323ccb55883f12162134487902b20aa40f483896d511f607f4b0e817d26b55876b5596d511f623bc92193b7045a49cc996545da8ba2412838d6d511f641cc477985111e5569e48789052202569a848c775120601643d287ab114e42b4a0396d52d5620fc48588fb03fa3e3c487884b20e644cc9db909126b62414ad392a131ba44044808f332b26565c7328f20ab2f0e44acb8281241a43b4838567fad56170c93c88eea1235aac42696d511f608b48485593ab26242aad3d3af236a41a4ad35091921e23e444996d511f65aac9db925b2166424412c88ef2486401cb3f932d280e1e94b0e9728a00f5aac47792430e56415c9965091921e23e444996d52d564edc9a8900f31ba486484888ef24f2401cb574f8f91f611e4778935aa8db23cc116890b03fa4624a36977101d206449ca83d91f1d51b647988ef280e0fc41ed988b28da4c6499f991d8a36647272ed5dd2bc144ce47789051002) (q (ReplayFast.packedGroup 6 0x4d4c47a548d91e6505cc68836b2c7d6376c2e8eb71d7243328d7c74111dd396e4bc9356adab5d24551585d91e25d26ba4985d11f55d26ba496d5121a241472d890b235e23cc0fd817d31ba523448796ab11de1d148bc9681071261347795681968223ccba48e5b121646bca4b8a7b2d0223bc3a296d5121a597c3d6876f1dba61c4a46890f28f61e347e8915516121ddc552890527d65aacc6e932d1d062a2c98198af163e2ce48678519175a3a1c9a0917922363bd4988985d181a363c6bd94a71a3654f480388ed2b16504c7c590db1de22c5487680f530ee3f7c86a992117222e845ce908325f6431420a92df3106635a7c5d7492daa24344828e5b12165a04a0996ab235e23cc0fd817d26325f547c594951c9e5ea40878fbd23d241ac8425681ae92396c48591af11e6617447d81fb11de1d14b5596d5121a240cb4092af00b20cb4c6e929ead0323cc0be985d11f54a7eb21917912023994c264e5bae925b54486847b30ba23eaba4d6d5121a5d2448589051cb64a7aba4d7492d0223ccb6a890d2d564d9c481832d07264274c2e88fb02fa5324c755367ae9223dc48286ed11de1d149b35749ae924174479948d121e5b5448696ab11de61749a2924311f607ec84488f92f6245e48c8909b120a0e24c268e38ae935d249a2d6d5121a0cb448190ad11de1d14b2f87acae9323ccb6a890d2d56617447d817d03f6422447c97b111de490c8bc9191213624141c78389309a5d228c8d6d5121a5aac8c8934529b15326479948d2d82243a94ec22d2b653bc647981fb02fa523448796d5121a534c77957f7a80e14ccbfb548d91e65234b6a890d08ee241472d890b2f6223bc77888f7253a53248c3839312061bb49b34ef1a91a05f4a468ef103f623ca778d6d5121a523423b8ef130ba4d6a94ed6d5121a103ca46847711e65a040fd8ef130ba3a92a46d85d11f564467278f8b1be247a2be2c7450f594226116985d26b53bce479817d1c713bd64858ef51de6210c8444e3991e6396c485911b2daa5aac71c81fb2f8a23dcb4091af20164894b379073108a421c81e840f32225aac47781fb11ee490cb6088452a0538e6b5588ef248623cc72d917926825f549c88f8b1f0223dc08791891f7a38e4480948d25394026a038741201155de4289576a7d74fac75794c29cb723cc477847b1cb66144af288f702fa475aaf2d6ab2bca16d447c88f330ba606423d8ea502fa41c48fb8902abcb23bc72d8741120211ec47998512d56490caf294573241396e479817d1cb53c66815885726a94e7e81e87a70d524e7a72dce5b2d026174c0c847b26b641c48fb89029cb7396cb5588ef24864d0478c910511e65e7cc2e981908f658549ad81e3316e439ab0ac17d11e55796479817d23ad396e47988f71cb605f48eb4e5b91ee5aac477924326823c6488288f32f3e11ecb6a98b72236426c8438e5b02fa5792882c8f32d5623bc921981908f65b5482e907112064414b0a9851070e4d0478c8f8f11ee390cc1583751f0d3e3e23d905d220a23cc4779851303261747c7890f2f3e4ac481597d710ae4d54bef99290f5d4ac623d88f311de4414c2896ab2016417483889032daa43c480c924326823c649969615071a0e1c196981930ba3e3c487935b24b65e7c82a91d1207a209c412907f25623b14761973126c623e4a0c93872c324252882d05d20e2240cc0c985d08f64d6c8eb91f72d014ac6b5588ef24864d0478c90ed1c9e4ac28ebd0711206617423d981926b623ccb5588ef248608b447c94d921da475a838d85d08f660649ad88f32d5623bc921907111ee08b447c91050742536487692bd2562501cbd88741120258dc0f09670a56343b4b5588ef24864d0478c975b1f164ac44765105a0e223dc376981911e65aac477924308f65b5488298512682446c78c90871cb6390cc15906906ea5192838c6ed303261747c7890f11e623bc23d907130a24d9abcfd79f121e6064c2e8f8f02fa23caa0cc6070bfa16dca0c54b9a63223ca803c0511ed150b615582ad229d63ae8fb935aaf3f5e7c48188f331d623dcb40942d21da475aa16d6d508f65814bcf8903065a461c882942d2d5623bc921985d303264842dc90071d4963ae479847b2c0a5e7c48191052d5623bc921985d30325814b55805902fa3a9411688f929b243b40b2579fac0a44141d0942d2d5623bc921985d303211ec479817d1d4a41c447b822d11f253648768165016e0144bcf88ed31d65d6c1ba94b9120141c637696ab11de490c9b3872b2aba4fac9bacfaf0b726482882c47b11de5b5484d911b30a223caa16d85d285a23ca8fbd6d5065a0e4c8fb8213230d401e477840f121e4064803821304aa47dc48193eb8dda4faaa6cd6c913226482c0cc20711e553be119840f2241557637685250a324fae9f5907ea01f081c47955cbab9644d2b6ad6d511f6403c0be88f2a01f5aacb6a88fb201e23bc921955d049e53bcc0c890129b2496c8829375121641c489993b72cea23b49508fd92ede23dcb50822d203e401447c90ad0ee21dd483c92792d5e40f44818861234e1ebc02c8905072620148a8882325460a1499e936324515dbe7ec96d511f64dd4485955d201e093cc0c89012cea23b447983752d5623bc921925b220a41c49db937d2ede5c3cbba86071e5e40ca7ecd6d511f64dd4485955d201e) (ReplayFast.packedGroup 6 0x40ac46c9924a21f45f44a6910f223247acaa996daa86f617448088451086490c47688f32c4a43b49c994371f7a3d140a4859911f24fe4ae594ad2a0e399c99655b3ae92617492190471216193482e94cf21da5c7ca8688ed235e23ccb1294670726240c1c4838f2762427c9cd95b30c4e41a4a4754cfb0ba411c48589050c9a417492196c911e64484a67933b21ca50a4ac389012e263c9487894c112055c4e8d7960f11e5533ec2e8905208e242c890864d235e4ec447992432d924174a6789032e2650ec90695872982529484d913911ed5306c2e974911e6490c85690f729825f1cb1288ecae276174a678903208e242c4829713281e20bc43e971aa93346bcb079086a81f5d24c2e92430c9a441cb8991af2762189c47c8e8b120a411c48591212d9256cc8569061210e58b4a0755b3ae926174921864d220e46bc9d8862711f245f4c1095b31d1e23cc823890b20ba5c7ca608f652e42591c4768e512c0a0e3cb12814922324e4c7de89010e964cbc91754cfb0ba5d24823890b108a2414b8991210c9a46bc9d8917d11e616bc92196c920ba0e4ca6796a521e2485c87b94992846509c9cd950502ca1d14932943b2c7e4e34a808f3d27f9533eb899047121624144178393242e5f12890d85d107e5b42b89d85d0c9a46bc84f504791e66174326905d248646bc9d890472ec607fc4a888f7284e199cb89890f11f24484c8b943b26fa533c1c797390712523e88c9392ae734c648bc8ecf280e22047b293592e7205baa67d85d02ca43dc2295121b0ba5d2447c8667121e509c8be92430c9a60842fe91212b664cb4a39913512024c64b6b939322320e3c1d094cf291e591c85c8902adaf501c9219065292658fc44096d6a08f61748be92430c9a411c32c8ddf305650ec07480f930425782c15d85d0cb223dcb4892430c9a60ac9a0992d322e0e847c9592da80e10249528375325960aebad9319305623b26efd85d0cbe243cb48917d0c9a508c6ef8e6125d65d241c4924320ca524ca1d8ea92e4a189c83a90df215a4e6a823d85d22fa490c32688f9208e38bc7198389284648e480b5047b0ba45f4921864d208e50ec07480f901ee6084abf88ed2bc263442fe9774a08f617447c92430c9a411c88c838f06e20594c688f6526323b3c8bc5047a91a4e5498c917931923d947674f93b0ba5d248be864d0cb2197cb488f930c4e23dc8c4904722920e247724ea9a87604bc7c958d1b0ba45f4479864d31a24e44a1d80f9304256cc88c505da0ba3aa484f51afa35e50c43a288eea35f6174a188ef5235e3aeca0388f31d52577c485900f08f654a492c88ed20ca54349fa8ece9d77490c47751af920246bca1856efadde6172b46d85d11e603d47b2950d11da00dcbe34ecfae9244d4767968d1d764d2277ac8f311ea50c4a038ef5121611ec7739259235e2402999d74926655a2e47a9195269a587c990820d27113bd677a9430aba36174ba4931911de46bc39e873112025ed4ae85549b0ba23cc47a80f51ed613f427897b52a923e74476968b1c9e644480b88f89deb1d144775431ae92617448288f31d52577c47794311dea439488693911f9641a447b912d2a4e5d649a0932d120253bc2928f112d194436c2e88ef2632465c9a089012a4e44327e5d74930ba24144778ef52da2577c47990e528623aa485e8e4f2722043c83491e9225a11eca93957f268253bc9a490ad20d6461a77ad74930ba3bd423d88f311de50c4839926326824c649968ea92bbe3f2cba888f70a4a5f247b294ef2e4203e4b2197371206240447c839306ea58a40b492d731a15d46c2e97491dea11ec47988ef286241cc931934126323aa4aef9751217a393ca77810f23d24592ba8d85d2e923f2c754943120e623cc477926326824c6477a847b2ea223d4b21984d12020e2474f934d109a54527e5d85d1d5250c483988f311de498c9a093191dea11ecba888f5265a2414aef88431f9640ec47b4fcbb0ba5d24754943120e623cc477926326824c6477a847b2ea223d499695df1f9661341c492809f976174ba488ef20e6498c4828ea92bbe53bc89c9164aea323cc07a975127213bd6c2e974911e623bca18907324c64d0498c932d120a3aa4aef8ef501ea3f2ca778f179e2e4e3277ad85d120a242c47988ef286241cc931934126324cb475495df11ea3bd4422903b11ee43ccc1085d32d0a3b6c9c690690fba632c79f8f232d864a7447c5685b0ba5d2447988ef20e6498c9a09319265a577cbe48f6529de590cb90984d1202240c73295dd2d0a23e2a77cf6511e64c64be350f3ae9223d4482890b265a4d04a1888f31d52577c906943b2faa44e49c694671db65a3281dd85d2e9223d4422883f11de41cc93188f31e9a5f2481d8f6528765f1aa18d74930ba23bc48288f31d52577c134900f303607ecc14890b11ea23dc9218ef520163d34996955920e62114be4903b241a519c1c9890320c2441c8209430a0776174ba485b50bfa181c47c903b21e653bc48194fd220d556647788f52486609ca0a50c1ae9243040b28f6b2ab14aeeba4934928ce4ceaa2dd45f28b623d4a2f92bb29f1586e22997532c35577eaef96aaa79f617423d8475121e199c9e793b12d575aac47c5169b0ba4e4498c97852a522404b12934122d2501c72d5675a632081cb3a88ef315a4d02b55d85d0c9a))) (q (ReplayFast.packedGroup 6 0x22b4b47960511e620fc4858ebf24860dd41b589010e5e38f4a78509fa13e5c2c4869323107e242c83994071fbe23dc90e88f306ea1d044804fdfb0ba3f7c84f970b121a4c8c41f890b280e1934333890f0e82240471b979711e65b5cbb1974930ba4c8c75f92432e16243489097231206193482e872b2d9e60b4a8981652c0a5b8477790cd091648c271bc37511e53f7e479985d2e925c2c486932310963cfcb58924322425c8c48195551fbe38dc717909f107e35f44858ebf192a501c6c68dcd2d222f549e591e50cce243c905951907764f445d58905162a59dc9838b91241e2cdc5d190c721b235747e18f412f2e0dd43a089009e835b54c2e8bd51ec641dc7a09829181629ec9bb8b412ae6433cc3b8b9f1736431497e90d725ee620cc3695af18b24d8496d92d31e8e4044c5793030e56388a9e5d85d2e162434991883f1216501c84f907311ee48741ba8905323e2402795d6d5192a240caaa95af19163cac9e58fdf27fe38245848b1d166661dc5cd92fd25ee61b49b09874a13f427c3a08900b0eb61d47ee94432c1662ba84fd74930ba427cb02917d2e162434991883f12163afc92191212e46240c326905d0e565b3cc1687792dc24994a7e976b1dde447cc1088f32cee0dd4a1d920d3162122cadd509fb0ba45f4b85890d264620fc48588f32cee2414774d74930ba5c2c4869323107e242c75f924322425c8c481864d20ba1cacb67982d0ef23d9493294fd11f2519c0b2920d01d203e4c108e8b223e3c7cbb58ee90f6220b484f95d504d23972991d85d2e162434b688904a9e35d2447c9667114e53c2890d85d2242242c32692432e16243447693230d2e46949d8905d120a394488e88f302be081cb3a97c6a2435c2c486912112094c8e991874112014c16ba4937d2676519c98251a5ae9261747b2805523494c8ec2e88ed0e8a242c326905d264623e432c88f711e607fca9453238e8a242c991837511e54c8ec2e872b2e16243448296d11d7e490cc168e230ef24c8c4768d5d29ca212c83987451afa242ca038d8d0c9a41748a2979726b24874c14902b11ee302c84f91e50cce198c5a085b12ec623cc58a920b01ee00dc7bd93d1282e29ec981985d2daa2e445d588f71c464ffc704926517aa346c3d88ee9251a433474b85fb20921684a4e9597323647647e15145b0ba1cacb85890d120a5b4475f9243305a53f493288ed0c9a45143bc874120e61d14485917d280e4174c768e31020e0a2c83e90b71b72240cb0297792ed63bbc88f8f1f1bc23a2447995292cee00dc0ff9109211e4e647d48e0103424f6c9f18fa31b924b12c76d85d0e565c2c48689052da23afc3a08c6111da3574a7287451afa242ca03864d20ba63b41349528b1db6174b6a8e2327fe3824921970b121a60b49328bd50ef25b4442588ed1b1a193482e8c0b168223cc58a95292cee3d7c0ff8f7b1faa2e447e98ba314f623dc5d58b3720ee431c8f286671bea433c96c90d92ae64c0c487920b173e4ddcc3b98af31da4f4486293c91736404468d87b11f86435c97e8ee931064bdc78f95af30da3a2497f93611e8e3f1464693baae176174b8594070c9a46bc47993b122fa411c82e92430e8a1d04485890108ea25e49e78375121e23dc9fd81ff23fe54a4b89935711da578c91c96472eb63b3ab85d85d120a19348d7909f0b6216bc9d8904720ba490cb85890b08ea4f3c48788f71cf642049fd866d205a240c87d88ed31161eb482687732869622e47997df0de2622c480504db0ba5d243d790ff0f224134489570bb0ba5d24326905d120a411c8d793b122425c2c47987e71202465c84f882f2f8a1dcc85687af1d2a39ec4818edd210216c42d7924321f623b4a1a8ed3209a244c3c8890f08ea639cc8b90651c553b4ec2e8edd0f5e3c7c87f8ed3121e25f423a908520cd5c2ec2e8905224219348d788f3276245f4823905d24864204b85890f12fa11d48969073108a5d24c2e98e7215a43dc9cd950502ca4994a7e943b3042447ab85d74930ba241473d8903235e4204326909f0b6216bc9d8904720ba490cb8593fb0cda40b447b90fb11da5c7c1fa988b120263ec37884ad21fe15048268f112299622ec2e88f322fa19348cb9713311652547199238ae3f6174ba4902d248644b49c6962d108a236c78f87af209a1b9c4899435895250d42a05047a08e242c482971f235e448447994cf12060e4c84e91872852583c48054cfae9261743268905235e23cc9d8917d208e242c890971f299e417492191071d1e589486195872e56262ca3395b32c0a645c9be9499108a24043f3874b245e51cc9c6966b265d5caec2e9749120a411c485864d235e23ccb1293b122425c7ca6790ed20ba490c9a4876b0efe5cac79294a5293223dc480949b28523c5ca394f259c56645ab95d85d2e92490c326874b0e622404982991729315896c2e92430c9a4c64b12917911da132c76750c3b0ba5d243268905235e4ec484f904712164484b8f94cf21da417492197c72722393c7b29069218650a4896972b12024c14b8999171e49430e839909d2fe652941c790c311ed5c7eba4985d0c9a4174a6790ed215a5c7ca8688ed24864e6c87b9047121624148d79467213e4ec40b79605071e0e241c984350b6245f447989032c4a5304ac395b326fa210c8879393286e41a43a5922f271a) (q (ReplayFast.packedGroup 6 0x6174731841502d223e432390f6b0136024c2e5169a2d211ec477985130ba45a423d928f301342b43bc877730114a3eba4985d040e45a4477969506d646bc23d8ea502fa4a3c48799070472241447c88f72c964d04b9b950d2632518c3d688ed028a395c9334e339caa4e52947d85d040e45a4477969508f605f43d6965f120a240c378839312024a3c71988f522de03d4ba3964d2a1a3d946ec88ed2c3649a471095889c67081c8b488ef2d2a0dac7198e2d02fa4eac47b918929664d029d5d85d0f5a0dac23d9697120a1bc4480902d2cbe240c103916911de5a54719817d22f240c49d593552e8a52341429098a757081c8b488ef2d2a05f49d55169b0ba0dac10391af08f63a940be9073074a23d48b488ed0a1a585c47c9907045a38d448788f7226a395472b890511de6284b00917920162404776938720fe4facb4b89032e32567c84b58a1b14223ba89ad85d02fa46bc8b488ed074a23d4286961711f238d4103847b1d4a08b447b9907121e0dac92d88ef296644d49a098f70a4214749ca9347098a132439b89052b1e4c24adc5347ae9243b44878207235e11ec752925b268e476c75e8df0ac2f61741d288f522d223b4839820702fa191c872985d074a23d4323850d1c6638b4b0b918911ee16d4c8b561786d64e52b4dd69b30b945a61d288f501ee0dac0be820722d239549ca516982fa081c8b457bb9eca05ba71ac207235e11ec75290ad1c6a240c1c997bb11ea0e9407a961723295eeec2e847b040e46bc752822d24b605f4bdd8f190ee65fda78cc76730b95fdec8397f7121d5eeebdd985c9c6b1ddcc2e57f791ee23bc8df836b1c6638b4818913526325fdc8f5948c9e6f081c23d817d1e6e38d478c8393071e0e244818ee702de4054c6484091caa4e52773d4071dcd3c6679b8e3502fa059271ad85d08f638d4a6f8f19302a587c9db90e49e335d24c2e80f711da03a407c8207235e11ec752822d11ee05f4c83890f24b60e24bee957f268e3c646f89775271e47aca464f37ae92617471a847b02fa23e4323964b273618cc79b9087302a474a843d74930ba46bc47c8f371c6a191ca6f9667040e11ec7528393120623bc843985d2cbe5b8a843d85d2032421cb37930b303a23da79bd85d11f238d432394df08f605f479b890311de11ecc2896f89e6f6174ba4964b01ea543447696671e6e40641c997532d725ee475090f5120138d623d88f5074a5edcba38f651c695d1eba4964b26925e6e9a988f89c6b5d2447a80f5040e0e948ca847b2f6e537c80c91af1d4a05f4c93816502de38d41b5820911f223bcbcd96672e8e1cc4b3e574791ea0e940be80f5203205941c98903120a5b64ba354dfae92617480c847b02fa537c7578f35276e22a49a490e52a1a23b4b9a89032db2241279ac47b20323abc79a94df2e8f11ec87889032df35be4c2e4eafb0ba3abc75990ad0f024184ba34f35a0e6537c9868f352c7a23b42469340ac7b41cca6f817d040e5cd4481963d2a52240279ad74930ba41cca6f83a507423ac47578eb32032081c0be964b268e23bc9a08f3511da5cd448190a32f4e2402851c17d040e54a2b9ac3932cc93cd6c2e931911f24c3447a8f350d3e123cb9a8901270e0dd414298210f5a52ccb4b90971c32395c85154df8e6e23ba886d85d02fa159487297bc9be3617410390ed01ea23d407b88ed0a1a11ecc90904120aa3bbc8df88eeb2433c6430399209dcf597c3d6570ba1fe6172ac3d58711f55156a2a985ca0bb32543678c929f3b23d4c0d91951f3a4aac7b597d52681577ec2e95df20ba23ccb8588f51dce242cc0d8df1221a1d2c398873d1202537cae8968d121a5b4448254dfae926174a6f88f311ea03d4aef981b2722393cbe383731eca24148a494af2da253f447c890d202a610c77a960f3221537ec2e88f311ea03d4aef981b1ed613f4bda94df2f8e240caa4986ea21b37c4aef905d11e65c2c47a80f51dce606c8969069272244344824df1ae92577c82e88f32e1623d407a8ee71216606c7ad8df126824cb498c97d52f8e4de49c64df1ae9223cc47a981b20e655f47ad80f52bbe1d2c39e89011be24ccc7b2968d2f8e243401b8def11d937c6ba4985d11e623d407a981b20e646543a589012c6e37c4439873d0e624c847ad95df226a4c649c88e4f2f8e0dcc7de8f6520d64d248a494af1dc653f447c90152fea59ec9dc94b524356446c88936e9dcf5c2c47a88f330363b9cb91890d2bbe03d477a90a920ba46549d8919b22fa243ca2d84752fe655fc9c8931925525342b91d74930ba1de49db905d2e1623d477388f3303603d4482991f2da22404a9483752c6e23b427e97232eb64444b74977f1206572ca03920711f24d5c72a95ceae176174b85890d22425b444825121ae925c2c486884d2242490ca8a5121ae926174b85890d0c9a417492191212e46240c991883f1d7e242c84f968f11e60dd41b5837112021cbca78901523c258fca1d92972bb95a3e479974930ba5a3c326970b121a4484991909f276220fc4858ebf20e6490cb918903280e41748c2979726ae097423c902b2cee2414c8f890f1dd21cacab2890107160e4481b95932c7e5e3ab47d85d0c9a5c2c48691212646427c34b93b1107e242c839940720ba22b4452968f11e64614bcb9357205645b2b47d74930ba490cb9189030c9a) (ReplayFast.packedGroup 6 0x4d5c78f94fd20563a0c88f90371f5e460ac63d7f511ee550c98c9390b07b577c4774e8fb0ba5d24a34890d0ef2593c9a48f652e6623e4482817d040e496c747983d2c0a59e40b480f901d2053cc638f3d2b5a50ecc10d8210b6e5782c1ed85d2e925b54c1e8b911ec63a3c92d9469121a1de4b27939b26925ccc47c94e517aa24146c6817d040e5984b70930f20e62134425923b1dde35f47368c0d26b623bc23c991f30e2243c4808c61111e234c1ba96b12da61ec4a03872b0dda41747bd8e231e3e53f448193ff2b16627c7048f5316822c248aa98af1ebe2cdc58f8ba3219e2ccc8688b9f30ee4b649718b9b21b24b949bb90d72792620c53d92cb24924bec97b986d1ef25b9e07c96e6b07b5d24c2e8e8f28d224343bc964f26923d94482817d040e3dc4b3096e1109a60f4736d5df11dd60f6ba4985d121a1de4b27939b1dde48ec92d935b11de11e448788d32da61caca7f983d11ed3a3eba4985d28d224343bc964f27363a3c92d93491cda3d94b9988f9120a05f410388f51ee25984b7096991dde5fd447b902326b623bc23c991f121e24048c7867511a60dd4b6987b1280e3afc73b8f7b1226555c4765023abbe23bab99d85d2e922414a34890d0ef2593cb9988f520464d249cd8f650c5e3dc48d55023ae926174811973311ea03d44829469121a1de4b27817d040e4d249cd8f111eca24047b883752cc23dd4b7099232d325fbc75f890f0c6611e4904935511ee40ac9a0919926325642811d85d2e925ccc47a890528d224343bc964f2046243c23c93491eca3dc4b4c88ef30a25452811d85d2e925ccc47a80f528d224343bc964f02fa081c4498f75204658148605733ae9261744829469121a1de4b279733109a5c9c48788931eea5d24c2e890f2736599c750854b2b855c9ea349733120a6174ba48479121a213441f90730ef2593c10397271d425154bef83bb2f2e23dca039030ae675d24c2e890528d224343bc964f2cc25ccc48192952e926174a34890d2c9e1de48d18f2b26f94c96245849326493caec2e97490ef218cc9cd5727b0ba5d24b27890d1d6a5c9ac87d85d2daa2f4c47c95a527fe38248aa8b09163a2ce4c878b9f218a435cc4198691746431c86c9377121e3cacbf84e33a4be55fc7908e3326a951a610388ef28d24d4c4825469ad2a490c1d288f4a6a761749a987772e926174a3483a5074241cc8d7937526a65cdc4779169040e11ec752817d26923d94b778389318e23e4a58981d11ee08e483f890ea8d361749a9946911dd4d4e9ba820708f605f4481839326a623d41d2980911ea03d41d290c0a6a76174ba4890326ea5cdc4779169235e081c23d8ea526a65a949488f372d8a23dc11c822d121e23e4a58907ead8b6174ba4817d07264a449cd96c51cc6213495d8f712009398e8d78ea502fa398cb9a88ecad8b23bcc2896c520615a9623d9808a6a75d24c2e890307264dd4b9b88ef22d2081c8d7847b1d4a496c0be9073074a4d4c85696a5316a1d9c3b991592e6a23b4a86975b2ce64522766cecd1d9657f499f4ecd9d963b3482a56a58ef261729a9c3a520e6240c1c9937502fa4aea9bad85d2e6e23bc8b491af040e11ec752817d276e4dd4481839326a623d432388f92e6a641c11688ed121e23dcb529073074256dc76490ed2f5e4e1c85685b920fd5a96c048e62a6a75d241c993b7074a03d49a996a511f242b4a91964aa6eb61748b491af040e11ec752817d0eee4dd447a83a501ea5cf4b2691e8a6eb61743bb973711de46bc103847b1d4a05f432388f9320e08b448788f720fe51a428c9374ae7b5d249db96ef269a592c47c84152c7e5cf2b26c8f52c9a5d1c6f997baae6f5d24c2e88ef22d211ec0be973711ea0e9407a8e932c9a5f9c9a988f9324e3d94c04964aafcf5f9cb2f8902afcf5cdc47a80f5074a081c23d817d07266024860573d9d9205b41d0973cae6f6174477924322d2081c8d7847b1d4a496c0be965f2fbe1bc448189012e6e191c47c9735320e08b4476890f11ee5f9c805902d2682400499690312eb652cc77694df0ee658fcc9087b31e7e40e49cf958cafcf5d244778207235e11ec752822d11ee05f4c83890f2cbe240c1c997df248645a492d940730a21eac39b872b2fce0e8481b90152d9a53ec0b45737acbe240c1c986f112021bccbef88ef248646bc103847b1d4a05f4b9b93f5045a23dcc8298510e5641cc1d29304b20b6174ba488ef121e490c10391af08f63a9492d817d205a4cb4c8290310a42537c3b993492736519c73699212bb54fd6ba497df0de22404b2f890307265cdc48788ef22d2081c8d7847b1d4a05f447c93f520e6485cc2894b1297a2134731973511d94fd647792430de2240447c93f52fbe081c0be931511ee524cbef88ef248611ec99d85f92d92608496892a92cbe240c1c986f112025844bef88ef248611ec0be820720024d040a28f61231223b4ba18ffd2d714fd6ba4985d2cbe240c1c988ef235e081c23d8ea502fa43b4a3393f5269245247dc90ad0ee61eacc5a9265267e406482b5315b0ba5d24872931527215cdec2e9749235e081c23d8ea502fa641c11c88f911ee4c54b9b9390ab6f617432395b6a2b3617480c88f521da03dcb1f88ed0816105448788f90c8e456495390fe9cc76174ba490f12d4a0e4c2868e632c7e4f14a8697409cc7)))) (q (q (ReplayFast.packedGroup 6 0x8b49ad4ea388f611dc4858d7b120a529c6c7883f1d453da641f95e6b17362bc482566191f23ac475a8e7d2ccd480623b890f2b1f3ad475c90611d621bb4ac75847b08e4802be8c47b12155db61d2890aae171bc4b8553c997265d3c5c8579b9cfa5e6a777ceef230540fe47d8e8f02fa40fc48552dba5b64f24bb68c56abcf579c47d95df11dd579e47795e72c4e2434b3c97d12cc262e4ba48f651ed25384a0a8f011d363c247914f69920a3dc447958b9921a59e4af3890b0e8a589cb67935d31724ae2af3ce8f11e561c6c3888eeaa97552caf350a1acf24d248508f692d8d5b762da974f2db93f067e088f49fc75b5480852479ec6491c7f18b9f25c64b84c3b8b9b25ca607ab99d5df11dd4806486880124014f4eb6a93d29dc316fc77e5811abbe23ba91dd5df11dd406680c923b1219486e92188f911ee16d490d51bfa1e2240a90dc8f911ee486c8df852530223b84b3358af88f65c74485574fae9e23cc74788ef315e240c482971d12155d3e47d95df11dd5c769df971cb15f17acc57890d107e242cba7973311e55d3eba788fab15f62bcaef88eeb15f62bcc0d88f2b15f23ecc57931d1d4a23ca98ec8fb0bc617ac98e939b072645247b2952101ea23ca9cdd0730bd6241423b890f08f6242c422883f2736547481688ef265a3a0c8208f1f21fe21547be962ca9ff11ec485847730ba243aa8ec47b12161d14477539b872640644699083215a1ecc3a288eea63b23ec23d890b107e211423b890f315e0e4c2f185eb0bae41cc98e9019210642b49cd8eef2a3a3adc74194ff28d54c7647d83930bc617ac98e91491eca548407a88f2aa4305940be88f2a63b23ec98e88fb2a4203d4479552187265734476847708f6242c422952111f25d542f185eb0bd20594a8692911dc654bc7449157120223cc99c91b2b15f0e4c2f185eb20e6496cc57921708ee11ec12b890b02ca4784422883f1eca43dc8a490832032084ca9088f8a42f62bc1c985e30bd6485c948816502fa23cac57c0f511e55d562eb88452ea954be23b847b12162114a974fdb83ea3f6a73fceb71cfd6176c2e88eea47b606c0fd88f511de23dc921884530bb1d148169030abaf575cc2e5749ae9248f2b24d64930b94e6eba4939aac035804c2e550daa1a6172beed7dd30b9551eaa3985caf6b5ed4c2e4defae9237baa9bd7492a6d5456ba49514a8a35d24a285661acc261728b8d74922e15c0eba497029d1b3a34c2e4efdae923bf2711ce2330b95b56b6a98ae9f9b5b547e64e09adaa3822c8fd91f30b96076c0e985cb0236044c2e57e1afc26172bc2d78530b943de87b985ca6935d249a4574fae9e6172b4fd69f30b9434eba490d2adbf5b7cc2e5667ae92599ab25d7492c955696ad2985caa235d24a8854ffa9fe6172a92d7492a495486a90985ca4034804c2e50e5a1ca6172931d26330b94996932985ca5234a44c2e50ffa1fe6172883d749220d4286ba490a0a16342c4c2e522d8efe61728c1d74927354186830985ca05b40b4c2e55658ee661727dcc76730b94efe3bb985cb1931db4c2e56798ef26172b67c50130b939f6323985c9eeb3dd4c2e535d89e26172bc0c4fd30b9593e286985c9ed3154cc2e533b8a966172b02c98d30b94526ba49148ad8f617428084f11cfe5b1ab29d85d01ee03d4b2988ec9d1f6174a3497331d1e41ccb309605267623b47b4974928d25ccc99d88ed20e6593cbc08904a677617427e88ee9d1f5ccc103969511dd5cce0be82072e6623e4747933b11ee08b49ae95df11dd4cee747817d040e4cec9ae95df11dd4ceec2e933b2e6623e44829469121a05f41038e7d2d9e09747b297bb02de59e4c6482092cc24efc83991949cfb5d24c2e973311f208cc487933b1d1e2414a34890d2c9e05f41038e7d11de3ee47b296792cc255948c18209232a213491651839eca05ba99dd7491d1e5ccc47c890528d2593c486817d040e43b407b80f511da23d499d884d1096460c786925b04665d24b27890d31ba571cb494f0da6ba3c3423c98dd2b8e243c3339692a3075d2407a88f501d203e48768e8f2e6623e4a34890d2c9e05f410388f7045a4d74b6791832f76578299dc0f521da4cea747d74930ba5ccc47c890528d224343bc964f02fa4d249cd8e8f2f7660f474596e101f203d4074963f11ea55fcb309605221955fec2e957f0ef2081c839883f109a212c83a890f297a501cbcb977104b223dcc109692a0eb11e41db9074adc35d24c2e9469121a1de4b27939b307a3a2c0be93491eca241410396792cc25b848398eef1f925e4c4268f1f11de61743bc95df26b611e473f890eaf275e4c47a4fc9ae926174a34890d120a593c3bc93491eca5ccc47c817d2cf25984839939b307a3a2cbdd820704b208cc477890f323e61447e490ff120252f448197df109a4e5c9038e32b07b5d24c2e817d28d224343bc973311f2593c9a497bb1d1e3d944828207307a0964119822d121e50ecb3c96612dc241cc477991f30a22404b6c96d306ea240c4669207233247ac9ca57bbb0ba3d940a797bb2e425774481583db07a5d24c2e817d040e5ccc47c935b08f2243ca34890d0ef2593c9a48f65120a50ecb3c96612ed6559483988ef323e24041ba98c7261e2134ba4985d28d22434482991f12020dd474787792c9e4e6cb9988f902fa081ca8a94070e56) (q (ReplayFast.packedGroup 6 0x3da4bfa523b90ae48ea91ec8f32afb23d4c0d957ca71b1d1491dd23b2719419e91d9066a7930f0c4855113a64a11e448551e3a3c64c92704c37512154b6699281fd12153f061d1890aa2f30e8448557d1afa24c929cfc9651215593eb27939ea15f606c85750a1a76e4282804c74520115e16bc29178adbb5b747e051a5a76e4692b00d60111dd5d269db9748a8a3514448652e19dae4b8496c50779dae41dc96c4fc79f8e38229ffd3ff1c113a9e76b8ea6b10b3b5cc424eb19d62444a949cbad03ca2eaa7b4d23b1ed1626e91d8f689fef58a47fb989a9cff39fcac34ea3a47635ea747d3251ed23a3c4794f69a64a3b5c4858f6911e62c548d7817d120a3a8c23b8d1b121e54f494993c9108a48f47b196393066568447c8bd529ca5a7cba6938d11ee2eb442a949720ee388c98392d927fe483c59b8e092f662e8c5848903218e2c7486c980526ee2e7c96d90c521ae620cad78eb91e3e2d04b9a98db2b1661b47a98c551fc6623ab4fd69f11e5568699298332c7223cc4858f69235e11dc4879293247a05f473e95a112060e4cb9a816511da3d9486988551e164e32b4fd7d52d3d568699298b911dd60ce992890b1ed246bcc198903317223bac19d3251dae60cc4859293108623cc07c95a101ee23b4b298f69235e58e498893c908ee243c91e88452a7a346c751890502fa2c544778a7b2d3e6174c57992f263212b447b8bad192a61c4a698c61292e3f1c79f9555260e3824791920f166e2c24ab38ba3163a3d5cb6a8b41248d60ce9928ed712164a4c42188f301f2568407b88ed2ca63da48d7963927923d8c23b890f2e9e2114a9e8d1b1d46241458a89010fce60ccba6938d1682388c47b8bad1ebe4ffc75c94971746382478f93071612431cac58b37163a4b847a990cf16664b64b6a8b9f30ee43145cd92dd31b24bf49bb988325ea4b6cad7986d18aa623c8088e7d31c65442971c8f301f2568458a8fd5166e433c5cf88f901d23f349718b1d16664b92b1cc90b0e8a23ba971ced71faa56849078ba31ec62cdc8678b9f25c64b8496c8bd521b24ddc96d8fcd163a3b5cad08b3330ee2e6c630890117aa435cc41963930da4bdcc6d92fb175a49246fa93d2a5274c94949984511f239f448588f31ed246bc23b890f2d8205f4872912d1e175f54b4f529392161d144775845a64a242cc2292931e1623bac22d8452f5223bac22d325121623cc7b491af08ee243cb608905308a240483492250e8a23ba912d325121646bc23b890f11e605f48339225200240b442a88f72722632c85890ed21ca053c20a93871cfa5cfa7fbd325121611e41dd8ff69daf577c606532591f6577eaef88eeb1b723e45ea94e531b5638e48087e70de21cfc47a98e3264a3b5c770924ea5cb2c5447990c525ca2eac5cd94972daa62627c0ce7d24ca441a8d7c8f3235e3e0475288f303f651a447b4f8191e648ec7c0981b03f6093c47a88f711de490c7a688f90466243c922985c9e9b07ec47b88ef303623d49218f4d0e8a402cb2496df108a3bf27d8c90f1d721e2444f8fb111ed3e067c088f302fa48ec4778745255623e4119962b2f86243a955c8ef0e8a3e0491d92ab11ea490c73e938d265a5ea476d9073108a6024b3352ab9f0223cc07a88ef0e8a05f491d912d25563d6cc048eac9f0323cc0be890520d21f9c48088ef0e8a3e04a1d88f501ea5f549c897b5268150ee47c8745120a1f9c48087e320d2496c479817d2486400473e970f272250ec43888450b7e16f49ce921a9f0323bc3a289050fc641a4479817d24b648ec119962b2526243c47b8f8101ea594c9a088f51e9a52cc9228e78ac5707eca704eadae8e3ab49a04f8191de3e04b1597d520e65f849a05113a2265c2a7d6cfad27ae5c5a746ceb71d1937ceab2930ca32b23d407791951be6059a9c3d3872f3617e291dd23b11f63a3c4795793af2623e4b0f968b2c0b58149d3539da4b608e4487903d22024e728a7d24326913b0e481954b1d864a448a75669921e3c7c81e9668a8d305f4a3491af303623d447792430e8a45e493d95032c925b0495c97a923165564c1388f9121e4a4c83493b7270e11dc90a90ed1ffe596c97593931bce38146fe8e53311247a47909187269a05940b68e45215a36fc6e987ad2f9e2444b4b8dbd212d540e93d88ef0e8a606c47a924320e620fc422923d2a06243cb2f8477237d49ee4778745303623d4921927b108a48f4818890f081e3ee4b30527bac925b0493d57b3a77e5ecac8ed91d095a4cfa75cceb9302223ec74788f29d733ae447d95df11dd3ae675c890aab0f39f492196669d733ae4479958708ee243cc9788eeab0f561c75c906112065cd4476964f02fa07ec7dc94e12cc13ae675c88fb2bbe23ba75cceb912163a3c4794eb99ed2561a758ceb11d723ee48554f699ed22432ac3c8f52b0e5ccac97c74520593ec648786711f61561e0fa81f92b0d5cceb99992f11f623bca0a847b08ee242c48787452059505647794151d623ad448696272bce632483991812fc2599c47c592fabbe23baa0ac8f501ea23cab99c8f52e6623eca0a992f02fa23caa0ac90f282a242c816874511dd505691d88fb1d1e23ca830c90520c25054900958f308e07f4477971d1215611e4878239235e3a944795061ac4e3ad475c90611d62611c482541591f6577c47754e1a35e) (ReplayFast.packedGroup 6 0x5d1c7b28f6f11e55f46b3288ed120a5f44a3191e3203239f4b3c95a51f0242b484195651f621d14bc08fdb29fe23dca2f93411ec223cc7de8fb901ea41aa80cd6792b4a3e048569083203255948698f651ede23ca869d1e328c63ec4487874511da434c75b885521fe59a4411938cafa346bc8f15665a3c646bc7c098b91206599447951e391e6478cbe895a51f02498c7dc980926b6592c7b2946702ca05a47b780f901d2054c47a96a71cfa5b7447b55a5ab4a607447b8e8f121e3ae4bb688f51cfa490c8bc97d1120a41cc47996492c723e047dc935b30b260547469525120245acb85552591e63ee447a8e7d2c925494318933d21da05b40a9978eaa4b23cc7dc95252292441c8568f6502ca3994b1f94d3285a5162ad2d5a527fe2c547ea907311e659245a08fb9235e61a4c254e8f9d1e4b64be88ea511e54d6ebe8935b24b63e0498f96051d1e577c47b981d233a39f42da96dd2712519cbdb964aa33b5f449ad96051d1e23dcc0e931f1f0223d48ce88ed254a501c9a0960111e641bc7b052a591ea5f449ad8e8f11ee60747c092a508ca114c9a690ad276e430407a88f2ac0b3e04be8931f2c0a23d47af98092c963d947b788f2ac0b39f47af8f812fa24c7c487981526b6496c4799639120a581474693a30b6a16f447b935112025a6cb855351afa24d6c92d8e7d1f024c7c487981511e658e4746890526a23794b148e091fee40ac83f8e1b207a474487680f72202207c411957711d93d7e7c097d1263e243cc0a8b2b16823d7c7e9935126b6379492d95a527fe48dcbb691792f2660745d188f511ee2eb473e8eb929c2561c8638bd327464b8475392db1d62240468d8905300e41fc71f9697120632544798b15292e38247ea8b09166e2c748678b33173e61dc8628b9b310a4bf497b986d2a7a4e44c6580e91ef2363c22290a11eca3992a9ec90f2a7a41cc7c09319007600cc76698f524ca529c6f98d8f088a3b0a758d7d126b6496c7c0931f121e6054bc98eb112095816b029388b02b5f44c0a9651230e5db485688f52c9639f4a3395c523056076839976d303941fe98f97d126b6496c7c0907f1d664cecbc998092c961eb48c18e7f1eca501c9db88f502ca05a48ca91ef269a041493a5793afa241ccbb6981d11ea23dc73e94e11d194c7e92192632eda23d28c3d0191126461a8ced35b24b6467498f8103042a4694bc9584b9fa641cc91b984b17462eb486392e120e6612c5d688f70876363ca9b92370e8a62e44819463121e64bc68d8d5d16823e044798b151ed258e4b32949711ea2f4c47683b101ea3a9cbde978125b65d1cab28ea323e263e4857991d1201386e47991e31c364e540f08dfb1caa3eb27c0cf8111e624148a798512f660e4c4814f81b1720e4c4814e3f8dda41fa8a7d14f0726240a8a7c8f32c7223e48399649229e38fc21b8389235e5db447a981d248639f47c088f723123ad447697dd277d3ad675a8eb711e63ee41c4922101ee24049ca90bd288e45ac8349319264e3b6499f514f8e6e453c1c98902a44323cc96c8e09244258da8a7d14f11f241ccb67922d261a592c36687aca29f58e447953bfa77e453a8d7d1af26493dbe7b79324b17362e499255dfabbe641aa70d4e1264953fea7f93249fb73f6c9924ea39d463b5cc875649ac924c92752d5df1d4954dea9b93249ef33a8c7bc5859b0b24c92c14d82926496146c289324b0db3b5cc3654a79d46529ac25d84b26495996b329324a4b7496c9925525aa4a4c927b0cf612649496692c9324a17b42f49925587846e4c92747c23926494d6eaef935aa8c711dc9925351abbe4d427dcc17d26493dc67b89324ac732414aef93252c72478cbe88fb928c65ecc481817d1d4a0e4c109816d01ea3a3c47a4fb9abbe4c9476b8ea311de1cdc3958fb92c725f44c28976d11ea561c5ea8fc12a8e4ffc91b8f6323c640248158d1b14f62d040be94e51d4a40fcb1599071ebe496c9498d8f11ee243c5d1907723ca63bca9e90c726062cdcc1c8ea71f9a457c86787892b1e4b6cc6d8b9f20aa3254c3690c51dd6529cc4294a8a8c7577c9928fb911de58e48f197d128c65a54a3493491eca5ecc48190f1072640fc7b788f4a8d358e4be89463276e43c4bd98902a8c74c947518fb92c72518c4808e0911de29ec8f197d120e648dc7e0976d11ea490ca3491e5303a3f1c996978520165c3c9db95d71b1e2d04119817d121e1eb4a5e955d0f665a5c6f98903192a552cb9a8e1911da3774b2792e327215c3e992970f11e951a699295df2c72478cbe888f7045a3a927dcd6392fa242b4b3c93bf12063ee41c991869f734c947dc88ef2c72478cbe89019082e51a4c28980720121e948398fc12eda3cc493588f51e3a575c9e4921f11ed51a6aef93251f725594b1c88ef23c65f44a34976d11ea490c81888f7045a3a92a34d6392fa26022a31c8ef323e518c8569565277e3ee44819469081e243c758935d264a577c47787412c72478cbe8903111ee08b47525469ac725f441c99186a8c7518c4775839a64a496cc1c507fa1fe41fc7dc9806ac734c94b1c81fb28d223dab1cd6391ed223d2b1cc8ef2bbe4c9407a96391fe205f4c83890f20e61d1483388f703063e72833c85720cd58e699295df02fa58e447b8f6911ea55f4c0d80f51ed6641c48788ef0e8a4d04bea923aac73))) (q (q (ReplayFast.packedGroup 3 0x241447988011ee2240caf388ad2521626ebc0989b20e6579a9dbc90d276e632477791aab1375e04486989b120a60a4bc08745121a579c9db88f32d2a45c2c4dd89b24b223cac4dd781121a626cc148904b137626c47a940724865e04a8a589ba80e626c9cf926326823d84a5c88ed02064e42c4dd89b11da5e04486810324c623cc7dc8037234a5f1ac4dd89b2f0224346f7923caa2b2434af3884d2a294e464798fb927215e06bc088f92c7223cabc0d781313623d2bc0d7812b4a498c8f1966512021d2c7c0934111e646bc2568fb9317223b4ae68902af03606c4795665acca3da447a5665acca23b4bc08f812fa2) (ReplayFast.packedGroup 2 0x4a44b1b96e702365a0ac8fd781121a647c4825703af0224344829703323e2402b81c8f72e06243c479981b2f02579c83996952e9e2434b3c97491ee24edc7ba88f91f7203d492f97bb2a863ef4b5d570391e6606cbc0989b2bce41ccb4a890d222620f4b81589baf022434482989b323e24027b8d451121a)) (q (ReplayFast.packedGroup 1 0x41ccba796952e06647c889890f2cf25fd47b88f7511f1647ec8f89012e0623ccc0d97812bce41ccb4a974f28a22434482971d2cf23ee407a91cd1206) (ReplayFast.packedGroup 0 0x1ed223d447788f330365e04486989b2bce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x10000000200000000010011010000000000010001000000001000200001000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x10000000200000000010011010000000000010001000000001000200001000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x10000000200000000010011010000000000010001000000001000200001000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [24, 45, 60, 96, 112, 160, 168, 172, 184, 225, 256] 0x10000000200000000010011010000000000010001000000001000200001000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 11 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 30 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 29 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 48 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 47 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 56 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 55) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 55 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 80 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 15) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 15 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 84 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 19 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j10.mp hpred)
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
    exact (j8.mp hpred)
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
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 112 ≠ false
    have hv : Q7.OrbitH7.ext p d 112 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 128 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 63) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 63 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j7.mp hpred)
