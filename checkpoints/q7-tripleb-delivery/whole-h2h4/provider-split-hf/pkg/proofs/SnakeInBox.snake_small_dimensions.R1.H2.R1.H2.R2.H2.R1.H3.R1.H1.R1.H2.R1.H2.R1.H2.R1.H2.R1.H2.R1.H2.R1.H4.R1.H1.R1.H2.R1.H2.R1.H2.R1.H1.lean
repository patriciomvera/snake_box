import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1e6354698c3)) (.fork (leaf 0xd219c32829) (leaf 0xf05d9256))) (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x1f63cc758bb)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x15e6b5294)))) (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x3d8770e81ce38863066)) (.fork (leaf 0x1021fc3b86f) (leaf 0x13a8c4))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xb5d64234)) (leaf 0x1822e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1fa3746d8d5)) (.fork (leaf 0x1e61ec3b873) (leaf 0x109e0c416))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0x7e0ec1b833)) (.fork (leaf 0x17e2bc5588f) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x15e1bc1780f) (leaf 0x1e23bc758e7)) (.fork (leaf 0x340580a012223846010) (leaf 0x13de744e6))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0xd5da4246)) (leaf 0x388390660c818a30842044))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0x3786c0d71a43184b056)) (.fork (leaf 0xfa1b43284d) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x2402803004003004)) (.fork (leaf 0x15e2b45582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1f63ac718ab)) (.fork (leaf 0x19a2744688b) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x2b03603c0600b215824018) (leaf 0xc658523e)) (leaf 0x17a2d45683d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1d639c718c3)) (.fork (leaf 0x101177) (leaf 0x11562326a))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x1ea3945a8a5)) (leaf 0x1e22c456831))) (.fork (.fork (.fork (leaf 0xee0dc19817) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14968b514))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xe2dbe24e)) (leaf 0x1a2334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(inc h 18 3 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(up h 125 [121, 117, 93] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(inc h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(inc h 1 5 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 110 [109, 106, 126] (by decide))⟩,⟨(up h 57 [59, 61, 121] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 87 [85, 95, 71] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [7, 55, 87] (by decide)),(up h 119 [120, 117, 115] (by decide))⟩,⟨(low h 72 [71, 70, 80, 88, 104, 8] (by decide)),(prev h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 10 6 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩,⟨(up h 54 [50, 62, 38] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(low h 44 [43, 48, 36, 60, 12, 108] (by decide)),(inc h 6 3 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 117, 97] (by decide))⟩,⟨(bitC h 58 0 0 (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 11, 59] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(inc h 14 4 (by decide))⟩,(up h 102 [101, 104, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1d61ec3786b) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x5)) (.fork (leaf 0x34c2d8570a814e28843026) (leaf 0x165ec4298)))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1d239464869)) (.fork (leaf 0x15224444809) (leaf 0x12be50278))) (.fork (.fork (leaf 0xea1642a815) (leaf 0x11d88a)) (leaf 0x1762cc5583b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0x1fe37c6d8d7)) (.fork (leaf 0xf21d439855) (leaf 0x10fe18268))) (.fork (.fork (leaf 0xda1742884d) (leaf 0x20238440861)) (leaf 0x1822c4578ad))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x1ea3cc71873)) (.fork (leaf 0x1aa2d44e895) (leaf 0x143856))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0xdcdb224a)) (leaf 0x1d232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x1ba36c6585b)) (.fork (leaf 0x1de1bc3384f) (leaf 0x103e00260))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0xbe13c0f80f)) (.fork (leaf 0x15a2944682d) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0x1e23b4758ad)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x1386694d0))) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0xcdd94242)) (leaf 0x2023045c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0x1ca31452865)) (.fork (leaf 0xfe1ec3983b) (leaf 0x11c63126e))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x1ea3cc6a8d3)) (leaf 0x16a2cc52895))) (.fork (.fork (.fork (leaf 0x7a0ec1982b) (leaf 0x1ee3cc6b877)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x1478de))) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x1298a2)) (leaf 0x3b06e0d019a3284604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 61, 117] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(forced h 1 0 (by decide))⟩,⟨(low h 83 [84, 81, 87, 91, 67, 19] (by decide)),(inc h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(up h 116 [114, 100, 52] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(up h 111 [109, 107, 127] (by decide))⟩,⟨(up h 58 [57, 60, 42] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 54] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(up h 121 [122, 113, 57] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 12 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(up h 109 [110, 101, 45] (by decide))⟩,⟨(up h 55 [51, 39, 119] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 86 [82, 70, 22] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(up h 118 [117, 120, 86] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(prev h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 8 4 (by decide))⟩,(up h 96 [92, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(up h 114 [98, 82, 50] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩,(up h 90 [89, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 21] (by decide)),(up h 123 [121, 107, 59] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1e635c69853)) (.fork (leaf 0xf21a432829) (leaf 0xf45e1258))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x161ebc576)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x1f23a4738c9)) (.fork (leaf 0x20220430841) (leaf 0x13b8c6))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xb9d6c236)) (leaf 0x1101b9)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x1fa3746a8cd)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0x10ce12422))) (.fork (.fork (leaf 0xd616c2784b) (leaf 0xde19c27847)) (.fork (leaf 0x1de2bc4782f) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x1161ef)) (.fork (leaf 0x1aa2644a893) (leaf 0x14167b284))) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0xd95ab248)) (leaf 0x1ae31c61847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1b235c64859)) (.fork (leaf 0xe21bc2782f) (leaf 0x1308b0))) (.fork (.fork (leaf 0xca15424845) (leaf 0x12222408809)) (.fork (leaf 0x1762bc5588b) (leaf 0x1518f2)))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x3e8760eb1c43285506a)) (.fork (leaf 0x19a2b44680d) (leaf 0x13666527e))) (.fork (.fork (leaf 0x1b61ec2f85b) (leaf 0xc9d8c240)) (leaf 0x1fe2fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0x1da39471865)) (.fork (leaf 0x1021e42c839) (leaf 0x11862926c))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0x1f63cc5d8b3)) (leaf 0x3643c85d0b616628849032))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x1ba2744a81d) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xea1a432825) (leaf 0xe65c5250)) (leaf 0x1ba3446688d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 52 [50, 60, 20] (by decide)),(inc h 19 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 64 [48, 32, 128] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(inc h 2 6 (by decide))⟩,(bitC h 27 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 53] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 87 [71, 119, 23] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [97, 107, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 108 [107, 100, 44] (by decide))⟩,⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(pinD h 56 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [86, 102, 6] (by decide)),(inc h 38 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 61, 109] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(up h 114 [113, 118, 50] (by decide))⟩,⟨(up h 60 [64, 44, 28] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩,(low h 89 [91, 93, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 18] (by decide)),(inc h 15 4 (by decide))⟩,(up h 102 [104, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ee3646b8c7)) (.fork (leaf 0xe21b43584d) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x5b036)) (.fork (leaf 0x1d22a452889) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1f63bc758e3)) (.fork (leaf 0x13623c45883) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0xc2d7e23c)) (leaf 0x17a2ec5a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741e81d) (leaf 0x1ce394718c3)) (.fork (leaf 0xf21dc39837) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x17a2b44e88d)) (leaf 0x1622bc48831))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x110197) (leaf 0x146685508))) (.fork (.fork (leaf 0xe619431843) (leaf 0xdfdb824c)) (leaf 0x1d63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3a0640a813) (leaf 0x1f636c6585b)) (.fork (leaf 0x1021c436831) (leaf 0x106e06262))) (.fork (.fork (leaf 0xd212422809) (leaf 0x7e0dc17827)) (.fork (leaf 0x17e2c4578a7) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0x1da3ac5686d)) (.fork (leaf 0x16224447889) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0xd1d9c244)) (leaf 0x1aa324628c3)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1de39c63867)) (.fork (leaf 0xf61ac2d83b) (leaf 0x139842))) (.fork (.fork (leaf 0xc214427849) (leaf 0xb1d5c2b6)) (leaf 0x3d05e0b816a2904a034))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x1fa3ec798eb)) (.fork (leaf 0x1c22844e821) (leaf 0x157ea8290))) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0xecdd2254)) (leaf 0x1b635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 107 [108, 99, 123] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 63] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(up h 117 [119, 113, 125] (by decide))⟩,⟨(up h 69 [71, 65, 77] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [30, 46, 78] (by decide)),(up h 113 [114, 115, 97] (by decide))⟩,⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(inc h 13 5 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 14] (by decide)),(up h 109 [101, 125, 45] (by decide))⟩,⟨(up h 56 [54, 64, 24] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 87 [88, 83, 95] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(up h 118 [117, 86, 54] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 9 5 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 115 [119, 99, 51] (by decide))⟩,⟨(up h 61 [53, 45, 29] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(prev h 0 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(up h 125 [126, 121, 117] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 17 3 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1b635c69893)) (.fork (leaf 0x1d21a433849) (leaf 0xf25dd256))) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x1f63ac6d87b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x14b866)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1d239c728a9)) (.fork (leaf 0x2022043f879) (leaf 0x125e44274))) (.fork (.fork (leaf 0xe616c29813) (leaf 0xb7d68236)) (leaf 0x1f22e45a899)))) (.fork (.fork (.fork (.fork (leaf 0x108117) (leaf 0x1fa3746d89d)) (.fork (leaf 0x1e61ec39833) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x20230440841)) (.fork (leaf 0x1de2bc5382f) (leaf 0x18bf102ae)))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x1de3ac7386f)) (.fork (leaf 0x1a62cc49883) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x124898)) (leaf 0x1ae324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23646b8d5)) (.fork (leaf 0xfa1b42682d) (leaf 0xffdf825e))) (.fork (.fork (leaf 0xca13422843) (leaf 0x11620c05803)) (.fork (leaf 0x1d62ec568ab) (leaf 0x172ede2a0)))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1f63ac658ab)) (.fork (leaf 0x19a2b44888d) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xf61742d84b) (leaf 0xc7d8830e)) (leaf 0x17a2b44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1e639c718a3)) (.fork (leaf 0x1021e43a869) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1de3ac578ab)) (leaf 0x1e62d4598a3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x1f23d46a8b5)) (.fork (leaf 0x1b62744d88b) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xea1b434865) (leaf 0xe45c124e)) (leaf 0x1ba3346588d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(inc h 18 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(up h 125 [117, 109, 61] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 50 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 116 [115, 114, 84] (by decide))⟩,⟨(up h 64 [63, 60, 128] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 10 0 3 (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 57 [61, 25, 121] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 87 [83, 119, 23] (by decide)),(inc h 62 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(up h 119 [117, 115, 55] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 54 [62, 38, 22] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 50] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(inc h 55 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(up h 117 [125, 101, 85] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 61] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [86, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(up h 113 [115, 121, 81] (by decide))⟩,⟨(up h 60 [58, 64, 52] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(up h 122 [124, 106, 90] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 58] (by decide)),(inc h 14 7 (by decide))⟩,(up h 102 [101, 110, 70] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9603405803) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x1d61ec3582b) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x4e01c)) (.fork (leaf 0x1722a453889) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1da3ac7186b)) (.fork (leaf 0x1922a444809) (leaf 0x12de54278))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0xc0d7a2f2)) (leaf 0x1f62ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x202384688a1)) (.fork (leaf 0x1ea1d439865) (leaf 0x110e1a432))) (.fork (.fork (leaf 0x19a17426845) (leaf 0x2023c440871)) (leaf 0x1822c4578a9))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x1e634c59873)) (.fork (leaf 0x10e195) (leaf 0x145683286))) (.fork (.fork (leaf 0xce19431823) (leaf 0x12689c)) (leaf 0x1b6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x1f637c6d85b)) (.fork (leaf 0x108a0f) (leaf 0x105603262))) (.fork (.fork (leaf 0xa212423809) (leaf 0x7e0dc0f817)) (.fork (leaf 0x3b0580ad1542904602c) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x11318f) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x122814)) (leaf 0x19631461883)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x1ce38c638a7)) (.fork (leaf 0xf61cc3585b) (leaf 0x11e635270))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x1ee3cc738e3)) (leaf 0x1ea2f45c8b5))) (.fork (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x2023e47b8e9)) (.fork (leaf 0x1822844e891) (leaf 0x148860))) (.fork (.fork (leaf 0xde19c23827) (leaf 0xeadce252)) (leaf 0x1a233464851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 37] (by decide)),(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 53 [61, 21, 117] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 117 [118, 113, 53] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 4 6 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(up h 112 [104, 128, 80] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(prev h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(up h 121 [105, 89, 57] (by decide))⟩,⟨(bitC h 9 1 0 (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(up h 109 [111, 125, 45] (by decide))⟩,⟨(conC h 3 (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(low h 86 [85, 88, 82, 70, 118, 22] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(up h 61 [57, 53, 45] (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(cycle h [113, 115, 121, 123] (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 61, 93] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 51 [55, 35, 19] (by decide)),(inc h 16 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3646a8c5)) (.fork (leaf 0x1d61bc3686b) (leaf 0x12d82a))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x2023fc7b8ef)) (.fork (leaf 0x1ce2a4538a3) (leaf 0x14c8e8)))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x1d239c54869)) (.fork (leaf 0x14624c41803) (leaf 0x129e4c276))) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0xbcd722e2)) (leaf 0x17e2ec5583b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x1ba3544e85d)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x10de14426))) (.fork (.fork (leaf 0xd616c25843) (leaf 0xde1ac2784b)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x2023c4748d1)) (.fork (leaf 0x16a25449815) (leaf 0x14267d284))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0xdbdb024a)) (leaf 0x1b232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1b235464859)) (.fork (leaf 0xfe1bc3584f) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x9e12423843) (leaf 0x7a0b40e80d)) (.fork (leaf 0x1d62ec558a3) (leaf 0x1776e75cc)))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0x3e8770ec1d63886506a)) (.fork (leaf 0x11218d) (leaf 0x1376674cc))) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0xcbd9031e)) (leaf 0x1141bf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1d239462865)) (.fork (leaf 0xfa1ec3585b) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x1da3ac668cb)) (leaf 0x17a2e45a8b3))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x1f23dc738d7)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xe75c738c)) (leaf 0x1ba3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 106 [108, 98, 122] (by decide))⟩,⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(up h 127 [128, 123, 119] (by decide))⟩,⟨(up h 83 [84, 81, 115] (by decide)),(pinD h 51 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(up h 116 [115, 84, 52] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(up h 110 [106, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [33, 45, 53] (by decide)),(cycle h [37, 39, 53, 55] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(up h 120 [116, 128, 104] (by decide))⟩,⟨(up h 74 [73, 90, 10] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(inc h 12 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 39] (by decide)),(cycle h [6, 14, 22, 30] (by decide))⟩,⟨(up h 85 [81, 93, 117] (by decide)),(prev h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(prev h 38 5 (by decide))⟩⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(prev h 7 7 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(up h 114 [116, 98, 50] (by decide))⟩,⟨(up h 61 [62, 53, 45] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(up h 90 [89, 92, 94] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(prev h 15 6 (by decide))⟩,(up h 102 [110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0xda1ac3282d) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x1021041c821) (leaf 0x73066)) (.fork (leaf 0x15e2b4558a3) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1f63bc758ab)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0xc4581300)) (leaf 0x1822f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0x1d6394718a3)) (.fork (leaf 0x1ee1dc39837) (leaf 0x11462126a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1ba3544e895)) (leaf 0x1822c456891))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x1f23d4798b5)) (.fork (leaf 0x1722644a889) (leaf 0x148689510))) (.fork (.fork (leaf 0xe619c31843) (leaf 0xe0dba24c)) (leaf 0x1d636c6584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1540e815) (leaf 0x1c23746d8d5)) (.fork (leaf 0x1e61ec3a873) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1de2fc588af) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1a224446889) (leaf 0x141852))) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x123896)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x102a03) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1a214427811) (leaf 0x11a804)) (leaf 0x3d05e0b816a2c852034))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x1fe3ec798eb)) (.fork (leaf 0x1101a1) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0xee5d53a8)) (leaf 0x1ae35469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(filled h 50 (by decide))⟩,⟨(up h 85 [86, 87, 81] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(up h 117 [119, 125, 85] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(up h 113 [114, 117, 81] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(up h 122 [121, 124, 90] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 13 7 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 42, 74] (by decide)),(up h 110 [109, 112, 106] (by decide))⟩,⟨(up h 57 [58, 61, 121] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 87 [88, 95, 119] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 40 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(conC h 0 (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 1 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(up h 125 [127, 121, 117] (by decide))⟩,⟨(bitC h 15 1 1 (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(prev h 17 6 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1b635c698c3)) (.fork (leaf 0x1d21c434867) (leaf 0xf15db256))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1f63cc6d8bb)) (.fork (leaf 0x16a2a4528a3) (leaf 0x15eeb6294)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1f23a4738e5)) (.fork (leaf 0x1021fc3783f) (leaf 0x125643274))) (.fork (.fork (leaf 0xe615429813) (leaf 0xb6d66234)) (leaf 0x1f22e45a8a9)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x1fa3746d8cd)) (.fork (leaf 0x1e61ec39863) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xd613425843) (leaf 0xf61cc1d833)) (.fork (leaf 0x15e2ac4782f) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x1fe3bc758e7)) (.fork (leaf 0x16625c49883) (leaf 0x13ee76282))) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0xd65a5348)) (leaf 0x10f1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1c23646b8d5)) (.fork (leaf 0xda1942682d) (leaf 0xff5f725e))) (.fork (.fork (leaf 0xca12422843) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1d62b4558a3) (leaf 0x150870)))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1d638c6586b)) (.fork (leaf 0x15a2744888d) (leaf 0x133e604be))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xc758723e)) (leaf 0x17a2d44e83d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x1d639c71863)) (.fork (leaf 0x1021e43b869) (leaf 0x13683c))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x1622bc568ab)) (leaf 0x1762d459893))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x1ea3cc6a875)) (.fork (leaf 0x1b62744d893) (leaf 0x149e8c516))) (.fork (.fork (leaf 0xea19431825) (leaf 0xe35bf24e)) (leaf 0x19a32c6288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(inc h 18 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(up h 125 [121, 109, 93] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 116 [115, 114, 124] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 1 7 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 57 [61, 49, 121] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 87 [85, 71, 23] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(up h 119 [117, 115, 127] (by decide))⟩,⟨(up h 73 [75, 65, 89] (by decide)),(inc h 40 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 50] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(pinD h 55 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(up h 117 [113, 101, 53] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 6 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(up h 60 [59, 64, 52] (by decide)),(pinD h 29 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 106, 58] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 18] (by decide)),(inc h 14 5 (by decide))⟩,(up h 102 [101, 98, 70] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x1d61bc3582b) (leaf 0xf95eb25a))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x7)) (.fork (leaf 0x15229c52889) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1de3b47586b)) (.fork (leaf 0x15226444809) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0xbfd782ee)) (leaf 0x1f62ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x2023846f8a1)) (.fork (leaf 0xfa1d439855) (leaf 0x110619430))) (.fork (.fork (leaf 0x19a1b42884d) (leaf 0xea1cc32863)) (leaf 0x1e22c4578ad))) (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0x1f63cc698b3)) (.fork (leaf 0x1aa2d44a815) (leaf 0x144e82286))) (.fork (.fork (leaf 0xe619c32863) (leaf 0xdd5b324a)) (leaf 0x1d236464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x1be36c6589b)) (.fork (leaf 0xfe1bc2782f) (leaf 0x131832))) (.fork (.fork (leaf 0x107147) (leaf 0xba1540e815)) (.fork (leaf 0x3b05e0ad1542904602c) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x1da3ac728cd)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1408d0))) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0xced96242)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x1d239c53867)) (.fork (leaf 0xfe1ec3583b) (leaf 0x1388c0))) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x1ee3cc6b8d3)) (leaf 0x17a2e45a8a5))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0x1ee39c6b877)) (.fork (leaf 0x1c22844e899) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xee1a433847) (leaf 0xe9dcc252)) (leaf 0x370680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 53 [55, 21, 117] (by decide)),(inc h 20 7 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 84 [83, 82, 68] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(up h 117 [118, 119, 53] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 4 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(up h 112 [111, 128, 80] (by decide))⟩,⟨(up h 58 [57, 62, 42] (by decide)),(prev h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 54, 102] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(up h 121 [125, 105, 89] (by decide))⟩,⟨(up h 74 [90, 106, 10] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 12 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 109 [111, 101, 77] (by decide))⟩,⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(bitC h 34 0 3 (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(low h 86 [85, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(up h 118 [117, 114, 102] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 8 6 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(up h 115 [116, 83, 51] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(pinD h 31 1 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(up h 123 [115, 107, 59] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 35] (by decide)),(inc h 16 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1e636c69893)) (.fork (leaf 0x1d21a432849) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x2782f03e04007a0d01601c) (leaf 0x2023fc7d8df)) (.fork (leaf 0x348390560a814a28842024) (leaf 0x1626bd578)))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1f23a473869)) (.fork (leaf 0x14622c41803) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xbbd702de)) (leaf 0x17e2ec5983b)))) (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x1ba3546685d)) (.fork (leaf 0x3c83b0740e618829032) (leaf 0x10d613424))) (.fork (.fork (leaf 0x19616c2784b) (leaf 0xba16c2684b)) (.fork (leaf 0x3b85f0b015e2a84702e) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x2023c4778b1)) (.fork (leaf 0x1aa2744a893) (leaf 0x141e7c284))) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x12581a)) (leaf 0x19231c62889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1b235c4c859)) (.fork (leaf 0xde1ac3384f) (leaf 0x1025fd260))) (.fork (.fork (leaf 0x18a19426845) (leaf 0x15222414809)) (.fork (leaf 0x1d62bc5588b) (leaf 0x176ee65ca)))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x3b8760eb1c43285506a)) (.fork (leaf 0x10e18d) (leaf 0x136e664ca))) (.fork (.fork (leaf 0x1b61ec2d853) (leaf 0xcad8e240)) (leaf 0x37c3f8600bf1742d84f03e)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1ea3a4728a5)) (.fork (leaf 0xfa1ec3985b) (leaf 0x13783e))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x1ea3946a8c5)) (leaf 0x10f1b3))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0x1f23dc798e7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x14685c))) (.fork (.fork (leaf 0xda19422825) (leaf 0xe6dc6250)) (leaf 0x1da3346284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(up h 105 [109, 121, 73] (by decide))⟩,⟨(up h 52 [50, 36, 116] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(low h 30 [32, 26, 22, 14, 62, 94] (by decide)),(up h 127 [128, 125, 111] (by decide))⟩,⟨(low h 82 [81, 84, 86, 66, 114, 18] (by decide)),(prev h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 116 [115, 124, 52] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 3 3 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(up h 110 [106, 102, 46] (by decide))⟩,⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 101] (by decide)),(cycle h [37, 38, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 95, 71, 119, 23] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 108 [107, 76, 44] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(up h 85 [87, 69, 117] (by decide)),(prev h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩,⟨(bitC h 5 1 0 (by decide)),(prev h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 109] (by decide)),(inc h 7 5 (by decide))⟩,(low h 95 [96, 93, 91, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(up h 114 [116, 122, 82] (by decide))⟩,⟨(up h 61 [62, 57, 45] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(bitC h 24 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(up h 123 [124, 121, 115] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 50 [54, 34, 18] (by decide)),(inc h 15 5 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ee3646b897)) (.fork (leaf 0xfa1b435865) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x1021041e831) (leaf 0x6704e)) (.fork (leaf 0x1d22c454889) (leaf 0x16bed029c)))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1de3ac7186b)) (.fork (leaf 0x19623c45883) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0xc357f2fc)) (leaf 0x17a2ec5689d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x1e63ac728e3)) (.fork (leaf 0xfe1dc39837) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x1da3345688d)) (leaf 0x1e22c4568a9))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1b22644b889) (leaf 0x1448d8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0xe05b924c)) (leaf 0x1d636c658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x1f636c4d85b)) (.fork (leaf 0xee1d439853) (leaf 0x10760740c))) (.fork (.fork (leaf 0xd214424809) (leaf 0xee19c1b827)) (.fork (leaf 0x1de2c4578a7) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x14224446889) (leaf 0x13be70280))) (.fork (.fork (leaf 0xba16c2681d) (leaf 0xd2d9e33a)) (leaf 0x1ca334628c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x1ee39c53867)) (.fork (leaf 0x1f61ec3583b) (leaf 0x12163b272))) (.fork (.fork (leaf 0x1a21842884f) (leaf 0xb2d5e2ba)) (leaf 0x3d05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0x1fa3ec758db)) (.fork (leaf 0x3403805089e13826048020) (leaf 0x1498e2))) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0xeddd4254)) (leaf 0x1e635c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 64] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 53 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(up h 117 [119, 113, 53] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(up h 113 [114, 117, 121] (by decide))⟩,⟨(up h 59 [57, 63, 27] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(cycle h [70, 86, 102, 118] (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(inc h 13 6 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(up h 109 [125, 77, 45] (by decide))⟩,⟨(up h 57 [58, 59, 41] (by decide)),(prev h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 87 [88, 83, 119] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(prev h 9 7 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(up h 115 [123, 83, 51] (by decide))⟩,⟨(up h 61 [53, 29, 125] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 104] (by decide)),(prev h 0 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(up h 125 [126, 117, 109] (by decide))⟩,⟨(low h 80 [79, 78, 76, 72, 112, 16] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 17 5 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1e635c698c3)) (.fork (leaf 0x1d21c434865) (leaf 0x12c8a8))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0x110a1f)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x1616bb296)))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1e23a4738c9)) (.fork (leaf 0x2022043c861) (leaf 0x126e46274))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xb8d6a236)) (leaf 0x1f22e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1c23746a89d)) (.fork (leaf 0x1e61cc31833) (leaf 0x10c611266))) (.fork (.fork (leaf 0xb613c25843) (leaf 0xda19426845)) (.fork (leaf 0x17e2bc4782f) (leaf 0x18ff1862e)))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x13a2644a893) (leaf 0x1428d4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0xd85a9248)) (leaf 0x1ce35c648c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1b235c6a859)) (.fork (leaf 0xe21bc3384f) (leaf 0x1005f93f0))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x14620c11803)) (.fork (leaf 0x1762bc558a3) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1d632c5586b)) (.fork (leaf 0x15a2744680d) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1b61ec2e85b) (leaf 0x120810)) (leaf 0x10e1bd)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1e63ac718a3)) (.fork (leaf 0x1021e434859) (leaf 0x11762744c))) (.fork (.fork (leaf 0xbe13c25847) (leaf 0x17a2ec5a8b3)) (leaf 0x1e62ec598a3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1b62ec4d893) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xda1a432825) (leaf 0x1288a0)) (leaf 0x19a32c4684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 52 [50, 56, 116] (by decide)),(pinD h 19 1 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 50 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(up h 116 [115, 120, 100] (by decide))⟩,⟨(up h 64 [60, 48, 128] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 2 4 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 57 [49, 25, 121] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 45] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩,⟨(up h 87 [95, 71, 23] (by decide)),(prev h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 55 [56, 51, 39] (by decide)),(prev h 22 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(up h 117 [101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 61, 109] (by decide)),(pinD h 7 0 (by decide))⟩,(bitC h 29 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(up h 113 [117, 121, 81] (by decide))⟩,⟨(up h 60 [64, 52, 44] (by decide)),(prev h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 47] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 18] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 102 [101, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x5702e)) (.fork (leaf 0x1622a452889) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1f63b47586b)) (.fork (leaf 0x13623445883) (leaf 0x13d8ca))) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x11e80c)) (leaf 0x1822f45d8b5)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x1d639c728e3)) (.fork (leaf 0xfa1d432855) (leaf 0x11161b434))) (.fork (.fork (leaf 0x19a1b42680d) (leaf 0x2023f44087d)) (leaf 0x1622bc54831))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x32c2d84f09812e24843016) (leaf 0x145e84506))) (.fork (.fork (leaf 0xd619431843) (leaf 0xdf5b724c)) (leaf 0x1d636c668cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1b634c6585b)) (.fork (leaf 0x1021c437869) (leaf 0x105e04406))) (.fork (.fork (leaf 0xd212423809) (leaf 0xda19416825)) (.fork (leaf 0x2f0580ad1542904602c) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x1da3ac668ad)) (.fork (leaf 0x12223c46889) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0xd0d9a244)) (leaf 0x388690ca18c31061842)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0x1ee3bc738a7)) (.fork (leaf 0xf61cc2d83b) (leaf 0x11f637270))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xb0d5a2b2)) (leaf 0x1ea2e45a8a5))) (.fork (.fork (.fork (leaf 0x1760fc1d82b) (leaf 0x2023e4748b9)) (.fork (leaf 0x14227448821) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x12a824)) (leaf 0x1e234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 107 [108, 111, 123] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 84 [82, 88, 68] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(up h 117 [118, 125, 53] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(up h 113 [114, 115, 117] (by decide))⟩,⟨(up h 58 [62, 50, 42] (by decide)),(prev h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [54, 6, 102] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 91, 11] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 33] (by decide)),(inc h 13 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 109 [105, 101, 45] (by decide))⟩,⟨(up h 56 [55, 52, 64] (by decide)),(prev h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 22] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(inc h 9 3 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(up h 115 [119, 123, 83] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [92, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 93] (by decide)),(up h 124 [128, 116, 92] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1d61b43582b) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x2023fc778bf)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x1656c3298)))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x1f23a4728c9)) (.fork (leaf 0x18628c41803) (leaf 0x13c848))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xbdd742e6)) (leaf 0x17e2ec4d83b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x1ba3344e85d)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x134838))) (.fork (.fork (leaf 0xba14426845) (leaf 0xea1cc2a853)) (.fork (leaf 0x3b85f0b015e2a85308e) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0xe20c417829) (leaf 0x3c4770ec1d034058070)) (.fork (leaf 0x1aa2744c895) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1021842f851) (leaf 0xdc5b124a)) (leaf 0x1a232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0x1b23544c859)) (.fork (leaf 0xfe1bc3384f) (leaf 0x1035ff260))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xda1341680d)) (.fork (leaf 0x17a2b45588d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x1e23b4758e5)) (.fork (leaf 0x15e2444788b) (leaf 0x137e684ce))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x121892)) (leaf 0x2023045f8a1)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1da39462865)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x1b235c6a8d3)) (leaf 0x1722d459895))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0xe7dc838e)) (leaf 0x3b06e0d019a3104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [54, 21, 117] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(up h 110 [102, 78, 46] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 46] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 119] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 56] (by decide)),(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 64] (by decide)),(inc h 12 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 55 [51, 63, 39] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(up h 86 [85, 94, 70] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 118 [117, 120, 114] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 38 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(up h 114 [118, 98, 50] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 90 [89, 92, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(prev h 15 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0xda1ac2682d) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xa611c21803) (leaf 0x2102202402803004)) (.fork (leaf 0x15e2b45588b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1de3ac6586b)) (.fork (leaf 0x19a2444688b) (leaf 0x132e5e27c))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x11f80e)) (leaf 0x17a2d45689d)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0x1e6394718a3)) (.fork (leaf 0x1ee1dc33837) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xa213c25847) (leaf 0x17a2d4568a5)) (leaf 0x1e22c456891))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0x1fa3d4798b5)) (.fork (leaf 0x1b22844c889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x12789e)) (leaf 0x10d1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x105115) (leaf 0x1c23746d89d)) (.fork (leaf 0x1e61d439853) (leaf 0x10960b414))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0x1622b41882d)) (.fork (leaf 0x1de2c45788f) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0x15e1bc1782b) (leaf 0x1131ed)) (.fork (leaf 0x1a228448889) (leaf 0x13d673282))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0xd4da2246)) (leaf 0x1ca354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3b8740e71c431853066)) (.fork (leaf 0x1021f42e83d) (leaf 0x12363f272))) (.fork (.fork (leaf 0xe616c2a853) (leaf 0xb4d62234)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x1fe3ec758bb)) (.fork (leaf 0x16629451883) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xf21a433865) (leaf 0x12b826)) (leaf 0x1e636c6a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 117 [119, 101, 53] (by decide))⟩,⟨(up h 70 [69, 72, 102] (by decide)),(inc h 37 3 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(up h 113 [114, 121, 81] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,(up h 88 [86, 72, 120] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(up h 122 [121, 126, 90] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(pinD h 14 1 (by decide))⟩,(bitC h 36 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 2 (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(up h 57 [58, 41, 121] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 55, 87] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 40 3 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩,⟨(up h 62 [64, 46, 30] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 1 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(up h 125 [127, 117, 93] (by decide))⟩,⟨(up h 81 [82, 89, 65] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 60] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1e635469893)) (.fork (leaf 0x1d21a433865) (leaf 0xf0dda256))) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1f63cc7587b)) (.fork (leaf 0x15a2a4528a3) (leaf 0x15e6b5568)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x1e23a4738e5)) (.fork (leaf 0x1021fc3785f) (leaf 0x124e42274))) (.fork (.fork (leaf 0xe615429843) (leaf 0xb6565234)) (leaf 0x1822e45a839)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1ba36c6a89d)) (.fork (leaf 0xee1cc31853) (leaf 0x10a60d264))) (.fork (.fork (leaf 0xb613425843) (leaf 0xee1cc1b833)) (.fork (leaf 0x1de2bc5588f) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x1e23bc758af)) (.fork (leaf 0x13625449883) (leaf 0x13e675282))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0xd5da4346)) (leaf 0x10e1c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x3d86f0d81ae34863056)) (.fork (leaf 0xfa1b43282d) (leaf 0xfedf63ea))) (.fork (.fork (leaf 0x9a12422843) (leaf 0x640a813024043084)) (.fork (leaf 0x1762b4558a3) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1f63ac7186b)) (.fork (leaf 0x19a2b44688b) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x102159) (leaf 0xc6d8623e)) (leaf 0x1fa2f45a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x1d639c718a3)) (.fork (leaf 0x106a0b) (leaf 0x115623444))) (.fork (.fork (leaf 0xde14427847) (leaf 0x1de39c578a7)) (leaf 0x1762d4598a3))) (.fork (.fork (.fork (leaf 0xee0dc13817) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1762744d893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0xe2dbe37a)) (leaf 0x1ba334658c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(inc h 18 4 (by decide))⟩⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(up h 125 [121, 117, 61] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(prev h 49 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(up h 116 [115, 114, 120] (by decide))⟩,⟨(up h 63 [64, 55, 47] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 1 6 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 110 [109, 106, 78] (by decide))⟩,⟨(up h 57 [59, 49, 41] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 45] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(up h 119 [120, 117, 87] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 40 5 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(prev h 10 6 (by decide))⟩,(bitC h 33 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩,⟨(up h 54 [50, 62, 22] (by decide)),(prev h 22 4 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 38] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(up h 117 [113, 125, 53] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(bitC h 43 0 0 (by decide)),(inc h 6 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(up h 113 [115, 117, 81] (by decide))⟩,⟨(conC h 2 (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 55] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 11, 59] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(prev h 14 4 (by decide))⟩,(up h 102 [101, 98, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1d61bc3584b) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x85)) (.fork (leaf 0x1101a7) (leaf 0x165ec4586)))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x1d239454869)) (.fork (leaf 0x19224444809) (leaf 0x12c651278))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xbf57723a)) (leaf 0x1762cc4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e80d) (leaf 0x116a2b)) (.fork (leaf 0xfa1d439865) (leaf 0x110619268))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xd219c32863)) (leaf 0x1622bc56891))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0x1f63dc79873)) (.fork (leaf 0x16a2744a815) (leaf 0x144681286))) (.fork (.fork (leaf 0xd619c32863) (leaf 0xdcdb2362)) (leaf 0x1d234464889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x1f63746d85b)) (.fork (leaf 0x1de1bc3382f) (leaf 0x103e003fe))) (.fork (.fork (leaf 0x28c3183305609011c21006) (leaf 0xde13c1780f)) (.fork (leaf 0x3b05e0b015a2904602c) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x15a0b41280d) (leaf 0x1fa3b4758e5)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x140850))) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0xce595242)) (leaf 0x2023045c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0x3d0760e81ca388620a4)) (.fork (leaf 0xfe1ec3585b) (leaf 0x138840))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x1be36c6b8d3)) (leaf 0x1ea2d4598a5))) (.fork (.fork (.fork (leaf 0x1760f41d833) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1822844e899) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0xe95cb252)) (leaf 0x3b0680cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 37, 117] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(forced h 1 1 (by decide))⟩,⟨(bitC h 18 1 1 (by decide)),(prev h 51 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(up h 116 [114, 84, 52] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(inc h 4 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 30] (by decide)),(conC h 10 (by decide))⟩,⟨(up h 58 [57, 62, 50] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(up h 121 [123, 125, 57] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 53] (by decide)),(prev h 12 6 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(up h 109 [110, 125, 45] (by decide))⟩,⟨(up h 55 [51, 23, 119] (by decide)),(prev h 23 7 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 43, 51, 3, 99] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(low h 86 [88, 82, 94, 70, 118, 22] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [18, 6, 86] (by decide)),(up h 118 [117, 114, 126] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [92, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 93] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 16 3 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x1e636c698c3)) (.fork (leaf 0x1d21e434865) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x17a0f41681d) (leaf 0x2023fc7d8f7)) (.fork (leaf 0x16a2b452825) (leaf 0x1626bd296)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12622c41803) (leaf 0x128649276))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xba56d236)) (leaf 0x1f62f45d83b)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1ba3546689d)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0x10d613266))) (.fork (.fork (leaf 0xb613c2580b) (leaf 0xa213c2684b)) (.fork (leaf 0x3b85f0af1542984702e) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x2023c4778e9)) (.fork (leaf 0x16a2744a893) (leaf 0x14167b4f4))) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0xd9dac248)) (leaf 0x1ce35c63847))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1f23646b859)) (.fork (leaf 0xfe1bc35867) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xca15426845) (leaf 0x1322240c809)) (.fork (leaf 0x1d62ec578ab) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x15a0b415825) (leaf 0x3e8770ec1d63285506a)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x136e6627e))) (.fork (.fork (leaf 0x1b616c2984b) (leaf 0xca58d240)) (leaf 0x37c3f8600bf16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x1da3a472865)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0xde17c27847) (leaf 0x1ba354668c5)) (leaf 0x3643c85b0b416628849032))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1ea3545a875)) (.fork (leaf 0x1ba2744681d) (leaf 0x14d693524))) (.fork (.fork (leaf 0x1ca1d436865) (leaf 0xe65c5388)) (leaf 0x1da3346288d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(up h 105 [109, 97, 121] (by decide))⟩,⟨(up h 52 [50, 60, 116] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 94] (by decide)),(up h 127 [128, 125, 123] (by decide))⟩,⟨(up h 82 [86, 90, 18] (by decide)),(inc h 50 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 2 7 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [39, 45, 5] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(low h 87 [85, 83, 95, 71, 119, 23] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(up h 120 [119, 116, 128] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(prev h 41 4 (by decide))⟩⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(inc h 11 7 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 108 [107, 124, 44] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 18, 86] (by decide)),(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 109] (by decide)),(inc h 7 4 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(up h 114 [116, 118, 50] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 55] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(low h 89 [90, 91, 81, 73, 121, 25] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 50 [54, 58, 114] (by decide)),(prev h 15 4 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x1b235c63897)) (.fork (leaf 0xe21b43582d) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0x1021041e839) (leaf 0x6604c)) (.fork (leaf 0x1722c454889) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1de3ac718cb)) (.fork (leaf 0x15623c45883) (leaf 0x13065927a))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xc357f23c)) (leaf 0x17a2ec5a89d)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1ce394718a3)) (.fork (leaf 0xf21dc33837) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1ba3344e88d)) (leaf 0x1822c4568a9))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x1422644b889) (leaf 0x144858))) (.fork (.fork (leaf 0xe619431823) (leaf 0xdfdb836e)) (leaf 0x1d63346584b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x1b632c4d85b)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x107607262))) (.fork (.fork (leaf 0xb214424809) (leaf 0xde19c17827)) (.fork (leaf 0x1622bc5388f) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x7e0c417827) (leaf 0x1e23b4668ad)) (.fork (leaf 0x1a224447889) (leaf 0x13b66f4dc))) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0xd259d338)) (leaf 0x1aa334628c3)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1de39c53867)) (.fork (leaf 0x1f61ec3585b) (leaf 0x1398c2))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xb255d2b8)) (leaf 0x3d05e0b51642904a034))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x1fa3ec798db)) (.fork (leaf 0x340380600a113c26048020) (leaf 0x149862))) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0xed5d3254)) (leaf 0x1ae354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(up h 107 [108, 99, 75] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 5 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(up h 113 [114, 115, 81] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(prev h 13 5 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(up h 109 [101, 77, 45] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 36 [40, 44, 4] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 19, 31] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 39 6 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(prev h 9 6 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(up h 115 [119, 83, 51] (by decide))⟩,⟨(up h 61 [53, 45, 125] (by decide)),(pinD h 32 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(prev h 0 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(up h 125 [126, 121, 109] (by decide))⟩,⟨(low h 80 [79, 76, 72, 96, 112, 16] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(inc h 17 4 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1b635c69853)) (.fork (leaf 0x1d21a433829) (leaf 0x12c828))) (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x10ea1b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x14b8e6)))) (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1d239c72869)) (.fork (leaf 0x2022043e879) (leaf 0x126645274))) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0xb8569236)) (leaf 0x1722d44c839)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1c23746a8cd)) (.fork (leaf 0x1e61cc31853) (leaf 0x1338b6))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xba15426845)) (.fork (leaf 0x1de2fc5788f) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1fe3bc758af)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x142854))) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0xd7da8248)) (leaf 0x1ce324638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1b235c6a899)) (.fork (leaf 0xe21bc3584f) (leaf 0xffdf83ee))) (.fork (.fork (leaf 0xca15422843) (leaf 0x12620c09803)) (.fork (leaf 0x1d62b45588b) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1f63ac6586b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x1b61742d84b) (leaf 0xc8589310)) (leaf 0x3783f0600bd1742b04e03c)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x1e63ac718c3)) (.fork (leaf 0x1021e43a859) (leaf 0x11762726c))) (.fork (.fork (leaf 0xde1442780f) (leaf 0x1f63ac5d8ab)) (leaf 0x1e62d459893))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x14c691520))) (.fork (.fork (leaf 0xda1a432845) (leaf 0x128820)) (leaf 0x1ba3346584d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 105 [107, 109, 41] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 19 0 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 62] (by decide)),(conC h 6 (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(pinD h 50 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(up h 116 [115, 114, 52] (by decide))⟩,⟨(up h 64 [62, 60, 128] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 110 [112, 106, 102] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 87 [95, 71, 119] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(prev h 22 6 (by decide))⟩⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(up h 117 [125, 101, 53] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 45 [46, 37, 109] (by decide)),(prev h 6 7 (by decide))⟩,(low h 94 [93, 96, 86, 78, 126, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(up h 113 [117, 121, 97] (by decide))⟩,⟨(up h 60 [58, 64, 44] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(cycle h [85, 93, 117, 125] (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(prev h 44 5 (by decide))⟩⟩,⟨⟨(up h 50 [52, 54, 34] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 102 [101, 110, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1be3646b8c7)) (.fork (leaf 0x1d61ac2582b) (leaf 0xfadee25c))) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x5602c)) (.fork (leaf 0x1d22a453889) (leaf 0x168eca592)))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1f63b4758cb)) (.fork (leaf 0x11e23445883) (leaf 0x13d84a))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0xc157b2f4)) (leaf 0x3e85f0bc1762c85509a)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0x3846f0dc1b034050060)) (.fork (leaf 0xf21d432855) (leaf 0x11161b268))) (.fork (.fork (leaf 0x19a1b42e84d) (leaf 0x2023e440879)) (leaf 0x1e22c4578a9))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x1ae2644b893) (leaf 0x145e84286))) (.fork (.fork (leaf 0xe61ac32863) (leaf 0xdedb624c)) (leaf 0x1d6334658c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6605c09803) (leaf 0x1be36c4d85b)) (.fork (leaf 0x1021c43786d) (leaf 0x105e04262))) (.fork (.fork (leaf 0xb212423809) (leaf 0x1422741081d)) (.fork (leaf 0x3b05e0b015a2a85202c) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x11518f) (leaf 0x13a66d4d8))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x122894)) (leaf 0x1a632c61883)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x1ce38c63867)) (.fork (leaf 0xf61cc3583b) (leaf 0x11ee36270))) (.fork (.fork (leaf 0xe21442784d) (leaf 0x1f63cc758e3)) (leaf 0x1722d452895))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0x2023e4748d9)) (.fork (leaf 0x1c22844e891) (leaf 0x1488e0))) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0xeb5cf252)) (leaf 0x1c234466851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 53 [37, 21, 117] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(up h 117 [118, 125, 101] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩,⟨(up h 58 [60, 50, 42] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [46, 54, 102] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 13 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 25] (by decide)),(up h 109 [111, 77, 45] (by decide))⟩,⟨(up h 56 [55, 54, 64] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 44, 4] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 118, 22] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 39 4 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 97 [101, 105, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(up h 115 [113, 99, 51] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩,(up h 90 [92, 82, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(inc h 16 7 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3746a8c5)) (.fork (leaf 0x1d61b435863) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x164ec2298)))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1e23a4728c9)) (.fork (leaf 0x18624c41803) (leaf 0x12a64d276))) (.fork (.fork (leaf 0x1aa15429815) (leaf 0xbd5732e4)) (leaf 0x1f62fc5d89b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0x1fa3746689d)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x10e615428))) (.fork (.fork (leaf 0xd616c2580b) (leaf 0xba16c2a853)) (.fork (leaf 0x2f8580af1542984702e) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x2023c4748b1)) (.fork (leaf 0x16a2744c895) (leaf 0x14267d4f8))) (.fork (.fork (leaf 0x1021842f859) (leaf 0xdbdb035e)) (leaf 0x1d232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x1f23646a899)) (.fork (leaf 0xde1ac2782f) (leaf 0x102dfe3fa))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xba1340e80d)) (.fork (leaf 0x1d62ec5588b) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x3e8770ec1d6388650aa)) (.fork (leaf 0x11518d) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x121812)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0x1ea3b472865)) (.fork (leaf 0xfa1ec3583b) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x1f63ac6d8cb)) (leaf 0x1722d4598a5))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0x1fe3dc798e7)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15069928c))) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0xe7dc8250)) (leaf 0x1da3344684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 106 [110, 98, 122] (by decide))⟩,⟨(up h 53 [54, 49, 117] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 51 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 5] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 71, 23] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(up h 120 [116, 128, 88] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(prev h 41 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 64] (by decide)),(prev h 12 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(prev h 23 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(up h 114 [118, 122, 50] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩,(up h 90 [89, 92, 82] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(up h 123 [121, 127, 115] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 15 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0xfa1b43584d) (leaf 0x12f82e))) (.fork (.fork (leaf 0x10210418821) (leaf 0x79072)) (.fork (leaf 0x1762bc568ab) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1f63bc7586b)) (.fork (leaf 0x13a2444688b) (leaf 0x13e8cc))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc4d82302)) (leaf 0x1822f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x1e6394718c3)) (.fork (leaf 0xfe1dc33837) (leaf 0x114621440))) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x1ea3545a895)) (leaf 0x1822c456831))) (.fork (.fork (.fork (leaf 0x720dc19817) (leaf 0x1fa3d4798d5)) (.fork (leaf 0x1722844c889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xe619c31823) (leaf 0xe0dba372)) (leaf 0x394368670cc1963084504a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600a804) (leaf 0x1c23746d8cd)) (.fork (leaf 0xea1cc29833) (leaf 0x10960b264))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x7e0ec1782b)) (.fork (leaf 0x17e2c45782f) (leaf 0x185703604)))) (.fork (.fork (.fork (leaf 0x15e0bc15827) (leaf 0x3d83f0780ed1c83305606c)) (.fork (leaf 0x16228448889) (leaf 0x1418d2))) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0xd45a1246)) (leaf 0x1ca354648c5)))) (.fork (.fork (.fork (.fork (leaf 0x14a19416825) (leaf 0x3d8740e71c431853066)) (.fork (leaf 0x1021f43d875) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xb615429843) (leaf 0xb4561234)) (leaf 0x2f05c0b51642904a034))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x1fe3ec758db)) (.fork (leaf 0x14e29451883) (leaf 0x15b6af292))) (.fork (.fork (leaf 0xe21a433865) (leaf 0xeedd63aa)) (leaf 0x1b6354698c3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 54 [53, 62, 38] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 64] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 117 [119, 125, 53] (by decide))⟩,⟨(up h 70 [69, 72, 78] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(up h 113 [114, 121, 97] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,(up h 88 [86, 96, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 25, 11] (by decide)),(up h 122 [121, 126, 106] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 13 7 (by decide))⟩,(low h 101 [102, 103, 97, 109, 69, 37] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [12, 14, 2, 26, 42, 74] (by decide)),(up h 110 [109, 112, 102] (by decide))⟩,⟨(up h 57 [58, 41, 25] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 87 [88, 95, 23] (by decide)),(prev h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [21, 19, 87] (by decide)),(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(pinD h 40 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 50, 82] (by decide)),(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩,⟨(up h 62 [61, 64, 58] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 1 2 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(up h 125 [127, 117, 109] (by decide))⟩,⟨(up h 81 [82, 83, 65] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 56] (by decide)),(prev h 17 7 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1e636c6b8d3)) (.fork (leaf 0x1d21e434867) (leaf 0xf1ddc256))) (.fork (.fork (leaf 0x820f41d81d) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x16a2b4528a3) (leaf 0x15eeb656a)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1d239c728c9)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x125643484))) (.fork (.fork (leaf 0xe616c29843) (leaf 0x11b806)) (leaf 0x1722d454839)))) (.fork (.fork (.fork (.fork (leaf 0x22c2582b03603005c09006) (leaf 0x1ba36c6689d)) (.fork (leaf 0x1e61ec39853) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0xd616c2684b) (leaf 0x17e2ec1f83b)) (.fork (leaf 0x1de2fc578a7) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x1de3ac738af)) (.fork (leaf 0x1a626c49883) (leaf 0x13f677282))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x124818)) (leaf 0x1111c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x1da1b43284d) (leaf 0xff5f73ec))) (.fork (.fork (leaf 0xaa13422843) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1762b45588b) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1d638c5586b)) (.fork (leaf 0x19a2744888d) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1b61742d853) (leaf 0xc758730c)) (leaf 0x1fa2f45689d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0x1e639c718c3)) (.fork (leaf 0x1021e43b859) (leaf 0x1368bc))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x1da3ac568ab)) (leaf 0x1e62ec5a8b3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0x1ea3cc5a875)) (.fork (leaf 0x1762744d88b) (leaf 0x1458da))) (.fork (.fork (leaf 0x1ca19431845) (leaf 0xe3dc037e)) (leaf 0x19a32c6284d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 105 [107, 109, 121] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(inc h 18 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 14] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(prev h 49 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 116 [115, 114, 100] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 33 4 (by decide))⟩⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 11 [12, 9, 3, 27, 43, 75] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 57 [61, 41, 121] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 53] (by decide)),(cycle h [29, 31, 93, 95] (by decide))⟩,⟨(up h 87 [83, 95, 119] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 40 7 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 11 0 (by decide))⟩,(bitC h 33 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 54 [50, 38, 118] (by decide)),(prev h 22 5 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(up h 117 [113, 85, 53] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 109] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(up h 113 [115, 121, 97] (by decide))⟩,⟨(up h 60 [59, 64, 44] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(up h 122 [121, 90, 58] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 34, 114] (by decide)),(prev h 14 6 (by decide))⟩,(up h 102 [101, 98, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5603405803) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x1d61ac3182b) (leaf 0x12e82c))) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x87)) (.fork (leaf 0x1622a453889) (leaf 0x1686c929a)))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3ac718cb)) (.fork (leaf 0x19226444809) (leaf 0x12d653278))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc05792f0)) (leaf 0x1762ac4d83b)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x2023846c8d1)) (.fork (leaf 0xea1cc32855) (leaf 0x110e1a268))) (.fork (.fork (leaf 0xba1342280d) (leaf 0xee1cc33863)) (leaf 0x1622bc56831))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x1f63cc59873)) (.fork (leaf 0x3282d04e09812a24842014) (leaf 0x144e82502))) (.fork (.fork (leaf 0xce19431843) (leaf 0x12681c)) (leaf 0x3a06c0d019231862048))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0x1be36c6585b)) (.fork (leaf 0x1de1bc2782f) (leaf 0x1318b2))) (.fork (.fork (leaf 0x9211c22809) (leaf 0x13a2540e815)) (.fork (leaf 0x3b05e0b015a2a84602c) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x1da3ac728ad)) (.fork (leaf 0x11018f) (leaf 0x139e6c280))) (.fork (.fork (leaf 0xc21742d855) (leaf 0xcf597242)) (leaf 0x18e31461883)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1ee39c71867)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x11de34270))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x1de3ac738e3)) (leaf 0x17a2e45a895))) (.fork (.fork (.fork (leaf 0x1760f41d82b) (leaf 0x112a23)) (.fork (leaf 0x1422744c821) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xea5cd252)) (leaf 0x3b06e0d019a3286204c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 21] (by decide)),(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 53 [49, 21, 117] (by decide)),(pinD h 21 0 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 52 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 4 5 (by decide))⟩,(up h 93 [85, 77, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(up h 112 [108, 104, 128] (by decide))⟩,⟨(up h 58 [57, 50, 42] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 6] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(up h 121 [125, 89, 57] (by decide))⟩,⟨(low h 74 [73, 76, 78, 66, 90, 10] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 33] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(up h 109 [111, 101, 45] (by decide))⟩,⟨(up h 55 [39, 23, 119] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(low h 86 [85, 88, 94, 70, 118, 22] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(up h 118 [117, 114, 86] (by decide))⟩,⟨(bitC h 6 1 1 (by decide)),(inc h 39 3 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 8 7 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 115 [113, 123, 51] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 90 [92, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 93] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 16 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x1ba3646a895)) (.fork (leaf 0x1d21a432829) (leaf 0xf5de4258))) (.fork (.fork (leaf 0x10613d) (leaf 0x2023fc7d8bf)) (.fork (leaf 0x1111a5) (leaf 0x14c868)))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1d239c64869)) (.fork (leaf 0x18622c41803) (leaf 0x12964b276))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0xbc5712e0)) (leaf 0x17e2ec5589b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fa3746a89d)) (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xbe16c2784b)) (.fork (leaf 0x3b8580af1542984702e) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0x2023c4768e9)) (.fork (leaf 0x1aa2d44a893) (leaf 0x141e7c4f6))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0xdb5af24a)) (leaf 0x1a232463889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1c23646a899)) (.fork (leaf 0xde1ac3382f) (leaf 0x1025fd3f8))) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x19222424809)) (.fork (leaf 0x1d62bc5582b) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x3e8770ec1d63885506a)) (.fork (leaf 0x10f18d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x1b61ec2d84b) (leaf 0xcb58f240)) (leaf 0x10d1bf)))) (.fork (.fork (.fork (.fork (leaf 0x820840f819) (leaf 0x1d2394628a5)) (.fork (leaf 0xfa1ec3983b) (leaf 0x1378be))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0x1ee39c6b8c7)) (leaf 0x1141b3))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x1f23dc798d7)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1468dc))) (.fork (.fork (leaf 0x1ca1d432845) (leaf 0xe6dc638a)) (leaf 0x1da3746684d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 106 [108, 110, 74] (by decide))⟩,⟨(up h 52 [50, 20, 116] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(bitC h 29 0 2 (by decide)),(up h 127 [128, 125, 95] (by decide))⟩,⟨(bitC h 17 1 2 (by decide)),(pinD h 51 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 116 [115, 100, 52] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(cycle h [37, 39, 45, 47] (by decide))⟩,⟨(low h 87 [88, 85, 83, 71, 119, 23] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(up h 120 [118, 116, 128] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(prev h 41 5 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 12 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(prev h 23 4 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(up h 85 [87, 117, 21] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩,⟨(bitC h 5 1 1 (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 45 [37, 61, 109] (by decide)),(inc h 7 6 (by decide))⟩,(bitC h 30 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 32] (by decide)),(up h 114 [116, 98, 82] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(bitC h 24 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 50 [58, 34, 114] (by decide)),(prev h 15 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ee37c6b897)) (.fork (leaf 0xda1ac3284d) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0x1021041e821) (leaf 0x6a054)) (.fork (leaf 0x1d22e454889) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1f63bc758cb)) (.fork (leaf 0x19626c45883) (leaf 0x13165b27a))) (.fork (.fork (leaf 0xf21642a849) (leaf 0xc3d802fe)) (leaf 0x1822f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x1d6394718c3)) (.fork (leaf 0xee1cc33837) (leaf 0x113e2043e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0x17a2d44e895)) (leaf 0x1622b454831))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x1422644a889) (leaf 0x148689288))) (.fork (.fork (leaf 0xd619c31843) (leaf 0xe05b9370)) (leaf 0x1d636c6588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x3e86f0dc1b63486509a)) (.fork (leaf 0x1e61dc3a873) (leaf 0x132834))) (.fork (.fork (leaf 0xd216424809) (leaf 0x620bc1682b)) (.fork (leaf 0x17e2c45788f) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x1da394668ad)) (.fork (leaf 0x16224446889) (leaf 0x13be704de))) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x123816)) (leaf 0x1ca354628c3)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x3d8770e71c431853066)) (.fork (leaf 0x1f61ec2d83b) (leaf 0x121e3c272))) (.fork (.fork (leaf 0x1a21c42884f) (leaf 0xb355f2bc)) (leaf 0x3d05e0b816a2c84a034))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x10e1a1) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0xee5d5254)) (leaf 0x1ae35469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 107 [111, 123, 75] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 64] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 84 [92, 68, 116] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(up h 117 [119, 125, 101] (by decide))⟩,⟨(up h 69 [65, 77, 101] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(up h 113 [114, 117, 97] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(prev h 13 6 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩,⟨(up h 57 [58, 59, 121] (by decide)),(pinD h 25 0 (by decide))⟩⟩,⟨⟨(up h 36 [44, 52, 4] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩,⟨(up h 61 [45, 29, 125] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 56, 104] (by decide)),(prev h 0 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(bitC h 15 1 0 (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(inc h 17 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x1e635c69893)) (.fork (leaf 0xf21a432849) (leaf 0xf3de0258))) (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0x2023f47d8bd)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x161ebc296)))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a473869)) (.fork (leaf 0x20220438841) (leaf 0x13b846))) (.fork (.fork (leaf 0xb215429815) (leaf 0xb956b236)) (leaf 0x3703e0600b916c2a04c038)))) (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x1c23746689d)) (.fork (leaf 0x1e61cc29833) (leaf 0x10ce12266))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xea1942a845)) (.fork (leaf 0x1de2fc5782f) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x114a27)) (.fork (leaf 0x16a2644a893) (leaf 0x140e7a284))) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0xd8daa248)) (leaf 0x1ce35c638c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1c23646b859)) (.fork (leaf 0xe21bc3382f) (leaf 0x130830))) (.fork (.fork (leaf 0xca13424845) (leaf 0x18620c21803)) (.fork (leaf 0x1d62bc558a3) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x3e8770eb1c43285506a)) (.fork (leaf 0x19a2744680d) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x1b617c2d853) (leaf 0x120890)) (leaf 0x1822fc5d8af)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x1e63ac71863)) (.fork (leaf 0x1021e434839) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x9e12c2380f) (leaf 0x1ea3cc5a8b3)) (leaf 0x1e62ec59893))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xea1a432845) (leaf 0xe5dc4250)) (leaf 0x1da374688cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 52 [50, 60, 36] (by decide)),(inc h 19 3 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 94] (by decide)),(up h 126 [125, 128, 94] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 50 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(up h 116 [115, 120, 52] (by decide))⟩,⟨(up h 64 [56, 32, 128] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 2 5 (by decide))⟩,(low h 92 [91, 96, 84, 76, 124, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 57 [41, 25, 121] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(cycle h [34, 42, 50, 58] (by decide))⟩,⟨(up h 87 [95, 119, 23] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(inc h 41 3 (by decide))⟩⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 108 [107, 112, 44] (by decide))⟩,⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 109] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(up h 113 [117, 121, 49] (by decide))⟩,⟨(up h 60 [64, 52, 28] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 35, 7] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 50 [52, 58, 34] (by decide)),(inc h 15 3 (by decide))⟩,(up h 102 [104, 110, 118] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1be3646b897)) (.fork (leaf 0xe21b435865) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x5a034)) (.fork (leaf 0x1722a452889) (leaf 0x1696cb594)))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1da3ac6586b)) (.fork (leaf 0x19623445883) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x11e88c)) (leaf 0x1822f45d8ad)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e80d) (leaf 0x1e639c728e3)) (.fork (leaf 0x1ea1d432855) (leaf 0x111e1c436))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x2023fc4087f)) (leaf 0x1822c457891))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x3d87a0f31c434859072)) (.fork (leaf 0x10d197) (leaf 0x146685286))) (.fork (.fork (leaf 0xd619431823) (leaf 0xdf5b736c)) (leaf 0x1b63346588b))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x1f636c6985b)) (.fork (leaf 0x1021c437851) (leaf 0x106605262))) (.fork (.fork (leaf 0xa212422809) (leaf 0x15a29416825)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x1da3ac6686d)) (.fork (leaf 0x14224447889) (leaf 0x13ae6e4da))) (.fork (.fork (leaf 0xfa1742d855) (leaf 0xd159b244)) (leaf 0x19a324628c3)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1ee3bc73867)) (.fork (leaf 0x1f61ec3985b) (leaf 0x11fe38270))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xb155b2b4)) (leaf 0x1ea2d452895))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1822844e821) (leaf 0x1576a7290))) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x12a8a4)) (leaf 0x1a233448851))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 107 [108, 111, 75] (by decide))⟩,⟨(up h 54 [53, 56, 50] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(prev h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(up h 117 [118, 101, 53] (by decide))⟩,⟨(up h 69 [70, 65, 101] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 30, 78] (by decide)),(up h 113 [114, 115, 121] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(prev h 27 7 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 10 1 0 (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 17] (by decide)),(prev h 13 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 56 [55, 64, 40] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(up h 118 [117, 102, 54] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 39 5 (by decide))⟩⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(up h 115 [119, 123, 51] (by decide))⟩,⟨(up h 61 [57, 45, 125] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(prev h 0 3 (by decide))⟩,(up h 90 [82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1d61bc35863) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1ce2bc53827) (leaf 0x1656c3584)))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1f23a4728a9)) (.fork (leaf 0x13224444809) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xb215422815) (leaf 0x11d80a)) (leaf 0x1f62fc5d83b)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1c237c6d8d7)) (.fork (leaf 0xf21d439865) (leaf 0x1348b8))) (.fork (.fork (leaf 0x19a14426845) (leaf 0xf61cc2d853)) (leaf 0x1622bc568a9))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x1f63d479873)) (.fork (leaf 0x1aa2d44c895) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x1021842e821) (leaf 0xdc5b1360)) (leaf 0x1b232462889))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x1be3746d89b)) (.fork (leaf 0xde19c2782f) (leaf 0x1035ff3fc))) (.fork (.fork (leaf 0x18e13c23843) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x1da2b45288d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x1e23b4758cd)) (.fork (leaf 0x31c3385709e11e2284300e) (leaf 0x13866927e))) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0xcd593242)) (leaf 0x2023045e8b9)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1ea39462865)) (.fork (leaf 0xfe1ec3985b) (leaf 0x11be3026e))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x1ba36c6a8d3)) (leaf 0x17a2d459895))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x14785e))) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x129822)) (leaf 0x3b06e0cd1943104604c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 53 [55, 49, 117] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 83 [87, 115, 19] (by decide)),(prev h 51 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 10] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(up h 111 [112, 109, 107] (by decide))⟩,⟨(up h 58 [57, 60, 50] (by decide)),(pinD h 27 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 102] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(up h 121 [122, 125, 57] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 12 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(up h 109 [110, 111, 77] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(prev h 23 6 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 99] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(up h 86 [82, 70, 118] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 118 [117, 120, 102] (by decide))⟩,⟨(low h 71 [69, 67, 79, 87, 103, 7] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 8 3 (by decide))⟩,(up h 96 [94, 92, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(up h 114 [122, 98, 50] (by decide))⟩,⟨(up h 61 [63, 57, 45] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 90 [89, 94, 74] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0xe21b43284d) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xc614c21803) (leaf 0x610a212422843084)) (.fork (leaf 0x1d62bc568ab) (leaf 0x16f6d729e)))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1f63ac718cb)) (.fork (leaf 0x15a2744688b) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x11f88e)) (leaf 0x1fa2f45a8ad)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x1e63ac738e3)) (.fork (leaf 0x2ec3d83f0780ee1c833056) (leaf 0x114e22442))) (.fork (.fork (leaf 0xde1442784b) (leaf 0x1da394568a5)) (leaf 0x1622b448831))) (.fork (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x1b22e44c889) (leaf 0x14968b288))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0xe25bd24e)) (leaf 0x10f1cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1ba36c6a8cd)) (.fork (leaf 0x1e61d439833) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1622bc1882f)) (.fork (leaf 0x1de2c45782f) (leaf 0x1568fc)))) (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0x1161ed)) (.fork (leaf 0x1a22c448889) (leaf 0x13de74282))) (.fork (.fork (leaf 0xba1542681d) (leaf 0xd55a3246)) (leaf 0x1aa33462845)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x3d8770e81ce38853066)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a844))) (.fork (.fork (leaf 0xb615429813) (leaf 0xb5563234)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x1f63cc758db)) (.fork (leaf 0x16629c51883) (leaf 0x15deb4294))) (.fork (.fork (leaf 0xd219c32849) (leaf 0x12b8a6)) (leaf 0x1b635469893))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 54 [56, 50, 38] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(inc h 54 5 (by decide))⟩⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(up h 113 [115, 117, 121] (by decide))⟩,⟨(low h 59 [60, 57, 63, 51, 43, 123] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 11] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 14 3 (by decide))⟩,(bitC h 36 1 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 110 [109, 106, 102] (by decide))⟩,⟨(up h 57 [58, 25, 121] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 87 [88, 119, 23] (by decide)),(pinD h 61 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 40 4 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 1 4 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(up h 125 [121, 117, 109] (by decide))⟩,⟨(up h 81 [83, 89, 65] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x181c3228600889306bc51844478f1e20e2222c201150a07f2220c84115ae20fa21fc187145910f64f989bd12f2284221dc7370e7e291a21bc8c711920a92219c4eb036e05340fc44318bb628a220ec4b70921106e44f88a1148d104e25c8a3087cb211c1f243e9860e0c2415143e784d2208c1f2c84b05510f5e2ef8a2887ab28c425b808303890f4e516869b15861a521e7c0cd019e0a9a1e6c9d3138612621e5c7f30fee0a920e7ca31039e29d40e54269946e207c1348822878f0bfc17d82a2878b0c1418182a287873a3474e4317862e33f21e0c31719f50efe18b8cf887770c5c67b43a1862e33d2160c2c1182d0e7e1608c14873b0b04609439b858230421c3c2c1181d044e0898c088703044c603437f822630121bec11318050dde0898c0085b70b6c5f5437585b62fa21b9c2db17cd0db616d8be486d30b6c5f1435380162f6a174c2e917210d361748b8e86970ba45c6434785d22e2a08dc11b16e10b8e1718b60868b0b8c5af42e585ca2d4a163c2e516a10b0e5a182c3058e2cd21a1c2c316610d0651385ac8677288c2d34329944e1582131ca2504c5021e5128086864f186c34c43238d3e182c3354321855a165c3ff858a863f343c3c98d10862f33c40008cf286232fb43098bee861b060c51642ef930e28b40278a3485db232c46682a485d728ac3358ab10cd10b9e5b48b6b05bf168c51742db97be0abc5f0411397fa2ffc088c1110c3e28c40898a38822328b40888a3085932fb45378bee858b306460d813d827a0524515864114590b0660582b318190afe5e68bcb174e29ac5d4400b80162ef45e4400b85d60bb41748b93059a2e141738b7505c62d9c16f82c1058a0b2416d82bf00163a6c74c8af68017002c58242bf857e2c4a16dc2db16390b261648b2a858b0b1459d42c185822d2a16fc2df16b10bb65ca8ba485d70ba4166811b17722eec5d38ba9172a2e845c88b8316e22da45338b6a85870b0c58f82ab16410b0e1618b2285d32e1c1588b88859b046c1738b7282370ba417582cd058e0b0c5a28b47167e2ccc59a8b2f1646046c59042eb85ca2d52174c2e316c50b9e17382e505be2d5a173c2e316c90b965a68003169d0b8e5ad82ad16b90b7e16082cd16910b0616282c116710b1616482c516510b2616d82c916350b6e16d82df1d323a5c57a42df80162c0a16dc2bf16210b3616082c7166d0b0616282c1164d0b1616482c516310b2616482cd1d2e3a5457942cd80162c02164c2bf161d0b1e16082c316490b0616282c1162d0b1616282c71d2a3a4c57842c780162bfa162c2bf16190b0e1608b1505860b147488e8f15d90b160058afa85870afc58442c185820b0c7498e9115dd0b0e0058afc85832c2c15fca25160d002e5108af880130024557800a85770024556800a85730024555800a856f0024554800a856b0024550800a800f0024544800a800b001452b80068567001452a8006856300145298006800700145288006800300045278002855f00045268002855b000452580028557000452480028553289c5118a42854f28945108a40854b288c5138a3e854728845128a3c85432874005429f9436002a14eca1900150a2e50b800a8513285400542879426002a142ca0f00150a0e4f6800a850327ac005427f93d2002a13ec99b001509ee4cc800a84ef265400542759326002a139c8a9001509c6453800a84df1e94003426d8f46001a135c7a1000d09a63cf800684cf1e7400342558f36001a129c799000d093e3cb8006849b1e5400342498ed6000a123c7670005090e3b1800a847f1d84005423d8ebe002a11dc75d001508e63ad800a846f18dc00342358c6a001a119c633000d08b63188006843f18bc003421d8c5a001a10bc62b000d0856314800683e7189c00341ed8c4a001a0f4c5ff0005078e2fe800283c317ec00141db8b7e001a0ebc5bb000d074e2dc8006839316dc00341c78b6a001a0e1c5b3000d06962c480028303161c001417f8b0a000a0bec583000505e62bf800682e315f4003416f8af6001a0b4c579000d059e2bb800682c715d4003415d8ae6001a0a9c571000d049e2b78006824b15b400341238a6e000a090c5330005047e2988002823b14b4001411b8a56000a08cc0070a52001208bc0070a4e001208ac0070a4a001207ec0070a460012078c0070a420012077c0070a3e0012076c0030a3a000206ec0030a36000206dc0030a32000206bc0030a2e0002065c0030a2a000205ec0030a260002057c505001102ae2808008814f1334004409f8996002204ec4c90011026e2368008813311ac0044097873e002204ac2770009024e13a8004812309c4002408f84da0012046c26b0009022e134800480fb099c002407b847e0002036c125000901ae091800480d304640024067822e0012031c0f100010186077800080bf03b4000405d8132001202dc09100090166047800480af0234002405581160012029c06d000100fe0358000807b01a4000403980c6001201bc061000900d602f800480630174002402f80b20012014c0570009009e02a8004804b00a40004023804e0002010c0250001007e0028023000d00760028021000d006e002801f000d0066002801d000d005e002801b000d00560028019000d004e00080170005004600080150005003e000801100050036000800d0005) (q (ReplayFast.packedGroup 6 0x1b66156858a8aa30024283437394761b6437489ac869728ac31f896d0cd100ee01d8a330aa228aa172c37306962f5415f8bd7177a2f045d68b9505c90d2e5de834a8de3088c10146df9b6615b46da46dd945e16844e186130de51b6e147829705451b5e51487330b4210c2369c37b10fe0d72360ca2d0286042418646bd945a040c0c8818c8d77313c3538c508d5f0ebc15144e58012139428344c5807200a42624327945a1a7c19346a5930e1a764ab8ad9129d18a63148b4086970d2c5e244a989523982349c4a91cbd0b9e1738b6c8c2f185c5bd4691946e1df444a881e8d171f84519467b9c7638f433d846114711a1e22e844d14891a0e51b837b14661a063be88268cf738ec4c48e3c8cef36cc4268db48ce30f1c1b883608ccf1ac40d482a90cc30014153465f99ae08a466a4641995a322c6494639947624d449d89ac80c3043c1fa405f80c2017c1864637946207340e283f500b216ca31ac4ed0405062e0c58a2c8c6726f44dc8a468c6321244228a468c5f1fd43fc841d883a28ea316c45b026210b2315c6450c960a9229cc20903f50fc60dc81b705450d4e519816302e21f7219cc339109a28da17cc6590cb60a9216dc3f114710b3615585388593195432782a4858328bc37d8ac10ded046e3ff87fb0549044e6b182f91ac9002e164862b0582044c1718bfb05b6002c5ca811b173a0d4c15f8bb080170d4c15f82cd176a2f1c0058bdc8c570b1461242c9987230dc3158c27059230a2315c2e317ee0e041cf8375858a308a171c3750c560d2c5e382e3059a2eda315cbd906962ef45e2434b85c62ecc5ca82e585862e62171c2c302362e7a161c34b0c5618b417182e50c520b0a316c2e716dd18ae30b8b7c8c532cf40288b3e8c4f338c0038ce48c4b34740028d1e8c4728d469582951a590e566ef83951bc1143671885831c6512a62868e5d0952396a286c50d14750d3673e82bb1cfd0ba674280091d0d0b3608d8ba305d2185c1668b8082370d3431182e70235188e30b8b7e85cf2da45178b6b05ce01e4514431f946a3444687831f04c228e20e2c1c51461188651789c10c3f1844379461796ee02145bc418797962f340c1c5ed0bce0aa2033ca2d0306019c0c3461585620a9a307c5450cd917fe448888b148d17f637c8a2e8bf7184437c440d9c2e103470c44059c2e101470c45f9945a1a542f98179055117de40e8a368beb1bc451745f3945a16040f986948bdf327464f870d145d177e51d89ab15c226ca2eec9511592256224bc4971475176e51d89df117e26aa2e9c8b711720a922dfc667145516f61c8835c8b7726fc45789b48b73177451445b7821a07122dac439075a0f6a2d9c3ff08020a9a2d6c7e90fde0aa22d3ca3710462b5441245a583f6080c543872a8b47207c51b4599894e0eac24e45899c2e242c70c458790b2217415445858d5e291a2c1c96f146516063498a2c8aff089c096844480a3014451a41df993a077c64f457d8bde17c4523457b8b2a175a2bcc6bd0d72291a2bbc6bb0d82291a2baca2d146a14bc22d851705b2060c045857380ce0a9a2b8c9df147211ec518456f8f520a92286ce5b1cba14344e28a368adb215442882a88abf1eac4658950831329c40c4402589c226aa010c02f004200942af80c68acf230c46082a48acb1eac3ef42dd85ba28d22b1cc5518d515863bc82a88abf0e4451a455b8c0e28ba2acc827146d149e1d285268a3f147c51545578c3a23da2aaca2b0cfa1a0c33345539472277c21b88fa856f391415b8e468a9b2a040fd453b8446032229bc22109f114d670b8e19122e2464154453384560322298c2a90ef2209a28cca690185021e1ae8a9b06b1009628c802f0042030c5348024806318fc4aa4025810a14640188019002a0094010800f001a021a296cd871b3914766f482b51bd50226733852c810f02240434469844e030a132ca9d0931098e1d5849283db14740f685248113098c044846904c914be51a845b05b9142e2858e708a5b142c737432d865a28da295c6390c3a11d2294c9db13aa291a293c4a70935149647e8a388a4728ac39a86490a4328ac333821d0cc9147628e8a2a8a3f08cc10f866283db07b4515451d846a08b4331451b8d86180228cc39114690cb61968a8f065d145e516845b087d14564aa8aeb12a5144e35086a5148d144670b84031c31143e51586770d02199a286ce5b095e3972285ce6b057239b20f6c1ed03e6198a284c4551471141636786cd0549138640784e08a0719244ab4501947222fc4ef88f689fb17142eb44fb940622fc4ac418183020a9227cc1af03f1132644384c889eb18fc4ad44e1901a0a920c6c18d1459135e39e8a2e85c3075c10f82a884c70b84261826309a71e4c51c44d1913a221c1ae44cf945619945628662899b275c4ee8a4689970f7c54783e08993224c44e8a3705fa0d6a263c84115ca20ea0eacc9d03aa327a262c10f08ae063a1f3c3e7146d130e51a82e115220b72260ca090f5a254a170c2e1146912fe1c88a34810b021451844b9844e0802255ca2b0e6a192424144a5892a28ea250c7730fbd122e51488870b96175a241ca2b0a9625b4332407980f2169451b447b945a043c22b830c88ef28ac2a486a30cd911d615786c90c0e1802239c10f07d911c651d86c908df270c4d6446d8d661ae41f2446b855e) (ReplayFast.packedGroup 6 0x28dc3be843c912f22c445982a4911b1dd43b648898e6219243954885946e167c37b81db0f01220625784a70e1921f6483890905510b7e16f8a28831328b40c4843e8d5f19244b3895a875b0eb43574879805a04bc01545278a4e28ea439c1b503660a8a433c24b04812186084876890b706440ca82a690b30884104812d0405215e51d89bf116a1ba21c2c385112a28da420c29905360a8a3e5c8bb117a0a923bfc77f146510f651b887f0b4502ee44282bb0e7e10f205aca290176299405a47bb94720a9c2d9810107e51ee66c88da48f6735a46bf47a79a7e354a313cd3f1ab1188e31386228e9b328c65a4683994632ea304c609191d197e63d8c8e8c4b31ec64a4387870e31aa162c2c5188d0e866168c4686fb0b146204345985a310218fc31f0cbe35aa18fc31f0c4a355218fc31f068a0df41d08d06863f0c7c6a043458cce0d143dd8ccc8ccf18a43dc8cb68c5318a43d98ca48c5318243d38c908c1318243418c7c8c130e1c3148c6c870f0ddc1c38c5686ef0b141bb8c42858b0da41628c2e80df0ab403a81ad00dd16c635681a70ccd146e32688b3055e1874304851a8b531cfc15d889112f2273c508456b914615aa2b4c98f0ad1143650685b08953282c3a643c3941616a2161c2c30f950b9e1618bc105ce14345e9436985860da41e18bc2856f0adc25446178c2e12a23dfc2b70f7d20ee30b87be904f385471148259c26388a411ce151c4120867098e20903f37ec703481d9bf6381240dcdd1077d1fee6d88dc48fdf36bc6e247e99b62370a3f3cdaf1b851f966c38d9e8fc736246ce47e19abe35d23efcd611aed1f761ce8d4a862f330418b47db99860c5a3eccc9b195d1f5e6398c868fab31d4644400b8016318a3e6c00b18c11f2e5e0836885871f2c1618b9a8f972e5c5d742e99cea0ba21cfce7305d10e0673a8e7886eb39cc73c42e385c6312a1a1c2e31891002e171800b18990b961a18c3085c71f2c1ba839f07020b941718bf88f970d0c61a47c7868630ca174ce7705d1142e734850a8953396425447bf9cae12a2349ce550d251ef67298692856f38bc15b46179c5a0ada28ece290c2d0f0671383c0877f37741df43bb9bb60eea1cacdd90a3a0e546f1451d8a3a37b232fcd510c4b0c7c69e439d9a1a0e721cdcd0b07350dfe684837e8c4734141be431f8742188c3128d03063e344a312c6251a41188e3118d2e862f334c18b436d99a20db21a3cccf068d189e665834487431eec1d086271992197c66c46278c4e339a3ddccb30f7332843d9cc8d0f4f31e4341cc690c53314c1c3cc3f06ef0b14615436997a20b9a162c50d058a0e1c1bb8bf1179e0da2162c2c5183914365df83c3972e2eaa163cb2f058d0d3659682c685d30f0c174834d1d050ba61748e8a87870f0c286834d1d0114361748e88856f0adc721850d1c710ade15b8e4c8c2f185c720850d1c6d185e15b8e4a87830f0471f850d1c690f0615b8e48877f0efc1ca8de6877f14746f843bb87760e546f243bb8a3a37ba1cec39d07760c7c68d43bb8c4a34a21cec6231a6d0e6e1cd839d063e34621cec6251a4d0e6e3118d3486ff0dfc1cd831f1a2d0e6e3128d2486ff188c699437d86fa0dfc18f8d1486ff1894691437d8c4634c218bc31706fa197c670437d8c4e33ba1b6c3c106da197c66f436d8c4e33b21a3c3bf068e197c66e43478c4e33aa1a2c3bb068a197c66d43458c4e33a21a1c343073a0b945fa837e86870b1461042e785ce0e6c1be836d17e50b9e1628c1e858f0d1c30b82e7068a0b1c1a1862887330e6451a4585909221142c283e4897f1eb43d984bf06b103ce1578143021203ca2c8c3710d05162e15685910b151e9615d89f114211e8e15783a901ee03ca307ca2b0d46183a3d0c2ad010601ba2dbca3113be27842db8a388b7716ec51d4755855e050408580f28af728a42e1857a8ea7277c51c89e108e628c2191c32314551bee11487528a0f08a43aa43218b9a1b14190400988b200241c784e30a0d1be601a8027019117060fd8a7b03fd146651786fb15761be2094c2b3080204140c880f9025112662cf82b10e12216c2e044959476126454f8494818f1464063452b919214aa34ac69514591a6e34d8a2c8f3f126451d4491892228ea24dc49b14750fb61f68a388def1bdc51746f58dea28ba34bc69714591a6634c8a2c8cdb19b4515476d80021db23cec8f914711e6e4808a388f3323ec51c4797857227ba3cac0050f4d1e4e47b8a388f1323fc51c44ff857613fa05bc0b71451175e2eb8a288bab175451445d98bb228a23c3c2b10b811e164128a368f07208451b4341810a0d02120c00104811e064118a36856b0ad445547718fce28ca3b5c7e514651da615780f286570cac51b4331866228da197c32f146d1d9e156806e817702ec51440b3816628a205ac0b5145102e605c8a2880570aac0154279800a09e23b2c3ef14710fde1fb8a3887eb0fd451c43f387e628e23b1c2b3025106160c28a2c80cb000c032416b82d628aa0b6c16d1455180615786008397072c51841cd839a28c2334c6691455198e3318a2a8cd719ac51547618fba28ca332c66514551d7e3ef8a328ebb0aec508475b8fc628ca16cc2d914691d264d78a3a8e8f26cc51d4739935628ea388c6f3145d1c3e4da8a3a8e1b26c451d46e9935a28ea249c4931475))) (q (ReplayFast.packedGroup 6 0x215e27688569137223c44d8a46870f28dc4e18a5286fb28dc5288782869b0d3450c4311862230ec5148a1117520df4516856314e20e1a495c34d1395206e1a6892a8c2f0d3430b47c7936a206a1e0c34d07810e564da83948c530c443e346239366188a1bfc9b306fd0b1e18882c70c5232ea1cdc9b307351f764d987dc86870c441a142e586220b92162c2c706220b12171c31105c5182618882c70c110c7e163831113660c7c6bf4aef858e0c441be466786220b1c3334aed858e0c443148cb490770c44163838686ef0c44163837686d30c441638368857f0c4416382be8faf002c3eb47d580161f5240fc34d10750ade1a682b68f7f0d343df451d869a147233dc67b103d207633d881c877726d41dd43bf936a374c1df4ae38cf637da3bfc67b1bf1138e2e185c70549114e44d875c84af1dfc12b8a36845f12ec2298393045e138c2a84ae18b86171c1764adf821a1da256ac141028a0a8a562ca39021e0732560ca37054a2ac43b985a2957f05340a782a2957b190463b8c7e955f28ac30785450d462aba383c70b0e0e0aa255cc04b05452ade3c18ad30f012ac6400880305492abe55f85be955b261c51c407980f228ba555c4f714021702384ca2f0b3e1c242fa432d946e0dc41964aa98e7a1992551c22303fd2a86163831106ee158c1c386bb18792a7e5168221021e062a54ec6c7146206c411082009537353c6b98a959aae2a4e69c8d42952335bc69c87a6951f142c3de8089151525c64b689708817242c2058a38951325944ac47cd8e6228ba005c3110f9a2a3c61d89c71512002a547c3430015271e2c28c268cf737cc1de8df486232fb45f7867b062228ba33dc0fb14550d3633d8a34858f28cc1638a111452153c1a649b39366271c51b49b59bae375454689b514652a3644e8a28951739ec1744a8985ca0b8a468c8d1146d258e10489630c7e28aa543c13914b529e609d8a7388aa10b2261c5ad098529c635d8c28863711541f64313841e266c388404186360c4c0594021808200840154a6f9a9e355a491c92312420aa2231c46308ae254a535c147029225423c5c46308ae25623b7c76f0f161db2534cbcd01aa2f2a512ca250f11299e1b8836494bf28ac3518a5d8c7e0d2a52dc04b005b00b40154a578c0e199252acab70bb1294e51b877f0b42168a528cab90ab1293e22b842c949b25b427a4a4b945625dc30884ce8f4b25a43d24a49849628f2133c68b04ce1d7a521c54f0a9600ac09c8a2a948328b40268a2d08be043c0a2830c947f28ac31f8a1e843f1c4410f86f691f728bc39e88fa947b0974120489d913a28ca513c095067e0a9a512c2550f25127624f849c933b26743b842f385e60a9a511c4b31489288625b849c80df020c0374a1f94561a7c3058323156a19b2038c07f00e128762178a4492ff08844bf4a1b8d3e0aa250cce11104e24ac50bce1d1c3e14447048e0c942b313c0d18c5085cf1aec61e8344858712b427f42bf85860afc1734a138076152c059499b8412266c5174a11869a00ec1634a0f9a86355a35bcc4f0d6e3142506ce1712463862017c0b7005e02ca2c2cc4f0332314215ac585056a291a505c9c5096e26aa16dca3905b62a441fa48d98a9223644834a099456182c35b866a93e737fc706496f92de19a24b1c20f0412258a4f7cc4f0d6231424d0c9a10b0127a646589e88b0f36cc2c38db493db25b44a849eb945e182c39b85fc93d31dcc3b649e7841e0824515896d0645278e149828d054527860d581ad0545276e10d81fc93ab082409681fc93a736346ca49cd989e1ab462849cb9472382c28888211c1e387449549c799fe095c68049c593be12f451c49b59baa0e146eb49b399fe1dfc68043fb87fa0fea0e3c843038e20e24d8c77d11c526be64e8707193d26b610682071489180e301860093571c3457587489343054c34c499d956a1daa4cdc611145517ee1048a2b041e17ec517499980f2168405949978c020a924cac227017d264e6cc898f9b5636fa038c0710ecd17e66df8dcc82bb03f4077815d0bf12626113897f828e07e24bec04d10f1097e12f824092f7088c27c4979813629124bac37106b5059e33281670cd525c6315895086970d2c4b7cabd0b7d258e515854912da1a8c2df495d9c0224f67078e1c926b0e441ac492f86720a9a495c83b0a3a142c3de837501120e7a1fdc3fb148915fe104857e889f113c51c492785260a341f8491d92da18fc4c3895292230d7c54b835a921b31fc6494907946615244b689038d162b4c3ad49018b2e1b6247fc13d0cd123f62cf882891f7182c388444f87f6113c1fa48ab945228cc2a3868b115605c455b85b891f3164c36c48f786e20d7a46ec1f914f207fa46dc5490d1623660bc85be8a7b14f416648d3946625943be81698ebe05a43b84531946e0f9c1f2859f0a6123461f282a90ef21e12467c4390c59232651b877d13a2168a463ca330a9625dc3af444b889610b2462ca291126152c51485a10e7a175a45ec207043207fa45cca3705520f942cf87849167088c05f44af93a612bc51b48ab82e205a42ec41d38e22074c2fe48a9946e274434848a7854a19341664859835e2162328c54105991936328864d054904de09b82a2914b191c32182a49147150c166489987520e9c15143bd919e28ec1de88c5147110f651b859713a2) (q (ReplayFast.packedGroup 6 0x257440d4a9b9aba2a6a237ca3b0ffa11ba5e4c04f13292f1e51d8a05100e1ce25e2c7330e55102e204840b054d1c1e3838a2e978728b430d86a90d312f0662786bf18a12cfe4d78a2e956f32a463b865e956b059c59f866a85e7385c70c8919156d044e6b18d6502260bca336c66d156a19aa5dfc3db01f703ec5174b0f81fa045c46841cb961e28da034ca310446072c03481c4961f2c3c1f3431b863628e202ec05d03952eee009800f07d12ee60a48536976f02045304bb58b56162a5d9c95f1306256a5d8c6c90d960a925d7cd630b5a35925d6ca3508be013c16c4bab84462372239ca3908be11ca5d2ca3b10221ce25d1c4af094e1d1a23dca2d0442051c23d4ba1945217ac2a385d4973f178c2f4853481470e44025802b0146030a3a2ccc704263312171c74505c629fc62242e385c6317253fcc4f18a230f453f8c3a956f385c55b8e1888c3118451a4b9d945e27043884b9b8b8e19423e5c7cb132d0f6651786c71386168407d87330e210cbe27482fd12e902560b782a8811b09441ec407d80fa02341974091812a02441974473947212dc2394b998f5e14f25cbc7ad115a261c4b2895a972704fc52d4b91946a013c1c882d8971f065c0c98a44971b165436c487190e203ac1ad4ac792b22b1c4a74b6f945e270c39e86c916dd2e2e6cc8e1d171336ac7078dbf16d22c4a5c3cc29074228ac62c8c5b0b0a30ec1a2454d841207f62a681fc970b240c5194b838722278c043411b8ee6046c3b64447901a111a5acc2ef0619295e1f282a90f1a210a4d9c1c916b11f663ec8c8b192d207643f87fd10ed1fb63db8950839317640e485d68eff06bc551467b9ac635943f68a32805b00b451582ab00560a9401d8a568c6f18dc51c43bf877e19ea1bfc3bf10390d1e1a3837e86870d0c62e474585c6317a33dc77f0cf50e763bf8e0287370e6c4d9839d1a991d061cd8d4888cf0e6c6a343bb9b9e0eea230c4611472261c2338a2c897b12f4518446188c228d2109c741145e1d141098a288e8328ac3a08a2e9673037459c429581b60a525b8c987117e2932442c885145d292614682fb14912b164498b7090af13dc42b442f896e10ba4cdca3113be2714562420f8412083c4cd866a96d70824107899b0cc92d1e1d38a4893d31eac4f4485989da2162030ca39096e0182580c28f16d522ee0248b46880f204c45d44059c2e38642028406956f105c5804903956e28da1f7c9031465024e51c808b01260fba321c6c30c0e190c3004b81836204f439081f8867701e419d43a18c520e825bfc08101892df636586c916f71edc3da82a496f3277c3874b7792da099a5bac9c30e192dce36386e896e316843be89d110512dbe303871096db1df45194621945e168439e862096d70edc51e4b699b9a0eea5b3ca3b119a11c25b2c3bd117e124a5b1c04d00552d86519896d0a961d7a5afc8b5137e1c3a5aec89914920a8a5adc54b14652d6613382a896af0e3c2738362935726ac51d475d939e1d725aac16f024e1a6a5a9c3dd07c603ec2c1866496a306bc5104b4f87620ecc1514b4d87220d925a5c22307220312463c77d118d1f1e3e3881c96931eb45194b47825e00b25a2c58914710bde17a82f714892d0e1bb883b0ac6161461d433f867e19dc51b4a61818a29840644ae39b760e565718dc907292d06027846894371a8c50d4b3f846a0aa219fcdb3067e36d259ecbcd01b22f2a2fccdab0bf20eea59dc5110a6a28e217bcd6305ee359259cc5d30eee1db217acd651ac60bd451a42f785ee28d259bca4508a2065c21f456f8f5e15ba59ac5cf0b9a159a599c6591186253a598c0d50bce28a2257c4af145d2cbe51c8401020e0b6a596c22301892cae09a813905452ca64c382c9129d0a561e5890081d70a5451a40e787f6039c07585b2964f324c6534aa99456152c554436994522ea41b44b258a3a25763bf895c9647387428e4b2180ae216a58fc2ed0f6a1db21f6c1df03aa2912047c3ed011e0fd258ec983131618c258dc80510120a9250ec43514392c6651789c30b3e17d22ddc9df0b7518f631e8b178a7e0b32203c40714892a2e51488870a961762269cc9d0e0e327a130c26109a5184e21b8a8a81f703ec3098a2a9603100c20a8a39054e245c5804b159b7e38746e68e0f07762c4e3bf8e009623043416d4b0f8b3a0aa2485ca3908ae0fd2204c409121628e2586c5cf0b9a0a92561c0851071299651b833114ca0caa3ccc04f0a5d15d651c879b15861e6228bca2d0aea28d4516804708b60b7401c85169617011406342df8e6616842eb407980f20b7a584c6c7138626da583c6c7145d2c163b98a329607270c3884b0180060aa210ac2150d2d2bfe3c7876c8a131e3c2848a3495fb27044db4afb810a23e245dc8bb15f11e463c787908aeb013c2ba4af98f5222323c8c79107d92bde4c38af58f5a2932579c7a90ed909261248a2e95e308ac18648af915e2a2e4ef89b694a322bc50c42498d8e188202bc0c300ae02fa0c0c1230492060250cc9df09c226da508c37106022442217ca3b138a201c38641b1836228c20d4c42f0895069e6278c51034e06a41534a0381a2034c522410182021da24e5ca2b0c22259c33242639476129c131492b9c16208440f850b1256383c70e851d0f7a02245018a8a84c3098451a436994d20da24dac3c712e9) (ReplayFast.packedGroup 6 0x252c395448b946a28ec210848b0fe2108c1c888f685830b045df448b946228d451988931826303c51d841f0832108c21284210c5a28b451785a10ca2122c60a8a5b07d206cc5f84c158832107c51785a10e66224c17e88c9177e108c210862d145a194c2128a731472305425786ed07b603dc1f482ab009600ac2a78c24982b0bf451785a10e66224c10f871104d20b842e385c30ace3052245cc0f182628cc4498423083e1064210862d145a28bc2d08651091606bc51d448b884228ec5798a2f0b421ccc20f84231126124c2578c1f0a8e2fc42d087330916308a615ca3b09362a0c2494c258bae15ec27185670c3a1802611c39106b1194639986530d862fd427185410ca217842eb8051184303541c880c6983f087c1f3450d84d2143260ec26905c1305e1c883589827304c51c8945181e28ec20f8419084610942108461146a18b45168a2f0e66168460e82fd1466224c3d888c917ea2efc60d8c16983b108425f8a32983728e430d82370a49306651c861b1212149260bcc15035e2c3c5f886d70f86175c0b188b8982b0e4417e873309c60abc30e83e915ae296c02586ed0056031c298854f0bda1752609c4551469303e20c841f084a10842118a3514e628e460788c115fe1dcc5194c11810203023b4c0f70ed1303e06e80ed17f228ca5dfc6f70a3212bc5df4c0d81f61c424bcca070b961caa04ec3df12f20f6c04e83de863f0e141808b951a9e0c7a547c7d50f7e2a3a605ca4f1471102e20582b11245302645f86a497ff1a0c1a34bdf92ca22d44a84b2d8a920aa2594c8b515112b6651d87fd16e91f563ea8a391cc6279473247d59cc612f473243019af20c046bc87f91af50c0651b83011af519061c28c710fa916de64c864087270e4411188b300960a8c4f085b6871716cc02b838b07260fea55ec59b154b14341eb4a25822212f447a82da8f331e6451a43d788622acc1eb49a58722021a1a9c1dd146105c6519835302e22b643b542e18dd61b5c2eb816305c116be32b81331459143638882e10ded13ce07b886087c328dc3f888830f010f0e51b87790da90e1663281b118cd0d066458c9715790cee51d84a705fa124a129ca3b09d20bf4131424f94762a94248424d870a28ca01ac035054d07a67068dbb17bd05fe51c81e9146e05fc5ff8253146206c412681170f1a1fd41a08843107a1e0c1be85af0732021451483c306761b1c6038b2d154602a451a835d01d60a442868a3283d305fc51c824f130e28940f484f314662fe41f089a5101a2ca21f0c17f049e28e44c38a2503d228cc5fc803114560f842798a3115a21c3a1f0c24d07c113ce1268a3b07c1093e126824f14760f82127cbff14721e346048253049e204417e88430e1e0e642798086849f13c45ff824d049e05fc604835907320d6c51989751452227460580cb0a822fe43b54c0b84a628e43c6884309c207a44c38a2498130a4451a417f84a605fc51c4c0789ee13b43874b259b7e2c92602cb131c1d2ffe1268bff14760f82018c96d0061300e503813f8ca61a9209bc13f026d05fe3c6817e98031d343114bff93fe201c126870f07c1093e127826d0ae92ff65ca86bb1456069c59e8b4297ef32740ec8c9e953b04b41048a9c964f077463b8c9f18fe2c9a568c1b115a213dc5f9c22311b92fc6111813b041213ac101425384a609bc2ba497f89e225fa5f7c39106b92e061c8836093532e545de8a6906ed1db61528b1b0ed90d061a0883c91ef0c2c1ac4363910e22741b146d1972a2fca135cc8119262ada126c24d04d615d21f0ca31036228e45fb83e10aea13b41378987144a07a4519817f17f228e4519850d930e088c5c086a512aa1c944b688dd14550f865198bf70aea09bc5178a3107c213a451b850d0fe20c2c3688359072228d2405c4671ab51b5651b88930b4217da368c2911469143651b884317de15641cc889506ba0a4451a43e18aea09b41378a3311ee0f844d4880b09d22bca1f0c57504da045c51c80fd10fa09bc0bf8a33100a2ff45f88a290f5e0aac0658917107a0d0428686d509d2261c16486d1094e0eac3638a0715e629344ad83c51456160c07b83e08da31dfc0d882090da228ac4d38b7091ef13a417e8af313521b1c4218399036223dc1118a2906be23741ac889d145603ac4ce4af3894e0eac1318a83093520164028af297fb28e415281e9130e2892592cb6916492fee50180c6834b0dc41af417f834a05fc41e4bf98f561ec41524bf78f1a28e2552caa5092d2fd636186c505492fce5de82be97e328cc2a087af110e1daa5f7ca3710fe15625f6c95715b625525f5c987115a25523e1c7c30f8a175a56bc6590c0114962928ad70f112fa60a1814b07d12f9e1c4836b06b92f962e4865097c70d1c6538cb897c3123c24381fa80d701ac1534bdf872a37fa5eccbd90e712f7607b83da8f47012c51a4745946e16845ed410d821a1e8a1a3c745068d188e3a2862286db1d141b647db8e8a1f6a18bc745062d0c7e3a2831e97b728dc4e185a297b32b3c3874bd781aa03121a6ce0914720e74707834d104e37fc40d8dfd0b1238725b7ca2f0b422dba5eac22103f10126024802a87f3043c1fc4bd3809a290a5e8c54b14552f3e51488930a96175a4aeca3b13861fd43a447e39a86357454d87df1b0a1f8c6cc87e71b561f1c6df882116d2)))) (q (q (ReplayFast.packedGroup 6 0x2724523441f8722296c20cc3e906b10b4e1698240865f135c19781af14610cbe51880b114520cbc5f884d6865f28c40588a2909ae108c19784f9145a194c20f8419084222740588a29084610841bd835d072228d244ec89d042628bc5198a1f12c614c425783cd13a202ac25883e3013626b45f38a34913b1084212822304051ece45f8a0113be2c223bdc7a70f651c8e3b98afe89f328c4210842509ae088c27c46dd854a150c33246219096240a30fc77b11c518364ff846e8beb28ec4e18b7289af28e451d88bf13be135c5008b09145d135e5188a3b1472277c45f84d7084a108411181f88a8b0f3c06344d783622574517447f810e2e12058c0b108aa28d2058c47f147602c40d78a3086a728ec17e8af285c328bc4e8861e816302c4516845b146905fe64e8353193d02c60bf86210b86171c51c8567145e0b8451580b10fe60f2c5fa83d98c3a11aa058ca31083e11fc0bf86210b961084211841905c228ac21284d70c1a0cec51785a112521c8c38e8223040602c422d8a34816328bc2d08bbf146a28ac32485a108c217d42de80b10dba15141ec85d48dbb16841f386ed095628ca310c47f0842109451d897b14611836515863f145e272c5ad45f5912628ca23fc17f05c228ac20f8419084610845178b6f0b421cf42fa8ae10b8e0924558847f184628d22fac5f508aa28d22fac2e1145610843fa8a39117e28bc4e1873d083e106421289df0c1a07e40d886210dba17d43a44885945e1cf447d860f910a0aa2306c223146111fe51789c30e7a280436386e90dba11f41ed417f82fe220c211889d084216f451a41f3844607e20bfc2e1145605fc39e8a2e82ff05fc0d881f30fea0b84515841f083228bc31086dd13860f6c23f89ab13be28e422a8a348beb11fc1ed417f85c228ac0bf873d145d05fe30681f30fea0b84515841f083210942108461145e16844e1817f08b628d20bfca2d0c7e05fc22a8a3482ff28e462488bf13be2584623831907b62d6c07d86dd0bc2183c2fa817f18692abe515854b12da1482306c1f30fea0b845158423084a1084230860d155e28b46068a2f0b42270c62184551469310e51c8c49117e277c4b0870f13fe25d45ad85d6981b0b8451584250842084c39a81fa955f116c51a460d83e61fd41708a2b083e1064212842108c21834516863f145e168439e89c3155e115451a4aaf9892258462384a707b603ec2418a328c1b116c51a41f385c228ac0f9873d145d169e1f183df095e30320f9ca3103e606bc51d41f39886108c21081f3113a16f451a41f385c22abc3068a2f0b4228ec20f8419084a108423081f308b628d20f9c5a706160bf40f9892912c2122c07d8a2b0c7e120c51945a785c22abc3068a2f0b42310c51d841f084610842308493095e0cec62485a714692586515863f0f020f9c42288490a8a1a8c2f0896112d617a41ec8a4704521d440fc4929945618fc517841f083211841918c49125212bc17583e28b4f28ac31f85a70d4625b451945a78b42169c1f34c49945618fc51783230c1624a460d85f4988f28ac31f8a2f0c22120c5194aaf945a116c51a49098e06291a306c455146917de3be85f68b4f0e4447b42eb9472186c48c852483e728e4515863f12ce2abc45685a707ca28e451589090c1a14940f982ea988728ec6218421146210944bd46a394561a8c2a285be988728c43f88a35110628bc2d082e114561cd451d841f0832108422d8a2d035e0cec51984ab147e152c4b680fb161e297c24581ca922f1e343cac9170f2931063f387c6987f172c4bd4c2f987630bc516443182c610c2617caef185d308e2e58c2298732274441835c986f086410146518b42194261ac1d7055130ce1a982a6985f158c5388b429523353c6a28d57152130b63be85a28d5b1ab435882a8842b08cc10a4c25938a12dc3874695993a329a1ecc12702de1a52170c2e1184a0f6461787f5185a28d2618c2b1055125164a2894b0dd130be4e18a2e985b1094210841f084610645398a390362277c4d542e185c2108446e82231461309621082e1084a25ec5184c0b8d921b2c5604bfd84be1e4a5cac7f50f1e27a224ec4b10939286609385d4922b243c48a8a4693b717242a085d6928f00ac1f44847922e0aa23f1c20513b51ef63de8088893f28ec24f84b10f3d1f5624f84a31489122e25789d107b50f6621082e1147610944bd8a3085c3106420f848b07b21f5417087f50b86171c5008a2f0d8e184c51c845514691f5625789bf07b50b862458a2f14661fd439986c70832107c2d082c113861c4444987d504120b843bc884710511f563ea87330d8e28042128421146216940d785db1472115451a47d593861b1c500841f0832108c2128421128e194c32d8659145a28646054385870a2ff21b4cb9506d10c0618087d50fc50d363ea834c96870e145ca8b4292571f544954311972a0e141884aa1870a2e54550481b8faa206a3d9c3010f650b1e5ca8385058d1f9618087e48a5b0c0429642c5972a0b12304cb95070a1822577cb9515dd199e5ca83850ccd2bb65ca838515d920ee5ca838510750dde5ca8376857f2e5415f4563870a158a3ebc3850fad002e1c2800b18e63222285c7d50a1502263ea8088982b0c046c14c13870a31c2607c38518dd25361808d849193224c2a785d68ca3224c464462d929a) (q (ReplayFast.packedGroup 6 0x30a521ca291126168416f86d70a8e1f4c1f28785105227242be8391018e0b4404346cf8766278c367490f95a21c4c060483395a228cc3d587b110662fd4517483388c22b4451980c11066243c5218a2e958b28e430c8525045a2b5a521c7b10f560a945008a3b09ee28a44498a390e66168416f84f90f86151c1f2878505fa12fa487ca3514c628a45c68a31010a0e4445948338f621eac4198bf5145d20ce5188a2d140213dc51a8a2b145e1ec43d580eb147628a44498a390e66168416f86d70f86151c4878547158a16843998a3b11260ab448086cf0a1a30ac1f182fd1065243e15284f907ca1e1417e84be90670bac46846cf969e08ee0258a42818328d45198ad11472118411d8a630d9e28d451580c1146a28ac6678a2e8183030451746cf9476176c45f8b9509ad08ee5688a331452224c51c8461145a194c35283bd117e230451d86cf08c228ac51c8ad1146628b432986a5117e22b446088c3077a28bc5148bf9146216543d88a3b0ca6224c51c87430e660b7c36b8bf511f224040d787c30a8e1cac276823b0ea20cec46885a30f0a186c2578833106a18c43ce890f07c51b3e4a9858312d2257c51787330b420b7c36b85410fa628c45fa81af09da0b04395833b04861d4466544d78d9e0be434e40c19452224c39985a105be1b5c4648541018223042b38bf511f228c4042839111650306599813f0d3a1c8c65685af17ea0ab447c8a31010a135c0604ccf8f621eac51488930e66168436b8bf5119233442b388f9146202146674cd18f621eac5fa80eb027e1a742d782f9055a23e451880850181333e1c888b2818308841c880490d7a030460881cd169e037c63682a70546333612c8240999718c43c24cc9879e030a663cc2d1c390d36728834c998b04bc09582a295db2bb431144118822103c1534c2d985a385a608c0d9182107361848cc480b3071402c81cc998b0fa45a78c6c920316ac4804cc3994e2ffa1cacc8b04d50d366d68dbf16d20efc1a683951b7633066d08da8971720846b8881b129a2e2a65ec2c7068d32ee15783e9049d32e60d782230c691d6638082a885bf0b7c51445698ad21d6265bc5c50b920a9265ac371078e2442568ca2f196a28e44ef88bf196e28ac4e1895d0e1e2b445184cb7945629645184909993a327c2f78908996b28ac51d8a59146132ce27681b7124e32be1f483588c0b20843024cad97f21c8c1524743912625a43a14c19969e30aa562cc1907ca2b12651ca3b094e30ac65183da8ac7158c3124ca5844606bc46e475d98ee2bb23a1c7430eb9328e07b83c4937727c44dd870e99432ec44ae4a5989da296264dce1d13de185252cc1af17e5264e4a6899316d105b651583c907a205ae0b68a5902d532665c38c0e992b35bc60a4c9194760bb46384c8f8b660b6a646c3bd074a31c2644cb2b0de1321e2e68b7a98fb076c414460f945e09a4605821f0c1d31ee15189e115bd114e4f889690e86114a593c563000a2c9c0d34a6d979a037c5e543e387c629b41ee44a3895e129c2d142118886128c1bc821109fd31e61d98b4f13c621e2279c12b09e5135e14984d713c5258e5e580e112c5143625784a70a1931d62b3869c98e72e341524c71947628042fa4c6f89ee13b437489c31475317615981129867317431146159c2e386429a8417082a18525f5c96517d5135e5a784d683b3327464f81d9186531b609584d68e9b08ac05f42f585ea188c1f6874c98d728ec0d784ed049d31866458ca7156e31842694c69991630a45158ca7156e26bc0c38b4298cf10541f141dd993a327c26981dd03b21982632c39d1c1d318e102820298bb19ec3a64385974e30a462e8563000a0e12630c9ef0ac510c621885d681d303a40734a8785262a1a62fccbd06d90c06728830098b331646074c5d974e28a46148a2b0ac62d0c4e6818698af04d40864c5584460802629c5b118a131366b68c14989728ec4e186cb0dd1310e6538c4298930d142b14c479b2a36a2621cd5719720d1c6a14c3592aa2b2c4ac496192ca22b44b08acb12a930b62d28e18981b2ffc18047fb8ff636fc3e38b690dc51fae088818c8d27158c640467b8ac6197a1e0cd631aca19ec3f58a4681130f043498088977f35146ab4b999ada30546ca4b85952230525b9c9bf185914a629489b696df313c62881a705621ab25adc005030d272e5898e5113952bce65c834694b7158c6408c929397383c70e851d151d11be51d8bb108dd258e0718a4492c322b4544493d8cce188a494c37f07761b8e4108b130c0b24f440d45a5882a105c153440b9c2e102c70c450f84de1562193c32708b628d227cc6050c322b5a26bc1b309e50cbe30587310a4219ac2a1823317ea1462057c0c7017e02bc501432789ae0c9c0d78a30864f02c451484d7065e0c9a245c55d17311086257848b092603dc1f4432f97e228c2193c4d7064e06bc5184327865e28cc3d6887f09f2281c51c8a2d08c228ac5268b35084a10844608b7112da194c0588a2904a60c9c5178731143e16942878a2a8b4b159c5fa83210b2e16942d58b0f12c60aa2193c32f14661eb45168a3909f2281c5158b710ca6094c43f8461149a2cd42128421118202c451483271462281c515896d0ca628bc398888917ea088c101854312c6199437185308a1f150c28788a291f721fc3d68876913b) (ReplayFast.packedGroup 6 0x159c656426b940e1eb459a85cf0b9a2ccc6564241947622fc20f41a585fa069211dc1af1911027606880d3140602741e74045946228e411d88bf145628ec0228859018102ae17c8bf912a502763ea840f07c501160228a2e8137280c062404595a228b43298a39047622fc51d88ad077a28d451980c11456026c50384f7127e02745688a39047622fc51d88ad0182026c27b8a071b8e37f451a867718520b941718c130c82389405e86c5052a02145de8a31191629a415f85e907ce34e45c38ba90622362c607826b190a0d0465f87d90fb60db43ee846718ee011204ec56705560da451882eb07ce090404c8307015d026624f839114760bac108809d013212441ac80ab05a22fea15cc0cf161502be1048c8881372b445168653147208ec45f8e51147622b46fe88c111860ef451a8a33018219dc61482e505c6304c3208a2b08c23894057856717f20aac1b489530b0625a44af8c7719061f64518809b047628e445f84ed1475026e6518d8b177a29a41c882bf170e303c63f85b70fb60904210809b1b422b3415c8c8b17520c4432f826b197e0db41cd82d707ca14c4481887f15a61b4c3e7859f05d6278c15480f70f1a1e541ef409b84120e4451d8211068e28ec21082091946084443f8531069a21fc43b88a1145a02ac209809b0e9e0b1c20d409b90fe21dc4508209145a1cac5e187330c62026a1a6c24f06120c1c644434785d602741838c8885af30ec5168d4f1c1228e408a8b3f139a14d43418667068e188c3a08d451522356c54d8c150fbe25346cd8d950a5a1fa46d58da91b7e36ec4944241872228ec0da81b315060fa44f182a309361b4c12084af0a620b5c12c82b30a890b1e3188705058d0ae644987130709026e396887f10ee106c15c89d91392026c48185310dce0b1e48987968137129c1f1809b140602d4063803b00a2229a057cad1145a194c51c823b117e28ec45683bd146a28cc0608a2b08c20ab41048a3107220b1c1a68a2b01822b445198a3504760ef451c88ad117e1b1405e8295010a28c416383910b2e28ec230887f0f5a21dc4a9882f0b0606bc51d8211093e0cec3c084af08421e8c1f1809b015d0d36543834d150e082425f830707d206cc644434d92a6160c1b581b306990dae51d8211013a0c1c644434d93c632ba163c4ed147508ee517846114722b44519823b09ae13dc5658a071402107c51a80c1145628c417582d3058e28b2175c391061206d43d0891106b2028416880c6858f118451c8ad11466030420f839114560b1c0d989e306b22a1c1f442c788c228e45688a33058e030420f83e7145608445438b4f069a30d42c18421013a0fa415780f7195a0f7c175836907ca14c44818ad30f9e167c48b82a886d3157429e409d87222444127835906d602ac16889e3018e03dc068809c85a7298c63c8c6d13c621e40e682a305a60d621a6ca3901d62fe4157861d19760fa4151841317f90b1e4b0851b17f108ee568823b0d8a28ba11dca2f017a2b4426b8a071b8e280451984f718520b9417186411826118451c841f04760da45c38c0f190a1f645d48a35018219dc5158e250b2e0a540428bbd1462322c1a08a6907222d0c13587db07ce34e465f8d8b0fba0db4233850d1bfa31dc022cd4f1ab61f7c2968a35072229a45de8e511c1228e46d087e711661f1c1658a63008a358c5168c3b1ae225346cc834d1b5636546df8c1516d235b45898d571c1e350c41383471036326c163450d92c222a4075835c89af11845688a330d3a1c842308a3915a228cc34e865b064a04fc5168a3514c628bc14a80850a1a28c220fca3b14022e5426b85da84772b4411d8725047611845688a330e421a721c2c5411736178402880d5018d08ee2308ad11466030451a8a31147228ac2f18a0713ee2b2c4fe84f70bd20e141578ac504762b443998a2e84770f9c11d80eb097e107c1848307165508ee61a895f0e2628bc4498b0f047617842a3889c870b224c5fc8cad0a822e6c02883850722031c06a85e10b4228ba44ec7d311711c4e2d08a2e8bd313dc5038a35171a02141c88b4b015a0d7416888b28bc7118409f869d145a0c945318b8d010a14361c8874c847708ec2f585e9148e18c44e4890287cf0bf41b88910870b1ccc51743258cb2196c65640c194662b4451c8461145203042e185c70ace32b432c87290d390b065c181b505fa2e0c4888083064a1d9a11dc5a1112623441f385e30bca22720c1ca290baa2c3c0c140c195a228cc51c82c1118203043678a2e818328e416088ad1bfa230446183bd15a203045038dc71402394451d8a3309ee28d461482e505c619046098ba70da22e1c6078c850fb228a44498e090cee28ac71287131462322c1a087db145e31dc2d082df0dae31fc2a385410a1a324c1528c2b12020bf45de853511a236846c5823b023226bc6368c69145a30ec65f834506da34e41c2839b08ce197c606423b86120fa44f1823a8e2703043898ad09067245470c42c195a2030439282c08d9f28a444982df0a822fd2160ca3308c22b444198c3512be030450384f713fa27dc51a82c1158a28c45218a2e8583243c519846115a220cc61a8a390e46030450084f713fa27dc51a8a31145e257c2c18a3b1452224c2d082df0dae151c2a087d3054a0ab436782c10a1a090c615863105fa1e1256bc04501be))) (q (q (ReplayFast.packedGroup 6 0x23c4544321946628e45178731001228ec079845b1462043c3fa8961138a1d4c200808f1216098412e804f04560f3c06680c70a6616cc3b88399010a020c00184c702960f944b685710c760c8a0f1c595179d02562a585be801300245148735012a0eac22d84e90c92233c0a3842d0b0628cc2a58893155e12ac2bd81e3121e2fe43b987790a42138c3554009812a06c422d8147009e28bc3638a3104560eac2748391035210b424f80c7086a002450142c789d220e2052c3cb058d0256052832114521cd42e581470c9228a444183ab08b613ac467842d0b062d2404a43f192961e62190c04f014a0eac22d84e90c920e444678a2f0e622d0406a8147085a160c519887f0f5a14841198995010a0c841f8830b05fa14c43338abb0ee61de4016854507d21bb415786dc87e30eac27488cf08b610b43248583146621fc39887ad0a420e44533887f0fe20fc2191c323141210fa1f8c5310fca28c2052c3ab09d219244678a33135e13a40a3804f10722fbc1c8830716820294054802b07e126be51487350a96224c5578391135e0c2c17e8a2f0b42060c5a049af87220d621f8c22707e126a61c784b509c9269616e894b81160b62496c3e912291c3e51d86e90e1e06c44cd48db84ba1d4a463c52d0fcd22c612d87648ee304c4360c85b031d15e65c982a285c3165c170455b8e621844335452191b628ca261c7c50cc90e7e458839e81e703cc5008a3a84cf270c29840f3940e03ca04aca2914662f3c2a58a8b0b3a14842df826701290cbe424857882b30cbc51740f3875624044d2894309862694148890108b62fa449686490722013c5f78a310456031c052804907d204240d986c1031e03cc0ac86a701f619ac3988a2e898728a43b884c314521cd41488901129624b432483911872233c519854b09061d7c3b9855b09c5130e5148735052224044a5892d0c920e440278c39119e28cc5e78aaf0b3a130a3b8c771052228e439a830b0c92170c2e388cf1466120c6568607145d1dc651988c5145d15865198893118e28ca004c4b50011130e51984c30ee2241c2b049a5852224041c88358933b09845c84233945e182c33582330a31265e51d86c7138623f2454cc11115115c62b8822b1461264e51c810f1215258e0cf82a68af321141f285490af1258651d86c716e9066e0cd8a448b7728ec3fa85ba921f28cc449890e92272d7c51d46678a620f94333414b8296244a4acc99d1465253635a8630926b1a9c3354929820a242a48bc105031d15e62bc85be8ebb173c2e6875c90730a4449a47618ec205e433443f9896e0fe2173c3a118b20b9c26b406780ce332230cc261107103360668bb6880328e4082840105b5180e30c8602922b0e441ac491382860a8a487ca330a9625b45fc875e920313bc5008a3a91fb1c3457486e88fbb329c1b6441185f231d2094c129054d037e5e68bcb01be2cf420887dc9193280446588cd01551c4e23387128e5b28a42e3872c9153037c15348978da2225a2ecc5470bb1229e5148ba91351227656e86d4864f35c42924045864e011244bc3a118b122165b6875e8563044c1588bae8e8b2fe43a241cb83961de41be474592b2145432a82ec8703224c3a242e987020ba243cc7ad140e254a413c73312f1206e4108d95103636b458a47958f2a28ba3f2c4af138630aa180c46706011f764b18bcc8fb7274431047d5991632f2310c59f0c411f3e6dd83ba8f5f1d046ad47a99ae2264a3d1cdbd07751e8662e8bae836b06d43d047958b421ccc10f478d909623f23bbc64d132d1d7644b8af905491d2e5e6857d17951aae0e482a8873f1ddc57f437586ea0e7a34ac61b0f39190632086948d531aa43558a468e5b28a4449854105bd1c9655384928e430afc1a247139ab61c166b8850c8e070fa420e463581061d9a1f8c3f10c691b9e69c86828dcb36b46df46ad94de3132341c627192a353c3d343d5836a0f52333cabb0f09194602880c287ab28c411583d48c83322c5188c61164e2ada311c11501de072a2f4cc53189d178e64e8c9f0bde1c0c20d455d989e1ab4628454585520f943c3453d946e1b9460e40a38526028a08dc7a901da046a06ec0d701ba2c7a27cc8c30d8613e21cdc7db07350c5e18b839a8a6b1f6c3ee450b862e1f721c0c50b07010dd628583748a4b25343f2451b929a366a286c94d1b310d0e1a18c1285c70b8c609436d997e0db226bcc5b181d09a6134888489ab2a94514449b87c62d4a228cca1147510865678c0a883f26ec51d441396e628da207c9db14510f5e2e589a4870b06bc5f8436b919228a21a6c119161d0d1e06b8b38852b02f414a4329874604c421c8a4e864b084c3a54311876631b2108c4d504210bae3288a3684d70f5c51442418f5e2f920b8c5251471058e0b1817081830e9c524409d900227a204cc0510651011651a8a2f008a2b4404e8a2b0182118451c8a3304d6090451887b112c20aac3d984ed05d62d3c04c42d38eba188a168cdab1649027656880450e52118451c8ad114660b445178461146628ac56880c114720904022826b146228d41568311013a1a741de87b3013211845198ad1147213b41204099841206bc6448307013102761c886530b5e28b4115845114c6119416986bd018631e426a809c8623118445687270d390b5e1b888a885a3159c192869c858f) (ReplayFast.packedGroup 6 0x76c4818857145200ec1898a1300820924552897503fa19742158514850b00ec30885fb13321bd2140c27b04da0a0c11b87590bfd09c64e087f51466158414e877d0c2222d447188d3110a25641368271046e0aa42cf8c7c84e31df44e08611116a238c3fa828100f228a414284f504e2164227ac5fb14250a164e082850efa184445a88e304da1fd4140859f0552247c13d8a470efa270430888b511c609b44f582a8853b22d44fc89b70dd20a745188a890d5e256c27a84e9177228b2142c5a9050a1e92140c27b10521bf414082710875292e515854b149526a62698a3100062fdc1534459844a11644d44b2d94562cb43a34b878fea284451b469592321a523c3c59f0f0d145e28b8a34918323043914a638f5a2de2036c0eb0f5a16f451a403580da00d20c6ca2d0316298c0c64b798c92281c5414b758c56159c5f64b738d6e30c40d34ac98c9218fc09e8bd5145925be31f88bf130e255a27fc20d09fd10760d886c7083904e609c854c808722d40214747945618fc50d896e898b1b7c001892e819f28bc4e185a10ded02be4f080ae80cb2f74151404393822b92019c1950086033c01984c500c90eb615183ad0ed116d612585b488f312bc23c87468f0728cc43f88848a8b16bc2308ac90a8903ce51d84a7074a03ca1bec78306fa01e405940b9945202dc05c803b16d52db651c84b7074a2cba5afc967041d14e6595853896bb2b5429b448d836212325a9c21705512b3e4ef8815159e1ce2246c48d0e712d261488adc8e4b191c451449794761c9424b4b43973e20ca585ca2b114a199257eca0105da27b2576c00914552b7617e8a08958f08ac027818e958728ec27085da95431b4456e4a7d95422d0c51549e588c2115456344bd897a279451c45e18a961cd42f0461d819618721a1c343189e0b8c1728c29184e29f4628432f865e28aa29ec6ed0a791dde065877682b3056451541cb946e224c0e546678cce28da521ccbd107720ec5214aad90762b0a119c233145514862908a2a8ae315c4516498d81da2c2a3f9c0bd15f91f361d583bd074a2ab401842498f9a09222a2c545145918863108a3687030e0451b47db8fb628da311c1170c451c8e3f987228f671fd43d9449188c22632132ca3b04ca1242572ca3b0e8e2b94374497d860a2bb2454c2291151204e149897c88a726f4229411b81ae046a06ec81301b924be4978db285cf0b9c64c481596f228ea012c0d701da28ec4ef80248033006400a81a68037007c00d81a680c328e41d2806082f704440bd86968c67205447c45298c6614a259fc6330e192ce6146829313c20a344f18b2b02192cce4b6863f0a29242e45a8ae68b1b16344854b278a0a184a1ddc3bb1b7636f433b8d8d0f712c9615986de95bb30bc56e406b8316009c03548fd91fa28ea46ac9df10851e26109873503fd187651c861d0eee23543c44a75917e0bb451c82ab16b929261c88a4887ef28e41fb8a7507e52c7e1488af4962313a437dc3ab119d148e515896d0a96148a2b4c6fb0ad202620ccc19903152c2e515862b12da2c2a35fc6bf0b7d2c3e1b78367171d02362d2808d054d24be6da833f125d155e0988a2a8657155c51c40e9809a056c19540e7946a0a4458740e581ce03a407285b2961f116c5c84b0b8c0e2aa2048c4f101212c0e1c8804f00ad0d1e1d184f105220d1a048c291182d01f6048807d07e5068e0ca81a295fb1ec417c8b9a95d32ba451c40278316009c1864a839506254a348ca77030910f651b843d0b2e1a445f74af586e22e02576c0750369092603c8248809b0a8c56a804d031d2ba612d847293db19244f642e185c228ba573c9650bb92b7661d8a2d1456309c35d8c4895a336d46d987370e7e214a2abc8c3130e155a429c84f10a6291a566ca39096e2c42562c987117e2bd2191ca3906460a9a561ca4315e524a651c82a70b6624a2064cac301912ade3638afc954f08ac0664aa580f22a6e5818a2e8ae7092c1ed4039807215ca2bcc6db0af11dc60818770952310e45ee48af9382201c4574a8f8e9e1d443184a8d88c2115422d87930c3a28b23bbc61d0eed03ce0798a3a951713bc2608a8395ce2542195cad516c5015602a805b065529e6353819f145929be07587ad010d225644a8a3294930a8c025805680a7014c1ac4a438da218a46228c5907291efe28e87be942b28ac31d8a1e94130dc45a649e98d8a1b624edc96712a127661c88bc8907f021441f49c580f201d448149bb99162bb2419c8331c2d1d36041874c82d705ac51549af84a2216a4a5cbbd14d22bba2c5ca29112615ea0e1c1c30b151676514859d098d1efe3df8a8f0f7a24041ba490b8b561b6221eca370ffe10f21bdc37b1519069e6278c51034e28ac35d8a2d142a258a454c085017d220e51d89ff100e176a41cc1b10d8e14e236ec04f044e0e4406146ab9476277c5e3459583622f5451841a3834616fa2a2c195008e0622221c9e117a90b0e22182c28a67088c4f088dc894b0a441eb4347887229e2190cbf9068e0a92004c291001103ce25b84a4801303cc0048a3b145e0c841de87f50be90c860048a3b145e03cc19087f5132d0c8e2d9825b07ed0c865178731064228a42d085330722002451780f308b60c8a299ca33098f28a4449854b0ba90c8e0278a3914761fd44b08a31097a043c11580c70802)) (q (ReplayFast.packedGroup 6 0x11541cb84bb09c925264ff8ac4925b278431a491f94761fd44b0491b86161fd424949139466224c2d8490f8d220c32247c3b5091d0b663e88d3908cd022e230898705de062416c8a2d05ba022c42d4907950628e209cc1390a6523fe5c8808b05b912e609684b88a1f28d41c8850e81cf28d407382910722013c045852e91cb04ec0fe4775945a30ec35d870a8e730d0462f418d945a04b40c6456592ca1dd42b24481897a120439c460d8c1a28ea469cad517a922561bd89108437086c631488d855e2fe2442caa10cbd215e0c68a2c90a7194c4c3895a8edb1e3c3b64817964a24ba201c4031b65205651c825b07fe0fda3efcc8b19250d6e1b8835a8fa31f7c6a78d5a8f97278c56e4419872210623dbc04f08b60b623a4c3910e920c1c2bc43458da20d123d2c2fd0d6d10664f1881308311e0e0278391017d1d861c88cb28a4f0bf42934759945a043c57846418c822bca3a4c84106b105d60ba8b208e17311462c47098fea3092381c4eb12591ba64088807012115661d4810086fb28dc2ac889506f91ade4f18af48d5f01d43b346ab874a2d42331c29114662804330c8bf027d19764ef87f5136d18de10c8225148917ee51b87f10ab116c6519854b16ed158651987ad145628cc4b685608b4b325c655409592da02522c8c7ad15cd15865148a33110e152c55785211365140e5e08b728323259c281418d820606440c64195808e06540c74539959e28ea189c7330625143e51a825d1759011612b80448a1328ac27ac73509e90a161428a2a89eb19244bc410b945a042c22f830c899728ac2a58662894319dc4e9448f947612dc132446d8e0628ea232cbf912a111262328550887b2fe448543d9929e0f64230830c83b70ef435581da885731dc3ea4043808628ea212c46116b1100e4298db487df2fdc33084d287d726e44eb89aa87b3194c4c3894e873f224c2504395804e0a9a190c77317e90c4e2cd826a85cf25dc3088aa885c3148415442d792da298a080c0f502010b3659e86b716b6069a14ecb7114710a1e21b8ace850b152c3324283848a3332140c6c311860f6213fca7d18ee197c36882e7072a28bc5ff8a4302fe134c00281a684f711b44a64275947622fc40a42719462043c31b426f8f6e0b3212aca2f0e620b82124cc51189e327464f817f0e1616c207cc4a70b4a092426580f9054d09261288c66847b20440484151830a0544186423782aa3002107c6ab1471076e1d18a3882ab05fc4d440b39c120fac7054041897a277c127403d94661df43fa8611138222d447180b303621b1c36586c914622fe44878a2902aa08f44e086110fea28cc3be88b511c602cc0d886c70d961b245188155121e28a45fc826104aa08dc01e8261138218443fa8a330efa22d447180b303621b1c36586c9146205545fc878310fe27fc2a485430f1a276c5d880a51246142451c83a307ed00f612486c70d961b245fc8237145228c40d8877d1382184445a88e30fea15242a18bb1014a000451a826f112a22444458911007a084c104820f156a09f4310870916320f9c38085ff099a27e4489403d8c221df44718a39080628a401d81fd0b82284c02081db145a00f43ed837d12aa14e458e8737156909be4e088b50c221df4471823714521fd43c682a9046a2d7c551424996d62a8a11ec3210a862dac551823789e213dc5ef41db94720e8c21283f682ab28cc5fc864b0c7e04f43158321145a098411081f9116a0e7c51c8a350806117c0878765097a301a059ca330efa270430888b511c61fd40ed8857046e02cc31f8949027a28b43748537146102ce51989c103b61fd442b82750c4218443fa8a330efa270445a81db0f561ec451a885711c608dc11e86e90e92277c12487cb1472100c51283a7050e27c413a8a3101660e0451489c1116a238c3ed827b03fa2aac0d68ad4816728b41c08a29042e09ec0fe80b30b3e1fd4519877d070228a413f86111382055409c853282ab01e4519877d02aa205c13782a90a921d820aac1fd0efa16442ac837d1426222c01186690a26278413840b385ae240c438826f165a2cac0aa803d016509ee1098b6b04122ad43e4850e84eb28d41c88a6e84931fd451a885704920e44537424993821fd40758a3510ae10f211ec77d1382184445a88e30fea28d442b8237047a28d41c88a6e847b0e043ed823d049228c211eca29147221f42a48b6b047a11242958270847b08f45fc42718b8228b2124c61113820e9445a877d11c6100c3fa87ab0f6228d4505823d0f96044447282da847b1fd442b80eb138210f211bca350f621eb43d580eb138222d430887f50c9228046388ab713be28e45188403191a2b3451287cb055a2e0c21e41db946627042b08a2904e2225443f88911116076c519827110fe222c448889513821fd42b08a29053a1df430888b511c61f4413d823702f228d412482830bfe28c411e866f0cc619242d788570a99092645a87f50c22270412486110e6e1462124ca4704fe26dc3a48a0109ee24442fd8309060e123c5f0853911fd08de3be861111c609ec1368281046e18442cf86f4846f0aa448f89eb0bfd076e1f78907050a27043fa8a29053a1df430888b511c60a0c11b81db046e00ec45a87f50c2208f4380823f05520954446824905c218aa124cb5f13322e720edca47123609d41548a310b3e) (ReplayFast.packedGroup 6 0x148c2d882a8823f19b4515411d9452093405b411b872226da02fc05f1469042e1f18bd1093503b60928a1880bf13b402f40dd946e216c12888ff06660d2419840c785de1184516818514ee1092033c31113c5017e393805f1452019c1eb8a370f6628ba033c05f14520e442e185c7086e277c07582910cc60a4c1468a2d14662804095804f044e2f7c4a880bf0b06019c15282af0546020c518406781d60a445008a3313da28ac4068aff04ae1c8c0418a3080cb10e409b842c80bf01942748a3505220eac02f8a2d01ee2b7451b405f80ca28d41488067018e28d403284e907ce2fbc1bd823d00be05f45ed8a2e818f22fc4ef89b300ca019c0638a3509d20f9c51b8a3300be2e5427483ab07ce28dc07b8bef06f628cc11e864d054a048c08e811f0ebe1dac49280dd0e362c2451740dd82ba17cc3338a2e818f28d427482af0e9228ac2958a2e80cf031c51585cf0b9a10dc403805f01ba03b403340dd854a14ac51740678b9a019a063c5cf0b9a10dc4038a0500be019451a89b313be261c06380dd0af20abc03340dd886e000415285050eee1874309857301f616d451b89c3145d031e21c83ab09d229cc09b8bbb04ba219c517407f8096031a033cb0d16f62bfa02fc065075628d427489b304ae017c1f382c7047a0a4451b847d177628cc3be877901ee05cc5168a2f146e270c310847680bf28d44ef805f00ce01fc2238391010a28b4027899480ff28d40328067145a13a44d98b0d055e0372033c9df100e017c51985cd0b9e10dc502825700ca0eac08580670b9a173c03289b309d228d4502880700fe1f2c51b410b91aa1e3c58685050eee15cc07d88e107b610e457b8a2a80ff2c1440c8b2680cf17342e7843700ca28d427482af161a1e3c08d8b49146d017e51985cd0b9e10dc403825700ca0eac51a89b302d620ac0a5807f0db62a641478a37055e129c3ae817300be28ac5028af680bf201c41582af0eba0e642e685cf00ca0eac51a8a2d0286089c516804f061a019c085805f02220f7420a8552829705ac432885f073228cc2e685cf086e095c03283ab146a13a44d9814b02d620ac1188a35146617342e78437100e281412b8065075626cc19582af161a1d7408d8a37094e05cc57b8a2a865717342e78437140a019451a89b30af22bdc515414b945a2c44027845b01ee14bc1f88a2b146e19244b684a7029600045dd8b0d0a0a2994301832a829728b422d804f0296089c033432b90aa15b42d685490d1508c62e685cf086e201c502825700ca0eac51a89df00022eec5808b0d0a0a15d43bb86130ae6235c11680fb10320f7451b8a65082e0cda0b5c865073228cc2e685cf086e201c502825700ca0eac51a89b313be05ac1cc8a330b9a173c21b880700ca26cc4ef80010f1e101c08d883d146a02141188a350756095c51b84a702e628ac5028af684632f24516416b961a141415786130ae61b6c46f816b04c208c4516877701f60f6c21c8a2b0a5628ba0b5ca35055e1b6c5028399100e0eac274883d151a02141cb8085146a0e6412b816b17762c041958a2d009e26520b5c14b02d628b21cbc42d0cb2160c429895b145a0bbc4ca42318f6e28d20b9ca910af105ae502813715ee28aa07bc8cf15d9037642083ab0f96233c5768a3680cb019451a40c981860e6406440658e4e0192065c231072e1122032c0cb140222fc03280dd00ca259451940dd92a203ac0c08c87072228cc2438bf906f60dc40be841280cb22fc50080cb0c02287c4d989df00ca032c0758c870722121c1b88a370f6628ba032c951025603dc58680010f1e03740278a2b0b0604ac12b881318f2019207bca1f0c0226cc2c180f7146e1ecc517412b940222fc583857281ef013c5158c790f4a0f9c09580f70ece12243b4816b02e62c0a300ca01117e180407589ed1465180630082d7146518061c8848706e228dc3d98a2e8ae712bc5d1865d146d05464f68a328197287c0278a01117e26cc06580db055e1b3432c8a2708c2261c52189510b0605443d98a2e82a328dc3d284a7145e22bc0a882af13c505462b982af117605422b9ca2b15fa28ca0a8c2a3169e15cc07d860114620444115815094870abc4d98a330f5a1e9451b87b3145d289e07680db019628042088a32943f280445f8a2d027e28ca4e9c4ed07cd121e1b0848706b926ce4d98a370f6628ba4dbc04f0e9926ce4be8a30935f03ac57a8a348ecf28ac07b812b17ba26bc0b547238526278c5a78bdc875b04dc1d6461d81da1b3430e89b680ff03ac36d8a33055e1c8c152407380e601fc17f81ad0ecd154625d85509243088c0664691945a117c08789a90456013c34845f793a217da23bca2b143618ec3988a1f0552152423b88b78b7e03ec2c183da891f123c51d46b18a9216fa0b1ca330a8e058c2ea440b94760bb430644099452152c0e440379c2e38644908409189e314400c8503081628ac3588585145900a60148037018d14ee1e7853a84ab22dc51785d317ea09523d3cc951a9e1e9a4d4ca2d009e117c3ac4387946e1fd41c344739472097423948678f66219c51b43378ada000c5134333866e0ccc5c7499985c61b44314410d93c2043415145b994aa16e24baca2b01ae02f44bb854316152566109873103fd25361c882fd06c921b6075886d06c11c1e08c87068b7b0a442de44e58446))))) (q (q (q (ReplayFast.packedGroup 6 0x14414f8b030c3e28e44ef88bf0f6613b423c8ba501150a7e5188a35145613c40fb819907dd085e23080c7134a0b740818028811728d41c881f709e21374273869d08c2037421f403994620144114868d053e28d430f8a390f6628dc45f8a011466085c02882290d1a0a7c51a861f14721ecc51b88bf13be2804519805f072200e4090865909c20c4404542178bb6009440782f9072200e2045c13300a208a4346861f147228cc39988a900ae030c53789b711f21f2c5c189e305f20c4c443808b0ede1e3c09382a90f36085c3c94039946a187c51c812d00ae29bc4db851707b21a74084846113c600e214fc733146628ac2a5864912da28d4346822900a228c44198a3908be043c0c281a3053e28c451c845f074a12dc0d78270853f20cc51c8a310e6628ac2a5864912da16fc11c8125140228d4028856905420a7c48f8a3712da1924500847b072229bc4a948338e6628ac2a5864912da16fc11c8125140222fc3d98a37146a15a41c882a114de256a200c40106451ad66458c9310660db2248c6b50dbd09de13b8490917722a447c48678f5e14320d3c721191628c463b882b04fe069c33d401997c6006411947bf99161efc51842cd9a86219a0a9c693059a15b2092c153024a16fa2a4c6930a9122be34985628d6b1ad420148979382294230fc10f08be187a43ecb3d022521ee148815090cf173c3a448658c16047a3dfcc77121a1efa42fca3b1562265a423c803132d20ee6458c9314621f741b68019106731dc33d47bf846600645f142859456184414245d990421c143df431396620c4a093c1270bb120ae5de82bf18ee31fc6498a2f04fe330c40cca6d03b901a60d78068884f0ef42d78427129d183661d8a2d0c022bbc30647f398ee31fc3ef402980ae00a21a9c4e906a517ae5cf8b3b0bd620ca286ca950a191efe6d58b150f7d1526649823287c7152452f40818fe214c202eca3101020172133ca3908aa0572107c3bd0746083a053c267146d027e04f80a707c5076e1d581da834f2cf40d34517946a0a4428b47d79456244c17047d59a8617323e8ca2b12da1a8a2c0c0510b0117461528b1b0f1e2be202ec05d14c1047603c85d102391ede27686d08f4b28a4598859b0ba91e765158731142904de51786c7026d1dde600801905a51dae6a286268ed315cc33d8b3d0bd11d9e5d78a328227044c51a475f8e8214923aec3a10eea30a2300cc3b0c011d2628687419a9e355a39cc39105711cbe5178a370b42270c2a385410c1d1c8e02588b283f7084c39881fa8e0f28cc2b7839f05491b6e0a780208c1b1a4c538856c8a9f13ac1d5842c8a1f06c40d7860d145d0a1651589770509004e51a80130022278c287415181d6054226bc54f146511f651c879d08fa211a1d0c3a118b2135c53f83448da3089c0fc461f921e28b2119cc770b72322c33d40ff94f203fc3b141d38466074c154887d0c3d1afe2a486be8d9b13c43254695872228d45168b030a2d192e3258a2e8d1731644e382be8c97066427686450c9622fc27b85df89c214e2243c0eb0f5a0d8223ac87b10ed066651a83910331109633d89c70ae50ede42d82a7033e047a0ccca3109ee22fc4b6896f145a09342af895101d61ec42ef8a3713be121c514854b146a0edc5178bb10e7a08842768ac3080e11d43038198807328b451a8b0305de23fc21282dd00720622336c19f0309121e1b88361090e20442248a2e83330444337812d0331198e2e185d68bbf13dc4b6855f117e25443d88957145e13b445f84f7176231bc2ef8ab111da11d21dbc46108b6255a18dc3b704ba0c6a32fca3908aa0fda32ec9771361160602785808ab7156c515464d8b5a0d02314c01b0561189639e8a4a8c3b0d1433d46138b8a2e32301ca330a96221c34542bf857e316426b8a7f0e4118061188c4509ae1dd4614872085d70bac51b45f79456309c35d889685d71df44e8889d05d50c363eb830c865715e42d687d906820caa138c27114710b1611882c48a1b35cc286451b9ae6146a292cd730a4917ce3a087d08b9f1d046ae446788ce1f422e6c4671ab90db6654836c8b7332a457943438686320a2dac3431909002e1a1800a85c70b8c64145ad85c632122bcc2e3001515d653e86248ae729f432f456d94fa32021d0c6d1074115963688628857f0afc1d043db92ee0f6a19bc115066d10ae41d842a8a7b1bac29e416382c628a2086cb2b0219155e006892c850f0a1c51d417789da25320bac17702e9154e41d87d48a5f18ec3a7872f0e55031e4c380c68a0b1eb44d743af8bee28da080c3af029a04021cfc39f146510964c3842486270c4c514448d900e2e1a23ec695147104ae075812a88ef1fdc5da444997b228ea223c5651465108e2dc8a28882b0ef424644138f56230206bc0d70fe5101e06d898c87e303c438343ef935228e21edc61110fa1df44e888e2872f19244b68a8286930f3429843379436182c3374331988a006462c430d8fb20c3218bc20911c905f64cc8cb102fa321418b834118bd0cae62f8316861b1ce418b428f8c7e09364b6823d93fe1eb44a84231857e18a200cc17f00322f041f7417d801632143ec4173977a29a4162416b8d2228e20aeca39074620520a5c29105ae28ca0a1c0090aad00a601482a6826f28bc2d08a9a825711842118514824728ac5198a290812) (q (ReplayFast.packedGroup 6 0x39c0d781ef02a22d32073ca0707cd031636f86b3092100a601484e9011900a627d8a310456031451a80e70722013c3cc845b00522c0c3b840c5852228d2050c0a1018901c60e6807089f713ec5158009146913ee51b808d05fa04cc51a4131897a18641fb4033826208ac01944df9096167c3ed83af0ff222521eaca31021e0f520bac45f025a013c1c88a3102361a440878b39158e26940ba42958b860a5225ac28d0526135a065c4df096a032a256cb430bca17aa20cca290a8e10620e9c16703a505b66fe853508ce202c2968c4102d90e0e21a84ad070613fa27aca290b9619242b043ad8c8e2c5a0b6cdfd022630b42ec4071874628ac098810f10e628841d6807102d913ce27185e08993002c3ec8c770685068e15288a50a86068c4b185be89132f8c577847b94da11a40ee442586ee109223cc7410a3511a65e685ed179510fe324896b13ee2a0a06ac4ed01a9108e06b8afc883317b421143f1993e0fc464e401d803e007408943d981de03c43b34017822e04643b34015802a005c08943d7946e0f940cc435b94721c341d184bd011d023651d86c701190d4e69c86e70c4e146a14fc5ab0b1e27a2132c52d059a1fa43e3881a84ab2da472886e284531cc436285970de501c6038885a8193280c06441ef877a22d413241db94561cc44ba82548333165c3fb890282670a44504412580b21b0206ac3a507b1015651c805501aa240409284ed01a9049651d87f5132d035606a85c30b8e015451c812514761b1c21b81279476277c4ae41259462014406a8a3300aa28e451a822b0722030c2e5811b0722170c2e38893014a0abc20382c10832278c61188f7060e331409940d581aa28c207cc9c30fea20a206ac0d509e203544808055147200e43998125024e035451c8a3301f22164515412781aa240402a8a33147200e4399872d024e13b406a41279476217c3638126824b28ec42389970d8e200409240f98c9206642768a3a81ab015451a8a390f6628ec06a8859007228e402a8a3300a2104c367872d0f6628ec4ec811b0722021423480f9055e13ec4f1829e81ab015451988930b4228ac46285e100a20e4406a8468834b158c1194165910e225206ece0914721d9c1798b8a80ab28e40b28055146601442788a35120228ec4ef86c70c96176c45f8a2b1022203c406813f08f20be434e81ef03ee13742738b0308c210fc1c880dc82cb13b402a4121946a0e441158067042d036e3d38d94817b31143454055946a015451b8a311472036c05e86c50072174c17e87330b86164c5198391097e04842e186c5055a0592090ca2b09ea048416b854b034a22542eb416586222e0c4048afb13b1049e32c872a811b28040214055811a06c451b86c714760bf419d83b3076228c402a8a35122a0a4c26b408d811a015451b8a33147200e43998a35094a18b40908a3b140222fc012812585f21caa090c291094a13cc1f384c9024e048a046ca35146228e401c8733024228dc02a808d05fa11ea090ca3b140222fc4ef8025174a0be439584e31846046c15789e2811b28cc51c87331456101c4b6864917f204945418a01146228ec25382fd18560ec41d98a35011a0a4c26b408d85fa0f5c1ad822880ab28dc02a86c714760bf451986c30ade28c40d88a3906a6010419d82d7077a28ac601812d011a28d451d8067147628dc17e824f096212d45878488811b281c51c8051031211844a782f90f1e1e4c11587ea80ab28cc51c803900aa13ec41388ad0242174202ac039146a01540ed8291119e142202aca35146628dc51c803900a20b5c41388831456048434282f902920bf4253856700021e3c40289d904ae01545188a350722089c25382fd147206bc2b4806710ae15ac10b8041009200843cd816502c202322a4cc8b0a911a3640981cc8c3f08c432685170b0a28ac613856d1075174e51d8a01158515ae188874d054515a611082028a2f1a4c35a44fb8d86196441344f3852213a437d40398e2a00e226bc11b0545122651d82fd1699121632c8ac2890328dc4498257113a294a23dc067122900fe1c8803f13c50f6617e84a716a10d761e587730ccd0b76626851a807f00fc05f40a7946e1fd405342a18c9225b4500895280731c7c01c40f7852203da14fc05309920d64043835d11ee0c1c51b80ad11f2331439681328453225409140398e3200e2033c11b00cd03e605283cb1719022e51d84a7183100e601c8a3b09da022c3468229028e026651a82910d29022e38e808b146a00e451d809901f228c204cca35146608a41c880511152022c01c868d146228d41c88a3b035e216430f8a39042e1a741de88c3067628dc396809884ef25942e98950826728dc2d08733014a0abc27c83e90306135c02440f982360c444f14099852a0292045ca3514660e4401c8a3b0d1a1ccc0288a2b0a9625b409285bf013215ac4c8808b080e03ac3d687ab17f20d642718593061622a436c408b81160a440048a37094a0bf456e856106b1022e5418953054209da01cc039140228d4519868d04520144518808b0242192432c8a2b09c2187c51c8897146a28041c88a390bb612243248a2b1462121427984e90f6628dc45f848113be04cc32c87170452017408d88a913c623e410b82f917f200043c784fb05461e6c2c1802101f1022e01c8a311466280451a868d0452) (ReplayFast.packedGroup 6 0x182c13d811e87f3047c2df86070a8613821c1cc0507050f266ca83ae8773263c1d642d185a208fa1dbc23f06e90cf66fe8299142e14741148375056f0adc412829b0a22382219acae30a3a37fc50b419b9b6636d4497833d066a066a1d7c2951b521f1c13e83ad90422da41cec265180a0e5e17483839c3a0c6a1adc7c716d20cde4108c050653099470e83750637147411f40c594561b7c0628864858f0e7441142c5873a384214dcb1310450a665898e10852f36b46e042959b561fba13ecdab1b8109de2bc87d88017002c3ec42659c9e207a11fce4f0f7908be728881e845339443de421786f613dc431835e841f2cdc51641ef89be28da0edc8fd06b5074e0668a3480e301c451941b38eda0a920d3cacb0909068e559872e8333177c51d411982320cda0c8c6c5052905ce2938a3a82a70afc0a9416d833228da0b3c7bf145d01a60348a3082bb0eac10741598b8a18ca01ec9670079054626d83828263171c1d64129852e1b6a084c7ff0c25040e18d8a3881bb00a42ba40c789ee21c2014c3a10ad9009609883f4803728c400d8a3b14021b1c11580290f66277c45f85db004a28dc5d2880f06e20be451a811b07222c7c5c086b710da0544084894f018e28aa014ca31045628e40878029146a1ce408d8aa708be1e0c40985b311320fd440a81bd025100a65188a39021e28ac014822f0746115c51a8739154e0e44004815d052207341538b41146e021c25984d90852280c0ce8ac6805328ac3248731146228e4087801b146a1ce408d8aa708be02cc51b802901822b544d48ac70d4e02545194029977a08c461382bf0c9a15e42d687d9114e29a45d4861f0736006c51d8a2b0c921cc451a8a311916393c0148dfd146628ac51c811b146e030456a845f021e2b1c6c68c2714d22ef415f856d1926368439c8e250a22371c4b686bf1a9e0b640ee88170a5a1f9c3e3892b16262da46df8dab10ce330c63b8424812b025451540b394761fd4059406f85fe01ba059ca391476280448f8c8d097a0732056cc770cf501c64b688d880cf28ac51c84b7074a264c194829b05320ffc038401f861228e425b83a513262fa41e481d2803728cc0c88a310456076c2098a350722013c0618c210036168444980ad003e019c3468b80803f28ac20384f2803728c442c8ba9184e229c27681911462076c51a8739045603340278391018628ac39886490036007c20980090f62037420887f70b2e25b40b38c2d184234e43d98e51072203ac3698d8b1a9e2ef4118857902e61a2c2d687d914d2309c2b685b70a6a28ac0048e2512da19243988783010a00a46fe815910760b64405852d016603bc425810281670e44369834d145625b459680b281bb006c0758bbd046215e40b9868b0b5a1f6451a8d3914d2309c2b685b70a6a0644518822b0f06021401480cd0e72013c610839103b613dc4fb89fd127e0f9c36988f71b16353c51580091c4a25b432487311b421ecc72884130cee371c6fe8159065e20ec16c880b0a5a1f9c3e380dd01d6192439883a50b66117c4ce883d11ea190c5fc859703321e1425782570f8a126a06ec0dd01de040e3c386210cce1bb4261401f8f6203ac515896d009e0e441158461126e261c4d28167079e0acc08181850d7e0edc0cf86070b7e0f2c3e487c50ccd006e5de82310af205cc34585ad0fb228d469c8a69184e15b42db8535032228ac0048e2512da1924518822b0f06021401480cd0e7230b40278c2103b61ecc7288413072e10fc27b89fd07ce362c0d98a35032228ac00481db072e13dc1f38d8b13fa10fc5de823102e61a2c2d68a69184e15b42db896d0c9215e43ec8a3104561e0c04280cd0e721ecc72884131b8e00a44c38931187a353c69c8535145600247128731184e30b46d0804f04562ef433b8dfd18ee0564197883b05b2202c29687e70f8e006c2308a2b0e620e9408785b311e623c4477818507f2190c41e825b0fee068a00dce0901ba05b4077801f00362fdc64581a7127a350c3738264836730d46a78a2b0e62368433b8dc71bfa0564197883b05b2202c29687e70f8e07bc1de839111ce23ac41e862f11ee06cc01f41ef9c120374302878709322c4c38083c10f51076e518822b14720e9425b8a350e7203340e641d387a2293c43088408167371c33b8d8b0f421c143f487c7009e0e4451586d31b4223446d580dd0d7e1fec22f8bad016606120e6ca3908be10020c8ca3513a628da0b3c2fd0a0a0b1c54140298052023442c8a3082970b1462c412f84560e44027821681cf22341f44049825e0122030ca39077211ca014c02914561cc430889670c9228d403088ad01ce281c5bc87ed0f6a2fd40a589d103a5052e515808d09da052c51b82fd1411039e04684ed01ce00a403088ad146a28ac0c889fd02ce28ca0c8c191130a28cc0b3c8ad1456259c32487310c22059c4e8855b082625d43be83db0cba2fd4425859f04fa241437e823f0bfe1e3450883ae81cf0234276808d146e0f9c51a4061811a13b40e689d1005228ac398861100c208a40f78a3280c3073403081db146501860468a2b12ce1cc4308864902ce28d40e680e700c228c20edca2b0c22076a030c9d11472117c3088a3309be0184491865c83df281c515864912ea1eb413b41cd811a28dc27680e78052023417e8371147228d45158a31096e))) (q (q (ReplayFast.packedGroup 6 0x24443668a32801f00bc515803f1476002451c804713861fd45188221021e0444004802f007e011c5188a3b0fea270c51c84f717aa062c519800f146904463848ae50e1e312c5b381b112fe016451a845f102a01ac519808f92da2fe42ee400f805e00fc22f81b9001e067a023ca39001200bc515803f147628dc519896d008e27fc40387ad08921e2c25e8a310442043c0478a350182067c0c581ab09e2266c02c828f00d5011e5158a3312da28dc51c8009005e00fc51d8047145628cc4b68a371472002401784f7146a03040888a30808f28c4110810f146a030422f811109e2067c15781ab10c2080407d821303b6112425e8271008e009c0c7863f1269076e407880d17f225c20cfc45f021e0884515896d009a278c1518b63148200ec31f86a70695044622f8a2b0442043c5ea81fd0316044402689e10426278c31f86a7056e2d8a0c5c1ab17a904465208cb481cb27fc4038448818f22d40218b7d13b5031651d880713fe22fc29c40b78f8e36544108c4d04ca00541ec82e9102e0b42017ca33145625b40a4802f0f5a051c01f8a3b13fe2a0c51c81450282004c518401f8fce007a045cda90dca1f3c1bf833680fb28ac5688403018a1ae4358407185d22da41c1405b84ca0c6a029c23f05d100be0388a350f5600fc51d87b1176203ac0a28a7b005e270c3fa89ab146212f44ef8a3908be06e40878753038a113c1fa825d07fa2b541568bf905da2d9c6378aab17ce014c1c789ac805f28d43d5803f14761ec45d880eb145625b40a28a7b028205240a38a37078e0dc44da867116ae031c26e86cd03e2079451c845f168e2b5415686af00ea2fe4176832d1426181c203846b0d3a016c33480b7005e044434480e500fa0fcc15382d50cd901c60a08145007e28c451d8a2b00e21b340098a3880e328d401f8a3b033e1fd44e18a2b12da05240a38515028a29ec0a08cb500e209d445f8413130a260409389f1176206c40c5854312b2074a038c03f1476067c4e187f5001205040a28a35196a362c53d8a31145600f46fe86771a7225b40a481470a2a11846d08dc71c4a32c451c8e0b102a144408781b90b822564038808b187a279c33f83d707ca16fc33589030a86181c37082a514161e4404e41d392061b84332408b984e0b9463b82e304ee142c6a78a311456022c62f82d9101614b43f387c7065230145b4898f0e0a0b3400a801703b2140c5f1870b0fe506e651d81b113c2236c4d5419f945600fc51d8145028228dc1e38371146a24443668a390182135c5184013946a004c26b418b94562114424843b04f505560aa8c3281bb03745f14105820a067c0c541b7884a0e82054ce250a39022e645864d06621692030cd4f0e2500fe2768009146a089c01f80090afe28ac0458061146a06dc3f88a330f5a089c4b68147029205040a28a8313ea27ec51881af0efe256413d80a907d20102054c145028206e4054839107d212d41b2403f888a00fc0fc41b9844e2d045308399107d0186276800900c228d20dbc227037211140e981f8807f06dc02782270722028c1f4803f168202a45a641d381461d820dcc1450282089c3b0839107d207fc1af80a91681018651c8a3107aa06bc03088d281670e340698b408117002404584eb131228dc113843303721f2c51a408b801228c404581af0f6d022e0e980090afe28ac059808b117e05241268a32811700240458a3109da14da045c0090afe28ac519896d01661eb40e98a37029205040a28a8b078a28c44be808a83a713b40048a371472129c51883d50d560c0c5ae40c992da1d1a059ca3713a628d2033cdfd065d00ce6fe8298803f1f1c1dc401b945609ec4b98630801302cc00d800903420eac06484e901ee28d2004c009145628e40598a310066043c11584570192006c3f88c8d140e007c0e984e900cd074e51d89c31416076c0e98928801302cc06480091469007e51c81b10d8e28ec51884e9096e107400f879e82eb28ec4eb891e816728d40598227160502ce00d8a0701921fc40ba8997146228d439c80b282eb28c442c8a2b003605d416b8a3282eb28d400d80c90fe228e46468a3116da2ba439c82a682bb365419e8e171c32105c0ba40c9819228ac00d815d0342216451841a194761b1c4414175852a1f1c6d4829716d23014412833d045e386417489190452131419a415d819228ac51a8175147104ce42d8917054d03362668b3e819328cc099801b0852032451882211292051c04c40c9946a10a422d801b02661b1c0ae8807146e28e45188221021e051c0a884e5158e032415c81a10df20e641c6808507f60092064c0cd102a28e402781cd0b660a9c25e84b307ee067413080c8887f181c08f43af9b420eba1d6c7e90dca0dfc1d6439d90420e721cbc265072d0c6e18d82e8885304cc363801b140a0b5c324896d0f5a28e4126887908c6157c1de88cd161a089c444868f1462043c51a804f019a1b741c889a9102a06144db803595aa00d412e83f6856f00ec2df42998532285c28e8229056e0ba2212c9c70e15100611482f316450cf614a8da90f8e0a5c19e43ff9b520f645cc433d90422da44e54133867a28dc51d82fd07fe13a40998a3487ff006c16b8a32867b28ec51c8a37146a13b451d83a50676249c56e432f9bfe0cf212ac7e7131e1f1c12a4329904a0ca213dca2b065e) (ReplayFast.packedGroup 6 0x5165198a2b0a961cf414284470c55032e514859309f9017e51b805f146613b40658145145a28c406a8a391812195c4bd414589da28dc17e8a2f028a059402f812d0f6d05965198a2914561cf42a5896d155e089c1c884bf009e030c0b287a505c1051602f81490f6d032e02f84ed146e0bf42538a330676125c1de8a390196017c2768a311592329451540cb8d4a032c51641239456101c4b68464819713b411387b711ba0514515409785ce28aa02fca371466025c02f8a2d0cc228e406a8a3080bf025c5198a37019628bc04b86c7146e28a451982fd0c92194c32c865b145613845188311096a0e44027822b0d2228e402f89df117e030c05f812f0626021447c84ed05f22fe40b2878f0ede10642808b530f35032e1c8804f024628c406a8a39117e048434e4097946e28cc17e8395146e0e5c51b8a3305fa129c1c78a31009e0e64518822b0196013c1c88311096a28dc17e85af0ca613b45a08c6b043605dc25880968733048434e84ed16c90e5e51584a7146625b432482fd09da125c25f8906872b28b451884a701e628e409f84ed16c90e3e51b84a705fa28e427684968067389469c8a330f5a371c6a78032871b2e9c5148c4d0dce0a64169429799820a5a1c1cda105290b862d882e0813328b4111814701310b4614882d086cb072c51b4359860e0c2456a87b6869717343a4430d89d20eac61542bf945628a45198893097e1e2415f830c867b0a442788086866f28cc3d6896d0c05063e27b89ff031d074e43381d282470bcc17e8a33145625b451487350c9213b40b2833d14de2b8409142f3945228ac39a84f481bf37f414a87c71c120bcc6ca898f1b520cda019cd431aae38246fe80df189a1f1c00a83d9102e00ca19ec87b06b10cbe51987ab073d0c365198a2b12da2abc3eb42bf8bce1672033cd571c1228e46a78a351bfa09540338e171c32313420b832e82471484091414589da25b40a241b9857e31fc5d38a2919262f8c2dc83f10371025e1b78097041d0b1e6a78d391a86355c61e8ba714621af41634145828a050453583e9097d0576171827681bf382451c8dfd10ce057202dcdfd0aca0b8c093834118be0c3463f8c9317c617cc2968d4f10ce0a543e3898f16d23014412805b04ca37fc1748ae3047e36a428e8d951c3a037c5c2433796d22b8c6028dff00b7209450b805a866b286c08f41d39a86263c6ab8b69189a311c0e940339bfa219c6a1898f1aae2da40198c051bfe2094571822f1b520ba46ca8229189a147400a8cc68663159c352432f92320ac2179ce09147237f46d98db5067e19dc42a82f31b1a0f22196c29106510b162e482c4823f22dc08f43298722021a18dc0d915ae0a9a0c5c47903150b5e1c8808683170a541ad818b0942263a163c2c70dcd0b460a6814f0e050b1e626887d1375036606c8b7e858b171421b42b98e962bba0f1ca290b8a078a15bcbf91665025631f873b0d4202520fccc3b03f228b20c3cc3b145a28ac6148345030d03fe07f85be83a71fa457187c703a50a665e68bcb167a179c3d0427b8ca6257c4c1887880cf37f451b8d8b10ce365414a8da90f8e0a5c5b48067180a2b8c4128db31b6a0cfc117885d08020dd213ac75f1525037e70b840d1802037c44241878cf629c40c34271803a005c5b741f99456309c35d861c83a737fc0e941cb87ca072a0c3cba71452061c33d403f931e2da401f4187939a15cc3b48117030d07965368469102d074e16282c7072d073614d88250b12382a0dcc1870ae5067e2888b44833b28042ed418f9b8e0d6a0c5cda1052a36a414b835a824f15943ae403f9472382c202839c801b16d41a04009801228c4110800d041204b41008a35035606b401f8a3b031e22fc54e818b018a277c0938ba50d6e28da0c7c009146208840068209025a08040d6803f14762a740c58a39146a117c40989e11132030412e8a370ea6270c3fa870c831700245188221001a13dc4ea4111844e2c0a082c96d14762544224864503b502ce61483a0801b00fc51d8105138602cc00683bd1456002406289df024e1fd451881b10d961b2429c8c07083e08844ac8ac913f207e40a08145022228cc515896d014a09ec2a181d2822332d451a4105946a041451b80b3001a0ef4515803f1476031429c881106e224443668a32820b28dc006803f1476002427b89ff06e228d4488807b05fe2b54518822111a607f405189e081cb0e3c2738550816728e40068a35146228cc1d483a702362b540cf40479c4a0ca2017ca2b0e7a0252007c0e514750036004802f007e28ec00688bf146228d451c845f102a043c1108739124227640598ac7039a0a9c25d84b3038206744d68200801b28cc0888a2b007e011c515896d0222003c156802f007e28ec0048a39031628e4515896d0222003c1568011001a0024017803f14760dc417f8a31044201cc0d68443021e08044bf84e709ba084c1038a3508be20540828a3908be12f44cd83f500d60fec2ee8389090d0416224880d03b618ac364846b0d3a0fe43448104831728dc4e187f515ca28c45b381b10442043c3848bf912fe1e2c2ee802704e1041608283948223003c008800d001200bc27b84431461003e515803f001e011c004802f146200fc27b818b001e16540938a37018a2e0c51a40479476277c22487f5146e0dc440880c5146a)) (q (ReplayFast.packedGroup 6 0x4394803281b328d451989f713fa28e451b8a2911261b5c16f872d140e2b2c39984ef039228cc51b8a290b421ccc1b58091140e13bc18884b501b107265168987072228a451b85a1112610c40e48a29146e1684449843101d61f0c47b8666839325543e981cb0392199a0e5c391146e0f94449895f0fa6199c36a88f71392278c2be80831695072615783ca81b3013c0968947182d02965188001006628042778a33146e28bc03f8a34812328cc5148a2b0a961ccc449872d0af60362033ca3707ca224c2d088d10552029448d4001800200cc03389a7133e28bc5198a29012200cc51884ef17e50246515873d0a96182c4b6851f0bf9000651a8a33145e00cc0338a310392072c51583ab134613bc514829103c6051c0a6814f145a0fa40488a37094e035451c852b065a221c43a800083c728c401984ef12f5024646288750121072e518803309de2fca0e4ca35145228cc5178067006627fc0e48a2b12da152c51884ef03c607240e58067006627fc51884ef0496050451b84b50651078e5168a5f02c6035417e8a39130e2ccc0758c16839700cc51884ef12f50726518803309de2fca0e1c1c911560aa204cc5a107ca0b12033c03309de28bc5148067038628c40e581e304c6123c1828303157e30fc04c41e38396070c517805f146d072e5188067006613bc4bd82d11469070e52c8a30830334e45198a371b160bac33b82cd1bfa09520b2cc0104920b4a04cca291466221c515873d0a96032c56d85b116c225b42b08409115602644a081c280cf00cc2778a33030228ac0e58a2d00ce0bf419d84bf0f99019e6588d390aca060461383a10b5a09dc28581cb18760d145158a2d0d761a4c2db8c5f08ce28bc519896d1452152c52f873d147e28c40b286df1b42389401984ef146e362c449805f0a5a371c0f0854900cd078651b83a5096e18bc1a441cb9462060451a803309de092c51b833b0762046c5ae41c39272091c0f682a883470dbc10582c28303296451840679b16353c69c8a331a860b3403340dd834a1aec1248c2901b905ce1ec86de82cf28ac5148733146e058c2d088930e5a270c2638ac102de10fa0b1ca371126029a09fc4af0f2900ce0198a34826f28dc1f288930b422344154830b0fca0f0a090ca370d860d745fa40a5895e0f0a02fca2914561cf4519854b110e032c2d0840f04bd00ce5178a331452017c44980330e661cb409f8033145e029402f8a31146628a43d98a390d8e270c3fa872d0e66224c2d080d507021dcc0b18653072204dc3078795034610c40c185d50e3a138c5a0812082c71a4451c413f9456152c2bd80d8824307845aa40a59466017c51780330e5a28a43998893014a28ac2a5857b01b328cc515854b080e25b419782a480ff12dc1d28173079a1cb451487331126168431785a30ee62fd437b87950e22307c29e854709c6060c157839100fe11b2052c0331466017c517872d14521ccc51888930b4213b406c8a390826059c0908439075604ec148845904a6112c24f82bf069a095c0b188b90de213e410584e3014a08ac36b819101c602145a5412182ce036451c84ed0e5a28a439988930302129c17e833b16ca0ec41d9813f145a048425a84d717a615ea0c0c72d08262fd451487430e66224c2d0834d072204842e181910dae10c404288b3169627640c081c30552014417785f1145a2724329861b0e561a5c3a886a8830310c41a684d48243104c1428411145a0bbc090416781b228e42768a290616059c1d5829104a61f9424082be82cf1cb41e582af08261fdc17c85670d4a1044516812f896a04ba06cc4ed0e5a28a439988930b42035425b83a5079a125431784a30ee62fd460f87950e22151c21880ed03061754393871d09c605bc1c881e116821a6a019c03305c228ac519805f145e13b4518897b027a0e44514873d1126092c4b68aaf145a1a8c05380d514de0a72019ca3300be28bc1708a2b09da28c44bd8a290a961cf444985a1080e25b401982d103c6103c3834033996234e45d3856505c2309c1d085ad04ee142c5158a3300be28bc5de8a29049630ec1a281530b6e317c233873d09da28c44bd813d145a25b43518aaf080e168426388c50662368404b82230722036433b86a515060ef453781811b16072c29683cd0fce12dc0b3803286630e4427682231456152c4498a3916da035425b83a5063618bc1e6800515d2188c4b6874714590c4e51c82e7827a26a2170ca591461092e276824b027a1eda162c77901f10afe09d84390162153a142c41305920cc212fca331456101c2a5896d0e0d092e1c8822706b20afc5a041c7974e049c514860d0d2606ce5e68bcb167a179c2f4411f946628ac2a585b101910266515862b0ac1017e02f8a37145e28cc51484e905fa0a44518809907220d8c08f805f052228dc17e84e9146628a41c88363013228c45178733094a094c2cc86c7096e194c60b86e914721cac3a78751117e1eb42298bb30a52227c43b411f92f62fcc60b813d1456059439e854b0196094c2cc83ab094e035425e8a390dd214ac2b780010b9221ac16282a503661e3c3b78257038e0cd2000ca2914561cf42a580cb0ade059409e84090bae01e431a8abf0002092c12f82a5023e126c245863d0ce619f423e422b8c6e318c52240999462026402f421b8c7e15820b2c6251455) (ReplayFast.packedGroup 6 0x1cf431f808f03b628fc3e8802f09061a743658c4b0dbe31dc33f8ae5177a36346d08c8b0dda327c02d40b7947630243278655033102c604c84d280272ef40008a3b146628a42298e251b8e34e45d38565146e362c2d088930cee270c3fa870915ca11246258471069a188402e842113ba275c0478bf90aba1e84155865518522ecc6d080130742353c3a58c3b0c9a0cac3f0842b18be14b40e940a59b1a350c1668d57070602dc1d740978aca0cac69c800d18be119c2968c8b0c7e30a463b834518fe324c3208d43059a0e0c1d787c71b2a2084341826505d208fc28e8e1d180a2da44c78db31b6a0cfc42a8851067217a40aa4091844614446458dc719621594096845f021e12e463b8ac7032a05740cb815f0336142c61483a10c9a31fc62f8c9308ce14b43f387c710420994174823f0a3a38746028b69131e0b345f1817f03b20fb42d9825b04a20ccc178827880e71dcc41880f8809328d45198a29012228ac2a5873d004e000451d896d147e297c0b1832d145228cc0008a3b012228ac39e8027147e25b42a58a5f02c602940488a2b004e000451d8a331a9e3894514873d147e25b42a58a5f02c632c469c85650bee16b413b850b0d76309c51880331bfa371c2888bbd00e60e4461d8a6f068a2ccc34989870b6e382c62f84671b42025c02440a59472261c59980eb0651025e1a2869318ee0692024cd39101609d469c880b1466350c6ab818b19160122048cbf3146101664c3805880d7059434140598a560ada022ca33174e28a43738c01110a0a643564027946a01142788001147613dc5168a331452009c02284f11c4a000451d84f7196234e42b28a2d187a06dc2d682770a1600cc6e38a33025a1614518822118ee31fc1a08c5f08ce2ef44d4804f1b4228e4366853918521fd41a28d8d034a14b416682c701bd009e51584070c96076c51c8449097a28c4110810f1482266c02c80270282004a013ca2d1472117c013806b00ff16cc4584045946a28c45168001147628cc0228073945228ac2a5873d13b207cc1c88083029205045a08b8313c62abc51b87f509a216840c1404597e628c2019c001146601140198a3b138213dc2788ae50d9601ca019ca29146600cc51840739476270457286c9087901165148a33145a011451882210402084c000807f012e28d46588d390aca28b461e81b70b5a09dc28580011476270403f84f715ca003462f8467146613c436586c917f22ca42308bdf1916389427384dd14520114518822104020bac0cf8dc70b0a0634102854518ee24bc6d080730d9a16ec6148d4f1b1a0d1429685490cf61f9c6a182cd1aae263c5b483bf0121025e5198a3b09ee13c44e08ae50d961b245fc8b2908c225942298a2d008a28ac0a286110c96041444784cb147227744eb8577153d024651689a9009e38240c48821032e0994174823f0a3a38746328ae31b52365462682f50dcd01ce5168221031a28e408780c114822a7c086819700e60a9c2d9825b04a20ccc13c876505e2288a03fca2d145228cc02286d080cf0304086406593fe1642024cc4d0c520e32022c149025a025a019cbf303e604f404b4001806600045038045145e00040198a3300ca01240338a3114521ccc2778a01128624ec19d8a370b42224c396807f1472306c30d841302e22fd4116851880ff0cec03f8a3680cf00045178045146600cc0248a3114521ccc2778a01067628dc2d088930e5a01fc5198001145e00cc277804914020cec51b8065008a36846c58e25139a1e746e380f1022a2cec1f88d39145228e4704806709f2104c61d812709c62ef464584c9001a231429a8c29068a071c28b8c9308ce14b40c08cc318ee061a03fc4b70c5e12541e684a30642087a024c04500ca00040198a2f077a0e941d883b3146a28e44c3861b02e208d451884f9159628cc3ce84ef00fe28e40248a3705fa12d448a407f8e3e1a62032c045145e00040198a33145a019403f8067945213bc2918a0109f20cec51b872d082628c45fa831100ce0c1c0248a3480ff019451c8a35145e000401984ef1466280419d8a3700fe28c2033c13f0925019651a803309de00045178045145a0e941d883b3146228e427c8a291466148c0248065146d012651487330b42104c27184d7096a0dac0244065896a0b5a022c0010066280451a8a311466000451780a504a628dc3968a291126168401983ab0e6613bc148807f008a00cc2778001014a0eac1298a3701ee28cc5178a3100fe28e40778653052228a444985a10e661c6c611830b06120c1c0768a29146e28cc449866704ae02c40328090808b23142188a2b0242019c06c830b06120c1c333804500c903663f280d881db28a42a380ed0baa05bc1e940ef800202940198a2d09de0eac1298a3701ee28d206cca2901de045c55e40a5946a02940008033140228c417e80f31c1228e4277833b07660ef46d08a071b8e27f44fb8acb1c4a28a451787331a7228cc5d3856501b22ef41c882d7058212fc5c1821706be12d46c68c770c6a28b461d812705c6057463f834100f20c744c38beb006214d4218826b1b66322c6fe8c29030e12b4649836d10560c0206cc0010e5200ca052c001006628a4517873309de28cc51b85a111261cb40528a3908262fd406c88c30ace0ef427184770862019a06cc0a5146200040198a2f01b2)))) (q (q (ReplayFast.packedGroup 6 0x2ce51d86c7140228a451b89c30b421cb448f87f515ca240c1768ae1106a23e201cc6c7140228ac203864912da157c27180391112203c45d40398d8e2804515840711122fe401c8422806b28d4096804f044e043c4d28034810f004c0438001147628bc3638a3501660d1c17940b3910628e2045c7e70115021e0438a348163205c4c74087802628bc0008a3b146602c40438a0114761fd44cb83471471021e5148a2b0e66152c2c580b30c761e741c882911476021c0b340b3947628b40a1804f0fea15c4500896081630a441c88a37010f13c4043407f9916324c3ee82490d6901ce13f89ef085501ae6458ba718520e8463f8c93146228ac5f1864103720ddc07e881880bb0e2431b403f81ae069a009c013145d00a651b89bf0d01004e51a8013145202cc01f802914561cf410d8a2a8053000400980c5007e02cc51880011476004c4038a291466221c51c8c5713fe1eb443b839117e60d541ab806b00520ab43658159010a20dc4598ad90096019c51b40299466000451d80131452221c01f89ff0f5a02cc51888070162242c6fe80331852389411188771142114c5d382ed0bba003c039895f097a275c6c6805d0e9601fc61d802880d7221c1c882ab0a82195413780511166020c03382a311320e1c51e403f8002004c0598a290b92171401f8a33147628ac05d8a290a961cf444389ff0f5a0bb45268095066e047c00789830b36133413985d4807f28c45d584f11452004c2e285c9000228ec4038a3113fe0a1c11180b314662e9c71280330f5a114c1768c2915ce17740078dfd12be12f44ee89d700ba1d2c03f8c3b00e63634014cbbd06ee0e846588c8b0052324c32085650c9a317c69c8d430b9e0cac233875f007e0e0c51c85111c16368463b857300d60362039c00f110e28ec2d0846f00e6027206ccd95052e36a41bf882104ca0ba411f851d1c3a30143e787a31b6636d43dc884f10a22154484855d063d01fe51c8223009e04b4087845f032a01fc09240b3946200040098a29146602cc0658a2914561cf406283130ac1032e062816a816717242e280cb1476201c4ff86910165032e5158a2d009e28ec4ff87ad018a0bb44b68a3913ca29ac3ac40b3850e28e2058c4f117e5025e5d38097145102663ef80d8807f15941d085ad005216dc62f82cd0e0a09c4556403394661eb451488870e7a152c31f896d0b6200cc08c85c9038500ce51488870e7a152c14780cb05d9007e04c82a8802728d40008a3b002622fc51c85111c1622d46fe8aeb00660ef46e38cb11a7228cc5d3856514522ef41c88a31016228c40098a29006628cc0008a3b177a22fc51c85111c1622d46fe8aeb077a371c6588d39174e15941a38bf31c4a13742738049187602cc093873d0a961aec31f896d0b5a04646a782770a16368463b834118fe317c233880b003e363429680a5034a2bbc5e68bcb03ca0a6407180e10fce1c143e3803e8167004c1de8001147622fc51480331462012461d8a39068e38945de85111c1622d46fe8aeb1b8e32c469c8ba70aca30a405985ad04ee142c1a281c70b6e317c2338c7701ba28c40008cb11b8e004c1de8033147622d457588bf1472382c5148bbd068e012461480b318ee34e45d385650b5a09dc2858c3b068a071c2db8c5f08ce38942888dfd0cee322c64981871b4219046a185cf0ebe1f9c3e3882104ca0ba411f851d1c3a30145b4898f08f20d4c022847b02c903766c6852d1b42025c04840b19456309c2fb873d0a961aec31f896d0b5a28fc3e885bf090609dc0b186a701f6142c060833d1c4a36846a780b10446117c3aa89b7021e0132058cc3b068a054c2db8c5f08ce02c46588a2b145228cc6a7873d147e1aec63b801e8163363429680a518ee069200fcd390aca049c2d6834118be202c13b850b08ce31fc61d8e250cee322c64980d91a8609d4058801e81b32e9c5148489034902c669c8565024e16b41a08c5f101628cc6ab8479189a01145fb82b0812f03740d981a4812334e45d38a291a860b341c183af0f8e3654410868304ca0ba411f851d1c3a30145b4898f1b6636d419f81e510aa17a44dd405b9a722e9c2b285ad04ee142c61d8345038e16dc62f84671c4a14446fe8a3b146628a451b8d8b0b42224c33b89c30fea14b41a68621191615742a48d43059a0eb46ca868305a629b423481dd18ee0112024c2231472117c096804f0222043c40a8035832a04ca019ca35145a004c1de8001147622fc51c845f0722089c0278111168228c40878815023626a401a81848027004c51a40278052324a009c04909e2389427384dd000228ec27b80270066371c6588a33174e28a405b8e0b00b600040198dfd004e28ec02484f709e228c41118bbd146628a42298e2509ce13746e38cb11a722e9c2b28a391c16144462b801318ee05742858c8b012200040198dfd004e28ec02484f709e232c451c851118ee322c69c8ba70aca05742858e0b177a28cc51484531c4a371c2d088930cee1fd42248c4b08e227744eb808f17f230a42ee83a112be19343f9874b18be0ddc2b984670c82350c2e7875f1b421f9c3e3882104ca0ba411f851d1c3a30145b4898f06a6300464f83f112120dcc5d080b0812336346d080911876049c006809718fe317c34e8c9308ce262c4c1852d1a9e02945f186410bde0ae202dca2b080e) (q (ReplayFast.packedGroup 6 0x168426381b1019e090c4e1854b1126017c229896d1356015c23f89dd13be09a400d8a3914be0b9a010c021000206bc5184021802628ec3fa8a2f138628cc010872d1452168400081b101661ecc63889ab192228c451c8ae1055a27a40608085072500866588d39174e15940008a3118ee057428582e3002628bc0d78a3b138600ac51485a11466224c0d886770fea26ac4ef8a391c1600d46e38bbd0042362c1758621069a37f42ae8511068e3684712803f07b211a40a5834118be119c29687e70f8e208413280451a721c146a7880a808b263c0c78070807f000451881af1476004c51789c303621fd44d589df147228a4519803500420bac1a38e25112616846d085111bfa0d346c58bbd1b8e382c6458677196234e42b28c7702ba142c171802b04d2134c614806b0b4a0e846a18c5f0b9e0d2c23382750fd2263c1ad818f18de0ef4024805a804306bc51d89df147212f43fa81ad0356278c54081b1065207c463783bd00ce03040108393149206fc6474035835e28ec4e181b10fea26ac4ef8a39035a168428787ad13fe232c4668cb7103a20b441b83e10212019c155840a8067152c39e896d0c7e0462015c013145e00040d88a31035e28ec4e187f51356277c3488a388027000400981f50056004c02a8a2f00022a1451d80331b1a32c469c8565006a049c2d682770a1600045188c770682317c233852d18fe004c54284f700aa28bc0d88043146600ac01c8a390a22382c6fe8c3b1c4a00fc6e3804518520d146d08bbd012e0242019ca2b0066371c51880459b1a32c469c8565006a049c2d682770a16000463b834118be119c2968c7f00262a1427b8055145e06c40218a33005600e451c85111c1637f461d8e250d76353c6d080a5177a026201fc001002607c45188a85147613dc02a8a2f0362010c519802b007228e40d68b39146e019c01080c11b1a32c469c8ba70aca00d409385ad04ee142c63b834118be119c2968c7f035614447058dfd187628a422981eb1c4a1eb4019835106aa201c6148bbd14920d140258da10b66025c4598d43059a02140e081bf0376322c1c1815905b6327453a8415008a17744eb89dd12be1d2c06c40358026000454284f703d600ac02a8a37145e28cc5148a31035606b401c8a39007e004c0008a31146e07c451c810f08be2b1c0c9804f03d6065426e84e7022227641c5885b03820944199825b006900fe22f810f145618fc01786a70182013201cca3b117e02da01ac09304f100ae009800103ea36342b28a2d187a06dc2d682771a7232c42858001146231dc1a08c5f08ce14b463f801303e226a451c81ad0356013c5428a3b09ee07ac02a8e25146e28bc0d88a3309ba139c1c889e30d9a28ac6148585068a06946a182cd0196010c2ed8dc710220d841b38da101be1a0c645867b180207540ef820e802728c40098a37000206ac0d68b828027004c5148a3300aa28bc1798039000206bc51840138002004c0d78a308027015451b8a2f000228ec01f8a31035606b402b8033145636346588d390aca00045188c7702ba142c1718a3b007e01545178a37035606b402b803318520e841a08c5f08ce14b40628a390a22382c5198bbd002637f41c88a811c4a278c0d180c100ce2cac01a804b00421f8c0fe88b3005636841c581bf0376322c035816102b632746a182cd0ec601144978d950115015e4f18328806b06b4595845f006900fe0008a31035a06ac51b81b1007e278c51c8883065100fe060803e80ab000402a81af14610156278805505220ca451b4055946e28c45148a33145e01540008a81110e1eb40628a3907220d1c0608a2b023e27842a5873d00961e940614055945a051c06283ee806b043c01a81fc807f2a0452089e0806b06b40d58a8101d22782009c8b500c900065198a290002004c0438a2f006a0bcc01cc7ad0b96221c51d84530d8e1ccc5008807034221dc51a8a391142227c01c827b0ca625e43a780cc80731a445184035946a28a40098a2f010e000451d8039072228cc0598a010cc228e406087330d8e194c518803515c21cac02b8c57007e0aac06b82a300a2020c459403f919a0e4417684e1055a23e404a8066806b28c45178001010e004c0468a331476280401c8661147214445148bbd0e661b1c3298e0b1bfa371c2298e251a722e9c572869d138626e46a78983131636343a5803f01ba170c01a8c3b024e183400684c915de01fc29a84670a5a038451d8a2908a61a744c58ae51372260c3a58ba7177a322c0718055185201ca071cc8b177a023c614807281c3368405240dd9466004c04380011476280451780390d8e2b944dc803f1452114c329869d1316260c3a589c31b1a353c0468661147214445de8dfd1b8e1ccc7128d39174e1cac3a7868f0cf236841e0889b080630ec093860d18a200342648aef00fe14d4233852d03a610ac614854b12da19bc37785d6812b012c45440578ca61b1c500873315c21cac1de8661147228ac255802f12da03ec33c82a1119229bc156880f11f207dc4548adf157101562a5896d08d6181c33a866e806b11841c8804f044e046c02b8b39006900fe329869d1316260c51487331456025425581230a96226c3778662807328b40008a3b010e28cc5148a2f00261b1c5008a310722013c01c86911472015445f80d7007e1a740cc82af025d) (ReplayFast.packedGroup 6 0x28b45158a3312da036436f8a391462001c25b81af005a382c61382e50eea30ec0068c8b1b4228d400586bb1666260c4c58d4f01aa14445b681e1146e362c08b82b11122222c6e38909068a145c52d839b05b2231c00c8a2b007900666fe87c7104200646588a010e72248407040199b8e2f8c433898f16d23014044806b1c36013c4f94007805a382c51c80091456309c1728775187600346458da1001628b435d8a3b000e371c519896d01b22ccc36f89831316353c28880d71472001c51a837112220bfc00c83a9170500660038a3506e2244417f8a31003206ac5c14019946a28c439c8a2b147600b40048a2d14662ccc2308a31146a382c003881506e2244417f8a390a2225b406c86df1b8e123431f805f13c62a5c05180c7097a006439886c7140222044908223054e16cc3dd80f50ab20b3c1ee81e7017e0c5450981bd01fd00665188a391c1600b40038dc7146600245168a2b12da036436f85110146031c2598c2705ca1dd461d800d001634e429a81dd1a9e32c445e8c5f05b22ef400c40d7946e362c05381631122222c5d48909068a145c52d839b05b2231c0518dfd0f8e011c5b4898f10ce03a466140c7946a00b45198a2b147600245168b3308c228c449080de814700245158c2705ca1dd461d800d001634e429a8a3b145a353c6458da10d76023401e8cb11b1a317c1a282d910161524463850d141e263c5b483bf104201c41ba823f011231945718da901ae31dc0fc405f800e0ca451a404f95c636a45cc8a0f1a71001e51a8a3b091a00b451c8a31001228b4515863f13fe28cc4b6823d1666045c2af83bd119a11844c1898b01821ce4490839101be009400381c10e462782003c0091456309c1728775187600340058a2d0d762ef43908517073628ec16c8a39146218fc4b6823d077a031c51a87391242037c25984bd0b66205415380d903ba353c24680070031009651d80bb13fe1b1c58680210a5e106c23a8a46803328ac5188009184e0b943ba8c3b001a28b435d87210a2e25b406c86df1bfa28d451c8093191636846588aa30032083463b87af05ee19ec02f8c01177e0b74082837f008e013c3bd8d38800f28c451c81071476001c10c88bd03a2073c3638085004226ac01289bd083500b65188a351472024c0048a2d145618fc1488455005a28e45188a2b001228b405181af096e0ed45198119091e125425780ec814728e451a82911462024c0048a2d147628cc1d181170182054405189e11502053c09481a9020207042598391013504065188a390746115449080de814728c451a8267147203040378abf1242088c37880a305461ce408082a6805b2f9c08f81af096e0ed41f38a370c5e0f34519896d01b20f5c29888950da60c241838abf03f6046c2168435143a0fec24f865f159a098416a83e9013a00b208fca35001228b45158a3b146625b406c832d014e0dec2de411b840e30da08cca3505220024516811706e205da08bca2b146e270c0764111947627fc3fe8448821f28dc25e8041079a0c2c31040479c1628e46fe8511008d04261b28ba8808f30140234105931e05cc03f40fd829a053c27889b500de210207cc3c7141103de028853a81bb1f1c4c78b6900a728e4705851100a5030e38280dc80cf0b74033807f0185031e4ff80c681e7278462a40ef8f5a2472076c96d01b2020200ccc8b146230ec5158c27019a1c8400c4081810228da074cbbd14d21822072ca3302d2199a070c63f12da1f3448e80e112a5038e6c582cd141e362c51b898f04fa0ffc2c340e188c2037a06ec0671732037206fcb2f0645037614b80c281b730ec51686bb129619ea013c127187628b4577802714e2296a040c87f010101564b68413130e2dd200bc5f905ba005c02a40979bfa1d9c59d809681b30f8c51540d79732005c05b40cf94661eb4443811e819b180461d8a2d1456309c35d872114b5032e0cf8dfc801716d40054091812216d2064c8af046501fe4c782970cee01fa027c04f052e36a41dd409587220252054c7c70151030e3e38b6900a502f651d89df117e104c228401f803e28ea05bc76b01b5014e602829b00a502c65b483bf173220846d480b081673194023405380e2022402940a9931e20845b48071180a02a2058cae300e23194054c089076d029611482cd1712022200ec3a50799005e00e8017046d01fe6c68b9880d701ac03f837480cf3684033409990161c144c7837f104201cc1ba8229011230145b487cf1b8e36a45038b991962310a04bc7051042263c0398b6906ea301404482288127117411280e48123180411880bc8117387c05440899c3a02a2043cd450b9d01fe712808880e7389411740719c4a0992035ce250c2d019e292829480cb14b414a405f864e1f9a02dc5250fcd015e34985b680ab1e9c28d404f989a365a026c30d147501260d58c56808b1b2c0ac40118022155a01aca2b0b9200d201fc0b116d100d629f85550c7900ae2718c7280430fac51d401f9006312a00dc19d1475004e449801e800328d4000801b150a006c51d84f7002628bc4e18a2914660084515873d0b42131c2a58001036207ac0f887f515ca28c447e870d077a28e425e80cf13522cbc0eb8a2b07220c6c00280c88037000400d81af1461006e0008a31035a06ac4f18a33002628bc0108a2b072228ec51487f50e7a))) (q (q (ReplayFast.packedGroup 6 0x23ec1b4882d02da3242023ca3b1466010451b89c30102000c0628a39146a27fc24689210b66088c1c88007068e21fc1048009145a153432b8aa3027206c412e83a700422b6421782db07ee28944ee81bf08c222cc5eb851500a216044af89690d2e08e40bc841b0569003e51b887f1476270c04e88cb0ee6003c41885fa808328ec51a800704120dc42468041146a001c0628a3901822a1c03780ae8083244417d82ff165607f441c801b147201245c14031901600c201dc1b501060282018c705003900b650086c715c22f12011c071141e0dd45cc823f1b5207a4045401d918e02a2003ca2b001228b431f80071462007451d81af14661e744f38aa2803b28c40048a2d1456001c34f863f003a261c519879d13ce00644a4877f03fa150c05e8a3706e203f40368b32803b00745188a2b000e28cc0048a2d0c7e279c3ce877e803b28c41118a2b000e0acc518801d146600245168a3f004600b46e38c2705ca1dd461d800d0f3a32c462f86bb068a15246a787af065617cc39b873f01e2045459d863f13ce19dc3fa8da11386382c64583f103fe31dc0d8867b004226ac60089dd177e0f0402d82dd131e2da41df8047014500b60048a2d146a25b431f87ad051e14541de87391242118440a82a6804700245158007145a28cc3ce869f146218fc4f381fd003a1fd44e182b3146a099c551814f147228b40d889e1141618e408181bf01ee05ea00eca3706e236347058a39001228ac61382e50eea30ec0068c8b146228b4003869f07e20acc31f86bb1b4228cc3ce803313ce006465881fd142600ec1958c5f068a01dc03a80b518ee152408981f90be63004043870500ca28d400e80c1157d00766a78bbf173201fc6d4801d1b8e24445b4830f077e36cc0238ae3141a02ca00ec009145a1eb41478b33077a118440a83ce803328ac4b68a5c800f368451a8009187628ac61382e50eea002c51686bb1462322c0068007003228ec0d78a3312da036436f801d005a371c1f38d8b004637f45de87390e4203340ee86151a72145c29a8467118e1f1c018830b112a0784704882118ee01cc33d837519860292018c009145a28ac519896d01b21b7c6d08a35003228ec5188007003a00b41f38d8b1a72309c17287751876003400585350d762ef4390851708ce231c0d7822312b228dc39c861503ba322c06683911242008c6fe8dc7130e18fc020804b001228c40038019146600740168dc7145628d4516896d01b228ec1f380231bfa1b7c6d08d8b1a72309c17287751876003400585350d762ef4390851708ce231c3e38a370e7218540ee8c8b019a0e4453481af130e18fc25e803101d61b4c6a781e10a62199c704804d079900c65158d8b0dbe28ec6d086bb184e00c43e688e7021e382409b809718ee2ea42a987d48097012c07586d31a9e078429886671c120134027404b9a7228ac4b680d9146e0f946c586df1476261c6d0863f0d7600c448e87cd0512013c1eb85310c42240c2b38ad31122222c59685430eb619942df826d0dd61e5c2894041945a28ac4b680d90dbe36846c58c2705ca1dd461d800d001614d435d8bbd0e42145c23388c7146e185451881dd191603341c8802d004637f41f28a3b08820214459804b00aa28c41118a2b12da06bc25e804100d207141f482a700c600140878b2c80ab295c42186210b5627244e78d4f00aa039c25f405580a228b44c3863f0062247447488eb0d2e160470486a105160f0404c404f801a002c29a8c270e42145c23388c70f8e28ec6458a31079a12dc704882100e60dd41148089180a2da44c782cd015a330a026c7c1077a359404c8956805b28b4515896d01b228ec0d789870c7e03bc5f6886310ea21a443783bd067628dc07683e515761f9422088d1069e02142d588b300aa01442a1826e803b28c400c8a3b035e28d41488459003a2f9c1d5849f05a21bc40d489ac804728dc45681ef07b500765188a35003228ec22c8291001228b45158a3312da03640d780070f5a007451a8291003228ec1b88176803b28dc07687f1082621fc2578abb0f9a0134468849f06120c1c1a78abf03e61bc40d482230502281c4298b0d053e083450185670ca21c9200cc007146a28ac0048a2d003a28cc4b680d912920f9c00c401d800e28d45158009145a0314519896d01b20064519837100da001c0628a35001228b45158a33130e0cb45994019946e029c4e1837b07ae16f402c4007946228d45158009145a28e40038a3312da03643d68019000e28cc3d68009145a28ac4b680d9146a00741f380a706f601b200ec00714661eac3d88bb1146a12340048a2d145625b406c863f004200740038a330f5a03ac1948a34803b28dc05389c30f92224444589ab07ae27745fc85130c0e19a200cca3b035e12dc1f38a37003a0f941eb8bf9055e181c1d2862f08da14c456987c9099e084c0fd802306f9001e5188a351472382c0048a2b184e0b943ba8c3b001a322c6d08a2d0d7600b400381af096e28cc4b680d90dbe006406a8b6d03c20e941278a371b160dec43f88930c5e0f3424a8309060e31dc1f28621121a07e44818b2d06da01e4002804f001228ac5188b6d12da28b431f83cf0171013e0278cb117de0f3c14989e3023a2b340f383d118f5013e6fe800d00160e6c1a28dc70a9217cc46387c7012e1f5469c40198012) (ReplayFast.packedGroup 6 0x12f4217826105662ec41f2854310860064435867d114500761e082b10dfe27aa007c01f011d001e51a8a371472002451680c1000e18fc5158a87001e28c2005ca87001d001e51a8a37147203040038a87001e28c2003cd39146e28cc00184ed147613c427b8009145a28ac61386bb12da0b9406c8775177a00744088807101e14146e385150bba0bb42a180190cfa001c65881310051001e69c800918760b943ba800b0b6a28b435d872100ae14d400184ed09e228cc6a784f7003637f46d08c5f05b21524003401d977a00245158c2705ca1dd45168a3312da036400184f109ee13b451d855f0d7634e451a8a371472006c0608dfd1b4230ec0118dc7003a32c40fb86c700522aa4017840709c603ec4448a310cf201bc34e80ab077a23e404a8c7a803b002c2da8c270e42015c29a8d4f18be0b6400e80068053002461d800b0b6a2ef439080570a6a29a46a78a2d000613dc27684f11466006c6fe8da11752145c63b82d90aa6001a011cd39001230ec5158c2705ca1dd400585b5145a1aec39080570a6a28cc00184f109ee13b451d896d0abe353c6c6801b1bfa36843d680bb049a130446689831316009403e8cb118be008416c8065131e0dfc02987cf1b52008c39e80cf006a32dc1768bb10b19008e5348d8d001230ec5d48aad016e31dc4dd40079016363451c85111c16219c0034021984e0b9438585b50e42015c62f8867003b31dc064401b9476242c02187b10f562ec200acdc701b9003e037810c800f283c03280c30f8e005401f8052800728c40038003001e0c1c18482090475003e5188a35001e000c003891104120e4465c8223182e04d400e400f9462002461d8021146e28cc0078bbd012208c413b8a351a72180400d87b30cee1fc45168a070ca62e5c6fe87ad130e362c00180070412248439c8c6b19720e146168da1096e109c601891d04f621e470487e5166a30a44b4862118ee23ec3908d4f0f4217a41a088af0bc614d43ee87e11016231c382898f06fe208403983750452022460287cf1b522e645078cc3191619ea00dca31000628d400381af0446006a010ca310042000c0d7800f146a0f9c0048a2d000e08245198211094e2d94601829102760eac0d48a670406127402e402194720354001401d8076278a00dc211150e082465c813507d20e4439c892114722db425b8093074a0c8c153849d089a026c041823b16720a0a007ca31000e3294001c009145a000c4e682b3022a03c451d8a35000e30ec6d0848d177a1804005800f0d8e2804046801b146237f451c8e0b12421ce41a38b3b0226205c5198023146e362c4e1891f18e22d9c00688cb00421eb43d88bf91a72353c6e3816d0a6a1f8400e88350e0a00ac4058ba91296145a010c00f011a000c1598a35001228b451889210e720a9c51d848d0d8e006c51c8023146e323440a84610b66280448f8a2518e2232c4ee8bbd0c0230ec0068b671b16001c51980f1102e044c08a8b3b068e382c6fe80210ca6002c6d089cd05421454614895f12d21c8428b839b1a72119c0148a2d161a207444f841b0d521d3c34c40299b8e00743828d4f1015008e0208a30801f28c451a8391000e2a1c51d848d00060acc1048009145a248439c8aa30a6607f415381b103560a3432b825901f228dc4e189ab097a277c4ee8a3914661b4c2d98245074e28941fb82db08c206fc5a588b301a6034402885810596085434b823904f2087434f8507109a1bd42fe875700521684254809f064a0aec3434003801e28ec51a8009145a123401186530d8e280400d8a39072228cc3d8806d14de0dec51b80a71386247c6388c8d1922000c51889330b2e05b449088350b6627a4512871d1341008e51d8a35091a36840078009187628b46588bbd072218040be8a330f5a1eac3d8806d14de353c6e38bb106f628dc6c58d39014e270c33b80bd07b227bc4a2800d1472382c3f0802318be37f428880308047003c3d88a37017a28e40048da1147628d42468511138618843b38e0b191619dc6c587ad1b8e353c61d8565024e34e401e800d065630a462f87e1068a231c52d823301c6283c058400f946228ec5198041146e270c6c58d39146a001c0048c3b145a123433b86210992003c6e380230ca61b1c500808d003617d44b08dfd1472382c1de84bd068e14445978a691b422ef449087390c0216cc2f48323001a118429a85151666160c61487210a2e119c00e82cd08562ea439985a10902169a011c00f1b8e28ec5198041146e270c51a848d0c421d9c0048c3b0992322c33b8d8b1a72001c1048cb1062e142c0118dfd008e36841c88aa3027206c463b828d00f626ac1a18bef17ce1b4c25e89df06f214c45978a391c16000c288804918be16940ef81d502fe00da024c46700c20072023c00f146a001c60b828d027100de34383228047001c2a68009145a195c61d8a33008228dc2648d391962142c18b800f1b8e28ec4e18a35091a18843b38c8b0cee362c4b2803d0efa242c5f58d4f0a2a30a407289f113f2382c3f08983024e0d144458909001a317c6d0880b118e1c144c78b69077e008c065882100e20dd411f808918ca2b8c6d48b99141e2f8c63b890c8047231c4c78b69077e00746028037039a1524011400f947628d42468a33008228dc4e18009145a27fc0408b67001e011c586865312c2)) (q (ReplayFast.packedGroup 5 0x1c0048c3b177a180400684c9146a28c44908a3314761fd44e1800b0c4228b40028a2b0bd230a439085170736362c5348739191613dc5b3867709e2006c6fe8da114722ea421585f3118e003c1698cb10d8e247c6468c711416232c59782a700262a1c2768a3b0fea13dc1aa8357161a0a0c47d810d105a271400840139b8e1f1c0298b69131e353c433400f8016362c6d080070cee000c276800918762ef4300800d099228d45188921146628ec3fa89c30c4228b40028a2b0bd230a43908517073617cc46387a109ee13c400d8dfd010e1c144c7837f00a61f3c6d48b991a9e2efa002ca35000613b40038a31124228cc51d87f51386002c31087a11b16002461d8bbd0c02003451684f709e2006c51c87390b6608c45348b670cee37f46d0863f12da003c6a783bd00260824543800519620cac62f82d9118e005c44985a10902152c39e834d143619bc07d83df02ae34e4079880b051a28f438283550029005e004800309ee13b42788a33146a001c51889210e72002c0028cb1177a29a40098601191630ec5168ba90032252c00b40198016362c6d080070cee000c2768a3b09e200245168a3318762ef4300800d0d762ea44a5851709920e6c16c88c7146a28c4490873909ee1fd45b3800f077a18fc4b6855f1a9e270c31087a11916006c6fe8867131e0dfc0298b690f9e371c6d487ad09822e64230898313162efc40a802503b232c46008c7701b5005e0138640800b28b451d87f516ce003c1de896d0c7e270c3108a390b6628c4363891f1416289459780df054e118400288c91436165c0b68699106a1c7436c4013945a13dc51d87f516ce003c1de8d4f12da1aec6c58c3b0c0200342648a310cee270c00d8dfd1b42309c06c80190e42145c6e3839b05b2231c3e3805316d2263c0108867196210ac3ce81088017000c2768007001230ec5de8601001a28b427b84f11466006c51a8a31124228e439c85b30992322c51d87f516ce270c2888dfd1b42382c1b8800b1456309c00b80cd0d7618fc4b6800f0e422ea428b8d4f01b20ef444980330e7a0e6c00981dd00321e3416c8dc704ae042c18c8b8118ee34e4095867b10160fdc66182bd141e358c0334017800613b451d84f1001228b4519800718762ef4300800d12961aec28b84c907360b6427b87f516ce003c1de8d4f0b52006c51a8a31124228e439c8a69191619dc4e185111bfa36847058c270c1210ac3d780191b8e005c65886c702ea247c50589dd165e00740338a0f1a71005e3bb8bbf00b61f1c0298d39002d002e060800a803325b406c84f70c7e157c51c85b30fea270c3d684c108c2205406f83f7054e) (ReplayFast.packedGroup 3 0x145e0004004800309e213dc2768a2d000a00e45194005946a28cc51c800309da28ec27884f7001230ec5168da1003637f400389c30fea19dc5b38a31191613245de89210e7218042d9800d0016362c3108005145630a454385e90e42296c28b839b001e224c2d0845309020e043c0877300220e442768a3109ee28ec3fa8b6706aa0d5c65b88fb105a20bc0888ad9008a0ef45d882c9147a09040868051010622ca008cdc70022190465886530d8e247c6468c710e6600b441a85a7151e06442c189830e8900462f988c70f8e014c5b4898f1a9e219a007c00309da))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x80000804000004000004000000000000020084010000810000084000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x80000804000004000004000000000000020084010000810000084000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj ends l holes seen dbl j0 j1 j2 j3 j4 j5 j6 j7 j8 j9 j10 j11 j12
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x80000804000004000004000000000000020084010000810000084000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [26, 31, 52, 59, 76, 86, 91, 101, 158, 182, 206, 215, 235] 0x80000804000004000004000000000000020084010000810000084000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 13 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 12) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 12 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j8.mp hpred)
  · change Q7.OrbitH7.ext p d 15 ≠ false
    have hv : Q7.OrbitH7.ext p d 15 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 38 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 37 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have he : (p i).1 = (p 0).1 := by
          by_contra hne
          simp [Q7.OrbitH7.layer, hne] at hs
        simpa only [p, Wedge.restore27] using he⟩
    exact (j12.mp hpred)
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
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 91 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 26) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 26 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j11.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by
        have hne : (p i).1 ≠ (p 0).1 := by
          intro he
          simp [Q7.OrbitH7.layer, he] at hs
        simpa only [p, Wedge.restore27] using hne⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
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
