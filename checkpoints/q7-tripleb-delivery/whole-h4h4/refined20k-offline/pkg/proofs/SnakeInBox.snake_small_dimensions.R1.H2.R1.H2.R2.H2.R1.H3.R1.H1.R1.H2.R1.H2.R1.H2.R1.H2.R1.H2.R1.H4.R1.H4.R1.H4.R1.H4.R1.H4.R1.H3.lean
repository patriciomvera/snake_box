import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xcb58f240)) (leaf 0x14227c4b88f)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x13466127c)) (leaf 0x1f636c6585b))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x1005f93f0)) (leaf 0x17e2ec5789f)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x17def42a6)) (leaf 0x7f0fc1f03c0700c0)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0x128820)) (leaf 0x1da2c45688d)) (.fork (.fork (leaf 0x10aa13) (leaf 0x14685c)) (leaf 0x1f63b4758e3))) (.fork (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x1368bc)) (leaf 0x3b06e0d019a3286204c)) (.fork (leaf 0x19e2bc4888f) (leaf 0x1622bc568ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x12581a)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xb215c2a849) (leaf 0x1428d4)) (leaf 0x1ce38c51863))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x1338b6)) (leaf 0x19231c62889)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0xf25dd256)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0x1d61bc35863) (leaf 0x14c868)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x10914b) (leaf 0x125643484)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x1ae2dc4f897) (leaf 0xbc5712e0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 7 6 (by decide))⟩,(up h 79 [80, 75, 71] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(inc h 37 6 (by decide))⟩,(up h 109 [101, 125, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(prev h 22 7 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(inc h 58 6 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 86 [88, 70, 118] (by decide))⟩,⟨⟨(conC h 4 (by decide)),(pinD h 45 0 (by decide))⟩,(up h 117 [118, 113, 125] (by decide))⟩⟩,⟨⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(pinD h 29 1 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 36] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 113 [115, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(inc h 18 7 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 53 [55, 49, 117] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(bitC h 36 0 4 (by decide)),(prev h 33 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 75 [79, 91, 107] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xd2d9e33a)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0x1408d0)) (leaf 0x1fe37c6d89f))) (.fork (.fork (.fork (leaf 0x16a0f41c835) (leaf 0x105e04406)) (leaf 0x1aa334648c5)) (.fork (.fork (leaf 0xfe1dc39857) (leaf 0x18c7112ae)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc11803) (leaf 0xeadce252)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0x390360680ca18822024) (leaf 0x1498e2)) (leaf 0x1de3ac738cf))) (.fork (.fork (.fork (leaf 0xae13c23843) (leaf 0x11de34270)) (leaf 0x1a233c48851)) (.fork (leaf 0x1a625449883) (leaf 0xb355f2bc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae07c0b813) (leaf 0xdfdb836e)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x144858)) (leaf 0x3d8770e81ce38863066))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x110e1a432)) (leaf 0x1b63346588b)) (.fork (leaf 0x1922a444809) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0xde0fc1882f) (leaf 0xfadee25c)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x108a0f) (leaf 0x16fed829e)) (leaf 0x2023e478881))) (.fork (.fork (.fork (leaf 0xc21442784d) (leaf 0x12d653278)) (leaf 0x1f23646b8d5)) (.fork (leaf 0x1b627c4e89b) (leaf 0xc3d802fe))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 9 7 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 111 [109, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 90] (by decide)),(prev h 24 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨⟨(up h 59 [57, 63, 43] (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [25, 1, 49] (by decide)),(inc h 16 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 34, 18, 114] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 43] (by decide)),(inc h 31 3 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 43] (by decide)),(prev h 13 5 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 43 0 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(prev h 27 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 55] (by decide)),(inc h 21 3 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 54 6 (by decide))⟩,(up h 128 [124, 120, 64] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 48] (by decide)),(inc h 35 6 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xcf597242)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0xe615c29813) (leaf 0x136e664ca)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x1035ff260)) (leaf 0x1c631461883)) (.fork (.fork (leaf 0x1ea1d439865) (leaf 0x1857032aa)) (leaf 0x19222424809)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0xe75c738c)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe619c31823) (leaf 0x153ea028e)) (leaf 0x1da3ac728ad))) (.fork (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x1378be)) (leaf 0x3b86f0d019e3286308e)) (.fork (leaf 0x11318f) (leaf 0x1d239c728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xdcdb2362)) (leaf 0x1ce2bc548a7)) (.fork (.fork (leaf 0x1b21642b819) (leaf 0x1438d6)) (leaf 0x1de3a4738c7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x10e615266)) (leaf 0x1d234464889)) (.fork (leaf 0x14624c41803) (leaf 0xa213c2684b)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0x12d82a)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x1696cb29a)) (leaf 0x3e47b0f41d03605c078))) (.fork (.fork (.fork (leaf 0x19e1bc2784b) (leaf 0x12964b276)) (leaf 0x1b235c4b857)) (.fork (leaf 0x1722644a889) (leaf 0xc05792f0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 8 7 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(up h 41 [43, 57, 9] (by decide)),(prev h 38 4 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 23 6 (by decide))⟩,(up h 97 [98, 113, 65] (by decide))⟩,⟨⟨(up h 58 [57, 50, 122] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(prev h 15 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(inc h 46 6 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩,⟨⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(prev h 12 6 (by decide))⟩,(up h 83 [84, 87, 115] (by decide))⟩,⟨⟨(up h 44 [43, 12, 108] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 115 [116, 119, 99] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 26 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 52 7 (by decide))⟩,(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩⟩,⟨⟨⟨(up h 39 [37, 55, 103] (by decide)),(inc h 34 5 (by decide))⟩,(up h 107 [108, 75, 43] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xd65a5348)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0x1ae17c2b853) (leaf 0x13be704de)) (leaf 0x1ce394718a3))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x10960b414)) (leaf 0x1ce35c648c7)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x2bf)) (leaf 0x7e0dc17827)))) (.fork (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0xee5d53a8)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0xd219c32849) (leaf 0x15eeb6294)) (leaf 0x2023c4688b1))) (.fork (.fork (.fork (leaf 0x9e13425843) (leaf 0x121e3c272)) (leaf 0x1e636c6a8d3)) (.fork (leaf 0x1aa2744c895) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xe2dbe24e)) (leaf 0x1d62bc568ab)) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0x149e8c516)) (leaf 0x1e23a4738a9))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0x113e2043e)) (leaf 0x1d636c6584b)) (.fork (leaf 0x19a2b44e88d) (leaf 0x17a2d44e895)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x12f82e)) (leaf 0x17a2ec5689d)) (.fork (.fork (leaf 0xf61dc39863) (leaf 0x1776e72a2)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x1a214426849) (leaf 0x13165b27a)) (leaf 0x1b23544c859)) (.fork (leaf 0x1422744d895) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(prev h 10 7 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 43 [41, 47, 107] (by decide)),(prev h 39 7 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 25 4 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(start h 7 (by decide))⟩,(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(prev h 17 6 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 52 [51, 50, 36] (by decide)),(inc h 49 7 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 33] (by decide)),(inc h 32 4 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 14 4 (by decide))⟩,(up h 85 [86, 87, 117] (by decide))⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 43 7 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 28 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨⟨(up h 57 [59, 61, 49] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 36, 104] (by decide)),(inc h 36 7 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0xcd593242)) (leaf 0x14227c4781f)) (.fork (.fork (leaf 0xb615c29843) (leaf 0x13f84e)) (leaf 0x1ba36c6a89d))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x1025fd260)) (leaf 0x118a2f)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1816fb2a8)) (leaf 0x18620c21803)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xe65c5388)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xe61ac32863) (leaf 0x150e9a28c)) (leaf 0x1e23b4758e5))) (.fork (.fork (.fork (leaf 0x1021041f839) (leaf 0x117e2826c)) (leaf 0x3b86f0cf1943184704e)) (.fork (leaf 0x19e2bc4f88f) (leaf 0x1ee39c6b8c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0xdbdb035e)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x1b21842c857) (leaf 0x14267d284)) (leaf 0x1d239462865))) (.fork (.fork (.fork (leaf 0x7a0ec1981b) (leaf 0x10d613266)) (leaf 0x1a232462889)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0xf45e1258)) (leaf 0x1ee2dc59837)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x165ec4298)) (leaf 0x1ee39c6b8b7))) (.fork (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x13b846)) (leaf 0x1be3646b8c7)) (.fork (leaf 0x13225c4a889) (leaf 0x11d80a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(inc h 8 3 (by decide))⟩,(up h 79 [80, 71, 15] (by decide))⟩,⟨⟨(up h 41 [43, 45, 33] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(inc h 23 4 (by decide))⟩,(conC h 11 (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 15 4 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 53, 57] (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 28, 64] (by decide)),(inc h 29 5 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩,⟨(up h 71 [79, 87, 103] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(prev h 12 4 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 48, 108] (by decide)),(inc h 41 6 (by decide))⟩,(up h 114 [116, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 25, 13] (by decide)),(inc h 26 5 (by decide))⟩,(up h 100 [98, 104, 68] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 19 4 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 51 7 (by decide))⟩,(up h 123 [115, 107, 91] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xd4da2246)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x13ae6e4da)) (leaf 0x2023846c8d1))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x10760740c)) (leaf 0x388390660c818a30842044)) (.fork (.fork (leaf 0xee19c2b837) (leaf 0x2b7)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0xecdd2254)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x14a8e4)) (leaf 0x1de39c678af))) (.fork (.fork (.fork (leaf 0x18e15c27847) (leaf 0x11fe38270)) (leaf 0x1b635c6a8d3)) (.fork (leaf 0x16a2744a893) (leaf 0xb5563234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0xe0dba372)) (leaf 0x1722c454889)) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x148e8a512)) (leaf 0x1d239c728c9))) (.fork (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x111e1c436)) (leaf 0x1b633c6588b)) (.fork (leaf 0x15a2744688b) (leaf 0x17a2b44e88d)))) (.fork (.fork (.fork (.fork (leaf 0x15e0bc1580f) (leaf 0xfbdf03de)) (leaf 0x1f22e45b899)) (.fork (.fork (leaf 0x1021c437869) (leaf 0x1736df2a0)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0x1a214427849) (leaf 0x12f65727a)) (leaf 0x1c23646a859)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x11f88e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(inc h 10 4 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(prev h 39 5 (by decide))⟩,(up h 112 [108, 104, 128] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(prev h 24 7 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩,⟨⟨(up h 59 [51, 43, 27] (by decide)),(start h 3 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 17 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(pinD h 49 1 (by decide))⟩,(up h 119 [115, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 99] (by decide)),(inc h 31 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(prev h 13 7 (by decide))⟩,(up h 84 [88, 92, 68] (by decide))⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 43 5 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 27 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩,⟨(up h 70 [69, 78, 86] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [21, 7, 87] (by decide)),(prev h 21 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩,⟨⟨(up h 56 [55, 52, 64] (by decide)),(inc h 55 6 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 36 3 (by decide))⟩,(up h 108 [106, 112, 44] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xd159b244)) (leaf 0x1be2fc4f88f)) (.fork (.fork (leaf 0xba15429815) (leaf 0x137e684ce)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x131832)) (leaf 0x19a324628c3)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x188f0a2ac)) (leaf 0x13a2540e815)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x1298a2)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1ca19431825) (leaf 0x156ea6290)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0xca13424845) (leaf 0x11be3026e)) (leaf 0x1a233c66891)) (.fork (leaf 0x14224446889) (leaf 0xb155b2b4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0xdedb624c)) (leaf 0x1ce2dc538a3)) (.fork (.fork (leaf 0x1b616c2981b) (leaf 0x145e84286)) (leaf 0x3d8770e81ce31853066))) (.fork (.fork (.fork (leaf 0x820f41d835) (leaf 0x10fe18268)) (leaf 0x1d633c668cb)) (.fork (leaf 0x15224444809) (leaf 0xf61cc2d853)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xf85e925a)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x16c6d129c)) (leaf 0x1f63ac6d8bb))) (.fork (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x13c8c8)) (leaf 0x1ae31c4b857)) (.fork (leaf 0x1b22e44c889) (leaf 0x11e88c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 9 4 (by decide))⟩,(up h 79 [71, 95, 111] (by decide))⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 38 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 98 [97, 100, 102] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 50 [49, 18, 114] (by decide)),(inc h 47 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 30 6 (by decide))⟩,(up h 104 [103, 102, 72] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(inc h 13 3 (by decide))⟩,(up h 83 [81, 91, 115] (by decide))⟩,⟨⟨(up h 45 [41, 13, 109] (by decide)),(inc h 42 6 (by decide))⟩,(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 26] (by decide)),(inc h 27 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(cycle h [41, 45, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 20 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 53 6 (by decide))⟩,(up h 125 [117, 109, 93] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 107 [99, 75, 43] (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xd85a9248)) (leaf 0x1822844e891)) (.fork (.fork (leaf 0x3583b05e0b015c29016) (leaf 0x13e675282)) (leaf 0x1d639c718c3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x10a60d418)) (leaf 0x1ce35c678c7)) (.fork (leaf 0xf61cc3583b) (leaf 0x7e0ec1782b)))) (.fork (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0xf05d9256)) (leaf 0x1ea2f45a8b3)) (.fork (.fork (leaf 0x1d21e434865) (leaf 0x161ebc296)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0xb61342580b) (leaf 0x13a844)) (leaf 0x1b635c69893)) (.fork (leaf 0x1ae27c4c897) (leaf 0xb956b236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0xe3dc024e)) (leaf 0x1d62ec578ab)) (.fork (.fork (leaf 0xfe17c2b84f) (leaf 0x14ce9228a)) (leaf 0x1f23a473869))) (.fork (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x114e22442)) (leaf 0x19a3144684d)) (.fork (leaf 0x11518d) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xff5f725e)) (leaf 0x17a2d44e83d)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x17a6ed2a4)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0xb615c2a853) (leaf 0x13365f27c)) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 11 4 (by decide))⟩,(up h 80 [78, 72, 96] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 59, 11, 107] (by decide)),(inc h 40 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(prev h 25 6 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩,⟨(up h 61 [57, 53, 29] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(inc h 18 3 (by decide))⟩,(up h 90 [89, 94, 122] (by decide))⟩,⟨⟨(up h 52 [50, 60, 116] (by decide)),(inc h 50 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(inc h 14 6 (by decide))⟩,(up h 85 [87, 93, 117] (by decide))⟩,⟨⟨(up h 47 [43, 39, 63] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 95] (by decide)),(prev h 28 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 22 5 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 57 6 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 45] (by decide)),(inc h 37 4 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x121812)) (leaf 0x14227c4b81f)) (.fork (.fork (leaf 0xe615429843) (leaf 0x134e6227c)) (leaf 0x3786e0db1a43284d05a))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x1308b0)) (leaf 0x1fe2fc5b89f)) (.fork (.fork (leaf 0xf21d439835) (leaf 0x154878)) (leaf 0x12620c09803)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0xe5dc4250)) (leaf 0x1da2b44682d)) (.fork (.fork (leaf 0xe619c32863) (leaf 0x14fe9828c)) (leaf 0x1f63ac718ab))) (.fork (.fork (.fork (leaf 0x10b13f) (leaf 0x11762726c)) (leaf 0x1be33c6388f)) (.fork (leaf 0x19e27c4788b) (leaf 0x1ea3946a8c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xdb5af24a)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0x1b21642b855) (leaf 0x141e7c284)) (leaf 0x1da3a4728c5))) (.fork (.fork (.fork (leaf 0x2702e03c0400720d814018) (leaf 0x10ce12266)) (leaf 0x1b232463889)) (.fork (leaf 0x1021fc3b83f) (leaf 0xf61cc1d833)))) (.fork (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x12c8a8)) (leaf 0x1ea2f45c8b5)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x1656c3298)) (leaf 0x1f23dc738b7))) (.fork (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x126645274)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x32c3584f09812e24843016) (leaf 0xbd5732e4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(pinD h 8 0 (by decide))⟩,(up h 79 [80, 75, 15] (by decide))⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(inc h 37 7 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩,⟨⟨(up h 58 [57, 60, 26] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(inc h 15 3 (by decide))⟩,(up h 86 [70, 118, 22] (by decide))⟩,⟨⟨(up h 49 [50, 51, 57] (by decide)),(inc h 45 5 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 5 (by decide)),(inc h 29 4 (by decide))⟩,(up h 103 [99, 111, 71] (by decide))⟩,⟨(up h 71 [69, 79, 103] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(inc h 12 3 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 44 [43, 42, 108] (by decide)),(inc h 41 5 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩,⟨⟨⟨(low h 28 [27, 32, 20, 12, 60, 92] (by decide)),(inc h 26 4 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 90 [92, 94, 122] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 51 6 (by decide))⟩,(up h 123 [124, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 33 6 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(low h 75 [76, 73, 79, 67, 107, 11] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x123896)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x13a66d4d8)) (leaf 0x1be33c4f85f))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0x106e06262)) (leaf 0x1ca354668c5)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x2b3)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x12a824)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x3903a06c0d019431044) (leaf 0x15aeae292)) (leaf 0x1de3ac7386f))) (.fork (.fork (.fork (leaf 0xce15c23843) (leaf 0x11ee36270)) (leaf 0x1a233464851)) (.fork (leaf 0x1a62cc49883) (leaf 0xb4561234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0xe05b9370)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x148689288)) (leaf 0x1e23a4738e5))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0x11161b434)) (leaf 0x1b633c658c3)) (.fork (leaf 0x13623445883) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0xfb5ef3dc)) (leaf 0x1822e45b899)) (.fork (.fork (leaf 0x10c16f) (leaf 0x150870)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xa213c26811) (leaf 0x13d84a)) (leaf 0x1b235c6a859)) (.fork (leaf 0x1b62744d893) (leaf 0xc4d82302))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 39 4 (by decide))⟩,(up h 111 [103, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 24 6 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(start h 1 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 34, 114] (by decide)),(inc h 48 6 (by decide))⟩,(up h 119 [117, 115, 55] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 43, 51] (by decide)),(inc h 31 5 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(prev h 13 6 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(inc h 43 4 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 27 6 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(prev h 21 4 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩,⟨⟨(bitC h 54 0 5 (by decide)),(pinD h 55 0 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x122894)) (leaf 0x1be27c4b88f)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x1376674cc)) (leaf 0x1c237c6d8cf))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x103e00260)) (leaf 0x1c634c61883)) (.fork (.fork (leaf 0xf21d432855) (leaf 0x1568fc)) (leaf 0x13a2340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0xe7dc838e)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xd219431825) (leaf 0x148860)) (leaf 0x1da3ac668ad))) (.fork (.fork (.fork (leaf 0xca13422843) (leaf 0x11ae2e26e)) (leaf 0x1c2344678cd)) (.fork (leaf 0x16224447889) (leaf 0x1f63cc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xdd5b3364)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x109159) (leaf 0x145683286)) (leaf 0x1ee39c63867))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0x134838)) (leaf 0x19e334658c3)) (.fork (leaf 0x18628c41803) (leaf 0xea1cc2a853)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xf75e725a)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x14e86c)) (leaf 0x1fe3ec758db))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0x12a64d276)) (leaf 0x1be35c63857)) (.fork (leaf 0x1722844c889) (leaf 0xc157b2f4))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 79 [75, 71, 111] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(prev h 38 5 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(inc h 23 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩,⟨⟨(up h 58 [60, 50, 42] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(prev h 15 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(pinD h 47 0 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 50] (by decide)),(inc h 30 4 (by decide))⟩,(up h 104 [103, 102, 112] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(cycle h [113, 117, 121, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 12 7 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(bitC h 43 0 4 (by decide)),(inc h 42 5 (by decide))⟩,(up h 115 [123, 99, 51] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 101 [102, 103, 97] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 20 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(pinD h 53 0 (by decide))⟩,(up h 125 [127, 117, 109] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 34 7 (by decide))⟩,(up h 107 [111, 99, 43] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x124898)) (leaf 0x1c22844e899)) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0x1418d2)) (leaf 0x1d6394718a3))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x109e0c416)) (leaf 0x1ce33c638c3)) (.fork (leaf 0xfa1ec3983b) (leaf 0x620bc1682b)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x12b826)) (leaf 0x10f1b3)) (.fork (.fork (leaf 0x1d21a433865) (leaf 0x14b866)) (leaf 0x1f63d479873))) (.fork (.fork (.fork (leaf 0x9e1342580b) (leaf 0x122e3e272)) (leaf 0x1b635469853)) (.fork (leaf 0x1aa2744a815) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0xe35bf24e)) (leaf 0x1d62b45588b)) (.fork (.fork (leaf 0xbe16c2b81f) (leaf 0x14c69128a)) (leaf 0x1f23a4738c9))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x114621440)) (leaf 0x1da3346288d)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x1ea3545a895)))) (.fork (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0xfedf625e)) (leaf 0x17a2d45689d)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x152874)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x1a21c42884d) (leaf 0x13e8cc)) (leaf 0x1111d9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 80 [78, 76, 112] (by decide))⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 25 5 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩,⟨(up h 61 [62, 57, 29] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(pinD h 18 0 (by decide))⟩,(bitC h 24 1 1 (by decide))⟩,⟨⟨(up h 52 [51, 50, 116] (by decide)),(pinD h 50 0 (by decide))⟩,(up h 121 [122, 125, 57] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 32 6 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩,⟨(up h 74 [78, 106, 10] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(inc h 14 5 (by decide))⟩,(up h 85 [86, 69, 117] (by decide))⟩,⟨⟨(up h 47 [45, 43, 15] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [115, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 28 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(inc h 22 4 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(pinD h 57 0 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 56, 104] (by decide)),(pinD h 37 1 (by decide))⟩,(bitC h 43 1 2 (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xce595242)) (leaf 0x17e2844f81f)) (.fork (.fork (leaf 0xb615c29813) (leaf 0x13666527e)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x102dfe260)) (leaf 0x18e31461883)) (.fork (.fork (leaf 0xea1cc32855) (leaf 0x15587a)) (leaf 0x1322240c809)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xe6dc638a)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe619431823) (leaf 0x1478de)) (leaf 0x1fa3b4758e5))) (.fork (.fork (.fork (leaf 0xa612c21803) (leaf 0x118e2a26c)) (leaf 0x3b8680cf1943184704e)) (.fork (leaf 0x19e2bc4780f) (leaf 0x1ba36c6a8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605409803) (leaf 0xdc5b1360)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0xf21642b819) (leaf 0x142e7e284)) (leaf 0x1da39462865))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x10de14266)) (leaf 0x1d232462889)) (.fork (leaf 0x14622c41803) (leaf 0xbe15c27847)))) (.fork (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0xf55e3258)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xda1942682d) (leaf 0x14d86a)) (leaf 0x112a23))) (.fork (.fork (.fork (leaf 0xde1442780f) (leaf 0x128649276)) (leaf 0x1b235c63857)) (.fork (leaf 0x1722644b889) (leaf 0xbf57723a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 8 5 (by decide))⟩,(up h 79 [80, 95, 15] (by decide))⟩,⟨⟨(up h 41 [43, 45, 9] (by decide)),(inc h 38 3 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 23 5 (by decide))⟩,(up h 97 [98, 99, 65] (by decide))⟩,⟨⟨(up h 58 [57, 50, 42] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(prev h 15 5 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 57, 17] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 41, 1] (by decide)),(inc h 29 7 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 1] (by decide)),(prev h 12 5 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(inc h 41 7 (by decide))⟩,(up h 114 [118, 98, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 26 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(cycle h [35, 39, 43, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 19 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(pinD h 52 0 (by decide))⟩,(conC h 8 (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 34 3 (by decide))⟩,(up h 107 [108, 99, 43] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xd5da4246)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x13b66f4dc)) (leaf 0x1d639c728e3))) (.fork (.fork (.fork (leaf 0xee0fc1c837) (leaf 0x108e0a264)) (leaf 0x1ce324638c3)) (.fork (.fork (leaf 0x1021e43a859) (leaf 0x2bb)) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0xca0b414825) (leaf 0xeddd4254)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xee1bc33847) (leaf 0x15e6b5294)) (leaf 0x114a27))) (.fork (.fork (.fork (leaf 0xb212422809) (leaf 0x1398c2)) (leaf 0x1ae35469893)) (.fork (leaf 0x1aa2d44a893) (leaf 0xb6565234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x12789e)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x14968b514)) (leaf 0x1d239c72869))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x11361f26a)) (leaf 0x1d636c658c3)) (.fork (leaf 0x15a2744888d) (leaf 0x1be33c4f88f)))) (.fork (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xfcdf225c)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x1021c434851) (leaf 0x1518f2)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0x1a21c42884f) (leaf 0x13065927a)) (leaf 0x1f23646a899)) (.fork (leaf 0x1b627c4d88b) (leaf 0xc6d8623e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(inc h 10 6 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 39 6 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 59] (by decide)),(inc h 25 3 (by decide))⟩,(up h 99 [100, 97, 115] (by decide))⟩,⟨⟨(up h 60 [58, 64, 44] (by decide)),(start h 5 (by decide))⟩,(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 50] (by decide)),(inc h 17 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 51 [55, 59, 35] (by decide)),(inc h 49 6 (by decide))⟩,(conC h 9 (by decide))⟩⟩,⟨⟨⟨(up h 36 [34, 44, 4] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(prev h 43 6 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(inc h 28 3 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(cycle h [71, 79, 103, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 21 7 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(up h 56 [52, 64, 40] (by decide)),(pinD h 56 1 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 56, 104] (by decide)),(inc h 36 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩,⟨(up h 77 [79, 69, 109] (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xd1d9c336)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1aa1d42a853) (leaf 0x1386694d0)) (leaf 0x1be36c6b89f))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x105603262)) (leaf 0x1aa334628c3)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x1578fe)) (leaf 0xbe15c0f817)))) (.fork (.fork (.fork (.fork (leaf 0x6609411803) (leaf 0xe9dcc252)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x157ea8290)) (leaf 0x1161ed))) (.fork (.fork (.fork (leaf 0x18a19426845) (leaf 0x138840)) (leaf 0x1e2344678c9)) (.fork (leaf 0x1a224446889) (leaf 0xb255d2b8))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x109115) (leaf 0xdf5b736c)) (leaf 0x1ce2bc53827)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x146685286)) (leaf 0x3b8740e71c431853066))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x110619430)) (leaf 0x1d6334658c3)) (.fork (leaf 0x15226444809) (leaf 0xea1cc32863)))) (.fork (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xf95eb25a)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x10116f) (leaf 0x14f86e)) (leaf 0x110a1f))) (.fork (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x12c651278)) (leaf 0x1c23646b8d5)) (.fork (leaf 0x13e2744d893) (leaf 0xc357f23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 9 5 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [41, 58, 106] (by decide)),(prev h 38 7 (by decide))⟩,(up h 111 [109, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(inc h 24 3 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [11, 15, 43, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 25, 1] (by decide)),(inc h 16 4 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(inc h 47 7 (by decide))⟩,(bitC h 53 1 4 (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 50, 98] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 9 0 4 (by decide)),(prev h 13 4 (by decide))⟩,(up h 83 [87, 115, 19] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(inc h 42 7 (by decide))⟩,(low h 115 [116, 113, 119, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(prev h 27 4 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(cycle h [49, 50, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(inc h 20 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(bitC h 54 0 0 (by decide)),(pinD h 54 0 (by decide))⟩,(conC h 7 (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 35 4 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0xd95ab248)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x3583b05e0b015c29046) (leaf 0x13f677282)) (leaf 0x1d639c71863))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x10ae0e41a)) (leaf 0x38c358670c818e30843046)) (.fork (leaf 0x1f61ec3983b) (leaf 0x7a0ec1a833)))) (.fork (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0xf15db256)) (leaf 0x1ea2d4598a5)) (.fork (.fork (leaf 0x1d21a432829) (leaf 0x1626bd296)) (leaf 0x1f23d46a8b5))) (.fork (.fork (.fork (leaf 0xb613c2580b) (leaf 0x124e42274)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x16e27c4b893) (leaf 0xba56d236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0xe45c124e)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1be17c2b84f) (leaf 0x14d69328a)) (leaf 0x1d239c54869))) (.fork (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0x115623444)) (leaf 0x3b06e0cd1943104604c)) (.fork (leaf 0x15e27c4888f) (leaf 0x1de39c578a7)))) (.fork (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xffdf825e)) (leaf 0x1822fc5b89f)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x153876)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0xae15429813) (leaf 0x133e6027c)) (leaf 0x1f636c6989b)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(inc h 11 6 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 59, 107] (by decide)),(inc h 40 7 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 25 7 (by decide))⟩,(low h 99 [100, 97, 103, 107, 67, 35] (by decide))⟩,⟨(up h 61 [57, 29, 125] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(inc h 18 5 (by decide))⟩,(up h 90 [89, 82, 122] (by decide))⟩,⟨⟨(up h 52 [50, 20, 116] (by decide)),(inc h 50 7 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 45, 5] (by decide)),(inc h 33 3 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 79, 91] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(inc h 14 7 (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 47 [43, 39, 111] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [115, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 63] (by decide)),(prev h 28 7 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(cycle h [83, 87, 115, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(inc h 22 6 (by decide))⟩,(up h 95 [96, 91, 79] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(pinD h 58 0 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 9] (by decide)),(inc h 37 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xcbd9031e)) (leaf 0x1be2844f897)) (.fork (.fork (leaf 0xb615429813) (leaf 0x1346614c0)) (leaf 0x1f636c4d85b))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x130830)) (leaf 0x17e2dc5789f)) (.fork (.fork (leaf 0xf21d439865) (leaf 0x17e6f52a6)) (leaf 0x11620c05803)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1288a0)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0x1021842c821) (leaf 0x1468dc)) (leaf 0x1f63b4758ab))) (.fork (.fork (.fork (leaf 0x10813f) (leaf 0x116e2626c)) (leaf 0x3b06e0d019a3286208c)) (.fork (leaf 0x15e27c4788b) (leaf 0x1722dc5a8b3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x12589a)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0xb215c2a819) (leaf 0x14167b284)) (leaf 0x1da39471865))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x10c611266)) (leaf 0x1a232463889)) (.fork (leaf 0x1021fc3b86f) (leaf 0xee1cc1b833)))) (.fork (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x12c828)) (leaf 0x17a2e45a8a5)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x14c8e8)) (leaf 0x1ea3545a875))) (.fork (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x125e44274)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x16e27c4b817) (leaf 0xbcd722e2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 7 7 (by decide))⟩,(up h 79 [80, 75, 111] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(prev h 37 6 (by decide))⟩,(up h 109 [125, 77, 45] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨⟨(up h 58 [57, 60, 50] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 48 [44, 64, 16] (by decide)),(pinD h 45 1 (by decide))⟩,(up h 117 [118, 125, 85] (by decide))⟩⟩,⟨⟨⟨(bitC h 30 0 3 (by decide)),(inc h 29 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩,⟨(up h 71 [69, 79, 87] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 44 [43, 42, 12] (by decide)),(inc h 41 4 (by decide))⟩,(up h 114 [113, 118, 50] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(inc h 26 3 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 63 [64, 59, 55] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 90 [92, 94, 82] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 122 [106, 90, 58] (by decide))⟩⟩,⟨⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(inc h 33 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x123816)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0x1aa1642a815) (leaf 0x13a66d280)) (leaf 0x1be35c6789f))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0x106605262)) (leaf 0x1ca354648c5)) (.fork (.fork (leaf 0xee1cc33857) (leaf 0x18ff1862e)) (leaf 0x7e0ec0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0xeb5cf252)) (leaf 0x1e22c457891)) (.fork (.fork (leaf 0x3903a06c0d019431024) (leaf 0x15a6ad292)) (leaf 0x1de3ac738af))) (.fork (.fork (.fork (leaf 0xce13c23843) (leaf 0x11e635270)) (leaf 0x1c2344668c9)) (.fork (leaf 0x1a625c49883) (leaf 0x11a804))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xae0dc0b813) (leaf 0xe05b924c)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1448d8)) (leaf 0x3d8770e81ce388630a6))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x11161b268)) (leaf 0x1d63346588b)) (.fork (leaf 0x11e23445883) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0xfb5ef25c)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x10a16f) (leaf 0x1706d929e)) (leaf 0x2023c470881))) (.fork (.fork (.fork (leaf 0xe21442784d) (leaf 0x12de54278)) (leaf 0x1b235c6a899)) (.fork (leaf 0x13e2744d81b) (leaf 0xc4581300))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 42 [44, 10, 106] (by decide)),(inc h 39 4 (by decide))⟩,(up h 111 [107, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(inc h 24 5 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨⟨(up h 59 [57, 51, 43] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [13, 15, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 16 7 (by decide))⟩,(up h 88 [87, 72, 120] (by decide))⟩,⟨⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(inc h 48 5 (by decide))⟩,(up h 119 [117, 115, 87] (by decide))⟩⟩,⟨⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 31 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 27, 43] (by decide)),(inc h 13 6 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(pinD h 43 1 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 27 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(inc h 21 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(bitC h 54 0 4 (by decide)),(inc h 54 7 (by decide))⟩,(up h 128 [120, 112, 64] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 35 7 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩,⟨(up h 77 [78, 79, 13] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x122814)) (leaf 0x1be27c4d897)) (.fork (.fork (leaf 0x1a61cc2b853) (leaf 0x13766727e)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1035ff3fc)) (leaf 0x1a631c61883)) (.fork (.fork (leaf 0xea1cc2a835) (leaf 0x15687c)) (leaf 0xba1340e80d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xe7dc8250)) (leaf 0x3b85f0b015e2a85308e)) (.fork (.fork (leaf 0xda1a432863) (leaf 0x1546a128e)) (leaf 0x1fa3b4758ad))) (.fork (.fork (.fork (leaf 0xaa13422843) (leaf 0x11a62d26e)) (leaf 0x1a233c668c9)) (.fork (leaf 0x14224447889) (leaf 0x1da3ac728e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0xdd5b324a)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0x2b03603c0600b215024018) (leaf 0x144e82286)) (leaf 0x1d239c638a7))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x10e615428)) (leaf 0x1d236464889)) (.fork (leaf 0x18624c41803) (leaf 0x1a233c2884f)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x12d8aa)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x1696cb594)) (leaf 0x1fa3ec758db))) (.fork (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x129e4c276)) (leaf 0x1ae34c4b857)) (.fork (leaf 0x1b22644a889) (leaf 0xc0d7a2f2))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 79 [77, 75, 111] (by decide))⟩,⟨⟨(up h 41 [43, 57, 105] (by decide)),(inc h 38 5 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(prev h 23 6 (by decide))⟩,(up h 97 [99, 105, 65] (by decide))⟩,⟨⟨(up h 58 [57, 42, 26] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(inc h 15 7 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 119] (by decide))⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(inc h 46 7 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 30 3 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(inc h 12 7 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(low h 44 [42, 48, 36, 60, 12, 108] (by decide)),(inc h 42 4 (by decide))⟩,(up h 115 [116, 99, 83] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 26 7 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(prev h 52 7 (by decide))⟩,(up h 125 [126, 117, 109] (by decide))⟩⟩,⟨⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 34 6 (by decide))⟩,(up h 107 [105, 75, 43] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x124818)) (leaf 0x1822844e899)) (.fork (.fork (leaf 0x3583b05e0ae14823016) (leaf 0x141852)) (leaf 0x1d6394718c3))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x109e0c264)) (leaf 0x1ae33c638c3)) (.fork (.fork (leaf 0xfa1ec3985b) (leaf 0x63e)) (leaf 0xde19c17827)))) (.fork (.fork (.fork (.fork (leaf 0x14a1941a825) (leaf 0xeedd63aa)) (leaf 0x3643c85d0b416628849032)) (.fork (.fork (leaf 0xd219c32829) (leaf 0x15eeb656a)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0xb613c2684b) (leaf 0x12263d272)) (leaf 0x1b635469893)) (.fork (leaf 0x1aa2d44e895) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xe2dbe37a)) (leaf 0x1d62b4558a3)) (.fork (.fork (leaf 0xbe16c2b84f) (leaf 0x14585a)) (leaf 0x1e23a473869))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x11462126a)) (leaf 0x1a23344684d)) (.fork (leaf 0x19a2744680d) (leaf 0x1ba3544e895)))) (.fork (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xfe5f525e)) (leaf 0x1822f45a89d)) (.fork (.fork (leaf 0xee1cc31833) (leaf 0x1776e75cc)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x1a21842884d) (leaf 0x13e84c)) (leaf 0x3b03e0700d91ac3204c058)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 80 [78, 76, 96] (by decide))⟩,⟨⟨(low h 43 [41, 47, 35, 59, 11, 107] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(inc h 25 5 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩,⟨⟨(up h 61 [62, 57, 45] (by decide)),(finish h)⟩,(cycle h [19, 23, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [26, 50, 82] (by decide)),(prev h 17 7 (by decide))⟩,(low h 89 [90, 93, 81, 73, 121, 25] (by decide))⟩,⟨⟨(up h 52 [51, 50, 20] (by decide)),(prev h 49 7 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 39, 45] (by decide)),(inc h 32 5 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(prev h 14 4 (by decide))⟩,(up h 85 [86, 81, 117] (by decide))⟩,⟨⟨(up h 47 [45, 43, 39] (by decide)),(pinD h 44 0 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 28 5 (by decide))⟩,(up h 102 [104, 70, 38] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 22 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩,⟨⟨(up h 57 [59, 49, 25] (by decide)),(prev h 56 7 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 108 [107, 112, 100, 124, 76, 44] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xcdd94242)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0xe616c2b853) (leaf 0x13f8ce)) (leaf 0x1ba36c6689d))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x1025fd3f8)) (leaf 0x2023045e8b1)) (.fork (.fork (leaf 0xfa1d439835) (leaf 0x181efc2a8)) (leaf 0x12222408809)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0xe6dc6250)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0xe619431843) (leaf 0x14785e)) (leaf 0x1e23b4758cd))) (.fork (.fork (.fork (leaf 0x1021041f831) (leaf 0x11862926c)) (leaf 0x3b86f0d019e3284704e)) (.fork (leaf 0x15e27c4780f) (leaf 0x1f63ac6d8cb))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2e05409803) (leaf 0xdc5b124a)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0x1b21642b849) (leaf 0x14267d4f8)) (leaf 0x1ea3b472865))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x10d613424)) (leaf 0x1b232462889)) (.fork (leaf 0x12622c41803) (leaf 0xda19426845)))) (.fork (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0xf4de2258)) (leaf 0x1ee2dc4b837)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x165ec4586)) (leaf 0x1ee39c5b877))) (.fork (.fork (.fork (leaf 0xde1442784b) (leaf 0x13b8c6)) (leaf 0x1be3646b857)) (.fork (leaf 0x1422644b889) (leaf 0x11d88a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 8 4 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(up h 41 [43, 45, 57] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(prev h 23 4 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩,⟨⟨(up h 58 [57, 62, 26] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(inc h 15 5 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 49 [50, 57, 33] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩,⟨⟨⟨(up h 32 [31, 24, 64] (by decide)),(inc h 29 6 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(cycle h [101, 109, 117, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 11, 1] (by decide)),(inc h 12 5 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 36, 108] (by decide)),(prev h 41 6 (by decide))⟩,(up h 114 [118, 122, 50] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 26 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 65 [69, 73, 1] (by decide)),(cycle h [34, 38, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 19 5 (by decide))⟩,(up h 91 [75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(prev h 51 7 (by decide))⟩,(up h 123 [115, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 37, 55] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 107 [108, 111, 43] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0xd55a3246)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x13b66f280)) (leaf 0x3846f0dc1b034050060))) (.fork (.fork (.fork (leaf 0x1d01e03806a0c812014) (leaf 0x1328b4)) (leaf 0x1181c5)) (.fork (.fork (leaf 0x1ee1dc2b837) (leaf 0x2b9)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0xed5d3254)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x15deb4294)) (leaf 0x1de39c5786f))) (.fork (.fork (.fork (leaf 0xa212423809) (leaf 0x139842)) (leaf 0x1ae354698c3)) (.fork (leaf 0x1aa2744a893) (leaf 0xb5d64234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x12781e)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x14968b288)) (leaf 0x1d239c728a9))) (.fork (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1358ba)) (leaf 0x1d633c6588b)) (.fork (leaf 0x19a2744688b) (leaf 0x17e2bc4f88f)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1f82f) (leaf 0xfc5f13e0)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x1021c437831) (leaf 0x173ee02a0)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0x1a21842884f) (leaf 0x12fe5827a)) (leaf 0x1b235464859)) (.fork (leaf 0x1b627c4d893) (leaf 0xc658523e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 10 5 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 39 6 (by decide))⟩,(low h 112 [111, 110, 108, 104, 80, 48] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 58] (by decide)),(pinD h 25 1 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩,⟨⟨(up h 59 [43, 27, 123] (by decide)),(start h 4 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(inc h 17 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(inc h 49 5 (by decide))⟩,(up h 119 [115, 87, 55] (by decide))⟩⟩,⟨⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 43 6 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 94] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [31, 55, 87] (by decide)),(prev h 21 6 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 56 [55, 64, 24] (by decide)),(inc h 55 7 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 48, 104] (by decide)),(inc h 36 4 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩,⟨(up h 77 [79, 73, 109] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xd1d9c244)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0x13866927e)) (leaf 0x1be36c6b8cf))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0x1318b2)) (leaf 0x1aa324628c3)) (.fork (.fork (leaf 0x1ea1d432835) (leaf 0x15787e)) (leaf 0xea1541a815)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xe95cb252)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x1576a7290)) (leaf 0x3d83f0780ed1c83305606c))) (.fork (.fork (.fork (leaf 0xca15426845) (leaf 0x11c63126e)) (leaf 0x1a233c66851)) (.fork (leaf 0x16224446889) (leaf 0xb1d5c2b6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a01c03005409004) (leaf 0xdf5b724c)) (leaf 0x1ce2dc578a7)) (.fork (.fork (leaf 0x1b616c2581b) (leaf 0x145e84506)) (leaf 0x3d8740e71c431853066))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x110619268)) (leaf 0x1b6334658c3)) (.fork (leaf 0x19224444809) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xf8dea25a)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x2dc3b83f0700de1a83302e) (leaf 0x16ced229c)) (leaf 0x1f63ac6d87b))) (.fork (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x12be50278)) (leaf 0x3d86f0d81ae34863096)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0xc2d7e23c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 9 5 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 38 7 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 98 [97, 100, 106] (by decide))⟩,⟨⟨(up h 58 [50, 26, 122] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(inc h 16 3 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 47 6 (by decide))⟩,(low h 118 [120, 114, 126, 102, 86, 54] (by decide))⟩⟩,⟨⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 30 7 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 10 [9, 12, 14, 2, 42, 74] (by decide)),(inc h 13 4 (by decide))⟩,(up h 83 [87, 91, 115] (by decide))⟩,⟨⟨(up h 45 [37, 13, 109] (by decide)),(prev h 42 6 (by decide))⟩,(low h 115 [116, 113, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(inc h 27 4 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 20 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(low h 55 [56, 53, 51, 63, 23, 119] (by decide)),(inc h 53 7 (by decide))⟩,(up h 125 [117, 109, 61] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 35 3 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0xd8daa248)) (leaf 0x1c22844e891)) (.fork (.fork (leaf 0x3582f0580ae14823016) (leaf 0x13ee76282)) (leaf 0x1d639c718a3))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x10ae0e264)) (leaf 0x1ce33c63847)) (.fork (leaf 0xf61cc2d83b) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0xf0dda256)) (leaf 0x17a2d459835)) (.fork (.fork (leaf 0x1d21a432849) (leaf 0x161ebc576)) (leaf 0x1f23d4728b5))) (.fork (.fork (.fork (leaf 0xb613c25843) (leaf 0x13a8c4)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x1ae2dc4c897) (leaf 0xb9d6c236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xe3dc037e)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xbe15c2781f) (leaf 0x14ce92522)) (leaf 0x1d239c64869))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x11562326a)) (leaf 0x1da3344684d)) (.fork (leaf 0x11718d) (leaf 0x14227c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xff5f73ec)) (leaf 0x1822fc5b8af)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x17aeee2a4)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0xe615c2a853) (leaf 0x13365f4bc)) (leaf 0x1f637c6d85b)) (.fork (leaf 0x3705009d1342504601c) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(inc h 11 5 (by decide))⟩,(up h 80 [78, 72, 112] (by decide))⟩,⟨⟨(low h 43 [44, 41, 47, 35, 11, 107] (by decide)),(inc h 40 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(inc h 25 7 (by decide))⟩,(up h 99 [103, 115, 35] (by decide))⟩,⟨(up h 61 [57, 45, 29] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(inc h 18 4 (by decide))⟩,(up h 90 [89, 94, 26] (by decide))⟩,⟨⟨(up h 52 [50, 36, 116] (by decide)),(prev h 50 6 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 37 [39, 33, 45] (by decide)),(pinD h 33 1 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(prev h 14 6 (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 47 [43, 39, 15] (by decide)),(prev h 44 6 (by decide))⟩,(up h 116 [115, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 28 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 22 5 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 57 7 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 57] (by decide)),(prev h 37 4 (by decide))⟩,(up h 109 [111, 125, 45] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x121892)) (leaf 0x1be2844f88f)) (.fork (.fork (leaf 0xe615429813) (leaf 0x134e624c2)) (leaf 0x1ba36c6a8cd))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x101dfc260)) (leaf 0x17e2dc4f83f)) (.fork (.fork (leaf 0xfa1d439865) (leaf 0x1548f8)) (leaf 0x14620c11803)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xe65c5250)) (leaf 0x1622bc5582f)) (.fork (.fork (leaf 0xce19431823) (leaf 0x15069928c)) (leaf 0x3b8760eb1c43285506a))) (.fork (.fork (.fork (leaf 0x10ca17) (leaf 0x11762744c)) (leaf 0x19e31c4784f)) (.fork (leaf 0x19e2bc4788b) (leaf 0x1de39c678c7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204406809) (leaf 0xdbdb024a)) (leaf 0x16a2b4528a3)) (.fork (.fork (leaf 0xc21642b819) (leaf 0x141e7c4f6)) (leaf 0x1da3a472865))) (.fork (.fork (.fork (leaf 0x102139) (leaf 0x10ce12422)) (leaf 0x1d232463889)) (.fork (leaf 0x1021fc3783f) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0xf3de0258)) (leaf 0x17a2e45a835)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x1656c3584)) (leaf 0x1ee3cc738b7))) (.fork (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x126e46274)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x114197) (leaf 0xbdd742e6))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 8 1 (by decide))⟩,(up h 79 [80, 71, 111] (by decide))⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(prev h 37 7 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(inc h 23 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨⟨(up h 58 [57, 62, 50] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 15 4 (by decide))⟩,(up h 87 [88, 85, 23] (by decide))⟩,⟨⟨(up h 49 [50, 51, 17] (by decide)),(inc h 45 6 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩,⟨⟨⟨(conC h 5 (by decide)),(prev h 29 4 (by decide))⟩,(up h 103 [99, 71, 39] (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(cycle h [99, 103, 115, 119] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 40] (by decide)),(inc h 12 4 (by decide))⟩,(up h 82 [81, 86, 90] (by decide))⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 41 5 (by decide))⟩,(up h 114 [116, 118, 50] (by decide))⟩⟩,⟨⟨⟨(bitC h 27 0 0 (by decide)),(prev h 26 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 63 [64, 55, 31] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(inc h 19 3 (by decide))⟩,(up h 90 [92, 94, 26] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(prev h 51 6 (by decide))⟩,(up h 123 [121, 115, 91] (by decide))⟩⟩,⟨⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 33 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(bitC h 10 1 3 (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0xd45a1246)) (leaf 0x3785f0a013e2684b08e)) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x13ae6e280)) (leaf 0x116a2b))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x107607262)) (leaf 0x1aa33462845)) (.fork (.fork (leaf 0xee1cc2b837) (leaf 0x2b5)) (leaf 0xf616c1d81b)))) (.fork (.fork (.fork (.fork (leaf 0xca0b412823) (leaf 0x12a8a4)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xee1bc34867) (leaf 0x15b6af292)) (leaf 0x1de3ac678af))) (.fork (.fork (.fork (leaf 0xce15c27847) (leaf 0x11f637270)) (leaf 0x1a233448851)) (.fork (leaf 0x3485909a12c25049812) (leaf 0xb4d62234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e15c0f817) (leaf 0xe0dba24c)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x148e8a288)) (leaf 0x1f23a4738e5))) (.fork (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x111e1c268)) (leaf 0x1d636c678cb)) (.fork (leaf 0x3285509a11c2304580a) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0xfbdf025c)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x1021c43786d) (leaf 0x1508f0)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0x1a21442784d) (leaf 0x13d8ca)) (leaf 0x1c23646a899)) (.fork (leaf 0x1b62744d88b) (leaf 0x11f80e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(inc h 10 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 111] (by decide))⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(inc h 39 5 (by decide))⟩,(conC h 10 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(inc h 24 7 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨⟨(up h 59 [57, 43, 27] (by decide)),(start h 2 (by decide))⟩,(cycle h [13, 29, 45, 61] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 50] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 51 [52, 55, 59] (by decide)),(inc h 48 7 (by decide))⟩,(up h 119 [117, 103, 87] (by decide))⟩⟩,⟨⟨⟨(up h 35 [39, 43, 51] (by decide)),(inc h 31 6 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 43, 75] (by decide)),(inc h 13 7 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(inc h 43 5 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩,⟨⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 27 7 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩,⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 21 5 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 56 [55, 54, 64] (by decide)),(pinD h 55 1 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 104] (by decide)),(pinD h 36 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0xd0d9a244)) (leaf 0x13e25c4781f)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x137e6827e)) (leaf 0x1c237c6d89f))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x103e003fe)) (leaf 0x388690ca18c31061842)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x1887092ac)) (leaf 0xda1341680d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x129822)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0x1ca1b432863) (leaf 0x1488e0)) (leaf 0x1da3ac6686d))) (.fork (.fork (.fork (leaf 0xca15422843) (leaf 0x11b62f26e)) (leaf 0x1e2344678cd)) (.fork (leaf 0x1a224447889) (leaf 0xb0d5a2b2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0x12681c)) (leaf 0x1ce2bc538a3)) (.fork (.fork (leaf 0x1b61742d81b) (leaf 0x145683504)) (leaf 0x3d8770e71c431853066))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x1348b8)) (leaf 0x1b633c668cb)) (.fork (leaf 0x13224444809) (leaf 0xee1cc2b853)))) (.fork (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xf7de825a)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0xfe1bc2782f) (leaf 0x14e8ec)) (leaf 0x1f63cc758db))) (.fork (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x13c848)) (leaf 0x1ee37c6b857)) (.fork (leaf 0x1b22844c889) (leaf 0x11e80c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(inc h 9 3 (by decide))⟩,(up h 79 [75, 71, 15] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 38 6 (by decide))⟩,(up h 111 [112, 109, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(prev h 23 7 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [6, 22, 38, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 50 [49, 54, 114] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 118 [117, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 34 [33, 42, 50] (by decide)),(inc h 30 5 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 83 [81, 87, 115] (by decide))⟩,⟨⟨(up h 45 [46, 13, 109] (by decide)),(prev h 42 5 (by decide))⟩,(low h 115 [113, 119, 123, 99, 83, 51] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(cycle h [41, 43, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 20 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 55 [63, 39, 23] (by decide)),(pinD h 53 1 (by decide))⟩,(up h 125 [121, 117, 109] (by decide))⟩⟩,⟨⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 107 [111, 123, 43] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0440780b) (leaf 0xd7da8248)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x3583b0580ae14823016) (leaf 0x13de74282)) (leaf 0x1e63ac738e3))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x10a60d264)) (leaf 0x1ce35c638c3)) (.fork (leaf 0xfe1ec3983b) (leaf 0x7a0ec1682b)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x12b8a6)) (leaf 0x17a2d4598a5)) (.fork (.fork (leaf 0x1d21c434865) (leaf 0x1616bb296)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0xb613425843) (leaf 0x12363f272)) (leaf 0x1b635c698c3)) (.fork (leaf 0x16e27c4c897) (leaf 0xb8d6a236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xe35bf37c)) (leaf 0x1d62bc558a3)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x14c691520)) (leaf 0x1f23a4738a9))) (.fork (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x114e2226a)) (leaf 0x1da3346284d)) (.fork (leaf 0x11218d) (leaf 0x17e2dc4f897)))) (.fork (.fork (.fork (.fork (leaf 0x820c416829) (leaf 0xfedf63ea)) (leaf 0x1fa2f45a89d)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x1528f4)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x1a214426811) (leaf 0x132e5e27c)) (leaf 0x1f637c6e8db)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 15] (by decide)),(inc h 11 3 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 43 [44, 41, 35, 59, 11, 107] (by decide)),(inc h 40 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(inc h 25 6 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩,⟨(up h 61 [63, 57, 29] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 90 [89, 94, 82] (by decide))⟩,⟨⟨(up h 52 [50, 56, 116] (by decide)),(inc h 50 5 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 37 [38, 33, 45] (by decide)),(inc h 32 7 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(prev h 14 5 (by decide))⟩,(up h 85 [87, 81, 117] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(prev h 44 5 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 63] (by decide)),(inc h 28 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩,⟨(bitC h 5 1 2 (by decide)),(cycle h [75, 79, 91, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 20, 32] (by decide)),(prev h 22 4 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 57 1 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 37 3 (by decide))⟩,(up h 109 [110, 111, 125] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xced96242)) (leaf 0x1be2844f81f)) (.fork (.fork (leaf 0xe615c29843) (leaf 0x136e6627e)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x102dfe3fa)) (leaf 0x1a631461883)) (.fork (.fork (leaf 0xea1cc32835) (leaf 0x184f022aa)) (leaf 0x15222414809)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xe75c7250)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0xe619c31843) (leaf 0x15369f28e)) (leaf 0x1da3ac728cd))) (.fork (.fork (.fork (leaf 0xc612c21803) (leaf 0x13783e)) (leaf 0x3b86f0d019e3286304e)) (.fork (leaf 0x31c3384f09011e2284300e) (leaf 0x1f63cc6d8d3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xdcdb224a)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0x1b21e42c857) (leaf 0x142e7e4fa)) (leaf 0x3d0760e81ca388620a4))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x10de14426)) (leaf 0x1b234464889)) (.fork (leaf 0x18622c41803) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xf5de4258)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x1da1b43284d) (leaf 0x168eca29a)) (leaf 0x2023e47b8d9))) (.fork (.fork (.fork (leaf 0x19e1bc2884f) (leaf 0x128e4a276)) (leaf 0x1ee3646b857)) (.fork (leaf 0x1b22644b889) (leaf 0xbfd782ee))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 8 6 (by decide))⟩,(up h 79 [80, 111, 15] (by decide))⟩,⟨⟨(up h 41 [43, 33, 57] (by decide)),(inc h 38 4 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(prev h 23 5 (by decide))⟩,(up h 97 [98, 105, 65] (by decide))⟩,⟨⟨(up h 58 [57, 50, 26] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 15 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 46 5 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩,⟨⟨⟨(up h 33 [37, 49, 1] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩,⟨(low h 71 [72, 69, 67, 79, 103, 7] (by decide)),(cycle h [105, 109, 121, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 12 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 44 [43, 60, 108] (by decide)),(prev h 41 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 82] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 26 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 19 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 54 [50, 38, 118] (by decide)),(inc h 52 6 (by decide))⟩,(up h 124 [123, 128, 108] (by decide))⟩⟩,⟨⟨⟨(up h 39 [40, 55, 103] (by decide)),(inc h 34 4 (by decide))⟩,(up h 107 [108, 123, 43] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0xd5da4346)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xee17c2c857) (leaf 0x13be70280)) (leaf 0x1ce394718c3))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x10960b264)) (leaf 0x1ce33c648c7)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x2bd)) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0xee5d5254)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x15e6b5568)) (leaf 0x2023c4768b1))) (.fork (.fork (.fork (leaf 0xd216424809) (leaf 0x12163b272)) (leaf 0x1b6354698c3)) (.fork (leaf 0x16a2744c895) (leaf 0xb6d66234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xe25bd24e)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x149e8c288)) (leaf 0x1e23a4738c9))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0x113e2026a)) (leaf 0x1d636c6588b)) (.fork (leaf 0x19a2744888d) (leaf 0x1de33c5788f)))) (.fork (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xfcdf23e2)) (leaf 0x17a2ec5a89d)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x176ee62a2)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x1a214427811) (leaf 0x130e5a27a)) (leaf 0x1f23646a859)) (.fork (leaf 0x1b627c4d81b) (leaf 0xc758723e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(prev h 10 6 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 43 [44, 47, 59] (by decide)),(inc h 39 7 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 25 4 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(start h 6 (by decide))⟩,(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(inc h 17 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(prev h 49 6 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩,⟨⟨⟨(up h 36 [44, 52, 4] (by decide)),(inc h 32 3 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 14 3 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 43 7 (by decide))⟩,(up h 116 [115, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 28 4 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 21 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 36 6 (by decide))⟩,(up h 108 [106, 124, 44] (by decide))⟩,⟨(up h 77 [79, 109, 13] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xd259d338)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x140850)) (leaf 0x1be36c6789f))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x105e04262)) (leaf 0x1ca354628c3)) (.fork (.fork (leaf 0xf21dc39857) (leaf 0x18bf102ae)) (leaf 0x13e25c0f817)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0xea5cd252)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0x3903a0680ca18822024) (leaf 0x149862)) (leaf 0x1e23bc758af))) (.fork (.fork (.fork (leaf 0x18a1942a845) (leaf 0x1388c0)) (leaf 0x1a233c64851)) (.fork (leaf 0x1a22c448889) (leaf 0xb2d5e2ba))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0xdfdb824c)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x146685508)) (leaf 0x3d8770e81ce38853066))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x110e1a268)) (leaf 0x1d636c668cb)) (.fork (leaf 0x19226444809) (leaf 0xee1cc33863)))) (.fork (.fork (.fork (.fork (leaf 0x15e0c417827) (leaf 0x12e8ac)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x10716f) (leaf 0x14f8ee)) (leaf 0x2023fc7d8bf))) (.fork (.fork (.fork (leaf 0xa213c26849) (leaf 0x12ce52278)) (leaf 0x1b235c6a8c9)) (.fork (leaf 0x13e2744d88b) (leaf 0xc357f2fc))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(prev h 9 6 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 111 [109, 103, 79] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 24 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩,⟨⟨(up h 59 [60, 57, 43] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(inc h 16 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(low h 50 [49, 52, 58, 34, 18, 114] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩,⟨⟨⟨(up h 34 [42, 50, 98] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(inc h 13 5 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(prev h 42 7 (by decide))⟩,(low h 115 [116, 113, 119, 123, 83, 51] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 27 5 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 23 [24, 19, 87] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(pinD h 54 1 (by decide))⟩,(up h 127 [128, 125, 95] (by decide))⟩⟩,⟨⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 35 5 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩,⟨(up h 77 [78, 79, 69] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xd9dac248)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0xc21642b855) (leaf 0x142854)) (leaf 0x1e639c718a3))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x133836)) (leaf 0x1101c7)) (.fork (leaf 0x102a03) (leaf 0xea1cc1a833)))) (.fork (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0xf1ddc256)) (leaf 0x16a2cc4a835)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1626bd578)) (leaf 0x1fa3d46a8b5))) (.fork (.fork (.fork (leaf 0x2943283505a09812c2100a) (leaf 0x125643274)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x1ae2dc4b893) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xe45c1380)) (leaf 0x1da2b45582d)) (.fork (.fork (leaf 0x1be17c2b81f) (leaf 0x14d693524)) (leaf 0x1f63bc768eb))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x13683c)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x19e27c4888f) (leaf 0x1ee39c5b8a7)))) (.fork (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xffdf83ee)) (leaf 0x17e2ec5b8af)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x1538f6)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x1a615c2a853) (leaf 0x133e604be)) (leaf 0x1f636c6985b)) (.fork (leaf 0x14227c4d897) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 11 7 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(up h 44 [43, 42, 48] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(pinD h 26 0 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩,⟨(conC h 0 (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(inc h 18 6 (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(prev h 50 7 (by decide))⟩,(up h 122 [126, 106, 90] (by decide))⟩⟩,⟨⟨⟨(low h 37 [38, 33, 45, 53, 5, 101] (by decide)),(inc h 33 4 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(prev h 14 7 (by decide))⟩,(up h 86 [85, 118, 22] (by decide))⟩,⟨⟨(up h 47 [43, 15, 111] (by decide)),(prev h 44 7 (by decide))⟩,(up h 117 [118, 119, 125] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(pinD h 29 0 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(up h 71 [72, 79, 103] (by decide)),(cycle h [83, 91, 115, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 22 6 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(pinD h 58 1 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 37 5 (by decide))⟩,(up h 109 [105, 125, 45] (by decide))⟩,⟨(up h 79 [80, 77, 75] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x337e0858cde99c3300c60c4cc399861bd266fc30f05f933763798cdb0e9e075a66dc1db0de53366618833099af06d40d88c1299ab115c2444cd3983e111c239844299a305543a2814e999f090c1208c16999b16642c98c1899972fbc60a86410c7e0c3417b4cc9850a0c02663c32505e933062ef8cc0998b085410b8c1299872fec2e08cc18bc6306265fc4910efa123265ec6c30d720bf265dc32705e932e62d585ad182932de17a8cb58422083c6094cb38b1a1bca5fdc6f50b7a2fec2e04cb1840e08146094caf83be079460b4cad96462cca630cc61136d32ae63089b4995331844d94ca798c226c2652cc61135d312662488ce994731244664ca19892232a64fcc491191327662488c69887310c4604c9b988622fa64ccc431179325e62188ba992b310c45c4c47988e228a649cc4711413246623889e991f311c44e4c8d988e226a645cc5d11253226622883c990f311441d4c85988a20e2641cc45106d3206628881a9897312c4054c7f98962022626cc4d0ff9310662687fa98af1fb462b8c410fbd31f662b87da98f71bac29e4c798dce14a263bc6eb071d31d6373837498e71b9402d4c718a72195a637c6ed00ca31b613d808e98d712443b7848e98d308346094c6788a2123a632c9c91396318e29d81a90de531864d58c211359317e377817f08b6133a61ec813102a30de1da80590de930e61e180690ddd311e44b8c1f1131310e45a845d116d30fe452872f114d30ee46880c911a531264618c271189316e44188810e52215a62ac86b011621b262ecc5d10fa21ac4368c4f18ba314c622887d18aa20b441e884f18ba3114628887d18aa21fc431886510ae212c41d8c5b1055313e420872510853156436886b10461c7c4124c5d98ba3154622883f18a620c46278821189620446248c3b187e310c6238c39186e2cc459787a0986f30dc3d74c3998721ef2623cc470f8d310e62187d4987f30fc3f24c3b98761fd2624cc49100531566228c5318a2312c626885310aa2104421883d105a20bc4118825103a202c3fe8c55188230f43ee87df0fb21f345d687ca98ab1fb43f387e9011a315262ecc4518a63144433886910ae3164427883d105e316e40d88130e32205262cc85710821c844214c5798ae1f2460d87ca98af30f43e64c5588221bb2622c833184a20d2629cc51189e207a628cc5118a631146208c3d0fde1fc43f487dd0fbe1f643e68bab0f95314e62687fe98a3312c4064c4f989e31346248800989f312c4074c4d8fee308c3fc4c4b900a30744034c49987631143f94c3b987e30ec3f14c3f988630fc3e94c43988e310c3e24c47988e31245978b2d0f3d312661b87ac988f30e43dd4c45987631043f04c3b987e30ec3e84c3f988630fc3e14c43988631145968b2b0f39311661b87aa988730e43dc4c41987630f43e74c3b987e30ec3e04c3f987e31045958b290f35310661b87a8987f30e43db4c3d98761efc61e8c3f164e2c943cb4c3f986e1e9261ecc390f6530ee61d8c3d16522c9c3cc4c3d986e1e9a61dc7b518731ba43d84c378dca1e8a61ac0090ece002a619c0090eca002a618c0090ec6002a617c0090ec2002a616c0090eb6002a615c0090e92002a614c0050e22001a613c0050e1e001a612c0050e1a001a611c0050e16001a610c0010e12000a60fc0010e0e000a60ec0010e0a000a60dc0010e06000a60cc6eb0dce1bf260bc6e90dca1bea60ac6e70dd61be2609c6e50dd21bda608c00b0dc60022607c00b0dc20022606c6df0015302e367800a98131ac40054c078d5e002a602c6290015300e2a98006980315440034bff8a9e001a5fec54d000d2fee2a5800697f315240034bf78a8e001a5fac545000d2fce2a1800697e315040034bef8a2a000a5f6c51300052fae288800297d3143c0014be78a1a000a5f2c50b00152f8e236800697c311ac0034bdf88d2001a5eec467000d2f6e232800697b3118c0034bd788c2001a5eac45f000d2f4e1ec800697a30f5c0034bcf87aa001a5e6c3d3000d2f2e1e8800697930f3c0034bc7879a001a5e2c3cb000d2f0e1e4800697830e940014bbf8746000a5dec3a100052eee1cf800697730e740034bb78736001a5dac399000d2ece1cb800697630e540034baf8726001a5d6c36500052eae1b180029753001c1b08004974f001c1af8004974b001c1ae80049747001c1ad80049743001c1ac8004973f001c1ab8004973b000c1aa80009737000c1a980009733000c1a88000972f000c1a78000972b000c1a680009727000c1a5800097230d1c0044b8f868a00225c6c34300112e2e197800897130cb40044b8785da00225c2c2eb00112e0e174800897030b9c0044b7f850600225bec1af00092dee0d6800496f306ac0024b77831e00025bac18d00012dce0c5800896e306240044b6f817a00125b6c0bb00092dae05c800496d302840004b67813e00025b2c09d00012d8e04d800096c301b40024b5f80d600125aec04f00012d6e026800096b3012c0004b57809200125aac04700092d4e022800496a3010c0024b4f804e00025a6c02500012d2e0028023000d2d260028021000d2d1e002801f000d2d16002801d000d2d0e002801b000d2d060028019000d2cfe000801700052cf6000801500052cee000801300052ce6000801100052cde000800f00052cd6000800d0005) (ReplayFast.packedGroup 6 0x32de1918cb69c73057405881289b6729845318d771b6536362978d8c9c6f30842b285350a2d38d660e805500a1358660f8287014e028a67ec1fb061a33f43a282fe9b0f306c6c34d75806235d26b1c6650cce358c6b04e33985a179c3154cff983a33fa62fc17518bd38c662c81809c5f084c65d4e2d910610c44404d9380f2307403081fd021e364a715c23d0e3a08da714c3f70ee60ff2713c14d0e720542712c2fd0eb20be2711c2ff0e8a0be2710c4d50ddd387e26886ee9c3b134c3774e1b899e1bba70ccc210a2d30be61786b2986330c43684e178b121bca619cc330681385661283da9c27170c37a4e118b7e1bd2707cc210321383661c86eb0789382e2e086f49c1316043784e078b1e1bca702c58b0de5380e60f80a29c0308b437a4dff84561bd26fecc2708dd37ee60e80509bf307143784df7983600a26fac1c30de137ce60f84429be304d43774def826e1bba6f6c1390ddd37ae0ea86f29bd307243784de78afa1bc26f2c1dd0de5378e0e986f29bc302443764ddf811e1bb26eec4210dd9376e60e83a69bb310943764dd788361bb26eac4230dd9313e20f86ec986b30d41a44dab983e12c408d84431b9311543774c91992237244458c5b1102220c44684310dda21b4438885b1b5621040418842989721041f788429b933724625886d10d6313c625886b1b9237546d5885d108a320c6cb8c3d18fe31046d38c7d0fae1c543ec4c4f90ae216c6278daa9bab210403888429ba701fc03d8c1298e730dc6394dd1920612644824c67892a319a6e7ccbf1af6125c60c4dcd8bce17b43804da79b4e1faa625cc4b10e936766ce8afa9b97367457c4dc9989621da61ecc3d102d365e6cb88269b8f15fc3784dc595ba1a9456f4dc3815e2dbc0944dc1943e079c5104dbf92aa138c4ab4dbd94c217945314dbb894a040c60c8c29182d36e64c88c59131d36de4b1896512aa255c4a48747128136d650f859b144136ce2f487009b6313343774daf838e1bc26d6c6f103921c4c0e34c5783360c6414e4c8b8bc217743804c5588e611d460a4c5982f205fc37785070dd931160b1814c98a7058c0a68c51823e04746094c5d88b61222643c1d90de5322660d8366988f11ec23b8c1498871bbc22984dd09a131262d985af182930fe50f81ef144136a66d48c3f1892310c64988b3188e32246438c5d18a2314c6228893110222544208c5918aa210c44183f11029315640d882f18aa210c42088831102208c412808907fe1bb262ac83d105620ec428886318aa21e2643cc871096322c62d885e9913322c62d8c8910c621ec62e8894987f30ec46e4da991de23b46d48c3f11bd36a664988af1936328c626cc3b11b5324e6498c4d189621ec6d48c8910c931364488c4b10ea21ac436888f11061cac4404c4b9b52218442f8c591b5732144234da9990a321c4264c85990a36a46d58c4b189a369c62b4dab987a20626d4cd971051369e6d386ed0fd20e2c3f34da78fce35543f44c2b933a30ac4cf4da593ae30a44ec4da393ca15c44f34da19b421bb4546827f151536865458d0d1519367e56a8d5915ad367657b831115e932065898c331629366e58d8c351639322664388511912365c629882c990f321c6cd8c3d1901366e6cb882a9b3304cc3774d97904630e44124d959102220c21e84371831364e02b80509b231bc42b0860b06d615f26c7cc25182d363633d86609b172b0415b8ac29b131a443434d8787be0da41b34d858dda35cc6c1c3dd07be30526c0c5590d1e1a1a6bfc1f50b361bc266accd518292eee2468d7b177630626bec5bb0de935ee2448bd7091935e60fb81f1182d35de5308a631a5217bc37a4d7582060342634c20918d12f76319863518292f565ea8bdd091535ce376841f1ace35c62158c189adf0ac41598c169adb01cc03a8c129ad716942d38c189ad31bd42e087850b85359e376841f178a106a6b2c5bd0de9358e21c843b0e01358633586670cca19a460c8433086a1c026afcac10cda2b0a6aec5eb0be230626adc5eb0bd217c460c84a10e01356616786970de131e637886f517f616f40ce8c789aaf05ec0608cd099fb07ec67e4d5580820e343794d538ab630526a8c6770ce21c026a7cafd06562bfa6a6c3190451352e33786750e01352631d86391829351e109820b07c234aa6a2c1d70de5350e484891e9a83255409f89569a7f100c20983fa9a7b024c3764d3b8b8a1bd269cc2851a1134de15c86fe9a6b196c3c3865e9a6733942bf4d31880210441fb4d258b463492697cae5185e2b9a689c60b1a2534b63a0814c9a57155c3024d2994c209145314d2795822b0c33d867d18313496217862a9a4707ec17c4d2183f60bea68fc4710d0d30e60338c390dd9347651e8a4c9a372a546168a969a232c046884d198eaa0bf268bc4d70ddd345629a8beb0cb9344e1f085570f1e1812677ccef161534466778b089a1f199c33287009a1b189413e86f29a17157c2be4cf5850a33d2684c30d05fd341e17f873f05e9340e68184209a0b053c39e814a9a071dac2114d0189ba135a67fc3dd074d33f618682f899f70c4c67cc10b05f533de18982fa99eb0c9466f4cf38f2a1a1a678cac1056a2b0a677cb0518622c1a676c6ed08361dec20e4ceb8236052a674c1110299339e2448781091533962ca85970e01338e1fa877b07e5)) (q (ReplayFast.packedGroup 6 0xbc6fb4ced8dda0f046764bd997b2122a799cbf70cad3be651c8a4b14b23be2798c6ef0d8e3bfa797c1e9182d3cb624a8c189e572aec7388ef31e532b145638cf1156a2ada793c51b1c313c964aa84e712ad3c8e18a8cd89e430c5c6194d97948a316e52a8a669937326c62d8d969e3f289c78ec9fd14253c6e48180f512093c66530825114c53c5e228865f17c2123a78acaab156d3c0e62e845b1e0538ce495893299cb02c40934bc39786345a5e7cbcf09ca339471987009e27255427589569abb29846ae8a6297872f245e18e0a97972f4c5e58e0a9c3b38745ec8db0979b34ec5e68d649e23147470c4f0f837a06ec6094f0d821a043c6094f0b9206127c4824f099372067c4dd4f0793723a444dd4f0588b61a8c62e8f039762123a77cce631d1e399453c8e67187a3be277ec4db1df93c061c486ec9dff1bbc26e8ec29dfb13843804bbb94b229aa5d9cba3173e2ecc5dd4ceb82ea33aa77dc6a318b93be67358aa51de63bde5568ef595722b12779cda1188233bc6e58ca31a2232b2778c4df18313bbe0ba86ec9ddb06f40dd8c509dd71bcc1c086a71c093ba637686230dda0f041c48dd69dcf1dc41fd4ee58752376a771c14b0e6e05425edcbe317b63882770cdd90ef2313a76fc6f10d1e14946f38bb91c113b761b7842b07f53b6e6608c190a42384a76cc1111daf0c4c17b4ed58dea14943608d649da71bc41b886991bcd3b4630783711d9f0ecc27a83f49d9b11f46224ecb8dde116c1e086c91b613b2621483af07f13ab675686ee9d8f0c9c3774ec59be21cc46f74ec388a63882760c0d50e5a036a67dc32719f53afe1db8429084d3af63548c5c9d770dac6444eb9987201946eb4eb79c2e38145f98bba9d6b029405a8e029d671bd41d686c10dea14947464eb1876210a41fc4d018dde114c6804ccd983233342978e069d5f18bc3188c149d5b0edc26f8eab9a2e1dfc70e4ea98cd219ac60c4ea7834a383a752c0ad01b13a8e189811705f53a56378802f1d293a860cb8e0e9d3f03b40788cce9d3b0a441478c129d37034439a80d29d3303b40788c169d2f020413a825c9d2b1bc40cd82cd1bf13a4e01880f101ad2fb62998e1897df2fbc5f686569d23067429386f09d1f29ac5368d2914aa28fc5224e8d8dea181c6b24e8b8b4a079c3784e899486295a743ca4314a53a165118a369b47368c5074e8393f2283a6d2c9f9142930ae6158da49d03256c4b74e7f92b625d26d3cc7d128939064978944994f24bc4a54c8d991a247a61dcc3b11f5329647188fa994330ec47a4e3f91c623d26dccc651b722892632cda318ca28426d1cda31c7e328465289c09b47368c4fd4e3f9c7e329c72089869c7f38f471f89709c7b38ec71e895c9c7731f471d894698fb31f46d3893098fb323463e8920991b3254646890a992b30ec64a88f69877327461d88e49a4b2cdc59a8c1b0076335c0144c2d8c1a30b46924dbb893e03ec6dd4e7d8a120dea73dc62706f139e635683909cef1b342fa4e758dba14fa739c1870309390e14082549b3b0a0402e4c81850207026cfc2e105bd321619f81469937326c6424d97993621c46cb8d9f1111327664d8c9d190221ca697cd2f1b3936866d08e429ce32afc5654e6f957a2b2a736cabf159139ae55e8ac89cd32a9c5594e67954e2ac2732ca7d18fd398e52f8a709cc329745384e5f94be29ba72eca5d14dd396e51e8a4e9cb3286c5174e57943a28ba72aca1d1461394e6478a0498c325ec6304e5192fa3182727c95312cd39364a889669c97254c4b44e49924e24ea649c929127936a66d48916992336a448a4c8590e2327264dcc9b190a212264dc84510b932b65868cac99472c345884e479c8e23fa626ce4711f936a67238da91201327e64f88e69c8f391c6268ca31936324464988b09c8f327c4754e45993e23a2656cb0f195933be5818cee9b3b2bcc6ce4e4395e236726e5caef1b9534be5698d2e9b432b446974c41959e310263fca8918fd30f65438c3c9a372a1468d8da1151d346e68d8a989b732834632cda313ed323e4e38c8e992f271464b4c99938632626d2c9bf1941368e6528da31b4a26f463289cc9b4b36944ed4da39b4627a2630c98d18c132ae4c58caa995326246544c2b930a329a652ce41194a30ac4c18db9132530ae61589a09c8325b471fc9591c7b250c71dc92d1b4f247463ec907191b23cc64acc3b11c132764438d969877367c61d8c9d192a22a44428c8c987730ec46a4d9f90de3206422885899071f646414d9b8fae320a656ccad1b36320458c4d9b9b362c82656ccad1b3e320458b4d9f9b362c7a697cd2f15c6367c56d4d2f9a5e2baa620cc4115c2367c56c4c419a5e2ba263fcc7f1b422a4a63fcd1b153930f661e8da1152130f668d8a9a991f323c61e8c6513a930f66d289e2991f368c4f84c97992e323c63289d2991f36944f04c979b4627ba64ccc99192e31944e84c979b4a277a64ccda313d932866508c9918ca273a64ccda513b932866d189ea98c331846508db91335328661589a8995732ac6508db91331328661589a6995332a46508db9132d328661589a4994f329c6508db91329328661589a2993f327c6508c91115a326264fcc3b11b1365e6cb8c9f192e323c4554d979876235a641cc831b2e30f463f8c4118fa369a686cd0d04fe1bb26adc5ef1ab5) (q (ReplayFast.packedGroup 6 0x40660af8d6d02993cb63518f2d08e2124a657c12916be2db46574d5587163554376501788b61a8c32b4c9999123aec64c50158a463d126c3cb971b0d404e13286fe991f140c62e4e01876210a41fd4ced8dda188c6764d8798aa361a6ffc6f51bfe1c6c7004c99806a1bc27c8c14d0e46054a725c30f1f8930c635d8c309c9f393c725895512ae25344a08747127d3dc608d8f709c4b0c6c35b8e24979f13a45e74c7f98fe3e42733cc7f1ccd32a66548c989cd3391c4894f919f2239a2783cf91155d346e68d8a6514ed325e64b8f07191e281a808cc9714053e4e64b8a009a37346c7c94c3d94f630f27f6c0851fd9403e69486f51aba128c2508db2a01b020c1f186eca017020c1f786ec999b33343794d159a6a1bcc32f865b0d56318c0e94ff597ba3fd27f9cb3d1fe53f3e5cd8fce97d72fac29a8d150efe19827c0cba11f013c462aa8f109e7713bc79d500989de13e4062814e9d9b11e47664eb5817e3ad2684c6370c7a34227c4c5631f11334e5ce8cd2a00f167c6bc85a11c213e6e15e8f9aa00b0cf418886b505f532966418ca49ac7343c6b184f307f1400e62c81751ecf3d9c37750018ade15b460a4de18dda34f43918de09fff1a546e34de78a4a1a3c6f34ffd85920b1437f4ffb94f230f27fcc63d0c6e0bda6bdc6a31af53fde01e8df69feb30546238455094e3faa7f9ce9d1e713fc6378869506e2379a7f7c3871d6d3fb60438c129fd711246f94f8987063e227f4cf3318313f9e19d82fa9fcb14c47828c189fc70bdc6fd8fe185160a346094cd397322e542538cd29fbf01e403e8c129da714947694e659cca399a7eecfcd1afe1bfa7edcc95191a350c78d88f09fb3299c7ebcf9314ea346a762cec50ddd3f561fc876907f53cb624b8f2c9fa72f8460c4fd19106220404b8f750dd935fe50f8d7f14413f3e5ee851f1c313f365108a1f03d607cc7e5c6f31b6a1bc27e4ca1f0ea628826bfcd7f03da1bca7e3c5b503f61bd26a9c5611aa53f1617b875705f93816379861f071238127e1c6ed0c3e375a7e0c0db0e2e0362763c3b71d8d3b9625483bf1dc931c63508c709f670f941d484a91f653efe06180c518252d7e0938b5f02513ef6377893f1b7e25244af4ef798823e4477b4fbb958a31027dcc61f0dd93ede07880dc9e8f3d1c37a4fb584020c4c1804e25864a042c7124fb38b720efc6ed4db792ca36dc49f89489f633aa432f4c878de6321c3a68d449a07340c3764fad89ea3eb27d7cf251e2630627d6c60b06e20fda69bc0791f51362e5608ac31b1634da7d5c0fd02021bfa7d4c0611bf53e6e15d8c170cf63e6a7d3ca79157230f47d2cf9115593e8e1d88c189c57318c7154fa184721d3411b4f9f8cc21df432d4f9d9846092c60b4f9b984630627ccc5371c313e5e0b3812696a302a414e4b5796ae2d4406b4cbb823632ea6eac903120a03ec0818c169ae310a46b84c4f8dda313c3bb8dd49c7b0e246274e4587c60fe277cc1990535366e0588f2b805e03140694e11984e30627a2c6f51e8a38426e2cdc51e553d966e28f651b3628b451d8a271df13bce6e28ef29ccb3d947324d1b9eca346a641cc831c8930ae7838c2a99333c1c64c4f0999063c2471e8974992f3c1c64b4e539e0e394a64fcc83193d30ee7848c831875391e6418e4698cb320c7838f0918c9368e7848c831e0e368a6d3cc831e12369a71dcc831e1238ea6dccf0919063c1c6dc8a3699433c246418ca09f2b3c246418e3d12dd32366418f09191932566418f09192932766418f091939326e6418f09193531f66418f0918fa252a724cc911c91324e6488c929b4337146d04d2f9b8a34ba620cdc5188139a66cd8e689ccf366c7334c3d9eca30f263fcf6514fe31fa7c9cd9b15453e466cd8aa49d233a440cf86f49f1f02dc7014b5381a62d4c06c4f8d819603346094f8b82a61c9c0aa4f8987be11ec75d4f87859a034c019803519c53e166a089629f071a2434687009f031bb45d1837d1ae53dfe60c8ea90a5e1972788c5351e213d1e3048f469efb1bcc1c486a91c2d3dee4aa814312ad3de6123824d0dfd3dde0db81b9182533e61938cf89eeb220c21888809b2f1bd45208d291b2d3dce0b981529ee305d403781509edf07840f186fe9edb37045098f6b93e627f27b4ca27145237044f98e829ecf386c3c18db09b5315643434c4d9a1a187c6f14c91990632446268f1b11e131366268da89b372a7c31e8aa09907229405988a69e133c2464183731b353c263788d9b006a320a783cf071e121bd27b2ca831e6e2a0276dcedb0de93d8e1f583bd1bb53d4603780c51ea13d06379861f1e813d866e888de9ebf00e40158df69a730c8c69c4ea581da3a927aec6810cfe19827adcc39078208da7accc15188e0fb41c18c889eaf14642968e189e673ccc32f4f55834e09cc11e4f5387d60fb460a4cd3982a352422c8cd29ea300ec0168df6975b2eb45d58dd6975f37745d78dd6977310ac5dc83fa9e9f10ac1b78edd1e9b1dc41fb4f4b885a10bc3804f498dea3a447a3c3b31ac93d163b98d3a9e871bb460c837f1ae53d0637986a70712311c75b4f3f8dda10a41db8ddc99ff0ef467f4f3d885a13cc1fe4d318de61a9c1c48e169b8f371c5fc8de69dcf10042088ee71a613cee27c80c1029d3ce60d18e0e9e6f3cdc309826f0de13cde30886f49e6b) (ReplayFast.packedGroup 6 0x35c2714c36d085638a2793c52d1e4d373e22a8df298cf319c60c837d1b9d33ae1f483e119d61bb2878c8f121e144062b390ff8c3e1812775cbb507f13c7e50586f30de227d46e08f1e97672ecc77550fd87ce3fd282bc47708aa415a87dc60907e943e629c90b2a1e3328487850f7870e407a5f6c51f0c662fb276ac3b31da943d678c8c1721e729841258a629c07045470150f19a863d846254f6994161bcc4ff8a131ed13d0e79f8f429f3b29845318f191f3a35727d1cba1174a439267fc3ab19fd405680a8fa299672fdc65950ef893e129460c50ed974e2e946b88dd90eda3cfa875c955214e255a874c535188d439e6b88f8106fa1de46ec50e59d52198469a852f08a63062871c6cb1a69380e0528e02a1c3082c68350df8d9231c25ecc4531a692f7e5ef8bd8a1bb13dc279870097972fec5e58c18a1b73f541fd837301a5344636b8d10a1b3056c0b681529a8f187c6a350d7969a034a6bdc4071ae2102c6bd50d59fbe1bb2869c55f08f641a2868c6730cf21c0285cd0b91829381e1f3836b07e934061de8d009dcb0f947724cb38de632cc3b68e06a19f174484f50cd82b605bc0a950cb895233fa688c1111a21432628f8f46a18f167c60c50c58b52186c3024dab888a36aa861c6f1005e37dc0e68dae98c334a451f4c99870e3262688c2c30582392a6e5cdcb1a213f6e3c586090b52421a6e2c303060e1bfa843c3e10c3a181284ed09d210d353e6a78dc4989742746258fdaa05f40bc6a78c609ecb40bc6a78f649de7353c7794e85a05e3a12784cc4b213a3c2272dd02f1cb534768178d1c9877312c61d4da3989642746d14da7989642746d34e3b9896427471d4ca1989632827cacc4b213a3e52646cc4b213a323264dcc4b1935350e84e8d4298fb42746258c7c9c9342747244c91a13a3244493893c99df353c6774d119a9e3442860d02f147142fe84e8924a17b427449150bba05e28ea76ac60f1da942e66a484590cad42de17f874305ed2f8e2288be320d93bc626e8ef09a4b00bc69250b5814e380a859c6c9202d42c6058830f053936e63118d3098cb42748178c4b18ca3a147e48db8a15f350449f4eb792c224ac7204d678712359c75b4e7f9cfe391a856c45d091142ae01990a9814e0b340694e3d8dda187c71e4c3584f230d27e4ca091f92282a6a7cd4f15fa1b2c57f4d4f9a9e1bba649d09d124a324a6dbc94f1b6d429e0a18141182d429684c907b0dde428e19186cb202d42860888e4aa13f1bd42d486091c15427648c811312353e163778941129a3e1284dc30d04020bda84cc20b212f0c9c83d50958222392a745ca1f1d16288283dd07b05e9424e7d28ab8a12315942b48c149a3f1a5468f508f82ea3f7c0a8508d9d0230aa845c1751fbe3b8a844cc371a6d421e6258dd51fa23f6a842c17501023b8a7cfc30f02512fd65fa8c031f3d420e2b39082992b312c376886b1eea325264ecc9d189721044218c4b01061bb25fec9351292412a5f8cbf117fa3e7a690c3271a41420e30f8590a07f019481f50819f26285a83fc55d0ac6305283ecc1300c608ca83dc75d05f541e625684af182941de1448e4a993b327464d8f7510d934ee37a86071a7541d67f6827320b941ce3c58686a0e31a8c3168686a0df31642768d04a0db19743c4865e9d971bbc2818ecaa0d70fec1fc8fd5006a05ac069501384be404a708c24b0bd63842834c3871d770f9c75d4d79943e35e45104de19c8e257c4b95007943e401c5104b578dda00dc5ab8de09b33044419d8f9096cf2d9c6cc4cab8c1232aa77cc45b0cc535be0ae80b11c722d4c06c8b5f16da35bc77c8c16a04f029c14e4cab8766171a654c49f0915358605b8d609c8f391c6544c619c8e393c4a78c6112c6394c4bb8e59195634747c98e5d142e39945158e6b1476409c7794c2b9c8e30aa833ce47195539467238e509ce3391c6304c659c8e31926d1ce471b4536e67238db89c23384460b4dc5956a3c1c55c8dc51ce22aac7798aa91abe2b12832c1730295418e088815f1f2130ce1848c32a0c31bbc281845b076e3d9a82fc1ff0b6a1bd282ec26103f20972689c61f1a25416e058815d1e1a015c0935059973a2e641c4901ea0af18d47f55055822e08440308e349c67258c6db8dbf1c65414e19384590ddd414618c8126a09f114424d848e9fdf15a47f7504d943e1684510504b9a82257a774cee90a061bb26e4c30b1865408e62c90231b9231aa824c569070e385a797c6570f22196276bcac1158619f476b4c3f943e288461f8f2ea08f02cc14e504597462e9c76d4fa39f461bd2821cc291831330e62c81529f473e8c66150418706323a80ac6f50bbe405281fc1751b3140f630d8d2aa07704f409d86fea07311f40ae8f909ad7287c6b58a20a06f3bbc7714eb19c021da4758503588760dbc1f95033886610e46934e47930205ac4bf4e699cd2391c81888f89c8f391c48850319206241439d88f0a05f28d451981ff0b6a1bd276bcac11f362b0a815c50320552ebe1e08bae996332c476b502d81e603bc37f4ddb8756376a815c0810dd940a66288fe11c05409e5248ac514b22ae45358ffb1f49409646f8ca5121a243c78d88f11c7d408e62c81751e021232696cd2d029d408636583230cad386628e8c491c31407e6238488a03b0e24647501b94ce29a46de8a511d0d)))) (q (q (ReplayFast.packedGroup 6 0xa341459025222a434c88d8d810dda1a1c7c88fdf2116356434580c51f7e3b8c377829b196a30747d48c59172205c422d8b83180e41ec60a901f00a63c0c16d90a30d963fa416e85850cbe32145e782bd1c4205142538e38a04b44647398b850dae0cf436c90a105160a3418780b1155204440ae896b15da23c45398857193a409485e8ab50d462b345058e311a820c9c6908cf9211e28fc1088cb50dda21ac7df8f7521e205340a990d9126a2d345c880d3059a0b2c163829313e60b6c56082e3205e36747e68fdd207633640958b6118e538c636b833d0db24284145828d016204440ae86a31c62084465a8fbf029a3e440a98b4d1722034c06d82c717a138c6377845b0de644647398b850dae0cf436c90a105160a3418780b102220574666878b0d4641ec5c690a30d96318c32f8e311f223f7c13d847d018a3efc771868700c23ea462c8d590476014c77d848f05362df46aa8b83057a305c16d8d7502060b8c0688c8116aa06fc66d4e318dde116c35186cb1e662e3418781110c121bb41f085030c0a38c423e8f17191e3c0c60c841520c2386c2758e389c631bbc376850308b60c3c058811102ba1a8c0a681531c621bbc1d98f4f1de23d9c710840309763912718ce39024e2dc45ad8e311fc2060c5a68d9f01a60b1c16d4b858db204440ae833d199a1b5c3c586a30d1e1a1c23e814d170a084486b4b85867a1b640ae81110d461e2c666868f0d0e11f40a98f910dae2e14193907a970b2e440ae833d0d4602c48508297170a036286bc15d016242847f0829721ad39ce36c811102ba0cf4666896b0dae2bb442b8c9d11be23c471f911914e6409485e86a3159a1bc47398111067a1b5c87986f1042242841668f64a1e743cc351878b0db20cf466691190dae34543438111199a376a879d0f30ddd39ce55480b1061e42841668d9b05360a341459117170632d483d8cf9171a1bbc49f82db08b61b2c1728f330cbe39cc33e82bb057a3e745b9847d223a350c49a8eb712e6391c64f901d0dda3f7c7d48ee300a6316460b8d7518d5327e4fa8857193a409485e88df193e39a485f8939129a38cc4bb90671f261bc41668d9b1926393c7388e5314a21bcc5058dc11cb2285c51590bb1cb639747328f1f2182292c52c8a6b1ff6353c7eb8a67203629547428a451d0628fc615905b1b2636fc5fb8e80a23b240c4828dd5184a43ba5b9cf9102a63f045b98e30a2370f848804d8188fa311c7c883e522021bb2879c32720f53d966cd8fe0a05f237c64f8e69217e327481290bd127236dc4bb90671f26285c6498e4f1ce2394c72c8d1d14a240bc7b28f1921e6284c6ea89fd18fa3782715c9351d6d376e83d845b0d96191c32f4d1582220574666860908fa11ec0a68f9102a640343028d0d1a2a0c9c098823318c6405c7e784cb0992376c6234d1597221bc435180b11f822e165c28bd196e60b6c7188e7305c9366e0ae8d9a9d6f24fc7de89491d6d34f64b98e4696ff014c6fd50a5834208ca5fbc8570dda21ac7ba8da6a2330cec88c4e438342383a603c31f060a0bea6e4c1691b912ec637881b3218600bc12b8df8a2331b6488c4d0f9e3e430288cd11902ba04440a68085010e1b5c6304f838d1a3e0c68786c50cbd445e18780b1059a3f8414e5119a23211f4105911704e61a8c08880c1199a2ec437783270dae41ea5d8c6ed08b6323c281848f1762301a7f4cf171fd1301e8398c070dda140c1f0820b0dae17ec36986d51e7e390c5f08c1917ee4292721c45b0dda197c32e86cb0d8a318c1198f4b1872340a88cc6d92231356e31e862d1d2f0b348584ef380f601846ef4ef59cd63e9477a8ef2a23311f40408111018203147718c59172205c40ba86ef0c12445c0888efb0d46116c2478ccd223241cc6038d591aaa3c0c0ae8081041609cc36b86d30daa180c74b90b1061e02c47f090a520f60a6c7d480611b26014c631831f0d962e0c61b823b1e2e197c16d8b7d1ab63e6c15e82e31c26305c7218d7504a61bc45bf85751c0234f274bcc0708b60204139868f0de206cc82e8e9717a209947548d150cba1b2c6318e2b05f6336c5c48f6ea233161c10586d72149333631e86372141445e88b8ccd0db21b5c088911701023b8c62c86a308fa03040ba86ef08b6123c062815d0416446437886f31b0211f4377845b0416159c31690e320e1360618780b1059a392c7f0907b05363fe46ba8fa900a61b2c6c04ccd8db236626c0c65f17cb0aec15e8c1697a30ec46b48bd11b9a2f941fc50e3a0f6191c8715119a22e1b5c88c86d90d461bcc23e8d8101620c3c10582750ace02040ae8111018203140a88c59172205d416c86ef05c6407477d8f0308b6390c6aa907b18c23fe418f86cb20423ea40308d9300a61a1c2fd8f1718c634f46ac8ccd04760a6c2f88b7d16fe094a88cc6d91b3136063168d809b3305746cc51178de61a8c37686d702ba044488b80c108fa407484c86eea22f1b64088814d010e0214630cfe11c95406e5238a552036318453351158c723c425b2c2ef196a2d9414e51138416099c03b825ca223442c7434b51861e2d42632c6bf0d7a1c026d1cda318ca3a14887cdc113e5443618282fc9787137c5e1510b9d063a127ccc51d1f31442610582671d2d3f963648fe5202d441e25384a9182944165ca90b89bef35546fb51039852) (ReplayFast.packedGroup 6 0x3fa28abc6c90bae1bbc8ac811b02ea455a836c42d1ae210bc2288d5120d92d9636b86f122321a8c6ad811116ca082c19d8c0717c60cec08886a304ea02048428d991dc61bbc23e8c59172205c4364845b20e6317480b90df1ab2355463186f31b9206cc66d4be384162f8c193913297c71bb437786c908b60f042818f33202e386c2ea8be31ae20f846814b6596ca0444378815d22321a8c7ed86090dda0cf47c880c3018a32d48aa86ef064e41ea8aac6ed02ba04447c8847d1ab61b2422d90170baa17648ac900b1dc6316462f8f051fd213ac7cf4b658de244643518b6502c6455419d807722261bcc29c85670c36385c6dc83870dda44247b881b9036e1bbc62986c919563efc60e90b8a2ab2d940b191550dda433c37886a3223242ac30483b31dca32ac882833d1fd632ac77286f1059a1824019826d061a37d463886f30c76186c87e4feba13e0c6c638863d0c7635247e290fd1836186c6288cb51fd5433e377833d1ee12d9688c91550dda2d9419d90cf0dde412608d9084a19f1bc404082750676082c1d986a30d923b946558c47219e32ac364905d03661bcc29c861b2091433e8678bb10de614e430d9048a19f116c3648ee318b2400c78290cf07763fa418d8ff8a093412485c4b658dda4464351860916ca0c9c08d817522a614dc31c856d195640fc22e86570bae0cf48ab8604a2a72d9408d83270d46446437691530c120ecc8ad811b064e07ec19e907aa2b7456c107915d041e08447df811b064e1bc4166860907662e4c1f2833d21163e4414680a702d632f483583f518f22ed401a8e7d18e9457619e908b183e0a3486190fca2b7046c193833d20f5455e8058ee2a18732f42e5909e9cfb39f42954b658de21a8c88c86ed22a60b3430483b30dde3b94655910516ca44643778cab03f60c348614b65a13e0c6c861833d18e218f46a48fc518362d92882c6c90b96173488290fc99571b2429b8639202d430e88c86ef1dca1bb430486f1067a31c431e863b1ff23524800810f023a306c1f390c518263fae37981b11c8531c67728c4708b61b2437882cd0c12405c63885d50bb21bcc80190fd183e129c7f5828b1fbe3b8c0878fbf218543f68008c1507ce18128a9c6090d8218b48a9862d0d923b9480b91490baa14dc87e8604a2a71bbc193811b207e117483691531956147c3229073188e0f948ab91598f1618128abc5d70baa3cba8aad1191fb6082c8a883272265454e2e685cf1e5d36e637985391b71454637786c90782140c22d8f6698b7316c61e50c194524302889c33b222542ae0b180c3215544e689c895ea29f3ddc79a50259ae2360c1fd4f1f94aa3c7c8124d318de6187c69850598a0641628a6c883013222028a5c33d0dae32da640c27b190145262b7856d1fe9451e8018ee2a28b0a94396829e9a4b01f4692514386360c346b2514182f6055a890c16300ee4484713847d1e053d467768f512251310e3bb8c42a27f3ccc89ec6cb0d8e44ee105907a9dfb31642474c27984e30fa81acef1206a3bf289ccdbf128144b68968c2a9b1f2b045618d27057a0aec6c7502980f201f47ef80a7205130062978c010cc139160b58e44a26f3efc0a651358cd214bc330513382360cec83d5047805e36ba825d04b0ddd3c1e7838ab8a22709cc0d991129fd711646f98feb208d2ec637881b31762031489451319fc2426a897c59f03e230ac88e912d9b3a3a02895c11b1a4144a608f811d18a23f84894509d85421d7414d50f390ae237c8798d4318524272863c9f50de21bcc5058dc122153df67be86f297631bc408e811f1eee082c1668bb118a23f84721504d943e288482690c69efb311c29a8f7ca1871bc4166811d023e335c861820f0516390a861c11d18a23f7c8615129996a390a893c37f189d44963388f4a9dd73bac1fa51238cfa3e6a622cd6d1889448603b8c44a23f284c5aa4d4f9c5635044af505988aa4162649c2852141327e347862d20e532ce5308a630492093c37f5119867a446436b90a0a1c30c8c8704c01980232ca75bc11105220a3c6cf5119850a44627a8c1bd1ea12dce1668f2a9bb725dc8334d1584b202140438e9d1a0d3a9e19e81111f2131a60438c691d4d336e7b78cda9c2309447084dc9866609946e44f9f81623e7a6fcc90d217937d66fa8df89d4f02147f68f771d4d43ce42b88df1a86312c7858d949ac3030c6b0507d98d241f2640c21119013e3e0528f8e9a470c4c69150d79b7624126cfcfed02993d8e1d68f6296ab289c8604fab89d6386a6fac1cb1be9446636c9118a1871bc40da90c2a2330cf488c811102ce3eac06280c3196a1b5c058830f18c241ec67c80731c6a01543778151187204ac093845b0d9631642718e1a9f570444622807500e61b5c6304f6389523d8a87aca6114c643d412782491f553206030823297a32f945614c7388a619ac2268b6189ba37f26e9cdd31f5133666a18934a07719343258d649b3b350c720502f94c2298c78c8e109c63114c33e8d34a1db0edc8764bcf93fe284a708c5f11c2133566238cd4a15b42b46f84d8194aa446e5139025a18229127b4cf6921812e167818fe89f8305740608fc0a2331b6488c4e73a1d630a47d75119a23205740608111067a03ac0a95119a232182435186d70db20cf43c586d30daa33340ae81111ce62e14058830f2142)) (q (ReplayFast.packedGroup 6 0x44467b512f8436088411c4e779cee0dda656c45b1e6533be6778caca18327d43788b552182287c510912f1d054506088815d1fbe450267bc1fb19ed327e36c8c9e9f7b3ef469e4c1f893612743804c9f993e1bbc19e911916ca307c884860f02360c94292868f0d4605742af8cc71d6e05347c78e251f6a31a47f68d6505ea30841d58c4719e5331e08d847d01861a1c6798c690c7a331a884c6d70f164424303811b064a149434786a322ae402c03e8079207a456474e86f31a1a0bd417e831b0eaa3d1474685c907563f3c0ae9129188e423c8398b7517ba0dac75d8d9119ba160a884cfdb0dd933766aa81e719b9327e64f8c1f16ca446419e91089fe71d7c17b51098a4a1a3c35186d70c020444884815d1fe605745f680c11d6e3ad25f6c15d0dda1a3c3518bed1f121bcc3a781b317223adc5c18f39219d3fce6c88ff30de62fb43998e270182096412d8d151d6e0ab47078e029fe70574351874f1fe611f40618b9120e63c3c60e8bdc9fe7057475b814d1706021c12d82af1fe52e4623e80c320e631a431e8bdd1c1e30747df51098dae149434786a3221217ec36b80811dc605ec0b88b9118b2183c292868f0d4637240ae8d9908fa030c8398c690c7a341c17b8ed9221a0ab418d8d65179a0eac5ee8ebb20d23fbc6aa81b304ee336a884cd910a4a1a3c0ae8d9908fa030c8398c690c7a2f7476c82f70756442264fcc1f22321a8c7ed86ed02ba3a9c23e8c9e9e4b42347928f7b2012220c4408d95013230a487550e1993638fa64bca2b217d31a610a82171fda44da629c20b18a53ad675a815d18d2389a60fcb65183e0cf436b8c9721c13dce0608f7297db1bb45f68ee920b23d4a60fc6d90dae1e2c36a86d322321a8c5b2833d1fb618243768c1f22322d9464b86f10db23f6c3768d2502ba044475380c32295307e3798bed0c36431480583e707ca2f7460a8c1f02ba04447538d5702a2311c0628c59204641cc5d9868921561d7c74e8cb5200a3a8c80a849b1916422484f50ab8222452a886c31d22193e2e62c8f8aa19f0abc7014c5386460bd2676c6ed0712140c6764f7181823b2a6f9c9f31be5442618d8e8c9b73363c5624d4f925624cc6538d4ea227296c5355155920603fc4824df39b4a2d548608db514163a0a7cac92b1c7642348578f949a77181c69d87751c2540d61428e96a013237c8468f951e26435e86b8902a253030c7c74cd19f7e334272dc90321de241264bc28516c9367e60e8e9c9c07057419d8e031b3d3ce610a8f38a1db43b4376505b967a2cd482d4e198ab62e7470c4e519ca2325a738ce71192d394e7288e52994739c47294cef99de328a85dd0bb1cb5303685d8a4aa17f42ec5244e699cd242fa833c97920cd42f648790bc9b2f1b2c19586eea1c7190c8714bc397861bba83ac1b320e93fbe7f786f2980330043794d158e4e34526a3c60b1a8d3d668008f589f1f04247c74ef39de61bb2675d00b19d541a62b09068a08b2ea48224d879726361a7e7cb971f9d38ae08984b29ec716cc7b14dc985a2372282bc4a720ad432e1d490ca9dab3b5437a4ebb8ac23aea63bcd5518ed31ee6318c7aa27344e4715501ba036365a7f9c11102ba05347018ff31fd92e0e088815d05ea345410b8215226d30ae0ae8ea69fe709647f94d25818a3492740ce81185543f66a490fc97032e045c1909c9fcb1b247f250d1a1a22b0a5b2c6d916c942167418e85148d391e18782f696ff017c5bf4f959f2a30aa5e8cbd115812ff63398ac2a27344e45fe50e78dda2e8c8734f099e12391a890c60718bf18748ac4e1f8dde11642538e1e9d9b0c3c5f1cfe105ed3d461f283e71829437e1868fc496cb2d9407580c1067a3b2e0ae811102a53f9678b8fe49dcb0ee470a4ce5861e339282ac3bb1f55418e0ae811b06760c3c7cf906302360cec04280871fc20bf409682f702a6030c66250fda0fe3e6460a50639dc6053409680c3018a331489950b79fc242da836cd43194d455e0ba811b1dc53a066d38d411d012d9636b8b6522321a8c8ab833b199a41b28abd157067a33328abc6a322322d948ab81630abe181c7cc833d20c618748ac900b07d63d4c6238c1f08ae43f4193811b1a5a41ec0628cb4a1fb1bbc36483c121f9418e376806f0222418c82a80c518c141b619d906d02c601dc77286ef1d961b2422d901721be1bb42ec8f510de541b6836904917c541b6376833b0c3a0f8436a86d320da1bbc08d90989ea3116c03b816306763d447668ee318b2400c62f9121210a3fa2772c33b02364262765c6ef1d961b2422d83c102263b3487e5049867641225f1c08106761bbc364845b202e437c79985d90de62f8c377845b0d920cec040855f1f32183c1d98ee520063d9c6238ee3181a1b4c83981131dda1a2c70f9129201240d25f1c15d022236647cf815108fa31645f18c5ea0db1bb4364845b0a060f04799906d1bb943f63778ecb22a2140c0898e1b1e0a3fa4842c4eb1f3d455e19e8ccd0c0e3f6c376833d22ae42142af8f990c0e3f6c376833d22ae1b4c36a83b321fa0c9c08d817520f63b8c0fd8211201a01f47f090c322b143f6377845b1dca405c7998c470baa176483990fd0d16129c6f98e1f098640d2842c15d02223a9c23e80c3018a32d483d8f9f18c20c9c03c86ef1dc6116c80b8c590bb2386c5f1cf0509d6) (q (ReplayFast.packedGroup 6 0x258a8a6d14d1ce5447e3798a091b6a447a69cc1fb1a712db66cb905f8c5a1a8c32f4d1998a6346419186f505ea182482f91589df31a8c77c4cbb99760bd4377845b1e5d34661918d189d3702cc74d4cff8b6633fa5b5cb6b16da03625a3cb4b168e02ac74c8fc09dcb0ec47724c8581e23f025f2c69f0d1241ca86dc6ed085e18646ee4ee19dc21bb26d6c4511e593cde5608ed7052a2d7a74fc0b116a53d96166875d20b63d925bbcb77169e304a752c2cd1d4a3a7c66780311d8133261868cc89bd337a479b86f11b5e00d46d683f69dcb10a42f18ee49d871bbc2738ec2a207440c60b506ba0d6436c3784b6f86d6379a7dbc0311f6d2e067f08c13196a390e0ca8e4299930c8c6644b8d82ba3a6a87eced109ea0ecc3bd90fc997f0df424b8cbe96c3112c5b04f998c723e6264ccc5902f63c1262acc551a9241ca64fc337193d31ee3778d9708b63d9a85ac11d216937b662c85031bd939d662c817b1d792eb61e08bac9fe73fcc17d4c8988e238ca84ac28906724282829cd970646414c69a4b7da0664342797cd9706463cba83ec32920f92dee5bd8b7d05353e6e01a86f0a28b0c7c8a24bd397a62f2470d4b7f9a823c4c3774e39861e044471c4ddf8dda0f8430e8d029ddf35541c48eef1bbd45260b584ef029931f66ac869a98eb1bc401a8c749b07360c3784f838f263e0a8a0c0c1228132366468c7c99bb181c66e4d1f851218f43518d1ea15f031c8574f998b563e6268ccd1905e9410e27590429c332e5c70c4b45968a2d046ea4b6796962d1c6ea4d8988e2362286dc3f902d6436a69dcd3b0de9315e05882cd18ad37ce6f986f096d32da45b350b182d613c40a84dc7875e0ff26c1cc1520fe360c1b58dc71ae20fda820c63d05121a846d45133841644ca715cb3f167232d419382329f3f0cf436b82f69c6718b47194d918c163d3a6f1cc630a7208da63ecc7d1a793f5e5348fd6970f2e1c37f4deb8ea237aa685c6f10d1e342a73fc19319ae390a857c47d1c671a8c8394cd19ada3b8c08f8cd09fef304c66b8ff69b9f129c6e74ff79f1a3fda7c2c9331f0a253c7194cd182c63342784c3b30c120fe26a1c6f30c36159c29c8e1698bf0f8462f51398dda140c1f083891f8531f664e8c8311f237e449a8c7d2272350a6a7c30f050a0bda868d0d115813e5e02a8f969d671bd42d98eb29e430b2c7904d43993a320c47c8df91c7e350c6a7892b1c763c248578e7ea1fb183c1b883f29f2f02c47cb4cb9997243f25bcc0ad213935166a28b791bc534ce37885591a6544a668e8e5c9da71bc43078ed30de138d608b8e3499830f0466085310d92176a8a2c3210dfd327e1908c349baf355401f8dd697fb2ff45604ccd84e60972853c95f20cd410e2739043214d3f3e330877f0cb9344635186d91a213aae75586ee9a230cf40ae8d111f9e030476580e1199a327c8398d591d75327e15f80b101b13e5651590ba97ef215c376886b17ee3dd48468dbf1f29344619e8d109b4f3e546d38c9e96cb36d44fa4d119a2216bc2d98c46993f36fc8464d119a22327c5b286d722893aee0ae8eba9f9f0cf436c86ef1f9e44a46c88bc102261aac22d85a90b6a16bc2d88c47199a3e7c8008c491c563644089815d0dde44a43558fcf178216bc6238f9f189241043768f91018634442d88ccd0bfa306c8398d590f1a16d422d84bf097642c46c891290d563f3c5e085af188e044c68885b10b6a4522858d0b120f602c41458c610d9642747ef8d3716fe01545ed865f0cfa3e6c1fc8bc5200538ae7159095096a322473a907b0d9640847998c7a9f3f1bbc7e791291b2234445e085af188e1aac2d88ccd20e6356408985b5180e057422d84a71f3e3f3c8948d9102262f043778d110b6a16c42d78c470d563334839845b19313e7e858907b01620c3c1458f9f0d962e345c0909d16be049c5b7865f05b619f47cd8be505ba13ac5a98c851f7e05145ad8b711dc5326683d86470d96197a84ac6ef1f9e44a46c88d11178216bc62386ab0b6233348398d59022616d4603815d08b61bcc80e86ed1f22031484a8c99199a311c83986ef08b6438a64cd07b01620c3c7f08f9f0d962e3484e8b5f17b62dbc5b8865f05b219f47cd82dd09d632140a251498dde41ec365914899131aac22d81d1039e0e1c2448c591dc6402c644836b19321bc41668dae9b231b646c8504f9aba413c6d9514988b618b48a490710c8e197a6c8c33d02223f3c2da8d9122521aac37785b1199a428483d828d05161b2c5e38c590a0643547714cdd82d6058c1d98e06978f1bbc22d8f031b6336c45e38e209b233f3c23d847718912f6e08f80791dc52f1e5e38bda9d7702c406c4bdd9e262dd67bd90d6984b30fc6128d6aa08f1bc40da9046a2530cf47e785b1192540ae62c902b1dc5322e66084a319153f3e7e78d1116c93f3e36b8c9f067a4516142830f0222451415382fc97b7197c7998bdb18313d160ae8f0d1f213c067808fc2a07b1bb443690f299e7182487f4c6998c6173411e50e79742439a61eca6718793ed60fd8ed8a037406c61e4e258ca6122a7c7d011142d309e6138d6a993f344464f4eb797a62f2470d8d171b2e044c17d4f2588b63c0c2478c1f183143ce49f86ef125623c446f8857193a38fc8798e411e49331e61c823aa1ff0f8487f4fb9a0163f7c7dc8604a213) (ReplayFast.packedGroup 6 0x311c2818bec9b730bcc1788e269e53397c7ec8e65155639bc55b8ac71e51442e2818f009e87187c1f08f429a0f179c6834baf8c3a2eba68dcaa9148a295461e914f2126346c7378e871b42442c677908d1b9636746208b451b713f365a0902f1d0544468888d1a97e32fc472a8a3f16aa07ec7e68d7f228a41ea842caa91d062eec6c78ffb168a2d048a78d9d16aa4212660c61d0b523302644c691191130d616b817d186944862d49120979b105420c8d16a21b2b346204be3861a2f8a7cfc30d05163e7a683c4fd0a0a1c02819c31b213d34be7c789fd1f92284c7328b551cd63a3c6975085a11a42147ec4b97948a3fec52a8b969bf3346c8a74b9d9b423f645ce4b979fb2453a5cecf071739453e554914e9f77372c76b8fba9e5336847944c3b9e3630ea8a7caab229d3a0e72e8bbb1cca3a0a5cecac51e533ca46774d2f9b423fec77bcef719dd3ca66208dca9def3bdc6e5514f9552453c7948c411b9633bc6978fa59cde3e946788ab49cdb2aac8a74b6594121bcc72c8b651f25346e5338d1a9f4b3e94736514f9f4a2aea5ccca5b14d9398652c8e609c9b29645364c9199223932727cc911c9d36865768da09b972bb46e54b95972a2e6259acb35229d322e2ee8c8a99973f1c6654deb8c3e37aa5cdcb9b17392e4e5c98b95172d42fe85f86ec9c5b38b43764c4b994a312a85ac0c32169374e6e98e02994b32746524da98d4236a26a7c1111a9d30ee61d8df8a23f1bc44f9911e9a87350c3794b7d96fa10d48194c6d80c231b288fc9fd223d3a3e5288e8e9b33069c55a505d84e606cc82e4c0d88063aaa747ce8f1caa29627e4ca511cc2397452c8d29147e331a72ace551f923032787d10b168240ba807cd771722403a707c883087a2202742cc251d093a2e49f86ef1ed22d547458da7174a383a807cc1f201d380e50486f31f1e380a5a4c957170625525a5cb4b169230fa6b5cb9f174235aa5a1cba7175235aa5a0cb41168630fa701cc9716ca331a704ce090de136964f98df31b4a3032707cfd1184d3a0e7fd8ef595da3bd2626cc73183137ae3798d0d1bd631326a9cc491aa52cf67cd8ec0a0db41b47bc4b3f83f62cfc1458b3ca0632d546064e8b8de62d547b48e8b206142de18690b69ba73e3c7b64cc793fa331a818cd951b4d42f6191828505fd331e8488bf0a04f0a348134c9b91e2326c6508cc6a17f326c716c8f110d6215c7ba8ca11c5944b637789411a8244b2819d0331a4e10ec8684f6d992e3db485f4f799a823782731c9ff14163da45098a45181a296c7318e6714d629b46de8a5114a9350e3508d42a2ab240c48291551ef237527e5ccb312563e126bcc2350eae08ea757c33b1d5d41367208d9d1fa2435a716c6ed10d638b46634d6b9ad641343788dc10de530fe61f8d791f9542ee7ca8fc921752eb664e8bad11bd326e4788c9a97e3325c85f8fc99f92284a74fc15d1d3d31be376803b18dd354e6a98f2718292fd65fa8bf11c2544ce1939132a10f182c8434cc799b23d846524ee18de607841388de49bb337647708cc69f370dcc7cd4c9d993a37e485e90311c7d3abe040817b029542168428a549a7b41b46f08d3d1a823aba73fc6ed10d63dd46504c818646069c6404c8b8bc2307c6454d238646348a636c03f18d9382629286071c113abe49f8d9c9b670a8c3a5829ea1c31bbc4a08d411292429a64dcc9b11f242f45d688df21c139267248db29ce332446538e4f196639c25cccb991d5d30ee64d8c3aa17f28b485f4c0d945a303285dca2d217539565158c0ca023404472a5091a02228627c9cf931ca9419e4b090669a7b258469e4e699cd224da653ce69127132467348c909897312c6534e4198963902652cc4b1269327664e8ca49907327464150cf8676433a5cecb9d21212cf659e8e7e9703335c5c04fb99fda3ee275fc3e11d7d390e0d88e42999307ec66450b5851a42d263dc32718f52cee1068b3a96732ce46e94c3384d630ca7ccc55d1f3136ce7278db29ce3376c7384db39b6639c26c3c56b1b0d326e64d8c829b0f0e146c34cb38dde24fc6df8fc0a1eb43d407b80f9196533a60ae8ce89b9b13cc6e64e859d0a369c7414b51851a2d4268ac5b11c5d3f9e1058fe69fef304c0178ff69ba72cf40ca9116a0f341e488390490ddd353637a80571a9934ae30f8d2a96772cf459d8dd29c4b19447124f4d9e9a0fea867c2770102080412e5007910622047e88437200d3ce661b805507f12e0e273813f0ddd2e4653085e914c5443e50586f31caa39648878f929d6b066460b4f79820a3de25f6c45b09253abe7548eaf20a5379e6f386f09d7f140c75f50d58d2a1bc275fc3890c3e3afa698c6f30ace34c2838c31b1c152eb64788dd1175936ce7c28ddaa26f057489b50659f1a41925b5c0ab16d604a2878d0f11c81385e6cb8bc6a00b365c8024e57843e08740934cb7967e2ce41478cb6a1df2ea45d290ee9867059419a82d11865395672a8e571f92285a848c6f30c3e14d48488e169c0b0ef46a450a5982632d4852501d8d524072715c27b00ca06847154e3f993a38fa5f9c6f518923b52825d04b1a7934c63798d310d4e2fcc7024bad91f237e2856c2011fcd3b1676290ac97af2f5c5f08d349fff1bc41b88ffe9eb30c8c1428cfc9c773dcc4788e3a972f2e5c37685031eb218745d64fc1929a))))) (q (q (q (ReplayFast.packedGroup 6 0x406c7438e891bf144b6539912d0db21b4c36a896b214204440ae8e391c92376c146828b221e374c68e8b991ed240f4281904f08fa3a9c765886b025e43cc49f8f60a09f0f846728c370c123b7431e80b10d462ad41878a51159a2aa48398d590d16123c8278e831e6e363c70081031e5d40f64b586ed211640f2896ca3f156a282c56686f113ea343c6e08e531cb234745cc8ddb0db225aa870ca3f156a0c3c5058acd10ae320c4958e691c9e1bbc8708327021633e4728910f19be42641078d1d051a29cc5cc8f690db225ac845912c9e5f3e6c068512d90d644b25cccaa90dea28fc6e98a451cc229547328b991ff6453c8498fd91cde3eee5308a631e3236842f88fbb19dd2f764958bad126623c446f8e3f17b943ce46f893f0dde43cc79750bb9f2a42ec6e08f6aa1f31a9c2b386d7061e1b64850811121f20e246738389214218f4088830f0d4e35bc8998fe70dde428c89c845b0a0614d48604ce799e61bbc75f845b0a064074673848b08fa02c40ae8ce919ca2d7c5ad8dbb1fc22d3476050f98dae1b64850828d051618f41878e170dda3f7c0889157226e1bbc1088e4105f6161c8514cf399f234847e38cf30de931be376817519f231bc65a4d6f9c2e0c3c1058cf90dde1b6404090a1022218f47f390a30b0e39060888ce91dc611f473a4e17867a1b5c36c8e171c82044437990a1192618f4145828d1ade1bbc22d8ca11fbe33a485791370422438a6b7d0a1051a0a2c187811119f216d410886090ace3ee489b4e418de639046b786d721f135be70b8e410db21bcc36b8d6f0ddd390642b8c83125639a45d68f850db225ac6ed8a091c8227cc8408e4916ca1bcc3788db51f2a1b5c1878aa90222385c49988f114a24284649909505160a3455a8acd0d52156468f88df02ba02c471f8b5f1dae4284146828b061e044484c90409daf1bbc49f8bdd223e27f47e48e8f1cce3b5c0ae9095159a324c55a90a1051a0a2c31e811112d624ac7f68e47227a05446748a3f195a316423e8f171e0635747d78d1a9daf29cc6508d2f1fbe2b045618ed7196219f45cf8b7f147e357468d4e419c821bcc63586d721f34284649863d21f131ae37786f31c2e390436b8c6b0b52186c3048fdb22b21bb4805830f0de633e403282311dde350a635c6d70dde044484c4d6fa0c6186c6e4c5a90c123f6c8ac86ed2016455a720c6d70db24284145828d1c8232847ef8857190624ac7348bad12d639247c28ddb16ca37246588d6e9b931bcc70b86d70db20c3c850828b051a372484a8567208202c40ae8c930c7a0b345398e4108b61aa45668ab514a22aa442b8c83125639a45d68f8512d6376c0888fdf1f2232c4771847d215e28fc62c901d1e061b4c36a8c6b10da403c2418d751c1e363c7014d6f947e3472650c45b0de61aa437691390712140c5cd90c1877a407a820c609022233e484585b521fe1bb26e4c6d90dae324c720845b0de61aa4850828d051618f418781111c2e082c7f69099227a37243078cb102ba3b8c6748ce518b211f461b8b851d6e41042bb85ff1c25372642b8c83125639a45d68f850db225ac6ed8a0913ea420472086d71926428431e86f30d52044489e8cad213224fc89d83210416301c146828b1fda42545668ab514a22aa47248b651c2e23c46588ee31c7237246748a3f18b22dc423e8d1d1fba40747818f17192e21b47d78d5d1b2a39848608bbb1942399c68d4e418de61b6436b90a1051a0a2c18781111c2e1bbc67c85b5042218242b38fb9226d3d866ce8f611c81383e4958857175a24cc49f894911e2383a878c6ed10d63dd48784f0d992e3a0a5bac86d1a7a3de444188811fa210dc86b4f2f9e5e2dd2707ce0f17b93cae7958f0d1add383e6508de11c1e4532654c45119512dd64788b749c2f1b6470b4e039c063a0a720c8571c823672853d0a71ef6429c8338f1321ae3672860ca0913ea2eb449989491bc227f450986f311e22d548609007194144b63778d41128224ac42b912d211a39067858e41209a2e9c6ca4b7597ee2dd48464f2f96fe423270bce170dea1bcc36b86a71e5e1b5c37a833d1b2607ec0ae81111f2203147664f2f8dda0e247978d230de93cbe5cd833d02220c4c6908f2f0ddd348e08882851a453cbe376861f07c20e24354845b1d7e140c7c08fb522123cbc5ca863d1b2e14bc7d18d84a0db3f7c6824f7997ba3de48368f611895359e3798d670dd9385e36c86d71c2e044c37a8319016238e40ae905b20a23b0c19e819b059a30cc59c9117196234c414d8fbf169e00bc74a8b8b02a636bc134821920f62dc45c78b869d871bd470b86d70de21b6c698c1130c161bcc86985590d4e0c6482d815d196207ec76c8ecd051a0a2c062807d1f72054c3768bc118b20e245cd8cd49c8f0cec8a28cb09c2f1b6419e86f51c2e1b5c088900d06321bcc0fd8e4720f60a341458d971fbe416c71c86ed1f7e0e2430f8d311d9631640968ec31ae54516042808722613de67bc8bdc9aff3d9462b4d4d8dea080c6a64ce788b61aa41c4850319cd353e2208d4a9c2f1bd470b86d7020e0c6419e8d209c2f1b5c70b4bdd927e25243778de117ba34f270bc6f30dea385c37786a7063211e427f81fb067a353a70bc33d1963044418c8ce920b603140618fe11961353e0888d4f20f63fe470b4bad99062eb25f6c6a10712) (ReplayFast.packedGroup 6 0x24ac42b8f75228221ac61d89331ee624fc4a48a730c1e30dc8068edd141627cc6418e691f0a25ac6ed90811a9e394c88786ef16ee3b2c0be90cd212a2b340588b5f1cae08941138c071e423f747ca8fd501b6344474c902d04e235125c6ca3f1a3a2e34378860f1dba282c3798eb1184e3f525c6cb8d01b60b2c14980f101da43d45608e731f813f564f98ab515523f547ff8b7d1f5e37846974e47a0aa0cf47ed86d9018204446748085010e318282dc6d913e6215c641892b1a9e39a482a8c6d1eea1b5c19e830f02221bcc37a905b1f8a0a34145914110d630ec7c28e531a4224fc4998949212a2b346948a51148205746728c37018202c43788ab514162aa44b58ce91c8e376c8068a73221e420430586d30daa34747b68e8315822df4149906aa0b7415419e86d9061e416c71c80c102ba04443788be31d9633a47b98e4718b240343778baf0d920f04305861d0abe421c6ee8fc70b6e16e47668c1b169a305422c8e1b1706410c6b880f11ffe3b026d2cda51d0531b636c86d720aa1bcc19e86ed02f604446368c6100fa03346824b4195822b0c5aa82bd16813f06641892b1a9e328c50586f31cd23f046ed910f210234747418c971eda30fc4a48fd1187624ca836c28b1f1a41b288bc15d01620c3c0888fe1222e2d7c75aceb5015e370c6d94c6d8dda05ec03c8c6ca0ab0cf482a4d4f9cd2393a6cac8831102365421f8d4e968319f46124d4d84c23532681c3b91a05415682a86d72129415636b8c9320aa1b6436b8b4121f23eac6588fab0db21b5c5f14cb18dda3e2428186a3195604447238cb1201a182c30e8c5f1e7e16e46658c471fc92f8e088830f1962416c0ae807d1f222f8c1028fbe9f572d0487c86c908b61b6436b86f51f561bb428183c11fb60f846ef90e7198238e48318b831c353eae87c86d90dae2d0471c811102ba3e4406280c320721b2422d86a3061e392c65a8c610c7a33e45ed90b318b217647d58fe4a0ab1b5c64990f91682415437685030de21b5c08886a308b61b2470b8d7f08e232fc1f0861d1e7e3fa431e8e4a9c2f2ad470b86f11b82215c641892b1cd22eb436c896b1c923e146ed89f51f2643e45a0905519da282c8408f950dda0f0428188f11cfe1b5c0888acd155224cc37a8a3f1b7a3f6c64b8e5f07c218746ef90e71e7e349c6608b491e1634f46878a452226399c7358da119de372c6208ac5212630f474490c72132423449f90f0998333046b850558db21b5c0889039192643e436c86f116821b2422d86a302220c3c0588b3902ba38e40938f9101863efc8458b5d17b63fe462c9055170931be0b08f6e96831bbc36b810b061e34843778b410dda1b5c08590f90dea42647ed4b418dae1bbc085830f1682348437a4b41a1f2385c36b86ef02160c3c5a08fdb19f2392c107828d1fbe31ba5a0c6d70dde042c84c4f6d992e3db45a58b4121d63782878c85721e143e64958857175a24cc47890f90dae1a8c5ee8dd108e2350422d86d912d604448508d3d0c7a0a341458e7f20e63f7c77e4d419256215c5d689330dde25046a089491bc21b644b54bdd9256215c5d6893311e2237c0888e3f1c960a3414586d912d605745ee8b75211e3dd44358f789cff215c73f50f9a1f2282c5288acd1552385c42b8c83125639a45d68f851c9e1b5c64990e10d461bd45208d291eca11c489690d51ca2443c6e98a731a3a39845dd90a11cca3fec31e914f20e63f6434a8f1e9ecb24ac42b8bad12661b5c1878c9321c21bd40fd8cf9127e25243778d2914822ad487c8a0b14a22b345548e17190639a47c28e4f11e2237c7b28d591c7e1bc44f98a73214e394c4fe910f1ba6284c68e8e6117763a0c7328ffb15822b0c8a782bd0cfa3f646128d80a1c31b5c87c8acd1c2e215c641892b1cd22eb47c28ab50d4643845b88471225a435453986d9214218f4839869521420a345548e1710ae320c4958e69175a3e147278e51221e282c7c790bb061e07ec67c86ef0de227d46e08b3f1a5e2b04561867b18ce1bb47ef8cb096e324ac42b8bad12661b5c18790e103f633e449f89490dde34a43518ab50c1243e45058a51159a2aa470b8c831cd23e1472788f111be38fc8538e51221e3e3c85d8e5d1ab229cc7328f650de227cc4fe8a130db225ac85081112212416c0ae8e39196218f41458be31b2e3efc672900d00fa32b47658c37044a1bb45b88edd1e423ebc5f8908498cf18241f085031d62319a86ac4710d46428408891450c7a417486a90729ecb3d9462b4d598db2044472350e1956a1b5c87c8a0b14a22b344958857175a320c7348f851c9e28fc8708d5921c211c435186d7061e082c67c86ef08b61b6485081110c7a0a3414590731fda3bf26acca73225a39448878d1d1732343c2af8d1f214144b66ed86d912d53bf62418efd1dc5438651f8ab50dae43e45058a51159a385c4958857175a24cc6418e691f0a393c47888df1c7e438422d912d08b623c442b8e3f01621a8c36b830f21f2282c5288acd1552385c4958bad1266320c7348f851c9e09cc1058cf9127e25248538e51221e374c68e8e610db225ac850811102ba38e47f3863d051a0a2c89e8ce516be428c7f68cad18c633a489b8ee308fa42bc5ac8c591ab235e47828fe91e2e2dec7d784eb1aba36546ea8e1b177636741db8e67211a21b47b48da3148a)) (q (ReplayFast.packedGroup 6 0x393c6518f931a3a282c840893f0dde2aa43798acd0de227f47e48a1316863a3c5228e6714aa453c3518c3d14c2298c5c88d770bd62f2481c8f24a29f453c8498e6f1b4233bc6e58c41158a2b0456182bb0cf619f415e8d95223a3e746128da72221398e4788a3f13e6215c64186f10dea3b4446f8c9d194e393c6518cb31bb63e4c68e8a0b21021bbc1d98ab5159a1bb47168f811e7e432c7c48fbd17fa35247318bf51cb53b9637786c90dea0ecc30590451f66030475786ed1b220f047788ee51c3e3b6c65c845319ba3e2c7b34e63941627cc4fe8a1310d6294449f86ef0de61bc442b8bf71d16398c7478a451cd629546d0901b1ded2ff637683b315822b0c5fe8d2716fa19e426f8f3f1d8e341c70a501b94a2406a6b5ca511552282c37989f30de227f46b58b9914262d02602ce3b0de217fc76a868f0c5a42bc19e914519d13c366128f0c9e630cf41428c5298871bbc25586c718863cc267dccfb196541c67e285d30ba241c26becc9b10da40e480e511f9412447a5a5cfdf02f63b8a62dca511a52316a5a1cb5516862d2a742d11d1d092d2e42b8e8b16aa2d2c88e4fd187663bac1878ff91b61326e42b8bad1936336444188811fa210dc86b4bf38a4a1b0430783b317e635f42248c051ac6193a825c949209538ee19e8e3aa037406c7878c3c97b319ac5ec4e3b8db238ea6b5cd2f1ad628fc37a8a511a5e331c7e64e3b9c761bc487f868f0c5a42ba83fc6f10c1e18cc31a8c1520fe2dba71dce3b19d2021c04286d718c138ee36b8c930dae38ec56686f10abe182c53990ff0d1e215c641892b1a9e27cc4b58ca302ba39a455a8d5f0c5a42bc7c88ce90dda21ac8068f75217e36dc6ed8f931f6a1bd451f8ed322423b7c68e88df14a232547bc89fd198e424461b8b49209a42346f98e8f148a29545ce902f21420a5c74f4c3782ba1bc487f868f0c5a42bc7c886ed19d2403436b830f186e42827dad0ff1f6a19ac36b8cf703f633ec6cb86ef08a6417a7dac15d0de243fc347862d215e3e443768ce9201a0c4c36b8c371f6942fe3768f7510d6215c4998c3b217d30de378855f0c1643fc0588ce5052e30dc5b5906b1ffe35c271dc6d720ed41365d2904d1e1638ec49f4f7991be32944958f78973b3fec72f8c7f1cd62e7287fd0ff20aa31b45a986d916720b34058830f0222366c5a3815d0182321488b8b5f19ca3cac75a8b5b16b2305c5ae863d1b7205540cc8b7b0d4205cc84e8de30dde0aec7e74eb581620c3c5af8eb51d2d43fe08886d7061e43fc142833d1f8943fe36c86d721fe315482a8c6d0dae43fc5a98d4d212a0cec350830f0ace182430185fb0bfe1b4c36a8cc51b0e3ac41058fe72142301c89e8ff9051a0a2c7f68e2702d638a4788833b1fda389c0b5820b0c1205ec75782751f1a307459d80611e7210c42068405081202546eb8b9b1802305468290529e233c447f68c1d19fe0eac1de8c131f1a3ddc83790fb1bee3f0a788cf111e5a05640b583210416159c19d86a103663334637825f1ffa3bcc71b8f271d222fac8928de89de742e460a852f0b0e414c8928c4e9e5b300460c84531e59331687f90550dae1bb419d8eaf019a032c6628ecd02f609d40748ef298ab44cc3774f118d421a547888c549bef3e6c6fb4d4d86760c3c37a8d4d0336098410090ad228a44c46ff81b9045e097287fc6d921fe41543778c6d0dae159c19e830f19e6419437650ff8db243fc1f08c6d0dae0c3c82a833d20da1824850863d051a0a2c6c386a10daa1b4c88085b518920bec22c90531b2e3ccc6828f2ca0db1b5c19e905520da31b482a8b530dae1bd4350819b21fe428467b863d1b2e02c41668f71213a31647188d8d1e8544968928d709a0b3ac40bd8fdf1a0a42c47c68e291a6e306479c91258cee449287fc6d921fd419618790a119f20a34145821120c943fe19e90550dda05ec7b8506d8dea0cf40bd90a11b260a348364f2d8a063cb2892d1251ae1353637a819b1a992d4e82a8b530dae1b64794c33b022205747138085010e3182893c42b224d3cb61c490ed1e59447e88f8b989f772ad45548ffb212639bc7dd8f2896a71bc463690550aae182c5a990ff1a263f1c187833d1fe21bc43058c6d0aae2d4c689833d061e43fc7e3828902220bda7f8c6d902223fc4058815d01823dc4672814d16b63b345a680e31f6d3fc6378860b0aae344c19e90ff1f8e1b6408882fb1b2e3fe435083711fe23ffc6c3869517d236a462a80cf08e62f045de8bbf19c64094679816b198638725a9d0550dda05ec19e80c10db23b2a657c3e707ca3152637c15918dd31b663686d7067a324a7dbc15d0182036a79ac0c1036600f40438f3498db1b6408890550de631b419e830f0162057406082cd1d9633a40938fb716b6445c01e81b5005e037465780e1190d41967ef906496d72d7c5b58b53220641aa723cb5b18c1416e0de8fe298db1b644f98857190624ac6a78e6920aa31b47ba86d7067a0c3c088905b1c8e3f14146828b228221ac61d8f851ca624cc84a8acd14a21bc4307815d19ca30dc0588b5f01822ad4554896b1d9633a47b98ddb02fa40345ad8fed0dde24fc8878edd18c229cc4a48b4d0abe1b4c36a8b8d20aa1bcc63686f10dae0cf4187811120b6391c7e2828b051a03046748fed0daa1b4c2af815d19ca2d6c6308b4d007a) (q (ReplayFast.packedGroup 6 0xf8471d860b1e9e379c316913521be2f648728297053235c41d7906aa1fb43f41868ff90a0634e287ecaa913e60c9c3778dbf10ae320c49f8c9119463e4c55a86f10dda0f843058f4f0c3e3dd44358a510dea28fc87e8f6317fa16bc68e88df194a3ef4663900f1d052fbe7c483892272140c22d83bd17de3352794c6f10dda398c6a3833d20f60c9c3778d971c121a841f086d50da63ca480e902b08b638f43428d351e66449269cc45b195a38f48928d34a01f403c5f64e098dda351c191907a9cc7398c704833d06263482731ce091c761bbc7318d390d46116c364830d067a07ec86f907b1ff23e7c14690211fbe17648a34d39a2a21bb2731ce09061a25ac4f9893f10ae320c71d86ef1b7e32446518e630f1629cc50586f3159a0cf43788a511a5234e40fd90df156a41ec7fc8f9f051a365c80b833d1c1207ec83d8321063e365c86f828d1cc63e7c1868d391ff22ad46948a510daa1b4c3c586f10c1629cc50586f3159a38ec42b8f1b01822d2c376886b1eea0f846c88c3b1b1e1bbc37886ed07c23644351845b1f61363e5548d8f13e625ac71d8857190621ac3768f751876329c6598ddb210224fc3778dbf1922328c7c980c1067a433437883b321fa237c6528fbd21763acc6978fdd02ca0b2c0a980e31d75363e5208d8f192a347c46f501791e22eb468f86a308b6405c65388df195a197c6318cb31c7e376c7c990811c5a1bc4305868f052e0a6432490af1a163e6c0ae80d29c5b2aa4716827b1fbe3b8c62c9003187235e41208243223a33647de89fd2176284c7e9886d172e3a2c5208e5504463a0c7d48fe315822f447df8293052a2d5a716c9f3127e215c64186ef1b7e32446518bad194e32cc6ed8f9311e21bc43768e2d07c236448308fbd1cb6349c4fe90bb1b493f4e1f086ef08b6364420b90611fa6122a6d2cbf71b49363e554896b13e624fc42b8c830dde36fc6488ca3194e32cc6ed8f931a3a1bc466c8fbd198e3a0c5608b7d1b1e0a4c7d68e9e9d672b045be8293052a41aa7d8d0611f61382673186d50da61e2c566833d1c761bd46f38e091d6633ac19e8cf51c1133ae6758fdb1b921bb48ab817517b601f47f090c299d72ad437a86f10c1629cc19e832720f616d410782111f7e33ac3028ecb0de21bd471d8ed111be0cf4193907b0422083c7df83b312d63dd476e8d6b22ae103c7228f909ad729444f9885719062eb46538e4f194623c45548a3f0dea282c37986f110d638b46db8ddb1f26420468e8d6b191a24145a28b671e16403c6c78f0c9d971bb40ba8ecaa1871bd41d9832721853ace704833d02e63dc2704ce631bce38ec37a83b3147e1b5436986f10c1629cc566896b067a1bbc7048eb30d463bec7ed8dbd0b5232ac43690451936237c34a8caf1da1326e55a89f3127e215c64186ef1b7e32446518bad194e32cc6ed8f931a3a23c45548a0b0de61bc471f8c9b1f7a27f46638a131cbe2d0c7328a4522263fec7dd90931d1239bc6d08cef1b9631045628ac115862df415d82bd0cfa220c7424efb9d662ad451f896b13e624fc42b8c831c761bbc6df8c91194638245d68ca71966376c7c98d1d11e2398c6f3878b14e62b3419e86f11ad63ef47168e4b02ba40e4145828d1a3e3e447ef88df018a3b8c71f8cb518b2326c83d8efb10da41fe20b8c7a9d670cf46494b97955227cc49f885719061bbc6df8c9119462eb46538cb31bb63e4c68e8e5d1cca23c450586f30de238fc64d8fbd13fa331c5098bbb16862e5a615c2851c95382671d8e631bce0cf478d80c119262ad4704896b13e624fc42b8c830dde36fc6488ca3147e1bd45398acd067a1bc47ed90fd11be32746538cb31bb63e4c68e8d6b1f7a33646158c949c131bb40bd8f709bcf38ec3c586f50daa1b4c378860b0d1e379c7048ed51d660dac2fe907f17e5398e899833d1cc645147718c59040241ec6cb909b0c7a1b5436986030bf618042ff86f10c163cc471d86ef180a3ecc86d86a322a232ac22d86ed188e3f92602c96b13e624fc42b8c831c761bbc6df8c9119460cf46028e631e42080483d91451dc62e3c62c8d97213618f430185fb0c021bc45548f31156a282c3798acd14a2455419e80c119d14556139831f1a5223c45d68d1f202e31ec6538cfb11be318c61c8ddb1c7e35e47c99081048208fc8aa8cd91f7a27f485d8a131cba3cfc0b8905b1fba362c5208b551d1e29147338c5b1de93cfe377845b0d463cfc5c2847d19d13f9680183bb1fc9436e3778c59067a38ec37880c102f6452437683c11ece436c6ee845308b210b46b885311eae352c7ae8d829e43098c0b28f20a0b70c348a282010442088c82d90ce9cc744cc71d86f507661b5436986030bfe1bc43058f31067a1bbc7318fb31f3241143648ee50d4640ac22d8c471ece123c78183bb1de23b6c7f28e21093635246458e070972427a731c96b1c76215c64186f10c061bd476888df193a329c6598ddb0dde28fc36a86d30bf617fc3058c0515523cc455a833d227644f4731833d1e621bbc89e913b0de2180c71d86f507661b5436985ff01823abc37690cb1b221a8c7c4902b08b635248108f330cbe36c489291071e122f9c25c8e8c9cc723c4351902b08b631ec71f8e6301023f2420b840509123c2423e91489f9321b464d8fbd11e229444b589f310ae320c46f8c9d194e) (ReplayFast.packedGroup 6 0x44cc7848dcd18312ee637a860921961a8c1d983891d7e2ee460c852f21062fe45ff4bb987120f84281845b0d462ee489990e9210539b67368fa51b4233bc6e58e61221a33c455a8f14998f0cf4663513388560df47a68bb70925331e66386f50dae44cc7ed4cc7998e13d423883270d461bd41f090fb090a41cc31e863719bd3f1e892865e998f0c9c08d86f50766398c1f086d7198e182483d82cd1f8e083c10891591f7e43b48ab90292116103c5b1906aa1db0f8466386f50c12046c36b832720f63f1c8808a0b22b2185c3108211041e3efc73190ed1b8229cc42b8c8311be32746538e4f14a2359c55a8f7512d621ac6528ddb1ca2443c64688df10ae320c64e8ca71eea21ac6528e4f12d6376c72883e1198e1bd4304811b0dae0c9c83d8fc72202443c5058e6321da37045398a511ace2ad435183b3147e357c316903b21923b546b4907313ea311c84090cb192e25048258d1d1e3a446c52a8e4d1ff631fc7358da119de372c7308f071fb23f5c5308f191d0e17c486b90c71d0238bc4784c8d95523e7464681731ee1323646f896b0dea41ec7e38e63059a323465e8d9b1fc132364788857190632746538f7510d632947278ddb1ca21bd43049101221e282c8ac86170c4229cc55a86a30766398c5fd8d651c1632344fa86d30af23d346bd840b080e44946b8868517be2f542288dfd1816197a646c857190632746538f7510d632946ed8a3f0dea420464b8d1d1cca32345d28ec91aba13dc27990d11f2532366418c9d194e32946ed9081192e349c72d8e6b191a368478e8cef2236372c52a8e611c9a3e9a7cece63059a1bd43048a51076628fc5d0842b1b223bac83589f509ee13cc056908121a23e7472e4e2f82e63dc2876c11b07c21b5c1938cc70dea182437991011f8e41ea663c6d722653e4e42b8c83193a329c7ba886b194a393c6ed8e511f2644a47328e6b1b4233bc6e58e6121263fec5dd8c97198e42048258a0b0a0643b2605cc0b183d3ac61428cbc9acf359c36b86f522663f6a714c4510cc5359e1f0832502361bd41d986d71ace13d471486091e123ac41428cbd1c5e34645fd840b080e36b460c4d6782361b5c65b83250dea398c6b381a7193e1824629828520f6358417e8cbd1c5e34641088cd71e9234347df8de5223243647708dc498a71bd473186d71ace314c304832502361a8c1c4861f220234642d98fc70b5e0aac6238ff31ee604946478df11bda3ae2629cc9f034e046c65b83250416314c7f3904903663d541398291171241f41198fed018a30e46968ccd21b23c046f290129acf046c36b8cb7064a1a8c37a86f30712359c379838902361b5c65b83250d46314c82482911fda3b8c0b98ca1226d359e30485670c3e2e6c8808d190b663f1c14882ab188e3fcc8458f73024a37b46b34dfb88fa452264fc2d502ee327a6f2c6f305a6078c6f24d2d98b214047714e2989ea38a26dbcef11832113c26c4e5da252399464b8e6b177636847fd8cef212639846e5510d958e4432730cac5221942464ff90909b432b346d04d1d9a3a39827cacf951cb932966528db696ab2d545234efd88fe3bf281bc3e9206d40ae27f902aa07311e481c510ba2161bb259acb371669358608c8d609ee7042c36c833d02ba3dca7a2cd251f7e3d12753c15d1f7e3a9a864c6f50d8216bc8644bad990234945c04ecf86d23b3a61dcc3b175944de377810702ba44dc7718d2d00c608346fd8c5908fa048c7624bff97fe384a750c1fb023e31447f081a11d413bb6139820b1dda044c35186ef08b633fc7c48d490a0636c46cb8ead0daa1b4c36b811f0e8a0ecc30791431c463f8406280871ebe333469d86ef08b6140c6d88d97044244bc11e8c3918c6345c7e784db1de2300c6a585fb185934ee69d8e1118d238647e78ce1188e35246d58c149c7729446948bba9cc7044473150fb876643ea825c94110ae21ac652904a9b9332944a45037a01a0f8481b5127a24e1bb2731c6d91cc533b622d86a9092541de3518bc69cc71b5c731833d20ed351e63d913a9cc7398c19e8d4719da186c6e48d471cc638ec3788fb321a60cf461550d38d4214e436490d3195642e26e4c6ef2092455c6e4807d00f21bd40fd90b699db0cf467686ef218a0c3469050c599da1bbc37886ed07c2182c6a38e630ab21bd489990c499db351c6768e629a8f0cf46a38e3f041e08447df815d1f2138fe73186a10daa1b4c378860b1a8e0cf471d907b1b2e0c8c19386ef1c7e434c22d8d7d061a437c7cf8ff9051a3f7c8518ee30a6a31648838e211b622f1c27084db06de1a0c6994d7d9c760cf483d832712d61bc47318d470dde38fc6be8fbd10ae320c5d68ca71b6e376c4f98db51b7e24fc6488ca31f2627f48488f9506462ad46cb8a51159a379c88f86f507661bbc22d90d30d42182c19e85ff0c06020481591151dc641e47e88e211dfe4524262847d19322f2a88fca73223e05747c880c51c96318431e80792146161c7204e3f867a351c0bd8f709afb215c47885591afa38fc7258d1f11bd351e731833d0de21bb430583e11a8e1a84704907b1b2e0c9c3778f291a562fbc3788e630c161bb41f08f291a5629cc6a3833d20f60c9c3778d971c76382435086d50da63dd44358acd12d6215c64180c11876329c6598ddb21fa1bc46a3833d20f60c9c3778d970d42)))) (q (q (ReplayFast.packedGroup 6 0x40ea845ce2b21153bae37a86c10766427c2ee85a90c5a1a8c3698eeb1ac638a480a5037867a331c37686ef02ea2f6c08d8e6322ae349437a827b064e019481b85a91a2a2da48525037998e1bb437791570dea0ecc08d903702ea2f6c82486091cc635a48ac85cb1c563d128abc33d0222398c166915719f2116c37986d7198e1bb435186f51aca16d42d985af20f6311c6cb83232142366c766863d17b6316464c8e751ab636c26b2ce63059a455c37985670dea182436b8cc70dda1a8c6b2831b1f8a18f4142828d05163ee45a58ee318b240e42608d9b178e32d48024d659aca455c67c86f50c121b5c66386ed0766382c7a48b389ab70e1c8834b399cc60b3422d86a320722ce46ad903516a20c3c6cd8ea7228232d417d8bdb1b2e316464c8bd31fd1359608886f50de6432467c90571ea218b422d86d7198e1bb43518d650b6a16cc6248c4718360e1c2fc90731cea2f6c8718e9d9d3a34626b2c6f51aca1bcc8648cf920ae3d4431686d50c121b5c66386ed0d460ecc8ac86d30c2a358c65b8ee3207233a473a80c3018a0e1c2c28cb51fea3f3c6cf8cba996f1b543698609076618546b1862d08b61a8c03c872320723dc47539073196e3f3c7c1858509f631728abc6d7198e1bb408d817522ae2f6c03e8c6099f30cf436b86ef0236331c376817500ca0c9c6f7817517b60494753820f19f135962ff86f50c123592736caa91cd9359636b833b1aca18f48504d658dae0cec1058d65063642f466386ed20921bcc08886ef08b6331c37686a30dea0ecc89e8bf50cae14d4301902a9acb398c7a48d5b0de604446b2502b8dde116c04086a320563b8c89e817b1bf63bc471084a921ee441a6fdcc991bf63baa6b2c6f50766359436b8cc70dda4124377845b01020cec351902b1dc605ec5fd84a9227643dc83c4bfb8dea0ecc5fd86ef08b62f0c81c86ef1932306489e8efea2772f9c851913a998f1a8c37a8cc70dde116c5dc847109ea334c1f086091ec61b543698f0921f640047678d49189230548398f27090235c48928b6097730cf45dc8cc70dde140c37a8c9d1a0216bc6238ebb070635245f28c489d77311c73182cd0a06116c3518489092603d40608eba9a031bbc2548d00993b1bd45dc85b112d6215c46f8c9d198e320c6538fcb1bb639c48a88a510dde140c22d893f0d4628fc73183e10c123d8c2d78c47226635745d48383071235246248ff5220e1bcc505910f0bfe41cc6e78aa91b8241fc6e9912914e62eec7328ffb1cda3f6452a911b1e3a27d42bd90fb1dce130c68b4ba99cc60b347b18c470a06116c3518489092603d40608eba97730cf466386ef177213745d48ba517424544281845b0d461bd41d98e6307c2182436a82cd179a398c66386ef21962ee416686f50c120f8462185030766351c5cd847d188e30848808d5508023c2483580a71fda2cd46289148a203331c88086ef1772310c37990cb1736311c610847b1a9211f42818d470daa1bd41f08ba908b61a8c7318e7b1cc60b3430483e10766100c69f8f0920d63e6c0b580a71d823fb465480e31e7539ee3698e7b1e6a314489e913b1d5e0c8c7e38c4e9cf7398c16686a319523aea5e6d1590c2e2f3473d847b08fa1b4c3418b3d080644947b38d170d8a3d2c60f8c2f091637f405984b7097a3a4c87d8e0b0ae638442f98e7718e92cf673182cd0c120ecc784906b167a13cc059849f1aa237f263ec11118f641ea59ec6091e123d340b58b3c979b185c1f086ef09ba140c22d8415080e2f347b38f09096e1b1427b84f3183e1c043388dfc9cf7398c16686ef0a06116c244849301ea030475d4b9b998e1bbc2818bb91886432c6a38e63059a1b5437a860907c213745d48ba51742116c35183b320762e6c1c18d4920e61b4c2008ee71e123e6c2bd816b18ea39ec34e8c7d181e3044338849d1e4a3a6c6fe4b9b9cc60b34281845b0d46122424980f501823aea6a3c1111a8d40ee81d8e32a2031bd430483e1198e2ee462186ef21961a8c731838922020b345cd8ebd188e1a1461085351c6e445485190831d2244ec0f3904718a13af673182cd0712140c75e8ced01ea030475d4b9b9cc60b342b383890dde2e9428186a317362fb47a090ef01823aea5f2c4451b9d2ee619e8cc70dde432c4b5885711be32746418ca71f96376c738915114a2140c22d893f0d4628fc37a8e6307c2182436b86d517721bcc505910f1b822f945548e671cc60b346e086f50c120f8435183b3174610ac1be8eeb22663d340b5847d188e3e6c5db80d52152308424580e501ce038c06f8f3b20523fb46b98a730c2e37ac6cc8f9c9ccf3574894907f1ba62eec7338d530dea35743778be51552398c5dc86f31b82282c36b860921964544528845b0d460ecc51f820b1b9a30646938bfb063642f455a8e6b1b4233bc6e58e61212630f452a911b1e3a27d47c485211dda352489f4d5394e645647fd86171cda3f6452a911b1e3a27d47c48d491aa60f8437a83b31cc615ec2bb868b1e7a31947a34d53a0e611dc6238d530a3a35c460c8f471e1212e4756507f90ae237c2818dbf1eea1a8c4b58e63022237846e4886b2072428459c8f45061e0a345a5821105f641fc6474dcd8dde140c7569061022644f25f2c6d50dea18241f090cb0a06116c35183b30c5a1b048648d6917f6311c3698d7117ca) (ReplayFast.packedGroup 5 0x331c36b9108a0bb06cc82e8085010e3a848984cc9998e04446644bb79f0e1bb4281845b0d460f84215837d1f02122c5db85f71e9940767c3901d0dda0f8430f91270d4218b436a8cc708b644e475f8389189e10b42178f7f1d520ef41c4861f0ace1a8431681fb0daa069c1918f5b048a1b4c77c86c50caa1c042c8859d1812313277ccef90a5e14d47788c1917da30c460f4f7f9efe3e0c639848720e5407637683e10c3e449c2b386a10c5a1b5480e845b22723afc1c4850308f60ef47548c4f0916335477c85910d8a30243698f4a9efb331c0fd86d71efa18f476c4f7d998e3e1c36b8f591efa365c6004f7da212331a600c6f30ace1a843768c0107c2187c893845b1d7e0e242818f7d18322f5c2494f7d8dda1bcc30f856722720ef47be506b9a4e39827c3c6ef198e046c0fd83270dae1b6c83d4cef8db633ba7cfc2051f3d340e37684291a05390e145820f1c85425e08390969ee3398c16680c11ee205740588c5902e63e1c83584bb098e3032663c33d0222331c37691571bde1b5c22d84710d46428431e828d051641cc7ef91411df937be66386ed0dae1bbc08d8175064e019483d8def041e08440908c61166e423a8abce630dea331c37686d722ae18246928b8121920cf437a85a90766400c7718bdb201a02047f091591f8a172c819500382ea1bbc22d86c9200641c42ec863d050a42ca864ce6322ae331c3768d2517020cf48644b81823a047c5c050c9a19217f436b8e63198e1bb48ab8d25178a1b5c37a90c90b6a41ec19383231b2e16cc2d78c471c56116c66386ed0c121a8c1d98c5902f6400c80f8bc70c7a42825e2cbdb18c12f1e5c28bc7178a441c5d583faa19338ac8ab8cc70dda432437a86d70c12398c69283b321163ac47a4831b1f8a18f4146828b1fc22d2c65a8fdf183a2f6c83d8c591b2e428c63d8dfb07ce384c7e2863d0d4641ec6cb845b0dda3adc81c8b849c27384c5f38c47220e41da66ac5350b0e33526fdc45b0d46197c6568c590dda37ec6d884b907f22f145c28e0d183211ec62383c717c214d473c8c771c493d2637a83b3198e1bb436b91570c123d2470590c91c56422c59c4eb19cc60b3437a860906463ac45d682851e9242d405382a90541422e376908b051a392a715c33d0dde331c37691571c5605d47318bdb1e894326864903720ae3d4422d86f50d8218b430486a3076640ec36486d5213e17742f085cd0cc64374775503b867a044486486f5207616cc62390370bf2398c71986d70b6a415c7a8845b198e1bb48ab8d2519022db286ec66521b92db683d864716d932066408e9ca0771bd466386ed0766044437a86092072)) (q (ReplayFast.packedGroup 4 0x33bc6e58e6116fa371c693512b8dda3df46648e63059a331c186819b07c23e1c351845b0a061b5c8958d5f204e3fe482e8c331b2e428c8308cad0cbe318c6118c190cfa02c484e4c3381820c3489586ed0a06398c1668c331c8607ec1f08cfd20f630d4089811f1702335c7fb802f007a052475280d516e63e8407780e7052a30e48858eab190e138c7918f6ea0bb23c46af8aa91cc6331c7be86ed19921b5c82e8a731eea21ac42b8c831876329c46f8ca51c9e25ac6ed8e511f0e36fc186912b127e37246f090110a06116c3518ab51b8234a452883e12212365c63d90a320c232b45c283bd1cb611ec5fb8cd52122282c7ca8bcf1cca40c471d8ffb1cda424c7ec8e6f14aa36845aa8cef218e372c6c8906aa213331c36b91089847398c166819b03f61bb4611842b06fa3e046868dd90486333c8918b789ff3140c18681fb1cc63fe46848b8118f6306c7024d5f9cc6331c7be86ed19921b5c82e8a731eea21ac42b8c831876329c46f8ca51c9e25ac6ed8e511f0e36fc186912b127e37246f090110a062ad46e08d2914a20f846af901d14163e3c7ca8ea11b222edc7c089f51e3a40c471d8ffb18fe39ac6d08cef1b9639847838fd914aa446c52083b30c123dc2750c62d198e0c343768cc90dae44ac7c3845b0d463a846cb8fb09d43) (q (ReplayFast.packedGroup 3 0x428472382cd1b360a340a68cb516da42ba723c11102ba0b346cd8e4719c936263c586ef1cc63df435190ff0c5a36241668d9b067a041c36b8c610422425a7bec6d902223df46638d931f3e3a9a7becf7d198e3e1c36b8f590dda0f0430e8fb30d920f843518b930a06340c7c08cab1a92441c6568db69efb1b6c3768f7d19922ad473182cd225613d47218cc7061a066c6e081fb1a52294442b8c8310d63dd461d8ca71c9e3e1c36a83e112d61a8c644845b0a0611c47fc8aa9204e41cc83a86950d2612142418a7313ea43ec2498ca314820df41c48a0b1cb244a473286d719f6376c8408c971c763fec8498e6f1b42) (ReplayFast.packedGroup 2 0x109502220cf41878f7d1c960a3414586d92142406284ac6d72129392e36b8e4aa14342847cb8fbea1431b6436b86db21420444146828b188a33446b68fbf18b2084471a8c3918f93df67be90ff19121b6436b833d1efa05740888d8921fe18b4731845b1926))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x800088008000000000080002000000000080020008000000820200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x800088008000000000080002000000000080020008000000820200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

set_option maxHeartbeats 4000000 in
open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H4_R1_H4_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x800088008000000000080002000000000080020008000000820200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 59, 87, 101, 115, 157, 175, 219, 231, 235, 251] 0x800088008000000000080002000000000080020008000000820200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j10.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 29 ≠ false
    have hv : Q7.OrbitH7.ext p d 29 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 28) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j9.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ false
    have hv : Q7.OrbitH7.ext p d 43 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j0.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 50 ≠ false
    have hv : Q7.OrbitH7.ext p d 50 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 57 ≠ false
    have hv : Q7.OrbitH7.ext p d 57 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 56) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 87 ≠ false
    have hv : Q7.OrbitH7.ext p d 87 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 22) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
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
  · change Q7.OrbitH7.ext p d 115 ≠ false
    have hv : Q7.OrbitH7.ext p d 115 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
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
  · change Q7.OrbitH7.ext p d 125 ≠ false
    have hv : Q7.OrbitH7.ext p d 125 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j11.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
