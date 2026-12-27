import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0x1de3ac738af)) (.fork (leaf 0x15a2744888d) (leaf 0x142e7e4fa))) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x720a413809) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1d62b4558a3) (leaf 0x18ff1862e))) (.fork (.fork (leaf 0x1ce1a433827) (leaf 0x110619268)) (leaf 0x1ee37c6b897)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x72064)) (.fork (leaf 0x13a26c4a81d) (leaf 0x161ebc296))) (.fork (.fork (leaf 0x1a21842884d) (leaf 0x12e8ac)) (leaf 0x1b6334658c3))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x11e88c)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0x1e61ec3a873) (leaf 0x13c8c8)) (leaf 0x1e63ac718c3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0x1f23dc798d7)) (.fork (leaf 0x1aa2744a893) (leaf 0x15069928c))) (.fork (.fork (leaf 0xd613c25843) (leaf 0xeadce252)) (leaf 0x19631461883))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0xb155b2b4)) (leaf 0x15e2ac5388f)) (.fork (.fork (leaf 0x1d61b43584b) (leaf 0x11be3026e)) (leaf 0x1ba36c6a8cd)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0xee19c1b827)) (.fork (leaf 0x16a2b4528a3) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x105603262)) (leaf 0x1ae35469893))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0xd159b244)) (leaf 0x17e2dc4b837)) (.fork (.fork (leaf 0xfa1ec3983b) (leaf 0x13866927e)) (leaf 0x1d239464869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(up h 119 [117, 115, 87] (by decide))⟩,⟨(up h 70 [72, 78, 86] (by decide)),(prev h 41 7 (by decide))⟩⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 28, 4] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 85 [86, 81, 117] (by decide)),(prev h 63 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 19, 115] (by decide)),(inc h 27 4 (by decide))⟩,(up h 107 [111, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(filled h 49 (by decide))⟩,⟨(up h 78 [77, 74, 14] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 104] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 101 [102, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 57 [58, 61, 121] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 113 [117, 121, 97] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(up h 123 [124, 121, 107] (by decide))⟩,⟨(up h 74 [73, 78, 106] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 37 [39, 33, 53] (by decide)),(inc h 16 6 (by decide))⟩,(up h 97 [98, 101, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(prev h 0 3 (by decide))⟩,(up h 87 [85, 83, 71] (by decide))⟩,⟨⟨(up h 53 [54, 37, 117] (by decide)),(inc h 30 6 (by decide))⟩,(up h 110 [109, 106, 102] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩,⟨(up h 82 [81, 86, 90] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(inc h 24 3 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(inc h 9 4 (by decide))⟩,(up h 91 [95, 75, 27] (by decide))⟩,⟨⟨(up h 61 [62, 57, 29] (by decide)),(inc h 38 7 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x3e87b0f41e634859072)) (.fork (leaf 0x14224447889) (leaf 0x148e8a512))) (.fork (.fork (leaf 0x18e19c23843) (leaf 0xe45c124e)) (leaf 0x1fa2f45a89d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1ea3946a8c5)) (leaf 0x3b05e0b015a2904602c)) (.fork (.fork (leaf 0x398370680ce18823026) (leaf 0x114e22442)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f41081d) (leaf 0xba1340e80d)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xea1742a815) (leaf 0xffdf825e)) (leaf 0x19e32c6384f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x120890)) (leaf 0x1e62ec598a3)) (.fork (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0x13365f4bc)) (leaf 0x1ee3bc73867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3605c09803) (leaf 0x2023fc778bf)) (.fork (leaf 0x1b22644a889) (leaf 0x159eac292))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xf25dd256)) (leaf 0x1ae33c638c3))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0xb956b236)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x13a844)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x1a233c2884f)) (.fork (leaf 0x1ce2dc578a7) (leaf 0x1548f8))) (.fork (.fork (leaf 0x3803085e0b816028020) (leaf 0x10ae0e264)) (leaf 0x1e636c69893))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd85a9248)) (leaf 0x1722dc4c839)) (.fork (.fork (leaf 0x15226444809) (leaf 0x13de74282)) (leaf 0x3e8770ec1d6388650aa))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(prev h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 51, 99] (by decide)),(inc h 14 7 (by decide))⟩,(up h 94 [90, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩,(low h 86 [88, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(prev h 28 6 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 78] (by decide)),(cycle h [6, 14, 38, 46] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 10] (by decide)),(inc h 22 6 (by decide))⟩,(up h 103 [101, 99, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 89 [93, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 37 4 (by decide))⟩,(up h 115 [119, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 1] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 48 4 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 18 7 (by decide))⟩,(up h 99 [97, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(inc h 2 5 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(pinD h 33 0 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(cycle h [39, 40, 103, 104] (by decide))⟩,⟨(up h 83 [87, 91, 115] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 16, 112] (by decide)),(inc h 25 7 (by decide))⟩,(up h 105 [109, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨⟨(up h 68 [76, 84, 4] (by decide)),(inc h 40 4 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0x1121ef)) (.fork (leaf 0x19e2bc4888f) (leaf 0x145e84506))) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0xe0dba372)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x17e2ec578ab)) (.fork (leaf 0x1d62ec578ab) (leaf 0x63e))) (.fork (.fork (leaf 0x1ce1bc33847) (leaf 0x13583a)) (leaf 0x1c23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x11620c05803)) (.fork (leaf 0x1ba2744a88d) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xaa14c22815) (leaf 0xfcdf23e2)) (leaf 0x1d633c6588b))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x11f88e)) (leaf 0x1e62d4598a3)) (.fork (.fork (leaf 0xf61cc29833) (leaf 0x12f65727a)) (leaf 0x3d0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204407809) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x148860))) (.fork (.fork (leaf 0xa213c25847) (leaf 0xee5d53a8)) (leaf 0x1ca354648c5))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0xb5563234)) (leaf 0x1de2fc5782f)) (.fork (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x11fe38270)) (leaf 0x1ba3544e85d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0xee1cc1b833)) (.fork (leaf 0x1ca2d452825) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x1328b4)) (leaf 0x1b635c698c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd4da2246)) (leaf 0x2f85c0b71642984b036)) (.fork (.fork (leaf 0x14622c41803) (leaf 0x13ae6e4da)) (leaf 0x1d638c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(bitC h 54 1 2 (by decide))⟩,⟨(up h 71 [72, 87, 103] (by decide)),(prev h 42 6 (by decide))⟩⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩,⟨(up h 85 [87, 93, 117] (by decide)),(finish h)⟩⟩,⟨⟨(up h 51 [55, 35, 115] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [1, 5, 65, 69] (by decide))⟩,⟨(up h 78 [74, 70, 110] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(prev h 21 7 (by decide))⟩,(up h 101 [103, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 6 1 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨⟨(up h 57 [61, 41, 25] (by decide)),(inc h 36 3 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 24] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 47 0 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 35] (by decide)),(prev h 17 6 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 1 4 (by decide))⟩,(up h 87 [95, 119, 23] (by decide))⟩,⟨⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(inc h 31 7 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(cycle h [25, 27, 57, 59] (by decide))⟩,⟨(up h 82 [90, 114, 18] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 105 [107, 109, 97] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩,⟨⟨(up h 65 [69, 81, 1] (by decide)),(prev h 39 5 (by decide))⟩,(up h 117 [113, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740880d) (leaf 0x1ea3cc6a8b5)) (.fork (leaf 0x1a22c448889) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xd212422809) (leaf 0xe75c738c)) (leaf 0x1fe2fc5d8af))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x1ba36c6a8d3)) (leaf 0x1de2c4578a7)) (.fork (.fork (leaf 0xf21a433829) (leaf 0x117e2826c)) (leaf 0x3e86e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0x4207c0e81b)) (.fork (leaf 0x14227448821) (leaf 0x14f8ee))) (.fork (.fork (leaf 0x3502e0580aa14822014) (leaf 0x102dfe260)) (leaf 0x3b86f0d019e3286308e))) (.fork (.fork (.fork (leaf 0xf20e41b819) (leaf 0xcd593242)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0xfe1dc39867) (leaf 0x13f8ce)) (leaf 0x1d239c72869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x5602c)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xa213c26849) (leaf 0x12d82a)) (leaf 0x1a232463889))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x11d80a)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1de1bc3384f) (leaf 0x13b846)) (leaf 0x1d639471863)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x2023fc4087f)) (.fork (leaf 0x1722c454889) (leaf 0x15687c))) (.fork (.fork (leaf 0xe61ac31843) (leaf 0x10d613424)) (leaf 0x3d06e0d81aa34862094))) (.fork (.fork (.fork (leaf 0x820fc1b81f) (leaf 0xdbdb035e)) (leaf 0x17e2ec5989b)) (.fork (.fork (leaf 0x15626c45883) (leaf 0x140e7a284)) (leaf 0x1fa3b4728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 38] (by decide)),(up h 122 [121, 106, 90] (by decide))⟩,⟨(up h 72 [68, 88, 104] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(cycle h [105, 106, 109, 110] (by decide))⟩,(up h 87 [88, 83, 119] (by decide))⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(inc h 29 5 (by decide))⟩,(low h 109 [110, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(cycle h [13, 14, 15, 16] (by decide))⟩,⟨(up h 80 [78, 72, 16] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 10, 106] (by decide)),(inc h 23 5 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 71] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 60] (by decide)),(inc h 8 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [57, 63, 51] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 116 [115, 114, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(filled h 21 (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 119] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 113 [114, 117, 49] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩,⟨(up h 84 [88, 92, 68] (by decide)),(pinD h 61 0 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 33] (by decide)),(prev h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [95, 89, 77] (by decide))⟩,⟨⟨(up h 69 [65, 77, 85] (by decide)),(inc h 41 3 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x1fe3bc738af)) (.fork (leaf 0x15a2744680d) (leaf 0x144e82502))) (.fork (.fork (leaf 0xa611421803) (leaf 0xdfdb836e)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x1ea3945a8a5)) (.fork (leaf 0x1d62b45588b) (leaf 0x2b9))) (.fork (.fork (leaf 0x1ce19c31847) (leaf 0x11161b268)) (leaf 0x3d86f0d81ae3484b056)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x2402803004003004)) (.fork (leaf 0x1ba2844e895) (leaf 0x14c868))) (.fork (.fork (leaf 0xe615429813) (leaf 0xfbdf025c)) (leaf 0x1b633c658c3))) (.fork (.fork (.fork (leaf 0xe60ec1b833) (leaf 0xc3d802fe)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0x1e61ec3b873) (leaf 0x12d653278)) (leaf 0x1ea3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc0f80f) (leaf 0x1ee3cc738d7)) (.fork (leaf 0x1aa2d44c895) (leaf 0x152e9e28e))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xecdd2254)) (leaf 0x1ca334628c3))) (.fork (.fork (.fork (leaf 0x7a0b41280d) (leaf 0xb355f2bc)) (leaf 0x17e2bc5382f)) (.fork (.fork (leaf 0x1d61ec35863) (leaf 0x11de34270)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0x820840f81d) (leaf 0xde1ac1782b)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x176ee65ca))) (.fork (.fork (leaf 0xfa1742a84d) (leaf 0x106e06262)) (leaf 0x1b635469893))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xd2d9e33a)) (leaf 0x3d85f0b816e2984b036)) (.fork (.fork (leaf 0x102a03) (leaf 0x139e6c280)) (leaf 0x1de3ac718cb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(up h 119 [115, 127, 87] (by decide))⟩,⟨(up h 70 [78, 86, 6] (by decide)),(prev h 42 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(cycle h [82, 90, 114, 122] (by decide))⟩,⟨(up h 85 [86, 69, 117] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 115] (by decide)),(inc h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 57, 9] (by decide)),(inc h 21 5 (by decide))⟩,(up h 101 [103, 97, 109] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 57] (by decide)),(prev h 5 5 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 57 [59, 61, 121] (by decide)),(inc h 35 6 (by decide))⟩,(up h 114 [116, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 71] (by decide)),(up h 123 [121, 115, 107] (by decide))⟩,⟨(up h 74 [76, 90, 106] (by decide)),(inc h 46 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 17 3 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 6] (by decide)),(prev h 0 7 (by decide))⟩,(up h 87 [83, 95, 23] (by decide))⟩,⟨⟨(up h 53 [49, 61, 117] (by decide)),(inc h 31 3 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 32] (by decide)),(cycle h [21, 23, 53, 55] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(prev h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 62] (by decide)),(inc h 24 6 (by decide))⟩,(up h 105 [106, 109, 73] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(prev h 9 7 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(conC h 0 (by decide)),(inc h 39 3 (by decide))⟩,(up h 117 [119, 113, 101] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0x1f23d4798e5)) (.fork (leaf 0x16224446889) (leaf 0x149e8c516))) (.fork (.fork (leaf 0x9211c22809) (leaf 0xe65c5250)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x1da3ac668cb)) (leaf 0x3b05e0b015a2a85202c)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x1368bc)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xde13c1780f)) (.fork (leaf 0x1c22844e899) (leaf 0x16bed029c))) (.fork (.fork (leaf 0x1aa15422815) (leaf 0x1308b0)) (leaf 0x3b86f0d019e3284704e))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xcb58f240)) (leaf 0x3d05c0b51642904a034)) (.fork (.fork (leaf 0xfa1d439855) (leaf 0x1346614c0)) (leaf 0x1e23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0640a813) (leaf 0x85)) (.fork (leaf 0x1762744d893) (leaf 0x14a864))) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0xf45e1258)) (leaf 0x1ae33c63847))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0xbc5712e0)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0x125643484)) (leaf 0x1ce394718a3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0xf61cc35863)) (.fork (leaf 0x1622a453889) (leaf 0x1558fa))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x10c611266)) (leaf 0x3d06c0d51a43104a054))) (.fork (.fork (.fork (leaf 0xfa0f41681d) (leaf 0x12581a)) (leaf 0x1722d44c839)) (.fork (.fork (leaf 0x13623445883) (leaf 0x13f677282)) (leaf 0x1da3ac728cd))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(up h 122 [121, 124, 114] (by decide))⟩,⟨(up h 72 [70, 68, 88] (by decide)),(prev h 43 7 (by decide))⟩⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(cycle h [101, 102, 117, 118] (by decide))⟩,(low h 86 [85, 88, 82, 94, 118, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(cycle h [7, 23, 39, 55] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(inc h 53 5 (by decide))⟩⟩,⟨⟨(up h 42 [34, 10, 106] (by decide)),(pinD h 23 1 (by decide))⟩,(low h 103 [104, 101, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 7 6 (by decide))⟩,(low h 90 [89, 92, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 62, 42] (by decide)),(prev h 37 6 (by decide))⟩,(up h 116 [115, 114, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 12, 42] (by decide)),(forced h 1 1 (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [103, 107, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(prev h 3 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 33 4 (by decide))⟩,(up h 113 [114, 115, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(cycle h [49, 53, 57, 61] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 26 3 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [22, 14, 62] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [90, 76, 28] (by decide))⟩,⟨⟨(up h 69 [70, 65, 77] (by decide)),(inc h 40 7 (by decide))⟩,(up h 118 [117, 114, 102] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0x1ea3cc718d3)) (.fork (leaf 0x31c3385709011e2284300e) (leaf 0x1448d8))) (.fork (.fork (leaf 0x18a15426845) (leaf 0xe2dbe37a)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x1ea3cc5a8b3)) (leaf 0x1d62ec558a3)) (.fork (.fork (leaf 0x1ce19c23827) (leaf 0x113e2043e)) (leaf 0x1b235c6a859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x12222408809)) (.fork (leaf 0x1ba2744681d) (leaf 0x14d86a))) (.fork (.fork (leaf 0x1aa1742c855) (leaf 0xfedf625e)) (leaf 0x1d636c6584b))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc758730c)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0x3c83d0760e618829032) (leaf 0x13165b27a)) (leaf 0x1ee3bc748e7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6208408809) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1722644b889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xde17c2884f) (leaf 0xf05d9256)) (leaf 0x10f1c5))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x11b806)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x121e3c272)) (leaf 0x1fe37c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081f) (leaf 0xba15426845)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x1538f6))) (.fork (.fork (leaf 0x1021842f821) (leaf 0x109e0c264)) (leaf 0x1e635c698c3))) (.fork (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0xd65a5348)) (leaf 0x1722dc5a899)) (.fork (.fork (leaf 0x18628c41803) (leaf 0x13be704de)) (leaf 0x3e8770ec1d63285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(up h 121 [122, 113, 105] (by decide))⟩,⟨(low h 71 [72, 69, 67, 87, 103, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(prev h 14 4 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [89, 90, 121, 122] (by decide))⟩,(up h 85 [81, 93, 117] (by decide))⟩,⟨⟨(up h 51 [35, 19, 115] (by decide)),(prev h 28 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [4, 8, 68, 72] (by decide))⟩,⟨(up h 78 [70, 110, 14] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 106] (by decide)),(inc h 22 4 (by decide))⟩,(up h 101 [109, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 6 5 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(inc h 36 7 (by decide))⟩,(up h 115 [116, 119, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 24] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [75, 68, 92] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(inc h 18 3 (by decide))⟩,(bitC h 33 1 1 (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 32 4 (by decide))⟩,(up h 111 [109, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 80] (by decide)),(cycle h [34, 38, 42, 46] (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(inc h 25 5 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨⟨(up h 65 [81, 97, 1] (by decide)),(prev h 39 7 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x3485909a12c25049812) (leaf 0x14685c))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0x1298a2)) (leaf 0x1141bf))) (.fork (.fork (.fork (leaf 0x15a0c41682b) (leaf 0x1da3ac728e3)) (leaf 0x17e2c45782f)) (.fork (.fork (leaf 0x1d61bc3686b) (leaf 0x1378be)) (leaf 0x3e86f0dc1b63486505a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0b00e) (leaf 0x1422741081d)) (.fork (leaf 0x1662ac51883) (leaf 0x150870))) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x103e00260)) (leaf 0x1a233c48851))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xcf597242)) (leaf 0x1ee2e45b8a7)) (.fork (.fork (leaf 0x1021e434839) (leaf 0x13766727e)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x5d03a)) (.fork (leaf 0x1b62ec4d88b) (leaf 0x14b8e6))) (.fork (.fork (leaf 0x1a21442784d) (leaf 0xf85e925a)) (leaf 0x1d232462889))) (.fork (.fork (.fork (leaf 0x1620c417811) (leaf 0xc05792f0)) (leaf 0x1822c456891)) (.fork (.fork (leaf 0xf61dc3a873) (leaf 0x12964b276)) (leaf 0x1d639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x17a2d44e895)) (.fork (leaf 0x15e2b45588b) (leaf 0x15787e))) (.fork (.fork (leaf 0xde1a433827) (leaf 0x10e615428)) (leaf 0x1be3646b897))) (.fork (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xdcdb2362)) (leaf 0x1762cc5583b)) (.fork (.fork (leaf 0x19a2444688b) (leaf 0x141e7c4f6)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(low h 73 [74, 75, 77, 89, 105, 9] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(pinD h 16 1 (by decide))⟩,(bitC h 30 1 3 (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 86] (by decide)),(cycle h [113, 114, 117, 118] (by decide))⟩,(up h 87 [88, 95, 23] (by decide))⟩,⟨⟨(up h 53 [54, 55, 117] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 11, 7, 31, 47, 79] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 81 [85, 89, 65] (by decide)),(pinD h 55 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(inc h 23 7 (by decide))⟩,(up h 104 [103, 72, 40] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 8 7 (by decide))⟩,(up h 91 [92, 83, 123] (by decide))⟩,⟨⟨(up h 60 [64, 52, 28] (by decide)),(inc h 38 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 77 [69, 93, 109] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 20 5 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 88] (by decide)),(prev h 4 5 (by decide))⟩,(up h 88 [86, 96, 72] (by decide))⟩,⟨⟨(up h 57 [58, 59, 61] (by decide)),(inc h 34 5 (by decide))⟩,(up h 113 [115, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩,⟨(up h 85 [86, 87, 69] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 19] (by decide)),(prev h 26 7 (by decide))⟩,(up h 107 [108, 111, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨⟨(up h 70 [69, 72, 102] (by decide)),(prev h 41 5 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0x1fe3bc758af)) (.fork (leaf 0x19a2b44888d) (leaf 0x144681286))) (.fork (.fork (leaf 0x1021041c821) (leaf 0xdf5b736c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x620a412809) (leaf 0x17a2d4568a5)) (.fork (leaf 0x1d62ec568ab) (leaf 0x2b5))) (.fork (.fork (leaf 0x1ce1bc33863) (leaf 0x110e1a268)) (leaf 0x3d86f0d81ae3184b056)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0x2102202402803004)) (.fork (leaf 0x17a2744d81d) (leaf 0x1626bd296))) (.fork (.fork (leaf 0x1a214426811) (leaf 0xfb5ef25c)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc357f23c)) (leaf 0x1e62dc5a8b3)) (.fork (.fork (leaf 0xea1cc29833) (leaf 0x12c651278)) (leaf 0x1e63ac71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2744c895) (leaf 0x14785e))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x12a824)) (leaf 0x388690ca18c31061842))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xb255d2b8)) (leaf 0x1de2bc5582f)) (.fork (.fork (leaf 0x1d61ec3786b) (leaf 0x138840)) (leaf 0x1ba36c6a89d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1ca2d4528a3) (leaf 0x1518f2))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0x105e04406)) (leaf 0x1b6354698c3))) (.fork (.fork (.fork (leaf 0xf60ec1581b) (leaf 0xd1d9c336)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0xfe1ec3983b) (leaf 0x140850)) (leaf 0x1da3ac658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(up h 119 [117, 127, 87] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(inc h 42 3 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 64] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 24, 4] (by decide)),(cycle h [82, 86, 90, 94] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 115] (by decide)),(inc h 27 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [77, 94, 14] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 8, 104] (by decide)),(inc h 21 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 5 4 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨⟨(up h 57 [58, 41, 25] (by decide)),(inc h 35 4 (by decide))⟩,(up h 113 [117, 121, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 97 [98, 99, 101, 105, 113, 33] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 0 5 (by decide))⟩,(up h 87 [85, 119, 23] (by decide))⟩,⟨⟨(up h 53 [55, 61, 117] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 110 [109, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 82 [81, 90, 114] (by decide)),(pinD h 56 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(prev h 24 4 (by decide))⟩,(up h 105 [106, 109, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 61] (by decide)),(prev h 9 5 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(up h 61 [63, 57, 29] (by decide)),(pinD h 39 0 (by decide))⟩,(up h 117 [118, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3603405803) (leaf 0x3e87b0f41e638869072)) (.fork (leaf 0x1a224447889) (leaf 0x14968b514))) (.fork (.fork (leaf 0x28c3182b04e09011c21006) (leaf 0x1288a0)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x1ee39c6b8c7)) (leaf 0x3b05e0b015a2a84602c)) (.fork (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x115623444)) (leaf 0x1b235c4c859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0f40e815) (leaf 0x7e0bc0f80f)) (.fork (leaf 0x3705e0a013a2684a08c) (leaf 0x14e86c))) (.fork (.fork (leaf 0x1aa1742a815) (leaf 0x1005f93f0)) (leaf 0x1de33c4784f))) (.fork (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xca58d240)) (leaf 0x3d05e0b816a2904a034)) (.fork (.fork (leaf 0x1e83b0740e618829032) (leaf 0x133e604be)) (leaf 0x1ee39c53867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x1b22844c889) (leaf 0x15aeae292))) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x12c8a8)) (leaf 0x1ce35c638c3))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0xba56d236)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xde1ac3384f) (leaf 0x124e42274)) (leaf 0x1e639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x248290320340580a012804) (leaf 0x20238440861)) (.fork (leaf 0x34c3985b0ae15029c43026) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0xd619c31843) (leaf 0x133836)) (leaf 0x3d06e0d81aa3104a054))) (.fork (.fork (.fork (leaf 0x17a0f41d81d) (leaf 0xd95ab248)) (leaf 0x1722d454839)) (.fork (.fork (leaf 0x1922a444809) (leaf 0x13e675282)) (leaf 0x1e23b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [6, 1, 13] (by decide)),(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩,⟨(up h 72 [71, 68, 104] (by decide)),(prev h 43 6 (by decide))⟩⟩,⟨⟨(low h 35 [36, 33, 39, 43, 3, 99] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(cycle h [99, 107, 115, 123] (by decide))⟩,(low h 86 [85, 88, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(prev h 28 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [10, 30, 78] (by decide)),(cycle h [7, 15, 23, 31] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 110] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 42 [46, 10, 106] (by decide)),(prev h 22 7 (by decide))⟩,(up h 103 [119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(inc h 7 4 (by decide))⟩,(low h 90 [92, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(prev h 37 5 (by decide))⟩,(up h 115 [123, 83, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(inc h 48 6 (by decide))⟩⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 99 [97, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 2 7 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 55 [53, 51, 39] (by decide)),(inc h 33 3 (by decide))⟩,(up h 113 [114, 115, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 18 [20, 22, 26, 2, 50, 82] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩,⟨(low h 83 [84, 87, 91, 67, 115, 19] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 33] (by decide)),(pinD h 26 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 94] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 28] (by decide))⟩,⟨⟨(up h 68 [84, 100, 4] (by decide)),(inc h 40 5 (by decide))⟩,(up h 118 [117, 120, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x1161ef)) (.fork (leaf 0x19e2bc4780f) (leaf 0x146685508))) (.fork (.fork (leaf 0xaa13422843) (leaf 0xe25bd24e)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x1722dc5a8b3)) (leaf 0x1d62bc5588b)) (.fork (.fork (leaf 0xee19c23827) (leaf 0x11361f26a)) (leaf 0x1f23646b8d5)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d80b) (leaf 0x14620c11803)) (.fork (leaf 0x1ba2744a81d) (leaf 0x165ec4298))) (.fork (.fork (leaf 0xea1742c855) (leaf 0x12f8ae)) (leaf 0x1d636c658c3))) (.fork (.fork (.fork (leaf 0x1661cc1d833) (leaf 0xc6d8623e)) (leaf 0x1e62d459893)) (.fork (.fork (leaf 0x1e61ec39833) (leaf 0x13065927a)) (leaf 0x3d0760e81ca38852064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204406809) (leaf 0x1ee35c5b877)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x1566a5290))) (.fork (.fork (leaf 0xbe14427847) (leaf 0x12b826)) (leaf 0x1ca35462845))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0xb6565234)) (leaf 0x3b85f0af1542984702e)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x1398c2)) (leaf 0x1c237c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f811) (leaf 0x1722dc1c837)) (.fork (leaf 0x16e2bc548a7) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe17c2781f) (leaf 0x10960b264)) (leaf 0x1b635c69893))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd5da4246)) (leaf 0x1822e45b8b5)) (.fork (.fork (leaf 0x14624c41803) (leaf 0x13b66f4dc)) (leaf 0x3e8770eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(bitC h 54 1 4 (by decide))⟩,⟨(up h 71 [87, 103, 7] (by decide)),(prev h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(cycle h [89, 90, 91, 92] (by decide))⟩,(up h 85 [87, 69, 117] (by decide))⟩,⟨⟨(up h 51 [59, 35, 19] (by decide)),(inc h 28 3 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 29] (by decide)),(cycle h [1, 17, 65, 81] (by decide))⟩,⟨(up h 78 [74, 110, 14] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 58] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 101 [97, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 57, 89] (by decide)),(inc h 6 4 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨⟨(up h 57 [61, 25, 121] (by decide)),(inc h 36 5 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 16] (by decide)),(up h 123 [107, 91, 59] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(inc h 47 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 47] (by decide)),(pinD h 18 0 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 1 6 (by decide))⟩,(low h 87 [85, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 111 [112, 109, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 48] (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [39, 63, 15] (by decide)),(inc h 25 4 (by decide))⟩,(up h 105 [107, 109, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(inc h 10 6 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩,⟨⟨(up h 65 [73, 81, 1] (by decide)),(prev h 39 6 (by decide))⟩,(low h 117 [119, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x13625449883) (leaf 0x14d69328a))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x1ee3cc6b8d3)) (leaf 0x17e2c45788f)) (.fork (.fork (leaf 0x1d21a433849) (leaf 0x118e2a26c)) (leaf 0x3e86f0dc1b63484d05a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1c22844e821) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21642a849) (leaf 0x1035ff260)) (leaf 0x1a233c64851))) (.fork (.fork (.fork (leaf 0x1721e41c837) (leaf 0xce595242)) (leaf 0x17e2e45b837)) (.fork (.fork (leaf 0xee1cc33837) (leaf 0x136e6627e)) (leaf 0x1f23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0x5a034)) (.fork (leaf 0x1b62744d81b) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0xe21442784d) (leaf 0xf75e725a)) (leaf 0x1d232463889))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0xbf57723a)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x1021c437851) (leaf 0x128649276)) (leaf 0x1e6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc13823) (leaf 0x1ba3344e88d)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1887092ac))) (.fork (.fork (leaf 0xd219c31847) (leaf 0x10de14426)) (leaf 0x1be3646b8c7))) (.fork (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0xdc5b1360)) (leaf 0x17e2ec5583b)) (.fork (.fork (leaf 0x13a2444688b) (leaf 0x14167b4f4)) (leaf 0x1da3945686d))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [74, 77, 65] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩,(up h 87 [88, 95, 71] (by decide))⟩,⟨⟨(up h 52 [51, 36, 116] (by decide)),(inc h 29 7 (by decide))⟩,(low h 109 [110, 111, 105, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [11, 31, 47] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 23 6 (by decide))⟩,(up h 104 [103, 100, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 60, 92] (by decide)),(inc h 8 5 (by decide))⟩,(up h 91 [92, 95, 27] (by decide))⟩,⟨⟨(up h 59 [57, 51, 27] (by decide)),(inc h 38 4 (by decide))⟩,(up h 116 [115, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(filled h 25 (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 56] (by decide)),(inc h 20 3 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 4 3 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(up h 56 [55, 64, 40] (by decide)),(inc h 34 3 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 51] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 26 6 (by decide))⟩,(up h 107 [108, 111, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨⟨(up h 70 [69, 72, 78] (by decide)),(prev h 41 4 (by decide))⟩,(up h 118 [114, 86, 54] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0x1de33c5786f)) (.fork (leaf 0x15e2444788b) (leaf 0x145683504))) (.fork (.fork (leaf 0xc612c21803) (leaf 0xe05b9370)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x1622bc568ab)) (.fork (leaf 0x1d62bc558a3) (leaf 0x2bd))) (.fork (.fork (leaf 0xee1bc33827) (leaf 0x111e1c268)) (leaf 0x3d86f0d81ae34863056)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0x3f07c0f01c030040)) (.fork (leaf 0x1ba2f45089d) (leaf 0x164ec2298))) (.fork (.fork (leaf 0x1aa1642a853) (leaf 0xfc5f13e0)) (leaf 0x1d636c678cb))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0xc4d82302)) (leaf 0x1e62ec5a8b3)) (.fork (.fork (leaf 0xf61cc31853) (leaf 0x13d84a)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2203c06809) (leaf 0x1ee3cc6b8b7)) (.fork (leaf 0x16a2744a815) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x3302e05009a1282200c) (leaf 0xeddd4254)) (leaf 0x1ca31461845))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0xb4561234)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0x1d61ec3582b) (leaf 0x11ee36270)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1622b41882d)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x1776e75cc))) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x10760740c)) (leaf 0x1e6354698c3))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x123896)) (leaf 0x3d85f0b816e2c84b036)) (.fork (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x13a66d4d8)) (leaf 0x1de3ac5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(up h 119 [103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 87] (by decide)),(prev h 42 5 (by decide))⟩⟩,⟨⟨(up h 33 [37, 49, 1] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(cycle h [85, 86, 87, 88] (by decide))⟩,⟨(up h 85 [87, 81, 117] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 19] (by decide)),(inc h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 94, 110] (by decide)),(inc h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 106] (by decide)),(prev h 21 6 (by decide))⟩,(up h 101 [103, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(prev h 5 7 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨⟨(up h 57 [61, 49, 41] (by decide)),(pinD h 36 0 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 4] (by decide)),(up h 123 [121, 107, 91] (by decide))⟩,⟨(up h 74 [78, 90, 10] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 6, 102] (by decide)),(inc h 17 5 (by decide))⟩,(up h 98 [97, 114, 34] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(inc h 1 2 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 53 [61, 21, 117] (by decide)),(inc h 31 5 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(prev h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(prev h 24 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(pinD h 10 1 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 39 4 (by decide))⟩,(up h 117 [119, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x1ea3cc728d5)) (.fork (leaf 0x16228448889) (leaf 0x14be9028a))) (.fork (.fork (leaf 0xd212423809) (leaf 0xe6dc6250)) (leaf 0x17e2ec5b8af))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x1de3ac678cb)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x1d21c434867) (leaf 0x11762726c)) (leaf 0x1be36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f817) (leaf 0x13a2540e815)) (.fork (leaf 0x1822844e891) (leaf 0x16ced229c))) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1025fd260)) (leaf 0x378680cf1943184704e))) (.fork (.fork (.fork (leaf 0xf20e41b829) (leaf 0x121812)) (leaf 0x3d05e0b816a2c852034)) (.fork (.fork (leaf 0xf21dc39867) (leaf 0x134e624c2)) (leaf 0x1d239c728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0x87)) (.fork (leaf 0x1762744d88b) (leaf 0x15deb4294))) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0xf55e3258)) (leaf 0x1101c7))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0xbd5732e4)) (leaf 0x1822c457891)) (.fork (.fork (leaf 0xfe1bc3384f) (leaf 0x126645274)) (leaf 0x1d6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x2023e440879)) (.fork (leaf 0x1722a452889) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xe619c31823) (leaf 0x10ce12422)) (leaf 0x3706c0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xdb5af24a)) (leaf 0x17a2ec5983b)) (.fork (.fork (leaf 0x15623c45883) (leaf 0x142854)) (leaf 0x1fa3b4758ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(up h 122 [121, 114, 106] (by decide))⟩,⟨(up h 72 [68, 80, 88] (by decide)),(inc h 44 4 (by decide))⟩⟩,⟨⟨(up h 36 [35, 52, 4] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(cycle h [101, 103, 117, 119] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 52 [51, 56, 116] (by decide)),(inc h 29 4 (by decide))⟩,(up h 109 [111, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 31] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 60] (by decide)),(pinD h 8 0 (by decide))⟩,(low h 90 [89, 92, 94, 82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 57, 51] (by decide)),(prev h 37 7 (by decide))⟩,(up h 116 [115, 114, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(forced h 2 1 (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 19 6 (by decide))⟩,(bitC h 34 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(prev h 3 6 (by decide))⟩,(up h 88 [87, 96, 72] (by decide))⟩,⟨⟨(up h 55 [51, 63, 39] (by decide)),(inc h 33 6 (by decide))⟩,(up h 113 [114, 117, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩,⟨(up h 84 [82, 92, 68] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 17] (by decide)),(prev h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 12 3 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩,⟨⟨(up h 69 [71, 65, 85] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 118 [117, 126, 86] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0x3e87b0f31c434859072)) (.fork (leaf 0x11518f) (leaf 0x148689510))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe3dc024e)) (leaf 0x1fa2f45a8ad))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x1ee3cc5b8b3)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x114621440)) (leaf 0x1c23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e80d) (leaf 0x15222414809)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xea1642a815) (leaf 0xff5f725e)) (leaf 0x3b06e0d019a3286208c))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0xc8589310)) (leaf 0x1e62dc598a3)) (.fork (.fork (leaf 0x3c83b0740e618829032) (leaf 0x132e5e27c)) (leaf 0x1ee3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x1422644a889) (leaf 0x149862))) (.fork (.fork (leaf 0xde17c2784b) (leaf 0xf15db256)) (leaf 0x1ae324638c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0xb8569236)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x1da1b42682d) (leaf 0x122e3e272)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0xa213c2684b)) (.fork (leaf 0x1ce2bc538a3) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x1021842e851) (leaf 0x10a60d264)) (leaf 0x1e635c69853))) (.fork (.fork (.fork (leaf 0x820f41d81d) (leaf 0x124898)) (leaf 0x1722dc5a839)) (.fork (.fork (leaf 0x15224444809) (leaf 0x1418d2)) (leaf 0x3e8770ec1d63885506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩,⟨(bitC h 6 1 4 (by decide)),(prev h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 14 6 (by decide))⟩,(up h 94 [90, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(cycle h [89, 91, 121, 123] (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(prev h 28 5 (by decide))⟩,(up h 108 [107, 112, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 78] (by decide)),(cycle h [4, 20, 68, 84] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 10] (by decide)),(inc h 22 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 49, 41, 25, 121] (by decide)),(inc h 37 3 (by decide))⟩,(up h 115 [116, 123, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(up h 76 [74, 80, 68] (by decide)),(pinD h 48 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 55] (by decide)),(inc h 18 5 (by decide))⟩,(up h 99 [100, 97, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 2 3 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(up h 54 [38, 22, 118] (by decide)),(inc h 32 6 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [37, 38, 39, 40] (by decide))⟩,⟨(up h 83 [81, 87, 115] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 64] (by decide)),(inc h 25 6 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 14] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨⟨(up h 68 [72, 84, 4] (by decide)),(pinD h 40 1 (by decide))⟩,(low h 117 [118, 119, 113, 125, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0x1ea3945a875)) (.fork (leaf 0x1aa2644a893) (leaf 0x14f69728c))) (.fork (.fork (leaf 0xd613425843) (leaf 0xe9dcc252)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x1de3ac738e3)) (leaf 0x1622bc4782f)) (.fork (.fork (leaf 0xf61b43582b) (leaf 0x11ae2e26e)) (leaf 0x1c23746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0x7e0dc17827)) (.fork (leaf 0x15a2a4528a3) (leaf 0x172ede2a0))) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x131832)) (leaf 0x1ae354698c3))) (.fork (.fork (.fork (leaf 0x1760fc1d81b) (leaf 0x122894)) (leaf 0x1ee2fc5b8b3)) (.fork (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0x137e6827e)) (leaf 0x1f23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x6a054)) (.fork (leaf 0x1422744d81d) (leaf 0x1616bb296))) (.fork (.fork (leaf 0x1a214427811) (leaf 0xf95eb25a)) (leaf 0x1d234464889))) (.fork (.fork (.fork (leaf 0x820c416811) (leaf 0xc157b2f4)) (leaf 0x1e22c456831)) (.fork (.fork (leaf 0xf61d439853) (leaf 0x12a64d276)) (leaf 0x1e639c718c3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1ea3545a895)) (.fork (leaf 0x15e2b45582b) (leaf 0x18bf102ae))) (.fork (.fork (leaf 0xee1a433827) (leaf 0x1348b8)) (leaf 0x1ae34c63897))) (.fork (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0xdd5b3364)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (.fork (leaf 0x19a2744688b) (leaf 0x14267d4f8)) (leaf 0x1fe3bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(up h 122 [114, 90, 58] (by decide))⟩,⟨(up h 74 [73, 76, 106] (by decide)),(inc h 45 4 (by decide))⟩⟩,⟨⟨(up h 37 [38, 33, 53] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(cycle h [113, 115, 117, 119] (by decide))⟩,(up h 87 [88, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 21] (by decide)),(inc h 30 4 (by decide))⟩,(up h 110 [109, 112, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 55 5 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 93] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩,⟨⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 38 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(filled h 41 (by decide))⟩,⟨(up h 78 [77, 80, 14] (by decide)),(inc h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(inc h 20 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 8] (by decide)),(prev h 4 7 (by decide))⟩,(up h 88 [86, 120, 24] (by decide))⟩,⟨⟨(up h 57 [58, 61, 41] (by decide)),(inc h 34 7 (by decide))⟩,(up h 113 [115, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩,⟨(up h 85 [86, 87, 21] (by decide)),(inc h 62 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 59, 19] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩,⟨⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 12 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 102] (by decide)),(prev h 41 6 (by decide))⟩,(up h 119 [117, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0x1fe3bc758cf)) (.fork (leaf 0x19a2744888d) (leaf 0x143856))) (.fork (.fork (leaf 0x1021041e839) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x1ba36c4e89b)) (.fork (leaf 0x1762b45588b) (leaf 0x2b3))) (.fork (.fork (leaf 0xde19c31827) (leaf 0x110619430)) (leaf 0x3d86f0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0x79072)) (.fork (leaf 0x13a26c4681d) (leaf 0x161ebc576))) (.fork (.fork (leaf 0x1a21c42884d) (leaf 0xfadee25c)) (leaf 0x1d6334658c3))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0xc2d7e23c)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xea1cc31833) (leaf 0x12be50278)) (leaf 0x1e63ac718a3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x1f23dc738d7)) (.fork (leaf 0x1aa2d44a893) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xd613c2580b) (leaf 0xeb5cf252)) (leaf 0x1c634c61883))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0xb1d5c2b6)) (leaf 0x15e2ac4782f)) (.fork (.fork (leaf 0x1d61b43582b) (leaf 0x11c63126e)) (leaf 0x1fa3746d8d5)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x620bc1682b)) (.fork (leaf 0x1ca2b4528a3) (leaf 0x151872))) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x105e04262)) (leaf 0x1ae35469853))) (.fork (.fork (.fork (leaf 0x1761ec1d833) (leaf 0xd1d9c244)) (leaf 0x1ee2fc5b837)) (.fork (.fork (leaf 0xfe1ec3986b) (leaf 0x1386694d0)) (leaf 0x1d239454869))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(up h 119 [117, 127, 103] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 64] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(cycle h [77, 78, 109, 110] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 27 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(filled h 56 (by decide))⟩,⟨(up h 78 [77, 70, 14] (by decide)),(prev h 50 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 56, 104] (by decide)),(inc h 21 3 (by decide))⟩,(up h 101 [102, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 5 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 57 [58, 49, 25] (by decide)),(inc h 35 3 (by decide))⟩,(up h 113 [117, 121, 81] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [73, 90, 106] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 37 [39, 53, 5] (by decide)),(inc h 16 7 (by decide))⟩,(up h 97 [105, 113, 65] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(prev h 0 4 (by decide))⟩,(up h 87 [85, 71, 23] (by decide))⟩,⟨⟨(up h 53 [54, 21, 117] (by decide)),(inc h 30 7 (by decide))⟩,(up h 110 [109, 106, 126] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩,⟨(up h 82 [81, 86, 114] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 24 4 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 61, 93] (by decide)),(inc h 9 5 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩,⟨⟨(up h 61 [63, 57, 53] (by decide)),(prev h 38 7 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0x3e87b0f41e638859072)) (.fork (leaf 0x16224447889) (leaf 0x14968b288))) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x128820)) (leaf 0x17a2d44e83d))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x1be35c678c7)) (leaf 0x3b05e0ad1542904602c)) (.fork (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x11562326a)) (leaf 0x1f23646b859)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0xda1341680d)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x1696cb594))) (.fork (.fork (leaf 0x1aa1d42e855) (leaf 0xffdf83ee)) (leaf 0x1be33c6384f))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0xc9d8c240)) (leaf 0x1e62ec59893)) (.fork (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0x133e6027c)) (leaf 0x1de39c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x2023fc6f8bf)) (.fork (leaf 0x1722844c889) (leaf 0x15a6ad292))) (.fork (.fork (leaf 0x19e13c2580f) (leaf 0x12c828)) (leaf 0x1ce33c638c3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0xb9d6c236)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xe21bc2782f) (leaf 0x13a8c4)) (leaf 0x1d639c728e3)))) (.fork (.fork (.fork (.fork (leaf 0x5a0a412823) (leaf 0xea1cc2a853)) (.fork (leaf 0x16e2bc53827) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xe61ac33863) (leaf 0x10ae0e41a)) (leaf 0x1ba35462895))) (.fork (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd8daa248)) (leaf 0x1822e45a839)) (.fork (.fork (leaf 0x19226444809) (leaf 0x13de744e6)) (leaf 0x1e23b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩,⟨(up h 72 [71, 68, 88] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 94 [90, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [99, 103, 107, 111] (by decide))⟩,(low h 86 [85, 82, 94, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(inc h 28 7 (by decide))⟩,(up h 108 [107, 124, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(cycle h [6, 22, 38, 54] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(prev h 52 7 (by decide))⟩⟩,⟨⟨(up h 42 [46, 58, 106] (by decide)),(prev h 22 6 (by decide))⟩,(up h 103 [99, 111, 39] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(inc h 7 3 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(inc h 37 5 (by decide))⟩,(up h 115 [119, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(up h 127 [128, 111, 95] (by decide))⟩,⟨(up h 76 [80, 68, 92] (by decide)),(inc h 48 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 7, 103] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 99 [97, 103, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(inc h 2 6 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 55 [56, 39, 23] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 113 [114, 115, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 22] (by decide)),(cycle h [41, 42, 57, 58] (by decide))⟩,⟨(up h 83 [87, 91, 19] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 57] (by decide)),(prev h 25 7 (by decide))⟩,(up h 106 [110, 98, 74] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 14, 62] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [90, 96, 28] (by decide))⟩,⟨⟨(up h 68 [76, 100, 4] (by decide)),(prev h 40 4 (by decide))⟩,(up h 118 [117, 120, 114] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0x114a27)) (.fork (leaf 0x19e2bc4788b) (leaf 0x146685286))) (.fork (.fork (leaf 0xaa12422843) (leaf 0x12789e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x1de3ac578ab)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0x1ce1bc33827) (leaf 0x1358ba)) (leaf 0x1b235c6a8c9)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0d813) (leaf 0x12620c09803)) (.fork (leaf 0x13a2544681d) (leaf 0x1656c3584))) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x12f82e)) (leaf 0x1d633c6584b))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0xc658523e)) (leaf 0x16a2cc51833)) (.fork (.fork (leaf 0x1e61ec39853) (leaf 0x12fe5827a)) (leaf 0x3b0740e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee39c6b8b7)) (.fork (leaf 0x1ae2dc4b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xde1442784b) (leaf 0xeedd63aa)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb5d64234)) (leaf 0x1de2bc4782f)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x139842)) (leaf 0x1c237c6d8d7)))) (.fork (.fork (.fork (.fork (leaf 0x820840f811) (leaf 0xf61cc1d833)) (.fork (leaf 0x16e2a4538a3) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0xc217c2781f) (leaf 0x108e0a264)) (leaf 0x1e636c6b8d3))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd55a3246)) (leaf 0x3d85f0b816e2c853096)) (.fork (.fork (leaf 0x18622c41803) (leaf 0x13b66f280)) (leaf 0x1d632c5586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 71 [69, 87, 103] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 34 [33, 36, 42] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [85, 87, 117, 119] (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 51 [55, 19, 115] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 29] (by decide)),(cycle h [1, 9, 65, 73] (by decide))⟩,⟨(up h 78 [74, 70, 14] (by decide)),(prev h 51 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 101 [103, 117, 37] (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(inc h 6 3 (by decide))⟩,(up h 89 [90, 81, 25] (by decide))⟩,⟨⟨(up h 57 [61, 41, 121] (by decide)),(inc h 36 4 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 123 [115, 107, 91] (by decide))⟩,⟨(up h 75 [73, 91, 107] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 39 [40, 37, 55] (by decide)),(prev h 17 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(inc h 1 5 (by decide))⟩,(up h 87 [71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 111 [112, 109, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 32] (by decide)),(cycle h [25, 29, 57, 61] (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 15] (by decide)),(inc h 25 3 (by decide))⟩,(up h 105 [107, 109, 121] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨⟨(up h 65 [69, 97, 1] (by decide)),(inc h 39 6 (by decide))⟩,(up h 117 [101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1f23d4728b5)) (.fork (leaf 0x12e25449883) (leaf 0x14ce92522))) (.fork (.fork (leaf 0xd214424809) (leaf 0xe7dc8250)) (leaf 0x17e2ec5783f))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x1be36c6b8d3)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0x1d21e434867) (leaf 0x11862926c)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d817) (leaf 0x7a0ec0e81b)) (.fork (leaf 0x1822844e821) (leaf 0x16f6d729e))) (.fork (.fork (leaf 0x3503a05c0b015429044) (leaf 0x102dfe3fa)) (leaf 0x1a233c66851))) (.fork (.fork (.fork (leaf 0x1720e41b819) (leaf 0xcdd94242)) (leaf 0x17e2e45b8a7)) (.fork (.fork (leaf 0xfe1dc39837) (leaf 0x13666527e)) (leaf 0x1e23a473869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x5702e)) (.fork (leaf 0x1762744d81b) (leaf 0x15e6b5568))) (.fork (.fork (leaf 0xc21442784d) (leaf 0x12d8aa)) (leaf 0x1b232463889))) (.fork (.fork (.fork (leaf 0x1620c417829) (leaf 0x11d88a)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1de1bc3382f) (leaf 0x13b8c6)) (leaf 0x1e6394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1d22c454889) (leaf 0x1568fc))) (.fork (.fork (leaf 0xe61ac31823) (leaf 0x10de14266)) (leaf 0x1b235c698c7))) (.fork (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0xdc5b124a)) (leaf 0x17e2ec5983b)) (.fork (.fork (leaf 0x3285509a11c2304580a) (leaf 0x14167b284)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [74, 75, 65] (by decide)),(prev h 44 6 (by decide))⟩⟩,⟨⟨(up h 36 [40, 52, 4] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(cycle h [105, 107, 109, 111] (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 52 [51, 60, 116] (by decide)),(inc h 29 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 47] (by decide)),(cycle h [13, 14, 29, 30] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(inc h 54 5 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 46, 34, 58, 106] (by decide)),(prev h 23 5 (by decide))⟩,(up h 104 [103, 102, 40] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 12, 92] (by decide)),(inc h 8 4 (by decide))⟩,(up h 91 [92, 95, 83] (by decide))⟩,⟨⟨(up h 59 [57, 63, 27] (by decide)),(inc h 38 3 (by decide))⟩,(up h 116 [115, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(filled h 22 (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(prev h 49 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 88] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 55 [51, 23, 119] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 49 [53, 57, 17] (by decide)),(inc h 26 6 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [95, 89, 29] (by decide))⟩,⟨⟨(low h 69 [70, 71, 77, 85, 101, 5] (by decide)),(inc h 41 4 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0x1de39c678af)) (.fork (leaf 0x19a2744680d) (leaf 0x145683286))) (.fork (.fork (leaf 0xa611c21803) (leaf 0xe05b924c)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x720c414809) (leaf 0x17e2dc578a7)) (.fork (leaf 0x1762bc558a3) (leaf 0x2bb))) (.fork (.fork (leaf 0x1ce19c31827) (leaf 0x11161b434)) (leaf 0x3786c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x640a813024043084)) (.fork (leaf 0x1ba2844e88d) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xb215429845) (leaf 0xfbdf03de)) (leaf 0x1d633c658c3))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0xc4581300)) (leaf 0x1762d459893)) (.fork (.fork (leaf 0x1e61dc39853) (leaf 0x12de54278)) (leaf 0x1d2394628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0x1ee3cc738b7)) (.fork (leaf 0x1aa2d44e895) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xed5d3254)) (leaf 0x1ca354628c3))) (.fork (.fork (.fork (leaf 0xda0f416825) (leaf 0x11a804)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1d61ec3584b) (leaf 0x11e635270)) (leaf 0x1fa3746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0xf61ac1d82b)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xba1542681d) (leaf 0x107607262)) (leaf 0x1b635469853))) (.fork (.fork (.fork (leaf 0x1761ec1d81b) (leaf 0x123816)) (leaf 0x3d85c0b71642984b036)) (.fork (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x13a66d280)) (leaf 0x1de3ac7186b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(up h 119 [115, 103, 87] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 28, 4] (by decide)),(cycle h [83, 87, 91, 95] (by decide))⟩,⟨(up h 85 [87, 81, 93] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 51 [49, 19, 115] (by decide)),(prev h 27 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 34] (by decide)),(prev h 21 5 (by decide))⟩,(up h 101 [103, 97, 117] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(prev h 5 6 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨⟨(up h 57 [59, 41, 121] (by decide)),(inc h 35 7 (by decide))⟩,(up h 114 [116, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(up h 123 [121, 115, 91] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 17 4 (by decide))⟩,(up h 98 [97, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 53 [61, 37, 117] (by decide)),(inc h 31 4 (by decide))⟩,(up h 110 [109, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [21, 29, 53, 61] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 24 7 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩,⟨⟨⟨(up h 29 [13, 61, 93] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩,⟨⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(inc h 39 4 (by decide))⟩,(up h 117 [119, 113, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fa3d4798e5)) (.fork (leaf 0x1a224446889) (leaf 0x14585a))) (.fork (.fork (leaf 0xa212423809) (leaf 0xe65c5388)) (leaf 0x1822fc5b8af))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x1be36c678cb)) (leaf 0x2f0580ad1542904602c)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x116e2626c)) (leaf 0x1ba36c6589b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d80f) (leaf 0xba1540e815)) (.fork (leaf 0x1422744c821) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0x1aa1d42a815) (leaf 0x101dfc260)) (leaf 0x3b8680cf1943184704e))) (.fork (.fork (.fork (leaf 0x1721041c837) (leaf 0xcbd9031e)) (leaf 0x3d05e0b816a2c84a034)) (.fork (.fork (leaf 0x1ea1d439855) (leaf 0x134e6227c)) (leaf 0x1f23a4738e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740a813) (leaf 0x7)) (.fork (leaf 0x1b62744d893) (leaf 0x15d6b3294))) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0xf4de2258)) (leaf 0x38c398670c818e30843046))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0xbcd722e2)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xde1ac2782f) (leaf 0x125e44274)) (leaf 0x1e63ac728e3)))) (.fork (.fork (.fork (.fork (leaf 0xce0a413823) (leaf 0x2023c440871)) (.fork (leaf 0x1722a453889) (leaf 0x184f022aa))) (.fork (.fork (leaf 0xe619c31843) (leaf 0x10ce12266)) (leaf 0x3d06e0d81aa3484a054))) (.fork (.fork (.fork (leaf 0x820fc1d837) (leaf 0x12589a)) (leaf 0x1f22e45a839)) (.fork (.fork (leaf 0x19623445883) (leaf 0x13f6774ec)) (leaf 0x1da3ac728ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 122 [121, 126, 114] (by decide))⟩,⟨(up h 72 [70, 68, 104] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(prev h 15 4 (by decide))⟩,(up h 95 [96, 91, 87] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(cycle h [101, 103, 109, 111] (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 22] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 29 3 (by decide))⟩,(up h 109 [110, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 7] (by decide)),(cycle h [10, 14, 42, 46] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 42 [58, 10, 106] (by decide)),(inc h 23 3 (by decide))⟩,(low h 103 [104, 101, 99, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 92] (by decide)),(prev h 7 7 (by decide))⟩,(low h 90 [89, 92, 94, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 42, 122] (by decide)),(inc h 37 7 (by decide))⟩,(up h 116 [115, 114, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 42] (by decide)),(forced h 2 0 (by decide))⟩,⟨(up h 77 [78, 73, 109] (by decide)),(inc h 49 4 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(inc h 19 5 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(prev h 3 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 55 [53, 39, 23] (by decide)),(inc h 33 5 (by decide))⟩,(up h 113 [114, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 17, 51] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩,⟨(up h 84 [83, 92, 68] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 33] (by decide)),(inc h 26 4 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 27] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [90, 124, 28] (by decide))⟩,⟨⟨(up h 69 [70, 65, 101] (by decide)),(prev h 40 7 (by decide))⟩,(up h 118 [117, 114, 86] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0x1ea3cc69873)) (.fork (leaf 0x11318f) (leaf 0x148689288))) (.fork (.fork (leaf 0xce12423843) (leaf 0xe35bf24e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x17e2ec5b8b3)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x11462126a)) (leaf 0x1c23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x7a0840e815) (leaf 0x1322240c809)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1686c929a))) (.fork (.fork (leaf 0xea1642a845) (leaf 0xfedf63ea)) (leaf 0x1da3346284d))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xc7d8830e)) (leaf 0x1e62ec5b8b3)) (.fork (.fork (leaf 0x3c83d0740e618829032) (leaf 0x13e8cc)) (leaf 0x1de3a473867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa208408809) (leaf 0x110a1f)) (.fork (leaf 0x1b22644b889) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xf0dda256)) (leaf 0x19e324638c3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0xb7d68236)) (leaf 0x3b8580af1542984702e)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x12263d272)) (leaf 0x1be36c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081f) (leaf 0xde19c27847)) (.fork (leaf 0x16e2bc538a3) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x1021842e859) (leaf 0x109e0c416)) (leaf 0x1e635c69893))) (.fork (.fork (.fork (leaf 0x820f41d82d) (leaf 0x124818)) (leaf 0x1f22e45b8b5)) (.fork (.fork (leaf 0x13224444809) (leaf 0x141852)) (leaf 0x3b8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(up h 121 [122, 105, 57] (by decide))⟩,⟨(bitC h 6 1 3 (by decide)),(inc h 43 4 (by decide))⟩⟩,⟨⟨(up h 35 [36, 33, 51] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(inc h 28 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 30] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 52 5 (by decide))⟩⟩,⟨⟨(up h 42 [44, 34, 58] (by decide)),(prev h 22 4 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(prev h 6 6 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 115 [116, 119, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 16, 40] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 18 4 (by decide))⟩,(up h 99 [100, 97, 103] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 2 2 (by decide))⟩,(low h 87 [88, 85, 83, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 32 5 (by decide))⟩,(up h 111 [109, 107, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 48, 80] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩,⟨(up h 83 [81, 87, 91] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 64] (by decide)),(prev h 25 5 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩,⟨⟨(up h 68 [72, 76, 4] (by decide)),(pinD h 40 0 (by decide))⟩,(low h 117 [118, 119, 113, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0880f) (leaf 0x1ea3946a8b5)) (.fork (leaf 0x16a2644a893) (leaf 0x1468dc))) (.fork (.fork (leaf 0x9e1342580b) (leaf 0xe95cb252)) (leaf 0x2023045f8b9))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0x1ea3cc728e3)) (leaf 0x1de2c45788f)) (.fork (.fork (leaf 0x1d61b435863) (leaf 0x11a62d26e)) (leaf 0x3e86f0dc1b63486509a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0x15a29416825)) (.fork (leaf 0x388590aa14c29051822) (leaf 0x1508f0))) (.fork (.fork (leaf 0xf21642a849) (leaf 0x103e003fe)) (leaf 0x1b635c6a8d3))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0x122814)) (leaf 0x17e2dc59897)) (.fork (.fork (leaf 0x1021e42c839) (leaf 0x1376674cc)) (leaf 0x1e23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x6704e)) (.fork (leaf 0x1422744d895) (leaf 0x160eba296))) (.fork (.fork (leaf 0x1a214427849) (leaf 0xf8dea25a)) (leaf 0x1b234464889))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0xc0d7a2f2)) (leaf 0x1622b448831)) (.fork (.fork (leaf 0xee1d439863) (leaf 0x129e4c276)) (leaf 0x1d639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x1ba3544e895)) (.fork (leaf 0x1d62bc568ab) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1ce1bc34867) (leaf 0x134838)) (leaf 0x1ee35c698c7))) (.fork (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0xdd5b324a)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (.fork (leaf 0x15a2744688b) (leaf 0x14267d284)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 23] (by decide)),(up h 122 [114, 106, 90] (by decide))⟩,⟨(up h 74 [73, 76, 90] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 5] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [95, 92, 128] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩,(up h 87 [88, 71, 119] (by decide))⟩,⟨⟨(up h 53 [54, 49, 117] (by decide)),(inc h 30 3 (by decide))⟩,(low h 109 [110, 111, 105, 101, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 113, 17] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 44 [42, 36, 60] (by decide)),(prev h 23 7 (by decide))⟩,(up h 105 [106, 107, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 91 [89, 95, 75] (by decide))⟩,⟨⟨(up h 60 [64, 44, 28] (by decide)),(prev h 38 5 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(filled h 38 (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 50 4 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 20 6 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(prev h 4 6 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨⟨(up h 57 [58, 59, 49] (by decide)),(inc h 34 6 (by decide))⟩,(up h 113 [115, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩,⟨(up h 85 [86, 87, 117] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 51 [52, 55, 115] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 12 7 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 78, 86] (by decide)),(inc h 41 6 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x1de3ac678af)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144e82286))) (.fork (.fork (leaf 0x8e11421803) (leaf 0xdfdb824c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x1da394568a5)) (.fork (leaf 0x1762b45582b) (leaf 0x2b7))) (.fork (.fork (leaf 0xce18c23827) (leaf 0x110e1a432)) (leaf 0x3d86c0d71a43184b056)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x610a212422843084)) (.fork (leaf 0x1422744a88d) (leaf 0x1626bd578))) (.fork (.fork (leaf 0xe615429843) (leaf 0xfb5ef3dc)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0xc357f2fc)) (leaf 0x16e2d459833)) (.fork (.fork (leaf 0xf61dc39853) (leaf 0x12ce52278)) (leaf 0x1da3a4728c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0x1fe3dc798d7)) (.fork (leaf 0x1aa2744c895) (leaf 0x1478de))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x12a8a4)) (leaf 0x1ca324628c3))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0xb2d5e2ba)) (leaf 0x1de2fc578a7)) (.fork (.fork (leaf 0x1d61bc3584b) (leaf 0x1388c0)) (leaf 0x1ba36c6a85d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x7e0ec1782b)) (.fork (leaf 0x16a2b4548a5) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc21742681d) (leaf 0x106605262)) (leaf 0x1e636c6a8d3))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0xd259d338)) (leaf 0x3d85f0b71642984b036)) (.fork (.fork (leaf 0xf61cc3583b) (leaf 0x1408d0)) (leaf 0x1da3ac6586b))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(up h 119 [117, 103, 87] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 42 4 (by decide))⟩⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 13 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(prev h 27 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(prev h 50 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 33, 57] (by decide)),(prev h 21 4 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(prev h 5 4 (by decide))⟩,(up h 89 [90, 91, 25] (by decide))⟩,⟨⟨(up h 57 [59, 61, 41] (by decide)),(inc h 35 5 (by decide))⟩,(up h 114 [116, 118, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(up h 123 [121, 127, 107] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 98 [97, 100, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 0 6 (by decide))⟩,(up h 87 [83, 95, 119] (by decide))⟩,⟨⟨(up h 53 [55, 37, 117] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 110 [109, 106, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 24 5 (by decide))⟩,(up h 105 [106, 109, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(prev h 9 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨⟨(up h 61 [57, 53, 29] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 117 [118, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9606c05803) (leaf 0x3e87b0f41e6388690b2)) (.fork (leaf 0x14224446889) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x101147) (leaf 0xe5dc4250)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x1ba36c668cb)) (leaf 0x3b0580ad1542904602c)) (.fork (.fork (leaf 0x1d8370680ce18823026) (leaf 0x13683c)) (leaf 0x1c23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xbe13c0f80f)) (.fork (leaf 0x1822844e899) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xea15422815) (leaf 0x130830)) (leaf 0x3b86f0cf1943184704e))) (.fork (.fork (.fork (leaf 0x820e41b829) (leaf 0xcad8e240)) (leaf 0x3d05e0b51642904a034)) (.fork (.fork (leaf 0xf21d439855) (leaf 0x13466127c)) (leaf 0x3d8770e81ce388630a6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0x5)) (.fork (leaf 0x1b22e44c889) (leaf 0x15b6af292))) (.fork (.fork (leaf 0x3383705e0a013c2300e) (leaf 0xf3de0258)) (leaf 0x1ce35c678c7))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0xbbd702de)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xde1ac3382f) (leaf 0x125643274)) (leaf 0x1ce394718c3)))) (.fork (.fork (.fork (.fork (leaf 0x102125) (leaf 0xee1cc33863)) (.fork (leaf 0x1111a7) (leaf 0x15587a))) (.fork (.fork (leaf 0xd619c31823) (leaf 0x1338b6)) (leaf 0x3d06e0d51a43104a054))) (.fork (.fork (.fork (leaf 0x820f41681d) (leaf 0xd9dac248)) (leaf 0x1f22e45a899)) (.fork (.fork (leaf 0x11e23445883) (leaf 0x13ee76282)) (leaf 0x1fa3b4758e5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 5 [1, 13, 37] (by decide)),(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩,⟨(up h 72 [70, 68, 80] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(bitC h 34 0 0 (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(cycle h [101, 102, 109, 110] (by decide))⟩,(low h 86 [85, 88, 82, 70, 118, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 55, 59, 35, 19] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [7, 15, 39, 47] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 42 [34, 58, 10] (by decide)),(pinD h 23 0 (by decide))⟩,(low h 103 [101, 99, 111, 119, 71, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 20] (by decide)),(inc h 7 5 (by decide))⟩,(low h 90 [89, 94, 82, 74, 122, 26] (by decide))⟩,⟨⟨(up h 58 [57, 60, 42] (by decide)),(inc h 37 6 (by decide))⟩,(low h 115 [116, 113, 119, 123, 99, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(forced h 1 0 (by decide))⟩,⟨(up h 76 [68, 92, 108] (by decide)),(inc h 48 7 (by decide))⟩⟩,⟨⟨(low h 39 [40, 35, 47, 55, 7, 103] (by decide)),(inc h 19 3 (by decide))⟩,(up h 99 [103, 107, 115] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(prev h 3 3 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 55 [53, 51, 23] (by decide)),(inc h 33 4 (by decide))⟩,(up h 113 [114, 115, 97] (by decide))⟩⟩⟩,⟨⟨⟨⟨(bitC h 17 0 0 (by decide)),(cycle h [49, 51, 57, 59] (by decide))⟩,⟨(bitC h 18 1 2 (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 17] (by decide)),(pinD h 26 1 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩⟩,⟨⟨⟨(up h 30 [32, 22, 14] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩,⟨⟨(up h 69 [70, 71, 65] (by decide)),(inc h 40 6 (by decide))⟩,(up h 118 [117, 114, 126] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x2023c4778b1)) (.fork (leaf 0x31c3385709e12023c4300e) (leaf 0x144858))) (.fork (.fork (leaf 0xaa13424845) (leaf 0xe2dbe24e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x17a2ec5a8b3)) (leaf 0x1d62bc5582b)) (.fork (.fork (leaf 0x1ce1dc33827) (leaf 0x113e2026a)) (leaf 0x1b235c6a899)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x18620c21803)) (.fork (leaf 0x1ba2f44e88d) (leaf 0x165ec4586))) (.fork (.fork (leaf 0xba1642a815) (leaf 0xfe5f525e)) (leaf 0x1d636c6588b))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xc758723e)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0x1e61cc29833) (leaf 0x130e5a27a)) (leaf 0x3d0760e81ca38862064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0x112a23)) (.fork (leaf 0x13225c4a889) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xa213c2380f) (leaf 0x12b8a6)) (leaf 0x388390660c818a30842044))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0xb6d66234)) (leaf 0x3b85f0b015e2984702e)) (.fork (.fork (leaf 0x1da1b43584d) (leaf 0x12163b272)) (leaf 0x1be36c6b8cf)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x20230440841)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x153876))) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x10960b414)) (leaf 0x1b635c69853))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd5da4346)) (leaf 0x1722dc5a8a9)) (.fork (.fork (leaf 0x18624c41803) (leaf 0x13be70280)) (leaf 0x3e8760eb1c43285506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(up h 120 [119, 128, 88] (by decide))⟩,⟨(low h 71 [72, 67, 79, 87, 103, 7] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [89, 90, 93, 94] (by decide))⟩,(up h 85 [87, 117, 21] (by decide))⟩,⟨⟨(up h 51 [59, 19, 115] (by decide)),(inc h 28 4 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [1, 33, 65, 97] (by decide))⟩,⟨(up h 78 [70, 94, 110] (by decide)),(prev h 51 7 (by decide))⟩⟩,⟨⟨(up h 42 [44, 46, 10] (by decide)),(inc h 22 3 (by decide))⟩,(up h 101 [109, 117, 69] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(inc h 6 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 57 [41, 25, 121] (by decide)),(inc h 36 6 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(conC h 8 (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 39 [40, 35, 7] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 98 [97, 100, 102, 114, 66, 34] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(inc h 1 7 (by decide))⟩,(low h 87 [88, 83, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 54 [53, 38, 118] (by decide)),(inc h 32 3 (by decide))⟩,(up h 111 [109, 107, 103] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(prev h 25 4 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(prev h 10 6 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨⟨(up h 65 [73, 97, 1] (by decide)),(inc h 39 7 (by decide))⟩,(low h 117 [118, 113, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1340e80d) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x16626c49883) (leaf 0x14d693524))) (.fork (.fork (leaf 0x9e13425843) (leaf 0x129822)) (leaf 0x37c3f8600bf16c2b84f03e))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1d239c728e3)) (leaf 0x1de2fc588af)) (.fork (.fork (leaf 0x1d21a433829) (leaf 0x13783e)) (leaf 0x3786e0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0x7e0ec0f81b)) (.fork (leaf 0x15629c51883) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0x1035ff3fc)) (leaf 0x1e234467891))) (.fork (.fork (.fork (leaf 0xf60f41d82b) (leaf 0xced96242)) (leaf 0x1722dc53897)) (.fork (.fork (leaf 0x1ee1dc33837) (leaf 0x136e664ca)) (leaf 0x1e23a4728c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x5b036)) (.fork (leaf 0x1b62ec4d893) (leaf 0x15eeb656a))) (.fork (.fork (leaf 0xa213c26811) (leaf 0xf7de825a)) (leaf 0x1b232462889))) (.fork (.fork (.fork (leaf 0xe20c417811) (leaf 0xbfd782ee)) (leaf 0x1622b454831)) (.fork (.fork (leaf 0x3c03886e0d81a028030) (leaf 0x128e4a276)) (leaf 0x1e63ac738e3)))) (.fork (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x1de33c5788f)) (.fork (leaf 0x1762bc568ab) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0xd219c31827) (leaf 0x10e615266)) (leaf 0x1ee37c6c8d7))) (.fork (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0xdcdb224a)) (leaf 0x17e2ec4d83b)) (.fork (.fork (leaf 0x15a2444688b) (leaf 0x141e7c284)) (leaf 0x1e23bc758e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 38, 70] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [77, 65, 89] (by decide)),(prev h 44 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 33] (by decide)),(pinD h 16 0 (by decide))⟩,(low h 95 [96, 91, 87, 79, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(cycle h [113, 114, 115, 116] (by decide))⟩,(up h 87 [88, 95, 119] (by decide))⟩,⟨⟨(up h 52 [51, 20, 116] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 109 [110, 111, 105, 101, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(cycle h [13, 15, 29, 31] (by decide))⟩,⟨(up h 81 [83, 85, 65] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(prev h 23 6 (by decide))⟩,(up h 104 [103, 120, 72] (by decide))⟩⟩,⟨⟨⟨(up h 29 [30, 21, 61] (by decide)),(inc h 8 6 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩,⟨⟨(up h 59 [51, 27, 123] (by decide)),(prev h 38 4 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 77 [73, 93, 109] (by decide)),(prev h 49 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(inc h 20 4 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 8, 56] (by decide)),(prev h 4 4 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(inc h 34 4 (by decide))⟩,(up h 113 [115, 117, 121] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(cycle h [71, 87, 103, 119] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 26 7 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨⟨(up h 70 [69, 72, 86] (by decide)),(inc h 41 5 (by decide))⟩,(up h 119 [120, 117, 115] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0x3dc3f8780ef1cc3385706e)) (.fork (leaf 0x19e2444788b) (leaf 0x145e84286))) (.fork (.fork (leaf 0xc614c21803) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1da3ac568ab)) (.fork (leaf 0x1762bc5588b) (leaf 0x2bf))) (.fork (.fork (leaf 0x1ce1dc37867) (leaf 0x111e1c436)) (leaf 0x3d86f0d81ae34863096)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x7f0fc1f03c0700c0)) (.fork (leaf 0x1ba2844e81d) (leaf 0x164ec2582))) (.fork (.fork (leaf 0x1aa1742a853) (leaf 0xfcdf225c)) (leaf 0x1b633c6588b))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x11f80e)) (leaf 0x1762d459833)) (.fork (.fork (leaf 0x1e61ec39863) (leaf 0x13d8ca)) (leaf 0x3d0760e51c431052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x1ae2644b893) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xee5d5254)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0xb4d62234)) (leaf 0x17e2bc4782f)) (.fork (.fork (leaf 0x1d61ac2582b) (leaf 0x11f637270)) (leaf 0x1fa3746a89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1622bc1882f)) (.fork (leaf 0x1ca2b452825) (leaf 0x152874))) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x132834)) (leaf 0x1e635469893))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd45a1246)) (leaf 0x3d85f0b816e2c853036)) (.fork (.fork (leaf 0x12622c41803) (leaf 0x13ae6e280)) (leaf 0x1d638c658ab))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(low h 119 [120, 115, 127, 103, 87, 55] (by decide))⟩,⟨(up h 71 [72, 69, 103] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [85, 86, 117, 118] (by decide))⟩,⟨(up h 85 [87, 93, 69] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 51 [55, 59, 115] (by decide)),(prev h 27 7 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩,⟨(up h 78 [80, 110, 14] (by decide)),(prev h 51 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 106] (by decide)),(inc h 21 7 (by decide))⟩,(up h 101 [103, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(pinD h 6 0 (by decide))⟩,(up h 89 [90, 93, 25] (by decide))⟩,⟨⟨(up h 57 [61, 49, 121] (by decide)),(pinD h 36 1 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 75 [76, 73, 107] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 17 6 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(inc h 1 3 (by decide))⟩,(up h 87 [95, 71, 23] (by decide))⟩,⟨⟨(up h 53 [37, 21, 117] (by decide)),(inc h 31 6 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩,⟨(up h 82 [86, 114, 18] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 25 0 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 10 3 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨⟨(up h 65 [69, 73, 1] (by decide)),(inc h 39 5 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1ea3cc728b5)) (.fork (leaf 0x1a228448889) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xa212422809) (leaf 0xe6dc638a)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0x1b235c6a8d3)) (leaf 0x1622bc558a7)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x11762744c)) (leaf 0x3e86f0db1a43284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f817) (leaf 0x7e0dc0f817)) (.fork (leaf 0x1c22844e891) (leaf 0x14f86e))) (.fork (.fork (leaf 0x3503a0580aa14822014) (leaf 0x1025fd3f8)) (leaf 0x3b86f0d019e3286304e))) (.fork (.fork (.fork (leaf 0x1720e41b829) (leaf 0x121892)) (leaf 0x2f05c0b51642904a034)) (.fork (.fork (leaf 0xf21dc39837) (leaf 0x13f84e)) (leaf 0x1d239c728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x4f01e)) (.fork (leaf 0x1b62744d88b) (leaf 0x15deb4566))) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0xf5de4258)) (leaf 0x19231c62889))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xbdd742e6)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0xde19c2782f) (leaf 0x126e46274)) (leaf 0x1d6394718a3)))) (.fork (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x2023f44087d)) (.fork (leaf 0x1d22a452889) (leaf 0x185703604))) (.fork (.fork (leaf 0x1c61cc33863) (leaf 0x10d613266)) (leaf 0x3d06e0d81aa34862054))) (.fork (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xdbdb024a)) (leaf 0x17e2ec598ab)) (.fork (.fork (leaf 0x19623c45883) (leaf 0x1428d4)) (leaf 0x1da3ac668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 122 [121, 114, 90] (by decide))⟩,⟨(up h 72 [68, 80, 104] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩,(up h 87 [88, 85, 83] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 29 4 (by decide))⟩,(low h 109 [111, 105, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 47] (by decide)),(cycle h [11, 15, 27, 31] (by decide))⟩,⟨(up h 80 [78, 72, 112] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(low h 42 [41, 44, 34, 58, 10, 106] (by decide)),(prev h 23 4 (by decide))⟩,(low h 103 [104, 101, 99, 111, 119, 39] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 20, 92] (by decide)),(pinD h 8 1 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 57, 27] (by decide)),(pinD h 38 0 (by decide))⟩,(up h 116 [115, 114, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(filled h 14 (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(prev h 49 5 (by decide))⟩⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [99, 98, 68] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(prev h 3 7 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 55 [51, 39, 23] (by decide)),(inc h 33 7 (by decide))⟩,(up h 113 [114, 117, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩,⟨(up h 84 [82, 68, 116] (by decide)),(prev h 60 7 (by decide))⟩⟩,⟨⟨(up h 49 [51, 57, 113] (by decide)),(inc h 26 5 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩⟩,⟨⟨⟨(up h 31 [32, 29, 15] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩,⟨⟨(up h 69 [71, 65, 101] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x3e87a0f31c434859072)) (.fork (leaf 0x12223c46889) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xce13c23843) (leaf 0xe3dc037e)) (leaf 0x17a2d45683d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x1ba354668c5)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x3983b0680ce18823026) (leaf 0x114e2226a)) (leaf 0x1b235c64859)))) (.fork (.fork (.fork (.fork (leaf 0xba0f41081d) (leaf 0x19222424809)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x168eca592))) (.fork (.fork (leaf 0x1aa1d42c855) (leaf 0xff5f73ec)) (leaf 0x1de3446788f))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x120810)) (leaf 0x1e62dc59893)) (.fork (.fork (leaf 0x3c83d0760e81cc29032) (leaf 0x13365f27c)) (leaf 0x1d239c63867))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0x2023fc7b8bf)) (.fork (leaf 0x1722644a889) (leaf 0x1498e2))) (.fork (.fork (leaf 0x19e17c2784b) (leaf 0xf1ddc256)) (leaf 0x1ae33c648c7))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0xb8d6a236)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x12363f272)) (leaf 0x1be35c6785f)))) (.fork (.fork (.fork (.fork (leaf 0x4e09411803) (leaf 0xda1ac2684b)) (.fork (leaf 0x1ce2dc538a3) (leaf 0x154878))) (.fork (.fork (leaf 0x1021842e821) (leaf 0x10a60d418)) (leaf 0x1e636c698c3))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd7da8248)) (leaf 0x1722dc54839)) (.fork (.fork (leaf 0x19224444809) (leaf 0x13d673282)) (leaf 0x3e8770ec1d63886506a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩,⟨(up h 72 [71, 70, 68] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(prev h 14 6 (by decide))⟩,(up h 94 [90, 86, 30] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(inc h 28 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 30, 46] (by decide)),(cycle h [4, 36, 68, 100] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(prev h 52 6 (by decide))⟩⟩,⟨⟨(up h 42 [44, 58, 106] (by decide)),(prev h 22 5 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨⟨(low h 57 [58, 59, 61, 41, 25, 121] (by decide)),(inc h 37 4 (by decide))⟩,(up h 115 [116, 99, 51] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(up h 127 [128, 123, 95] (by decide))⟩,⟨(up h 76 [74, 68, 92] (by decide)),(pinD h 48 1 (by decide))⟩⟩,⟨⟨(up h 39 [37, 47, 103] (by decide)),(inc h 18 6 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 2 4 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 32 7 (by decide))⟩,(up h 111 [107, 103, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 19, 1] (by decide)),(cycle h [37, 38, 53, 54] (by decide))⟩,⟨(up h 83 [81, 91, 115] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 64, 16] (by decide)),(prev h 25 6 (by decide))⟩,(up h 105 [109, 97, 121] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨⟨(up h 68 [72, 100, 4] (by decide)),(inc h 40 3 (by decide))⟩,(low h 117 [118, 119, 113, 125, 101, 53] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0x1ea3545a875)) (.fork (leaf 0x16a2744a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xd61342580b) (leaf 0xea5cd252)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xb0d5a2b2)) (leaf 0x1de2c45782f)) (.fork (.fork (leaf 0x1d61ec3686b) (leaf 0x11b62f26e)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xde19c17827)) (.fork (leaf 0x1ca2a4528a3) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0xf21642a819) (leaf 0x1318b2)) (leaf 0x1e635c6a8d3))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xd0d9a244)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0xfa1ec3986b) (leaf 0x137e684ce)) (leaf 0x1f23a472869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0x6d05a)) (.fork (leaf 0x13a26c4a88d) (leaf 0x1616bb574))) (.fork (.fork (leaf 0x1a214426849) (leaf 0x12e82c)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x11e80c)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xf61d439833) (leaf 0x13c848)) (leaf 0x1e639c718a3)))) (.fork (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1ee35c5b897)) (.fork (leaf 0x1762b4558a3) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0xd219c23827) (leaf 0x10fe18268)) (leaf 0x1ee37c6b8c7))) (.fork (.fork (.fork (leaf 0xfe0fc1781f) (leaf 0x12681c)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (.fork (leaf 0x19a2b44688b) (leaf 0x142e7e284)) (leaf 0x1de3ac738cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(up h 122 [106, 90, 58] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 5] (by decide)),(inc h 16 5 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 0 2 (by decide))⟩,(up h 87 [88, 119, 23] (by decide))⟩,⟨⟨(up h 53 [54, 61, 117] (by decide)),(inc h 30 5 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(cycle h [19, 23, 51, 55] (by decide))⟩,⟨(up h 82 [81, 84, 114] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(up h 61 [62, 57, 53] (by decide)),(prev h 38 6 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(filled h 44 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 50 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 104] (by decide)),(pinD h 21 0 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 57 [58, 61, 25] (by decide)),(pinD h 35 0 (by decide))⟩,(up h 113 [115, 121, 81] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(cycle h [75, 91, 107, 123] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 35, 19] (by decide)),(inc h 27 3 (by decide))⟩,(up h 107 [111, 99, 123] (by decide))⟩⟩,⟨⟨⟨(up h 31 [23, 15, 63] (by decide)),(pinD h 13 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨⟨(up h 70 [69, 86, 102] (by decide)),(inc h 41 7 (by decide))⟩,(up h 119 [117, 115, 103] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3b5606280c71c2d3b4e41f883107413b4635e86c11c293b3e43b81a31182067a766ce470b8a01cc1db81989d971aac43d4e0390fa1b9c70186ea9d930eac2d34ec785120a1c7094e7790fe1aec73b4ec585ae21fc761c6bb0e693b0613882771c2d3afe70e82a90526019a75ecd011a2139a67348b5e9d7739a45ae4eb99cd22d6a75bce6916b13ad67348b569c9339245374eb39c9229b2758ce4914d53abe7248a689d5b39245334e399c722982755ce3914bd3aa671c8a5c9d4f38e452d4ea59c72296271bce3714853a8e71b8a409d4338dc51f4e9f9c6e28f274ece3714753a6e72c8a329d3339144f24e979c8a278a74ace4513c13a4e72289de9d2339444e14e4b9c9626ca747ce4b1361393672689a49c8339344d14e55932a395472089869d1b39544c14e8b90da19aa744c8690cad3a1e43684189d0b21b420b4e8390d60892740c86701c939fe3a3887e9cfb19544404e7b90fe1cc449587349cf321fc3698e778eae1cba73ac8730abe23dc2ae4e7389ae1572738c561098e14a2737c8810c9e1eb43c94e6d9c3a110c36484389cd702ec4374e6996a638845aa4e6782b621ca732c8010ffe21cc731c04710f5398603580669cbf1e043c18e149cbb21c429488f30a4d36b64dd89bd1c7b113443a4e37946e387c51c4e3994aa295c723ce4709c603f443b4e4781f621ca721ca451176291a71fca7114e638ee091812f10e213f44394e4994c6389c5324e4f88e6025c43c4e5b944a288c45c89fe9cb339645098a209cb3396472d8e4513ce394c4ec8e4f1392392c4dc8e491c7638fc7218e471c7238dc6878d0d129138de71b89569c7338e44b24e479c8e25ba721ce4312f938fe71f898c9c7738ec4ce4e499c9226aa72dce451ca639447258e4d13f627f44f489eb13ca27544eb89cb138a26cc4d28e5b1c8238f44c28987130225d46d689729cb726544c780b110dd39667228e531ca2283c50889ff1cae27dc4f289d7138626ec45689bc9caf27fc4f488b513d5395672a89711c3625ca72ace3d12e939164ed8e2513b9394e7288e4f138d39467288e531c8a390471e8997133226444c28987130225d46d589729ca739344d34e519c9626d2727ce4f1c9a39244d44e4f9c9626da726c99f1c462682725c9ad1c3a26ba724ce3b1c8a266a71dce3f1c76262a71fce431c7e25ea721ce471c8625b2723ce471c92343468589469c9338dc4aa4e479c72258a722ce3b1c82262271dce3f1c7625e271fce431c7e25aa721ce431c8a342c68489449c8b38dc4a94e439c722582720ce3b1c7a25da71dce3f1c7625a271fce3f1c82342468389429c8338dc4a84e3f9c72257a71ece3b12ce38f471f8d051a0624fa71fce37129938f671c895a9c7738ec71e8d071a0a250271ece37129d38ee4ae8e3990d6256271bc867129538d600488f1001538ce00488ef001538c600488ed001538be00488eb001538b600488e5001538ae00488d7001538a6002889f000d389e002889d000d3896002889b000d388e0028899000d388600088970005387e00088950005387600088930005386e00088910005386643688691115385e435886711113856434886d110d384e433886b11093846431800a9c1f21840054e0d90be002a705c8170015382633e80069c0f19ec0034e058cf2001a701c677000d380633a80069bff19cc0034dfd8ce2001a6fdc66f000d37e632180029bef19040014df58c7a002a6f9c63b001537c627980069bdf13c40034ded89de001a6f5c4ed000d37a627580069bcf13a40034de58972000a6f1c4b70005378623380069bbf11940034ddd88c6001a6edc461000d376622f80069baf11740034dd588b6001a6e9c459000d374622b80069b9f10dc0014dcd886a000a6e5c4330005372621880069b8f10bc0034dc5885a001a6e1c42b000d370621480069b7f109c0034dbd884a001a6ddc423000d36e621080069b6f107c0034db587e2000a6d9c3ef000536c61f680029b5f0fac0014dad87d2000a6d5c3e7000536a600383e50009369e00383e30009369600383e10009368e00383df0009368600383dd0009367e00383db0009367600183d90001366e00183d70001366600183d50001365e00183d30001365600183d10001364e00183cf000136461dd80089b1f0ee40044d8d86ea00226c5c2df0011362616e80089b0f0b6c0044d8585b200226c1c2330009360611880049aff08bc0024d7d845a00126bdc22b000935e611480049aef083c0004d75841a00026b9c20b000135c610480009adf081c0004d6d840a00226b5c203001135a608780049acf04340024d65821600126b1c1090009358608380049abf04140024d5d820600126adc1010009356607f80049aaf037c0004d55810a00126a9c0830009354604080049a9f01fc0024d4d80fa00126a5c07b0009352603c80049a8f01dc0024d4580ca00026a1c0630001350603080009a7f01740024d3d80b6001269dc059000934e602b80049a6f01540024d3580a60012699c051000934c602780049a5f01340024d2d804e0002695c025000134a60028023000d349e0028021000d3496002801f000d348e002801d000d3486002801b000d347e0028019000d347600080170005346e00080150005346600080130005345e000801100053456000800f0005344e000800d0005) (ReplayFast.packedGroup 6 0x35fc12450478ae2060470c90459c52385a821cb3920462cda820cb0916162bec57e8aef11aa2b9a81fcbc50d662f1a81ec5c710ed40ee3a387410472091a81cc60d0bf940de07c8322a06b093c450824aa0671fac7fa503182c621ca817d0230c5a21cc437836f008e399a816c0f701ea21dc3168872a0571c54388888ea0531afc3618ee59dca220a813c36b022e0d42812c5010a123852811d02310de08043198872a04721e40fd886ea04321e40ef8f769cab21e40ef81cf1d37064c0c88e129f4721cc2708fa29caf0af438c887c9c8b09ac43d4e538a32146c70a4e519c360fca72cc5150a1a385274bc8750b5e24242d54e8390f60c8c18d8d7d0cd23a0a74cc4c50b4d38de36486c51c2938e63f487711fb539265e2827d178d390e43f873312621cba80ed01d1c86392471c8ea314a638dc74c8e971cb239447298e45146628d472b8e9b13d6289423d89bc9d37270c4eb8e9b13d2288c4e580a910dd3a6e4f289d313c627e45058a1314393a5e74b89f31d36396c5034e999d36396c74c8a0b143e396451a4e439c7e29f280eca91151e407453f8e43150140767518a4f1d563acc726ce3f14f53a8e7518e4d1c96287c80e8e99141939365188e4b1426286a725d01d1412281c72b901f9d2a27ba80ece951d2e27d274ace95203a407c7258e4d2036395280fcdad138140767ff89d0a03721bc4c78f9d132140665a28e2b168d405e5bf8e291701405643f8b8d0d322e3a809c87f188e1d6c6225011a022220465287f5194d40464388ca506ba329a807c88119a23f346674e9199e238cc679500d99f238d467d4e999d2e27e474c8fff1ca6275274bce97201a36b4748500d9ffe274a71fca711c7e21e428e8a72a017402c5b9822316e1402e43d8b710cd22dca804c19910ed3c5e43f8f171c2a1a24397500790ea20bc802c4cd0b4d400e077816902c54006439816d00763bc27ffc9cb1e1e27327feca23144a12c42558e189ff72efc5e98bd5178a2f1c5dc88e1175d3fe61fd849a9ab321cc0ad8d5902bd3fde70c8e251c2d3f2e44186c71f9537ee200852a9c0322047008dfb0f193fd63ee892d0fad3fce2d688749fe313342d64fef8fd61f6a7f6cc89065a322a7f5c8730ab23f8c6e48e189fd322043c989210f293f9e372887c9fcb169443a4fe390e63e8c6f385589fc30a1413f8e169fbf2bec57e85eb10e93f760d188769fb71f5c48987de9fb30e7c4414fd790f63b0470b803d1e293f5644188490eee20727e9c76d0ede38527e8c52510e138ee71d850710f13f3e365887e9f9b20f443a4fcb905a1d944124fc98cce1c327e3ced51c2e00c40534fc581ee06627e1c68b0d2238527cecf9d009221ca7e0c08f0122384a7dfc2f305e2384a7dec87b04d609bc453886e9f7738a46c88d8f04693ee643e86eb12421bb27dbcec104913ed6373887c9f671e3c4404fb18e6a21fa7d7c60d10e93eb625684af111d3eae3d787ab0f521eb470c84a70952223a7d4cc890f62322a7d3cec11e253e963ea877111013e8e2aa88729d1321f470186e71cfa3a227d0c87903ee044c77a4f9f8eaa1d744474f9d8096105443d4f9b90fe1b8423b872e9f332bec0da8afc9f2f12cc25a888e9eab21cc43d8f5506d63d1c132815b1af6356470b4f178dc23c5a7cac87909fe16842fe4f93909a3c0c43b4f918d0238527c7c87f0dbe1a043984f8d90fe11ac37087309f17184c2fe4f898e4a1c7c70c4f87917a05827c2c77b0ef238527c1c26910f53e065568ac29eff02fc4374f7d85a622327bdc6ef10f93de638688ff0e153dde0e788789eeb21cc79688bf1de13dce43781f701813dc626184ba9edf32e47178cba9edb21bc0fa80c09ed721e40f98f329ed319fc39b4f67818221ba7b2c86f115e02ea787cf0f10dd3d8e5f48bfe9ec331447168c529ebf201c3f04f5399b63d4a7aec86f03ee02ea7adc8e307413d662e888769eaf21e423886009eab21ec1b582689e7f3cfc6724f539e7e338a7a8c7ab0f52223a7a7c877032a21d42eb85d09e9b21ec1b5826a9e97162425d4f4990fe11c439a4f4790e60dac7784f458ac6159c4474f438d5e23dc3564f418e42223a79fccdf1c62338279ec5a30b42385279dceed10393cbe36d8f2e9e73167c2ce8e149e6f14143ee4f3588d6126a799c87903123c72798c4fb0fc13cbe36c8e149e5b05944394ddd9bba37ac70c4f2b8aaa24342ab4ddf9bbe3862794c8710a4624342904f279082211c4474f258cc21a9a791cafb03562bf2790c0f906ce059a78fc1d110f13b7e76f887c9e3b073443c4f1b8dc2167c23584389e3321fc36987570e713c5e36f8e149e2b21ec78988db04d13c4e136887a9e2338c41de4f0f80ea115443b4f0d90f207dc0eb4f0b83ae21e2783c8710c2614147834f09873a220a783c871080e1fbc2914f05847608dc7094f0390e603e41b38e669db708fc76d4dff8e0637fc3844f0181f20c6a77fc8830b223bf6418881e9df715d42bc8edc9df3387c260850109753bde33287029deb075c46981d09de71c2c49287089de3057c4394eef8c2e18744474eed8efa1dfc70a4eeb90f20f1c0c8813503993ba643d86930ffe1a9a773c2e31dcb0ed41cc4ee38ea61d644474edd8e263b72770c7430e7a223a76fce030dd63b7638b8e189db708f47094ed990ee0ed476bc0730331)) (q (ReplayFast.packedGroup 6 0x403e409841a9d23215c273501190b619b274ac3c901cd3a8e7518e949fff3a8c50b8fff202228aa756cea31d5a3a4450c4f6f9ede403a8acd159201d45767b7915ca32b45648ae5193990e325a8c8cc85192d463e6438c94a31b321464a518b98ce31da8c4cc6718e9461e61a8e40a30b30546145183982630a28c0cc15184d45fe6098c26a2fb2fa4600517b97d62ffa8bccbc117ad45de5e18bd6a2eb2f045ec517397862f628b8ce9f175539a65918e68a2df2c94734516d95f22c328b5caf7161945a657c8b0ea2cf2b2c5705165959a2b8a80ed01d1575458e80e8ab89d2b285c7564ea39d463a544f84ea393da281275ecce91d793a866738ebc9d5733a46764eb399ce33b28b0d161154539368b08aa0a03b458480e8aa49d5f3abc5445161a2c239347598eab1d423a8c52851619d5e2a328afceaf15153af66758ebc9e7f337479f500f999a403a8aecccb201d41866649060a2b7331c8304f6f99463dba8accca11edd406e64f901aa027327480d4e8d99363a32720cc431c813a3e6208e8e9ec330fc7b0901318953d867b08c56a2af30148aacbf122a72f7c8a8cbc920872ecc805d01517393a7e5b78e9e9d4f2db47534ea996d63aa280bcb671d61405675a9015202e2d948058b74a02f405c5c15015a02a2e42734cb351cd13aee5998eba9d732cc475c5019965a3ada75ad14f1d6a406459590431675406680c8b48a29f2c548a6caff22972ba48a4cad3228f2b048a2caab1d3b2a5c752ce3f15053ab65148ffe9c7f404471f8ead1d4a29245138e9c9c7f38fc53a5011942a3a464f68a009d272604749500d92fe3a4a75ecebd201a3a4467b500da01a33fa75ecebd20223a4467a5011a01a33f27b7cf6f196e40446564f6f9ede330280dd01b196a4044655501b9ede32fa746ce8d196640446544e8d9ede32f2720ce412026313a720cf6118b53a3e747901318993a3e7b08c589b5b36b48098c489b5b3d8462a4e9f9d3e36b48058b7c9b5b405c5c54e9fa02a2e62753cea71d3e402c5bd4e9fa02e2e22753d015172d3aa67548ea720162de2753d017170d3aa680a8b949d633ac4754900b16ed3aa680b8b849d6340545c94e699cd23ac48218b429d6340645a84ebb9d763ac48218b409d6340645a74eb99d723ac48218b3e9d6340645a64eb79d6e3ac48218b3c9d6340645a54eaf9d5e3ac47508a4d1d513abe71f8a789fff3ffc7578ea71d3e292a7ffce3f14ed3a4e7498fff1b5a3a3c7208e8d2035450e2688874a2831dd42628591217d44fe43782d70ebe21ea89ece1f025203cc070513b9c421a243318644a27321e40909020a26f387421e8438a26b20bc44051339fea1f741b8887a9bf721c42b28dfaa2633874044807300cd3eae43887eb099e14a27b8ce1f1ee13eb63d487ab1f5a3eaa897ce1f024e03d40704f1b9c3a3c6a7a7c1891e9d39c67388870a25b21dc1878313033144ae81186369dcf3b9c441512988ee162c736512790f23ddc46381d2a24b21d42d788fd0b59448e44183a311a60e727b2cf651efd3d0e7a1887aa2433894043511f8ab221ca88ec3a11105446e1cc8882a2330e8c44151178b9e21da88ac5cb10ed444e2d58874a22316a443a510f8b5e21d2886c5cd10ed442e2e48876a21338ac31f51078ab621ca882c55d10e5440e2958870a2030ab443e50ff9c42191287ec791110143ee7188858a1f31a9c43d4e339c660f2a87bc60110f143d62fe8878a1e71ba443e50f19c420842877c6eb10f943b6357887aa1d71ab443d50e98d5221ea873c73910fd4396398887ea1c71ccc43f50e19c3e038286fc2af10f94376159887ca1b738b417050d9856221f286bce2709e9435670e8066a1a7386c01450d182c221ca867c73710fd433671482349c5f38bc1bb50cb82ba21ca864c15710e1431e711805ea18b054c43850c382b221c2860ce4710da139285fce1f097542f60ce8876a177067c43b50b9833621da85bc1a110ed42d6397887ea167099c43d50b18f262202857c795110142b62938870a157148443850a98a5221c2853c52310e142963cb8880a14738cc42e50a184de21ea84fc26510f5427641188829c6b38d4432509b903a220a84cc60310f1425e2d38874a12b1e344405093904a220a848c8211105423e40f8882a11b02e4437508b816e21ba844c39b1105421e0e98878a10b075443c4ef59dea21e2841ce1d087142063028878a0ff17fc43c507d8bf621e283dce350799407e194832f1119392e70f8593031212ec26d88769d433a847258a2d1cb628bc4378a13142e280c80f89e91c9e27aa725ca131c9541e60fa81d89f13305c7c48c18a0ef21e42fe89110c0141d60aa8870a0e721fc3a284711cf541c612082431c2541be307844b093d41b6439812901e6399a835c87f0e5e249c7d8506990e603b40b48f2c9e432a9c2b48aa89a6b34fc69a8f20a0cf02f44374e7390e6158473950658e4e1ca4447506390021f7449487d4a037406c4c94e4b9c96286a807d00f19a941868078cd29b5b36b44df4fff9ffe273a82fc7f70fb941760198d3f0491416e43a844920b321d42ec85aaa0af32bc1b88cb0a0ab0db41af888ca0a72f1413c8bc6a0a32bec2ee8afca09f305c38c8c18a09b408c3ad80b8a09701cc4374f8f90fe1d247c787310d0e38526fbc87f0e6237dc7da5049848e) (ReplayFast.packedGroup 6 0x1d948e890aea5df21e409692ed83e64212975cc9119263ea463c8c7ca5d321c41fd92e78c36429a972cc89256a322a971c87903ea023484352e1a58a488c7528f811d3a3c8454a52df8e8a11bc87252dd8ed6424a96dc87903be048478552d984e609d444652d78eae1cea96acec1043a4282969c87303e64b4607c9030a59f16142c68877031607cc78552cd90f6414c5e952cba0a62f3a964cf3f22b63d4c96052c7a216245481e501d8b0e21d295fc7e90fbd40363258fb2a2c7488c8b1900d15263a4c95f901ca01b393480e4e93a4d229fa949cc5d23c2317a911ca451102450c5235057a0ae21ec658922325254b169628e9308124032962c871201a00e474952c398764a1461c52c199de3af295fceaf22c14af609092bb86ca0d4295ccf2115014ade0f29247212d4ad63e187c11c314ace1b983670fb14ac6096812f0fad3d3e43c808d1e9d4abe4258777104d4ab61b983670fbd392e70a84c51cb221d470a8fd31c954aae44084cb255319247d952a79c2a3e1426f8ef8a54b027c04d9100a537010c94d52a38ed6209a950d0f1250e088443d929f900e43e294ec8711c2a4094260922ca53700ac86952999c7a112c86c4e7d90fa39f494bc44b1f693dee47d8f7aa3b34a4447c91d8a52b0d9c1a85293900e21ca8ecc8750bae4762948c8750bae132c7f9528f8cce1e9a946c8710fe61334794528b90e60114439836f01f204ac733528990f2188c30d8f1f022621c26f5d0971bd6444a943c21f21e14a16166875110f94a0e01790d29e573cac439528183ee21ba73ac8730ac2135473a527f84f6385a919c87903e648ca93ec5611c3137563818e070e1a375470c527b82ee492a93ccaa702f22aa293bcafb0bbe2bf293acf21152a455a939c8750bb2112472d4fff90ea185c2ea91249cb721d4888890522253a8e7518e5b1ffd491e0ef924710e949c65e7926f97462ee2936caa70aee2aa2935cc890f86322a934caa702e22aa2912d22510f5499e18f88db0645499643884c70aee42a2931cc6d18f949867598ea0a4bf2a9c2b88aa8a4bb2b4456c5249a04a492292dcafb0bc22bf26e8cdd51ba243ba6eccde11bb243ba6edcf7b1bb63ed292cc37310e5495e0c281871c25448603891209d9721ec87489231d9549562608e14a4a72fbc5fb5251954e15ac554524f8076432a926c70d1baa1c0a925c1e303ba2232924c4bd217d48f62ea923ca3eb21dc2eb91f4a48f1334438524588863852921ced50185490685f8e14a47f21bc0fb908aa47b176c447523b981e308a91cc6f921dd3fae6d18d9f1b7a3faa91bcb6123fa2d8a91ac87903ee48ce0968f1c9c0f21ec32f870d1c0e43b2907d20f1dba1c22918c1f51e6548be32f90eca41f23fc228920ea45b429c6e090a8a45740943eb5215a42a21ea914cc71244f320464852258cce1ffc8764e579cae385a911ccaf06e632c2910d19520263cfc8ad8eb31ea63a827a7c87903be3e82903c18910ee481c47f8f4ea43f1984324876d21fd48762ec8e18a43707d4437521995b22bba90bc57b21554856909892310f610444038ecaa42721ec208880721d148462219082a41f3b7470c865f0e19483621f90829bdb3ecc6f690a4a41721e478e88c5210d48261fc8e50a40f21dc26a85d7222d3d3e0c48f4f10ed481643e865310763ed2901c44b0c36126a810c4fb0a2e4084438520190f207740f68ef49e9f13547a74dc38c2647ba6e3cdc71b8612728ffd0971bb23fca8fece7d043221f28fdc73f0e963d4289dc64d227547e61aa8035048d47de70a91e91ca147d626c9116a3e7200c71a51f18c1a47be27b8606a3db21c482491bb219147ae1fe8e50a3d3143c2858e14a3cf047470951e58c8e196c87f4dfda1f243a46fe8feaa3c7140c27f8e14a3c31e141778882a3bf144440387d4a3bb13fc7b851db89963862702d0af1c0a3eca8ecc4cb2221475e3b387691c29475632490fea3a718342828606a3a31eb48e7c7af1c314736096811710e238ec7c551cb85d20b8c44091c9905e423a8e3d02303e643da7c3c8731f0e3bc28e2c5050fd61f828e1c21521e147060c7818d1c2546fe17682eb1c2546f686288c320e946ee0b4816d1c2d3f367e68880a067141481951b9910620b43b5908ea36f00b409890d2a36b1dcc3ba8e14a367198487f51b190fe1a5c85a51af8e8e0b3443e51ad90f213dc3069098a35721e4287847920f946a66358c7ea34f31ac63d4dad98c230f46d651a5983630b28d1d153181946865f98c0ca33f2fcc603519d97962f8280ad0151769466e5cf8bb4a02f2e7c5dd5019a032405a71fcb01162d451e5808b1ca29f45145754eb795aa2baa75acad515e13a7674e8ac29d5b3ab454f4eb1950a2a7a8a6cead1531455e5428a98a2ab45548ab8c1ca2ab454c8aa8c08a2a745448a98bf4a2a3410c8a88be2a087402c8218bcca01740548058bb6a02b40548a68eb11d6a2da280ad015174145368a68eb7229e2cba8a6d14b229a2c628a5d14922962c0a8a4d14522922bb28a2d145228e2b5a8a2ce9d228a2b1274ecea51d3a2aba752cead1d4a2a6a730ce1d1a323b1c7304ead9d5a38fc5435039825a21e408b8133207221c28cccd151a26386c0218f0500513fde14286b50d7209fc7fb50478ad605ec8234f4b8a161da470f84dd098a3d2a8cbc7610839))) (q (q (ReplayFast.packedGroup 6 0x21cc4038e591bfb104c6fe54218d7e5082a16c87107f64ca2a15c4c5217d50a66cb86bd0cca4fc2a13c565220d50960fa8ecea84720e485154219cbe507e418941d8b0a4de2a0dd2a71c294f2e43a93cb212d4ade43a861f099a4f2c95b53cda79a2202a0cc3f51ca14ed622193b4a54f36646ca8581254d3b0e43f87451d85505e04980951c2550567e98fdaa8274b0c8c4541197362e8aa07d3eb27e62232a06cea51d3a3e049348a929ecf0d5496c9396a7fb4ff4827887ca0cf21bc83388a71ecd502e3b187ff23893d8660f9319a63230bc7b054098c264fe2a03c7bb19155016068886ea80721bc0238f5ca803127c47984a0a4fb159493e53ff8b32165c70a4df19be238629fecc1705863062975ca251446034443752c1910231a46368c832326465479f92c11ea6456c9759012a7f720d485153f9a0fe246c87a53f78d1a4f029fad1fd21fd4fce5e28283178d4fc67e993ef8c9643fa9f6ce4723b94fae5e3828117894fa65e288e1178d46968d29292a7cf21fc36b90b4a7cb1a547294f918d0e3e429c3c873025a4e1a9f1c47908ee3e12917c87b0eae48ba9f0c5190ef61f52774c87b0cce3ba29efc87920fa240484c53dda21a242c88a53dba772385434a90b4a7b3160c229920ca7af11d44f58a131d454f5643781f520cd4f4e235843f0b064ed29e8c11b023e384a9e7c8011cb21f529e6c4cd0fd63eca768ced124214f2e48a8fe4a79321dc5729051278f2bbc58252e790e2101c97353c580664c8a914d31724513fee7fd92cca007400c43953c1a78221fa9aac87f08ea4d529e1c87f1cf2240c78c53c1a1ce240c85a529790624a5a9dfd29710f93c8e7cc8f231119448676a9120a77b0c6c6be8322a77721cc2b084d52209396e43a85d71cb54ee636886d51c294ede34a86d121c94ed636a845321054ece816902ea7630a1c10a8237250d4bc6440882f25e14ebe06480cb203e3b52820cb0b20822b9457753ada10a22cc78e53a38c364e8a9d5ce131f82434a9d4c413274f13e492dc3fb1ca149de93b925b1c314e96199888ca7471d24203849ca74321fc363939f8e8a43929ced1af0e924c8a79dc5851e754e6e57d930915f94e6643881df21914e5e12588d904913c4638c8f10a72b05f40bf888ca72702240458e12a7230b1c446505da092417470b538fa35e3ec29c6cc23192230c46408e8f27174c5c638538990e204749b5538786d6399a9c2c0f724cd4e0e2238e18a70311e423b8e14a6ff422c458908ca6cf21e423c9366a6fb183484b51439102450c84a537b8b364de64268826a6ef11043258e14a1bf21f486e88ab21bd38b6716888ea6cf365c6c9936710f14dd68d790e4a6a721cc9a98d3f90f621cc01f836b1f0634fc7a35373807a3d929b8cec104954dbe3078874a6db183c225849aa6d721c41aa9362a6d34ad47118e16a35746ac43c53678c1a478c87a4fbd9cf63ef29b2c58d1062209a9a4d34910e54d8e01a90749f6f08e47db4d879b0e22329b0c03b1c2d4d7e07590e11ac7358c18f535d8cca43fa9adc82f104d4d663b991d4a17b21dc85b88af21794d5e023886ea1a321cc86888a520614d563a490e4a6a7011c7aa5351859647e29a6d1fd0c9644028eac68123a946c643f90b523624d329a7c8790b1a183483b534d8d2a3cf27e4c7571f914aa64408e15236a4aa29a0d34110f14d2e3169008a69300ec9a3c1fd1ccd4d1627b90a8a35718b48d553438eca212441353418c5a46b2861d33b21854cfe075811d21c14cf67358d4921154cee8a18880a6732ebc43d8bcf17a240fc5cd919aa66f220c1db86d32121407680e818b10ed4cd65538aa902f6060470b5333a0ea357c864533190fe19fc997c74921c54cb610b824ea6570324065888ca65321c426687eb214d3cee441884b1e754c9e334822310f54c96811862d216d4c8e12288df04994c868d7913f21cd4c7e43980ef02d243426d6ce271c313dee43e8f7b21e5488643c847120ed415e44090571906464c97592209d5f488c54a887310e22a049348eaf153a2ac28c3d0572441456682b9158a5874b0c8c35293a5264b0c6d64e8da0ae3a327b0d2c31ec1457e911915ea03348dc80c4ea9a46e3aa28a5d223258a452c58e4ea7a46e3a9a8b8d23722e139369118e4ca63b488c7574eada58a488c7565161a44645828a9d2c5246e488c8a98c06a017488c91b92c5201540569629223246e40528a8d223246e4b148a8514fa4464b148a75149a4464b148a45043a58a488c91b904317c14536962922322994c6e962922322962c5a74ed223258a3a72752d223258a3a92751d223258a3a8a8a2d223258a45145785167a2c6459a8b2d16322c9468e9119237258a468a8cad05723293dbe82b8f6ea2bb415c8ae501ba0ae406a809d0572025462e949918aa3134a4c8c44e8fa5863a3a720d2c3186e390298cd29318c54c5e9498c64a62b11a42368e14a62703dc8705311824e04ac709530f81f242da986c135026e384a985d041159e2b6297dc7e30fce223a6fdc8711bf610042b292faa61317a42f28e18a60f21d42bf93058bb23a5a981d2d921b62232980d0f3123e43ba97fc6cd0d9e385297ec36701ea399a881c87122064bee4838fd0a5f3432c4648f2ca5ef2f147fb8bc6a52f1d1494b52f584ee00c412652f39106166c426909aa5e3) (ReplayFast.packedGroup 6 0x20043b187daa9db516c2f691689a7b46fc89750bf8a3242fa69bcd371a7a092aa75c41323d711bc8f554e990f2183c83b54e7a6764f2aa72c8790b1a41daa71cbc51fc22f1aa70ceb9160a2c6aa6fcbc51b5a2f1aa6ecd651c2d536e98c8c6ca99f533c84d54d98ada4422a6bd33b20e93aee3a28ebaa90b13843d35297a52e21f26a8d1011aa2437275dc44b0de13ae68b08eb89cd345848b68af51cd22c248b88b1f22f23aec7b1946322fe2ef4a098bd3231a2f9ca429186a033458480c54d5a2c23aea8b7d16122dd534e8b08e68a01745848055015a2c24052821d1612085534643e88311f69533e48c9092a99b407474d8efd10e9532e165887ca9931ffc3ef54c78d1a21faa62c87903e63c72a61c3a70752524a719c3a91c654bbe43c83c725dd4de636993789a87517c36988269a8335046a19008a45303e4193517b97462efc7fd917317ce45ec5fd917f181e504c611918d287e48a48c34ffb977e3fea77ec8830d8e3bf2a60c86f008e48faa5fc8830da6426aa5ec76f28554976584904120a24972a5dc76f206548ce19a83371c2d509e4398411284d4c269848874a5df21e497788b3246537f6439868f1bf952e6553857b155152de5e286b9178d52d65838acf1d6d52ce6348c6ca6d30cdc9b44df1a45a37c4854527f8d1e104c87c53418afe4d02724cbc5178e392493f54b18822159488f5383a70621f2a57c5630ace3b8a90ace291c31404693e84cd1cb94da619a93689ab721dc0fa90bb1ab640229c1d3831dbd3c6ea2d9096a8eb21f438994749d17354c85d54878eea3dc27b4c87f0eae3da29b2c879025e3daaa56c07120cd52ae76992af104d35de6bb886e9ac703c46b15137889e44da850c87b2142229c7224d779aee0e4c143887d07160e5c43a8ed3295621dc43f86d71c4252b46bb8393050e21f41c5839710ea3b4c43f86d70b1a1d142388f490896439487786970df21bdc9068e5f26c952b643c81f510ea21f443f8745089643bca56945d08d611bc9058e15290e21c2a56c87f27423b0c34b86f90dee4abc90694aca55f16442ca8e14a95721fc36b828710fa35cc71094ab10ea4abc9d0887510fe21f4a0f8e8b10fe3c6c43e4e8b88de397a744c4c70bae158486b4dcd90f60dbc023909ea55f21342c292a3255e21f4a0f868d0d2e1a1472f8453276a3734396872b291a37fc7448e8b202219627f5cfeb242952b672f8826a9570a1c43e883110e952a626f90bea437486c9054f1990fe1a3478c54a7a4b20ce43ee54a590fe1a3473b54a386de3c02a50c35d11021fac438549f90e607cc0968f02a2c32ca4a2d8b26a317462c8b0949d153945868b08ab4a93b2a9c5548a95119e2a4a920c875105e425a8dad1b52481526e2358e6c9bcb425449b8fb29b9f373c6f28e14a7bf14449ef5499843643c2a4bc8710c1a4ca2780c3b51e0148263439208a537049494d54958b1e21d2a49c16f02d62232a48c76b1e7a209aa47c44121055236381892f0e09522e68c8d15237e0ed407b831ea9131f7c48787d4a90f21d4418861b0b22510aa42cbfb290732446078c81184650fc9c5548195023ac44388ab1156649a454991569cff21f473f90eea73f21fc71b939ea46348c443c4f3b9c42366c74d925711063cec43b4ef78db23bdaa3fd319209e307a6ddc871080236ea7a0c71b1e8151f64388561099242a2a3dcd651d813e767ce886ea8f300e472854779cca399aa3ac6511ef536ee6dd9102a8e73f0c9d452ffa5fe4fc2a38c3fb094545a643c8f77116e4212915c7eb245543ee41990faa2db45b48b48afb15fa2bcc57388d515c951be440882f1f6551b634b87d6a8d721d441791fe9baf12746eb849aa8d3062497154679106423c48e90929d533d5487a531791023d44447883321f94b0e96193169c83390498b51899c82462275cceb91d5139367268ab4a317458455b5317a62e462a74fd31718e53a9e75392371d3e2eb2a32cea71751518e7538ba69d1f30cc74754619c9e21baa2fc855076e21da92cc37110f6203492c545d9c9e21baa2dc62310e93d56727886ea7b74f6c43f4d3f9a7e3d52a1bcfd3286d50ce68d9432a7e3366c9f854599b2e364c34b93ce9da3366476851219a4e4482903d01d240d50a66cd9428a83f1afca0f5337876a4cda9dbd3b710fd4cfe071933ea8af213443b83b7261d4b7696e8882a48f077c0f2924721514a6e045929aa5bf4b7c43f52fd82524bf26c1c1df03ca491c85351d9a3b221d2944c60f2511487e341921ea0431444810513b8ece44ea8dbc23f236d40de1da90369cc3344c730544184825102953cd9d254d4ec617593b09b5b1ad47f086b91b594d6636f9358a74b32246458fed27494eb69d68878a6034c0443e52f9a5f221ca6bdcd7b1b060c72a2ac589098213fc85f4eb1a2be3ac278dc44108a63c6a9dac58327695096a1288769f5b3d447d68619093d4b1e81181f5258e21daa29c5950b22514634b86951c29513e42490929eff21bc7bf88b72119392e7258874a89b21348484d8d9b1a2232a25c2e505ce384aa24c58d211d511e04990d4a88b220c7df9088a887130484b544185ca4a1aa1fcc311d1d50f67e1887a9dff220c3c18efea87704aca1cc04521a550de70a8e5909b61604a1554359c9e3b0aa19d1bf250d50c63b5882d212550be43d902303ee)) (q (ReplayFast.packedGroup 6 0x9129bad375048d57c68ab8f80a1a708ec8695533a8c63ae4a9955ef8d3221fa9c8d2d9272157b643f846b273d4e469c895bcabd709c486650d789b21ebc26585d721ad57a6a1f95b8a71b2fec8c68c0f2719579e4ff94f910dd57967c08adaabc73e0475b4f539d1a41868308f52aa27544c8ce55e19d6e5442aefd3191746307c5dc8c0b2bbb2f3caedd56917ed4b2e9659568abb32a9c55493351c4a55baae0cb1b2b81555656d9554a71b4e348c353df8c5a4f7aaebce291ff9572e9c58cc52b95555657293c915de5552aeac82d104d574e58d8eb8aba3385c76090ccab9f3e0456d8aeeab9b00cc13b824aab97320464895c9a0264b22ae3d4a10fb93bf644192af1df9571606d888cab871d8c95f55c19d7256fe9389568ab7b093c451824cab77523ca2855b9a31a4e2c913d227230d4ad664492b5191556de9c094a4a45f48bc43d54b1a96221ca917c6b5245d56d626f942aa36f010404591b6ab6753cc89255b1898e44928ccc02d233156bead6919ea413103490455ada3364672ad5c08d10dd56a62c085831c294dfe9bf886ea00b21d441d9004ab4f2beca958afcab4b18c471a53a190fe51449d0558da31a3d8cac655a390e213ec3f5947cab43223cacfc629208551ce6c99472ab3b21e4acdd4f329d156062cc9580ab33210c44755978c5a181aacac8790a0a43d2ac9c7632389564626693ca9fa321c42b284011fa1563e80e818921e956368bf94129e3721d4a1b8e1510e616042628f1b1f41562e238923110dd55d6549957510e556266df849eab0f112c74cc83b1d3149c65d8887b1736414c93855858a1a136ca5e55839d36446aac0c453291d55d68a69574aaff3b742238fb8aafb104ca1b557b88263942abcc64b236548162259204aaef54ac70b55759f024ae4a7b52cb976221ec5d28bb925954b5e35d92d6a4c32ebc5d28ffb1772542499c8bfb24c154e60749538aa3322043289518aae751d49c155718c963ed2ab7c56b0ae23862ab6c3b7076a424aa0cc40f1ca6506470a5261981e55a46118bf724c1370657d8b04aad755ac2508db71b82447aab5cdb91b8a447a7e1cfc328f1555e7128e18aa5b54b4aab849e9bb3380c6ec8e18a81b503443c515590f2076c0f59084a02b40548ce54eb8d0a1454a7552238f661ed444752c588de0ff424d523788d64f62949cbf9181550360ed81ed21094efe32593bea0af1ad470c517b90fe1aec3ab90ceaa6b21fc1b2887b0d1a1aec3ab93c0a1a700bc869825b049551e620994789b1b104c7255261981650fc60f938b263232046368c9118fa45746468f3f203649848add15b1ea53626123824b1b123632a83c36925b1549ea939506aa6754cca9a917aa96754d474f94b320ad53dea9394f728194586a9994f72a4e45849499237258a488c8aa8c2c9cd354cca9a8e68a58354d496052e1aa4e53dc9705187aa6a461a8ced5332339452ea7b9527229545f6a99917c9ec754cc7b14eada9ee3ab28a9d53329ee549c8b09152a02b53dca939014a2a353dca93916122a1453ea7b9527229d4526a7b952722914536a7b914ca63753dca93931a9d3b53dca938e9c9d4b53dc7524ea3a9ee3a8a7c0d5271f014516a9394f72289459ea939166a2c7549c8b18acb15c5468ea99952729ee45848d14f3faa6a3cfa7a9d5351ea555a6a998be4aacf549c5645565aa4e2b1aa84d53317cd558eab19509049d558e3a6840b093548163a69204a5af1a3496b55619106446446890889bbb380c6ee5509a50a5422aafd01d031241da90ec5d72439557643f874508e24392aadc02f23315566038908caaaf4a1412352d78e8a11c496b504388e2181a805d5272a6653dc805919d2a6e410a964d53522ba4b2295ad2331c4a4ad2a3fd53518d24684612943f271651fc9604e2b9c5622328a1d33b21fa24e48a15555960e2b4475b55538fd614143eb5363a9421fac9b18870aaa348cc18e554f91061b1c8dc554d898a51baaa5c68d21c55526a9394f7229a3e047498e9caa8f3adc8a3d1471d715516a5087d6a893220c4179448aa87237412255418fd61f72a9fc7e90ed61f5aa9ecd691c2d34ee2bf91d29a6334c469d8f74aa7703aca9cc0e321c154de5d793e9176154d666b945f19b154ce5ed887f0dae2f728b2d52715924592a98caf5208154be723945f0f4a499aa96c49f11ea128aa95c5dd036621da889c517023221ca92ac3fb24a9377684b8ddd222554a643e86bb0e8a43baa93cabd203a2afa985c87715ce2bcc985543d9b2a21ec209943ca9b731f460f94daaa4b09dc8505523806609dc9cb552180663edaa8fd38b19015476344868f1c29546ea878246aa3322043d690a4a3cf04948f3551789f61f72a8ac7450de1544e8cd95119c7e4062a87c409007221c2a86c87903ea505c905550b88de1d2434390e2aa1300e424d53a988de1a3c9d45507a9ee3c84438933525d65032a82cafb035e2bf2a81c1b3159e2bf456c93c6aa0307d409081df011a0f1c0ec52db83ea023496d54ff835a4b62a7ec70712661c129bbc47126ed53ee70a93b921fd50f6a1e8ecaa9f353dc0548a1314463a92a78d4f129ef27a44f58e4f10dd525656d8aef2969407680e949510f153d6a318bbc9fcf21f43a6844b1fcd53ce2c4858b1c2953c65098ea2a6ef184c83f4f7b90fa3dec9bb8fb8a9df) (q (ReplayFast.packedGroup 6 0x364c76854339a2e50ca890cd25224156d63b495b4ab0b1604ac2519981164662902d20510f953b680e94eca287450c44051eb8d0e47aaa85d50b10fd529ea5094a6a6834d0443c533f85ce4cfa97ed2fd10e5373e2cb876909be4772740d33b1d013a1e7ce8e869d0b3e747424db59b6a373ab4dc6950d2e5a6a80cc87524b250a4b1286970d2a21bc9fb88711f9640641b7887310f2393c91b96949c9f21dc0c4966d1c9e5a5aa14cfcb20324556438911306de21cc7e5874527ee21bc8aa88750a2a143491b8e1528a250a4440515586da21e4187831310ee06240fa966d22aa421485e912d1c9e02c40f08d4b01664394af78f1529fe3b027e5c88310923f2c440501990ea496443c90192c4a1a5c34a964508d6385470f872d10e221bcaad96612bde5734b4c81f515024c748c591652ace27fca7894812aca2b7c8b68b1329a62e6c8b890532cd22ec48bc836f10e62a4c8ab8a132c0a2b6ca988b1f29aa518c5de8bd32a1245f461588d3061e0c4418982fb209e3264b4d8ae71db242f489694951806384c6a58f0f163645fc9d894331de63ae45f68d770e261c649388bfb198a5744ab48c0f1c4e34a40d78bf7184631a47fe95d9159e2bf48c4915128fd591680c88792d3259a446988752d2f21c443c886f2ab6598492c96252bde573434b869503ea2a0498e918b22ca559ca7894812aca2b7c8b68b1329a62e6c8b89053176245e41b788731526455c509960515b654c458f94d528c62ef45e9950922fa30ac187831106260bec182904f2d2e2b9c76c90bd225a52546018d4b163645fc75c92712ad22ff46078c23287e3904b2293b11c264f44a9d8ec11f5a5742b22cbed17ee302c60f93191d3e591466288490eee4abc89a8826ac8b32649604fad853256f2aadc11f2ab5406643c886f2d3207d4540931d23164594ab394f12902559456f916d1626534c5cd917120a659a45d8917906de21cc54991571426581456d9531163e5354a318bbd17a654248be8c2b11a61d141898305209e21c4889850d0a2a4064aad966715ce3b64896949518062c6c8bf8eb924e255a45fe8c0f184650fc7208fad08d61cb470a88751c4259147094fad9e1e21e43a2850d2cce1d643a9886f2226556c28a8c2b11a643949db87c50f9e5144a47844110ea22049578cc5209e326441d8fad2c92384c9d88bed17ee302c60f93191d3e4b02b24d64926255a661b7887324b221dc80c96250d2a1a5cb4c846b2d3621d2869c11f21a55a6ea1b8880ad334964b1286970d2a21d4b4bd3d92d2b50dc44050198e8a143428a9667203211ac3968e152852220280cc74521ca51449ec8874accb599480c5533963e2c6ca6a9532a6e721bc0639372a0f3077c83c5223a446322ab49d45b03be43d274cce9910e948462299210ad231d3c9fd568f822a0444709531ba6364062afecc23181657f2b46d4291ca55a2e5de8bd2aab321bca029558ab93324466295c8ad131a343ea56878c5a15fc3035685a012352c85b55a5909e5692b41c62d0afe41f2ab1d56304955a065829146acab5954a4a567f9806302a9c6d5092719452e8a58eb8a01f403c31c567d8eae4892b3dc46b08de3852b3ccdb11c294fde43f875727ed59de26e9140a527588c949567590f2444c72c8ef508a64b1ab39c25d04c2422a913d18d244d59c67c08eb4acdf1d5c93f4e55a7a2395275dc83b1d75599e43f8fb12cce4f02b36c87903ea0624905566ba46e50dab34c7570d1a4f02b33c46b28a15996567931a9f5b3eb43f386212845598e90e9114acc35284a5387631101597e34a94289d5f3abcab2565da9025592b2dd0172bf1586e5e89568ab3721fc238955d20e61a5c34a887b2b36586a83cd3d120f1596623b9450acaf15fc43f860f08e241cc43d836f10e6565e2889596acab58ec58255dba4e2576aa6cc6190c565362b29c0330489540e7c08e292a064cd2b28ca2501ae288ab27c6970d2a50dab26c03505a20d6caf9564b9cb24502b24d33b215d57b66cc95ecac8f21fc43a844b0e8a4f2c24290e4aab70254aad5645a1c2220441d864b27e21e7c8a1564383ee0762b20c4712c1d58fe51180d92b8958f6a478e14ac77414457356398fd258de3b187dcac6b104c7c25627ac4e4062a77c7e929dd583689492fb2c1955de57d8afd035e55da8edd1db1fd158ce0fe908aac432b9c58294b52c424e6a71fd0191c7e58c657d8afd273606cc0d79044ac5f2bec57e81b3035e3b02b16c68d2c1158ae74f8c80ac531ad413f90192bb2589eaf18e3eac4b21fc3a287d521ca4b7c2358f84aa4f5174235846f1e3556d62c095b4ac0b27fc54096051f0238a4a935623973621ec5d890532b59415e5e28bc7296e415ab10d25f1f015626ac4849aa21315bc884561f90e62a549349148a6732a044388873152a49a4af853e9aad24fa499c561d977257e2b0dc36f10e5586643f87410d0a4392b0bc1ef1e1558566118bf7287e302c7208f612965584e58f94d4ac2332249198c8aac1f15fc30790f6ac1b394c7e987dcac172ac4ab255f3abe6091ab04c7d912721f52b03cfd31cb21f72b02c9ff150221c47c094f724a23ff2b01d4a1282a2202996c271265958060fa8f0aabff07d477a55fda87e307c9c59319258157ee8238aa8abf32f3cab455f7910620c42ca908eabeb00d49cc55f384a6) (ReplayFast.packedGroup 6 0x2b6c57a904122e245e44378c2b10fe33148278c992a2a21c4238945d162659b4b09887715ca5554a3195d3177a2e8c9668bb92a1257e48bf9695181e308ca1f92c329664c6460f8c0b17f2588caf0c875159e4144af05515868a54527b7cc6f18fa324c8098f6f1e7e3af48308e8d191e362663491a6ab8b571498155f3807a431a7d1cc1118455456a8a8fa310fe11c4b0c4d6b831e540a9efc57f27bd47ce42891f2a4870a1495a50f180e24dfaa5ad6092b0a593c34a9381276956deadb887eaa2b3e8ca8a81cb2b3621d2a81c87703fa3b62b10cae710ee5884a8194b4a93711c434b86952b394d7e6d28d9f270556062349580aa2b3e8c438887f20e65574238887b0d2e1a544378ec306de21cca8a887710ea183ca79959b2abe07240df83c12ab6220422588770d2a1a5caf7874510764d7c74c9097237e514499d949b26261be470993b121dd5456b2b88749f4721fc7d1966910f557feaff8876abf757ec55354dba9b632327d1c36f1f46496443995151101529e57d8afd1fbe178c771551590fe1a1495f96090eda57b472c4fa39f4621d2b39d3d11de93f2e644936919153e8e829887910fe234c7d1915517362a0498e836f15262a7443988db18562c4c82792591932462c8b188711f9621bc50981df2ab63a8c8ab956515be45b475596732a2a21fab39c87715ce4c2c0fa96131dea518c28b811b22ee59cc440883b2c121a5c34694a71762384c5de8c0321e24ec42258bd307262fb4a3a95292a12559c662871722fe490cafc8bb91746574ca4a92871f0159ceb39886eaccf2134951548b88963ed2943caa72ade2aa2a8ac36f10e654544404fcb97362c4c540931d2316458c1b78a93153a284c75191572aca2b7c8b68eab10f221c4437955b1f4630ac1e091551f9621cc1af88db06da413c82996050e8a59a456d8bb115ea41048bc961328c62ef45e99509250e5454440528790ee2b9c1da81f5292a574c5d18bb92bf25a548c092872916387c08d80f72cce4c4c77a90b7227e35ac0a4814b1b1e57cc6c4888d04c2362c7b2528790ee21bcb39887710de0dbc43988db24b232649438e1d1db201cc17c80f11d9e419c6a98d6d1d8256f46c590551b223eecae88fd71a6e4c84a5086950d2e581c4405673ace601cc7825287a50e384a9afc87710de0dbc439835f11b60db492c8ed900e64d7c17c80f11d9e419c0198d531ada3b0470b95d12b7a3eec6c3535f90ee21bc70e8ed900e6581c0788ecf20ce0d746a99370a487300c6078c23287e4b0c6348e132762300c5f68c0f2bfb2fdcafe5515a7a620ecb2792df2cd6192ca8a93f0a94f21dc70e8ed900e63f4c07894a7206a09c412c825b24853e8e43a887928ba5294540931d06de2a4c54e93d722ae55948aa8fcb10e6236c64c8fa328ba4ed41b788730e8a4394b2788809f473e8c046886e9f472ec48298b9b16262a0498e918b22c62b7c8b68eab22f24c2cb099463177a2f4ca848877076a2b9c43c81bb28ba071482787451d8643944378a13227e57bcb0294952ba62e8c5dc95f92d2a46047d1935f01ee402405880711f4d3e8e6159417250f4ec49438c0317da0e4c6078bf7198a308c605943f183e4b0c98c92c19d3e4b028aac87f10f221c48aa8fa310e9455643c830310e221bc80cc87703ea556c76c91bea1a7505c4374fa391020bac17691e106de21cc92c95851f46434c440836f10e6561441d886f2ab646fc70e94511cb24fc43259514a1a73e94a53945121a638748df5515a782112c37a95149f47505c4374fcb90fe21d4438830505f63f2c43c8fa30312406401a81df22aa5984187831306de21cc1af88db06da21bc04681f528d23bd408d93912cc24964b3a885303ea00d4046964d1f9657bcb4d824b1c3a114c9da825904b64f443968f6526fe43c4384932b032e50a2b3ad60911014e4676c8f0504965934187831306be0db485b912d1a963b040d681a727213e8e43a836f10ee4064438803522aa5984af98fcb24b23e8cb3a836f10e621e4b30830505f60c3c1af88db06da4964b1281b910de023443b84e110a600d4b268fcb2bde5a6c1258e1d08a64ed42c1825904b64f4439691151cd643c438485dd28524caab3ad67510f20dbc439886f011a21dc2708853006a593418282fb1f960c3c1af88db06da57bcb4d824b1c3a114c9da858304b2096c9e892c70e5a445473590f124161c242ee932b070a3c42b3ad60911013e8e43c886f011a21cc270885310e2077c8648ef520464b1c7d191051e1e11442298f9d208e5a6c06293211efd50a61be8f10a2ab21d48aa8871285221e40ef836f10e6145c7e588d32cea34f4437567590f2077c7e5887710a61384437808d2cea199434a93f1110134f60469600a83311b46c99418a85f365c6c9942e9a33064468c8d3ca5ff365c6ce92feabdb364caf6516fa2de3a9aa69d4d31d4d45c68b791709d57534c8b84f3f9e7e3aaa759cf3f1d655426a84917cad2b54245fe5567aa122fea726ce4d2acd462e8c59566a9ab2c84a6a55659566559283cc08d20f137f66fe887aac83590443c4f3b9b2e3ceab41d68310f1583eb078878a46f583c43c55798d7a55e2ac5d45d2b1551ce6ca94729c9f11c443f550183125402a1ecd9328794d5e3ab887b227e4d5c7c1527fa4fe21eaa34d46910f14fc66cb93f09da3))))) (q (q (q (ReplayFast.packedGroup 6 0x457c54e960b15b64514b2a8874a593324480992c8ad9f394c9fc56cd880e1fcc29656cb8b16420ab64c87320624ef48dd56c78fd61f5a6bccf0f0e1149162629244ac774524b1d531b95ce4c6a911d223191158ce43780732c6549e67239030a66b2a9c554933510e23c8443992791af1422e787908aad8b3b049cb56c390f207d492b920a9cf739ec873868927014fee3a193faa57b0d5495e56c198f231bc63e8c9322ba3acc8ad901b1b13362464756bfa3ce0d541a856bd876a3c22b5dc21d06495ae64378ed51c2e01bc83352659ce2499477854b78c2652da8e6c47123995ade99386a3213d573681195cca00b35ccb3a4d3d81da34f273bce7710fd5ad6b5a8875200a16242c596b6a00b220443a860d08964012b5bc87f28a25572b5ac6bb10fd424e441908f21264074a2b56a391021fac3b196a2ad673d8c8bf56918fe25a42a00c44128015ac689f8e42ad5f045cb56d1bb02cd5aae94d8e12ad534cf469f56a7888640129b8ce2726e15a9630684cd21515a8e44084c90f5e3fa2b50c1fd20d937063b38dc09ba7374ca7e569f8e8a55cab4ec21d1c2d592626f9454a26b112c8024fada5d23852a3fcdf1215d4546a289592aad3184cab4544d9106166ca265569a62a43d26bcc1731c2d36066c08d789daf07f476b5271807e3e0a6bbc8811f671fac3b58fb29d730ccc196888c9af335e418e564d9ec63fec5dc964ca86350c44415533a2e254ca779c1a725b152060969098a2cb07f478153b588ee4ed2b4cc56902cd39dea8e8e76a8871624a215675826259d26aecd5d1ace4342ae6ce470a92399ab22c60d213153fe43b81fd28515a5e93a917d9d26582a878c86f04aa43c47604ea781de34f60b992f89e2303bc0b3510ba216445448d8876a80f501c64452c7907639f2a05c68d2815589699386671c8950a643b83b501f24022914c3b524514c3e43b83b5261d5a6e30694f321e94f1e56c93c72ba5409e1aa9026a4eb3ac4b0592752ac95936afc95fc9ddb3bb49ae54ad90de0314a564d7f9af235fc85056758252384a9c8c76b26f552465678ad9292221d2754c1cb1d5149de30794b788e243d28bacbaf10f645e48ba8bc5178e52dc5de86b528c649dcb30cb0529a93e9e8f087d49b0f284c7514ea19b42132c7504d8ba9e2362a69bce532c593f9e4978fe69b232f4ca844d6daa22414443a514f90ea453c6b65055a07e2e6a6b6d0512a21362e758960aabeb57d44384e8da8b6077c22592c4a0c321e40c98093241552ceb279608abfb31a4ab38c0f2306504cafe54b59a42584280ccad92791587643d8bb120a65872b35c62d0a22533271ac75910a218d471a4dc98fbe1f6428a8e5eabc32b94af088769d7b58446484f3f9e7e3af2909c87b10e6484c2088dc8a08340ac38489230e0d53363079042ac873a6cb21508190f2183c2389080ab1721fc3a2958b22f54b0e046886eaa534ff48d254aba03a163488d4deb9bd621d2b1fd63f144958ee8a3963b2295455660f8e8eac870234b21559fa8ca2ef2aaad5352aa944c60c791309bd7112c3078dea9e7b07a47194f5991fe3d627cbca251f2e288a6e4cdc9220d524675a9654a57f063c773541fa666385a8ebc47908ee4e048eb8dc18c964d72750c57f243a16c26efc4cb1bbd3ace7598ea0a44321e42c6860f2441420643c857f0c5a4202b14cb9b2bf2586c5e28bc72c52466ab10d6211b81535e9e495d2ac0758548a38ba2ac1b239c8445657aab64ec474d558790ea16243079586aaf31db4abc564383be044cb214feb9fd621caacdcea322ad591e5e995669d33300c8cf4f4980e64352b0cc83b2ae54bb643c811325d958565de8bd32a1245fcb0a555590e25554a8a96191e9221d4225860f1d32591c1b788730a224964b04860f10fe566cb2b847128a221bc43b960d2b1e38741759078ac8f41cc43d5619ac32555492c951506de21cc43a883b10e221e40ef803510fe21bca3488772b0a4f4ca2892df2c12591cb01911329ad58669fb887aaaab555492c9618aaab55547a4941eac3321fcb0c868508d611bc7e992be9e9320b492c887f27ee55743a284710d2e21ec34a8f4929223cf41b787590ea621043808873291e1444b0392fb0c16567aa0fd5550ed620b443a8879283e21dc0c483b508965454438887f27ee1d14437887b2cda4554a30943521ca4edc34b92af29561bdc38095291cda4ec49d08e1f21a53a6643a85891d3142fe3b78597097e134c85f52cdabf2586ca5b919b27365442aaacc0327ee21ec1b7887310de21fc92c951510e2555496692c306065334acd8874a59b4fdc43d886f10fe21c443c955b259a413c9fb887b20a62ec45cd8a81263a462c8b194f11d620dbc54991572aca2b7c8b688731426581456d8af5208245c48bc8b132c26518c5de8bd32a1245fc43f88790e8a55548728697276e30ac6628c992a2a21d4b35887715ce0ed40c48ee5292a4474ae988e317462fb4b0a54cd85d64784288955b299a4064a5a8874a58721d4b06d3f710f60dbc439851110fe1d147d887530eb2439434b93b724b2595c307844b29e621dcaaf9043076a3b94314911d11c63ee438a86f92c194b368f082eb299a4552b0acbb92ace57e46079614aaab4fdc43d905317622e6c540931d2316458ca788eb106de2a4c8ab956515be45b44398a132c0a) (ReplayFast.packedGroup 6 0x4aee1aa92baaf1b517c4268f5aaf174ee4b7f52bb84724aeaaa3c87715ca4144aa35789905e4272bc3c06900de4352bc2c7f9100648f2bc1c47110fd5e067e6881b22315dfe4418e9b2c19580e1aa8edb2ec55526751915f23162b7475697072dae5354a31916722d645bc8bc8c03152a400caa48e571d6e580a983c875088a4c1abbec79b18f15dee44084cd0fd6381296ad2d51c2d3d7e3468f5eaef31fac923577790f24c447b55723ae4613346f89720aeeb5ad48138870a30f5d5497b571598224614a09918d2e2a461abb9c7ff0fa95d1687c86b11ca209e4ba257718616399aa37d46f1101513e424944f1232426abb7d5f9259a1ad45e24e99a6323a64610576da04607dc83e576b8d1655e2b06c8832c1a3f62aeac6bf0ed65752bb4c4fb2db9377643e84710e8a183c2258ddd20dd5d9e0fe804702cd5d2e1da974aa5a321cc1b392d0aecb543c2515763822e4a52abad4f12ae94b8697094f710e15d8683b90f521ee21cc81180471cce38ec08c8870aebf166cacb575da4b20d94a44566facde21eab6cce7f23fa091a98bc609262d546e11c951aa28b505c93b4f77a8b6183c7bb4e4d9c9a2a9c8c5931d150229fc4668aa8ae4f0e0cb934fc39b263f0a9f7d3e527dd5d2eba58882ac7758ec43a50f184ae43c28ebc6bb23ad452e74e914aa49336649244e9d9d3a451268bcd172db15d6e43b80f1217a35a493356cfad9e21e273dce7b10fd55a6ab488789d1b1d047464ea19b523a82776cd9b1dd9599e3699666a833365ca0c573b9b3a5ceab90d721110145968b28872aa2f201ca8b56ff8ece5bfab72c7ff2dc9444e09091129a7b34f44395277a4ee21e2813c239204d3cf61678f3ca4231b0490852bfa57e220ab35c57f2cd5569640495a4a7bf4f7c43c535f9b4e4d7a68cd259101d445e176818d26253d6e4418f5b22354276441909d126a423a9eed3dd10ed41f683e8878a2630a24898509fabde427a7acc8771eb2445a845d02321155ade89f96b6a7f34fe443c56918c4a5a4294dc2432535560636095809a2b345468c4e579cae305ab83d7072d2d49d693a965ca89f513c4415759887e3b22babcd231a3e4cd2baacd291a4a4cd27f7c4fb1fdd4fbe28d8e530a3238dc9f7520d8dc248326eed5891bb946f68de88709d1f3a3c60f8c21209e2fbc8cf547d8c2651f2ba1d74310f95a6e43c85052d35490643a84cd255e186c9205753ad3621e2ba8ce271f115d3e92c87dcae9b1facb6e5575aaea57c2ba5c3b7266e24ec84d54dda06234cca6e57498c4a428a85cd0b92bde409a85cc68d10f559e643c91e32d353a16a2d8613210d403e19288c1064144ae895900f1d095cee43890250fde5cea6f1cde32cf1351e6a78d47217135366aa8d4d21715d1e8fe91009caf30649fe8e56ae8b543c1245743842a440282cd05910e95d0601f8ef0ae7f21cc0fb9000ae7b21c430d9328ae771304973524989a64922a4cc213293141662229058a8830854a20573986aa4e5ab9bc271049a0914af7823b29425b84b8e57358ffe1d8ca4457338aee3862b26c7772c9934ce8188d331ccd4f8e3ff93e32d1141f683f891720f95b86b7087d8ae635734b97c8c321955cb67238e66a89b220ca5f86d312765132b95c7eb006a21c2b71c87b06de011cb718dccabeb21c41aa95f4ae531dacaa95697ad2e5972731ce791cc621baa3ec87109ee51f2979c8830da6513449d92f2ae4f21d47e6837b1fca17a485d572590f23a6ca0b9234ae4721d42c68875099a1834a35513180d644c2b90c4cd105e42bab8fce13262201140b3509fa64e1a8484f571da37e5c6e10e94a2ae3321fc36a93f6ae2f30448c29413231a465479f915b20265c566488c81271650fcb89d67f18495a9eb538874ac9b1ffc3469488a92b458c5738adf292a45b498594d52ba645c4a318ba322f25932b88c7f511015c3e7e6882f2ac15c3689f86d327815c2e01d8166ae131fa47ed5707ac163c84b2e57058242144c43c55f1952621cc4388a7f1e4257c2b81cc19182e185c30e97018e3a1c8c4475385876a4e12b6ec7632db95bfe324935cad773b549d796ba9aff21ec6bf8271206945868a991a522c25bf68278bee9ef31d5c7bc4f258eae3c92a5bcc2126314d6e2c6935a9f270f1c43c8f930b1a21d27c9c3c71f2621c443f88790a0a52dab7dce3d22013e4e7c98874aac740d4ab156f99c2e3b0410e90a0aa430d5468f8d212a415bde43991bb1c2e03bc86856f581f207f40d256f39f3a43e2a37c4cd28dd3e4e7c9887b078e21e443f847110fe1d5c369868d21695aae9ca90c6a0e341c4b5556f181da5aba7c9c3c710fe1b4c43f88790b1a183c7ab9023244221cc08b8881105e4a8c43780471f254a5e43e86c7252d5bbea5e9450addb20bcb755121a24206a40d8888cadd71b4c9a156e99c8e4452b73c6290c6240aab5ed6bd11055a86439836b008e5a82a95d52b22415b9643d92591cca427cb71c8dd21655b8649e87d6adbf516c0ef849aa227044c88988732dbb20043ee4fc190f23f0490581932ce55b6e7098f052db34c44a1c5697a2be21cc54a8a9d2d2d5b5e56c930b15ea4972997c87f0d0a4cbab39c87903be59cab6ace4709c24022ac8c8750c365642b69c44b0e8a127ab68c87b0eae1a3433390f8aa8338ecaa056558ad205cc4395145a9e2)) (q (ReplayFast.packedGroup 6 0x21cc87092b32676399c7648f9d09223942a0cc87f1eb221eca0c86d50d1a35c2a0cc87f28fa07040e597dd1eb221ec70f8757217e22040e38f552a3a52fc3a5873f2f9e4f6c9e190891b2e506443a8fcd0c1e513482c862f205a3864870933b1fe638143f1923caaab387c43f87572e32547485a86d11ca535c67ac887b10fe1d5c7aa90b4a97f5f8c43f4f599eb251f40e081cb2fba5e34437887f297e024c04a81c7037a4ec470997ff10fe59ac43a4f5990fe51f444081c710de1dac3b688832762505c9d98f58ab67184c9ff57cdaf9a21c26decdbd21d940a681481c103965f74bc6888110fe1b4c3b5935b10e94ffe2829042a05307040e597dd21a54c1e3079306a893386490e84510ba53d6643a944da7a6394ca6657f590024542a3ec57f10e942fe85f887b28fa21dcbee8881039607047aa887f0eae1a3485a8e790dae42247e688750afe476285fd47d10ee5f7444081cb038e07047aa886f10fe42fcac0887d2f1a5fd42f9944d1eb24ecc43b4f59a762505abfad47d10ee3d5444090bf2b0221f4bfa857f10e95fd6440947d10de06f40e081c703965f7443b887f2f1a51349d894172fea3d6426a97feab0321fc3a2958128a25f8abffc873008e5fe2bfacda91b42487443a57f990e603d4bf7c36f1ccd550eaa197eeafef21c420390aaa8fb51f4bee81cb03823d546f5545790e6517c42494572fee40226f5c87f0d1a4fdc73c86d71dc951f644081c7037a21eca3e8deb0c1e21d2a3ec8710fd6184c264947d2ff203e443950d391060ed47ad4deb9bd6220426588749bd721ec6f580f721a608dc7aa81bd0382072c44097dd10f65fd4be88deb118203e443980f721a65ffc7138ec110fe3884a24887f1b523684814955d10de1a5c03893ff1d9e4c24ad98874a89321f47ad93b10ed61b4ca248874afff1444723887f2ffe410c314886f1ae221ec10f90a124b21d147628f151f3a441c6f791249ae321f47ad93b1042a1dac36997e9213a56f4b4588291dc64e3abffc87b043e5fd4439851110fe5f7444081cb038217ccbff88831dca3d6c36b8d7110fa21bc85092592aaa158488250d3a82e21ba6f5c87f10f6389cbee8881039607040de8f551bd6434c440937b105e21d29bdc87f0da622043b58da91b4207040de956d26f642dc98497fca1a7220c77283b51a8a1b5c7ad8f0510fa1d14aae90d310de4edc7628697043e373443985111f7a3b0403893ff20113ef66e688731eaa3ef478a92591f3a02c49a58fe2a7ff4ffcacb57ff90fe22043b5887b0bf216842d1945110de1f54049941724b23c1410f90a0affb21d42c68ff29bd721fc70f88751bd61dac369882f0b1a4decba58ff30bca42da6f5c87510fe220c77283b50dae3d6c88e887d1f9a5574be58deaaff75a1476057f990e2568c3f5850510e640c4bf990a8afef352cb6457f590f65f7444081cb038e06f41b282392f8e0d441ab835510e251f430984c9215215dc968547da8fa21c2bf9c1710aee21c2bc5ce151f225e2a96acc1705723062aa2d1e106765512938c87b1d820dbc93892d4afa321fc34297d0afe3394cb4457b584e25ed2bf7d4a12e56091abf6d79317ee5fae9359716afd31f9c30a874b1056428ab45c7fb0fc61f72724c87b17623924b4551df8d1a477abeec8752fba163444182ed05d6505c43757e79f3a49642a98e66afcb1f54bea90b1a4b2399a852d0a5121242c2bf1d0e312664392bf0c4cd0a595f7ea1693daae6f085cb9b57dd91025e2417682eb282e21babedd3b927ed56d628c95b4ae5b50ac7a5972caf135e244415477a4b251da696d70118315a263ff96889aeb35d46968e12afb35414822939aafaf124488757d58a2220043ea57d38fe6133497357d190fe1d247aa93551266438a9aac87f0d0a4d52aebd2eb24da575c99a57cf90fe1b5c9fb552daeca54b2ba0c87302da5d02a54cf8529515f3620390a6a297011caac4ddd907637728a3d2e1159e3adca789275292221d48a3914b2b4e4e6c7149334a887510c43a507587f6543c83a57cb8b165142be4cf4522095f1e2888873204e141443857c58d2e394295dc2e325755f0e6058c232f83307c960d43f2632390496053afa75e0cac198932aa08f2aa45538afb15fa569c2f49046a39b04b48e68878af7f0d5411c95229f1721e42828f8aaa7f1a14a9f57bda3263dbabddc1e303b15ee6a9b95f8af6f5eaca88576f977257e4bb78bc69b0f361c99c57abab4e5eaa964cc81231e4b22bdac217049939ee8d78e7aaf6721cc098804122c95ec67aa90b4af5f349c694887b04723b0410e836521414a0e092823f25055eb618c8c78a51b21c4203928caf5741449cd88771c46541470b5353a6a621eabd4c4510e2e1c3abd3d18b29e2457abd2d69709f6597268bc091005a345a818c873206222a479657a1af464094bd086972dc15e8e3bc86950fbd5e868128f850fb959162bf9644aaaf49b4aab93349dfb1a5434b8efcaf3f141427d8e3b298a21cabcec4fb10021f7280cc18910ea2b3c80c4f259e4a21eabcdce150cc253eabccd01d0b1a3b928e2cfd323895e5e90e8f58af131dacbc4579590e6201ca5857939f12388c72b5791a9ba03bc70b578f90e2220426687eb2ef64094a3f4f1fa04618b478f4f799dba197c35d8f78a4c311c443f558d975e2ef48b9958d24c1) (ReplayFast.packedGroup 6 0x518c8048bbd180653e45e995fd2c425702a73c87f27a621dc1da8ae722c62b748b6935517363aac5d8887b20a645e4615946118f20bb4a9d80f7222e42dc8048d4b1d82539c9c795bd042e4cd470b906b029e2a04b2e8ad92dae2bbcb0994631c9251848ab95e715260264a474e499d863e04b1095d32b7e3924b4a8bef2a12300cbf654e7a27e3c54058886ea833220cbd39163159e2b748b68b1310f25f449aa8b9b1d5621fcb348bb110f6414c8bc93b111024f5c61583c719320f141e088d30376071443a946118f23314a0c8d9d1b2e1a543b6939f2c1252245f797a515023d8c4378a1315b25b5c04680950126505cb0989ff237e54eca318bbd17a6539cadf95d329224f24b0294f7076a03dc9c291572bce289451181a5152602ac06d8d8f06de5c5aa73cc032bf9506643c887f1cb25824a288e1f282e21bab8bd49302cd5f464408879110621fc1e386d10daa3964814888310f24cbc4378095012646fc04689ff10fe1b4436a8e590d762fbc49997a722c62b3c56e916d16262e6c75586d718d222049eb915f18560f1c64c88d30376071443a946118f2331443d8bb12762414ca0b91791c3e54ec7b193b9297e5144b048a132fa22e6c5678cc507f6122c540965d144a53dcb6b94912c26574ca318ba32b7e3fec60195fcafa33944206855315262a74b8396d72c26518c5de8bd32ace5f44222848925ca2894b8b957517ee5244ae057d1959e2b644ff887518f25f4424694192b7e574ca4893c92aea539c0548a22a833331460195fcafa327fc6628a252aea5244ae995bf180657f2814c8072c59539e44183b52d7a03dc88b8fcd29ce4022a4ad575292935c65798b08abd32ef45e99509177257e4b4a8c0f230a504c63c961517ee5e4cb89926b2bd15f0e5fb97c29bbb50b4aa7cfd32d8d52fe43f97e31f621b54a28532f90fe51849aa8933265d3c9e34297e2ae131a14b844d61a7a656149ed57eb8da23962afecc691102559c5fb95fd2fd65e4aaddd26b2f2541ae85a906b2bde548ab95c7e92e553a2626a8e88afdb2e6c6348881176256fcbf69494a59b21e4046886eaf732e8c5728875159e578475b901725965ee4966536f9106062486957cb9106406486993c8ae7f5cfcb7b4f1390f63c4c85992592a8550d65538aa90ade15cc44750838c4e181aaabd4b92aad523e43f8fb120d642d48d795ef1d8256f410b8e17237600fc01990c6aad7537cafc4fcf842a47e2772c44b09495dc618297709c6f21fc72187450d2e38dc7d85485900252126e7d5531b9e51426f5c6852b853cde3f58f36a17f21fc36387451f615f7639f8fb0aa8757bc11c9608ae47220443a882f10e21facbbd860d2e455caeb9594a12a853d667ac88772fba072c0e081bd1eaa42fc6f5888321a63b94a14887d1f9e3c3cab5948f0b1621d2ab5c1c103965f747ac88771bd6434c440887d1dca3f3c43f955d2b0e51427bdc03f02da059aba5c87701f234cc98794291a965e428d8c0f91f3a5f9c78196089bd721bc4408f5910ee42fc07c97dd0396071c0e081bd1eaa21fc6f586d310f60dbc023976723625d2c80490bd00e202cc6b28ec1216649c410e95ef047246ecb948870aaab1114bc7544fa89e220a85fc87f10e614447ac8877217e5f7444081cb03823d54aaa876b0ede220c8698ee5076a21f436b911d0e8a3b0caae8fcd10de1a5c3e494512ae63dec04684412ad61be42f99082ae0352841aa87dc9c57305c60c82b91c565c02aaacf5910ee5f7444081cb038255544379435126646c4869887d10ea561cbe5955ca363163443a54359eb221dcbee81cb03823d54a1a887d21a61b4c8d8555590de21cc2888f5910ee5f7444081cb038e07040de8f551bd6555470f931301ee4dbc82186290c6256ec43d851110ee1b4cbf4974b217a40246b08071016202cc7608f152bde08e49e087d72d161d4c79392faab77220c8698ee5076a21f436b90092aba3c3cadd555590f6024c04a88811c26555443d80950126384c44094bf110224cc04a80931c2621ec046954f2762377443a54bf90fa4ec4bc48874aaab50d443e93b12f1221d2793cf2710524a8a7accf551eb221f443f86bb10de025404995552b02557470f8e130eae57bc89f947d10e659ac43a547d90f6087c6e655559eb221f443f87450d763d547d857efafde21ca7accf5910f655549fb4f6990fe1d247b45555aaaa3d6443d887f28fa5f7444081cb03823d5436986d50da21b5c84488751f9a183c82c94bf217e3d6443d8d7103965f7443f86d30dae21d4307947d038242247e6905920ae414444183a9159e3d6c1d883ad0d762fbc66286d10daa27fcaaa875727ae30ac5d7902915ca22040e381bd1eaa3e74437941714265f4443a86d10daa21ec92c8d3706ce59ac43957d1acd621ccb4b8f751cce2b64723831527925f44bee9418afa33264be88e53297a2e6cbef816f2a9152fe4378093297e183c43f88811ca659ac43996032f1e50b47e954bf90ea183c43f86d10daa34dc3468e530ff2200cbf1874b0e7e48f474b8ff309221314be293b8a83308f48e15549ac7e05b4aa44d71811a21baaaacf5910f621fc346887f2aaa1b546b855559eaa071c0e597dd1eb221ecaaa94191c3e21fc3ab947d110207040de951d297e1dac49c876d27b6220c9f3908910ea183ca26966b205a))) (q (q (ReplayFast.packedGroup 6 0x21d444093d32c9e4144a4a88832fae3f3443c93d72fa25e9c8b18acf15ba45b4a308ae515e62c24a738e1b10de024c45b941727a246fc842911b03b6371c6018c2b10ea220426585d72fae3f348ec88792fa2539c437809327a253b47f2844b17de220c509926b011a27fc28a97a722c62b3c56e916d20a22b945798b091626584c8b78c6927ae518463c8cc525564aec43d88070eae53aca3984132cde2e6c540965d2f8a518c56c848709224f245128fb12ba64b8437995e118325632955cc2b10f25f44a73886f0126220c70d91bf292a446c64c932f2555371ea2d8dc707fa543c1fd8dab2cba2b649e490db2a765e4c6018883076214541d483a7198a2c4c43c933b225e438472382fd19124f7464c92bb06aa21ec8618807287a59bc8838ff70cbe060c0c0956f111a389416295791c2d4f766158c69281e584c8b78b9b28c645dcae98ba31ff654248bf941318f2489c9ee938b17de50fc3a28c2322f6303cadf9694a1b74f2c24897e29b8f52544418e1b10f2220443a93d310de024c8df953b2f265f4445b908528b630ac601911b07625f5c1d483a703b6503c28a97a722c62b3c56e916d20a22b945798b091626584c8b7964f1f9a31a49eb946118f233147288413081a21ec5d892bb22f232649978b9b28c62ef45e9950922fe504c9c6959127965b7cb2e933b0e8a2b648708bef2e0e39a2921c87726de0bb4a86886eac2b574c5d1961322de518c5de917318d2220463c96152a66490c5e25579842e4c8ab83c2fd19114e366348881088a112c9728bef27194aae44097d71f9a476443a84cb0bae49ac7138da91b4a539c28a905111065e9c5678add15ca2bcc584949507520e9c43c93d72fa2458c8b68cc516260ec44378093116e4f4484294ed03b63f942258bef27ba4f2456c965d0fd649f41fd97e0a9cf21d482888832f4e2b3c56e8ae515e62c2444093d32b0a5254beb83a9074e3f3443c93d722be5f448b1916d198a2c4ca1b8fd329ce389c93585d7099647644378095012622dca0b8c2b27a246fc84294ed2236076c7f28c030762112c5f792ab2e0e4ee495d93f710f55c1e64c95fd27b9539e44088752b0a4f4cb2794371fa64d5482888832f4e2b3c56e8ae515e62c24a4a97d707520e9c7e693d716263ff4a73888110ea56149e9964f286e3f4c9aa8ffd292a5f5c43c93d722be5f4444197a722c62b3c56e916d28c22c4c711886f1426023404a8093116e505c4ff8c2b27a246fc842953b1d5a446ca2d81db2f265c1c60183b115b25f2cabc8dc71736436c5f7874520b1436e44183a9074e31a463c8cc525764b6464c95332c22436c9d2557990f6201c2088f24a9cf487470c8f89088a5644b2e8ad92792574c4378b1310ea414444197a7159e2b745728af31612584ca3288812b222a048b1916d22de31a4be88c79198a21e40468095012622dca0b89ff18564f448df90852236516c0ed8c0307623f94a07933b22ee438417e8c8914264b84af08ba51ff654248bf941329ce4aec64c9227271650fc6118c0f2ace5a545f795792c39539e634888110f65634bb58beeabfb4f2456c965d2e0e053454e912f15254f765cd940f2c2645bc634888118f2574ca329177174654ccaf48c1718324ff472b8baf052a0a6c15c8ec1006622341ac8244a55722043f492aaa0b3112cac44dc78e921fa432484031b8e1a7286dc2c505a6033c15b90daa92b5f5c7e68881110621e40c8949510ea062443b93d32c9e40748ec94611c424ec47258e5910f6104cbe288070eae0fd4b37865f243a3864228905927ba125c37d90cea92b505c43757d7910221e4be888832c1a0644beb82eb282e21ba9aac65d0c8e53eabebc883031221dc0c8901d10ea5184891945f10de4f4ca0b964f1c424ec472c8e4b10f6104cbe288070eae43e41fa865f243a4f7422886fd1c323ec426584972fad50663a2917aa9f31d2cbf157d1afa221e4441887f11a60714b34887b276221bc04a8093282e46fca9d888310f221fca7c886f012602548df808d13fe5f44b34887b2762505c509913f2832244c3fd880524b25e9c8b18acf15ba45b4589935517363aac5d8905322f222049eb8c2b078e32641e283c111a606ec0e2887528c23314a4a93d32c9e5f8c3a28bef1ec657f48af965d2e0e1fac54e941529ce2a4aafed5fd20d621ec07a912f008e5b8c0b3821d027e46ec54092eb25c141aeaba8a2325d659440558ec12b8157f65cd8acf18f23314b6b94912c26574ca318ba32b7e3fec60195fca92b21ec8298bb122be30ac43f946110ee0ed407b9385216e40249de8c031b1e352c05480b11fae3b0470b8a232bde00cc75697e3218e5c1c3a2874b02fe46ec5f78e2b2929570670b821d1e25539e2a993a6a9f3220c43c887f2fa259a443d93b127ae0f1c64c88d303760714567887528c25e9c6628b13216a57bc34a869729f2387ca738e14a9f321e4a0b886ea833220cbd38acf162621e4be8887f2cd221ec9d893d7078e326446981bb038a21d4662941929f257bca73941710dd53e6441887510f221fca0c93d310ee0ed45738e1d2f4e458c5678add22da2c4cbe8935517363aacb348bb110f6414c8bc93b111024f5c61583c71932234c0dd81c518f23314b0495ed2f4a13ec5f7886f15b25b5c5408f63011a0254a0b8aef2c2627fc8df953b01ee) (ReplayFast.packedGroup 6 0x5b7e0f9812d06ce03e417183b529fe4c3c0b39037277a01c401d953ca19f21cc43b83671af93a36a2d860d210d57a6a2f88491eb547566d49308a9ef47f4a8d57b990e6011c9c34ff190ea186c7f84f7fa4b20d9cb044f49a4ae3d22874c8710fd63972af0d72f1ccd436617190d29a9f2ec443d905322f14b269c592c8a9931a34a644d559aa235541bc90ba9aab35546a790d89f8b21dc1da8fc49e1b044c786571590e62a4c79093d69f035b5cb09512f959e5b5aa62d31129893f667ec88e91e115fc66cb8d932fe147ce91e8d4523e554cea7991f09f87182c30a888ea49b144440087e0af9757bca5083411fb55536aa68880ae9b1994a7d5751aea2395a881c87107f6440a93fc87b0cce202c93f4d7d90e640dc7808d7d2e9534b66968c16af4b5974bd2974c9c6707841e0835b1c6545de89f93c0a2e745cc8bb953717793fee56796d6a2af53c48ab5491a922284c751533981f25fba750c60f089620ec7505491acba4064a4893391ff621dc31697cb10fd3feeb2e94912672406480e818910ea144493b887eac1f11c4b0754e988e253a2be5c511203a533443a55fdaa9621fa9a3c87301f24d1aae3c8010a22571ab10d6212ba54b360c490f6a23b49647328ef0a03321e458990192ba55e9ea748874a7af2a74b055669ac26535480c8b10a14b42944405547a3c20b8c3eb549190ea2b3ca4895d32a8e062458854018e8a11aca004d4ba8a23e14bea51ef8c5a47ba6a2c62f24794cde4179336a5db062497655c190921afc4134de59bca2202842c8070d1a1f62a4acfd32ef535864408d6110f25254438887f11060f1c842887b10ea21e4a4a887f110635841e388710c3613eca1687eb2b82133485485692e7a543c6a288d303764ec443794171c3e352c9dc9668a10b1a34b8c8e06ab834f4cb2794149a9721dc1da80f72eb642dc8048d4b015202c40598ec1218e57026a2c87911060bb4175941710dd358643c88831ac20bb4175941710dd358643c9461292a21fc9b788771ac22202be8c68d28a221ec70f93b11c2543b63ab86610e05358643a93d310e2186c27d95a31bf650b4ac287eb099a593c7e98e151cba53e49aa8e19088a4f2c41994af1ac1525643f888310f2525414390ed2fa221e44419495050e35149e89085257632648298c0311c61b5c634888127ae457cbd39163159e2b748b6887528c23314589819105da54ec88e936f07620eb443b8ae5259a21bc8288af313fe45a4584961322de57f444197a722c62b3c56e916d10f20bb49b78ae515e621d443b905116122c4cb09916f11c6064488e83ad28be21bc8b481e10762076c96c93d32c9e54ec70f92bb1932414c6018c2b0dae31e466287571ed250647d88b9b17de46bca3191771ec6381c540965d15b25f2cae98ba31ff6559c926851508263f0cbe283f52a66052c0a1912f21c22a9c54982fd22ae32247c097152bc243a2a99cb9b25b231e4124824504be0a2c60b95331fda4e9495a80d5260549365cd875710ea21dcb278c03162621e47e994372f364d5433091fd249a1c0cade8f0f04c6097c5098f7f2f72322464593a5019e4da2bdcd5d32c26518c5d18ffb2ace5c54a998bf71cae5ee4b2894f6abfb2ec48bc95fd176221e40f081db25b227fc43a887727a62204b279053185631a4a308b1328ca47540f081db25b2516c8298c2b0a2a57a45f7828d05260a3c3a2844b1d1a5b4c86796df227e543c12283592b8957a65de8bd32a1231a44408c792bd2559c5d18c0f173646143a491eb07fa482496294131f3a12749c68c171832395c15c803301ae5aaa8eacfd3286e47543a293f10c963aec86751d597de57a45d18ba5173657843a491d5219e4c9c509913f2dc655d4511963f01560d7c85950eda82e21ba75dc6f51d7543a6b2d8bf69c0f201c9d48fd31fdd42164419495180630ac43c82871a8a4f4447186d718d222049eb915f2fa25e9c8b18acf15ba45b443a9461198a2c4c43d8baf100e1a343ab8f6928323ec45cd8bef235e3aac437808d012a22dca0b89ff1d3646fc8428e1f2a7644749b781db03c2517c1d883ad10ee2b94703940f20a24f4c57991791612584ca3190e9082610447e994372f3619848fe924d21da4b946d695fd174536b67b18bbd17a6559c6079185282631e48c68bb92bd257e464c8bf718165c4ca1f938b190232448ae8eb322b6406c6468c7d18da4c6460f93fd1cae36b49e250e98dae21ec3ab8fb110f24dbc43b887527a6284c615868d28322fbc5d797a722c62b3c56e916d16263da45cd8eab22f23d8c5728af320a22c24b099463177a2f4cab38c03181e4614a09880718f233148748f25286e3964a398fc32f8a2a04b2e848b15b22894be592e12ba65784bdc8ba323362fdcaf4919d18165c4c64c919f287e30849c593191902464cb6091a5182e30649fe828b0e4a36b49ce55fdabfa574aa4acc69110221e49eb97d111065e9c8b18acf15ba45b443a9461198a2c4ca4a8d1b1c42347417593b1042a4dbc43d8baf10ee2b9460188070d1a1d5c828958527a62bcc6158b091c2a3964b0994eb28e6104ca1e916f17365974be292a128c62b641fa8edb177a4f2464c91732ba62e8ca0c8bef2c2a305c60c93fd1f121c9471394df2bd15256a4a88792fa2220c92194952fa2220c43c97d726de0bb4a86886eafaf)) (q (ReplayFast.packedGroup 6 0x5cb2a2bc84d28ad3ab693a8eacaacf2f54ab3569597aa5a52a84cbd52a1145ce5e99694a8cb51948b957a5a8ca2efaa31d46322e53a46a318bbea9ab2c1ca6a55d3960e574a726ce4d15b943067268adea2c739348b1518ba3162b72b1dd18b15bd3ad68c59162a5c34b8475a4eb7a5c23ada758d2e115b553c6a788eb0a2bf53c48af4ea39d463ac28d8d1b110e54d569aa8e149afb35f443b544d8afe5132ba5d74b10e55e46bc88872a90304cca4054c5a98a21e2b6fd6df11053d266898f48ac8b591443c579baa3a5e6a74ece9d2c7544d689a88749ccb200473250cfa19e21da6f3c5311c16379c68c90c11d222042beed7dd10fd509ea1388729e8f3d1c4394f0d9e1a21e2a7cd4f910fd58de3ff9636a833506443f50ed8da243b2b07d60f10f14bb69768878a8ef2004a3b4f799b523de268bc23b1a2d49266ce9248a937526c43c51378d8244da797cd971e5d533ea678882adef5bdc4394fd99fb2220a719c2c91c655d263f6874b2e915f8ebf1887eae773664b9d4dc18d7a3702908c583242147566d091d4adff1a0436896fe9b0f3e6c6c38b9b10fe1d2434297e29b0f11c443f54d3953a5f64b0556c1952a393475796c11622534cb098d872f49597636d93d89f0345b47c04d1bac26534a7c0cf8129a53e6e7cd91711a362a0498e918b159e2b74b6b965d14263a8ab4bc51120513e6e68d8a81263a462c8b1916d159e2b7268dcd1b2316457c5098ea29a37346c8b18acf15ba45b475591712dae2c4c58888751f365a5c43f8dc30eae11c430684f72d0e2b9c5798b0915f62bf47ef85e323be21bc441818910fe540453f931d2e2a4bbc44051df90fe4ea427b847123be4214346954b0fca1fb485a873f111e37e43188f16ad2f5a5c5098ea29e2f53cca664f9b962621d443f858d14263a8c8af96972e2a11c49d491f10a921d5c43f868d10fe11c443a860d21c63e6c85a84951e2e510c40c9454a4eb3a8c8af57a595be2b6ca984f5d85c65d8a68dcd1b16223aac7ae918b22be284c7514d1b9a364c748c59163159e2b748b691712dae5e9493a4dc390ee2b948288d70a4bb031403680a6af4b284c75157d9ab4e5d5ca5c97d89a3721ec68d97a524ba2a0453f8dc31f32457a6e1c87f04721414af7971524d2582c54e8a9508e2220443a95432aa615442a9876d1b864e9ca79525da4ba2b7cb609171159e5b5abd2cb131d565e948b1916d159e2b7268dca811a36457c8c591632be24ffc43d8a7f022645acb8595f122d6346c8af918b22c644bcb4b8a7f15023ebcbc1975f10ee21bca80962f10e944be56f916d225e45c2b85c883078e4aea9ffd71515be45b48b8930b2dae2b4443f857f15021834439862d27fd5e968c5915f14263a8a7aed16322da2b3c56e525da316457c5098ea29f33284c75156c1a2c62b7c8b6516babe2346c8af918b10fe45ac43a96c12be258bc7cc516b90ee2b948b5917124ba5a5cb358874ac5f29fc08981df1eb24b3cbc488809f3357c468d915f2316220cb60887715ca45ac8b8925d10fe5a5cb358874a4bb2b7c579925cad8357c443d8d1b22be462c8b196c110fe21d45678add22da45c4b6b96972cd62b9c5798b091f325414b1795a703e63d6453f811303be06240ec83c1078a21fc437804708e23d7453f91312f4a5c741b780f91c2e07dc08991bb2e153d7643e87451d863b149ab8f5d06c64caabd2d6972f4a2202a1ec4712b0157c668d915f2316458c5898eab22da2b3c56e4d1b94263a8ab60d6c122be462c8b18d1b2d8208ecaf88b112ab621ba68dceab22da2b3c56e56c194263a8a8b5cae510ee458c8b5916d20a22b4456e55f1a2be462c8b18d1314fe49d456f916d1d5645c458895311a2e57c456d4d81a8a21f826bdcd7b1b0209126b6d6652c4545268a48d6ca3272ebc5dc961ca33b21fc3a484712fc551cebc38e169ccb399492c88732196230ca3b573190e6408c7239730a78b11dc9c0945126b937566de8dd4a63721cc40594b11ce638626b6cd6d263558ce43780472c65417e3f2905ea08b4bacb2890451ff936b6437808d03ea52b2776c86f011a4dca927c87302f2493a867c87303e6062409690ceae5f21cc1b780f9271a07f4023972ea49f21cc0fe924e9e5f36747978eeca83f21c410b8355283d429e01b8035214d436686c8882ab07560c44150838afe18248414dbd9b7a43e26ebc4071bad42ce71d84f71e054fa66448c8b0f820cd45538aa92eae555c95a88710ae249a4439561dac3a4fa4afc4f6d90de023476a8f6caaeb51742388f1ca3373f647c982e30749586eafc961b2a6e466ab55cf4b1a9541ee16a836d20f55d0ea659742a6f3062491088749c9f21d443f86971c9e40749e98e5f26f220bc4404e4f90de21fc80e8877031221e443a84712442393c4398f8b10e204649c6c873008e0dbc9a34e4f90f2393c30790f4a947087ca5152c59c2600bcb6d520990f21414a0457dd8ea65f72697c82f2c1934e669c8d2f25f147ae15d82b529253d1e0238f46adef045c6948d251a420d9cb7b540990f211c4a04536d88e24db2b6fc84d1e72426aa13d4b11216509a977d501025a07cc1e3808d03b221c497784f72dbe21c429f9778adbf540443892ef09ee04b40f983c7011a0764a2d88750fd6491c2b485392dbe3d2c8a8858b08ee181aae2d1311f7d) (q (ReplayFast.packedGroup 6 0x2a545099275153a3ebc860916320463e748a2887b0a9e22046f98fe30c5e4f4c6dd8fbd08e23e74ada97e51b62465c86757e5a7a656d4a2896ed0ec621bc81192772fca556cbb893b1062e560a8a2cc7906de4ec481797f91eea4c7cb9897411cae45146d885f50a0a14647e98b112cba2a04662959b2bca465cb71932705fe4fbc6448bef18d239a28a2cfbd24ee52f48a2955b1d36514496281d92fc65e1c0a08143250a3b046e74ff19cae307a68cc28705123ef493b8f5927664b12734cc2b1cd1373e70b82170489465e89f93da9d0f5cbc4374dbb8c1e21c428287eb099a36eca168e5d1d0e3f4c8cb8dcf1e6e20547058d189be722042a7902310ee37cc7de8ff10d1a46c46d8851927724fda7f8c54f204637cc43b8f9d272221ea6f9cdf31fe247844408fe30a9e183c43885050fd613348198f371b7639747078df5225537ce23888810a9e183c43e844b10761aec3a294751b724e0c26585b11be638427f8c54f10ee22048118ff10d1a55847de91b11b6214649dc93f6a3ff1a3428291b0aac35f3cab04ff18a9e21dc8118f9d10f63fc41448287272211c42a790230c1e3e74438959526224ce27f8c54f10f621dc44090231f3a4e44ab0d70f08e2183c43885050fd61334ac78dbb285a3974ab08ec91fe247fc21f8def292a3862ab0d561266e0e9288dd59f2a9141b660b82c118315f66a7097d92c293b965738ee510ed4d5e5cd9356ad532e8cab355a7ab4e5a02aebd5e52bae3ac2867c87b10de40bc18c96e2a39b0c3c18b8e66a6af461cbb7926d2bc5461e5cd8bb92ede57e48c395e29fc7153c8118f9d1fc60d2c1a2834d067e0f1c1df83c31cce3bc46ac887f24ee11c46d885050a321f443e9939f277221c4bf1887d27ee42d40b5928510f65adc9ab92d91d820e9c4408f0310ee4f4ca7d91fd1aa2091c01792f29fc73f8c8e6887e9fc721fc1718fe2a8775144bbad3551c313f8e7ce8fe310f60dacae6823908e25dd443e88810a9e408c30790272f8e4ca4a169277297a543c7ac943b219e4f4c9ed913f2d51433e43b90cf20da563cb768ec7076a446a7f1c2e31f3a3f8c438971927ee1b4472992771eb24a0c81184710d1a39e43ab83552eea21f4be788810a9e36ac1a3823d2b9a3bc474d9583297a42249ed8fcd081e21bcc06930723b2386471491bb2f0e6002c06c3b510ed36ae8bd92769fc711c4440854f20463e74282940b1f160d9c1718f752b9a433ca5e93d30c5e189c23887eb0a0a13343ab868d0c1e57f4a7c93db0e7e3f8c6d5857d0a595dd643f92d710f60b8cbba580b8da2394abefd5e52fbd6026af29670b00f0af499a4fe3911e35147f15805a02e586ab67c87123c63eb2708c87f0d7611c48398ec31c2244aabb2c0352ec94e4607c836f2bc156bead791a4acbb183c417965d27221b64b675567af4a559a772cacf24323b92c01cacf2bc54a6694c8ec89dcb5854bec94e09be311146f84db782f2431a9f0c7ff27c136e66dc8db71dc9600697e8edaab2f1334b664fe390663fc27dec1191f794d2e76d83509f7b044c93b523f86220c64af0508b9e1e422c91f9236a28f284c7518acf15b22bbc43a886f228e5a04bfed6512c614dee0c48d5aa05b21d42bf85dd22493c6e3628f1aaf4f4074bd34ff99b2a365c7fc5243952621cc902914d2485544ebd59512ac5f58bc63653e7a6165b5c9a08ad0aa93414cb2357df95de5852964d43f259144de2c591369d1721bc43b80711d155c5e1d883ad11193b5e76b8876ac0b1b5c43f56d18ffe5b42bf6d5ef235e4392a47c16d007e431aaf3c8012a8539266e18ad12dad41ae7ac94029d232e8c7484ee58c1e3b92983d30710e93a2e7459066af770f04bdd505983264c328bdc12d252955e65d29016a7934f2443d556f983e467c98c91a52f7b3a7c64097bca5e703e407a88771d8e4bca861c36f2ebd4f7675b95e325d657ea697cfcd1a5d47268e48882a10f21e478588cb210d5c1671d813310e25c1443950db99121efc6455057a0ae414c43d558d9b2254dca84566fa9e25c5454052abab36578a902ca932409371eaab95e2aacf591cab39537aa6e2ee2a73d6c711015f5e68b8e12a487579495c8eb0a2174964403887303fa03e401d95e0a9531a5ca549450a21b4434ae6910aa9bf133444057cd90e21fccbe6549d89ee38ec9a34d999b32366c2d19568aacb408c0fa907eaaa31e74aa854f1a9e2582cab2949d22ad5786af08872ac2b2b3c43a94e12ba6414457395e2a7931d5c6ea532b875e0ecc96c562fa6325e4c60f575f90e6011c0fb8d589f5f582c7498ea29abf49641b587dcabeb57d46af936aa25f085c8f590ccae1721dc8e094fea2d721cc0fb97b8a7ff21fc7c8919c9f8b06347e2537da3fa50ca88cd11910ea3f34266937c9ff34c543098ff8abe35d8443756a5ad4a21c2832d06524f93e66b1d930aa17707c40d480712175510e44183c726dd4a3630d928c9e2f455caf14df990fe1d5c36a90b4aa973c3c229886f10ee07d40c49008a10b21d4225883b2b214bbe40586670d61477e1b396ae9f032bbcb30529f8d1a4a7a751cea32c165594a4e959aa40b49d454e95652e2a2a04acd4fe79fce21f26c5c87114fe3c846c54fe78ca620ec7f39204a2cf459c7c04d1b9d6a58ec8b68dc31a353f7e75a963b22da4c2c68d572d8ed2) (ReplayFast.packedGroup 6 0x40528eacafd23aa2bea693cd291a4e538a6cfcd9f1b42415a6d4cda71b52415a7abcd1f1a42538a804d64720aa5aa28cec8830b1a5e228bed17d29e1485690a9334acd3113c21d96ca9ff758ec7fd9668a38f578c975914cab7350fc66295b8ac070b8cb01508b822a46626d9c6110fce4fea86bc4d9251d5a369f2968cacfb59f443d57f3afe6435ab9fc2e3204d35262f390faa21b21dc2bf84510bb244326fcc87f08ee37e269dd1e10ed63d6a91bc073237d35967ce92590aa65782b56d6852d5951fe44088710a0a1fac266977b28fd4b3643f92cd1b7235942bf94cd1b62412c6dc887f259a15fca668db110fe11c491b887b1eb20dbc2bf94cd025e34ec438966b1aca51349dc8695278244fca60906b10de3524b71821d2e7d4b3643f8471259a36cc84552cd9102183c6dc887f08e221dc96680f91aca21f48e3836f1102183c6dc887f08e221dc96680f9076a35947ce919d20123c3c7ab91e105c638dc2c594512aa621c469c95e12fce150c3ea4f5781f236e46b284710c1e434c2c68f570ed620bc369920d299a56cc4138e770a86515c43851c790f61a34be791c70b1a162cbcc90d9206634e47d28db12095471e43b80f910fe11c46dc860f1f3a43dca6691c70a8604bcbf3949f2e61422ea52887aa09721fc9dc93f69f4b41f47d281f32fcd38de2388db90c1e3e7487b94cd0a8604bc99c52ab90e229fc93692aaa7234e4443f874508e236e46b28e370b165144bf14e3790fe11c46dc8d651c6e44fc437860f1f3a412cad994cd21ee57bc34688710a8607dc6e6539190de4e4443f8881300203e41da81fd08e221f4845901d0afe16242c590d321b23b5c8df83091e06386c8cb96e2a72321dc43f93d30afe11c46dc860f1f3a43dc6b295b3299a59aca2681f710e236c4368923f27b64fdc89f96e2a11721fc440980108e221f46dc860f1f3a4b34ad9908b21b221c49c887ff2e614e469c8887aa1171d8c2388db90c1e3e7496690f71aca53348698e770a865dc288ad6712c2951cebaf9472ab33586c5fb4faf953a3eba86ac0730542435269cc113023241f2a4cd13120e15f7e57397dea2073ac474995e4a59b40749664e77822604b443894512aa5412e43f94cd1b6221fc2388d65273d57168db95c4b0031634b7652fd9e9a4144b30534590e214f49a256f1ade2385a781c7ff2e6222027a6d5e529a936ce6dc887f1aca11c430787451c6e1aec87293b7227e36cca2894f31da243dc7878f5929814e4643f858b299a14449c8519d83fa21ba6b2c5890a3253326dccdb90b12162c43f8d651f2246726b2cf9d2046153c6dc901d0b1a15fc43b8ddd11060ed407c968525f24c3c6b28f4d1e0604c408b942905c64bf42f885ef0b161624307980110ee38848259674b00353cc4379503300239dc43e88811d8e21dc07c910310de05e4a8194991c2d3d36781811710e203e443d96b51d8208e443e8f4d21b2087419e8e171a724e5aa4cd4991c2538367069598a3e72bbcbec4ddd9b7215fc43b80f90bde162c2c4854f2046183c7ce887f28a222047bf95e11bba21c298cd793234943d6afc9694ae8f42947e697469b7337cc6dc4dcda47e37327aacf551eb243d27f1c7e91fa61f5a6f9c87f0d0a4672743c34d1e0536e66dc9789110136e66dc8e870c5e189c6f98fe30a9e408c3078f9d10fe4fdcb8c84710d1a1d5c36897e329f2394c39f8ea924ee07241e083c51eea2204b989319206646c43fc8e4723e6223c718884529264454787908b1b0a3dca6dcc87b20a62ec4743886f0c5e37cc7f18c991736300c2a78a9522c6284c93a8a9d1f5e43048b690231f3a21fc615847127a622046dc96671b7633149348fbd2e5e5ffcbf7836f1eea03bc6e18e472002395c8b891791a3217d4282851916222a04ac096132b362fbca7a95e51ec6591ca6b917f181e56fcbe14d1990f64ec443f93d308e221bc3078ea924ee3464a5e81c307820f14962958128a25e1cbf18e17250a087410b91eb2dc6437416994c29d0f3f8c2a790231f3a21dc4408e8701f24c66b8c973120664964af04ff19fe24c62b98c87f27ee5c643688d369d0f21dc6f9854f20463e7443d9391267221c40e4850524ee21fabe0cba326ad4b2666292c89be737cc43f5713981e5c4c605917f2f81544e97b9512a9ab2b9c577980329a937ce4408df31b723a1cb988db10a324ee49fb5731910237cc7f193d31b723a1c8198fbd2e621d5c23886a52c5a36c428c93daae632ebc96b8bef10de414464c8b9b1806153c54a9163142649d454e8faf218245b48118f9d2c5a49643ff869f2fce5cc48008d5918f22f1c56794bd1cae03e456c96d715ca2bbc8b891752cc23d8ca7a917f2c8e303c61184710eae1a349e98c2b1cf24f6ca1f8cc5081e390495a922718d24e2ab33c82f2ccd40ce43887eb099a40cca5d876d2d9d36e6238887d10761aec3a28ea128ea36e49c14e878a9e3f8c4408df30c5e4f4c6dd8fbd24d221ec8298bb108e232645cd8c03152a458c5099275153a3ebc860916d20463e747438dc322e245e48a28c2b1a3236c42fa85050a324f949cf8b112cba2a045f79613198a566c7b194f52bca591ca6b8c0f2b7e46145fb971318160dbc98f92c12e823fc28a2c54f1fc622046f9862f27a636ec7de926910f6414c5d8886f20a211c464c8b9b1806)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x42ccad98ea70a0a21c43f583c72d6a21f49d8857f0c1a46dcb228ea927665ae47094ea7808e21dc2bf88710c1a0b8c1b397c70fd63d54b528ea701ea4ecc84c81f72d325ee2753c2e32f8e21c43f596a52d6a21f49d888770afe46dc7098ec700d65ae40fb8e9b288e3a9cbc68f0f0c5a14cc81e56b98afe21c430693412132408c75355b390fe4d1443b857f10e256cc43f887b10e21414a4b87572d7217dc24c95fcad7321c4282857f24ed3a9e43896b510fa0b2c0238239099a183485396a52f6a3a9cb5c8ed504ee36da859c12d268a21dc43f88710afe38ec93b534590e218348cb82e310de46dc1b380f903fa4d1402396b5294642cc43e91312cea384c9c69767222e15a47d55345a32e0d9c17183b501f24ef481b886f1e0221c4266860d236e21fc9a2887f10f61d5c8cb82e306ce3c0499383b510e21334306886f025240e42bf94810b8216d42e190731ae64c9c898948d10f935ceb3a8d731ade523443e8ee705960dfcb7d8e96a073465c437834d207221fa9a2d3451f260f1c85e857f268235749a4902d07220dfc8e08e211ade5a9c86f8d5110fa0a5cba1502d80e215fc1da80f910e2133430696f50bba40b47f9887d1f9a5af41438ec71d06445c74a8226a17b0b8c1b38f01206e0ed407c93bd268a0f1c43d8757264e07f443884cd0c1a46dc85e901d07220dfc8e08d691a8e3534a9591252e8535a69a491ad0a9e4a7a9a4d3491aba385a85ec36705c60ed407c93bd206e07f443890bd1afa5a146b484f71c2e00ec0b385690fd65a9274ace951d014d1643d8757264e07f41da80f910e2133430691b706ce1fac3469345269235748ff8e1721f2389403887cb29fe21c430682e3238235ccb87947ea9ff5bd4a7f902d0afe599c86c887ca68b21ec9a2929e9dcf466c7e68ff2a0e7170c2e082e306ce3c04993948d20e540e6438860d05c60d9c7808e3b08e240e4ac7858d01f23b9ca819004a32f21fcc008883232e1d8c43795c5022e5cfc1e3968d10fe600444191972b8a5cfc1e383bf0786045c437804706d603e4b97976722063d2c288816910fa20ecb5a91d71afe4cec9b5968328b607f41da80f9022e563ca5297af2d595a3643b95b52d1a15fcb9f83c710fe00d4023823906d60b2c9d893510c1e5ed48fe93c52d0e4fe4af890f72dee1f4c28d80f520463b549dc939322ee39aab46c87d23ae4ed4a52968d28a241f4b5890cea78b11e49dc93c4ab8b465c4378047236e1d8c1b5887f3002220c438860d099a5ad443e82cb2762571443b857f10a6592428287eb292e48b488688712d6a21f430685050fd621dc2bf8f55025a59d41a194812682408cb74510da21a51fc8e88fcd214a47f4a8d833f23de11e423b965926aa38648fa902324c947be2bf96b510fa18348f793f92eda5ee4979977eab8b600444188712d6a21f49d882e3288644c4b3a938d26825712b21c3c72c8535fe43f86bb2a0207f40238355006a08e41b594a520fa35fc8dd8ed500e252b4846904d2f623b143e38de52075475eb2c91d6a20707f402391b7006a08e41b582cb26a25ed4b9c8fcf042a09d413980f322065abca49806d057e4482ba3d747215d57168db88712d6a21f416584cd0c1a08e4c00888310ee57143b187eb0a0a429c85497b51ab20f1c8e18f4b0a724934b2c907e9ab321c430684cd0fd6141485487633002220c6ac8f4b100214e492691512cb2162c8f84d5990e2183426687eb0a0a42a40fe80472d6a21f41b596a11ab23e1c76381792e1e385c712947ea38708e443e82cb10ee44c40fe95c5008e46dc1b596a11ab23b1c7098215238643c499156e9859608e4996885310e2133485390a9245a091c9cb91fd04ee4294b5c87ad23a205cc90e84512dd24be2839d1b710fa3b1cae285b52e1e3fca878d0f110ed465e43f9801110621ec3ab919710e200d4839887d0ec64e4434683c71bf221bc6c28f0310a64894429857f10f6199c3ab862d09c246ac40587a726aa36f43d79448a44b5bdc3ff834b244a5ce47fb87af21ad3c0e8db887b0d1a0b2c01a81170cce1d5c43b80f9076a07f48988fcf031a5a1499f8f0324fe3d0c9dc8e151fc244ec9914f0390ee0ed407c81fd2d0a45947818f9d26463f848754d8590de21fc8cb8871022e3d2cada8d84a72321fcc00888305c60d5443d87572ec64e447744d8590f621dc8b28f9d2da141ce43d887f0d7641ca8cbc87f281621ea781c367042a085cb3a974a9bcb47f46f2573190f61f343e990f90cc2394aa4fc877031203e40f9836f0226011caad8ed92e3a5ab27c0c87715ca41447c04ed188d23b427d2c471273e56029b6c74526d9451ebf39146a3b75e1c70951f380824a0a8efc03b23bd478e281925aa2c7458c8b68acf1c995a9e89296a70b6a478c84c4dc79b8e544279ec3531e79440e1b58117293203ccbb34fcfa2620b2c76d8fcf1c25589e5729626a2fb457c54e917d229a440c8f95519910220eca8c91d123b540ce70a91e324b5515ea70914d2ca25a56bf39630a27b384c7df80e32279485634a969a9de73bcc76054b9a4da52e490a5537a2e654dcb4a57e7944a12c45114d39a80e436c4474e3785da54ea9cfc5890a3249da7fcc87f08961d147fc939ea0af00ec7ba4da1975e21ecacf9008a91f3b04a478e16ad0f1444b43561d974a2ee4b0e5015a0aa) (ReplayFast.packedGroup 6 0x53366018c792dbb302c8b6943f2a3e4644b1796dcaf9b21ec8cb886f1e9e21dc438888110fe5f34284850127a6487abe6d19710de3d3c438888110f207dc04694771dea516c26697cca8ef465c43c812f10f621dc4378f4f10e222043f584cd10fe3fd43b7876d27a63eb2bc5c8710fd6133453f8a132b364f4c9748e4b1529422e050908b2781530615a82bb111953f638694fd227e5302ae1c8710fde5b8427d850910ee214c95384cd2dfe570cbc595a924b251dc2298ef11c8e5334b31524b982e306415c82c12495425e9568d7cac5f31e46488c931912322c9358c7d066e58ba9bfd5bf26fd465e8cb8880a63f0dbc98f4f11a3763c4470b54c19e1e53028c7d18f1e7d3a4e74993d6a62f3cb479f537f97ee572ab6ed6ab2db946f67968eb2ab97460c605941322da572ab49cea31d263ab2ae5d18d287e572a6a5d01b1e5956e68bf923b282656e2b6eceb320263cb26d9cc6d1b6541565d7887b22f24154a31518fa026456a8d3d1a7191d3a7e74f918ea93f3a7c641538ba716463a6d9d38b190545b66088c24a307303c8c14eb59d6a45b28caccc323294576661915ca2b7330c8ad56ab998a465268bccc522b93cb6662915aa8e7024ca39572d8b125cb2818d0311e595d1e7f49746ae9b5d3470a5551a8be5542768c58b1da143468688872abaf3a8caeb56678b0a599a772cee510e94dee9bd8876ab2f186cacb5339a67221ca906c46b24194dde9bb8878a187430c4394d999b3221e27a4c0931e91478e23691e29e7b0efc79e539fa73e21e285dd0bb10ed3f167e28876a5c33ac49704f799b463de2689cd131a2d446e88d8da09d6353c47585033a62a40ca845d13f1cd5582e8fe91b29d5b3ab4b055737842a5caab5dd3af06de5aec0779266aa673d8c8c05329808246faab5d56b17ed528e17594a2aa270cd43e083372a255af615396bca1a3044407a90d0ada35b4443d4e2da04607cc83e51979be6465a83dc3b103fe41ea86dc1711de1501ea0390db1c5a4e9290fd3b9243e3852a66c871080a485a8cbc87f232e4674a6693292d2e21eca99973708f211dc437908b2d565bcab9bd19710fe5334994973710fa36cc41d9533006a5a5c43d851110ee21bc0fe80472116527c3b196dd1e962004ae394592d163cdc6a5858b1cda110cb498f0f237a4dfc99d913f1d8a56948d7873d2e5647f498b9096a93f5a5c43d804710ee07f4a998511233a0ed4a4f907d0a921544b0486950d2e53cca5e94511c3a5c72b79c04710ee07f4b8e8d6b90ee03e46b5571dae3a5bcab9bc2cb2a6600d4b4b887b0a2221dc8ce886f03fa011c84591312e6e5bcc3b196dd1e96579cae394590fd65cac6a582150b165a3cb49860f23da3d54a5656f390ee493c07c83b506de04440c696acaa67144443887eb2d4a14fc29c87dd2c121db43b786972cb254ca994d4cd2652141443896f310ee5cbc43756f3a652146c43f851927724fdc43d4f2da1a23cb492c96f2a6534ca4437524fa37e528c709532990fe533443b93290d1a21ecb97887f299a4ca4af786950d2e1a3443887eb2d4a53cc3068f5510f6011c43b81fd01f20dbc865924f02e652b4b7c5329a32e21fcb0494cd233a11c430797e30932123c24a93292eca21bc43f84712fc646bc43b80f924b207f4b978d651cca21ecbe29545273e412aaa2c877076a03e408981f3031235f4ba595451af5533643f966b232e53342828a81263a3abcb1d851b0a3252ec08c8a9524d221fc2bf9667198a2e6c7cd847127a6560482593db10de284c5f7887b176244fc9c680472b36414c1b791792dc6370c98f95e51ec6087476a8f8120d62c44a6b93df10de2e6c64c804706de21fc615939f24ee3ef47d2960f0a364c7c5f7902320965aa480095bf1cae300c5fb9712a99b52ec2bf887f232e11c430793d3299a3ef484196931bba18bc9b1868d28a221eca5e8e47205d4d8e43f93d329f25f8c24c873f092a5f147e987d70fc64d8c97d923d267620cc2d854bb90fe21c443794bb008e141430693290afe0dbca04847127a6533424c95cd2dde5f8aa04c87f10e2183428293290afe4f4ca0494cd285a124c7e98e77297a16cc74b54bb90fe465c43885050fd6133443d868d1fea52ec6fc876d2d9d465e8ce886f236e465c1b382e3268a045cbb180472e364d14bb1886f008e08e443f8355006a0d9cb9f87d30fa2146428d93b908e24f649e093751ca65adc9fa571b90ee03e41da81fd2e36528c8e096acae7f4d14bb1973f078e15fc93b887eaec7465c43f934505c621bc8db836710f61d5c3468df92ec60f0c1df8f012ec621fc9a2887b0d1a37e43ab92cd06961f4472985190a365e6c3688e7b23f13c0643b8f0101f20ed499393bd22ca5cc4b858e211a3a3f3c43e929f2b6e152c89e516586ce0b8c43b80f9076a4ef4780932703fa0d5408b91b72e96459496896c9031e06348e08f9d02de351c6a68edb1ade43ac8599120a27b1624a5e570b90ee07f41da80f9022e0d9cb8591c100e201ccb56913d26c142ce1409034a3f347f48fc5731a3d2150c2a28f24a59b15fcbb183c724ee21fabb1d19710fe4d1408b835510f60b8c3468df90eae21bc8db83672ec608f49669731216621fc9a2857f10de46dc17183552ec608f4b219276a16721dc78081fd23824c9c94f8d7ca68b21bc438934510ee)) (q (ReplayFast.packedGroup 6 0x344e7d691972a7a21fc43c886f011a07dc77580471e9e21c46898f33232e21bc7a78871224e1fac4404f339e663cec43b512791023eb4a9e919710de3d3c43c808d03ee21fc097812d1dd621c4893887703123a3435d84cd0ec64fec3ee905f0ffa40ac77d54c590621ddc95795c0a24f54f4437919710f2344c7a7887f1f5a3bac02388711e774a9c35d919710f221bc0fb808d27a6514484597431e76449a6bcc86f03ee500c833913f1af13bee3d087a329f940ae438902b0c2e3bec8544eeba32e21e4a9e8d1306de3bac437804703ee0234a6288d3078a0f04a5191971f5a21bc7a78871210a2202a51c8771ad64c3c07c8dad29460ed48df903726225aec93382770062431c77a8d8f24f553168cb886f1e9e21e4046953d298a3eb443890851101531643c88771ad60624a5194c4ae8757b496f941aaa7b21ec43f8fad0d764fda81bc0f9076a40dc9de953cab972fe4ae557a98cce1d5cbd455b18bae56c281fd173207e54daa08cd912b1a40fe81f9410a36f31a4a664eeb90de023416980cb28053eb64408fad232e21e4437808d10fa07dc77583c7246a21fc7a7812d1e6621dc80e8ef5236e3a6c76397429f5b21f48cb886f1e9e21c443c81f7011a21fc44084cd0fd63eb4417876b1aee42bc8fe966710ee06247fa92011dea3dacbdd83c5071e0e241c98381254a425cb26887b2806419cb758849227e3c3c2c885951dee3b2284bc877031221bc0fb80f9212e21ec933940305a63ae27d6c8811f5a1d8c8cb951710de3d3c43887eb10fe491c4408fad10de21f4a8b9131232e3d3c43887eb10f204bc9889637276221ea923d79d29924e3443d4ec9a8a248aa84bc7eb0d1a598c84b4ff5a2621dac8cb8f4f10e21fac43c812f25624c447fa946d0d2a21ec95796ed29453eb6a8b80f9232e21bc7a7887111021fac43c81f7011a3eb477a8ec9008e4e341b7816709f6491a764d19710de3d3c7d68879011a21fc0fb8ef510e2220443d868d0eae3b24284850127724f02923c569248d3b263f58d831fea1dbc1fd97da9f5b545c437887d2262465c43c8f4f10e222043f584cd025e049c0959311249e388443d8ff50ede5c647d6551790de545c02388811d921d8c7d491971626284c93a8f4f14fe3a8cb1d8dc32c26346c43887eb099a31a443f8c9917de21f443c81f7011a300ca3b8ef528b62b3c56c94d728ca3d8cbce94c918562ec488d97f911021d8c43887eb099a1a1473795c2aff356fc1658d1317ee572c9d897f92fae3b1c70e806b2f425df4ba35477a32e21bc7a7887110ee3b2495388810fd621fc43c812f2dc24f4ca2857f3aefa34bc857551791023b243b1919710de3d3c43b88710fd621fc43c81f710f61ffcb1b95172a82142443d87ff0d1a21c495388532da2199c3ab93b91f3a3754bf98f749d93465c43c8ec918560f041e288d310de51dc0238c791626284c93a8f4f14fe3a8cb1d8dc32c26346c634888119322fbc43e81f7011a300c80b8ef5025e049c0958ec725d2465c43c886f03ee023480b8ef5025e3d3c43888810fd6133497352e997364ec4a3193111ec63874bc38acf15b2535cb5492e917ee572c64495eb2c224ebc13b803102ea431a974c8710fd6133453f8ea315b2535cadf8ff525d23f4a80bcc03232e21e47648c2b07820f1443f947706de31e45898a1324ea21bc7a78a7f1d4658ec6e1961310ee414468d8ae518d2220464c8bef10e206dc0ee8acf15b2535ca328f632bd6405ca3b950b10fd405e5cd905317465aa48c195cb28262fdc8c695bf2bf25aacb3190171e7e2a54baf95111e5a4aac8099793290557ae437808d19124e949d782d32805542e342919710de3d3c43c808d0142542c89f9402a9835304af54ec9a32e21bc43c808d03ee51dc43e8ec9232e21bc7a7887903ee51dc43b887111021fac43e8d1327623a6c9d6812f024e360c7638d2f09264ada764cef5224e04ac9d88e9aaf832e6cbe057439c420294a2d88710fd6133443e93d32e86409476484931b0551de5f791971626284c93a886f1e9e29fc751963b1b86584c5d7887903ee0234a3b8ef5159e2b64a6b911b03c6480468d90551ec621ec63c887720a22b94634888110fe326443e88711806460cbe683c51856504c9ab887b0eae1a34a85535797362e8cb318a952b364d5c5fb8c0b2b9645b47f693e9274a50fc92595e327d6547cb8e57cd97de465c5898a1324ea21bc7a78a7f1d4658ec6e19613175e21e40fb9477159e2b64a6b911b1a3641547b18c03230621ec572887710e222043f58c6910fe326443e93ad03225f345cd8ba32dba465c4378f4f10f207dc04694771dea4eb480e887f10f61d5ca2d887111021fac266887d1d92124c24a84811b06142428093b91f615b76b6e8ec71856386ca0994cd17ee4d5cacd93d3152a3f4ca8b56dda32e21bc7a7887903ee0234a3b8ef510fa0b2c43f887b0d1a21dc44088712dba142428093b9014a4f4c8808e151fa6582ab6ed1971626284c4378f4f14fe3a8c43c81f7011a51dc77a8acf15b2535cbe68b9b174621f416593ad17de49d4b1d8dc32c262ebc88d8d1b20aa3d8c601918310f631e4572887718d2220443f8c9910e230aca0996dd0d1a5e2c052876d0da24d348d956dda6ae2fdcb6e571d9ec254448c895af1edd598e27d9028aa175cec9e0950b2771) (ReplayFast.packedGroup 6 0x57e48db88809d6f2a044ff8eb71a6a4bac89355fbab0a57ea71fca81142627fc5498d351b4e38fa7c8d1a129b557ee7e993549e7351842388fa0a6fb4df470957fd8ed65c22a6ad6ab20264c5a78bd2691e2d411e601909bad5235e4b72cbf72dc93eb684f8d79287e39047d650919106424484d566195ce2bbcb30904729a9368e57389ff150253c456c8aef10ee21c4a7096211d463a946d197fca28f284c57389ff22ae2b3caf18877228e3a728aed19f22b95b7e42696df1e72424649d9090a32b4c449c6522b981635e484f9413287e547c8c8922b2329367e7ab8d9f2569369e509886f2eae369a970c9ff25c1515e4ff945722294b8697095fb2229533e7588aee9b2b455c9348b1330065442b3bc50d2ced423e44186d3105e423c6ca94cf0b2216549578f9126b21bfc9e0521b90f2518490d5281a50255d2be9c12f02265f4ab7ecf612dfa3a62948cd2f2521477e1da81fd01f20d9cb42930f277a477c81b5201a486535a7fad2eb21263f2cadc50d5ac1a4354a01527b888a4442933d511208e5992b5dd6bb10f14b8688a8f21208e2a04970518f8226463ab5dd41703ee482aa75d58527a653ac90f54a3991a469496a93a4a48727fcb3792432bca57ee5128a2325d612acafd4efb874e0ebc7ec53fb90e24094be94f3b90f218b4b07528da51a21c279ac43f1e69449e0fb836f2ca23c42be9d7d310e158963a486852c4a5f8ab72d23b181650fc7209710a80746fc869574398d25332b88cf612c564644b558f3f1e5a404c634922aac4b11aca0a4e99a3423a6284fd67f22d935e66019182a9fb2a4c8ab4d2980824d1abdece412f79477e68f91de9a4b34946948f10a05721dc07c81f3076a5a12b2ac0ef2ca9391643d821f046e3912b7cd6f910f55a7643d886f008e5b8c99e969ca2b7184c28293f8acab595486555d38da24092751cea315b227fc57794e12ba647548ad4d5f9cae56e27cac61308e23e54a2850ad8f0621fc72f846f2741454e8c58eb49f1f3e148314d9590fe36546c9846f1f1d52de4ff8f61296e424c8a95551aa222a4caa888729a6b2a4c43988711502455c95c54dda0a63642956c87f0d764fdaabfd57f1c31519e43f86bb0e8a3ec4437945d2cd956be7b0922b18da46f463e94db234e3d5cad752b9abc64ae49ee5791a8ea3862aa8c87114fe3c8478b4d33ac3a2fdaa13c873100e13eca134da7aca245229eec9ff2bc6494475b93dd1b4e3ff2a4fcc6f293d424eb2897e72ea148ae6488fa92c5d3cc6403876b0d1a1fac79853c38fd613ec3ee5015975e21ec80a900aaa534e2c8c88fa918f1456e7fe8eb69a5734ac76352cf90fe1b4c9fb509da3223dbab37d15f2cdd3d9e01a8f669aef430498556e1adc2220c440876b105e465c43c8d7703be044c84e92cf011a21ba8aed4b718da31f4649915d1e7e456c80d8c8d234e54a4b08518f82da415e0fb90569aef5b844418881105e35dc8f0909d2dc2220c8c785950b22514443f518fa31e21c444087eb1aee47848cb8879256203e40f996e1110620bc26690af27860dbc84e901d0b0a165491593ad1b2e1b641a49415299e424cab68d332d0a554410e9790a457478480e8595275a0d24915518fadc2220c440882f1aee478443b858521395e3eacf9410a78721ec43f868d2dc24f0c44153cd91024f34325978e9aef5b846bb944f10fd35deb7088831aee1b4c43f4d77adc2220c440882f10e213346bb91fd0ed61fac857918f232e21e4a6791c928ce517c80e85950b2221dc0f980f9275a42dcb42887f28a24ab49de832329ba48cc27d8fdb1e6234d41a5833f0a7e40d485683ff2551417e3b596c69b8f5eac6e357ff83ee5ffa7d9d1fd110213344178fb2a31f465c43c812f025a21c4b70888310fe2204a29c76b2f12514cb63544f91061b4c3bb944ea32b46548c757a98d765ea2864c35921914a8e95792a2af53214cbd457698fd65da2a77c4fb29dd4b8697094e09d273a4ca784f339932404abb9c68d2ee53fa67968c9120354f1e9eb93c6a6ff2e6cb54937ea9a72b9c7cc94d31ae14036440876d2019422ea8f8c91237b406c8de579d87fe360aa6dd2b52ea2536a7a7cc6924c546f668b91bc9f5b31a4a66553da49238628dbcc03223648eca1f8e4117ee46da775d61101ba4e92689c2e32f1935f692c88071af95bd6a07807103625bd2a73d1e129cd5b868cb886f2dc2344c775953d1f5a22047a7887910ee0f1c43887eb0ec65e749c64fada32e21fc775886f1e9e21c49538fad27a651427d6d19710de21e40fb808d2dc23bd443f8fad0d7654f4023908aadc3465c4378f4f1dd6344c43c83c7025e3eb4b70888110e213343f587630fba1e647f456e1a32e21e4b708f33025e2204af7953d232e21e443b8dad1f5a344c43f86bb07820f1c775886f008e3d3c438808d099a1fac3b187dd20be357c3fe9423205653f46bc909f2c4a0324057932b9d824cac9bd54238e861874a1156e1a32e21bc7a788711dd6344c43c83c7025e5b843f588809e673bac8cb886f1e9e21c4953887f1e664f4ca284f33a32e21bc7a788711e665c443f78eeb254e21e40978fad1a2621fc35d83c72a7a02349e993c12e864b7c89f87792e9a500c3ea91fd01460274b72824704a20912799d19710de3d3c43c8d1310fe3bac43892a7025e0f1cb7093d328a1))) (q (q (ReplayFast.packedGroup 6 0x2a54749963b1d6a37dc828887d209e300c6f4887b20a62ec45f68c792e5e2b946e18acf210a45c456c8a8122f23e045778f171ec653d4b40917f2c8e5b926ecc871285a186c3f584cd2b523f4c70a929d0b6249246ec56e5ab7e5b92ab7cdf710fa21d4a1ec87910fe4e7ca1e557390fa1d1435d84712b1255caa25c3c71e7621fa9cdc831215a5072751d5ed25be5052a1ed43d10fd4a1e43984fb09924eec2b09023241643a2abfd57f10f9534617192bca77f21f441d86c5277d4b865678a8129e22b6443892e110e958f6aba916928b6377e3a2887508964f2cb6995891bbd589ebaa9044aacf21cc9348da12ace5cbcb138ba4abbf2e6caef4d9f9f3a3c928c0cc032d52460463c91271b3e56e26f4d2ad10f94d66a9f9359257537de6fb8874a8c3518443f868d283137dea9f8df710f237a443d946720a62ec48af8acf22a6462c43e904f16262b9c5f68c792c7a0f1c64c887f1856284c35d874529a2220441d8fe728ea4d7c5cd92871d563ab48bc8c032c263d8ca7a917f2c8e48eca1f8e412e22302c5fb95bf1b463a8c27d87eb14fe425caad939b2de6512a77fc61b0e8a3bfaa25d4e12cde4862a68c87d2a7e37dc43c8de910f6519cb1e887f0e8a1aec5098c2b078e32648298bb122be2b3c8a9918b0896413c5898ae710ee2fb463c883129a24d7c70192871d5a584c601916f1a9e3d8c8bf88811fce192c5cd94f52c8e48eca1f8e41289621c46d1955b2b7e5bcc5fb8e3f1816588cab7544b8ed613ec3f5946d2481519e43b81f510e64e349458d6b024e493ab1ec87d142621fc3a286bb185637a4567904f1bee2fb4b1e888110763f9ca3a935f250e519c6018bb110f6414c589915f22a62e6c75591791ec645fc8c58ead2c2621dc43c81f515ce54fcaad90612de6512c549966f19322b6457794571cd9519e438861b09f61fac77f563d90fa21fc3a286bb089637dc43b953f1062534487788810c9658f443f88310e8a1aec43c81892436519cbf186f70d2e4a8ab1ed63d10e137a6956887cac7b50b49205315a62a58f26fbcdf710f621f496b887e9bef54fc43b83b510fa37dc438861310fe11c435d87451bd20dbc07c81fd008e5274a52955d276e1a5cac78ec52bde50a498796851e1e49c443a8ed1035e4db4a799255224937a66fb887110e613dc43e887f0e8a1aec3098875110247a6438887d0fd620ec77f4e6dab7e46da6fbc88110fe11c443e86bb0e8a439476188772e5e21d4307844b10764db4ac48fb91bee36bcab986f929e6132c73685b123d238546f494bcacb72e8cc028a1315ce21dc4ff915727ba596ca88969524cd59365738aef2c9a21daa9fd53f10e93f0e2888fc32b4143ce10f8e12a5ff1f8c97f5033aa3a40ca97fc7fb1b013bf6437887700e2419c6a98eceaa7f54fc8ce8880a86310fc2d351b98e7e34e284bc61b212d3bfe43e844b1ce23f4476f54c1842e5302a25d44b257954fea9f88749daf0874b714e4590ee07d4439938d25160dbc02380f9024e391476b8e12aa7f54fc44088830d7e3bfc43f91b928623bf42ca93c125be385437f92feadb35b648794ead90ee27fc8af8f991d5a5944b49564d9b463c84a2b51c795ce21dcabb8e17238e5442a16c8710c3650b277ec8830ed63bf2a9fc875110621fc3698881212220bc437953f10f6414c5d8964d18d239ac6158bef162631e44ff915f0ed65e2496e901d0b2a16445098847108251449e08753180655b454094f11f323f7cb0991791ec63a946348c2b10fe220c3698881105e4b74bc485950b2251449e08c030dee30645f7953f176221ec8298b1322be424443e8e6b2c9a21bc80e8847108255b454094f11fbe45e47b1917f28263e64b09887114262b9c43c8c792f5e3adc43f88830ed6423a75bcb9b2f7e53d4abb9647247650fca8f9191159e368c75b95bf2a222fdcb118c0b22b93a9664c8fdb2ffa1f8c3f38b9b1f2e50d4a7a8ea52c8e5f7caed556d90fe1b4c9e0875310f65c34417876b2ada21e40fa861b099a1fac27d8fb32e923d142968fdb2b2e42a4a87823906aa5ebc12392852fc6518490d8e8b06925d6c7eb553fa59e220ab26cc69110239ac441887f0da630ac5f78b1310f231e48af8873152a03e4749963b1d6a593443d8bb120a621bc9c6972f22d604bc4388a7f18063264a9f87eb22ae1dac5cd92b128da3aac34a91792dbe3d8c7cc961329ea591c9158bf71dca56fab26d2cf11055b7eb6f88829cd7220c43b887f0da622048488874a06321ec43996e3043e011c0fb92b12ffe505c8188d319a6239aa8cad19510e53ab657389ff22be3e646b896951d59415e439817920ad40c643981f728a24ac4861969ca92721cc60c92d520da1bcca499030a123220c42685852121576eaed922aa573544450992b8a4070fec90155f7910621fc363876b1dfe57dc94b964d274141962b1856720c949ae6448c8b24d6544ab49d6932cdd5936325967aa57b08e495e51f3812a47ca84bc56508025f82b2dcf571b4e596a952c87302265ffca0b92c4af1f21ec5d7978ea85b1424a164f358c36101c3a48f34af77136442987af0ffe1d8c9475305888a4c1278bc873152a3c5a936d75524da4112bf3d3fd1ec138fe5098d3515262a0443889ff1c7e5f9c9335359822e21ccb82908110fd3ade69a8113008e3ada893cba31772) (ReplayFast.packedGroup 6 0x35f643896c110e6044c0fb953f10fe1a341e388d32c123dfc6be953f2d8221fc346887110e6463c0fb81131efe400c3ab93c113fe457c54094f12c7649a454a91572bca54c475a8d371626584c8b78c2b078e32641e283c111a621d4ac692d32e5e31a45d79055159e4454bc7959f2e32395c36892ad17de40246bc96f508de59ec5098fd31fc656a4a158b9b09a62e8c822961f2edd563643a90512a7e5b0443f868d10e221cc8c781f702263dfc8018757278227fc8af8a8129e258ec9348a9522ae5794a988eb51a6e2c4cb09916f2f9e30ac1e38c9911a631e457294d728ca438ca2e846f08d636545098fd31fc62b3c5d28b9b2f4a5634c02903f1af23c6c5f78bf71cae1b44bed909f2b5250aca1f8e4709a63904b8895e1208a468402390149afb21dc6b58d7d26524d1ab7acc2b2e5e2ebc5f78873200654fc1da816b2dea395c43f875718f24cc45cd8ba3177257e482356f5adea538abb7d76f17ee427ca1f95c89e37112c41d8f1aa1c721c4439918f10fe54fc9cd81f70226400c3ab8c2b2662438c7218b9b250a420c5d793b1008e5ffc95294171de251cc786821704e2050c0a08244a10721c4439918f1cae457c54094f12c7649a454a91572bca54c458996131d6a45bca6b946517de3d8c5d18ae518f22b3c78b976f1806426aae4cc7928265c44a8f91a1232249acae44d3790e25b04439811303ee54fc43f868d078e21d4307971927ee1b447298d371efe420c8d8934700823fcc6b591bf2b1d420e43a88732a7e5b0443f868d2e324fdc3688e5308e253e41e38d3710061fe4bf1873f0c1e21dc2bf90832f0a51344478db910663a5a7f9c7f910065c6443f93f70da2394c34684712fc61cfca7c860f0afe420cbc2888f10663a5e43f868d2fc63a5c7f98491098a5f14bed56c1910221fca9f887908e221d4b6093df10ee477c43d949b2fc61cfc9cf919b1ff22fbc28893770c5218c493b858b0c1e5594bd394f91be630ac50983b516221fac69c90972a8e5d6cb478f21159e31a4756568f8fd61444a1696a50a6e4712756cc79176221ec8298b9b13fe457c8a98eab22f23d8c9cd918b1d5a584ca7a96471af2504c8c6953f27625a3c549966f15b25934adf8bf7213e50fca8f8c9129aa345c64c8f3f2f5e5efc79691c72036588c7c8565baa9e58242a693a6a3bf466c43a96c110f21444403887f293649dc9d4858b238a22028cdc881233621ec8298b1110ea54fcb6093df22be2a04a78963b2616584c7ef8d4f176221dc9cd88791be62e6ca7a8d9110fe11c4a4d97e30e8a2fbcb238d790a2241f431486310e7e183cab297a729f230ac9d8887114262b9c69c968f1526455c9218aef2c4256fc5fb909f287e31e46349413231a547c6488d171e7e3cb4567901b1c7e3234b118c7d1d3231b2b47c87b10ee0ed46b580f906de011c2a8968f2d5a5ebcb04519b962221d4a9f96c127be27fc8af8a8129e258ec98596131fbe21c443c8511142621dc1da8ae7273631e440397cf10fe30aca4d939f08e25e9c83e86310c522204634960905c60d2c19f919b23be2b3c5498e3f1b462e94a3297a528224ab46f987572fb653e4bf18bef173655eca3c8413250a1cfcb54965b0916091c82497451a7235e45fb8a250536197ca09909f182e300cbd595d9231a50fc605900b2a3e3d84b17919f18da345c8d28c7d1e7e469c6a556c190f221d443996c10a0a37dc43c96c10a0a21d4439887f0d1a4e7cbed960f26ed37de43d804710fe48249cf847124ee4ddc43b976d0b1636e4743945123c6553c440560f9b72478ab60d15f10e62a54749963b10ea21e43078b112a7e4e6c63c887115025b0493491572bca54c4b09960f110221e46fb85190a3640dab07c87b1762353c829972f06de011c601887729ae15fcacf8d9110fe30ac6f9943d27a64e7c238960f24ee3ef49f295f12fc6408c28d900120064a149ed8e57227e5b8c993888110e621ec1b78ef117de56fc5cd8fd3213632641a583c3067e34fca7d8f8323fa09cc12394c3005e4bcc6a85037afb621fa6fbc8731bee21dc07c81fd2a7e0ed46b5887110ea21fc9fb980b0d1a4e7c9dc901d1efe386c98796852bc246fc01d9036ab1f21dc07c81fd076a1a34238962d1efe563c885930f2d0a40da6fbc87510f215fcc05c87910fe5c649fb980b24ed581e27d87eb1c2a581c261853f21d1589643f87e92c4952d6add94b526fd3c9e43f87491e4d56ee5cd95bf26fe56ec84d50c990e24b548368e571c564e5401990c8ad3b56fc84d57eb878e21fcb8c93f72fd640a2698c873227e34c4b4e525b88de496a9cdd39b10ea37dc43f888127a621f435d874510e2186c225883b285a1facab894751fa64d7cad48e15253a54f29cdc8751bee4e6c440931f2a7e55bc43c81f720c2044c43e887f0d761d146f4887b2ab621d42258df710764efc7dc94752a4e58f47d881911d3644fc782947ca73721cc440887d10fe4f4c35d939aa63f4c7c43f557190fa20ecab8531f9bee21d42bf8de910f621f43a2966b08e221cc76280471f7a4c7ca1e8f59231e07dcb4e4d8998f231bc63e8c931b1246f2ab7c87d1bee21fc35d887527a655bc440939b90fe21f49df964f25be50daab7c88110fa37dc43a953f2ade21fc35d93d32736112c3a28c2b078e326441d93bf1bb23f9c5cd915f10e6)) (q (ReplayFast.packedGroup 6 0x5bcca7e96609d630a3c14992df2b7a57bcaf6569dad8221c469b887b2a7e4e6c75d8c0327620a249e883c711a60f041e2947323d62e6c8298bb113fe457c54094f12c763ad4615887f193221d463c88771b8659ac88a917116262fbc8bc961314263d8cb4e915f29e258ec6e196131a3e594475894d718d252d2b4ed69d26fe2a4c8ab92009d7754fcb6083c72736234c1e083c510e234dca3991eb173621ec8298bb122be2a04a78963b1d6a30ac64c8c791d762b3cb6b917122f2369ca6a8b131ac2584ca7a8d911da234dc43d9053176254fcb6083c72736234c1e083c510e251cc8f58b9b22be2a04a78963b1d6a3aec56796d722e245e4a6a8b132c2653d46c88d611b4e31a40fa955b1856326443a8c791426445457396f31dfa38fc60196112c46572c6d192ca9da32fbc76881f5076a556c9d8811301f20dbc0238f0d2c2e059c692816f027a050c0a08d151c265e1c70b821d298235ec162901e9da32a4c8ab8c0326fe284c97055cba2e6572a88ac87f2b0a561e9e992dea9ab369c69b887b20a62ec4a9f96c1078e4e6c46983c1078a21c4a3991eb1736457c54094f12c763ad475d8acf2dae45c48bc8ad918d207d4aad93b1185621fc64c887518f259ac57396f315de2a4c8ab966129ea3644a6a958725be387488a8ed0a9ab2fbcb238d792826300c9bf92371cae48eca1f951f2322535464893e92c22578cad35237876a356c91b975aa22b384c7878fc49b4f34dc43d9053176254fcb6083c72736234c1e083c510e251cc8f58b9b13fe457c54094f12c763ad475d8acf2dae45c48bc8ad918d207d46158c9918f2347cbab8c031b4e300c69b887b04ee21c401997571a3e414c5d8953f2d820f1c9cd88d307820f14a3991eb1736457c54094f12c763ad475d8acf2dae45c48bc8ad918d24ec46158c9910ea31e408981c9038a4f445498b131c3a3d2403991572c264454a7a8d91296a2fbc96f8ebf054a1dbc9f84da79b4e300cbab8d211a3e388c69b887b20a62ec4a9f96c1078e4e6c46983c1078a21c4a3991eb1736457c54094f12c763ad475d8acf2dae45c48bc8ad918d2556c615887f193221d463c81cb2cd62b9cb798aef1526455cb3095e329ea36447b28bef2c8e52d46bc968128262bec57e91d50bd25e4c972923b2591369e589961329ea36447bd8a9322ae4454adf94b522e62fbc6bc904f282648ec6d3943f25253dee07c836f1ef53d9643f8471007a1d148378ec501ae3d929f8c2452f9656f275dd53f2d820f1c9cd88d307820f144388d3728e647ac5cd887b20a62ec48af8a8129e258ec615887f193221d463c88771b8659acac293d31626346cb09917929ea364460192df17de3aec9f8953f10ea5b049cd88d307820f144388d3728e621dcac2887f27a64b7c5f78c0310f6414c5d8915f150253c4b358b131a3645e4b1d8dc32c260f1c8f58b9b29ea36446b093b11856326463c811327a22a4cbc39157291e535c5099242a7e35a74549915726fe535c5099242a6ff2e6cadf948f27fa426ab4ecb13173621ec63c81f706de011c6928acf1cae2b64a6b969ca91f31a4a5a4ebbaa7e21d4b60939b11a60f041e288711a6e51cc43b958510fe4f4c96f8bef180621ec8298bb122be2a04a78966b1626346c8bc963b1b86584c1e391eb173653d46c88d611856326463c8d1f2eae3aec69b887b10e25944bab8d1f1806414c5d8887522be2a04a78953f27365b0446983c1078a51cc43f88772cd62c4c68d91792c76370cb0983c723d62e6ca7a8d9115ca30ac64c8c7902262a4c8ab95e529ae56fc8b98d79229e2fbc63494b49d77585c75d80331a46348468f8b1310f631e4a478acf01aa2b649d294d718d24dfa75dca9322ae5794a6b8c6929694b7e43f94510d764f0496f8e150c963aec9f8514f985627fc827923b142650fc8a78e4125274a4cb8851eb90fe3c9c2379624a8e721ec9d88873231e4a940fb811306de011c14480932f0e430ca398ef11d82085c10e91eb02d64334b7182d3203d34de440953f2d825fac69b561783b6585a69bd53f2d8221fc346939b22be2a04a78963b1d6a21c461583c719320f141e08c7910e62a548c781f724d2044c8ab95e52a6234dc589961322de35f4b9780f918d22ebc82a92ad27ee1d5ca498bef1ec62b3c88a8da11af2504c5098c0313fe48eca1f951f2e22464460596ab17ee3cfcb0e8f2d2292404c9758ebc9afb35f48af8a8129e258ec438887324d22a548ab95e52a623ad469b8b132c2645bcb60811303ee463ca9f887f0d1a4e6cbe78c2b078e32641e283c111a621d463c887715ca535c8289465255a4fdc3ab86d117de3d8c871945d1e7236d4b3d8d9528b6076c70f84c5159e2e94ab38d79232621cc9cd953f27624b141b78873008e044c0fb918f273654fcaf08ef128e605bc10b821d23d6530417b901f05fa3c241629298a327464c5fb909f287e390484180ef292659fcb8850839cae457ca78963b22ae5794a9896131d6a45bca6b94651ec635e45d2919317ee427ca1f8e412e22300c60550e3a2be2a04a78963b10e221cc9348a9522ae5794a988d371626584c75a916f10ea535ca32953f2d824ab45f78f6310fe1d5c9fb8ae5022607dc346939b2f9e30ac1e38c99078a0f044698c7921c63c9c45f836f1736524c5d78ba32106389c5679187208d) (q (ReplayFast.packedGroup 6 0x183c7f993072c5a0b8c8f9835529a245ec76590f9047a197cbbf8e9b1f9a4a4474b8e190d6e3512b3ac871285a3fcc8e24d2990ee35ac0c49403025634a2851c74b0fce428ab60d2b32736457c43c8b1110ea5b0443d8bb120a659d4288887f185611c4a4d966b24ee5e9c83e88770b16434c86c86310c52596c8f08e3919323e9c54097e329f25a2c6348b9b0aa214dca7887451a5a2a4c554963b1fbe4c2c5f791572fbe45e4b098f63230159d69cd953f2d8221ec9d8887910ea183c959887306de300c43f84712cea21ec8298bb11622457c4398a951d2658ec75a88791be62e6c755917910fe11c4615836f0c1e31e42bf92092be250f44388a8101f22fbc9ac926922ae370c7b18c992bca584ca6b937eaceb21dc6b5938d2e5e03e4b3a8871285a5d84282969b0b161a54aa756c190ea4acca9f96c1210221dc43f979990f21444be7927720520b8cbcc5081ad8221e42888875210221faba1cae529ae5f048db4ff59af2300c63c89ff282653345fb961d2a22578c7fa914ca4a731e45d2961d2a6e35e4adc9413209e494cba156c190e621d443c92b3273654fc43f93f730164e7c9dc901d0afe386c43b8d6b28054aee8f392baa5674acc44051719d5645c4589966b26154ace959887b20a62ec4a9f96c1078e59548f58b9b22be575c6c5963b1d6a21d443f8d3727da4c2c8b89179099a1fac27d8e5d0ad2186c794950f212e568c7c48a7f10ee3c849cd93b1185632641e283c118f231a4b038e1d26262a4c8ab8f4d29ea515443d905318f200f413b90c701aa034c06b93a528022fbc7b196471af2504c8c696ab1e7e3cb48098c912a3e50fc601923aa8ab364495a8c0322fe504c8c696ab1e7e3cb48098c912a3e50fc91d9173228e56fab03d53f2d8221d41e3887f1a6e59549f6887718d24acc43d9053176247ac5cd915f2bae362cb1d8eb5261645c48bc84cd0fd613ec72e85690c363ca4a87942d14fe2b9c84b8f21185632641e283c118f24e9c7e995ef0d2a51449e19607100a379c549945522ae2c4c7a697df29ea56fc6c8963110f6414c63c89ff1a3e34846919651007a09dc7eb90c705a6034c60193a5142635b4ae55631a56a58c460195cb159e5544b11531386de03e49889766abaf5b04a9f8875078e21fc69b965527da21dc0fa91eb09f64e6c959887b27621fac469955b2bae0ed470e86d508d610fc9e88e13237e03dc989954b029a5b2c6b08ef4abaf4e9cbe8828922671fac27d93a70d2e3f4c899939b10f6556ca9f97d1012657bc43b92372bae556c43b81f509f64e6ca9f93b10fd6186c84d8277007a00cc09c813b27a2431ca918f4901ae57bc71e941508de51c284dd3a72bde1a5ca2897d12a463f4c0498ed902a2391ca2a8f0aabaf5e1cb7c53a78c364e9cb0453ed89f61fac30d958527a652cca2893a7a82a11bc1fd93a70a765f82b2ad39b2a7e4acc43d93b11a6e5b041e283c111a627fc54a947314fe455cb2a8289232a4fb450995d6acab21d4a9f939b2d82234c1e083c5256651cca16887f10f6519c9e98fd3152a29fc8ab8873008e0dbc0fb93b11a6e13343f5965514fe27fc50995d6acab4fb49c680f9232a04bc0e292b121965e1c72e95ef02f25954b7c53edaa7e21d4b6083c710fe34dc959887b28ce21cc0fb804727a64e6c46983c1078a51cca168fd327da2c4ca6b92b310f6414c5d8953f10ea5b041e3887f1a6e519c43981f7008e4f4c9cd88d307820f14a39942d1fa64fb4589915f152a3a4c68d9179213650b443f93d31fa613343f5861b078e5a44225883b0d764b7c6ce85810a023be494e85b11cba1f742dc85db0baa16dc90e8e0b1dc637fa84dcbef1ec658ec7249613213654fc9cd88d307820f14a39942d10f621cc02381f710fe5f4c342973b265e430c69893b92781426e5cd8c03099a1fac30d8c2b193231e484d92b310f6414c5d8953f10ea5b041e3887f1a6e519c43981f7008e4f4c9cd88d307820f14a39942d1fa64fb4589915f152a3a4c68d91792c763924b09959f1b222b9460184cd0fd6186cbab9651296a54fc43f93d314fe21ec82983c7193231e482792df22fe5cecadf9173229d52d65f794b52fa6415cbfb54b5a566347c601953f2d8230ac1e38c9918f231a4a5a509bab7e426c4398e572ea2430c097922ca7db07242bf95532fde4fb4a2852b39a6e54fcb60887f078e21d434692b3285a5c649fb95d32a9d4aceb60953f10fe34dc1e3966310e607dc34687eb10ea186c089971927ee1b4481292b32a9e11bc1fd8e512fc23e7486d4d37910254fc9cd96c111a60f041e288711a6e51cc43d955b2762414c5d8915f150253c4b1d8eb5185621fc1e38c9910ea31e48f58b9b1d760e1c144838d1d8e4f446018e1f2a765a740fa80f718d22b3cb6b917122f2354c69b887b20a62ec4a9f96c1078e4e6c46983c1078a21c4a3991eb173627fc8af8a8129e258ec75a969d159e5b5c8b8917915b2556c75d8ec718d207d41c693b105124f44a9d8e1f180630ac64c887518f25d5cb2882771ef62a4c8ab967125fa53d46c88eb117de56ec5098e9c9aa7395c6a98387078e47ac46991152ff63ac26a9cbef29fa3d8ca7a917f2c8e504c91d943f2a3e4644b558f3f1e5a404c648961100e25a140d2966b1aa6358483354fda2be53c4b1d96d715b254fcb098b132cd6) (ReplayFast.packedGroup 6 0x54fcb608f1d10ea21fcb358d610d1a06440c988072cae1d5c9e9918b05c63b6cabe8e1b2506367c725557d9d363b1cabe518ba2be54fcb608f1d159e462c43a905103122b946b88f7f273621fcb358b132c26595c5d794eb173653d49e9915322de415434692b31932381c54094912f1e2e8c5dc92891526455cb14903f18565dac5f78bf71f593fbe438942d0fd613ec30d8e71212e4c1470c93d32bf5531e43b83b526de062486c8d3b05d60bb4a0b94c71fde21c4b3685112c5a21fa944d15f2a7e5b0478e8acf231621d4828818915ca35c47bf939b10fe59ac58996132cae454c8b790550d1a4f4c70394912f1e3264a758b9b175e358480e92b303ee4a249828c2b2ed62fbc6d08d7918d22e8c5dc918128264ff4ab594ccaafb388410a957d25413c767bf92b3273654fc78e88752eb23584689887f2eb22c4c8af8f1d2cde58ec43a92b32a7e4e6c7bf8d612cda370cb098d1b2d822b3c56c94d728ca2b94bbb81f903de38cca63958520a22a4cbd282e329a23d6c5d7978f1806517c1d6959f27a653aca078b9b17462ee4afc903f1af230acbb58bef17ee427ca1f8e412dae2a048ab8c692c5d5e96bac8b1322be3c74b37963b10ea4acca9f939b1efe3584b368dc32c26346c5678ad929ae5194a758b9b17465e94a08976b17de40246bc94c727a6381c64c8ae520a231a494098052a22284c69a4d1390e221fca63958527a6381c68996d6ac5f302c63c951f232258bc8de94a32b5a544463c926b191a31f4af18c6d2eae5d547f854a398f23a648cf8c6d1b1231f4a5156d7900e509c9d492871fa643b2935d3e92bc649aa940d53f25665d6443a8c2b2ed6504c5f78bf729995d6643a8f7f2cd621fa876d3551c2a386422890ec9e3b3dfc40396c125664e6ca9f81f71e3a5b040fb8f7f25664e6c43a97772cd621fa78ec8710fd613ec43a942d0c36133478e88752cd621fa78ecd61298e3c7491a812b024e1f6c763876d1fa65834ad49758aeef35849054f7fad824acc9cd953f10e63dfcbbb887f1efe2c4c43a887322be2a5474996c103ee4acca9f928110e229fca16861b22ae5b5c80e81891ff6406489a8d1b28ca2fbc7b193d31fa6487c94e8047270e391c77c97daa53b31a4439812d285a21fc9e988710c36407489a8bef03122b94567930518562ebc6d08d792826300c94e8d9d2fb54a7643884cd0fd6186ca168c7927f6409494e97c121d24b945fb9057231a427c605943f29b6422a90fc875250250b443f953f27365b04b6b887310e2186c80e93d31fa64c140c88193099a1fac34681f7243e4ec40238f051d364c44a0b8f751ee250e436891e52a1e42ac2bd9732a43f326443a887f2a7e4accb608f7f18562a549408a7f22ae5b5c439915f1d263fec80c88710c36407489a8bef1626062468d94651ec64f4c5678ad915ca50b45d78da11af2487c924577790ee35ac9b7818928060bac04a9776a49350b47e988710fd6186c9fd92491c29487e6ce921f2f822fdc7d64f719fa61fac70a90251ee21f6c72390b0adaf21d494088710c3650b443f8f7f2d8221cc959939b2a7e4f4c7e98df12e865b5c64c9235012a580c76394171a5e3884aaa9590adaf3dfc589915f10e62a54749963b2a7e4e6c95996c110ea4a04a16887f27a63f4c6f88acf2dae584c438908517de459c56c8a7f22ae1fac30d868d185607dc5d790551ec64ac478e80952806535c6d08d79283236742c0973b249150667bf8b1322be21cc54a8e932c7654fc9cd92b32d8221d4940942d10fe4f4c7e98df1159e5b5cb09916720aa21c48428bef1ec62b640fb8c2b0d1a2ebc9588f1d012a500ca6b8da115ca29fc8ab921f2f822fdc7d6560390fe387cbed574390e607dc9d893111e3a5ffca0b5249a4924a747c49742a56321c43f592b09be321c426687eb0c3607dc14480931a5e3c74ac8977b1be14a0643a905118563dfc589915f10e62a5474996c103ee4acc9cd953f0226418456792a5250206240c8901915ca580c64c9419012a01047d08f75028a2a04bb58bef1e2d506643a887f2a7e4e6c95996c11efe30ac828887303ee418495292810322580c64c93d31626457c54a8e932c762b3cb6b961322ce415480c978f03122b9480e8baf0226463c3468e9b1c4250645f78f171b422a046bc861b0fd6409492d817102d205140a3813f2b2e5f8472b907517363f4c70a912724924bda92dd0250fd63dd47ce925b1fa638543ed8f7124b249e2bb5d76b28313c5e5d7915f10e62a54749963b2dae584cacf916720aa5e3c78b9511174a5874a9b8bf71f59506641d887f0d1a50642259526a50354fc9cd96c110e607dc9598f7f20c24a945d78b1322be2a54749963b159e5b5cb09916715b2044c719918f10ea4144615887f18f2482c8b49281281a0254a2d9403237e2b94a6b8f5b28ca300c1d883ad27a65184a078bef1ec63da443983672c06345409e90d09ed332646d08d791ed221cc96a8e572e2e0d848014f69a24e46dc5cd961d0e923da4a8886d11e2e2a0463490252b2e4e8c6eb95b91b8a4b92952d3b1254937c6857812f1be13dfe43996c125664e6ca9f94c710fe4fdc36a86d11ca63dfc694887310ea21fc9fb86d10daa531ca268db92cea21d4439887f27ee1b44a268db90afe11c4a9f92b32d82531cbf1873f0daa394ca7c96050eae))))) (q (q (q (ReplayFast.packedGroup 6 0x1dac9cd83951efe36641e083c528e621fcb848875105e5b0c1c9861b226613342ca9430ade73dfc5d8887b20a64acca9f8f9310ea4e6c1ca8d9907820f14a39887f2d86556cb798a9322c6457cb37963b0ed65c245cd917122f220bc43b8acf03ea1b4c63c8a8129fa53d46c895491f2a209c4238f970d2a451c380920d2fa2592ca285147aa7e4e6c95983891efe5b0c43b838f10f60e54bad8c791f26366443a83c1078a51cc43f86d32ab65bcc549876b2e122a045d88b9b159e53f4a7a905322c6457cb37963b22e245e46c895491f2a20bc41388471f2e57bc601915715ce2b64577914716265884adf91731af207d485f869508d659ecb2597d0a17f5f747608c2b193242fc9c78fb117de56f43a58bf7042e50d484f8c691c2e3f5caf1943f2312548c169951f29420d6479191912a22588c43f86d3185642fc9c78bef2b7a467c74c91fd1ede37b498c51db90ee07d4b4280f7282e476ab25cecd2c95451e3b5887f0da611c4bf485112fba5a2c7e14f9797362b3c5738c2b10fe21ec8298bb1193227fc7ed93c10fce1f8c3a994a70dee3e5c7e194351426451c6018c191626402cadf917f22c22fe48b9909f234650fc7b097bcaa933dfc43d905317624acca9f8f9310ea4e6c1ca8d9907820f14a39887f2d86556cb798a9322c6457cb37963b0ed65c245cd917122f20e3c43b8acf150253f4a7a8d9122ae2b9c56c8aef07125d6c3698c2b193231e42c685910b2a2c4ca2892df2c423f6c9e08bef2a9256fc3f387e3294e35e45fb8a131c7e427cb11943f1d323904b15909d1806424e4ff919f234a424c72b975722c15b0e959887510fe599c4404f95905221044134e35900a38d26ccd2b310ea3664910887e9b3321e495988750b1a3dfc43d8d9910ea4acc43f96671101366643b972f271a21c471d927710fd5ca6b948d991f293dfe96792b2a49f4ee4b6057b3af6621ccb50924ead831d5ca8e90b4a5672204959939b2a7e31e48af96c11efe21ec5d89053276221fc61596c310ee519c1da81f526de062486c8d3b05da3264634941710ea362c9cd953f1efe21ec9d896c125665b0c43b936f05da505c0c483b51a7607d4a33955b2cda48dc763940321aa37ccb0697871db23d2476082f7060e0a7415395bd2ba25f2cb294d8b90e229fc6c5928d0fd65e7c7908e85099a425cb1d930b17361f7473890e91f123ad48b892590a7e45e454991571e9a53d46c89525099a21dc9b78189076a34ec0fa82891e9201ccb068d2f1c7a5decb93927caa4b3c14a928c032b7245cc8a395bead8754fcb60939b1efe21ec43f93b12d8621c43f58df1203a064c0c88e9b10ea386c02193d30c364c1498884fb1ce2593c6fd95fb1c3137c6b61887110fe37c427d88752b0a4f4ca1684cd2772593c87495fb0ace158c93e84452b2220cc41b8ee327814c467e98871099a186ca0b87eb10e607dc1b793112db63bc4733950f1c8e42ac77c857b0aee50ea983cd2f2795549643d8c89256a0bd4a924df1ad8654fcb60939b25663dfc43d887f10e621d49e9942d1fa637c4b618875285a54fcb60939b25663dfc43d887f27a63f4c438861b10e64ec428294971eb24c1ca87977705124c44bff96da9be337c4ba157779a5e51fab61d53f2d824e6c9598f7f10f630ac43f93b120a62ec44ff915f1c66595caad94d1193241ec43a90512cd62c4c6b096c32eee2b940fb81ef03f22a4cb37963b1a3639248bc9613159e2b64a6b959f29ba531c1448ec727a246fc8b48f5b075a4b647d68a81210a05440a6814517de438488d82fd061a35e47178a13111a58fc8a692d5257246da7d6d2b32a7e4e6cb608f7f10f6595caad94c7051246fc9d893d11d8e41ec43f88752cd635846018b132d865ddc0fb966f159e2b64a6b90531762457c68d91792c763924b09959f29ba2a4c572905129a2326461591571f5a3d6c43f966b1ac23ddc43d8acf16264144615905318f2413c225883b14264f2c9ee933b2a22438496582fd22e6322463495b89f5b2fbc88d92b917ee3eb295cd2b92595531ea9f939b25663dfc43d96c12cae556c83d887f10ea59ac6b08b1327625b0cbbb81f72cde2b3c56c94d720a62ec48af8d1b22f258ec72496132b3e53745498ae520a2534464c8c2b1a5e31a4a63939b2a7e4accb608f7f10f6595c63488751a5e556c83d887f2cd6358458993b12d865ddc0fb966f159e2b64a6b90531762457c68d91792c763924b09959f29ba2a4c572905129a2326461594cd15023c84842959117de111488d8a131fe95336a9f92b32d823dfc43d8c6918062ec4acf81f71526534464c8c2b18f2455ca6696c103ee2a4c8ab939b2a7e4acc7bf887b2cae583463483a703f207bc83d94d1193238cc6158bb105460aac14f8a13288e4f7405a80ad2a224c0c7f69252a99b2fbc88d8d79282653345fb92cb2a22578cbab97551abd531e9e891bf1c26531c5408f21210a56445f784452236284c7fa54c7aa7e38dc6348c031762567c43f966b159e2c4c8288c2b18f2455ca638f5b10fe59ac6b08f7718d234bc5678b1320a230ac2258a1327964f7499d951121c25c1c92954c797de446c6bc9413299a2fdc96595112bc65d5c6afd3e91abd41ee43d96571c6621cc83d94729eff5b04959939b2a7e3dfc40394c71efe3c7480e887510fe1a347f7939b1efe) (ReplayFast.packedGroup 6 0x518c6158a1315262a048ab8ae7159e4b8471f926f2c4643d4afc8c032df9588654989ff22ae59bc4398ae72c425f7cb1394ceadfb427ca1f8d911816504cb7e8d249b932e6c58989ff22be59bc7cc961310e621fc43888772a7e513c43788810ec65dcc5d894f510f221ecaad905328b23ea46348fdf28c630ac0fa8a1303122a4c540915710022b9c83088490da65bb4b3b8595255e51446e493551c4219947978dc10faa4f043f387e30f0e2fbc28b94a70f4e591c72384d70a5e3b647fe8aa9180646fc70997df2cca601ca9d926f2c46504c56797932bba468484994b7247645548d48db31d3e4562c03cf632d665aa460b8c1927fa601cbef5773aa7e5164bb9850d206d5866a1f8c0b1c823d847a7506190fa21fc830961908d64c1cb3d93bf110155e6abc9598a60f21fca9f944f10fa4c1c439887910de07dc43b81892912011c956836f076a03e4815930f1c8a51ec8654d6b90ee21cc6b59194a4db2b9c43b89ff1d265f7c936917ca91321fca9f961908de11ac7c2906110f61ffc3469488ac6758cc89f8fb0ab83024c8ca561990fa112c43f87450d76418430d95892d4721f4a9f88812d465862a8cc8810ec65462830d30710e621e443f90612b82220c43e886f03ee2fb48278c03152a2a048ab8e9322be58ec43892692bca3ad4589961322de4ab46a796b310f6011c8298bb10d7630ac0898745089654fc4408c691f5220ec9df8fe7282639f45cd951529ea5784b23923b287e4e2cb558f3f1e5a460ca8f97ad26725b8c43b95271d89577e43e904f17da3f9caef8f4eab1748fcb715061a60e21cc43895c1110621e443781f720c221f443f87450896220441d93bf2b16549ca2d81911bbe556c7828e9b0d765dac7d8913f28f9377e43895c1110621bcac5888110fa5dac43d545bab82220c440887d10fe4efc438930710e621e4089886f2b1645a4a2d86bb1bbd562e43e930710e621c4ae08879022621bc43f88772e5e21dc441887b0d1a562a6efc87d0e8a112c41d8fb91c06549c6ef55c190fa54fc41887772b8216442ca92df110149062259240a60f4c1ca9f9769110159eea9f92a70e8a59ec901941aa42313348745307910221fca9f8763277e4c1cac2967b28b24842983cacf17da4c1c829887f2a7e2004a628deb17362c4c54094f122be3e64b09887d0ec64efc43795ed0d1a2ec4a7a96471fbe518c6018f63209e48ec615943f1c823ea45098da324de57746058f611d3e5aac79f8f2d230631a46d955edaa7e57b49e7530790f64ab443e4d33975e34caa62c87d2ae254fc3bb887f28b25312ab8c74510fd531643e86bf2a7e112ca629571110134969c58db3262d45668c19158af6f349c6d497b6a2db55e4acc8c0aaad755ac8b6501190e21fac27d9010adb353d493790f51b225b64a098bef231a413c69256d9abba542484f96d8a0ab43d4aee9509213e41527a9cbef2bb954fea9f886ea14720dc851521590f221c4a1692150a0a1db4ba9521590f221c4a1692152aa54dde43c850526ed45668ac8c8d1ea63cfa7f4d2631fd1406e646901aaa13300ca84530590ea1114982901d260d484643e9211277e50dab6cd413231a5b6282ad413287e41527a7d62b23225aac79f8f2d1e9e3ccabf3d23b2d5650fcbf38f3ea0ab547c9c593179c56460c98b4fe9991a3fa2692d23b2db35aaca1f8eb32fcf547c8c18f2ca2db302c8b6943f2a3e54a4b558eb31e5a460c7998fcb2fce498abffc873024e5ffa749d15f1d2659ba7d7d20524ea3eba68bcc931a2d3cce6498f32a037324c80d4e2b9922345a8c1cc911e6546a663691a89ea732647a956ab99325aaa8accc9922b136466c89182aa1354248c14f639ec6460a8bfcd9122fd54c6a84917eabcb5794a98561bac362fe2afcd5f917f143b6a8e90ec9c7f38fc43955fbac9e57ea836d06d1c55493e927887ead835b0443f5301a6025b62a01d403110534866908d24ac2f585c43c54d1878e5342982d30510e9486e238921aa2b7456c43c54d3a9a621daad8d5b110e9539e17194e6a8471fb4a115167ac26459c82a553faa7e366443b83b51efe0b8ca33887f25665ecc9bc975b04721b4cb61939b29a24b3c43897af10ea537c440887110ea186c27d92cf0ed61fac417942d2e7a39c484b974921d2401c3b585910b2a51449aa970d1c3238947eb5007a00e3e54248847f295e3ec29cdd2b32a7e3dfc43f8d9928ce5ecc9108874af6721dc4398d6b2f65519e43d92cf25653dfe44092b32a7e3dfc43f8d990ed6519c967939b10e21fac27d93c32d8e51b4402869510ea20bc30d84cd255e50c4a288871290e130c6f38e5ca7374acc6cc887727363dfca9f96c31c764b3c0fa887f28ce5ff49bc86d32762556c91b88752fd259b4a86921b05da3f1408d80f721c201c405880b3015245a40a58149027a3b0478a90c72fda373abf4c76b08e25fa4288858d26b65f74b458f95108e3f0a71dcf7f2a7e4acc6cc887f28ce488443a546790ee519cb97938d10f221c471d97289eff4acc967887a9b3321fc95988752cce22028c7d18f10e55b0e44088752d8621c430d953f1b3221fc7bf887b25663e4c3b5882f285a1fac266966728ce13ec9e18fdb21d21a5429892af286246d2b61c881273654fc959839307120e547bf887b27623664aad96c323b65bcc959953f1f26)) (q (ReplayFast.packedGroup 6 0x55d4ab8923510fa55c488883c723e6409cb928fbf1eb25e0c43f86bb2c6548d643896b50c3648d443f945d0d765624b515575831221bc95681f7222204b41e3887d10f621fcaba87571f614ab6439887d10ea55c495688710c3613ec43f86bb23d22202956d2ad29a24442956c87d255a21ea8b6d51122d934ce69995dd1a4e36a46e35591aa7e22043b18875099a5644bbd90af088a473ab92d11105e60bc443c83c723e65c9291cd49b2ab958567d790c0a223444443a4fb18e8a1aec7d85809b0125852747cc031d1d3d4e91d909f209e3d4a747d5f9213e302c7474f4fa87e3d3aad2c7592b49444688888809d874ee4238887d277e112c3a2883b1d8648e498a5111a22221fca9f876308e25f5443997f12e5e4f4cada94512aa621c4437804725ae146c92793db227e562c81181f72c814b5e43f972f27a654fc88895b528a211c4bf897d510de1d8caa9887125ae183ca2793f92d1238cc83d9657078a51cab97d7f12faa4b5c888887f2a7e513c238886f2e5e35ac90a572f90ee5f54437972f2fe15b2e238843f0daa5b2abf8d53f10fe1d8c888887b2fe21a349f09036afab4b5c888860f10fe428ca9f8763289e11c428897d51e96418cb10966b2d2e5a2cae394592bde526c34a9451277221c443b886f10f653cc7ac8e332ab607d40c48e1d087e5b2c8218f0f2fba18c431490671f8638347a88833297e3c3c37c90fb0bd63b3aa5fd4bf2a5a47f410a91431c264f4488b552d90ee54b4127940501b24caa96bd53f0ec6444443f84710c1e21f47f393bf08964b5c9b687450d765b4c41d887b1b7e43bc76f935f2a3221bc750947f0fc63b1443b906f2222183c43f90a32a7e1d8c28894592dce53cc821506f90e6011c0fe906f2bde5f8a837c87d110220ec225860f20de562476f8e7d2ab254647138ec12942558a8a9cacf22a55e4643e953f10765eecbc8551990fa54fc440951910764d7a888c88110de444443f953f1b924f4c8308871285a4a9c9dc97a310f254fc3ff88710fd64a9c3b19030af4721fc6e493d32a7e4184438942d28361facbd15031a8a24f0489f90309e4f30acbf18f270e8a2e6c5f7926f2236577491d96189e9f39047a7506190fe54fc888886f289e4184bb88873008e21e4aad81131c6607dca9f965727625ffc95290c3231e48fcbf78f752d76505c76397871c2e0c040b5816f078a5302bb8d53f10f61ffc43f868d0cce1d5c6de8dc92f761d8c9e988532ee236746cb90ecaee354fc888887310f2044c43f96d11f3a21bc0fb91cd2ee254fc43d87ff10fe1a3433387571b7a5b446e496670ec64f4c42988792c125f3c6d88de322463854ad4928f1f9a13143d691d1243a49ea888c88110fe54fc6e493d32b0a593c9e554ed90f61d5c93f53cb8ec6214ca2c93cf1fb65d343328787290953ee9e9964f2b0a54fc3b184e11002513c429887b2da2199cbf5928f0822104ca7d87ad23a21e1c3c4878b243a111488993cb29da44429f5d38b1b664faa6e4c87910ee37240f9967d10fe21bc99788811e6a186c342953f2dfe5f4c26694ef27f64094b66963902e24472997d53f10fe513c43b886f10e2418443c8e33031259f444087630fd24cbc1e28f8f299251ca997d53f2cfa21fca27887710de21c4997966cacfb21e4a9f887f289e59f483088811d925da44378d6ba76235aa764d53f110221e443f944f1d9259f46e4906110e221bc023811307820f1443b818903e60dbc07c902b261e4e347bd8d211e225d9c76097eb042e08740b5816f2dc63eec7be53f3a31a50fc9f94ec99d924bb4b3e905310f221dca9f887f289e06245cd8dc903e64184589915f110231a47d497690ec61fac2668a951d263e647ef961328c64a2c7b593652416049c09595412c6e29fc7638bb122ae5fcc4378c2b142649b460196d8afe75fcc440528ba5da54fc43f88812ed2372443c9061289e59f47648877031207cc1da80f925163504a014ec9a5da21fca9f87772cfa513c43b88791b922204bb496ed0b22165476494511c425b1c9b295c110dd4bb66e4953f10fe513c43b887125da21e40f981892416486cb3e90611aea434ca9f88811b9221c4b3e887f289e1b4cb7685910b2a514443c811310ee06240f9836f20563dec85a8e6310de44fc76b8f109aeb54fc43b88791b9207cc43f944f10e2062490592ed2cfa418496790d390ee06240f9836f076a03e481593b121a6350417694031aea5c7c017816902865b12b3ed53f10fe21ec346967d2e6a2202b3ed53f10fe21ec346967d2da23e74a2788791b9241844388f23078a5dcc8344f2390ee21e46e481f310e254fc43f944f02265b447ce818920c23c8c82a97e6a0d321dc0f9811320d238cc0c4953f01f240ac91f8f752bc23f848dd82fb225d5f9ebb890d2a0ab22046e4953f10fe21ecb68854320513c8e967887a9b4b36947c453f3aa3e4faeb5591831e5a3cfaa98d53122fe49bc9f593f31e4653826e4c8732a7e3724bb48880ac4320043b193c29b9321cc43f8dc91f1f1a14a9f8f2708d611bc7c78f850a1a3f6c34d974ca97f46bca5f566f9526455cb3788732fbe4944b104d91a1ea364482a941317de463482797e6aee754fc43d96d12ee65c64b1a4dc99b922e6c589915f2cde3e64b09887310fe21dca9f88810ec65dcc5d894f510f6414c7d48c691fbe) (ReplayFast.packedGroup 6 0x4af44039427110256149d8887f10de3a6cbc6942d27a64a1c7e990ecabe700c413b95f2a03321fcb7088731c6a13ec8738b9b1f362c4c7bc97bb28862a4c6b08acf1c9a370cb09946315ca31e48288f2111060f1c615887b175e1a34403942729ea4064937888118d23ffc5f796a92a12504c95494df05960f1c43f96e110e6077c01a8355024244e49038f1f203a06440c98edb048e5ce410a922f2756386490e8f9d088a443c28f911ea5534aa4a8897b7213e50fca8f91911806302cad797911d121ee4b8195a29fff2204b70887b284e1d5c43984fb11060f1c35d8fff2f1a44e49078e752b46408c746501994264062bddcf7928864144b7088731e42439c5cd8f9b11060f1c5898c2b15262b944378a13011a585480c8acf1b86584ca318e9109f65eec829888118d21facaf48fa927164214440538b97de5aa49c587630fd65b8443984fb1ebe21fa9c5cbb124de5774a84909f282650fc9c592bd14fe566caf195112c463a646d98e2b1d663cb480d91a91806467c8d290971f115eee95396e110e62004429887f10f653b4333868d27722204bdd93c89ef3220c7bc95351ef221f444183c710fe5b8443984fb110220ec3f592bd1dfd54d6a688870a5875b84439887f0fd621f441d84fb078e4af477fc87d0d763bfa7bccf7910e20d54090887d11060f1c96191390322064ca9a934a9ef3300c43e8883078e3de443b818929620ed47698c69110231e443d888310ee062457396e110e63c845d7887d209e2fb48738b9b1f360f1c5898c2b15262b3c726979520464eb40908a7f263a55e47d794d31dca3d3469395cf1a663684b598fa31816504ca1f8f612a3e498c8c88d171b123acc8d28f2d233e49ac80d579591021fac266887b2dc221cc40384fb031221fc3ab887d0d760f1cbca886f011a54040fa92311d1a0d0c1a795a3214e3b749808449088637f47e993cca96321ecb708873100e21fc27d887703120f1cb6894b110de14d49719779110152c643d96e1296221dc0c4875710fa1aec43986671ce63b741da870b1f923b4c4378f0f1086213c0fa937b2daa3cac8828f9d0ace158c7b68ee11c52374498d4f7990f621fc43e8883078e5b849618fff2272509c439880710fa508c71a84fb1ef21d5c35d93bb20463a34ad8920f1c32517c2de8ed320b556c631584fb2b6239c42dd85bd0fca41029ddc87d1ef21d5c35d88732776483c70c945f108a11247698edf24e61cf42df97c8a2d304841aa803503be0b2c1e3808d22d249740c881931db641727ffc881107613343f5900d10f6509c439880709f6508c346901d1ffe158426a8e5b220e110c6c64fff910221ec80e8fff24e638643288e01212a38243de87b71f3e3d0a954ca7f1526578c509959aa1cf439c43e944311065b8443983c72552220417192bd25193a6e74d905923314aa6b70887710fe21cc43d94eb1101439e44088832dc221cc87394d12519439e873887aaf3b1fbcb70887309f622044179789099a40742c88595210e5e749544fed98d25acca0994f524de3fb28e2c8770c5a15fc43891d308ee11e428896a5238a57ec29897969bd720046f550e790fe1d5c33f87410d76439a7f6cc7918d22204b54923b1fda50fc7ab951f256a54a498b4fed9ec631e47a98d912bba3d3c7f68c0b20da3d82a21c88305c6510ab55d23b287e547c8c896ab1d663cb48c18f3327d2498c7b095e322d940669028b132031481eb70887303be048489c8f1f240d4066a709019227252e2abcca132b355edeaee97b72af152e69028a9310e621c453f8f212b36573a9feca7f263a21c491d8f53182e30649fe926f0e4a52e49e34faf94263ebaa7dd1112a7e21d4a7d83c7289e21faa7dd53f29f621d4a27887ea55b46bc99654fba9f60b8c88854fba9f621bc43f8875255a4f4ca9f8853222208e4440876322d654fc440876310fe21d495693d310a64444a7d964f2b0a5344438942d0fd6186c27d94372e9a37ec33295910f1252128b5c87322d604b41b5902703ee391c1a88f4710e250b41ab861b29be4a9ca0d93b9242e514433290ff2b221e243d387ff206157a63d78e88a42f21c42009216a55b54fc9568877031257a488894fb10fe220443a936f29a20d943b188710fd65c843d892292a7e22043b188752222534443897210f3e537c30d882f1e52100497884451fca37846e9522990e604b40f99229043a5d2aa7dd4fb05c64442a7dd2ad10ea4444a7d94df0c3621fcbd4887727a622046de812d2e0a048409b813510e643a4a168ec72bf64c1493e4dbd910221fcbd4887710ea53ec30d94df2a7e4a9c43787eb10f61d5c333868d0ffe36f4ac896d11f3a5eec3b193d310a6375487686d72f0249fc982942f239953eea7d82e3222153ee43f887b0eae444443881212a7e1ffc333886f29f621cc85c90f91f3a47cc0fb97a910ee220495688752cce4a5411e8e9b239a3d6a94ad11110de21c4a7d887302420d5494a54fb90fe21d4bd4887729f62202851c621214534ce5d797d924de34ca693d17928c6349c6d495571e995e467c495aeaf53062443d9111255a4b3c86c52ada55a21d4a9f944f10fd4ab643e9111255a21dcbd48881210a534443857a9a55a21dc43a887f2a7e21ec43e97a90eae1aec333868d0ffe36f4bc88880a55b21bc9569111078e21d443e844b0312))) (q (q (ReplayFast.packedGroup 6 0x5b8443993ed0a220624440883b2d2e582443d95ef0d0a1a5c34a8dad2ab653cc76195850ede52f4b808e471db246fcbad8ec1206a09248fe91af29153b0e43f86950d2e53cc761500da01a13049f685890c1a21f4440883b0896169a806c8832dc221cc9f6851110fe21f4806912929cd40369f6860d2dc221cc43e887f0d763b4c43795931ac2220c1da85110312220441d96970fd6133443d900d1b5a4e04b43975b1d8244a4b0490e52d62496477696f91c2e08dc11d8e29043a4ef4789900f01ee3e749198e13212a387403986e32a9e47dca1283f726123f92894c8810fd620ec266900d0c1a1a5ca2894f32252372c2d34ed390fa5b844378d6111065404439887127da0b8c0c4887f078e1aec1da8ed31dfd564e9f696e110e6564c7a58880ab2722046b0886f03ea4fb443e96e110e61444ac993e310f636b47ac880111060ed443f81892c12550ca289129276a3c3c833937b225a031cb7c5593910635840c483b505c621f41e38ed32dc221cc40093ed10fe21bca8088710c1a22043b18f4b2b265fd4a3f9659226d4f8e43f93e329493bfe288887d10fe55743e38efe9ac321dcb7093ed10e659ac43f53ed96264fb4b708a931ac229fc98e887310e23c849eb90c12616584c440887f21ce598c43d90531fbe2ec48bc976909f631e443b8c2b10de284c6d697d92b3e52e4bbc856918064a340508b9b2be649bcb088c691b2152e644096e110e621fc8738d6110e2598c5d88b1327da2a4c53f931d1e424f5c860930b2c26284cbec959f2b362b9ca5c887710f621bc8298fdf22f21fac26684fb11065da492f8c79059630aca3483c50782300c30d928d2e7a48447e895a3214e2e6c24185691f1249bca988f2721ea3d4caf78f4f2f6a3d84a828c0b2bf2588cc0195109ac34fb443b88832ed25b84439925f1ac22204873887f1e1621bab5ec2912d793c2e0ef818903ea44c478596730a2e4ec4afa5769a1ce5b84439888110fe220c9f6887724be21bcbb4887103be062404681f522623c2c28b95f50ec60b2c9e8973722254fb692f888327da21c4b709051162621bc509920529d64ec49e594e12cae4f448988ae5159e4862b2bc08d03be3bd40fa8ae5159e48629e5d25f11024fb4438886f1106439c43f93d3279653acb7088732cae4ec472a97eb2c4a52cc60187fb2b0a561c5f78bb1078a414c63c8e351526284cb0a92050596023401a81df24ba428c540931d1c662c4cb2793d100d644c40538d1b1b8631a406680c9018e3bacb0993f32ea234b42ea94d8ac9f497c44093ed10e221bc44190e710fe4f4c9e594eb2dc221ccb2b93b11caa5facb1294b318061fecac2958717de2ec41e2955b20a631e4b278e351526284cb0a92050596023401a81df24ba428c540931d1c662c4c77a9617204607d47308d1b1b86384c8bc96131c6e567c63490c922fe4fcc7938fcb2c22501c775847d090a176488495f2ac4b21fc44190e72dc221cc440958524be4fb4438886f29d64f4c9e5965727623954ac38bef2fd62ec41e290532c9e38d45498a811426566cb0a92050596023401a81df24ba428c98e8e33162630ac28b85151dea5894a0a81f5173652843f1972b1a36370c999821722f2584c86493351c2e2b3cc048e2318063fb272ac08d006a077c1658e54a9d7220c873925f11024fb4438886f10fe4f4c9e58c792dc221ccb278a931502284cacd9615240a0b2c046803503be49748288b13185621ec5d797eb0eae53acb368b9b15ca370c567976b2c26459c90c8bef29ea5384b54926f2a12300c8108feb18d2504cb558da52ad54086b70887310f6201cb2785170a2a408472c8f1f2bf6407479284110a825e5a9e5d6e110e621fcb27958527953fae439887b100e3fac4859212a7db2204873887f2dc24fb44394e559caa4eb4730c06b1cc202b4053525fa1ce220c92f8881209e21f441d8877162621fcb708a9310e621bc509808d03ea4814bec81df1dea1aec28b902910f636b4abc887f10e640a443d887d0d76284cbec803510761fac09d87451fce51d475190971cfa55fcaf79370aaf32a04abc92512fbd413e82796e110e621c443e887f110220ec27d87eb1dfd413e0ef887d10fe413c440925f10ee2fb48738b13110630acb708a9310e621bc509808d03ea49d490296151dea4c2c7ef85172c2640a4a32887b1762414c88d953318d2504caef95331856504c43f902910f6414c5d88fa91bd62e6c93795dd1f4650fc9f58f611806302aaefcc79180648eca1f95dea75b4eb408d8fc0aa0b5414abb8ed52be55f665738877152621c453f94b92b365f6292fc87d10fe5b8443988812b0a561a928d25124be5a7aafad02910f54fce615917922363d8c91d93f29f3730aca998fa327e53de606395f29cab0234aad8e54a7e7504c9f950e791060b8c44190e71ef23e6c438812103be57d41aa8035273245a44374f9b9ef23e6ca2188769f37220c7bc96e121ce2e6c7cd83c7162630ac54990512f7631e4a218ae5159e39346e1961328c6406482992bd14fe4c74b8a921929c23a444408c690fd6509c5d8926f21ea5424a098c0327fa50fca8f9191173641445678a7f263a5c5490c94e1176249bc43984fb18f23c845498a132b36578ca8896232c36302c842861b212e2fbcad19790a84f3de4bdd90192dc221cc6b08883078e) (ReplayFast.packedGroup 6 0x470477d944507863d9c0f881e7283e4e2403881a91aae3cec7ee5445842a220c438929b23823bec8988fbf23ce09d41398f3d006a08e4b5f944506d2541c14d82a7206d364ebfa8d931b3611dcb4d53a990f2577493793a91761472eac98879232e21cca2091cb10f222047a5858b2fe9472e43c860d11023d2c83b84772fe96006c008880a88321fc927887d288208e416591cb11060ed417192bf07860efc838887d249e472c44092bf2b2621e48cb887309ee18349a094df233221ba838c871006a0d549a8973904e609d44379131253641c48e0933f1fb25af47db829b2241466644183bf07860b8c1da944104720cfc1a687eb2332429c8e093971df65d6c96c90bb1d814afe44182e3076a21f492794412b2621e48cb8873257e52ac95d888110e213343f5860d2232124c79451cbab2621e42c686d323963e4c440876b2391472eac988790b1a1b4c8e5924f06ca21f4a20823910de5e2443e924f2b2621e411c858d0da6472c8cb88732f8e3ecc9a7936726a211dc72f9722af1321c4b5f888122625e2281bd12103ce507a927c87f2b2621e48cb887310f61a342888757249e162423890372bfa1264abd524fab2621e48cb887310f2144493b53a988e24ea492753438b12162c9274efb9df6220aac9d59310fe4d0c44092612dc221cc36997e8a4c34d0c9308f3129a24674440526190fe21ec34693432b26498473c4f31ab265b84439934310e213dc440876b2e454d0e440934310e23cc4b7088732b2642b4b3b882f0eee53dc43f86d32dda50742ca887728a25404a2c8fdb279e5d34b2f91fd29955406a80886ea6875b844399593215a59dc41788010eee21fc27d87eb1b021b842ca93429e635b84439959310fe21ec798887103be20bc856877729ee1b4cb76941d2b5621bc80e887725b640a2856c881215a5284ac9887f2ce646bc78c886f259e508caad81df059621f4363808d2bee53dcb7088730ed65ff4b3387eb10ee06241da81f52cda3bd41e28393071e145c08d975b264257bc34b8695255e57548a08877076a21f47238ecd2d0a384c6b78d62a2834504a288dad1c3a43cc6b15321859621f436382d1011a4c84b048dad1dda496470b96f9043a3c141928073275e4f52856c8812b2621fc85686970d2a4abca7b92cf1c9e57bcb3991af1e3221bca11955b03be0b2c43e8831011a57dcb7088730ed6599caea8d4310ee07d4b368ef507260e3c28b811b2eb65d3c85091412a9a3b349be50a1a8a236b470e8ec11c2642846b7cd6f286542b6ac99673059621f4afb96e110e642b47ed5423910221fcb3982cb10fa21c4a1196e110e613ecac986c7106246bcafb876b0fd6417cb4593c3099a51b434a8805255e3e54225887110fa39fc701871120ca3bbab39c8812ce64904437808d259e57dca7b959310fe5b8443996672e5621dc8fe8f0b252d59ce92088710fd62202920d24110ee564c43f96730d2e4ec49e99420a4832204b70887310de0234a7b81f52482077c77a85172b2659b41c783b5259e59cc727887f0d1a1a14af793b10d8e20c4afb876b1e16599cba7975b0e8a39f46d692f52df14906440887f2ce61a5c34a93b110e24904ac95673ab2657dcb7088731fb642b49d8d59310fe4ec443b966711014ec644092cf2b2621fcafb96e110e653dc43781f5011a21f49d891312ce621c427d876b105e133482f946d1c0a1a54957861b28d640426b1d2af10e200d4440882f1ac63b0481a91fd1f6a376c2219245236a43f49b4952e9ac703c46b1831f1ace4312814d0292cce145caff52cfab264b3c43d55f7ab262204a7b95f729a221c4171887f2cce21dc43792c3276202341e39131261a48c2afbd593259e21eaa65d4cb2e5553dea7b887d2bee2202856c87f215a1d147c64eef9dde42a2a7bc87f2b261b4cb708873059653dc44097890ed620bc96e9091203a16442ca945f10ee5144bae81df24ae4b6c43752579fb65cac10b821510de36b4046955b24ae4f4403580731ab63f1abaec87f2b262204bc485910b2a5144369909110ee20bc96e945f203a1daca7b82cb289e5b84439887109f63ecc79887eb2eba514c11c886f1b5a02340fa979d210e4bd4a3796f906765d6aa7bd593259e21eaa37c88128de53dc6c15257a4ae5802ac9d59327da220c43f96e110e621bc0468d6127621444a2188812b0a21dc0c481f5226236b41da8e3310de564c6b0958510ee220c89881f51102510cb70887327da144443f93b10fd64dbc0e491991c263f1478796cb2fa24e9a9b7c7eb099a183444183b522620624b7088730a224dbca0190791a76539c70d90a91e6e1a54a7985370a624774b2c91d29c6721c4719955b20f24f448df8e13078a03dca9d8fc5216e3c3cb6597d12c1249644009385277a363c70b93731ef20b4c9ca5585a7da21fcb70966b10e5510eb70887327da564c6b0851110fe220ca2194d110ee21c4440857f0c5a1834a6f87eb23a656149169659238935869f6887f2dc221cc43d85111ac240a44404d6190fe5b8443993ed2b26510cb358876ab27564c6b08883076a5b8443993ed0a22062443781f5201a21c47699259100e21ecaad88811d86387c2c49585297a391c76c91bf1c26087c18d4ec390fe4fb443e88810d763b0caae4ed3a01a21c401a887d10fe1aec7698d6110de07d4ac98883076a)) (q (ReplayFast.packedGroup 6 0x43da9bbd3770daa4fda9bbcfb926ee21cc43c88812222045c43d953f27ee1b4443781fd2da21a3472991b0a7ef3ee49fb887aa6ef4ddc23894fb10f14ddea7d8fb910f654fc43c937729da4d0e9a194e8a6ef21c443988791f7254fcb688db926ed3ee67dc94fb10f13ee643f88811f7211c4288860f1b0e53ec83f862929364e7ca9f88012b4a59a43b190a325fe36047a097e30e7e47ec97d8e0d1a913ee6a7d8fb922225db46f997bf1b0e21cc437804706d60d5423896691c4a08e49cf93d328a221dcbf181fd255a5bc2bb6c4711b0e59a4a9f887111025db47a597f4aedb2204439847110e214146c3886f2eda011c888836b29be59a471282392a7e1d8ca16973d281643a4a87915b025a4d4cb96913ea2b721cc23885051b0e21bcbb680472cd23894888953f273e456cb3c9451277221dc9ae8d3d23fa3b049ce93b6a27f44fc9ed4fb99b0e111443e87170e8a1aec7dc8880acd31b54b344d879102183c2388d8710fa5b4c35d874508964444b5a835504723f9c41d92c726da55ccab18e271d423b0443b886f03fa3b148a5536d90e6361ca7d847110fa4db43a293bf2b3a36bcbf14d87910211c48888d8729ca0f1c7ae949b2fc61d145f794f92a7e5694307851120fe18a439f922329d2162c2c493ff2d6a0d5411c91af265a408c509886f10020d141a6915f2896454c5888b9b1d564074573887718560f0c1df8f9320a61d8c6c991fb25fe2a04696888f1c1a53c41da8e312c764c2cb0994632cde21dc02380f92d5959beb3796a92a665d34a8e8bb1159e49bc71f95dd2c46427c7478e991c823a7c601919f234a527c80d8c6923515d3681194e90b16162480e887708e2444411c953f2b3a5d3433291fd0f4e56f472393252d0a3bcaa8ed111047254fc3ab951d28f2104c97782792e7153967ae84710c1e53ec88894e52cd621dcbd390d89ebb5ad46c391111eba0f1c9e9887710e6444408b938d10dd3d7688896b510e6361c11c83551eb94f4e439939f222211c430782392a7e4f4c2bf93f92c82602c28d902310de4f6c023913f1b995ad643896b52222361c71683c710e254fcba98d9311015d4e23891111b0e38b44388505078e4e7cba997e3235e3fe49bb902322b621dc7c5858b203a37cc19f834d047254fc4398db92d82478c9ed8f852e9a44fc43791fd26a65a84023824700e24cf46958d54ad6b5ad443e56c188e25b02716c8711c5a53ec9538d8708e2183cb3588772abe4444a7290d89c5b5ad443e52a790e24444a6f850508e2183ca9f887306d64a9ca7d887308e221c42828e2d22220daca6f8f071f164ddc9cf858b1b7251448f1886f008e5f8c8d788812a7e51447c2974d23fa21c4282860f2222525c3f593550802546c70c834324c94a9e43b93d322b615fc953886f03ee04b48e994a9008e3d1c44087eb1b72478c93292170ec65dd2b60d6c10da240ca6c3d53f289e21faa74d4e910f1472eac988792396361c7ea887f2b2621e48cb88732f9e3cec43b4fd59106163436e8fd4af9f21fcbe7959310f2465c4398d87100214444408f4b0ec65824a2c86952cb253cc3079076af9f472cbe7922d2b2621e48cb887310de4a6c43e86d724714a6e94d8289050e3cf47df91c126a20da4b5f575390f21a5c34a96592ea548b6ac98879232e21cc6c388711102364c43f4d8790fe564c43c919710e6361c91088829b0f361c43b959310f2465c4398f3b10fd361e440959310f2465c439887f23961b5c91c959310f2361cbe7905310fe465c439922d2d2e2ec48bc8a13240a472c36b8c790a222e6c5498b1110fa2fbc60191ad1502566c9e0959310f2465c439922110fd4f06238949b2cd64f04851907d2c1235dc3ac86290a6e1fecb098aa91a5a601cbef8f26a35b564c43c919710e621fc91685110fd646b42c4858b28a24e9a916d22d2b2621e48cb887310fe21bc8e586d72f9e0d9417196bf247221f2b5fd29b04720a241438f3d2d7e47041e19350a45b2204ac98879232e21cc43f922d23961b5c91c522dab2621e48cb88730a2221c43f5860d099a48b4be7886f2d4a15a47bc92b52b462e6c6c38b111526284cb0a920527ce584ca3193412fb230ac63c905317de5aa46018f891ec648eca1f8e41231a3cb49d48c0b1ec258ac7158f3f18d23fa29d4c87f273e4ea2796d59310f2465c439922110fd406e715901b1e595f3e43d97cf23954d4694d8355006a08e414482cb050e4d44763973923ce0a44145827304ea4484a9c8fb6a75321e443884f72752366c2c59568a39721fcac991cb10f2465c43b88730afe144493b51cba39621fa796cf2d1e7d472e8e5959310f2465c43986bb2471472e43f959310f2465c43991cb0a222204927880129365822927d59310f2361c9279053232e21cc8e588812d2e2ec48bc8c692882284c902851117de2e6c5498b1118f253d4ac98879232e21cc8e588810a221fac8d685890b1651449d354f59502566c30784711e76526c851907f1aee582431486310a6e584c3fd8d2d155253d4bef964724de5774bf191b91f3546b643c860d0a2246b49b3959508ee553c7e996592786151c8ee5441ab2621e48cb922110e5472e8e5887e9b2721e47a58d92a39721bc43e924f0472472c4389351042a00d4b9c959310f20b2ca20980111063cf4a90919710e644c494d949923ce) (q (ReplayFast.packedGroup 2 0x4444a9f83c710f25b44a769342ada344449bb83c710f23ee443d96d110ee15fcc0556d190e64ddc43781fd1f724444a9f96d11f3a3a1a9bbd377244253ec79d5221910653ec9104f3ba6ee3cec44093771f725e6443d4f3b9e7621da9bbd4fb10e621e49bb88770afe36e4a9f8fb92da136e643c860f1b72) (ReplayFast.packedGroup 1 0x1be621e4ac988749be737cc8e58874ab27564ca9f51cba39654fe43f953f08e253ec43c553faa7e513c9bb8fb910f6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x400080000800000000000006000000000000090044020000010000000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x400080000800000000000006000000000000090044020000010000000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleBLeaf.s0 := TripleBLeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x400080000800000000000006000000000000090044020000010000000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [52, 77, 86, 90, 100, 103, 157, 158, 215, 235, 250] 0x400080000800000000000006000000000000090044020000010000000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 26 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 25 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 38 ≠ false
    have hv : Q7.OrbitH7.ext p d 38 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 37) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 50 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 49) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 49 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j10.mp hpred)
  · change Q7.OrbitH7.ext p d 51 ≠ false
    have hv : Q7.OrbitH7.ext p d 51 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 78 ≠ false
    have hv : Q7.OrbitH7.ext p d 78 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 13) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 79 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 14) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 14 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 107 ≠ false
    have hv : Q7.OrbitH7.ext p d 107 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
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
    exact (j3.mp hpred)
