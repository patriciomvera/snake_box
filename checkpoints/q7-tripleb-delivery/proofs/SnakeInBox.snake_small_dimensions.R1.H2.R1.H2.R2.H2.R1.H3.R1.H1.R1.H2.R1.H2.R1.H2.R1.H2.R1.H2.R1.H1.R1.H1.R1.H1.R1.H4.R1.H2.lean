import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2) (leaf 0xd5da4246)) (leaf 0x15e27c4788b)) (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0x13b66f4dc)) (leaf 0x3d86f0d81ae34863056))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1328b4)) (leaf 0x1822c4578ad)) (.fork (.fork (leaf 0xc217c2d81f) (leaf 0x2b3)) (leaf 0x7a0ec0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0xed5d3254)) (leaf 0x17e2844f897)) (.fork (.fork (leaf 0x3383705e0a013c2500e) (leaf 0x14a864)) (leaf 0x3e87b0f41e634859072))) (.fork (.fork (.fork (leaf 0x620bc16811) (leaf 0x11fe38270)) (leaf 0x1822fc5d8af)) (.fork (leaf 0xfe1bc35867) (leaf 0xb6565234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0780b) (leaf 0x12781e)) (leaf 0x1722644b889)) (.fork (.fork (leaf 0xc611421803) (leaf 0x148e8a512)) (leaf 0x3d0760e81ca31052064))) (.fork (.fork (.fork (leaf 0xd60ec15823) (leaf 0x13583a)) (leaf 0x3d85f0b816e2c853096)) (.fork (leaf 0x3983b0680ce18823026) (leaf 0x2023f44087d)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0xfc5f13e0)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x1b21842c855) (leaf 0x1508f0)) (leaf 0x6a054))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419014) (leaf 0x12fe5827a)) (leaf 0x1ba3346284d)) (.fork (leaf 0x104177) (leaf 0xc6d8623e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 0 (by decide)),(inc h 10 6 (by decide))⟩,(up h 71 [69, 79, 87] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 39 6 (by decide))⟩,(low h 107 [108, 105, 111, 99, 123, 43] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 88 [87, 86, 96] (by decide))⟩,⟨⟨(up h 47 [48, 45, 15] (by decide)),(start h 1 (by decide))⟩,(cycle h [13, 14, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(inc h 17 4 (by decide))⟩,(up h 79 [80, 75, 95] (by decide))⟩,⟨⟨(low h 39 [40, 37, 47, 55, 7, 103] (by decide)),(pinD h 49 0 (by decide))⟩,(low h 121 [122, 123, 125, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 8] (by decide)),(inc h 31 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩,⟨(up h 55 [53, 51, 63] (by decide)),(inc h 1 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 39] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 76 [75, 68, 92] (by decide))⟩,⟨⟨(up h 33 [34, 49, 1] (by decide)),(prev h 43 5 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 21 [17, 29, 53] (by decide)),(pinD h 28 0 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩,⟨(low h 51 [52, 49, 59, 35, 19, 115] (by decide)),(cycle h [62, 64, 126, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(prev h 21 6 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(up h 44 [42, 48, 108] (by decide)),(pinD h 55 1 (by decide))⟩,(filled h 41 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 10, 58, 90] (by decide)),(inc h 36 4 (by decide))⟩,(up h 102 [98, 110, 38] (by decide))⟩,⟨(bitC h 58 0 1 (by decide)),(inc h 6 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0xdc5b1360)) (leaf 0x16a2744c895)) (.fork (.fork (leaf 0x820fc1b81f) (leaf 0x14267d4f8)) (leaf 0x1c23746a8cd))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x10d613424)) (leaf 0x1e62d4598a3)) (.fork (leaf 0xd619c31823) (leaf 0x1622bc1882f)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d813) (leaf 0xf4de2258)) (leaf 0x14227c4c821)) (.fork (.fork (leaf 0xe616c2a853) (leaf 0x1656c3584)) (leaf 0x1ee3cc6b8b7))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x13b846)) (leaf 0x1ca334648c5)) (.fork (leaf 0x1ea1d439865) (leaf 0xbf57723a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40a813) (leaf 0xe6dc6250)) (leaf 0x17627c4d88b)) (.fork (.fork (leaf 0x18e19c27847) (leaf 0x150e9a28c)) (leaf 0x1fa3b4728cd))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x117e2826c)) (leaf 0x1f62ec4d83b)) (.fork (leaf 0x3a83d06e0d81ac3102a) (leaf 0x1ea3946a8c5)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f81d) (leaf 0x1025fd260)) (leaf 0x1762b4558a3)) (.fork (.fork (leaf 0xfa1742d855) (leaf 0x1816fb2a8)) (leaf 0x12222408809))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x13666527e)) (leaf 0x1e635c698c3)) (.fork (leaf 0x15224444809) (leaf 0xce595242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(prev h 12 5 (by decide))⟩,(up h 74 [76, 78, 90] (by decide))⟩,⟨⟨(up h 31 [32, 27, 15] (by decide)),(prev h 41 6 (by decide))⟩,(up h 110 [112, 106, 102] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(prev h 26 5 (by decide))⟩,(up h 89 [90, 81, 121] (by decide))⟩,⟨(up h 49 [51, 53, 17] (by decide)),(cycle h [23, 24, 87, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 9, 45] (by decide)),(inc h 19 5 (by decide))⟩,(up h 80 [79, 76, 16] (by decide))⟩,⟨⟨(up h 41 [42, 45, 57] (by decide)),(prev h 51 6 (by decide))⟩,(up h 123 [121, 107, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩,⟨(up h 58 [57, 50, 122] (by decide)),(inc h 4 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 26, 42] (by decide)),(inc h 15 5 (by decide))⟩,(up h 77 [79, 69, 93] (by decide))⟩,⟨⟨(up h 35 [39, 51, 99] (by decide)),(inc h 45 7 (by decide))⟩,(up h 118 [114, 126, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 29 5 (by decide))⟩,(up h 93 [77, 125, 29] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 21, 117] (by decide)),(cycle h [98, 106, 114, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 80] (by decide)),(inc h 23 4 (by decide))⟩,(up h 85 [86, 81, 93] (by decide))⟩,⟨⟨(up h 46 [45, 42, 62] (by decide)),(inc h 59 6 (by decide))⟩,(cycle h [4, 8, 68, 72] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(inc h 38 3 (by decide))⟩,(up h 105 [107, 97, 121] (by decide))⟩,⟨(up h 68 [72, 84, 4] (by decide)),(inc h 8 5 (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c05803) (leaf 0xd95ab248)) (leaf 0x16228448889)) (.fork (.fork (leaf 0x820f41a81d) (leaf 0x13f677282)) (leaf 0x1f23646b899))) (.fork (.fork (.fork (leaf 0xce0dc13823) (leaf 0x10ae0e264)) (leaf 0x1622b454831)) (.fork (leaf 0x1021842e851) (leaf 0xda19416825)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0e81b) (leaf 0xf0dda256)) (leaf 0x2f85009f1342584701e)) (.fork (.fork (leaf 0x1a21442784d) (leaf 0x1616bb296)) (leaf 0x1ea3cc72875))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x13a844)) (leaf 0x17e2ec4f83f)) (.fork (leaf 0x1e61dc39863) (leaf 0xba56d236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x240280300400440700c) (leaf 0xe3dc037e)) (leaf 0x13e2744d893)) (.fork (.fork (leaf 0x18a15426845) (leaf 0x14ce9228a)) (leaf 0x1e23a472869))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x114e22442)) (leaf 0x1f62f45d83b)) (.fork (leaf 0x1d21e434867) (leaf 0x14227c4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e03e0680b00e) (leaf 0xff5f725e)) (leaf 0x1722a453889)) (.fork (.fork (leaf 0x3683d05e0b816c2901a) (leaf 0x17a6ed2a4)) (leaf 0x2402803004003004))) (.fork (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x13365f4bc)) (leaf 0x1e234466851)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0xca58d240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 33, 65] (by decide)),(inc h 11 6 (by decide))⟩,(up h 72 [68, 80, 88] (by decide))⟩,⟨⟨(up h 30 [32, 26, 14] (by decide)),(inc h 40 7 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 51] (by decide)),(inc h 25 7 (by decide))⟩,(up h 88 [86, 84, 24] (by decide))⟩,⟨(up h 48 [46, 40, 64] (by decide)),(cycle h [18, 22, 50, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 45] (by decide)),(inc h 18 4 (by decide))⟩,(low h 79 [80, 77, 75, 71, 95, 15] (by decide))⟩,⟨⟨(up h 40 [39, 38, 104] (by decide)),(inc h 50 5 (by decide))⟩,(up h 122 [121, 114, 58] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 95 [93, 79, 31] (by decide))⟩,⟨(up h 57 [59, 49, 121] (by decide)),(inc h 2 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 8 [7, 6, 16, 24, 40, 72] (by decide)),(prev h 14 6 (by decide))⟩,(up h 77 [78, 79, 73] (by decide))⟩,⟨⟨(up h 34 [38, 42, 98] (by decide)),(inc h 44 6 (by decide))⟩,(up h 116 [114, 120, 52] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(prev h 28 6 (by decide))⟩,(up h 93 [94, 125, 29] (by decide))⟩,⟨(up h 52 [51, 60, 116] (by decide)),(cycle h [77, 78, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [13, 11, 7, 31, 47, 79] (by decide)),(inc h 22 5 (by decide))⟩,(up h 84 [83, 92, 68] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 61, 13, 109] (by decide)),(inc h 57 6 (by decide))⟩,(row h 3 0 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 11, 91] (by decide)),(prev h 37 4 (by decide))⟩,(up h 104 [102, 120, 40] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(inc h 7 4 (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0xdf5b724c)) (leaf 0x16e27c4b893)) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x145e84286)) (leaf 0x1ba3344e85d))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x110619268)) (leaf 0x1e62ec59893)) (.fork (leaf 0x3903a06c0d019431024) (leaf 0xde19c27847)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0xf8dea25a)) (leaf 0x1822844e821)) (.fork (.fork (leaf 0x103153) (leaf 0x14e8ec)) (leaf 0x87))) (.fork (.fork (.fork (leaf 0xe60ec19813) (leaf 0x13c8c8)) (leaf 0x1a232463889)) (.fork (leaf 0x1ea1d432855) (leaf 0xc357f23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0xe95cb252)) (leaf 0x1ba2f44e81d)) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0x156ea6290)) (leaf 0x1f63dc798e3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1300e) (leaf 0x11be3026e)) (leaf 0x1822f45d8b5)) (.fork (leaf 0x1da1b435865) (leaf 0xb255d2b8)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e811) (leaf 0x131832)) (leaf 0x1622bc5388f)) (.fork (.fork (leaf 0xc21742681d) (leaf 0x1568fc)) (leaf 0xde13c1780f))) (.fork (.fork (.fork (leaf 0x760cc1581b) (leaf 0x1386694d0)) (leaf 0x3d06e0d81aa34862054)) (.fork (leaf 0x19623c45883) (leaf 0xd1d9c336))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(inc h 13 4 (by decide))⟩,(up h 75 [73, 79, 91] (by decide))⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(inc h 42 6 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(inc h 27 4 (by decide))⟩,(up h 89 [93, 73, 121] (by decide))⟩,⟨(low h 50 [49, 52, 54, 58, 18, 114] (by decide)),(cycle h [35, 39, 51, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(inc h 20 6 (by decide))⟩,(up h 80 [78, 96, 16] (by decide))⟩,⟨⟨(bitC h 40 0 1 (by decide)),(pinD h 53 1 (by decide))⟩,(forced h 2 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 9, 57] (by decide)),(pinD h 35 1 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩,⟨(up h 58 [50, 42, 122] (by decide)),(inc h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(inc h 16 3 (by decide))⟩,(up h 78 [94, 110, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 47 5 (by decide))⟩,(up h 121 [123, 125, 113] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 19, 31, 7, 55, 87] (by decide)),(inc h 30 6 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩,⟨(up h 54 [53, 50, 118] (by decide)),(prev h 0 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 80] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 87 [88, 83, 71] (by decide))⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(pinD h 61 1 (by decide))⟩,(cycle h [7, 23, 39, 55] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 13] (by decide)),(prev h 38 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 42] (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(prev h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x80) (leaf 0x124898)) (leaf 0x16224447889)) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1418d2)) (leaf 0x1b235c6a899))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x109e0c264)) (leaf 0x1622bc54831)) (.fork (.fork (leaf 0xfe17c2d81f) (leaf 0x2bb)) (leaf 0x13e26c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0xeedd63aa)) (leaf 0x3785f0a013e2584701e)) (.fork (.fork (leaf 0x1b82f05009e1282300e) (leaf 0x15e6b5568)) (leaf 0x1f23d4798e5))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x121e3c272)) (leaf 0x17e2ec5789f)) (.fork (leaf 0xde1ac2782f) (leaf 0xb8569236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c1780f) (leaf 0xe2dbe37a)) (leaf 0x1b22644a889)) (.fork (.fork (leaf 0xaa13422843) (leaf 0x149e8c516)) (leaf 0x3d0760e81ca38852064))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x113e2043e)) (leaf 0x1722dc54839)) (.fork (leaf 0xd219c32849) (leaf 0x17a2d44e895)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x12f8ae)) (leaf 0x16e2bc53827)) (.fork (.fork (leaf 0x1b21642a819) (leaf 0x176ee62a2)) (leaf 0x7506a))) (.fork (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x13e84c)) (leaf 0x3b0680cd1943104604c)) (.fork (leaf 0x1021f43685d) (leaf 0xc8589310))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 0 (by decide)),(pinD h 11 1 (by decide))⟩,(up h 72 [71, 68, 88] (by decide))⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 40 1 (by decide))⟩,(up h 108 [107, 106, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(inc h 25 5 (by decide))⟩,(up h 88 [87, 84, 24] (by decide))⟩,⟨⟨(up h 47 [45, 63, 15] (by decide)),(start h 5 (by decide))⟩,(cycle h [13, 15, 77, 79] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(prev h 17 7 (by decide))⟩,(low h 79 [80, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 7] (by decide)),(prev h 49 6 (by decide))⟩,(up h 122 [121, 124, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(inc h 32 4 (by decide))⟩,(up h 95 [93, 87, 79] (by decide))⟩,⟨(up h 55 [53, 39, 23] (by decide)),(inc h 2 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [23, 39, 71] (by decide)),(prev h 14 4 (by decide))⟩,(up h 76 [74, 68, 108] (by decide))⟩,⟨⟨(up h 34 [33, 38, 42] (by decide)),(prev h 43 7 (by decide))⟩,(low h 114 [113, 116, 118, 122, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(prev h 28 4 (by decide))⟩,(up h 92 [91, 84, 28] (by decide))⟩,⟨(up h 52 [51, 50, 36] (by decide)),(cycle h [74, 78, 90, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(pinD h 22 1 (by decide))⟩,(up h 83 [87, 91, 19] (by decide))⟩,⟨⟨(up h 44 [42, 12, 108] (by decide)),(inc h 56 6 (by decide))⟩,(filled h 52 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 31, 91] (by decide)),(pinD h 37 0 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩,⟨(up h 62 [64, 54, 46] (by decide)),(prev h 6 7 (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0xdd5b3364)) (leaf 0x1aa2744a815)) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1438d6)) (leaf 0x1ba3546685d))) (.fork (.fork (.fork (leaf 0xd60b415823) (leaf 0x10e615428)) (leaf 0x1e62ec5b8b3)) (.fork (leaf 0xe61ac31823) (leaf 0x7e0ec1b833)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d813) (leaf 0x12d8aa)) (leaf 0x1822844f821)) (.fork (.fork (leaf 0xe616c29813) (leaf 0x168eca29a)) (leaf 0x3f47d0f41d83705e07c))) (.fork (.fork (.fork (leaf 0x760dc19813) (leaf 0x12964b276)) (leaf 0x1ca33462845)) (.fork (leaf 0xf21d42a835) (leaf 0xc157b2f4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0xe7dc8250)) (leaf 0x17a2744d81d)) (.fork (.fork (leaf 0xb212422809) (leaf 0x153ea028e)) (leaf 0x3dc3f8780ef1d43986706e))) (.fork (.fork (.fork (leaf 0x15e0fc1882f) (leaf 0x1378be)) (leaf 0x3e85f0bc1762c84d03a)) (.fork (leaf 0xe21b43582d) (leaf 0x1ea3cc728e3)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1035ff260)) (leaf 0x1762bc5588b)) (.fork (.fork (leaf 0x1ba1742d84d) (leaf 0x184f022aa)) (leaf 0x7a0b40e80d))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0x1376674cc)) (leaf 0x3d06e0d51a43104a054)) (.fork (leaf 0x1922a444809) (leaf 0x122894))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(prev h 12 7 (by decide))⟩,(up h 74 [78, 106, 10] (by decide))⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(pinD h 42 1 (by decide))⟩,(up h 110 [106, 102, 46] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 53] (by decide)),(prev h 26 7 (by decide))⟩,(up h 89 [91, 93, 121] (by decide))⟩,⟨(up h 49 [53, 57, 17] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 45] (by decide)),(pinD h 20 1 (by decide))⟩,(up h 80 [79, 96, 16] (by decide))⟩,⟨⟨(up h 41 [45, 57, 9] (by decide)),(inc h 52 6 (by decide))⟩,(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 9] (by decide)),(inc h 34 5 (by decide))⟩,(up h 98 [102, 114, 34] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(prev h 4 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(inc h 15 7 (by decide))⟩,(up h 78 [77, 94, 14] (by decide))⟩,⟨⟨(up h 36 [34, 44, 4] (by decide)),(inc h 46 6 (by decide))⟩,(low h 119 [120, 117, 115, 127, 103, 55] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 87] (by decide)),(pinD h 30 1 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩,⟨(up h 54 [53, 56, 22] (by decide)),(cycle h [113, 114, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(inc h 23 6 (by decide))⟩,(up h 85 [87, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 38, 110] (by decide)),(inc h 60 6 (by decide))⟩,(cycle h [6, 14, 22, 30] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(prev h 38 5 (by decide))⟩,(low h 106 [105, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(pinD h 9 1 (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11206408809) (leaf 0xdb5af24a)) (leaf 0x3485909a12c25049812)) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x14167b284)) (leaf 0x1f23646a8c9))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x10c611266)) (leaf 0x1e62dc5a8b3)) (.fork (leaf 0xd619431843) (leaf 0x620bc1682b)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x12c828)) (leaf 0x1c22844f89d)) (.fork (.fork (leaf 0xc214427811) (leaf 0x1626bd578)) (leaf 0x1ea3946a8b5))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x125643484)) (leaf 0x19631c61883)) (.fork (leaf 0x3c83d0760e81cc31032) (leaf 0xbd5732e4))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1288a0)) (leaf 0x1762744d893)) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x14685c)) (leaf 0x1d239464869))) (.fork (.fork (.fork (leaf 0x15a1b416825) (leaf 0x1368bc)) (leaf 0x1762cc5583b)) (.fork (leaf 0x3a83d06e0d61882502a) (leaf 0x17e2ec578ab)))) (.fork (.fork (.fork (.fork (leaf 0x2781f02003e0680b00e) (leaf 0x1005f93f0)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xc21742d855) (leaf 0x17def42a6)) (leaf 0x11620c05803))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0x1346614c0)) (leaf 0x1ae35469893)) (.fork (leaf 0x14624c41803) (leaf 0x121812))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 12, 68] (by decide)),(inc h 12 3 (by decide))⟩,(low h 73 [74, 75, 77, 89, 105, 9] (by decide))⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(inc h 41 4 (by decide))⟩,(up h 108 [106, 100, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(inc h 26 3 (by decide))⟩,(up h 89 [90, 91, 121] (by decide))⟩,⟨(up h 49 [50, 53, 33] (by decide)),(cycle h [21, 22, 23, 24] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 80 [79, 78, 112] (by decide))⟩,⟨⟨(up h 40 [39, 48, 8] (by decide)),(prev h 50 7 (by decide))⟩,(up h 122 [114, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(prev h 33 4 (by decide))⟩,(up h 97 [99, 101, 65] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 25, 121] (by decide)),(prev h 3 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 77 [78, 73, 93] (by decide))⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 45 0 (by decide))⟩,(up h 116 [114, 100, 52] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 54, 86] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 93 [89, 85, 29] (by decide))⟩,⟨(low h 53 [55, 49, 61, 37, 21, 117] (by decide)),(cycle h [85, 87, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 79] (by decide)),(prev h 22 7 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 48, 42] (by decide)),(inc h 58 6 (by decide))⟩,(cycle h [1, 5, 65, 69] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(prev h 37 6 (by decide))⟩,(up h 105 [106, 107, 73] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(pinD h 8 0 (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0440780b) (leaf 0xe05b924c)) (leaf 0x1ae27c4b817)) (.fork (.fork (leaf 0x10413f) (leaf 0x144858)) (leaf 0x1e6394718c3))) (.fork (.fork (.fork (leaf 0x760bc1580b) (leaf 0x11161b268)) (leaf 0x3d85f0b71642984b036)) (.fork (leaf 0xee19c31847) (leaf 0xda1ac32863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0xfb5ef25c)) (leaf 0x388590aa14c29051822)) (.fork (.fork (leaf 0x1aa15429815) (leaf 0x14f8ee)) (leaf 0x5b036))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x12d653278)) (leaf 0x1d232462889)) (.fork (leaf 0x1ee1dc39837) (leaf 0xc4d82302))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0xeb5cf252)) (leaf 0x3705009d1342504601c)) (.fork (.fork (leaf 0xbe1442780f) (leaf 0x1498e2)) (leaf 0x1e638c59873))) (.fork (.fork (.fork (leaf 0x2b81f03005e0a81300e) (leaf 0x11de34270)) (leaf 0x17a2ec5689d)) (.fork (leaf 0xda1942682d) (leaf 0xb4561234)))) (.fork (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x105e04406)) (leaf 0x3b85f0b015e2a84702e)) (.fork (.fork (leaf 0x1ba1742a81d) (leaf 0x1578fe)) (leaf 0xea1541a815))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0x13a66d4d8)) (leaf 0x3d86f0d71a43184b056)) (.fork (leaf 0x19a2b44888d) (leaf 0x123896))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 5, 39] (by decide)),(inc h 13 6 (by decide))⟩,(up h 75 [79, 107, 11] (by decide))⟩,⟨⟨(bitC h 30 0 1 (by decide)),(pinD h 43 0 (by decide))⟩,(up h 113 [114, 121, 97] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 5] (by decide)),(inc h 27 6 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [49, 59, 35] (by decide)),(cycle h [49, 50, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(inc h 21 4 (by decide))⟩,(low h 81 [82, 83, 85, 89, 113, 17] (by decide))⟩,⟨⟨(up h 42 [41, 10, 106] (by decide)),(pinD h 54 1 (by decide))⟩,(filled h 26 (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(inc h 35 6 (by decide))⟩,(up h 100 [98, 116, 68] (by decide))⟩,⟨(up h 59 [57, 27, 123] (by decide)),(prev h 5 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(inc h 16 7 (by decide))⟩,(low h 78 [77, 80, 74, 70, 110, 14] (by decide))⟩,⟨⟨(up h 39 [40, 47, 7] (by decide)),(pinD h 48 1 (by decide))⟩,(up h 121 [113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 87] (by decide)),(inc h 31 3 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩,⟨(up h 54 [50, 38, 22] (by decide)),(inc h 1 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(prev h 24 4 (by decide))⟩,(low h 87 [88, 85, 95, 71, 119, 23] (by decide))⟩,⟨⟨(up h 46 [42, 14, 110] (by decide)),(pinD h 62 1 (by decide))⟩,(cycle h [10, 26, 42, 58] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(prev h 39 4 (by decide))⟩,(low h 107 [105, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [72, 86, 102] (by decide)),(pinD h 10 1 (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8) (leaf 0xd65a5348)) (leaf 0x12223c46889)) (.fork (.fork (leaf 0x820f41d835) (leaf 0x13be704de)) (leaf 0x1b235c6a8c9))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x10960b264)) (leaf 0x1e22c4578ad)) (.fork (.fork (leaf 0xbe16c2781f) (leaf 0x2b7)) (leaf 0x13a26c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0xb20840c809) (leaf 0xee5d5254)) (leaf 0x13e26c4b88f)) (.fork (.fork (leaf 0x3382f05009e1282300e) (leaf 0x15deb4294)) (leaf 0x3e87b0f41e638869072))) (.fork (.fork (.fork (leaf 0x820c417829) (leaf 0x1398c2)) (leaf 0x17e2ec5b8af)) (.fork (leaf 0xde1ac3382f) (leaf 0x11b806))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0f80f) (leaf 0xe25bd24e)) (leaf 0x1422644a889)) (.fork (.fork (leaf 0xc614c21803) (leaf 0x14968b514)) (leaf 0x3d0740e51c431052064))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0x11361f26a)) (leaf 0x1722dc5a899)) (.fork (leaf 0x3983b06e0d019c31026) (leaf 0x1ba3344e88d)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0d817) (leaf 0xfcdf23e2)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf21642a819) (leaf 0x173ee02a0)) (leaf 0x72064))) (.fork (.fork (.fork (leaf 0x2d01e03806a0c812014) (leaf 0x130e5a27a)) (leaf 0x3b06e0d019a3104604c)) (.fork (leaf 0x102a03) (leaf 0xc758730c))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 0 (by decide)),(prev h 10 7 (by decide))⟩,(up h 72 [71, 70, 68] (by decide))⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(prev h 39 7 (by decide))⟩,(up h 108 [107, 106, 100] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(inc h 25 4 (by decide))⟩,(up h 88 [87, 86, 120] (by decide))⟩,⟨⟨(up h 47 [45, 39, 15] (by decide)),(start h 3 (by decide))⟩,(cycle h [13, 14, 77, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 44] (by decide)),(inc h 17 6 (by decide))⟩,(up h 79 [77, 75, 71] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 7, 103] (by decide)),(inc h 49 5 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 57] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 20, 32] (by decide)),(pinD h 32 1 (by decide))⟩,(up h 95 [93, 91, 87] (by decide))⟩,⟨(up h 55 [53, 51, 23] (by decide)),(pinD h 2 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 23, 39] (by decide)),(inc h 14 3 (by decide))⟩,(up h 76 [74, 80, 68] (by decide))⟩,⟨⟨(up h 33 [41, 49, 1] (by decide)),(prev h 43 6 (by decide))⟩,(low h 114 [113, 116, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(inc h 28 3 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 19, 115] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 11] (by decide)),(prev h 21 7 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 55 7 (by decide))⟩,(filled h 49 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 10, 90] (by decide)),(inc h 36 6 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 0 (by decide)),(prev h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a0340380600b) (leaf 0xdcdb2362)) (leaf 0x1aa2d44c895)) (.fork (.fork (leaf 0x7e0ec1b81f) (leaf 0x142e7e4fa)) (leaf 0x1fa3746a8cd))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x10de14426)) (leaf 0x1762dc598a3)) (.fork (leaf 0xe619c31823) (leaf 0x7a0ec1a833)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0f81b) (leaf 0xf5de4258)) (leaf 0x1c22844f891)) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0x165ec4586)) (leaf 0x1fa3ec798bb))) (.fork (.fork (.fork (leaf 0xe60d419813) (leaf 0x128649276)) (leaf 0x1ca354668c5)) (.fork (leaf 0x1ea1d439835) (leaf 0xc05792f0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0740c815) (leaf 0xe75c7250)) (leaf 0x1422744d895)) (.fork (.fork (leaf 0xa212423809) (leaf 0x1478de)) (leaf 0x1da394668ad))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0x118e2a26c)) (leaf 0x3e85e0bb1642a84d03a)) (.fork (leaf 0x1e83706c0d61882502a) (leaf 0x1ea3cc6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f811) (leaf 0x102dfe260)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1742d84d) (leaf 0x15587a)) (leaf 0x15222414809))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0x136e664ca)) (leaf 0x1e635c69853)) (.fork (leaf 0x15226444809) (leaf 0xcf597242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 5 [6, 7, 13, 21, 37, 69] (by decide)),(prev h 12 6 (by decide))⟩,(up h 74 [76, 90, 106] (by decide))⟩,⟨⟨(up h 31 [29, 27, 15] (by decide)),(prev h 41 7 (by decide))⟩,(up h 110 [106, 102, 126] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(prev h 26 6 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨(up h 49 [51, 57, 17] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 45] (by decide)),(inc h 19 7 (by decide))⟩,(up h 80 [79, 72, 112] (by decide))⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 51 7 (by decide))⟩,(up h 125 [126, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 9, 57] (by decide)),(inc h 34 3 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩,⟨(up h 58 [57, 26, 122] (by decide)),(prev h 4 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 42] (by decide)),(inc h 15 6 (by decide))⟩,(up h 78 [77, 80, 74] (by decide))⟩,⟨⟨(up h 36 [35, 40, 4] (by decide)),(pinD h 46 1 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 29 7 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 21] (by decide)),(cycle h [105, 106, 121, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 8, 80] (by decide)),(inc h 23 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 46 [45, 38, 62] (by decide)),(pinD h 60 0 (by decide))⟩,(cycle h [4, 20, 68, 84] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(prev h 38 4 (by decide))⟩,(up h 105 [107, 121, 41] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 8 7 (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c09803) (leaf 0x12581a)) (leaf 0x1a22c448889)) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x142854)) (leaf 0x1c23646a8c9))) (.fork (.fork (.fork (leaf 0x14e19c17827) (leaf 0x133836)) (leaf 0x1762dc5a8b3)) (.fork (leaf 0xce19431843) (leaf 0x7e0dc17827)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0xf1ddc256)) (leaf 0x14227c4e891)) (.fork (.fork (leaf 0xe214427849) (leaf 0x161ebc576)) (leaf 0x1ea3cc6a875))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x124e42274)) (leaf 0x17e2dc4f83f)) (.fork (leaf 0x3c83d0760e618829032) (leaf 0xbc5712e0))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0xe45c1380)) (leaf 0x17627c4e89b)) (.fork (.fork (leaf 0x18a1942a845) (leaf 0x14d69328a)) (leaf 0x1f23a4728a9))) (.fork (.fork (.fork (leaf 0x15a1b41882d) (leaf 0x115623444)) (leaf 0x17e2ec4d83b)) (.fork (leaf 0x1d21a433829) (leaf 0x17e2ec4f89b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d016) (leaf 0xffdf825e)) (leaf 0x1722a452889)) (.fork (.fork (leaf 0x3683d05e0b816c2904a) (leaf 0x153876)) (leaf 0x3f07c0f01c030040))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0x133e604be)) (leaf 0x1ae354698c3)) (.fork (leaf 0x14622c41803) (leaf 0xcb58f240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 33, 65] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 72 [68, 88, 104] (by decide))⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(pinD h 41 0 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 51, 83] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨(up h 49 [50, 51, 33] (by decide)),(cycle h [19, 23, 27, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(inc h 18 6 (by decide))⟩,(up h 80 [79, 78, 72] (by decide))⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(prev h 50 6 (by decide))⟩,(up h 122 [121, 106, 58] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(inc h 33 3 (by decide))⟩,(up h 95 [91, 79, 31] (by decide))⟩,⟨(low h 57 [59, 61, 49, 41, 25, 121] (by decide)),(prev h 3 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(prev h 14 7 (by decide))⟩,(up h 77 [78, 79, 93] (by decide))⟩,⟨⟨(up h 34 [42, 50, 98] (by decide)),(inc h 44 7 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 54, 86] (by decide)),(prev h 28 7 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩,⟨(up h 52 [51, 20, 116] (by decide)),(cycle h [77, 79, 93, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 31, 47, 79] (by decide)),(inc h 22 6 (by decide))⟩,(up h 84 [82, 92, 68] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 109] (by decide)),(pinD h 58 0 (by decide))⟩,(row h 63 0 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 37 5 (by decide))⟩,(up h 105 [106, 107, 97] (by decide))⟩,⟨(up h 65 [69, 81, 1] (by decide)),(inc h 7 6 (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0xdfdb824c)) (leaf 0x1ae2dc4b893)) (.fork (.fork (leaf 0x17e0fc1781f) (leaf 0x146685286)) (leaf 0x1fe37c6b89f))) (.fork (.fork (.fork (leaf 0x760bc15823) (leaf 0x110e1a268)) (leaf 0x16a2944a835)) (.fork (leaf 0xd219c31847) (leaf 0x20238440861)))) (.fork (.fork (.fork (.fork (leaf 0x13a1741081d) (leaf 0x12e8ac)) (leaf 0x15629c51883)) (.fork (.fork (leaf 0xaa14c22815) (leaf 0x16ced229c)) (leaf 0x4f01e))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x12c651278)) (leaf 0x1d232463889)) (.fork (leaf 0xf21dc33837) (leaf 0xc3d802fe))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12e0dc0f817) (leaf 0xea5cd252)) (leaf 0x3705e0a013a2684601c)) (.fork (.fork (leaf 0x1b02e05009a1282200c) (leaf 0x157ea8290)) (leaf 0x1ee3cc71873))) (.fork (.fork (.fork (leaf 0x2b83703005e0a81300e) (leaf 0x138840)) (leaf 0x17a2ec5a8ad)) (.fork (leaf 0xda1ac2682d) (leaf 0xb355f2bc)))) (.fork (.fork (.fork (.fork (leaf 0x660ac11803) (leaf 0x105603262)) (leaf 0x15e29c4782f)) (.fork (.fork (leaf 0x1ba1742a84d) (leaf 0x188f0a2ac)) (leaf 0xba1540e815))) (.fork (.fork (.fork (leaf 0x1760ec1981b) (leaf 0x1408d0)) (leaf 0x1ee37c6c8d7)) (.fork (leaf 0x19a2b44688b) (leaf 0xd2d9e33a))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(inc h 13 5 (by decide))⟩,(up h 75 [73, 91, 107] (by decide))⟩,⟨⟨(up h 31 [23, 15, 95] (by decide)),(inc h 42 7 (by decide))⟩,(up h 111 [107, 127, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 29] (by decide)),(inc h 27 5 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨(up h 51 [52, 49, 35] (by decide)),(cycle h [48, 64, 112, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 46, 78] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 81 [83, 85, 65] (by decide))⟩,⟨⟨(up h 42 [41, 34, 10] (by decide)),(inc h 53 7 (by decide))⟩,(filled h 14 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(inc h 35 4 (by decide))⟩,(up h 100 [99, 116, 68] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(prev h 5 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [15, 27, 75] (by decide)),(inc h 16 5 (by decide))⟩,(low h 78 [77, 80, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 6] (by decide)),(inc h 47 7 (by decide))⟩,(up h 121 [123, 113, 57] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 7, 55, 87] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩,⟨(up h 54 [53, 38, 22] (by decide)),(prev h 0 7 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 1] (by decide)),(inc h 24 3 (by decide))⟩,(up h 87 [83, 71, 23] (by decide))⟩,⟨⟨(up h 46 [42, 38, 110] (by decide)),(inc h 61 7 (by decide))⟩,(cycle h [10, 14, 42, 46] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 93] (by decide)),(pinD h 39 1 (by decide))⟩,(up h 107 [108, 111, 123] (by decide))⟩,⟨(up h 70 [69, 86, 102] (by decide)),(prev h 9 7 (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c05803) (leaf 0xd85a9248)) (leaf 0x14224446889)) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x13e675282)) (leaf 0x1c23646b899))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x10a60d264)) (leaf 0x1622bc48831)) (.fork (.fork (leaf 0x1be17c2781f) (leaf 0x2bf)) (leaf 0x14227c1081f)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d80b) (leaf 0x12b8a6)) (leaf 0x3785f0a013e2684b01e)) (.fork (.fork (leaf 0xc21442784d) (leaf 0x15eeb656a)) (leaf 0x1ea3cc728d5))) (.fork (.fork (.fork (leaf 0x1620c416811) (leaf 0x122e3e272)) (leaf 0x17e2ec5783f)) (.fork (leaf 0xde19c2782f) (leaf 0xb956b236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6204406809) (leaf 0xe35bf37c)) (leaf 0x1b22844c889)) (.fork (.fork (leaf 0xaa13424845) (leaf 0x14c69128a)) (leaf 0x1e23a4728c9))) (.fork (.fork (.fork (leaf 0x620b41280d) (leaf 0x114621440)) (leaf 0x1f62f45d8ab)) (.fork (leaf 0x1d21a433865) (leaf 0x1ea3545a895)))) (.fork (.fork (.fork (.fork (leaf 0x3e06c0b80f) (leaf 0xfedf625e)) (leaf 0x34c398570a814e28843026)) (.fork (.fork (leaf 0x3683d05c0b61482501a) (leaf 0x152874)) (leaf 0x2102202402803004))) (.fork (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x132e5e27c)) (leaf 0x1a233464851)) (.fork (leaf 0x1021fc3b83f) (leaf 0x120890))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 65] (by decide)),(inc h 11 4 (by decide))⟩,(up h 72 [70, 68, 80] (by decide))⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 40 5 (by decide))⟩,(up h 108 [107, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(inc h 25 6 (by decide))⟩,(up h 88 [87, 72, 24] (by decide))⟩,⟨⟨(up h 47 [39, 15, 111] (by decide)),(start h 7 (by decide))⟩,(cycle h [15, 16, 79, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 5] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 79 [80, 77, 75, 95, 111, 15] (by decide))⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 49 7 (by decide))⟩,(up h 122 [121, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 88] (by decide)),(inc h 32 6 (by decide))⟩,(up h 95 [93, 87, 31] (by decide))⟩,⟨(up h 55 [51, 39, 23] (by decide)),(inc h 2 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [6, 4, 24] (by decide)),(prev h 14 5 (by decide))⟩,(up h 76 [80, 68, 108] (by decide))⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(inc h 44 5 (by decide))⟩,(up h 116 [114, 120, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 6] (by decide)),(prev h 28 5 (by decide))⟩,(up h 93 [94, 85, 125] (by decide))⟩,⟨(up h 52 [51, 50, 116] (by decide)),(cycle h [74, 90, 106, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 11, 7] (by decide)),(inc h 22 4 (by decide))⟩,(low h 83 [84, 81, 87, 67, 115, 19] (by decide))⟩,⟨⟨(low h 45 [46, 41, 37, 61, 13, 109] (by decide)),(pinD h 57 0 (by decide))⟩,(row h 0 0 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 59, 91] (by decide)),(inc h 37 3 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩,⟨(up h 63 [64, 59, 31] (by decide)),(pinD h 7 1 (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x12689c)) (leaf 0x1ae27c4c897)) (.fork (.fork (leaf 0x17e0fc1d81f) (leaf 0x145683286)) (leaf 0x1ba3544e85d))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x1348b8)) (leaf 0x1e62dc598a3)) (.fork (leaf 0x101163) (leaf 0x1722dc1c837)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0xf7de825a)) (leaf 0x1422744c821)) (.fork (.fork (leaf 0x2a4348390560a814c21012) (leaf 0x1696cb594)) (leaf 0x85))) (.fork (.fork (.fork (leaf 0xe60dc19813) (leaf 0x12a64d276)) (leaf 0x38c398670c818e30843046)) (.fork (leaf 0xfa1d42a835) (leaf 0x11e88c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a1541a815) (leaf 0x129822)) (leaf 0x17a2844e81d)) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0x148860)) (leaf 0x3c4770ec1d034058070))) (.fork (.fork (.fork (leaf 0x15e1bc1882f) (leaf 0x11ae2e26e)) (leaf 0x2f85e0bb1642a84d03a)) (.fork (leaf 0xda1ac3284d) (leaf 0xb155b2b4)))) (.fork (.fork (.fork (.fork (leaf 0x820840e811) (leaf 0x103e00260)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0x1ba1742d81d) (leaf 0x185703604)) (leaf 0x13a2340e80d))) (.fork (.fork (.fork (leaf 0x1720e41a819) (leaf 0x137e684ce)) (leaf 0x3d06e0d81aa3484a054)) (.fork (leaf 0x13623445883) (leaf 0xd159b244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 75 [76, 79, 107] (by decide))⟩,⟨⟨(up h 31 [29, 15, 95] (by decide)),(inc h 42 5 (by decide))⟩,(up h 110 [106, 78, 46] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 89 [91, 81, 121] (by decide))⟩,⟨(bitC h 48 0 0 (by decide)),(cycle h [27, 28, 91, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(inc h 20 4 (by decide))⟩,(up h 80 [78, 76, 16] (by decide))⟩,⟨⟨(low h 41 [42, 43, 33, 57, 9, 105] (by decide)),(prev h 52 7 (by decide))⟩,(forced h 1 1 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 9, 57] (by decide)),(inc h 34 7 (by decide))⟩,(low h 99 [100, 97, 103, 115, 67, 35] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(pinD h 5 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [26, 42, 74] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 78 [80, 94, 14] (by decide))⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(pinD h 47 0 (by decide))⟩,(low h 120 [119, 118, 116, 104, 88, 56] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 55, 87] (by decide)),(inc h 30 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩,⟨(up h 54 [53, 50, 38] (by decide)),(prev h 0 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 32] (by decide)),(inc h 23 7 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 46 [45, 14, 110] (by decide)),(prev h 60 7 (by decide))⟩,(cycle h [6, 14, 70, 78] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 92] (by decide)),(prev h 38 6 (by decide))⟩,(low h 106 [105, 108, 110, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 65, 77] (by decide)),(inc h 9 4 (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212408809) (leaf 0xdbdb035e)) (leaf 0x1aa2744a893)) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x141e7c4f6)) (leaf 0x1f23646a899))) (.fork (.fork (.fork (leaf 0x720a412809) (leaf 0x10ce12422)) (leaf 0x1762d459893)) (.fork (leaf 0xe61ac33863) (leaf 0x7e0ec1782b)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0xf3de0258)) (leaf 0x1822844f899)) (.fork (.fork (leaf 0x1a214427811) (leaf 0x14c8e8)) (leaf 0x1fe3dc798d7))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0x126645274)) (leaf 0x1ca334628c3)) (.fork (leaf 0x1e83b0740e618829032) (leaf 0x11d80a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x248290320340580a013) (leaf 0xe65c5250)) (leaf 0x1762744d81b)) (.fork (.fork (leaf 0xce13c24847) (leaf 0x14fe9828c)) (leaf 0x1e23b4728cd))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11762726c)) (leaf 0x1f62ec5983b)) (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x1ba354668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e819) (leaf 0x1308b0)) (leaf 0x15e2b4558a3)) (.fork (.fork (leaf 0xc21742d81d) (leaf 0x154878)) (leaf 0x14620c11803))) (.fork (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x134e624c2)) (leaf 0x1e6354698c3)) (.fork (leaf 0x18628c41803) (leaf 0xcd593242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 36, 68] (by decide)),(prev h 12 4 (by decide))⟩,(up h 74 [73, 78, 106] (by decide))⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 41 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 28, 4] (by decide)),(prev h 26 4 (by decide))⟩,(up h 89 [90, 93, 73] (by decide))⟩,⟨(up h 49 [51, 53, 57] (by decide)),(cycle h [21, 23, 29, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(inc h 19 3 (by decide))⟩,(up h 80 [79, 76, 96] (by decide))⟩,⟨⟨(up h 40 [39, 8, 104] (by decide)),(pinD h 51 1 (by decide))⟩,(up h 123 [121, 127, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 33 6 (by decide))⟩,(up h 98 [97, 102, 114] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 25] (by decide)),(pinD h 4 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 9 [10, 11, 13, 25, 41, 73] (by decide)),(inc h 15 4 (by decide))⟩,(up h 77 [78, 93, 13] (by decide))⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 45 5 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(inc h 29 4 (by decide))⟩,(up h 93 [89, 125, 29] (by decide))⟩,⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(cycle h [98, 102, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 12] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 85 [86, 87, 81] (by decide))⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(pinD h 59 0 (by decide))⟩,(cycle h [1, 17, 65, 81] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(prev h 37 7 (by decide))⟩,(up h 105 [106, 97, 121] (by decide))⟩,⟨(up h 65 [81, 97, 1] (by decide)),(inc h 8 3 (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0880f) (leaf 0xe0dba24c)) (leaf 0x13225c4a889)) (.fork (.fork (leaf 0x8e11421803) (leaf 0x148689288)) (leaf 0x3c43c8750e61c630851062))) (.fork (.fork (.fork (leaf 0xd60bc1580b) (leaf 0x111e1c268)) (leaf 0x3d85f0b816e2c84b036)) (.fork (leaf 0x3983b06e0ce18823026) (leaf 0x2023c440871)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0xfbdf025c)) (leaf 0x1ca2d4528a3)) (.fork (.fork (leaf 0x3503a05c0aa14822014) (leaf 0x1706d929e)) (leaf 0x6604c))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0x13d84a)) (leaf 0x1d234464889)) (.fork (leaf 0x1ee1dc33837) (leaf 0x11f88e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x12a8a4)) (leaf 0x14227c4d897)) (.fork (.fork (leaf 0xde17c2780f) (leaf 0x15aeae292)) (leaf 0x3e87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x11ee36270)) (leaf 0x17a2d45689d)) (.fork (leaf 0xe21bc3584f) (leaf 0xb5563234)))) (.fork (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x106e06262)) (leaf 0x2f8580af1542984702e)) (.fork (.fork (leaf 0x10215d) (leaf 0x18c7112ae)) (leaf 0x13e25c0f817))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0x13ae6e4da)) (leaf 0x3d86c0d71a43184b056)) (.fork (leaf 0x19a2744680d) (leaf 0xd4da2246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 23, 39] (by decide)),(inc h 13 7 (by decide))⟩,(up h 76 [75, 74, 68] (by decide))⟩,⟨⟨(up h 33 [34, 35, 1] (by decide)),(inc h 43 4 (by decide))⟩,(low h 113 [115, 117, 121, 97, 81, 49] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 5, 53] (by decide)),(inc h 27 7 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩,⟨(low h 51 [49, 55, 59, 35, 19, 115] (by decide)),(cycle h [56, 64, 120, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(inc h 21 5 (by decide))⟩,(up h 82 [81, 90, 114] (by decide))⟩,⟨⟨(low h 42 [41, 46, 34, 58, 10, 106] (by decide)),(inc h 54 7 (by decide))⟩,(filled h 37 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(pinD h 36 0 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩,⟨(up h 59 [51, 27, 123] (by decide)),(pinD h 6 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 79 [80, 77, 75] (by decide))⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 48 6 (by decide))⟩,(low h 121 [122, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(inc h 31 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩,⟨(up h 55 [56, 53, 39] (by decide)),(inc h 1 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(inc h 24 6 (by decide))⟩,(low h 87 [88, 85, 83, 95, 71, 23] (by decide))⟩,⟨⟨(bitC h 45 0 0 (by decide)),(inc h 62 7 (by decide))⟩,(cycle h [11, 15, 75, 79] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 39 5 (by decide))⟩,(low h 107 [108, 105, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [78, 102, 6] (by decide)),(inc h 10 4 (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x82) (leaf 0xd5da4346)) (leaf 0x15e27c4780f)) (.fork (.fork (leaf 0x1e81f03c0760c81501a) (leaf 0x13be70280)) (leaf 0x1c23646b8d5))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x108e0a264)) (leaf 0x1622bc56891)) (.fork (.fork (leaf 0xfe17c2d84f) (leaf 0x2b5)) (leaf 0xba16c0e81b)))) (.fork (.fork (.fork (.fork (leaf 0x720840c809) (leaf 0xeddd4254)) (leaf 0x1be2fc5089f)) (.fork (.fork (leaf 0x3383705009e1282300e) (leaf 0x14a8e4)) (leaf 0x3e87b0f41e638859072))) (.fork (.fork (.fork (leaf 0x1620c41782d) (leaf 0x139842)) (leaf 0x1822fc5d89f)) (.fork (leaf 0xde1ac3384f) (leaf 0xb6d66234))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9e0bc0780b) (leaf 0x12789e)) (leaf 0x1b22644b889)) (.fork (.fork (leaf 0xa611c21803) (leaf 0x14968b288)) (leaf 0x3d0760e51c431052064))) (.fork (.fork (.fork (leaf 0xd60ec1580b) (leaf 0x1358ba)) (leaf 0x1722dc5a8a9)) (.fork (leaf 0x398370680ce18823026) (leaf 0x2023fc4087f)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xfcdf225c)) (leaf 0x1ca2d4568a5)) (.fork (.fork (leaf 0x1b21642a849) (leaf 0x1736df2a0)) (leaf 0x6b056))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d419024) (leaf 0x13065927a)) (leaf 0x1da3746684d)) (.fork (leaf 0x3e03c8760e81a02c038) (leaf 0xc758723e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 0 1 (by decide)),(prev h 10 6 (by decide))⟩,(up h 71 [79, 87, 7] (by decide))⟩,⟨⟨(low h 29 [30, 31, 25, 21, 13, 61] (by decide)),(inc h 39 7 (by decide))⟩,(up h 108 [107, 106, 112] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(inc h 25 3 (by decide))⟩,(up h 88 [87, 86, 72] (by decide))⟩,⟨⟨(up h 47 [45, 39, 63] (by decide)),(start h 2 (by decide))⟩,(cycle h [13, 14, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 28] (by decide)),(inc h 17 5 (by decide))⟩,(up h 79 [80, 95, 111] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 55, 7, 103] (by decide)),(pinD h 49 1 (by decide))⟩,(low h 121 [122, 123, 125, 113, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 88] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩,⟨(up h 55 [53, 51, 39] (by decide)),(inc h 1 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 23, 39] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 76 [75, 68, 108] (by decide))⟩,⟨⟨(up h 33 [35, 41, 1] (by decide)),(inc h 43 6 (by decide))⟩,(low h 114 [113, 118, 122, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 53] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩,⟨(low h 51 [52, 49, 55, 35, 19, 115] (by decide)),(cycle h [63, 64, 127, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(inc h 21 7 (by decide))⟩,(up h 82 [86, 90, 114] (by decide))⟩,⟨⟨(up h 44 [42, 36, 108] (by decide)),(inc h 55 6 (by decide))⟩,(filled h 42 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 30, 18, 58, 90] (by decide)),(inc h 36 5 (by decide))⟩,(up h 102 [110, 118, 38] (by decide))⟩,⟨(low h 60 [59, 58, 52, 44, 28, 124] (by decide)),(inc h 6 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11212414809) (leaf 0xdcdb224a)) (leaf 0x1aa2744c895)) (.fork (.fork (leaf 0x7e0ec1b82f) (leaf 0x142e7e284)) (leaf 0x1c23746689d))) (.fork (.fork (.fork (leaf 0x5e0b41580b) (leaf 0x10de14266)) (leaf 0x1e62d459893)) (.fork (leaf 0x1c61ac33863) (leaf 0x720dc1a833)))) (.fork (.fork (.fork (.fork (leaf 0xb607c0d80b) (leaf 0xf55e3258)) (leaf 0x1822844f891)) (.fork (.fork (leaf 0xb615429813) (leaf 0x165ec4298)) (leaf 0x1ee35c5b877))) (.fork (.fork (.fork (leaf 0xe60d419823) (leaf 0x13b8c6)) (leaf 0x1ca354648c5)) (.fork (leaf 0xea1cc2a835) (leaf 0xbfd782ee))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xe6dc638a)) (leaf 0x17627c4d81b)) (.fork (.fork (leaf 0x9211c22809) (leaf 0x14785e)) (leaf 0x1fa3b4728ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0x11862926c)) (leaf 0x3e85f0bb1642a84d03a)) (.fork (leaf 0x3a83d06e0d81ac3104a) (leaf 0x1b235c6a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1420840f819) (leaf 0x1025fd3f8)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xba16c2a81d) (leaf 0x181efc2a8)) (leaf 0x1322240c809))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0x136e6627e)) (leaf 0x1e635c69893)) (.fork (leaf 0x19224444809) (leaf 0xced96242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [20, 36, 68] (by decide)),(inc h 12 6 (by decide))⟩,(up h 74 [76, 78, 106] (by decide))⟩,⟨⟨(up h 31 [29, 27, 23] (by decide)),(inc h 41 7 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 5] (by decide)),(inc h 26 6 (by decide))⟩,(up h 89 [90, 73, 121] (by decide))⟩,⟨(up h 49 [51, 53, 113] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 5, 45] (by decide)),(inc h 19 6 (by decide))⟩,(up h 80 [79, 72, 96] (by decide))⟩,⟨⟨(up h 41 [42, 45, 9] (by decide)),(inc h 51 7 (by decide))⟩,(up h 123 [107, 91, 59] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 57] (by decide)),(pinD h 34 1 (by decide))⟩,(up h 98 [100, 106, 114] (by decide))⟩,⟨(up h 58 [57, 42, 26] (by decide)),(prev h 4 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(prev h 15 5 (by decide))⟩,(up h 77 [79, 93, 13] (by decide))⟩,⟨⟨(up h 36 [35, 34, 4] (by decide)),(pinD h 46 0 (by decide))⟩,(up h 118 [114, 126, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 29 6 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩,⟨(low h 53 [54, 55, 49, 61, 37, 117] (by decide)),(cycle h [105, 106, 107, 108] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 12, 80] (by decide)),(prev h 23 4 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 46 [45, 42, 14] (by decide)),(inc h 59 7 (by decide))⟩,(cycle h [4, 12, 68, 76] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 38 4 (by decide))⟩,(up h 105 [107, 121, 73] (by decide))⟩,⟨(up h 68 [72, 100, 4] (by decide)),(inc h 8 6 (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c09803) (leaf 0xd9dac248)) (leaf 0x1a228448889)) (.fork (.fork (leaf 0x820f41681d) (leaf 0x13f6774ec)) (leaf 0x1b235c4c859))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x10ae0e41a)) (leaf 0x1622b448831)) (.fork (leaf 0xd619c32863) (leaf 0x15a29416825)))) (.fork (.fork (.fork (.fork (leaf 0x13607c0e81b) (leaf 0xf15db256)) (leaf 0x14227c4e899)) (.fork (.fork (leaf 0xc214427849) (leaf 0x161ebc296)) (leaf 0x1ea3cc6a8b5))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x13a8c4)) (leaf 0x17e2dc5789f)) (.fork (leaf 0x1e61cc31853) (leaf 0xbbd702de))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0xe45c124e)) (leaf 0x13e2744d88b)) (.fork (.fork (leaf 0x18a19426845) (leaf 0x14ce92522)) (leaf 0x1f23a4728c9))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0x11562326a)) (leaf 0x17e2ec5583b)) (.fork (leaf 0x1d21a433849) (leaf 0x17a2ec4e89b)))) (.fork (.fork (.fork (.fork (leaf 0x2782f03e04007c0d00e) (leaf 0xff5f73ec)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0x3682f05c0b61482501a) (leaf 0x17aeee2a4)) (leaf 0x640a813024043084))) (.fork (.fork (.fork (leaf 0x16e1dc1b827) (leaf 0x133e6027c)) (leaf 0x1a233448851)) (.fork (leaf 0x2022043c841) (leaf 0xcad8e240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [9, 17, 65] (by decide)),(inc h 11 7 (by decide))⟩,(up h 72 [68, 80, 104] (by decide))⟩,⟨⟨(up h 30 [32, 22, 14] (by decide)),(prev h 40 7 (by decide))⟩,(up h 108 [107, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(prev h 25 7 (by decide))⟩,(up h 88 [86, 72, 24] (by decide))⟩,⟨(up h 49 [50, 51, 53] (by decide)),(cycle h [18, 22, 82, 86] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 77] (by decide)),(inc h 18 5 (by decide))⟩,(up h 80 [79, 78, 76] (by decide))⟩,⟨⟨(up h 40 [39, 36, 48] (by decide)),(inc h 50 6 (by decide))⟩,(up h 122 [121, 106, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 95 [91, 87, 79] (by decide))⟩,⟨(up h 57 [49, 41, 121] (by decide)),(prev h 3 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(inc h 14 7 (by decide))⟩,(up h 77 [78, 79, 69] (by decide))⟩,⟨⟨(up h 34 [38, 50, 98] (by decide)),(prev h 44 6 (by decide))⟩,(up h 116 [114, 124, 100] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(inc h 28 7 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩,⟨(up h 52 [51, 36, 116] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 7, 31, 47, 79] (by decide)),(prev h 22 5 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 13, 109] (by decide)),(inc h 57 7 (by decide))⟩,(row h 3 1 [2, 1, 7, 11, 19, 35] (by decide))⟩⟩,⟨⟨⟨(up h 27 [19, 59, 91] (by decide)),(inc h 37 5 (by decide))⟩,(up h 104 [102, 72, 40] (by decide))⟩,⟨(up h 64 [60, 32, 128] (by decide)),(inc h 7 5 (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0xdf5b736c)) (leaf 0x1ae27c4b893)) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x145e84506)) (leaf 0x1c237c6b89f))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x110619430)) (leaf 0x1722d452835)) (.fork (leaf 0xee1a433863) (leaf 0xba16c2a853)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e815) (leaf 0xf95eb25a)) (leaf 0x1c22844e821)) (.fork (.fork (leaf 0xea15429845) (leaf 0x16c6d129c)) (leaf 0x4e01c))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x12be50278)) (leaf 0x1b232463889)) (.fork (leaf 0x1ea1d432835) (leaf 0xc357f2fc))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0xe9dcc252)) (leaf 0x3705e09d1342504601c)) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0x1576a7290)) (leaf 0x1ee3cc718b3))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc1500e) (leaf 0x11c63126e)) (leaf 0x1822f45d89d)) (.fork (leaf 0xfa1b43582d) (leaf 0xb2d5e2ba)))) (.fork (.fork (.fork (.fork (leaf 0x5609411803) (leaf 0x1318b2)) (leaf 0x1622bc5382f)) (.fork (.fork (leaf 0xba1542681d) (leaf 0x1887092ac)) (leaf 0x7a0d40e815))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x140850)) (leaf 0x3d06e0d81aa34862094)) (.fork (leaf 0x19a2744688b) (leaf 0xd259d338))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(prev h 13 4 (by decide))⟩,(up h 75 [73, 79, 107] (by decide))⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(prev h 42 6 (by decide))⟩,(up h 111 [112, 107, 79] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(prev h 27 4 (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩,⟨(up h 51 [52, 49, 59] (by decide)),(cycle h [41, 42, 45, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 46] (by decide)),(inc h 20 7 (by decide))⟩,(up h 80 [78, 112, 16] (by decide))⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 53 6 (by decide))⟩,(filled h 13 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(inc h 35 3 (by decide))⟩,(up h 100 [99, 108, 68] (by decide))⟩,⟨(up h 58 [50, 26, 122] (by decide)),(prev h 5 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(inc h 16 4 (by decide))⟩,(low h 78 [77, 74, 70, 94, 110, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 47 6 (by decide))⟩,(up h 121 [123, 113, 89] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 31, 7, 55, 87] (by decide)),(inc h 30 7 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩,⟨(up h 54 [53, 62, 22] (by decide)),(prev h 0 6 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 1] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 87 [88, 83, 23] (by decide))⟩,⟨⟨(up h 46 [42, 38, 14] (by decide)),(inc h 61 6 (by decide))⟩,(cycle h [10, 14, 26, 30] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 39 0 (by decide))⟩,(low h 106 [105, 108, 110, 98, 122, 74] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(prev h 9 6 (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x100) (leaf 0xd7da8248)) (leaf 0x1a224447889)) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x13de74282)) (leaf 0x1b235c6a859))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x109e0c416)) (leaf 0x1822c457831)) (.fork (.fork (leaf 0x1be17c2d81f) (leaf 0x2bd)) (leaf 0x1422741081d)))) (.fork (.fork (.fork (.fork (leaf 0x3e0740d813) (leaf 0x12b826)) (leaf 0x3785f0a013e2684701e)) (.fork (.fork (leaf 0xa213c26849) (leaf 0x15eeb6294)) (leaf 0x1fa3d4798e5))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x12263d272)) (leaf 0x1fe2fc5d8af)) (.fork (leaf 0x1de1bc3584f) (leaf 0xb8d6a236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0xe35bf24e)) (leaf 0x1722844c889)) (.fork (.fork (leaf 0xca15422843) (leaf 0x1458da)) (leaf 0x3d0760e81ca38862064))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x11462126a)) (leaf 0x1722dc4c839)) (.fork (leaf 0xd219c32829) (leaf 0x1ba3544e895)))) (.fork (.fork (.fork (.fork (leaf 0x13e17c1081f) (leaf 0xfe5f525e)) (leaf 0x34c3985b0a814e28843026)) (.fork (.fork (leaf 0x3683d05e0b61482501a) (leaf 0x1776e72a2)) (leaf 0x79072))) (.fork (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x13e8cc)) (leaf 0x1e2344668c9)) (.fork (leaf 0x3f03e87a0e81b02e03c) (leaf 0x120810))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 63 1 (by decide)),(inc h 11 3 (by decide))⟩,(up h 72 [71, 68, 104] (by decide))⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(inc h 40 4 (by decide))⟩,(up h 108 [107, 106, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(prev h 25 5 (by decide))⟩,(up h 88 [87, 96, 24] (by decide))⟩,⟨⟨(up h 47 [45, 15, 111] (by decide)),(start h 6 (by decide))⟩,(cycle h [14, 16, 78, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 9] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 79 [80, 77, 71, 95, 111, 15] (by decide))⟩,⟨⟨(up h 40 [39, 38, 36] (by decide)),(inc h 49 7 (by decide))⟩,(up h 122 [121, 126, 114] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(inc h 32 5 (by decide))⟩,(up h 95 [93, 87, 127] (by decide))⟩,⟨(up h 55 [53, 39, 119] (by decide)),(inc h 2 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(inc h 14 5 (by decide))⟩,(up h 76 [80, 68, 92] (by decide))⟩,⟨⟨(up h 34 [33, 42, 50] (by decide)),(pinD h 44 1 (by decide))⟩,(low h 114 [113, 116, 118, 122, 98, 50] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(inc h 28 5 (by decide))⟩,(up h 92 [91, 76, 28] (by decide))⟩,⟨(up h 52 [51, 50, 20] (by decide)),(cycle h [74, 78, 106, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 47, 79] (by decide)),(inc h 22 3 (by decide))⟩,(low h 83 [84, 81, 91, 67, 115, 19] (by decide))⟩,⟨⟨(low h 45 [47, 41, 37, 61, 13, 109] (by decide)),(inc h 56 7 (by decide))⟩,(filled h 56 (by decide))⟩⟩,⟨⟨⟨(up h 27 [25, 19, 91] (by decide)),(pinD h 37 1 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩,⟨(low h 62 [61, 58, 54, 46, 30, 126] (by decide)),(pinD h 7 0 (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0740680b) (leaf 0x12681c)) (leaf 0x16e27c4c897)) (.fork (.fork (leaf 0x7e0ec1781f) (leaf 0x144e82286)) (leaf 0x1fa3746a89d))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x134838)) (leaf 0x1762dc59833)) (.fork (leaf 0x2c4388390660c818c21022) (leaf 0x1722d41c835)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0d80b) (leaf 0xf75e725a)) (leaf 0x1c22844f821)) (.fork (.fork (leaf 0x1a61cc2d853) (leaf 0x1696cb29a)) (leaf 0x5))) (.fork (.fork (.fork (leaf 0xe60dc19823) (leaf 0x129e4c276)) (leaf 0x1ca35462845)) (.fork (leaf 0xfa1d432835) (leaf 0x11e80c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x12a0d40e815) (leaf 0xe7dc838e)) (leaf 0x1ba2744d81d)) (.fork (.fork (leaf 0xd212422809) (leaf 0x1546a128e)) (leaf 0x1181ef))) (.fork (.fork (.fork (leaf 0x15e0c41780f) (leaf 0x11a62d26e)) (leaf 0x3e85f0bc1762c85503a)) (.fork (leaf 0xfa1b435865) (leaf 0xb0d5a2b2)))) (.fork (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1035ff3fc)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xfa1742d81d) (leaf 0x1857032aa)) (leaf 0xba1340e80d))) (.fork (.fork (.fork (leaf 0x1720e41a829) (leaf 0x137e6827e)) (leaf 0x3d06c0d51a43104a054)) (.fork (leaf 0x11e23445883) (leaf 0xd0d9a244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 14, 38] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 75 [76, 79, 91] (by decide))⟩,⟨⟨(up h 31 [29, 23, 15] (by decide)),(inc h 42 4 (by decide))⟩,(up h 110 [106, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(pinD h 27 0 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨(low h 49 [50, 51, 57, 33, 17, 113] (by decide)),(cycle h [26, 28, 90, 92] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 45] (by decide)),(inc h 20 3 (by decide))⟩,(up h 80 [79, 112, 16] (by decide))⟩,⟨⟨(up h 41 [45, 57, 105] (by decide)),(inc h 52 7 (by decide))⟩,(forced h 1 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 57] (by decide)),(inc h 34 6 (by decide))⟩,(up h 98 [106, 114, 34] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 5 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [14, 26, 74] (by decide)),(prev h 15 7 (by decide))⟩,(up h 78 [77, 110, 14] (by decide))⟩,⟨⟨(up h 36 [34, 52, 4] (by decide)),(inc h 46 7 (by decide))⟩,(bitC h 54 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 87] (by decide)),(inc h 30 3 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩,⟨(up h 54 [53, 50, 62] (by decide)),(prev h 0 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(prev h 23 6 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 46 [45, 62, 14] (by decide)),(inc h 60 7 (by decide))⟩,(cycle h [6, 14, 38, 46] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 92] (by decide)),(inc h 38 6 (by decide))⟩,(low h 106 [105, 108, 98, 122, 74, 42] (by decide))⟩,⟨(up h 69 [70, 71, 65] (by decide)),(inc h 9 3 (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a408809) (leaf 0xdbdb024a)) (leaf 0x16a2744a893)) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x141e7c284)) (leaf 0x1b235464859))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x10ce12266)) (leaf 0x1762d4598a3)) (.fork (leaf 0xd619431823) (leaf 0xda1ac1682b)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d80b) (leaf 0x12c8a8)) (leaf 0x14227c4e821)) (.fork (.fork (leaf 0xe214427811) (leaf 0x14c868)) (leaf 0x1f23dc798d7))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0x125e44274)) (leaf 0x1aa334628c3)) (.fork (leaf 0x3c83d0760e81cc31052) (leaf 0xbdd742e6))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa60cc09803) (leaf 0xe5dc4250)) (leaf 0x1762744d88b)) (.fork (.fork (leaf 0x102145) (leaf 0x1468dc)) (leaf 0x1d239454869))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x116e2626c)) (leaf 0x1762cc4d83b)) (.fork (leaf 0x3a83d06c0d61882502a) (leaf 0x1f63cc5d8b3)))) (.fork (.fork (.fork (.fork (leaf 0x1781f02003e0680b00e) (leaf 0x130830)) (leaf 0x1d22e454889)) (.fork (.fork (leaf 0xc21742d84d) (leaf 0x17e6f52a6)) (leaf 0x12620c09803))) (.fork (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x134e6227c)) (leaf 0x1ae35469853)) (.fork (leaf 0x18624c41803) (leaf 0x121892))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [8, 20, 68] (by decide)),(inc h 12 4 (by decide))⟩,(up h 74 [73, 78, 90] (by decide))⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(inc h 41 5 (by decide))⟩,(up h 108 [106, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(inc h 26 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨(up h 49 [50, 53, 17] (by decide)),(cycle h [21, 22, 53, 54] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 45] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 80 [79, 78, 16] (by decide))⟩,⟨⟨(up h 40 [39, 56, 8] (by decide)),(pinD h 51 0 (by decide))⟩,(up h 123 [124, 121, 107] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 33 5 (by decide))⟩,(up h 98 [97, 102, 106] (by decide))⟩,⟨(low h 57 [58, 59, 61, 49, 41, 121] (by decide)),(prev h 3 7 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [1, 25, 41] (by decide)),(inc h 15 3 (by decide))⟩,(up h 77 [78, 69, 93] (by decide))⟩,⟨⟨(bitC h 33 0 0 (by decide)),(pinD h 45 1 (by decide))⟩,(up h 116 [114, 84, 52] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(inc h 29 3 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩,⟨(low h 53 [54, 49, 61, 37, 21, 117] (by decide)),(cycle h [89, 93, 121, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 31, 47] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 84 [92, 68, 116] (by decide))⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 58 7 (by decide))⟩,(cycle h [1, 9, 65, 73] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(inc h 37 7 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩,⟨(up h 65 [73, 97, 1] (by decide)),(pinD h 8 1 (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9e07c0880f) (leaf 0xe05b9370)) (leaf 0x1ae2dc4b817)) (.fork (.fork (leaf 0x3002083e0780e018020) (leaf 0x1448d8)) (leaf 0x1e6394718a3))) (.fork (.fork (.fork (leaf 0xd60ec1782b) (leaf 0x11161b434)) (leaf 0x3d85f0b816e2984b036)) (.fork (leaf 0xce18c23827) (leaf 0xde1ac33863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0xfb5ef3dc)) (leaf 0x1ca2b4528a3)) (.fork (.fork (leaf 0x1aa1d42a845) (leaf 0x16fed829e)) (leaf 0x5d03a))) (.fork (.fork (.fork (leaf 0x2d03a03c0700d412014) (leaf 0x12de54278)) (leaf 0x1b234464889)) (.fork (leaf 0xfe1dc33837) (leaf 0x11f80e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640b809) (leaf 0x12a824)) (leaf 0x2f05009d1342504601c)) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0x15a6ad292)) (leaf 0x3e87b0f31c434859072))) (.fork (.fork (.fork (leaf 0x1b81f03005e0a81300e) (leaf 0x11e635270)) (leaf 0x1fa2f45d89d)) (.fork (leaf 0x1da1b42682d) (leaf 0xb4d62234)))) (.fork (.fork (.fork (.fork (leaf 0xca0a412823) (leaf 0x106605262)) (leaf 0x3b85f0b015e2a85302e)) (.fork (.fork (leaf 0x2b83703e0600ba1502601c) (leaf 0x18bf102ae)) (leaf 0x7e0dc0f817))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0x13ae6e280)) (leaf 0x3d86f0d81ae3184b056)) (.fork (leaf 0x19a2b44e88d) (leaf 0xd45a1246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [8, 15, 39] (by decide)),(prev h 13 6 (by decide))⟩,(up h 75 [91, 107, 11] (by decide))⟩,⟨⟨(low h 32 [31, 30, 28, 24, 16, 96] (by decide)),(pinD h 43 1 (by decide))⟩,(up h 113 [114, 121, 81] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 53] (by decide)),(prev h 27 6 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩,⟨(up h 51 [49, 35, 19] (by decide)),(cycle h [49, 51, 53, 55] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(prev h 21 4 (by decide))⟩,(up h 82 [81, 86, 114] (by decide))⟩,⟨⟨(up h 42 [34, 58, 106] (by decide)),(inc h 54 6 (by decide))⟩,(filled h 28 (by decide))⟩⟩,⟨⟨⟨(low h 26 [28, 30, 18, 10, 58, 90] (by decide)),(inc h 35 7 (by decide))⟩,(up h 100 [104, 108, 68] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(pinD h 6 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 4, 28] (by decide)),(pinD h 17 0 (by decide))⟩,(low h 78 [77, 80, 74, 70, 94, 14] (by decide))⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 48 5 (by decide))⟩,(low h 121 [123, 125, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 7, 55] (by decide)),(inc h 31 4 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩,⟨(up h 54 [38, 22, 118] (by decide)),(inc h 1 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 20, 50] (by decide)),(inc h 24 5 (by decide))⟩,(low h 87 [88, 85, 83, 95, 119, 23] (by decide))⟩,⟨⟨(low h 46 [48, 42, 38, 62, 14, 110] (by decide)),(inc h 62 6 (by decide))⟩,(cycle h [11, 15, 27, 31] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 39 5 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 10 3 (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x88) (leaf 0x124818)) (leaf 0x14224447889)) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x141852)) (leaf 0x1f23646b8d5))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x10960b414)) (leaf 0x1622bc56831)) (.fork (.fork (leaf 0x1be17c2d84f) (leaf 0x2b9)) (leaf 0xbe16c0f81b)))) (.fork (.fork (.fork (.fork (leaf 0xb20e40c809) (leaf 0xee5d53a8)) (leaf 0x3785f09f1342584701e)) (.fork (.fork (leaf 0x3383705e0a013c25046) (leaf 0x15e6b5294)) (leaf 0x3e87b0f41e6388690b2))) (.fork (.fork (.fork (leaf 0x820c417811) (leaf 0x12163b272)) (leaf 0x17e2ec5b89f)) (.fork (leaf 0xfe1bc3584f) (leaf 0xb7d68236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c0f80f) (leaf 0xe2dbe24e)) (leaf 0x1722644a889)) (.fork (.fork (leaf 0x3083105209411822043) (leaf 0x149e8c288)) (leaf 0x3b0740e51c431052064))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x113e2026a)) (leaf 0x1722dc5a839)) (.fork (leaf 0x3983b06e0d019c31046) (leaf 0x17e2bc4f88f)))) (.fork (.fork (.fork (.fork (leaf 0x13e0840f81b) (leaf 0x12f82e)) (leaf 0x16e2bc538a3)) (.fork (.fork (leaf 0x1b21e42c855) (leaf 0x151872)) (leaf 0x73066))) (.fork (.fork (.fork (leaf 0x16e0fc1c837) (leaf 0x13165b27a)) (leaf 0x3b06e0d019a3284604c)) (.fork (leaf 0x104a07) (leaf 0xc7d8830e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 3 1 (by decide)),(pinD h 11 0 (by decide))⟩,(up h 72 [71, 68, 80] (by decide))⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(pinD h 40 0 (by decide))⟩,(up h 108 [107, 106, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(prev h 25 4 (by decide))⟩,(up h 88 [87, 86, 24] (by decide))⟩,⟨⟨(up h 47 [45, 39, 111] (by decide)),(start h 4 (by decide))⟩,(cycle h [13, 15, 45, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 44] (by decide)),(prev h 17 6 (by decide))⟩,(low h 79 [77, 75, 71, 95, 111, 15] (by decide))⟩,⟨⟨(low h 39 [40, 37, 35, 47, 55, 103] (by decide)),(inc h 49 6 (by decide))⟩,(low h 121 [122, 123, 125, 113, 105, 89] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 32, 8] (by decide)),(inc h 32 3 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩,⟨(up h 55 [53, 63, 39] (by decide)),(inc h 2 2 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [15, 39, 71] (by decide)),(inc h 14 4 (by decide))⟩,(up h 76 [74, 68, 92] (by decide))⟩,⟨⟨(low h 33 [34, 35, 37, 41, 49, 97] (by decide)),(inc h 43 7 (by decide))⟩,(low h 114 [113, 116, 118, 98, 82, 50] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(inc h 28 4 (by decide))⟩,(up h 92 [91, 90, 28] (by decide))⟩,⟨(low h 51 [52, 49, 55, 59, 35, 115] (by decide)),(cycle h [71, 79, 87, 95] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 13, 79] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 83 [81, 87, 91] (by decide))⟩,⟨⟨(up h 44 [42, 60, 108] (by decide)),(pinD h 56 0 (by decide))⟩,(filled h 50 (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 31, 91] (by decide)),(inc h 36 7 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩,⟨(conC h 1 (by decide)),(prev h 6 6 (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0440680b) (leaf 0xdd5b324a)) (leaf 0x1aa2d44e895)) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x143856)) (leaf 0x1ba3546689d))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x10e615266)) (leaf 0x1762dc59893)) (.fork (leaf 0xe61ac31843) (leaf 0xea1cc1a833)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x12d82a)) (leaf 0x14227c48821)) (.fork (.fork (leaf 0xe616c29843) (leaf 0x14d8ea)) (leaf 0x1fe3ec798bb))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0x128e4a276)) (leaf 0x1aa33462845)) (.fork (leaf 0xf21d432835) (leaf 0xc0d7a2f2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0xe75c738c)) (leaf 0x13a26c4a81d)) (.fork (.fork (leaf 0xa212422809) (leaf 0x15369f28e)) (leaf 0x1da3946686d))) (.fork (.fork (.fork (leaf 0x7e0c41780f) (leaf 0x13783e)) (leaf 0x3e85f0bc1762a84d03a)) (.fork (leaf 0xe21b43584d) (leaf 0x1ee3cc6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x820840e819) (leaf 0x102dfe3fa)) (leaf 0x1762bc558a3)) (.fork (.fork (leaf 0xba16c2681d) (leaf 0x1558fa)) (leaf 0x19222424809))) (.fork (.fork (.fork (leaf 0x1720e41b835) (leaf 0x13766727e)) (leaf 0x3d06e0d81aa3104a054)) (.fork (leaf 0x19226444809) (leaf 0x122814))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [5, 8, 22] (by decide)),(inc h 12 7 (by decide))⟩,(up h 74 [78, 90, 106] (by decide))⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 42 0 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(inc h 26 7 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨(up h 49 [53, 57, 33] (by decide)),(cycle h [25, 26, 57, 58] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(pinD h 20 0 (by decide))⟩,(up h 80 [79, 72, 16] (by decide))⟩,⟨⟨(up h 41 [45, 33, 57] (by decide)),(pinD h 52 1 (by decide))⟩,(up h 125 [127, 121, 93] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(inc h 34 4 (by decide))⟩,(up h 98 [102, 106, 34] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 4 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(prev h 15 6 (by decide))⟩,(up h 78 [77, 74, 14] (by decide))⟩,⟨⟨(up h 36 [34, 40, 4] (by decide)),(inc h 46 5 (by decide))⟩,(up h 118 [114, 102, 54] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 31, 7] (by decide)),(pinD h 30 0 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩,⟨(up h 54 [53, 56, 38] (by decide)),(cycle h [105, 107, 121, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 32] (by decide)),(prev h 23 5 (by decide))⟩,(up h 85 [87, 81, 93] (by decide))⟩,⟨⟨(up h 46 [45, 38, 14] (by decide)),(pinD h 60 1 (by decide))⟩,(cycle h [4, 36, 68, 100] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 92] (by decide)),(inc h 38 5 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩,⟨(up h 68 [76, 100, 4] (by decide)),(pinD h 9 0 (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10610c11803) (leaf 0x12589a)) (leaf 0x340580a012223846010)) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1428d4)) (leaf 0x1c23646a899))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x1338b6)) (leaf 0x16e2d459893)) (.fork (leaf 0xe61ac32863) (leaf 0xee19c1b827)))) (.fork (.fork (.fork (.fork (leaf 0xb60740d813) (leaf 0xf25dd256)) (leaf 0x1822844f89d)) (.fork (.fork (leaf 0x1a214427849) (leaf 0x1626bd296)) (leaf 0x1fa3d4728d5))) (.fork (.fork (.fork (leaf 0xe60dc1a833) (leaf 0x125643274)) (leaf 0x118a2f)) (.fork (leaf 0x3c83d0740e618829032) (leaf 0xbcd722e2))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6606c09803) (leaf 0x128820)) (leaf 0x13e2744d81b)) (.fork (.fork (leaf 0x2883103205409811421004) (leaf 0x14d693524)) (leaf 0x1f23a472869))) (.fork (.fork (.fork (leaf 0xda0b41280d) (leaf 0x13683c)) (leaf 0x1f62fc5d83b)) (.fork (leaf 0xda1ac3182b) (leaf 0x1da394568a5)))) (.fork (.fork (.fork (.fork (leaf 0x2782f02003e0680b00e) (leaf 0xffdf83ee)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0x1e82f05c0b61482501a) (leaf 0x1538f6)) (leaf 0x7f0fc1f03c0700c0))) (.fork (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x13466127c)) (leaf 0x1e635c6a8d3)) (.fork (leaf 0x18622c41803) (leaf 0xcbd9031e))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [17, 33, 65] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 72 [71, 70, 80, 88, 104, 8] (by decide))⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(pinD h 41 1 (by decide))⟩,(up h 108 [106, 112, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨(up h 49 [50, 53, 57] (by decide)),(cycle h [19, 27, 51, 59] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 45] (by decide)),(inc h 18 7 (by decide))⟩,(up h 80 [79, 78, 96] (by decide))⟩,⟨⟨(up h 40 [39, 36, 104] (by decide)),(inc h 50 7 (by decide))⟩,(up h 122 [126, 114, 106] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 57] (by decide)),(inc h 33 4 (by decide))⟩,(conC h 11 (by decide))⟩,⟨(low h 57 [58, 61, 49, 41, 25, 121] (by decide)),(prev h 3 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 25] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 77 [78, 79, 13] (by decide))⟩,⟨⟨(low h 34 [33, 38, 42, 50, 2, 98] (by decide)),(prev h 44 7 (by decide))⟩,(up h 116 [114, 124, 52] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 6, 54] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 93 [95, 125, 29] (by decide))⟩,⟨(up h 53 [54, 49, 21] (by decide)),(cycle h [82, 86, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 15 [16, 13, 11, 7, 47, 79] (by decide)),(prev h 22 6 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(low h 45 [46, 47, 41, 37, 61, 13] (by decide)),(pinD h 58 1 (by decide))⟩,(row h 63 1 [62, 61, 59, 55, 47, 31] (by decide))⟩⟩,⟨⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(inc h 37 6 (by decide))⟩,(up h 105 [106, 107, 121] (by decide))⟩,⟨(up h 65 [69, 97, 1] (by decide)),(prev h 7 7 (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x11a1341680d) (leaf 0xdfdb836e)) (leaf 0x1ae2dc4f897)) (.fork (.fork (leaf 0x27c2f83f04007e0d81701e) (leaf 0x146685508)) (leaf 0x1be35c4f85f))) (.fork (.fork (.fork (leaf 0xd60bc15823) (leaf 0x110e1a432)) (leaf 0x3d05e0b816a2c852094)) (.fork (leaf 0xd219c31827) (leaf 0xd219c32863)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0xfadee25c)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0x1aa15429845) (leaf 0x14f86e)) (leaf 0x5702e))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0x12ce52278)) (leaf 0x1b232462889)) (.fork (leaf 0xee1cc33837) (leaf 0xc4581300))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0xeadce252)) (leaf 0x3705e0a013a2684a01c)) (.fork (.fork (leaf 0xde17c2884f) (leaf 0x149862)) (leaf 0x1f63cc69873))) (.fork (.fork (.fork (leaf 0x2b83703e0600bc15026) (leaf 0x1388c0)) (leaf 0x17a2ec5a89d)) (.fork (leaf 0x1da1b43584d) (leaf 0x11a804)))) (.fork (.fork (.fork (.fork (leaf 0x2883103205409812023) (leaf 0x105e04262)) (leaf 0x1de2bc5382f)) (.fork (.fork (leaf 0xfa1742a81d) (leaf 0x15787e)) (leaf 0x13a2540e815))) (.fork (.fork (.fork (leaf 0x1760ec1581b) (leaf 0x13a66d280)) (leaf 0x1ee3646b897)) (.fork (leaf 0x19a2744888d) (leaf 0x123816))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [22, 38, 70] (by decide)),(prev h 13 5 (by decide))⟩,(up h 75 [79, 91, 107] (by decide))⟩,⟨⟨(low h 31 [32, 27, 23, 15, 63, 95] (by decide)),(prev h 42 7 (by decide))⟩,(up h 111 [107, 79, 47] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 17, 53] (by decide)),(prev h 27 5 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨(up h 51 [52, 49, 19] (by decide)),(cycle h [49, 50, 51, 52] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(inc h 21 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 42 [41, 34, 106] (by decide)),(pinD h 54 0 (by decide))⟩,(filled h 22 (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(inc h 35 5 (by decide))⟩,(up h 100 [98, 108, 68] (by decide))⟩,⟨(up h 59 [57, 51, 27] (by decide)),(prev h 5 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(inc h 16 6 (by decide))⟩,(low h 78 [77, 80, 74, 94, 110, 14] (by decide))⟩,⟨⟨(up h 39 [40, 47, 55] (by decide)),(pinD h 48 0 (by decide))⟩,(up h 121 [125, 105, 57] (by decide))⟩⟩,⟨⟨⟨(low h 23 [24, 21, 19, 31, 55, 87] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩,⟨(up h 54 [53, 38, 118] (by decide)),(pinD h 1 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 49, 81] (by decide)),(inc h 24 4 (by decide))⟩,(up h 87 [83, 119, 23] (by decide))⟩,⟨⟨(up h 46 [42, 62, 14] (by decide)),(pinD h 62 0 (by decide))⟩,(cycle h [10, 14, 74, 78] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 13, 93] (by decide)),(inc h 39 4 (by decide))⟩,(up h 107 [108, 123, 75] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 10 0 (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c05803) (leaf 0xd8daa248)) (leaf 0x1a224446889)) (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0x13ee76282)) (leaf 0x1b235c64859))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x10a60d418)) (leaf 0x1e22c457831)) (.fork (.fork (leaf 0x1021842f821) (leaf 0x63e)) (leaf 0x7a0d416825)))) (.fork (.fork (.fork (.fork (leaf 0x7607c0e81b) (leaf 0xf05d9256)) (leaf 0x3785009f1342584701e)) (.fork (.fork (leaf 0xa213c26811) (leaf 0x14b8e6)) (leaf 0x1ea3cc728b5))) (.fork (.fork (.fork (leaf 0x1621c41882d) (leaf 0x12363f272)) (leaf 0x1fe2fc5d89f)) (.fork (leaf 0x1021c436869) (leaf 0xb9d6c236))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20c408809) (leaf 0xe3dc024e)) (leaf 0x1b22e44c889)) (.fork (.fork (leaf 0xca15426845) (leaf 0x14c691520)) (leaf 0x1e23a4728a9))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0x114e2226a)) (leaf 0x17a2ec5583b)) (.fork (leaf 0x1d21c434867) (leaf 0x1be35c4f897)))) (.fork (.fork (.fork (.fork (leaf 0x13e0fc0f80f) (leaf 0xfedf63ea)) (leaf 0x1171a7)) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0x1528f4)) (leaf 0x610a212422843084))) (.fork (.fork (.fork (leaf 0x16e0fc1b827) (leaf 0x13365f27c)) (leaf 0x1e234466891)) (.fork (leaf 0x1021fc2f83f) (leaf 0xc9d8c240))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 17, 65] (by decide)),(inc h 11 5 (by decide))⟩,(up h 72 [70, 68, 104] (by decide))⟩,⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 40 6 (by decide))⟩,(up h 108 [107, 100, 44] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(prev h 25 6 (by decide))⟩,(up h 88 [87, 120, 24] (by decide))⟩,⟨⟨(up h 48 [47, 64, 16] (by decide)),(finish h)⟩,(cycle h [18, 22, 26, 30] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 15, 29] (by decide)),(inc h 18 3 (by decide))⟩,(low h 79 [80, 77, 75, 71, 111, 15] (by decide))⟩,⟨⟨(up h 40 [39, 38, 8] (by decide)),(pinD h 50 1 (by decide))⟩,(up h 122 [121, 114, 90] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 56, 88] (by decide)),(inc h 32 7 (by decide))⟩,(up h 95 [93, 79, 127] (by decide))⟩,⟨(up h 56 [54, 52, 64] (by decide)),(inc h 2 6 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [4, 24, 40] (by decide)),(inc h 14 6 (by decide))⟩,(up h 76 [68, 92, 108] (by decide))⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(prev h 44 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 28 6 (by decide))⟩,(up h 93 [94, 85, 29] (by decide))⟩,⟨(up h 52 [51, 56, 116] (by decide)),(cycle h [75, 79, 107, 111] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 79] (by decide)),(prev h 22 4 (by decide))⟩,(bitC h 18 1 5 (by decide))⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(pinD h 57 1 (by decide))⟩,(row h 0 1 [1, 2, 4, 8, 16, 32] (by decide))⟩⟩,⟨⟨⟨(up h 27 [31, 19, 91] (by decide)),(inc h 37 4 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩,⟨(up h 63 [64, 47, 31] (by decide)),(inc h 7 3 (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0xdedb624c)) (leaf 0x1ae2dc4c897)) (.fork (.fork (leaf 0x7e0dc1781f) (leaf 0x145683504)) (leaf 0x1fa3746689d))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x10fe18268)) (leaf 0x1e62dc59893)) (.fork (leaf 0x3903a06c0ca18822024) (leaf 0x20230440841)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0xf85e925a)) (leaf 0x14227448821)) (.fork (.fork (leaf 0x101153) (leaf 0x14e86c)) (leaf 0x7))) (.fork (.fork (.fork (leaf 0xe60ec19823) (leaf 0x13c848)) (leaf 0x1181c7)) (.fork (leaf 0xea1942a835) (leaf 0xc2d7e23c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1298a2)) (leaf 0x17a2744a81d)) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1488e0)) (leaf 0x1f63d4798d3))) (.fork (.fork (.fork (leaf 0x2b83703e05e0a81300e) (leaf 0x11b62f26e)) (leaf 0x3e85f0bc1762c85509a)) (.fork (leaf 0xda1ac3282d) (leaf 0xb1d5c2b6)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x103e003fe)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0xc21742a81d) (leaf 0x15687c)) (leaf 0xbe13c0f80f))) (.fork (.fork (.fork (leaf 0x1760fc1d833) (leaf 0x13866927e)) (leaf 0x3706c0d51a43104a054)) (.fork (leaf 0x15623c45883) (leaf 0xd1d9c244))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(inc h 13 3 (by decide))⟩,(up h 75 [76, 91, 107] (by decide))⟩,⟨⟨(up h 31 [27, 23, 15] (by decide)),(prev h 42 5 (by decide))⟩,(up h 110 [102, 126, 78] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(inc h 27 3 (by decide))⟩,(up h 89 [91, 73, 121] (by decide))⟩,⟨(low h 50 [49, 54, 58, 34, 18, 114] (by decide)),(cycle h [32, 64, 96, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(inc h 20 5 (by decide))⟩,(up h 80 [78, 72, 16] (by decide))⟩,⟨⟨(bitC h 40 0 0 (by decide)),(pinD h 53 0 (by decide))⟩,(forced h 2 0 (by decide))⟩⟩,⟨⟨⟨(up h 25 [29, 17, 57] (by decide)),(pinD h 35 0 (by decide))⟩,(bitC h 34 1 5 (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 5 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 78 [74, 94, 14] (by decide))⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 47 1 (by decide))⟩,(up h 121 [122, 125, 105] (by decide))⟩⟩,⟨⟨⟨(low h 23 [21, 19, 31, 7, 55, 87] (by decide)),(inc h 30 5 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩,⟨(up h 54 [53, 50, 22] (by decide)),(prev h 0 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(prev h 23 7 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(pinD h 61 0 (by decide))⟩,(cycle h [7, 15, 39, 47] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 93] (by decide)),(inc h 38 7 (by decide))⟩,(low h 106 [105, 108, 110, 98, 74, 42] (by decide))⟩,⟨(up h 69 [71, 65, 85] (by decide)),(inc h 9 5 (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0xdc5b124a)) (leaf 0x1aa2d44a893)) (.fork (.fork (leaf 0x820fc1b82f) (leaf 0x14267d284)) (leaf 0x1b23544c859))) (.fork (.fork (.fork (leaf 0xd20c414809) (leaf 0x10d613266)) (leaf 0x1e62ec5a8b3)) (.fork (leaf 0xd619c31843) (leaf 0x1622b41882d)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0xf45e1258)) (leaf 0x1c22844f899)) (.fork (.fork (leaf 0xb615429843) (leaf 0x1656c3298)) (leaf 0x1fe3dc798b7))) (.fork (.fork (.fork (leaf 0xe60ec1a833) (leaf 0x126e46274)) (leaf 0x1aa334648c5)) (.fork (leaf 0xfa1d439835) (leaf 0x11d88a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0xe65c5388)) (leaf 0x17627c4d893)) (.fork (.fork (leaf 0xce13c23843) (leaf 0x15069928c)) (leaf 0x1e23b4728ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x11762744c)) (leaf 0x1f62ec5583b)) (.fork (leaf 0x3a83706c0d61882502a) (leaf 0x1da394668c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0e811) (leaf 0x101dfc260)) (leaf 0x1762bc568ab)) (.fork (.fork (leaf 0xba16c2a84d) (leaf 0x1548f8)) (leaf 0x18620c21803))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x13f8ce)) (leaf 0x1e635469893)) (.fork (leaf 0x13224444809) (leaf 0xcdd94242))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(inc h 12 5 (by decide))⟩,(up h 74 [73, 90, 106] (by decide))⟩,⟨⟨(up h 31 [32, 27, 23] (by decide)),(inc h 41 6 (by decide))⟩,(up h 108 [106, 76, 44] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 52] (by decide)),(inc h 26 5 (by decide))⟩,(up h 89 [90, 93, 121] (by decide))⟩,⟨(up h 49 [51, 53, 33] (by decide)),(cycle h [22, 24, 86, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(inc h 19 4 (by decide))⟩,(up h 80 [79, 76, 112] (by decide))⟩,⟨⟨(up h 41 [42, 45, 33] (by decide)),(inc h 51 6 (by decide))⟩,(up h 123 [121, 127, 91] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 57] (by decide)),(inc h 33 7 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩,⟨(up h 58 [57, 62, 26] (by decide)),(pinD h 4 1 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(prev h 15 4 (by decide))⟩,(up h 77 [79, 73, 93] (by decide))⟩,⟨⟨(up h 35 [33, 39, 51] (by decide)),(inc h 45 6 (by decide))⟩,(up h 118 [120, 114, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(prev h 29 4 (by decide))⟩,(up h 93 [85, 125, 29] (by decide))⟩,⟨(low h 53 [54, 55, 49, 37, 21, 117] (by decide)),(cycle h [98, 102, 114, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 8] (by decide)),(inc h 23 3 (by decide))⟩,(up h 85 [86, 87, 93] (by decide))⟩,⟨⟨(up h 46 [45, 42, 38] (by decide)),(pinD h 59 1 (by decide))⟩,(cycle h [1, 33, 65, 97] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 38 1 (by decide))⟩,(up h 105 [106, 121, 73] (by decide))⟩,⟨(up h 68 [72, 76, 4] (by decide)),(inc h 8 4 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5e07c0780b) (leaf 0xe0dba372)) (leaf 0x1422644b889)) (.fork (.fork (leaf 0xa611421803) (leaf 0x148e8a288)) (leaf 0x1181e3))) (.fork (.fork (.fork (leaf 0x1561ac1782b) (leaf 0x111e1c436)) (leaf 0x3d85f0b816e2c853036)) (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x2023e440879)))) (.fork (.fork (.fork (.fork (leaf 0x2702e02003a0680a00c) (leaf 0xfbdf03de)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0x3503a05c0b015429014) (leaf 0x150870)) (leaf 0x6704e))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x12f65727a)) (leaf 0x1d236464889)) (.fork (leaf 0x2ec3d83f0780ee1c82b036) (leaf 0xc658523e))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x720640a809) (leaf 0xecdd2254)) (leaf 0x14227c4d88f)) (.fork (.fork (leaf 0x3383705e09e1282300e) (leaf 0x15b6af292)) (leaf 0x3d87a0f31c434859072))) (.fork (.fork (.fork (leaf 0x820c41782d) (leaf 0x11f637270)) (leaf 0x1fa2f45689d)) (.fork (leaf 0xe21bc3582f) (leaf 0xb5d64234)))) (.fork (.fork (.fork (.fork (leaf 0xca0d412823) (leaf 0x107607262)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xc217c2d84f) (leaf 0x18ff1862e)) (leaf 0x4207c0e81b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0x13b66f280)) (leaf 0x3d86f0d81ae3484b056)) (.fork (leaf 0x15e27c4888f) (leaf 0xd55a3246))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 7 [5, 15, 23] (by decide)),(prev h 13 7 (by decide))⟩,(up h 76 [75, 80, 68] (by decide))⟩,⟨⟨(up h 33 [34, 41, 1] (by decide)),(inc h 43 5 (by decide))⟩,(bitC h 48 1 5 (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 53, 85] (by decide)),(prev h 27 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩,⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(cycle h [60, 64, 124, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 46, 78] (by decide)),(prev h 21 5 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(low h 42 [41, 44, 46, 58, 10, 106] (by decide)),(pinD h 55 0 (by decide))⟩,(filled h 38 (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(inc h 36 3 (by decide))⟩,(up h 100 [108, 116, 68] (by decide))⟩,⟨(low h 59 [60, 57, 63, 43, 27, 123] (by decide)),(inc h 6 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 12 [10, 4, 28] (by decide)),(inc h 17 3 (by decide))⟩,(up h 79 [80, 77, 71] (by decide))⟩,⟨⟨(low h 39 [37, 35, 47, 55, 7, 103] (by decide)),(inc h 48 7 (by decide))⟩,(low h 121 [122, 123, 113, 105, 89, 57] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 32] (by decide)),(inc h 31 6 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩,⟨(up h 55 [56, 53, 23] (by decide)),(inc h 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 18 [17, 26, 50] (by decide)),(inc h 24 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 47 [48, 45, 39] (by decide)),(prev h 63 7 (by decide))⟩,(cycle h [13, 14, 15, 16] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 39 6 (by decide))⟩,(low h 107 [108, 105, 111, 123, 75, 43] (by decide))⟩,⟨(up h 71 [72, 79, 87] (by decide)),(inc h 10 5 (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ada657cbb7178a2f92656c631059d32ae5dc8be499531a6c34e86d6994f16943468642994b07f435d4bd597aa1b02651c1f90d75328635f8ca10e620a02650c2850d7d327e29486ca993b2ff41e14c9b80ea1ae421d86c299331adc089838518512f462fc8bd10bfd325e35c86a10a713256089833c992705cc35b4c918d6601a410580bc991f11dc3594c8d863a322e1db839499130ee435186b8990718146414c8785ce0b34642c2a705522f7a5eacbd50bda320e3048be4990311ec3594c7f80e6075263ec0dd01be2f8a63dc72b0a6d31e62ea85d917c131de35c81dd0e2e076263ac0730d721a843614bd58d8217a45ea85ec98e730c4638c2a3053e2f7a637c28b051e2f8a636caff161d30ae615898e98d730ac4c64c699856262a633cc2b131131966158986980f301c4524c63980e228a630cc071141317e603889e98bb301c44e4c139826225a62dcc1311293166609889298af304c4484c559826223a602cc0510f1314e602887698a3301443a4c4f980a21ca626cc0510e1312e6138868989330444084c479822203a622cc111019310e608880a988330743f74c17982e1f7a61fcc170fb9306660c87d0981b30643e74c218f82308460687b2987b30843d74c3b8d6216b261cc6b1099930de35884ca986b094c2d586c49867175c3614c3185be0b32617c4a3094a1b5a616c0d30d6930ae4c18bed130930a60b786b697231f9c3f48c09885201b43604c0388721b0a602c86d17d621ba609c88b111a303e60784c90d72045c3634c0f8d6e04543634c0b90f61c4c43e4c0791322fcc44d4c1588ba029c35d4c2590b2215c415870b10592e3e42080c71085309e61388531082210c60d8c27183e30444298b8f100220444118c27182230744298b8f10aa20e441d882b105a207c4078c250ffd306e40a8709102d2e3e42188410fee1bf43fc4c27984e2e3c6088813183e201460d87f5182e1f9460a8c071816303c6098c0518062c3458587749807300c3c14c05980a1e42609cc130f35303e60787a89817302c3dc4c07980e1f2260acc150fad2e3e6088c1f183a305c60c88271052205440b88111002200c3fb87f90fe21f7c3e88b8f181a30243d887b30f5a1e845c8879e971f1f043dd87bd019a2e3a613cc11183e307441e883f105620b461188231022200c612c7ef0fce1bdc3f44c23905a20ac40a8705102d3086610879d17ce1e7a610cc090f412e3e24286b49823201c5f88808983f307460d87f2983b307460f8c11181a30243e187c50f7a1ec43d987ad0f422e3c3cf4c1f98321f4a60ecc170fc1306e60d8c19182a1f5260dcc170fc530663e58bef0f99305e3ec8be90fb530566038c110f8d301e6058c070f6d302e6078c0b0f4d303e6098c0f0f31304e6098c1516162c243b94c1598061e02609cc050f1d30466038c0d0f69301e6058c070f49302e6078c0b0f2d303e6078c1116122c1c3b84c1198061dfa607cc050f1930366038c090f45301e6058c070f29302e6058c0d160e2c143b74c0d98061df2605cc050f15302660387931812302c5818b010ed5302e6018778981330143c34c07980e30245828b030ed93026601877a980f1e24602c6af0f09300e3558776980300243a1800a97ff00243a0800a97fb002439f800a97f7002439e800a97f3002439a800a97ef0024397800a97eb0014373800697e70014372800697e30014371800697df0014370800697db000436f800297d7000436e800297d3000436d800297cf000436c800297cb1ac435686d297c71abc35586d097c31ab435886ce97bf1aac35786cc97bb16fc0034bdb8b7a001a5ecc5bb000d2f5e2dc800697ab16dc0034bd38b6a001a5e8c5b3000d2f3e2d88006979b16640014bcb89b6001a5e4c4d9000d2f1e26b8006978b13540034bc389a6001a5e0c4d1000d2efe25b8002977b12d40014bbb889e001a5dcc44d000d2ede2258006976b11240034bb3888e001a5d8c445000d2ebe2218006975b11040034bab887e001a5d4c43d000d2e9e20a8006974b104c0034ba38822001a5d0c40f000d2e7e2068006973b102c0034b9b8812001a5ccc407000d2e5e2028006972b0fc40014b9387de000a5c8c3ed00052e3e1f58002971b001c1f480049717001c1f380049713001c1f28004970f001c1f18004970b001c1f080049707001c1ef80049703000c1ee800096ff000c1ed800096fb000c1ec800096f7000c1eb800096f3000c1ea800096ef00241e9800a96eb0f3c0044b73879a00225b8c3c900112dbe1c7800896db0c440044b6b861e00225b4c26b00092d9e134800496cb099c0024b6384ca00125b0c26300092d7e122800096bb090c0004b5b848200025acc23f00012d5e11e800096ab047c0024b53823a00125a8c11b00092d3e08c8004969b03d40004b4b81e600025a4c08700092d1e0428004968b020c0024b43810200125a0c07f00092cfe03e8004967b01ec0024b3b80f2001259cc07700092cde02d8000966b01640004b3380ae0002598c05500012cbe0298000965b013c0024b2b809a0012594c04b00092c9e0028023000d2c960028021000d2c8e002801f000d2c86002801d000d2c7e002801b000d2c760028019000d2c6e000801700052c66000801500052c5e000801300052c56000801100052c4e000800f00052c46000800d0005) (ReplayFast.packedGroup 6 0x377624586b49b1b159c35d4c1b8ac61aea6e1cc0107a1354e36286651aa634aa628cc511b862184431885910ae309460d8dc310c2309442b885910c6126c35a8843108e20c46c68815182a205a60dc6b301c2210442388311b1a305e40a809f102d370e6e18c171086210460d8c17108237746e18ddb1b1a20cc40c8c431aee2e4461f8c0d1b1630f43d586ed0f59377660b88411b861acc41688311bb6363260dc82b1062306c6c64ddb902a024c40b4dd98322375e11282029a2328e46888a3a9bab1aec2b287590ad1374e05180a117bd374617682ce99a31acc1fd8cd09b9f236c28388dc994f329c3624dcd86362f7a6e5c0d50d69372630b861d0dad371e1af86c89b17362c3df4c17982e212a661ccc315a537166618ad09b87305c4264b9197221faa6bbcd770ff537060c1850f0d6d36fe2e386bc9b7b1b0417382ed0d7a36ee2d285f09b7327cc14889f49ae72fa41518d729b6f24ac2a3892c9b6b28e43058a3a9b671af41368b6504dd36c663882e305a536be286818d17ca2fd45f14dad92d22e3c4b34dab927224ec495892d123e1cb448b4da98a721ae26d3c2cb0e060b526d2c6b301721bfc05b4da38b12158a6d0c38b0d7d367e08983449b3b1af413986eb04e1366e642839c9b3302941014d9782ee1ada6abc6bf060a355a6cac6070c061b5a645c5d70bb6322c3654d938d66030437580bc9b231ae40ef81da9b1f0b6417f82d498431aec09682090401325e35c8437192d312e1c4812506c92e3e5c78c4b046a163435b4c4b8b221ad25c7c6bb045208b435c85950d69308e35d820f19e930460d881af17bd307e18283070d6a307621b848699ab33543654c27825a33d2623c105042a0572624c6bd173e2e942e24c058586182c3604c1385061afa603c3410d8d302e4f9829d13e936266c48c0b180e304c6298889180a31246238c27183a307c608886910ae21ac40a8c23171e205c40a885910ae1f9c3f480af08ca1aca5c7c7ef10062e3c40b881510b2215c3fb87f9018a11f435a4b8f90221ffc407882510722e3c4274c47988e207c6258c25106931266258c25189220e44288c2710d5302e6bf88b29b1323144618d89181622d26c4cc53110a316c6318c199afe22c2629cc531832305c4288d89189220ea60cc867182e212c420884310ca21643868856982f362441b883518463636622881a9b1331146238820988b31146c48d8d182e30646c58c209b1b2e443f64d899aee1ff26c5c6bf1b16362435a87bd08061eea6c5c6b70f7a01243dd4d898f76347c3de4d8792ea2fdc4bb4d85935e2fd44d84d5d9aba1ad4531830b14c935765318cd914c9360e6c18d5d0d8a2ac43338aae9b071af4557837b156135765578d231561330e6618acf1aa62b32661c6c519862b3c6ae8acc9987330c3654c4195de2ffc5784d8195ee300457c4c49988e20946248d77183e2002623cc471b022e446204d819aee1ffa5c8c7e717221acc03587e89aff229c45481330d9135f635f89a3134209843634d7b83aa1ae26bcc10b02fa05da6bbc7f719361fe26bac85710b212bc2568be49ae7018402e4d718bbe107420c4d6f88a2114c5f04d6d95360d3c54e4d6b8d82359c3b285ee9ad31b1432387610c91359e2f386c09acb063c36a4d638d9619ec3b286829ac3077435c4d5f8d920e0c1b14d5d8742356e6a986c49ab316242434d578d7e31bc5f1803b1941355609784e50d75354e34883a50d952eae35a848b1756354624a8be49a9f029418282ce9a9b064c0ca8bde9a971b241ba812906b5352623c86b29a8f1be40e14d45824a04040be81629a87078408081c49a830ea40f281c09a7f065402e4d3d83c2064c07c81c49a771b141b78319065d34e61a4834b17c534de04a809917bd34d6194832717bd34ce1b483730da934c62e685d317c92eae35a848b1756121a697cc6f04dd34b62f486c09a57190c3624d2983c62f8a693c0690171349630d861f17c9348e1b886c89a430d6c3644d1f808e1afa68ec4b109661b5a68dc41d08e52d3e35b86bf19ba0e24663827f02de2d8c5a78be29a331a843638c990d71343e35d85791a1d330e5668acf19861a543604d178d76161c29485689a2b1b1c1c1835e9a2715e42b24d118c26183c5f24d0f8d76137c22a85891979343638a81749a170a0435f4d0991c223da683c92b03ce24b2682c6010e9e17f2681c0d70d69340635d84df0ad933fe364831d19fb0e0c6774cfb8be21b0267cc6c9063a33de1c28cee99eb07ec35d4cf3874e070a678c6c906b21ce41ae4ccd8d920e0c6664cef86b21b225d8cba917621232676cabf17f62b02675c72903f533a606c86b499cf2f942cf85f099cb1ad437d80d299c719fc3ad868498070b3c39982ca9937326c60186b499c328445114cdf94da2fe45374cdb95b2336a66ec6bf07120a025fecbfd15c5336e5fe8ae099b318dc3614cd785fe1b5266ac39b0e4e0e52667cccf0919334e35d81fd0e4a328a668c6b30af2115423a4ccf8e8e123a665c255199533361898358999716a43624cc988a21062663c6b70712324a662ca9b069a2a72661cacd07622b3a660c6110dad2ff656e8bfd15bd32ee65d86b4997f0e0c3634cb38bc632ca65ec5670eb615b265dc4870ea2122265ccbbb17c932de297852d17c132d62638be0996717845f04cb182f2)) (q (ReplayFast.packedGroup 6 0x2f5c6954ef5813a3bd2784c20b013a06441014f0797be35347484c0998121aca782c181006239ea686c6b71a1a324a6e6c3191b99349e35982151a4d3c0e10f82310da93c06014809b024638ea77fc5870d713bf65c7822318353bee0878e4a9df305f40c08be29def17042e18d2a9deb088c107812104053bce10a80fd02b93bc622f8de69ddf0be431486c09ddb18e431d8be0986b30d42d386bc9dd70db436483131abd3ba62e682910d793b9e3598e450dea3902772ca19145d3b8e50c8a2a9dc327dc5054edf9b5a278a76ec9cf13c536164e789e89b0f361c6c24edb9262251a76cc9311299362e61e891a9d43241448d4c65920a2482626cc4d11ed35fe6bf88d298c322e44694c679afe2332751c8b9119935f66be8ea313f135f66d68d7d13c936b66d68c6718c231944cc4dad9b5a2742633ce9f18ce3a844af4e9f9d3a3a7c4a44e9d9d363a744994e9b987a3a6c48e4c3d987a362c4834c3d989a30f447c4c4d98aa31344714c559afe31544674d7f98ba35fc45d4ed797ce01040124daf8a1206246d74cc98d7613a42c484610ac52fa62f1841b17d2148c2198cc89dab165c2674cc3878e0f02620c3c70471360e1e282fc988b0f1412d4c5398a631126bbcc53108e35dc6c1885e98bb314c62e8c41109133b66768cc29abb35746614ed395322a92768ca9715493b3e54b8aa29d9b29fc5464ecb94fe2a2a764ca55187d3b1e51b8a489d8b28d45244ec3946e291a760ca35148d3afe5088a249d7b284c5114ebb93de280a75cc9f114053ade4f88a049d6b313c4ed4c2b92a630aa759c95518553ac6494893c9d5f249c49e4ead925224fa755c8ff122136266c488ee9d5336244764c45908e3172629cc53188a2072629c819106531b65738c6c98a32b946364c5b95ce2baa631cae515d53a9e75388d698333a9c46a4d899d4e362446c4c5f98be22f2753cea71832318c62d8c5118a6221a753cc5f11813a9662f88be98db2ba46364bfd95b62ff2661cacb198537165648dc499db2ab46764d5d955633b2606caa9181930fe5308c3e9723297c5c84cdf94ba337c6ae8a6699bf337c5384ea393c235f66d689cc989f267c6274c57933a315a62cc99b18b136164cb8c609b5b31946d68d85132a35f44d24d859b0a26ca6d6c9bd137d30ae4b28c2a98d7258c6354c6992c231a26c3c95d18cd31967508c651b0e256c6d6896a9b0f361c4bc4ea1928a3a7e4978e9d92323a6e4818d8b91ea30f646f8c4d919631566bf88b698bb21746bb4d7f9b0635fc62e8c5510fe216c6264d7f9afe22aa6c1c845188320644174c438f5a310a6c0c7ab188531b66368d8118822bd26c0cd8115f931b66368d8318822bca6c1cd8115f533b66768abd1b062ad2676cced158930366068abb1b062aca606cced158530fe61f8d5d14d530fe66f8a7497232e446ae8a689723337c5394c4f989e2e446be89ac972336144dd4c4f937a271a62bcc57189e35f44d54c4f9b0a26e262bc9bd1389316662c8c571afa26a262bcd85136d31664de89c298c3318462c8d7d134d31666c289b498c326f44e04c2b985631846d6897298c3361c4c04c6b98d631846d6897098c3361c4bf4c6998d231846d6896e98c3361c4be4c6798ce31846d6896c98c3361c4bd4c5f98be3184628888318b1317e6bf88ae9aef35dc62f8c57189e22026bbcd7f1159310e6218d77172230fc6068c3d1b153a6619186c69d2f2adc6d08ab89d2b18ec25e85211c413a4e52d82e914b1336666c86b5061a1afa69fcbe900e634fa748cbeb026e043c07b4e8f8d7604b46114dbd85c636f2746c2e30d821a346de4e8b97d2017c02e4e8997d2022c039805c9ae32fa46b84d4783c204046a38d429d0f02940d382250282080a68dc6b308b2346a742cbe919913a0e5c78236991b32343654e818a12062442c88570942126c6d780eb0d6530061c38c0106060f4273fc6b308ea1d2c6404e7d8d7633d438e81fe9cf7057c38781609cf30e643654ce599ca340a5d8cbb10d692f465e886c2997b32f435d4e7797e2022273ac4f90d6d39ce27e86b69ce30cf43634e6f8a7e1ae2736c53d0d7139ae29d86b89cd313ec35b4e67857a1b025fdcbfb0cd9399632286c497ff2ffc1e54e63817a1aca730c4730d65397e23a86b29cbb15a435d4e5b8aca1aea72cc5ef0d81395e2fd86c29cab17ac3604c39981e30e2729cbed048d39462f686c09c9f2fbc20b4e4d865e1b12725cbeb01ed392615f86c09c8f02dc3594e4581821aca721c0b90d65390605d86b29c7f02fc3594e3d84da1af271dcbe7004938e60ba86b69c6f0cc43624e35867e1b1a719c3470d8d38c61a286c69c5f0d0c3634e2d82e21ada715cbef00a138a61b086c89c4f0d6c3644e2586be1b22711c35d0d9130de6078c369c432fac25c4e1f83ae1ae270ec1d90d71386e5fb823a9c33076c35c4e1784de1af270ac3630d91384e32486c49c23171435e4e0f8c961b12706cbff0d51382e2e486bc9c130a1c35f4e0784fe1afa702c5ff0d85380e2fc86c29c0319fc3654dff8d061b2a6fec67b0d9537ee2b586ba9bf319043624df78d0a1b2a6fac6810d9537ce33e86ca9be3034435a4def872e1b2a6f6c1ff0d7537ae10086ba9bd3123435a4de797d210626f2c4910d69378e24386b49bc3123c35a4ddf89121ad26edc56d0d75) (q (ReplayFast.packedGroup 6 0x1ae470c86fb1c3d40be07e902d842a06f25a7c045169d2f3e3628be11dda2f3a59dc22f185130b66168b3b1be140ae17182a5059940a66918e22a04f236c46e8189031a2f8a6a8c4931aa12d4e0de8b530381409602486bea047098435f502198a631747dc88409b5b31c47aa4ddb812202943598c151bb53d2e311862f0dad3ece3608fb31ca93a5e74b8a951da63fd47a54c5f88aa376a621cc4311921adc45a8f8f18be23444724f739d2e3dca764ce971e953a4e7498ec899bf3a4c66f4ea598863a926c3cf6b1b0d3d7e6218f6b1ebe36b44f44c599ed6316274ecc431ebe3a744a64c579ed6315a75acf6b1d6930666218c18a03f310c62f4d7f9ebe310c6bf4ea798863a9a76fcf5f18863dac76f4d8b98863d7c6c54e9b98863d7c74d4d7d9ebe310c7b58d7d1415319e7af8c4318cd3a7e6218f5f1d3d3b367af8c431d3a251a626cc431ebe313262acc431ebe315262ecc431ebe3172629cc431ebe314a61ecc431ebe30f44904eab9d523aaa6aece971ab933b674b8cec981b3a5c6064f999f323b32765cf991d952e467498b90987f3a4c52b8c3ea03b3e6453d501b9f3229f2665c45908b62f8261acc3519961b026e1c3bb07020c241198dc29c8b1acc06f802f1c8940660888e4a965705745958162a02f04d409c8bde9b47368c35d50158d8e044c70c5013825a1b22808c6c117c2401c2cd8d2ca01f05040a18bdea01b341c49c500b8d6a2e1c1ff8baa9c7f38fc3748e62a01339543ae8e50a00f17742ef8be0a00b1ad40488dcaa0071b241c4813d19dd400649581ed12593ffe36585290d4237f27fec8590936215a60bc815102e305c22b86b29ff7041426181c49ff31aec09d8ff7844637aa7facaa1151e2a427f9ca9b1f762a726f6c6bb044a023c6f64ff186ea04b47f7ce271fdb1cec7114feb80d201ac6964fe98d6639043798e3e9fcf1b241ba81251c493f9603181e303893f8e359803305e6349a7f0c6b704463f7e0898d969f0b0ebc7c24fdd93be1afc4ff8a011fb736e44f38fd99392274a7b6c9fb13fa36e44e48edc9ee32ff46e28cdb1fa939f604e820b1cf936061aa86c69b1315e403486b29d53310c7548d891f1e231a6c4cc191b113e663648a771d3229e2621c87b020a21f274bce970d913d7e7af8c431f321acc1fe8d809ebf1af46c0803718853dae7b586c11ebe3dc435e4e9394b629647eb8e931eda1af27ebcfa90d653f565768c6c9e773cec3604fd3811e04ac72f4fd1825a3f3e1c183649f9b34c46504fcb8d66026410780291c853f266e788b49f8f0e0c7384fc580520dbc7e1c10302b93f0604e8f549f7f04ac5d14fbd8072009c71d4fbb8cb619645f24fb990b2038442b4fb78d8a13045e7c59d1a552f665ec8bcf1cad397e0208ba3805238ea5cdcb9b1746377a5cccde91732378a6a4c6b3092a0fdc6a487491cbd3d1e35c842b1e8d3ed624b84990dad35266a486b29f671d2c67d4fb1870a0d92742c4311d093ebe35d813b1f5b08ac6694d238cce348c3624fab8496394e12f8e529f533ea431882f50d793ea631686c09f4f00b471d4fa58d6a10dc65d4fa3893e127436b4fa18d6e13fc2628e7296ab2d545f14f9f852e2f8a7cec3b70739328e35d822319453e6e27f8be49f0b01a47c24d77925615244964c259b9e23247514c5398a630946bb4f999b0200d46214f9793f63e564e989e69f27236c28888dc9f232a6c32d8a9c9f1f236c0c188dc9e372f8c77c802f1e352eee3618bbb0d71341668286c29c631b1c60387311c613e365428a909f171b0461a86ab04b13e2646d850d11b93e1e48089089f0b040c0de4f839256152c4964d259472349451d4f81820638da5e0ce6d178236a27bfccfb176a34b27bec1a703522f7a7bdc19b033a2f7a7bcc0711ced3dde50b8a1a9eeb236c28488dc9ee71b1c5478cc51d9e2a4c54f8f4a9ee3264466589929edf0ef43634f6d94b23bbc52d4f6b932230d44c94bbb885e38145dd8e6c9ed31a8421b8c97178239b27b3c85910ae3d9607580f117c538867108be09ec728c45214ba7974e2e747394f61860a1ad27afc9911e46264a651c13b19453d761c18e149eb7010c7804f59973e2e5c6ef4f57990638127aac2e305993d4e5438f5195262a7a7a7c13b0d6d3d361828da6980b30145f14f4b9aba30345fe8dc518c6336c6284ba5973a2e946ef4f498a8a2f92705c909123d36fe6df875d1c153cb636483851e5932ae36186b5086e38145e88cab1bd13d1e2a28e6c9e8b10942f94f438836379a7a0c09d05c60b4279fcd2b178e383a737c6b9098a150c7374f3d9bca1d3c6ee4ce78d822f54641842519cd35261fb84951a913cee6418be50b3e396279cc6c9025a3cde364836f1a413cd635a8493085a37a2625c36f18953cce36085a50d3234b2795cf2b0d913cc62198de69e5f1acc31383fb0d66109c2be8e609e5b1b2409d8cee9e5704ec1c48cee9e531b142d284c31aa53c762bc8f1c9ab70ecc6ad4ba1974a2e8472f4f278aea3402792c09701362f7a791cc3504a21b02790c6bd06ea00cc71e4f1f9c3e1c5470e4f1d89be15ba78dc15f0e22059278cc12519ed3c5e27484e717c13c562758e269e2704a45ef4f118446080a787ccf90d6d3c3627184e117c12ede0148d26975b2eb45db8de89e171b147078e130b4213045f24bd79c26) (ReplayFast.packedGroup 6 0x446e1828091059d4466182809105a530567348e22a043305c35a88411ffa315262ecc1718ba408260bc815102e305c60a86b4a22f242c48f90e4a22b40744f551138d82189c2138d66a09f41fc8274f818d8a0dbc7c051118a3614745f04c5d98ba314c7fe8842a21f1b0416782cb0c5242ac67d510d825a442e1ba8e22a21304ec7885107981201a472a5105990617d42fb8b98a20704140818d2aa20304dc09e8c84a1ff0bfc16e82cea1fb04c40948c849cf31b2c18e8e78a1f731a449a894aa1f3418c5424deb832237aa87bc6c1084e43da634cea718d1361e7538d8698d73a9c6354eb39d4e3aca615cea718553b7e7538ede9afb3a9c6be50f78d821a4c69650f58d123ed2879c0a3007e38ea74ac4c71d29384e7098bd717962f92712c6c906260dbc71250f184123c42877c6cb0d26175c7004f53871233c275ec9d313da3f7475b8a0f1d7a287c7608a3120da290c767907f1ea63b227eec9ed1fb943b66da8a289f0f24e46d58db71f0d43ae36585290d4e1a7c6fa50e9875e06f281dd03b1b022f8a74cce990d91328e35d8ff90e02328a873c8db0a262372872cd071269438e5408a84a06f360481b4e6986ee348c35e4f9f93e627d46058f9e9ebb1b247ae871b19fd39ce7398e69204a36847034f3b970e2e2c79d503da07a1b02710cbf517c940de81d903697ab018c0614b5196a238ca81ed03d17a93de60318f78a1531b0430290a89a431b241ba812d1a413f1e7e386c696f32de45be84dd0976131c71050e183ca077c36a50df8d7207840868e1ea1bb1afc70486ef1825436e4f98d3113e9436635f838d008a381a64ac6c7071a3252753c9590432255a7cccf991d4e435c4684ea79d4e23a286bc8db11ba232439088c69c433bb47104f1585423d52809d0131e2a1aea86ac209014a04b46ec4e499ab61a3472450d38942129c5f250d1813a300a867c19306424062866c069042a06f4865c7230375432621b90489dff2e3c1018cd303223bfa863c4371731325636383b719293d7618e8f5ca18b04c472f4e138d8a39943af8e12a187117c2308be0a1831afc02283051c0d379e20e8de6a17f1b0c70187631cad2cfe59f8b43167239da85ec13b040542ee45a8c6111ca239c7c790b9918e3a8a85bc6bb013a083c675c6bb19d6329285ace51201242ce17486bca1630c146014f1183223c42857c58708aa37a2660c60d1981347e66c82cea04b409468f86b4a15b01a40de50ab8bca1b0a854c5a31f65429e35d820b013a33d2852c2df05a9428e18f832120ed42860e186f903893ebe35d80a51f5d427e49581eb125942761d68bfe9d5b161c60d4eb19d623ab4495892d1246245c3968914989f356c3468e7898b31ad44208c1718a5406e4f989f51b72174435e4e939d26406a61fcc3f20353b2e61f8eca98d331a462c4c19983223a27cccea711d5406e80d8f989ed7406c5444cdf99be28f45274c5798ae3dac62789dca137315c4ec501d98ae275a66fccdf20392e465298b90a0ef02a483b5099982a115c35a50978d861a8c1de86b8a12b305423186b4a08b082c04e813b1e213eae14f8faaa117189c8454c5f8d76162462f50158d421ae47b79014a0172e148054e5f811a397a7f8cff10d913da67b486b89e1f137c6aa8f0e9e333c643644f279e4e1aea778c51d083e3bc26cfc6c7076e367a834c03f20d135b654d8a9d1ada4112804d0090d813efe04c8fbe9b7f36fc35e4eeb9dd61b22849cf230d56095a630cea518c142463508df4a11f0c7c1908bdea11b147c6f9508b884e421a844c68d0d95421e2d286990be542167768e00a107040c0dd5081863e394a83fca51172141f60218e3aa0f7083410286d4a0f31b0c2eb86a11c0941de0558bdea0eb175c3655073813a030a838c6b3013a398a681c0411a0541be18282d6982b027c60a86b2a0db3a4c765506b9a52387a834c08d02462e8a833c8c711a133a662a8c4d1a123e3c463505ba0b61b0c6da86c0a04b409420186b69b971ad46e586ef19d12ce659c8b3d0381419651f9063a03a293466f50618ca22a725a4c0e309361ad278fcf1f0d712d0e5a18b4903812cfe59f8b4503813e6e2818f9aa0bf161c2b7505d8a4e14945f04f79964a2c8c58e8d291ef1416e51c82c914753fd65928b2310b2215c7b380e30d663ff435a4fd595022a1454a8ed31aba2ff47ea8cdb1b8a3fd460650598d2e383282bc4370d85415636483751c4a3f9c27586b6a07f1adc09d903e9bf71aec60d87531bf53d0e28b84351e8538fe71f86b2968306f45a081c2a0a71ae448a8db720a3247c49a50218d6620b4810504f981a3d4e80d8f529af335e435b504d985a3be27bccc7d1ef134a60f08d28976f1acc17186b301362eda825c6c5097e34aa73cc6cb076e065c73c50498d722e645e08caa9b5724ec6d58915123d411e0c88d40999f333c35a4d779aee3e0c5f2504586a21b52811d0230d8d410e5218a9f14a22a4c5c89041a0362a1a81fc389185140f62118be4a0770d4c3634c358a521a843434f239e4630d435e4d138d763c346894cc78b0e36a2596c04519b940d681a86c4969f1adc5a786bf0d6e00f41c48d0b165a331a672c03b19c940e62bb84271cc130260358c08a0670dd481950379f762fbc5f150359cca1d5c707503380660572697cd2f0d7940c665f86be9c3f)))) (q (q (ReplayFast.packedGroup 6 0x3ba646386b7116a465c8e68ee9227a3afa72fc9011212319472f51d19466290a8e7c8db031623728e6cd8522ae277c76e4ebf9d923a6c8914f7192023a6c89191411d99379e22c8de6a333466446d5037953640dc54e4ed391b633a446e4fd59ed63f545498cc5153e3b4c7b84e53854e394a87cc9d313fe279c8aa9197146243e262bc6bb033e429a5bccb810a5a2de2759ceb318ad30ae6158c569d6b3acc75a4c5b98563ad25fecbfd18b5318e5fe8c62a2a3454475f51cba2a228828aad151143d306660c91549f333e648aa4c6b92a231aa8a9c8e722a544ce89986b8a21f300c8874ead9d5a1aea8a7d095229d456e8ad86c0a2f345e4360510da21a1b2279dcb8d1e7547267a986c8a15f42bc35a4fb1862604941b78fb0a08b06448224d879d3218f2829ce9906553cce79986c0990332043594fab862a3eaa61dd023187546e68dc9052a22f445c82950f99486286c83f8a2d208228fc87c4edb9db6361a827ca31209d44ce48b900d222e253c4a58c6b2265339635a80df19c946be42c8857235e3d9a8e3c2a105c60b32663c6b9086e331a8e2ca43144e28c26f8c0731be134fe0308d3ea387161c5cc50598c564162878c12121e13b367668d86a3830b9c88d5149824645228b2cc8922c92cf66bd8b3d1c3146fe49a8ed8a37346e488b518f9a52463a634ca271459402e35a8b8720153a7674e8c68a07340e43594f5194623d426f5c6bb041237aa5c9cb9317c12eae1718c7105993dce35a8d511ee62eaa8b8d1711e7539663048e58a37b34246324edb9b16341c76d4c439886454a85dd0bb22a5455e4fe9156a37716146fd51b9a36224d28dbc6b711923e3c6be4f5f90b2039442b51a19a12468446e50f9a1f23d7a756d0c31d5946d634986caa3672fcc7cf4fb59f6a32028d8cdb7122d468645a91a09cc339846c351af97ea434a8d6cd751dbd46ae41586b3116a1ad44208ffd2259439687286b8a3533dac54951a7840e080a730d18b1db52e7e5cf8e60a34b1adc4648f8f1d35465645a86b711923e3c8ca4c238d76027461151a393ce465a72fd0531a0e24d289cc0332271316662c8c5d1cbe20aa8d0cd09225a3a0446d4d918d72087c6c84e979486286c83f8a2d187e419474b519f929e31aa8ceca9b20762a728cdc8e522a535de7c48d76a33336bc46e519793f6455a8cacea31a11464e0d181a517bd464610f8e1aa267407463491329ea3290c836907f1ea1410e4ff8ec122a241b450f8ecf1462410a8c7c1bf0e1e07028c6cd091215462e6848ea0a31327544f351879d42448a8c2ca2d230727ec8ab8a1aa27b27cc14b89f49edb3db48ab515b8d1a456a764c8db11ba409c5f88ce8a0a7242c8295043a0863b22829c91520a6247c89e5181945a41928bfc94b18d145f6684890b123d45ee41586b30d6a21047fe8d8a9ee330347b84f979f2e455a74fce9f1b0d3d4676790411ea23b226ccc209033e36627d6c6bb014a3eb28bcc5a50d1a3dfa8bbca9b227e2a728bacbdd19f53b860158e3a9bb3023c1058dd89de310cc7784edf9dbe35f477091739b7227228b8c74d19cd45be1758bfea2db3b74770516b8c12402289ad1350d8942363658693211945a61678c032169459e32686530dad459664d90bea2c733646d351619aa239fa6b3c5a51acd379e2938de6a2bb231c8ae86b6973f2e7c6474cf5a25614a467a82090d75457e18082db059d3e5e4ef86bf0d7a272c6dc8f969bcf10d46f34d99845636628aecc6722b9453e22a914e9e67109c799515d9a123f248964f6d93be1afc4ea89e71ed935860ef8d609d0b1074742515b8b4a34b28acd0a9207933a6284850d17c9433e07e90ce982f3dbc1db8df6a1c724ac897892ca017354480583ff1ee71d3c6f24e4b81fa392a75ecbf117c944d6081913499b7175c3614dc59b8a336a89acd5b0d1a3932899d133226a3af274bd1351ed63a5c7b990e2a25b44b460b8ce89fab44d47ea4f5fa26a3a5a764d1351d913b868998ee09d4f44b460b8ea71ebd3a7660b912d1d393afe8998ebe99c344cc6704d7f982e35fa76fcc17225a3b7a6c5cc17225a362a74dcc17225a3a6a633cc1718cd3a7e60b912d1d3d3b3660b912d1d99313660b912d1899315660b8c5498a7305c6294d09a25a342261ed12d182e30f2755d12d1d553aa68968ea911fe244a5fed13517f9336e89a8cdaa2af44cc5065155a25a23f28a9d12d11f545468998a0e9e67189c799514f8d6a0c14165514d859a1c1c16a514b860a02941654f498a863d2276bcbdf1ba600b476b5149805a43ca8a3c1071c9545166e982caa2871af41738f209afb44b48998c1713be35f27b8d13519da3dc277acf7d1de945066838914a27f40ec5f88fbaa2234444793513d926e2404750513b8d1a01a43604ed99db231a289cc37902b943a607f90e8a26f040c87451358d8e2b5484b8ad6a267281c8998a070d86176c50451338d820a945045131924a36aa596cb2d0d7d3206647874519013d8684a84551ec2300a897c1ed03d62f8a896c8f1225623ca806c6b9122e248c806512b83421aec29581990d7144a604e82e705993ba64f98ee913e9449e66c8da69ddf3bbc35e504f9486413a892d04115253c4e0988f12a2473b6c6c351219202341c4849050a23f05b40b14ca383321d6c651511d90b2215c25584a90dad) (q (ReplayFast.packedGroup 6 0x358636386c30d42425c1c481251c461ae43638c011e4a43fc6b080431e01358635c811317be35345988d611e3e079469950f98712049467751219f323aa4480890d1d62316c75d8ce11d8241b468385870b12245c464892311a224e48cd919f224240748bf89eb21f1483642c84a910ad414e8298e99241a1acc8a78579240e1b2c65183890d8e0c4c1909081228a1ad48858bdb8d8a1af42d28bdaa0a70e240928ceea41b481c365875b194648348298125239148361c4812519dd414e74c8da719b23d3435a86c30d964804362868d1c021b1c19090811e4a0b3417382ed1d1a1af42fb86650b4a412c64183f9189238445ce902899cf1a4c6734e8b8166036a8b2c6c319aa45947455207a40e0c743635207871204946774c9b8d721b1c64a8e532046400c70181ad1936481a90ac6b920ba331a5acc4370d712efe21b85871cda331c5df8c78a2c31acc2bc9160965b1b1433284c3194d2f6e35986bd17b60fec73f4b3f9a522cfc5f150299bc21d546ef4e5b8af2396a5b0c6c50cca12ec31d8ca69a331a8468c822f0d714246365852921212d6e09d83649cb7332c72d4c7f845e31fa6c8cb8f044632ba651cca30712442a6b0c21f1ac138c63638113206a305c7188d91188b0d441a786d498271af41fd86270bae1b14346866523d238447e68df99bf21b125e5c1850da946168319185147d2f260928e249bf312fc6fc8bc909dd328e35e8ca30d660fec3138bcb0d86304c3658f230712311474c8b5b16c21ad4022822f060a37c48148e11165a174c2e68cf116b1311678c86c69f1704946774b598c4e175c3628ca70d1a12fc8f48be496c33a6435e86b30c4e1b2c6688bdb024a33c25edc6bd07f6189c362868d0cca40d48258e1117b63542651cbcb18261b2c36185d71e460e246518045045e3d3488d830501222d845ac82b71f163114157832d055a2c5c03980db18fa2fcc90a905306261b1a90ac12519dd328e5e58c130d961b0c2eb83891946485474c8fff241a0494678520d96b63a6435e86cb0d86175c79186c5241a1a34332912b1bee412c7b786c702260c8479292112426424c6d38dd1221e31142fb85f519060abc1fc82ad1c222cc48ea8ba4a0a71af431486cb0bae1b14829868d0cca36f48bc8fcd241548561c4812519dd483e1c4812519dd328e5e58c130d960e24651920f242a3a6436586c30bae0e243508e010d1a1b140928cf0a42b48340928cf0a41f0e240928ceea41b2d6c74c86bd0d961b0c2eb8f230d8a1a3433286c71c02412c08983211ede3c949089093242631146d38dd1221e0abc1568b310bee17d46418b371af60fe45c7920ca4230adc7aa52138d8a3a6479186bd0cca1b2c3468d2b09862d6c08290350712484c18186c706423c9487f811307120d5c908811306a22dbc1c4837302aa34cc781817b241e3642908ce3504f60dcc10a83691e0243845ef8d4d2421484e0928e22a423017c0e2520f80863532600c3bb046230025e5c6b907121b0c60986cb0d42175c5e5812519e12f2e60986cb0a521b1434686c71c023a6478c4caf8af2115465e4c3b99b20c148244c99845e3262901c13d24052f4e7c7919a9a632a9c6065061a0c22a6a745c1a51d15304e609831d0d8d304e1c4812519dd2f0e5e186c4979b0c0c1674bc3897e2f0c6fc4dbf8d7a0fe45d28b991b7e2f348614b959c0a1af436190491782425464182cd07f22e941768e10a41b2e947084c798baa1af421b858718f2430c1fa8b65241a2eb45ca8c131a6236fa6a9c5d5086e161c3628d53206a412c25d8bd318f2430c5cc8b651bd230ec2008caf0b5e39ac76a8c38967f018c59f4bc397862f2c7354e2b81de38aa906d025008a378a885c1252215482e641920987f23842903c6b9076e48160898d7aa0a32424828917e984b31848cd8c2522a52d962c38c1c96c32d845b28288a0070e24801920319dd37c635a813d026e2f7c6e98df0a28b0c148a25203826e2f7a900c5d70d8544be49a8c6a9c431524710912ea0731acc22d9038a3ff126c0614e4180660b9c72051fd886e39b26d0cda10d913c6e58f8f1aa2271d8c8894f1b963a2c8478d51fb93fe45428fcc82b0d661ad4420917b1ffa47de8918db71ee132de65b8bbd192d362e7b88d8b1b6e448a8fac215206547ce7c191f1a002466281ecf9f17e2436a8f7d1ef2079468e35f89df1b72468a8f7c59f1f6544d634691349f8708547e14c6d8632389a87bc62721ed45be1d5916ea3431ad442091a097fb2ff463651e1a3c21aea7a8cec11ea145ae34c916aa3633b648d88e9ca2d710948b5500b970a402a5c8ca3f172137ae35d82231bd5323e2b98c8ea16f1aec09690b6a3db426c4f54e7b805e39ea8d9d1b321b53a260d68e889e8b18247a2506f9ba641ba8f5d0d5108146ae683917f1db2250475090d5235539662118e589a3b216468e8856a3d3108c30485f2a19f04a486751e793be1afc4ea91cd13ce27246dc919698233044107820298a3356c3468dee98c7318c62851e5a0ee43c28f1c85921a6215a81cc6b30c4e0fcc81c51e198a63174421882d23bf15dc62f51dd98a63a8a8edc9ff22a947665138ee2a3af0a8416f914ca3ab2e3c6bd4ff78d7604847fb4e9793d627fc8a88ec11d2d474e01982e71c8536660908d989d2f279c8aa919714623a5a75fc9c92399) (ReplayFast.packedGroup 6 0x3a72653c321063e3c92734c3751cd2329c35e51bb9e2e46ea68cc3fb0cca13ba5e3c6b90b0e3da2695c62723d1348e2c18cbca203440436151218d9204941bf8c8b86d2388a880d10119161b142d28a8122421adc364812514962a9c3ad88b5203e3e647548f8f119223448cd890f1d6236d42eb86bf07123d6c8858cef1c46272474c8d2306e634ac7078bc71a32210462989df232a242c4928dab1d6a35ec5638e010d8e2a3c35090971bde0c8435c89171e4a2f7c6d68c011dea445c87f8a15128231ac8bf8b31203a274c6cf89eb144e18a475b8e9722f2436a6bdccf90d8d2cc635c811316622cdc5138d7b2266087c6b64d199d321adc7a6804507263464700510199161b1489086b70d9204943ad86b322022dbc22c845508b61ad47768c331c021b0c68c80450d7d2dbe3ad9121191644045b78f0f1a4a1afa78fc6b91a9a34a478f4ba19e321b1a692cac70d66189c36285a515021adc36481250712442c6778e231d32348c7008d2b1c1e2f1c6928ba11919349686d88b5203e3e6435b8f8f119223448cd890f105631748ca890b124a36ac7548eb10d920e2488589c91d6a049467786b314962a9c7f98be51a4a1b1c5478bdd1bde0c8484589011cbe31ac80e8eb90d861a8435c891723ca46ac4a089d3230e3f7451391cd22a2472c7a84c8d87ee3842787c5d70d8537be364831f1e312dbe36285a518661acc31391e90d85440635b86c9024a33e43634c8b8d6e1b2409291c90d7d46c674d91b09d9b245c76651218d6e1b24092868d0d8a472435f504b80be40b2651d0f317bd3b6635a88431f72319a68dc6b30c4e346a8a0c6c5062634e47c04e298d920c4c1c28e289faf0bb47eb50838432420a7e2c2151f8934360c0803d1a1937b635d820b032237b28c3c9010d72245c68391869fab2a3c7ea86c69d3b317475288d123363a8c6848e5f12023a6c74e91411db132661ba8fd09aab0dbc7e84d57963a2c7c5908d569e6b33641828f34a2c3425404e8cbc9bf3427c8d74f578d862f047ab4f8b8d961a347c54d138276388a78ec5891e3945be1b5821b22dd40b6081902c9f173bb46f94e539ca60e240928cf09a17342c5b18e06a02b40543614bdba046381a63acc751af53346359821523a538661da8e189827338476050598cc64162729ce530712442a87cc25d05160a225cccb991955394e35e8e530d6615e436285a521f21b0c60986c50d7a19942d28e530d66189c1fd8e110af2346c87c845519a22f6c7c5831d0d8d3e2e1c48f8a97b71b2c3468bdb1d3218e47958f0d1a2632f46fc8673090612045ec916098271ad40228c131aaa0c743634d55871204946774c138d961a342eb83050d8e424460986b91aaa137c64c4f1f80de3c7a6b0cd29053243827e6c1251df205ea907d0c517bd394e72986cb24021b1c9078045060a024488d8c031f9a3c62907c6c51ca61b2c361868d21f2480484886b9208a1b1c513920f1d320c7c1908df71ac221046298ea50d6a250436286cb0d1a43e490090910d721b1c35e8ac71b6a292c33285a513922a046518da7210233649078e99064242348258df71e4a3d541668a1505da3a348bc8c830bee436c87383f913be2a9c70891211749367e79282cc9ca70e24363831d1ca61ae46008d9f032e0edc0898c8b1e9a024488d8e1f220243fc175836516de4382645c6c7063a394c35c86c3032e322c3628def19463c3c35e90f90d6a32345b086750cf218e48618efd19fe326c8809126991b1ae40cb86c7063a0e24646910119dd394e6f786c71e1e0c7435e86c521f2394c5b086790c7233fc79691011d5a3d3435a4e538d8e0c741c48e53032e32348808cee9ca71b1c18e83891ca63d348808cee9ca7328c363831d1ca61b0c36286bd0cca169435a84370b0e395c5df8cff2006440404b8cd51b4e31441668c8919b236f45e18b9522ca320c2928dbe977f06948014e578d6a161c36184371bde1b1c18e86c50d7a19942d2838905561d8c2ea8cd51b4e322466c8e5720462efc895852520ba31448618bc316ca31e42008e6b1b0e30e476a863e977f1ad42c3843717822efa6f7cca30d8e0c7472986c30d8a1af433285a521f20e246f7868d194e480481a8105098630d435c8c01192a367c0cb83b71d2209746c08f2521fe38c41cf821b1f3a366c7808b3e9bdf328c363831d1ca61af41c48def0d8e0c7436286650b4a0e246278c011cf2367c0cb8d2b206a0e7c7948c8d020a44041548efb1e0e3c947de90ff207631141088fe49bdf1ae46f78f4d220233ba6f7c6b50b0e1b0c21b8ca30d8e0c7472986c50d7a19942d28def232633fc8019101012e369c1668c5119b236f4695904b22ca320c25d8dbe9e0344047de519399461b1c18e8e53034a400a6f7c6c319461b1c18e8e53055633546d38c8919b237bc8c980431e0137be35a86c50cca31446f786c3086e1b142d28d53217d479e8cb91e7227a302c8719122a1f31b1c7d886c721f2481c365905321561d6c362868d24123a6470086c316be0e2435086b90226453c74c86b30af20e2422a910b17b5453e35a8045060a08bc6f8817b02aa388a904cf190d8d3f3617386bd05da3a6418986c50d1a19942d28e8d22f240d48258bdd17ca3f349044d339a1e232287cc6c7240e1b2c82990ab21f23a643ad83130d8a1a347008b5f0642))) (q (ReplayFast.packedGroup 6 0x33766128c5d10560b9c629884122361afa627c37518ba20ac6298841189e483a5eac0dd17a934b627a8c969baf375c6964b638d7e4304182804516c63372794c12d19d539e67898e22989f3c4c7794f018d6e231c6e790349b3746e48cf4efd9fae0b325e2c68d22721b12709c6c51c262f1477e8e0e9f3b45747504e319d32425c1c88ce2982b30543644ce9971a2e2467481830d6d3f767ee8c049d231b1c12e83491c6532561718d9e9d6f3adc4ef89ea986b31747514eada12e3ab259dc6b702262cea821d01d1d7627ac6709042a1cb43948bf50b9a1724682826c169209940d6468919a987342ac8a54de38d8233ec8598de29b0f04b40528cf521aa1ae2735c21d044e1b5263cc4eb1c4936fe0988e24a2cb1aec2c48d00972b2ddc7414bc3924624e2644c64f0caa1b5a60ec6b50b263072628c8db11ba142c28786d69c4f3a647134ebda1ce3af266ac9011a0e3a7a5dfcbbf0d913a7646486b7116a3a72640cd511901399e6ad913b1ccd2efe1c4910a9b331b1c6cc81f71e5a1afa72bc03d030205ea640c5771901436635f825f21b13ab660781d3198d3cb6364838319dd3d265f28f49085e1502893c6b90b0e10dc5e04f779b6a3dda64dca39058228ea81fd025181e13d481f4efd8b422f926ccc6c921461b1a67cc6b5093218cc6f44e778b12402a79ecf3d0d693a767c78e9ca273040c89c4c8188423202809c1870da93cc62f18f30a0ef3eac83b4c938d6e060464950af8d7214a4663514781f6451a82bc6b519b2415c8574fed8d923fb48094d159d32345284ec2f7213931be5928b270d7e31bc12e838321b93df60988fa69d0f1b2409d91c89baf3c8c8a14cb18bae40ac3604b4f969e1afa6cbc6b71b2e1bc46584ebd9f263af48134e7d833e39f282fc52920bd471e6888bef180947d609291f4994b2e3c2c28ca496571b1c59586c3238e42546eb8be708c21ad422d86b3041e3a1c35c856120564792595c6c51aaa1afa743ce871b59375e8e386cb0d8638f435b855b0aaa15846eb86b9165647948558cb3098e325c35a914b0d7d2cae36386c51aaa1afa6ebcdd70d7d38a671486ca9baf3d848e386cb0d8e1b0c2ad85610d66375c22f8d550d8a3f0477682a3053e37fc5db8b2a9baf1acc10786b5218a1b1c1c19095025a375c7be831f1ea1471e8e38f610d7d471e8e386b296573dec5958bde9f171b2c2eb8f8a9c533bb43478dfe9c7b04b43638e3d06de38a263ec2e318f92d065a091409c7b38f43628e770d72158467c91e50d8533e63638f5d0d7d38f671e86c7025a33e271ece3d0d821b2c2eb86c29c7b38f46cc86b31ec21afa6ccd095054a3d5271ece3d1b3238f41508fc09b331acc22a8d990d6938f63628e770d7215848f286c29cef42548784c85865232126d9c6bd06ea00cc6d94de39caa3ecc6048e4296b31ad45c7822316b2378a8ecd06323b229026d4cc0f022636a25a4cb491ced383631386970cc215ec7064e3f8d920c846774c7d8d6631f471f8be29fbf1adc1c28fde9f0b08547c24fe58322082c7f25097a12e1b1a85ad0b51e4638f2814c6c117062e2464185d71ca92ebe6838f830d712ee65dc8baf2051306660c88db1f32407c45a871f11b92d8635c86c30d961a841df4ca38d8242cc17d4c3d8d821b0c2ed82ac9e3f2c6478f51b1a3623a728f7c6c10c4e47ba626cc4d1879480e9018ca29d2f313474b51bba3761aea8f3d1e70d7d396e72d86baa007400c3644c8f991e1aca734c36f1cd13f9e7f386c8a10715dc8414bc9870a2f22689cd130d913c7622a8f1c9c8339043594b6596ca1ad2657ccaf0d75477e8ef86baa217442c36451d3a3a61aca72cce590d8143de87b86c0a2d745ac3604c6d98da1b226d0cda10cd1406619281ab203137fe3658dff0ece37ca671cce30d952f6e66c8bdaa05340a435a50598afe4162710c54b1c41379e2ec8de69de317647784c05980a28e2612cc252175381e5908b1d204d2ca65938b23204d3bce0198ef2991f125c6474b2b9ab61a3c89d902e9c6f38dc59581629c1338245948e069ea31b24677871b1c2933f63648df30d8e3a6467e4cf79d3233da787cea50d922f4c78788d1118e0e248854fdd97e6344287ac68b21e934ee36283af0d8a092c69d4e338d8e38cc38b8e2e9727100435f91190d6942761b9909c977b2ef45c950cb82060ebc8659136980b28ec82d8c0496ab0c0c16a4d598d6a10042308d5896572cac5aa50c1a1821afa8c3cf7d1bad324e01e8c92a1830e248604c2d8d6a0c140228c2ca35705340a58e429aab0c4c6aa4e2d8e3238b288cc2e3223147968f286ca97af1b14261868f17ad479684887691ffd3ae677686ca9cbf147c646c68f1c013f565638fd49a4b356c1d18dfe9e6b3cd43614f0fa336373c85d4b6f825a13ac35d5013a026389a5a8cb511ce142b610583a3033e42b25a9c19f07462d4a8e3c09d238d44ce6da8a169d2f30f48bf4b318d7208bc80a5117849a09d265ccbd1197135ee0f18e1e9b1308646c480611e262caa6d5c29321c139ee73d8be29c7f019471f4fcd82123f32686c6b7024a0e246864da58d6608540178da4a32b16042c58d949fcf0e147f34d3b8d8a040c69d501797be405c83e4bd39d4a1adc46488d117a546e6484900d124a3e1a859c629216530f662e8ea511a2466c4858c3d2372) (q (ReplayFast.packedGroup 6 0x432c5df86bea1973c04865890f1856467c806910d0d4210dc5e880331fd2032c420915d10b23e848f150bba1761ad27d0c47f1f4140ce58c86bea1772c6435f4e4b8d9200cc61286bb0a3e085472590bb18a64784421884116de40cc0dc8ff69c971b241ba88b5203e3e6461286bb0a3e250472589cb219630ac8cf8c87221a2f548d09067105a15dc8ef8e2d1fda1b1a833c215116a31748338091217146865ea821523421aec1ba851f0aee477c7168fed0d8d46868d082e71c82032c16751a1842a20b462e88b523423a8c46391f50372474a5eac6bb0b0a085401988b50d6a210c7dc8c53225a20b4173809117aa37ec35386a51d9a0b348338cd90d8642ac46386a11d46342446d88dd233237042858cc11ad537ee35d8577042a147c72e8dfb08d6116c22c846716de139c89c86c50d1e40448eb8e290d8535ae2178e049b373ac46cd4f29841e3ca28e0d19f185530967f886c69b37366c6154c87921e40327fbc2e70122030c0658ecca1e700ac09c90f29e1f314c752510d921e242c8984e4b8d7e392c35f910d203e3e647548f0f0d7e443480f8f991fee443435f8c87184a407c7cc90cb1d6a243c6f691c1208a1b228e0d10d203e3e6468391c12196243c75a8939118e35ac35f910d18b21b2c17391311246245c2c2851f1b32353c16782cd0d6a210466c86c32156314c3508437184a3a8c7028bd11216342476988dd1f123dd45dc84f11e913fde35b8ff7184a314c58c88409fef432c4878eb51bda41143644f0f920224347588eb5237230946298b191081392e4a08c5b1c96432c7878c5316322102725cc19177e231a608c6b9122e341c5e14c8798a62c6442051c1984a314c42090d50d9131661738d99203e3e6462c91c110820b346438c53054e06bc61290cb121e3ad48068ded024e30440e78e4b0d9137b635c89151b6e2f0a6b5d10d203e3e644a18c5b219635ac6128c531bda2102886c8b50d7e31648868ea51f323aa47fb8f870d7e1b241c483751a253e1e780890f1d623ad48068f872372245448090191b32083c01982e71fc61a4c1738d990d86348465f8b6920053f8e3608fe300d2030c58c86b50936415c86850199b321b2c643812701fa406436350cb9d52243c7584f87921e248c7c34ff7a21a3a947cc8ea9116a250c62d8d6b1d62243c7808191041e3fda886c6bf18a62c644204c5998b2316c4a0809b1f7e0b9c167827d2219313e1678f85983e1b0a62ccc591f0a3aa4758890f162a2c447ad8f012176313c3644c599d4a316409886c89f0b30647ad88c69ad7245435c8ea91d5e3ac46db890112193a4636383131d2147de10791d29d373a6c8fb4eef90b212ac42b4d3f854634fa6c9c6b31b263bbc7314e7986ea39e279bc4eb1e6d393666c8ecd85ce0b3a8fbd1f71d992da61c982cc9767427c8e3502f80d240ba5d4cba9176639b271bce3716d239326ebce530d81337635d8f1723bd38b60968b6f18bd470e35a90c323852cee35b838d02262cec11780451c59359e34c8d66a2873c8c2d291429cb31b241c2910aa0071b2c2eb86a119c5371e1b781251b8d43f646d88dd1c0e45dc2868f3b9f1e1ada621d0ab0d953b7658b8b1118e230c28abd15713be3b7259dc6b7008a0e3459d511f8d72164c2638c9698971b2c2f191e49a5b1aec6878e530d6d33d6359805f19a13a162978e8497ff0eb410b82e117fd3d4e0928f52997f1b2474c8cbf1ea1392e1948e4a9a8708546a14f399b9a3cda7d4c0691a81452e84a8d991835315e2a481e70d7130a67168c289f5b277c35f8eb71d7645cc80e4c8b86fa322a5e9c2951b553bee77d88b509da23748cd85790d763ff45e98efb116a15e47d68f011d4a317441586bb014a315c35f83051df622d42bc86bb014a300c8a5819f0d9642ac6a78fa918ba20ac2378fd316323dec35e8b5f22b63ce43624c579d1e1b225e9c84118a63a945e98f011afe04844158c5708da11a404e86cb0d7604846f586b90b2633d43618d2d1e793eb635d81211f593bee35f901f184a31744158efb0d96312c88f82a70552310c62786c898873bec365911f05421b0436182a9054e0aac80f8c2518ba20ac6258c4308e211bc62988410d7a3cec36490fd218a34d479b90030d8a231c2d288d11cb23b4c8cd511f984a314c4208c5d1e9a20aa625c5791e0239f673e86ba9df73bec36185d70d8242ac6128c5d1056314c42091190d7d3bee6128c53108231744158091203e3bec3648c4b1886447c46388d1233633747c48f751c0e314c4208c5d105611c423786c31bae15dc2c4847108de08646b58f8500d2432c1d7912b2106394435c4d6b86de1b046418d6b06261b1a6ebc6c51bae1afc04883051805337635d8e8f19ba1afa89accd9059d394671091fd8d4247f26ebc6c122b61a346eb511f98a6210462e882b08e211bc10c812520ce1af488f915b05c6446c35f511f8d8a0dbc081911f19e1419e092803306ea442c0b6815e97433a645d04c4b8af23ebc7804c75a12e1a8463a4b1985ce446a66ecfd31ef53bee3648b1b162a3094629884118ba20ac0488dad1df6310c66e86bd162a2c646128c5d105611c4237901f0d82456c3628dcd06de35ac35f86c31e761824769919b1896419a6b5c6c11ad6394479191349df730946298841203e15e47808faf0d91436635f830521b1) (ReplayFast.packedGroup 6 0x456e8ad86c097a72f4c6d54d6b9ad61b225becb7d0d753c7e5888f1ea2ab455435a4deb9bd61aea865d0cb0d713f1e7e386c69fdf3fbc364512d98c244b25ffc37317fd40ee81d86be98c331746304fdf9fbe1b226bfcd7f2335424e6708ec29e930de47a450699706465a909cebf14353f7e7ef86c32426210478790691d32424c34c8db518ea2a0435f8389024a3d6c72988b52286314c6428c151e7e3bd4834831d0d8d3bd65639003154e420c7118a4b13920dcc3638a8f063e0c846538c011dea43fc6d68941144e28546b390db13be410c81b90111ada05fc109821f1c35321635f8bbf0d7931d618986c69a4715c469150938d8241a43638321194e1afc7ad8daca0d32ee435f4e5d8d4e163c72e52139fbe1b0c117921320d2424c365851f0d8e044c5d08f1921de423c63a8b371e9a1afa849d0691fbe08bc0489093064e0ca46428d3500e63a2435f8305008a3a2c837509397721afa63bc073166e31da909c6c70d8241a4909832118e23d3435f5213824a3cb435f4fa397d233726b3c609084a45ac6b385db1df930be84a8c1e9fbf1ae436186c70d7e3f7c3608699185e1b1c35f812519fd30be5d090029fbf0e1428a86c31fbe0c740928f2c9fbf1b2c350868f024a33bc6538e992056380288bc28b222d35265c18fdc9e971acc7f98f4b1a912f6e0218bda9e073c0c7ef50119ada039c81b5061a0c240446178fa2a42320b476c4c818d8a199427084e3179d2e26359845517123202715c2991c5547d68fa91ca98fb2c945918b1d0d66024463e4b85a0c2404436b514f923e31848a7918c98af24b462b892a964f2c9c5928f9e97072e0c5c290da971b2e2c5c690da9edf2c7458f8f9e972f3bb48014dc78d920e141898dc69b0b272475f8d8523952e765ce8b971c213e8e54d8a9d20c23fcc32b8fa2a18f431c35a514f965246ba785c385024a05ea7ddcfbb1e15482636481252391386e0f48e1aa0a7409460784f51c71481e8de8d129fef23447fb4c8197163202605c51f0d95406648b90190d71410e61591c1233e410a841d0830d9144f61118d539b32080a7e6cfcd17c5464e8c691649e972a6c54e90610cae3d2a622d1972395339e36085d719cd30b661686bea07747b47ed4f0793a62da2809ca3914763f7416382c1202540668c690189ca346348de50838712442a614c113071a30a25b4d1e123a532fe364908f1fcd37ee4e9907f23c237ea690c9431b32250280ac6b91a5240526b8cd71083a17dc2f94fe397be3c4c7e252058d7208bc90250d7918e1adc6cd8c6721ad45566cd88c70d6e2104359882b1ffa319c7404e618d72245c6838e60a0c7418c5424fdba3b63f6c8aa50519a0e414280cc91f1a27341c87d4f87920246827a4c24f04e93b2e8d18ebe9d231b1c1c18e909d8f27544ef8f6d13ce286c8e58a331d8e3b2c5218a451b6a28a45164c7f98fe1ae279cc6c9162e2c4c0948f3899cf339c3604e1d971e161470e4ded9bda24048dc4bb98d920e247a8503393a640ca8efc6bb0a3e477a640cc810d6531664ea8d849e4f1aec28f8f26a18f161c86351f7a3ee1aca8ebcea123163fd48cc50f9871a011418290f896df04fc5b786b6a2b7189c8ad4d019a021aea740d18d11ba236c35a88411d02435a782c12506ea3c12808ca9b0cae2a726b5c3831c29436e86d86bd1b721afa7cfcf9f0d7d3ffe36585e11ffd37068fa91509a13025c6d64f0198ba3c0445a4d9b918e366a6fdca431462474e8aa91f593be279a672c6b5060a3392751c12d0412080a5adc38916b542e674d916c9fdb050c7de4e2d8d6a028c68150d7a31a3f246304e9589ce3a52835c25d06760ce48354b7d96fa2dfc2988e5aa2a71acc1718d2698bb31748cd915321ae30d2715cef91c562f8a833cd8120c530a661486b6969f462c8df4c2d8d6a0c1435a86bf0d6e30b45a751a1a37a43ec8bf8bd59a0e3932831d063238e28fa643c6b510823ff46334ff79f1e466a7dacfb50d653e867c7918a9bd704846f54fc7863e097c7e34d018af234028aecd99040536ae6d5829b1a5135868cf8fac9b5736ac6b0510d9b923e6a615d1b12019432e11081e900e23872726c915231533ce36a90e119e5459635c89171a0e247c8974c5398a6466c8a990d723b9366e78788d122a63c0445a91dca227444c3604f3b98c2463445a8dcf1e75444e2d2869922263cca755ceab1b35470663291b11d6240348e04d7f9e1e35fa8aaca0122a9472e50091caa2a328048a84eb793fe472a84dd09b1d6d478684d89eca03b407475b5033a03a27b2635c93718d545fe49b917e983330644864e4b9832243a754cc191d513e667cc890ca3633e644874c659f323aa2896d12d18c93a868968ea098c344b44854c5d98ba3182752cc5d1d49314e6298c609cf339e43644f399e721b22826c16b2099444688886ba9e3f2c7478f4c4d989a46c26b3cd670d81371e6e386c89917322c3644f539ea61b226dfcdbf0d91399e3468e66a0af0c1482b509d843642725acc22b16b1397e72f86ca9a7f028469f4ddda04a2e3c0678ddc9d0b177c7424bc997921b2285dc49b20e5309661286b71cb21b1a7a1c5e31e85309661290bb0d76392c26f851f23be40cc35a50bba176309435d82e7105a147c72584df23c23a947cc8575128216248b291611c9a3b3416686c32156))))) (q (q (q (ReplayFast.packedGroup 6 0x161c21b91c9154e36a4540906924723602765c9df13ce1adc35f8e53142e292c35c8ecb1a1a286c5538dc7150247e26c0ca9b153a3e448ce8d8117e249228cdc455128215e480c8f870b0e1a3c2618f43190232f28fccc6920fe289c516923f20da1b0c91191f9233543c661386b721e21afc9138dd6a1e31afc35b86b324761b2c6138d991ca61b0460190f119b21b0c35a84550d7a19941fd86b90a52161c350843720ae431c5e38cab1aa242ac77e8bd89c33083470c4ebd8ed237d2840c29f21012e365168a81226636ac8b68d4920c9418e5169062964f3c1c8ed8f87164e2e3475e5063a47e31a4836907f224a3b4483190429b771b043468dbaa36728b454091331b5646cc83250a3a1463c6291bc6bd0d82189c2eb868d0b4a33ec79f9237190536ae6348a2d1b55309e35f86c70d761b240968c2721463cb2909c9c922fe274c91f906d2416344462b8f912246484c8d0520b93be479c50d91d1241241fc8bb920b23363dbc70d52519b6a285450d91d1144e41fc5168c3f1fa932de35c85e1196e32ca90fcea518ba46c46309131233e3c1c8ed921f1d2d493e48b882b10823184757524d98c2247a925d115142e274c7839244a493436c8e3919714363d8c516907f187e466a6d5d07f1b55476636386c9025a3cb259eca9b233a0ccc59e513395021b1450e8c69145a41fc6d5906522664762923c2cb180642ac799524593ce41a2797c6b30aee3cbc88052438d6e20ac75288c91796321c35986b51ffa210479d891f169243ea737c5851cdd3ed635984551f6949064158f010d66435c8c6885910ae3fd425691989d5f247c87251a79cd6469c36a4dd19ba22a028eccee523b131a66348eaea47f289c762523da04a3cf291dc6c71eba1afa884c20922112d264a08d2121e144266cc9108a47348e435b4b399ca622d25a1c4ff097e137c68c4e2183023be4710806716862ce45a45239830200f471c5237970e2e747b9507b8d661ad47fe8841105624246bf91549d3b22d46308901240e3a72781ce991ea12f6635e85a117b23842918cc871f413b2e48091971d962c9c5c69230a027071c0e490a0a3fb47f435c4c9b947228ec64d9013058e3c0a70cd0e11c3241ea91ac13b16de32ba919cd7d0d7134ce4158ea50d6631745e58d33116948c675e8e60a3931b248e48e8716de1aec2c38cae9a933dbc6a44e8b97ce32ca834d22320d23a2a8d9c9c90d7a277c35f8a391476416c16186132365479e4ef917f1f2a479a917c6c9071204ec6784bd5920246f45ea522d860a300a738ce710d91413e5258db91d6e3b0c8368ecf209d48ae7cc8eb096831b140818b409e930a3c7a44e718706389271ace350e6e39c25a7d03b169e476a827cd5d17fa289c8275229a01e33c2913c0a5060a300a912c9d523c2370491191a31d7d333e2168ccea44747d47bb51ad860a374c6014d8984320dbc081912b0a5244dc85086b91b1234a27bbcec5190a46847bb8f62a13f0bfc1674f9f920220ac359916d1f3e2e345f9909f2359488636486bf0d8e1b1418983831ea13f6618983831ea135f6296911e9f3f24048b68b271ede3e7c8718d7ca173476c7ed8b271ede438c87d4c6b905631ac35951d7918e1adc41588b5186a475a8f8c82b23e21aca7a4c0311e9147c635a884123e135f67fa8d7c990f20ac64386b2a3e724047808909118e1adc45a8c3523e546ce81391b3217147ee8fd8dc11b723f625a7c901164e3dbc5c690e31d922d3a8ebd18b1f92475a8f5cd07120243ec8df894123d6475a90fcb27171a3b22635c6b510823ff47ce4bd5a25e2f546354e0d8d4a38325cbc68d172d3f566da90651fa948767808909123e43ec6c38940a43730d44218d0f116947e682d919c975f2ebc8fc5219828238fa651c6bb028602ac6694d839b06328a8f7cc8323dd485e5478c84a3f3231c8fc86b6a3af20ac35991d723153e0e8979001225e31ac7c19199231547c67fe8d7ca37714a48f285e1189646ea5c5c6b91a0e245c480882b0d66398489191d79eea3a848eb8b8b1ae947e68fc91f12245482e48090fd1fe6462c5d7cbaf2245466e832919a97672ecc832519b9b5646a45408dd1233536ae5428f6b23aa418c6d55207a3e641bc9038fc9225947565478ed098eb1b1c5478d6d18e9374666286c6984f1aec1048c26a0df344c8f94e8b9d8a285c8d08c8514363d8c8cb8f6f1fb946865138ec5145a3abc64251f3922a247c35c90fb23e64682780cea51e013a2636586a121dd4036725900c9a132a445fe8aa11a1134d612f8e2ea08735748214e1ba2da3b925fdc64d17f539f67ef8e7ca0230a341788274a0c72a3c3638a9f15422a6c54e8f9115220d548314ce58d6a024467250439a122ff2904cec323a232125e5cf8f2069404e8098bef179535fe7c78d7ea3373b448cd4dab9aba36aa7efcfdf0d8a482435f504fa09e3712820ca8520812f2e51c8a3b180a0b1c1608bca9deb3b047b18c85a0da41fc63acecf224a466e6ae8a9f1b57318c684cc0d1b89337e51f8cde9ed73dac54a5041a0822a52757ca3314893b165188ec498cb31947574eb198ca3ac2754cea91d6135765638d5c99db2b1c6764dc5958e3712774cee90d7d359e6b386c09f773eec362506ba0d61ae258bcb171a1131de63b86b89cbb397435d4d239a461aea614cc290d6d) (q (ReplayFast.packedGroup 6 0x247c35c8d07242e43544a090fb13a63a94615916523c246c47588eb5203a370451386c3184e48ec8d686b29f573eac6df8bdea35b0e0c52591ad142a1b0454786cb0d1a1af42d285d71a5636d44e486b91e0e3b147b18aa71ea20c4c7188a81190a2a6c81b83371af546b618283832359485e35f89c922b2245c4158bd7116a31744808909123e1ae4359902123d6274c7528c2b22ca47848d88eb11d6a40746e08c270d6a11543618589201621045138a4b24761b2c35e8383154e3d441898a81242e285450b868d0b4a175c6958ff3151e488c8e68b8b19aa2d244635217984e0e0c5eb923b0d963d441898a81154e27248ac8917105622d462e89011212247c35c86b3204247ac4e98ea5185645948f091b11d623ad480e8dc10d6a115436185892016289c52586bd1e0e3b1490b9159122e20ac5eb88b518ba2404484891f0d721acc81091eb13923a9461591651e0e309c4e986b50b1211544209065143647345c58d211692300c4638f3519a94196525838317ae48ec7a88313150227248ac8917105622d462e89011212247c35c86b3204247ac4e98ea5185645948f091b11d623ad480e8dc1144e3b148368aa70d8628b46d59065147228ec82d8613206e2a3c8d052178d822c9c6da8f911ec6485a66acbff0d661ad47fe88b51056408442089170d722e2c66a89411a42236c46e91cf233208247518c03031e019c6a0822719ad45663618c2724761b2c359915908b2116c6168b970d823d8435f4c2d8d66309c8ac84550d6a426435b81250d7208bc61651598d7e1adc09286c3184e48ec36586bd0d660e2460a8ba122b244245bc86c6a2131b1c4e4882b17ae22d446486b71f1e1acc35a8ffd184e44242bb8901108231344e98ea518ba46c461a918d22622f548f08eb11d6a40746e0857b0ae648ec3658ba1144e1b0c5258fb1150230142948587086e33e460d86cb0d861a842948a81139224044208c4d13a63a9462e91b1186a46348988bd523c23ac475a901d1b82289c2a6854f1ac625045538a171ee23c1c75f923f143641b48d94c1b954e306c35a85870d961a84294857704321adc5d08389024a15446cc8fe11a4a415a60dc94118363dc43538ebf170a2a3c91151598d82189c34685a50bae42a48018dbb19c61ae42fa85f70d8e3ec459d8f3f0d6a45646a88b9d1bc1415e6018bc7198e47f466c9057183e414c8638d5117ea3882602ca81139220ac46486b71f1e1acc35a8ffd184e15dc4808841189a274c7528c5d236230d48c6913117aa47847588eb5203a370410c8a270d8648ec35c89171a1a351c5a48d0719aa30148f88ebf1b0a3b048368aa7226544263638b7917ae1adc7d88a8122120e244e4882b1d4a22d462e91b11d623e3c4648c35231a44c475a8125144e1b0c5258c2724761b2c35e86b30d6a21047fe8c930d6a1adc7d886cb174204941c48c150d8636646018cd91fc21ae429486a120be10dc2c39057218e2f1c35386a519f241247368f35092e354433791671c25324e4a08cbd233e3a5c5c78587203a274c8f08c931af21ae448b8dc1180a044c76d8ec11b0a3d8c5538bb9167a2a3c6424fe18d6e0e24092913d1fc205447f751098d6e0e248848305235a1b1a884cbd70d6e48ec61386c3221204941c48a4b1ffe1b1c35b86b524761b2c61385291ea61b0c2c384370d4236a491c923b0d96309c35a86b7150220ac45a88411f1e250446486b31ffa3a5c7528c5d236230d48c69131233e27244e991e11d623ad480e8dc10d7a345c8808a171e0e48fc55389df13ce2a3c6c04fff916a3ffa6c0ca17144e1b0c6c090689fff1b1c41588410d6e3e3c4a088c90d661ad47fe89170d723b6c7d88a8f13be20ac42086b30d6a3ff474b8ea518ba46c461a918d2262467c4e489d323c23ac475a901d1b82361491f8a8120da3afc51386c3184e48ec35e8fff22da3e7c5c18b891fe62d627ffca270d862a9c8994b59954e4892884c6cb17423664913855f0ab2154c60186b519b2442475186b9192e2d647ff8c4b17792f5e35f86c317ae309c87884df0d661af42bc8b430cca0fec91d86cb060a43642c285291bb6300c65686c1164e346c2d28b971892116c73f50d98d86309c87884df0d661af42bc8b430cca0fec91d86cb21b21b0459386271c1a394c68d868d0b4a175c2818c49173a38446dd8d191cfe173c25d845b232a3bb45d38e7519c630dc34e8ed50cd6368286ccbd70d8e2de6182838323592f5e87886b324761b2c35a8d0f184e162422a86bd0af22d0c3618d9920162c9c35f8c0317ae336460f8b790d4210046598caa97af1ae435986bd24761b2c613857921e22d0c36186b508aa16248058b271a1e36643328c0306060bfc79a812d17ca1b1c6458ccd1e5a3fbc74c815b06e605645eb90d8964f1b042eb868d23dd46b66018f510142028c84750d9a1c24282878c6c721e21adc61386bf21b2394c3608385235a04dc71f50f1951e1adc7c7882b1d4a23245e591b11d622724878894118b61acc35a8ffd190e210479d9131233e407461386bf1ca6285c67089df222a115451386c30af2292c91d86cb0d7a2c9c28f868f09862e245f48e5d154e371c6408a812336348c4e98f071e964912593c6b71f1e049435f8e53142e277c88a8385144e1b0c4a08a4b0d963e1c59389d3247e279c76585290d42) (ReplayFast.packedGroup 6 0x467c80e89df222a24247c78c871f0e47ec8de8bb31b0a1ad42c386b308aa3ff4420838d0d96292c910923b024a3ec45d08c1515022a9c7bb923717723fbc50b8f07247e41b48d286b7024a1a8421b912b0b0e36a422a838d195e05540ac815b09c2138c6cb8e39202632cc0218c3b211e2ccc60151a5916a46945c64d859b0a1afa6f7c6c9024a3c646f792031fdd36166c2923b0d72064c0ca86c719421b243638b791b0932863648383060a3d4418f908f228a374c7898041187a0b3c7f78ca1055e2dc45b68d829ae31b2c31385d70d1a16947c58ebd08b235c26c2c6c9154e36144158ea5120248ac4e48bc71282316c7cc8c11233e40743658a4b1766488435e86b30d6a21047fe84551a1e162480588b520423a745c589d3239a47846e091f51f561b0450a8b271b6a286c7c886c7151e48246848a809f572f1c4a0882b1d4a24047cc8c11233e1acc35a8ffd1b0a1b2c6878841116a408474e89c913a647845c591cd23ea48ac62d901d1b8244b448b8ea1176648ec35c8193032a1b2491086c707063eac5408a8f247e1b2c35a858908aa402c553894114961af45139213142e189c6da85d70d1a16947b191e91fe63212909caa71496484a6c2c6bf0d6e1ae46c28045045e30a43634d858d7e1b243638aa70d7227245e389411a0e245c48086b710563a944648bcb1212247c87d89d31f3230448cf91e110821acc35a8ffd190e3e848918d85239a48ac62d901d1b821b2c52592211afa285c6968a8f116a34345e491b7150228748fc4d7d93922f1c4a086b91a0e245c48086b710563a944648bcb1212247c87d89d31f3230448cf91e1190e3e848918d85239a286c634922b18b640746e0923f149641fc61f8aa724423d4c5c64bc79766488491d86b30d7e331e0c886b903de06740f9872503ea067c8958cc721621b0461c8f76998f1b2c35c86a10d7a1ad422a8587086e331c5e386c91afa1b249178f2b207e0e2474c8c1f182a300c91b4d7d8d6e35f480586c7164e3cb48478e8b214530e63638dfd9d323cb275ec6cb1d7a37f25d9c6bf24761aec0cf86cb03221ae4350922122561b245d98c39244e1b0434686c71c020e0c74c8f5097671aec3648bb32476064435c819f0d96067435986b50b2635f43638f690bae178465986c11ade2f9c2008c1f211e300c0f88f2c9ed31ad491d86bb032244ac0cf86cb0d722ecc2c98f690d42488435e86b31d0a27243598bb324761aec0c886b913be250c4158ea512023e6435e912b2442067c0cd819d0d6a1b2c2c98f69192e1b24363838323ce1ad42c986c90d961a8427a8f2b02763e9474c8c150c6a426470051e79e0246e48cf91151ffa210448a8f9d21ae247c8bf89d323ce47d49158c5b203a47ec4638c870d4241dc50b868d1c023a647a85077a47e272435c91e70d921ad436383830d9635f45538a4b143641dc6348d6f20fe2fb461f922917193a163608b270d1a3a148058e0108a63bb283bc6b5151e1ae421b859314961b2c3508915201630ec9098c0320ee2a0284cc68d0d821ad421b859309ea13dc2798fa519b2300c84c8de51ee643d42e58bfa97671afc35b923b0d76067c36581910d721a84910912b1e563a645d986c724761aec0ce819f0d961adc0c886b30d923ebc392912b1c452ece36085d70d1a38025c6ca8123ce286c5138b8d1b5628b462b8bb2a147300c77f8c3a9c471b2409d83891c463cac35a86b92146423c6018eff20fa336464b8fa502a6414a91dd23b0d912d8e762924b190a36d47b1523ba476488263cc38318f134261c183131ea13dae5428f6b23aa35745478d08a47748ec3634f5f8d7e22d461a8c55118e3fd47af8389008a2d8c1178fcca47748ec61386c3242e456491186be9bcf1b2c6f38b96a40734fc089822f211e480c01f81531e15488e365838316f23d443608e992445456690b86b322b21b0c35f8383184e1ad422a923b0d961a8429485850d7a2f5c74a91131ea23a6472f85e119663e8c2008d99183e300a5ebc6b3242e456436186bf24762f5c7ec8a81139220ac75288b518ba46c48108e8122620e0c61385850d6a115480589df1ffa21045138f511d3238247bb8a8f142e2a9c45a8901225a3a9462e91b11d623ad436585290b0a292c7c18a170d822a9c45a8901225a3a9462e91b11d623ad45258d071ae644bc4a0901d1d3a33849254f83922a2f1c7c18d11203a44546708b4f1de92e364ef8a270d86448c8f38a1b17193dde36592238d1a400a704c6bf15363fcc8bb83351e6a38226b9c3831ea23664096820918063a8c7f78c1f03a2404c8128d7302ae38ec84752178d8e1acc36192170d7a444c9118b790d7d3ade51386c31d6e3dda911c6bf151e1acc35e923b0d96309c5eb86c322b2485c35a84550b120e0c7a88e990626277c347851f1bfe1a943538a811712402c7f9882b116a31748108e812226272475291b11d6230ac75a8a4b22ca407488a922317fe1ae468383831ea20c4c74c89171056317435990211d02247c35a8ffd249e46fc4a08d21169204b47518c03118e3054645821d044e0bfc8bd8fbb21c21b548cc83b507523272911d1fb139244543598c2708aa1b0c91d8aa70d7a289c36589d32496488c4f386270bae109c8439197191e406c6ca4c9d858a327290bc6c70d7e272448b882b17ae22d462e89011212))) (q (ReplayFast.packedGroup 6 0x30446c88f01121245949158eb3118e1b2c36386b91e0a22d461a8917123e47ac84d8e2524422a3c63c8aa71fe22a044a08b8b13aa47846e08b851fba45dc8d1904e970b2efc8dd923b10563a944808f9918223644780890922ca231c36586c70d863e9c35c8f05116a30d448b891f23d638947f88941171627548f0922b1d66426c6e08c7915022a9c3598ffd1a0e36e49108a8f1c0e3a9c8cb89df23ea3b7c5138a1d17093c163598e251fe2343a6c8c6c71b8e389491d86cb0d863e9c9108bbf2376364478286b30d8e420435c8125219e3b5c35a84550b12402c8bb8fdd10563a944808f9918222d248cf8d07122e22d462e8909123e43ec4209021171627548f08eab213637045478a4b1502468c51391f51d823d8c836907f1d9e449454f8ced17fa37145538c0c9daf34fc76b4d918d721b1c08983831c4a420435984df1b2243e436386b30d72137c6c88e250b123c7468792352256366478886b9022630048408dab213e386480b836706422d6a80bd01718e543e635a8305008a43e46f8817b0d6a433c6e9904c9b2308bc6c886b4a37748847d386c30d96389435991e5237636646184bbf9c4a2efc35b523b8d8e389491d86c51dd61afa91dd23b1c4a1b1c77586bea4771b1c71286c906ea48ec74c8d5f0d7d48ee91d8a151b0a250436186b32226272c4158ea516fa22d462e91b11d62316c3638fa70d96147c2bb8e250d9235c462f88431cb2231c61a92412262467c80e8ce115021b0434984270bae36d45f48a8f211a3a2435286a70d72245c6e1891f21ca3c1c76186bf0d920dd47f781290d96175c6da8a4b154e0c146af831f1ba6289c8af9169059e3d8c30182e5190a2fdc6b64b7d8d8e3894364837516fa3a646af86be96fb3e9c36586b31b0a1b0c91d86c10bae1a4c6b8851f16fa1a9c35290a91c4a1b241ba9113084e1b1c7f78149216a443472c81310aee130c63d84df17d23a2487790970d7e1ae436483051abe0c7c8478d4d00e6387c70e8c0f067639ca6b8c6c71c4a396435b523b9c4a1b1c5f482df229a0a7c15190398d920dd47898fee9b0b38947f886c6a2173d843594be98d661ad43658fa70aee147c3638e250d922fa462f86b7070a442a62fc6c90d66389462f84eb1b092fa67f88e249ddb1b2c2f0863919c53e9e71286bb1fe21b1a84fc2db213d3abe1ba8eaf005a3e9c13c82749d5f423c64c4dab81523b72833c6cb0a323232912ca1719c2277c81d8ec520da3db49128a1b15362a747c88a2d20ce36aa60ec4011839405e01690169cab292c92850b5a16a395286bd0d71d5d42061249080986342ac6184b859496418a886c5010a0a44326bfcd7f1e012fde5fb8b8496fb1aec26f85790d9637cc6ea8b7d08b63bb26c2c3751fdd389635f8e251eba1b1a712ce250d9234243634e259c4a1b0c36585d71b0a1a4c35e8be920721acc2bb84270c4e48ec89586c50b4a444c6b88de71c1a422c3648f451ec21b1c35386b90c0a181c7978b9f16f22f940c886b51f463ed431c865d1f6d2fa635d923b03221b0c35c86bb1c4a361491d912b0d9204b45f48cff0d8d2fa6364812d18723a22712c6c91c4a3d743634fd186de0c4c7e84e259c4a1b1468486c69c4b1b1c361882b1d4a389478091b11d62272436086cb0d6e2fa44a08c5b0706447c3598d85118e292c50b923b22562a9c6848f511ec22de45408e990d6a21048aa8ffd1f4616246879131144e277c2f0900b116a467c88a8e5f1c12407490f8a8f0d4233849278b62a23f389435b86cb0d821aec3638be9a476064491386b5033a1acc35e8d8522561b0c0968383182a355435c85930d1e2fa488f91fd0a662f3c5f3908f23b1389691d86b31c4a3ebc3618cc71e861b1a7d7d23b1b0a06dc36586c122561acc35d8faf032206743638e230d853d0e3598d850d86371c5408f8f12822a9c36586a10aee04941c48a4b0d1e285c360923b225627244158ea51ec2488c5d08f430d6a21047008ffd0b0e34cc21b85e1197a46c46d48fa31e1a3ac491c88c9116a316c74b89df18c2274c89889e7233e407488a8f0719c248fc5478d809c4b1b1c6c2923b0d72064409283891c4a2a0460086c117fe277c0c981b51256292c6f79121151e285c4158ea5122e31944e4894118b61b2c35a8d331856467c80e8ce1144e361435e86bb17121acc7fe86c11ec21b0c55381250d7234342c48d0f201622d47f9924f2495343688a8a27142e1b0468692431936274c7838ec113ce3602750cea1175d36166c286c29d4320ac35986b510823ff47505231919248c435b50c1a1821ad26c2c6bf0d8e3d7435f8d851766488436491bd24461b1a8dec6c7237a231c3598f871b0a277c4e4922117662f1c36586c91202250483d882b0d6a3ff44208d0f116a44b4810906f13a6279c752922b18b63e64898919f203a44548fd8aa714963f641c18a811ea23a647bb86c1142e42e491f906d144e2e3463589151a0e3ba450d91b2a37b1b1c5258d850d961acc5e38f87176648842c286c91ea62a044158ea5120248ac4e4894118b63e6483d9131233e40744ef91150d6a3ff44208d0f116a44b4810906f23f62e847bb8a1721720e245dc845520162a9c7048a27151e2d8a7c3c6c71b0a2ecc9108f8724461b227c3c6c910563a94480922b13922f1c4a08c5b1f321adc4648bcb2372) (q (ReplayFast.packedGroup 6 0x31a46da9130a2a3245c35c8d0718c9307660e86b4999f1ad42498cce9d873b0c8769150a40f314430e8ed29f4f1b1c7d38f5d0d7d472e7309188a263285c8c14f3b92023cea58bcb11162d2f2e7528bcb1e013fde6cd8f0f1fed34c65508d309d8b2a7c6984d5d954e35728a8d1511d8933866708ec49d874544761518da31a44c28abd15723953cee79d92069a1334243645219a4321b227d0cfa11f393c7e5928f1e9e7735fc79d4e5782260e3472b5083a1523b4a64cc31d19313e9e7d386b71c4a420c35f4fa78d9638947d392311abe1b0c3598d570d6a48ac35f8a270d8e3bac54086c921020e0c6dc89df05be20ac752923b12023e644208ffd1afe46e44848aa714961d6c9108a8f1fe239645ff8f511cf225046878c5f118e3a6415180611dba3aac8cf88b50432321c7bb8b551b1e2ccc75d9207244a3a8474d891511b623748e78d411ac948ae4158ea5247624047cc8d5710821acc35a8ffd1afe46e4915890922ca3acc48b891f0d72341c7128fa70d9648c46af82df0d8611542c4900b0d922a9c525875b24422a3c3638ff11cb20dd45ff90cf1282343c62f88c70d7e31ac7f790fb224622d410c8db91dd64204098909b13aa2a0481c8d4d18e247846e08061214a2d546c78d411e6a3fcc75b91971d4e236c46e91cf1ac9357e7d386c924421b0c36386c11abe3ddc35f8e9907063d426afc82b1d4a48ec4808f991aae210435986b51ffa35fc8dc922b121245947598917123e1ae468386cb0d861b042eb92210d1a28547d384550b12402c9188e250d922a9c52586a50d4e1d6c54786c71fe239641ba894118be231c35f8c6b1abe43ec2b98c871dd6448c74c909b150227546708b692416272c8f785a51e7e3ecc32e8d94a4171b046da8ec320da28549054d579f4e1b244158ea5247624047cc92210d861b1c71286bf13be355c63790e324461b1c35f8b790d91488e3608a151b6a420c780890923723fc491189410d72245c8b28eab1a52247c7d68ce10d8e3bac5408a4b1fe2250451390fb1d8240ec83686c90d8e1ae46e18eeb15020e0c1828aa714960dd48678f511fde0c7c5138dd3228a3c4c7b1915f059e31dc83f82e5044231d2918d2310d862efc3608db5142a1b2c91d92210d1a3e9c2eb909110563a944808f99182237cc42086b30d6a3ff46bf890922ca48ac7598917123e1ae468386c71c4a3fc44a090fb2136338468788b520422e2c4ea8b691d863db43608aa71ca937ce364923b0d9648845df86c10d1a1b0c7d385d721221ae468389170d6642a448086c71c4a20ac7f88d5718de34a47648df32476488435986cb0d862efc36085d70d1a42a436386c91c4a31bc7648fa721221ae46ab8d29142a20ac75289011f3230447f88941233e48ac7598fad19c21afc1c189df06ea341c48b8e991a2a3f9c82a88c71e02242448f90fb23da3f6c665912b23a21b0441586b31eda3e5c730915b0c4e36ec61a8c09176a22d47cd8579028e3fec68c51d19436292c8e84ccb8d862efc3608a15247620ac75289011f321b2c910868d1f4e175c8488c110d8e38947f88941233e48ac7598fad19c2277c35c8d07122e1b2474c8fe71e02242448f90fb23da1afc7ed86b30c7618e4665838320aa42a46378ec91b46396c4218f5f1cc23db450d8a4b23a137ce6f98df7182e44ac59890df243a486c7b686c3177e1b046da8a15247620ac75289011f321b2c910868d1f4e175c8488c110d8e38947f88941233e48ac7598fad19c2277c35c8d07122e1b248958d5718de34a4598921d23da1afc7ed8ec3154e292c928521b918e1b2c361923b24421b0434685d71bee1a6c34e89411f4e424435c8d07122e1acc85489011056448c730921b23ad47463608db51d862a9c8e8907f1d263f545138a2ca3af1afc910890110561acc8eb8f9d20b23fd46ba8d1d17c6193c25f865f1d2235a2918cfa724421b0c3658bbf0d82175c8f286b90d1a1b1c71286b7022648c47f391491c62065463f5231a47620ac75289011f323e9c91086c30d962efc36085d723ca304491586b711922f2c48491651d66245c48f86b90d8e3e3c6838db5142a389435986b5108248c47fe91bf213633843648aa71fe2371c4a08a81224627548f091d30d7e277c7638f6d1ca6286c45a91d11dbe3b945c88f6b19be289c7714bbf8d922efc35f5149a29232fa5dfcbbf23761ae471286c72102433c6c88d3f1dad364635a8bbf237648ec4158ea512023e646088d911e0224248b2922b1d66231c36586c70d863e9c35c8f05116a30d448b891f23d6426c2c486b308aa389484092211082402c5c28f491fba45dc74f912b1b1a389416f923b1f4e1b1c6cc812d180636ac1668eaf056a0934159918e9b1b25046c68b8b13aa47846e08a4b23ea3a446c451f5950227545478f6d144e47d47608f6320fe30fc7679125153e33b45fe8dc5154e303274fcb851f4e2efc35984551c4a1b1c7f88da29daf3c4c76b4f4990822efc8dd923b10563a944808f9918223644780890922ca48ac75988c70d961b1c3618fa70d723c1445a8c35122e247c8f5909b0d663ff48678e251a0e0b7c9108a8f1c0e3d2474f8a8113aa47846e08a4b13be3db451391f51fda250476f8a1d154e418a7f6cd991fda31ca5c2c6c30d663e9c22a8bbf0b12402c42091bb247620ac75289011f32) (ReplayFast.packedGroup 6 0xcc1ba88dd11b62c9414591171b3a36ba8bacec9167e45d415d83ad075240447354b5796ae38ca5b3d13724023e3c35b8dcf025a082489c86c50d1a0dd468a8033188e3dd47c490b305e645d45f28ec9051636728bac6c50b4645d47324d9da40245e46ce52079fc6481a724ce4916ce399a6a9d027213a04b474388db0d723f94735814d01d2354a7fcc19f1ff21b2a89bc6c30d823e9c1718f8f0d6e1b047d380691d0e373c10491370d9204b482e86c11c8630848568ff91f4e01a436382091f9e433c04e90a721aa31c41018b2b1c7544de362913721d2067469d86c89f9f1b0482e8c210d923e9c09690ad1ff21ae48f290a69c771ad40148e3b2176347c6ee50ad9f4e3a1c36388db215a053c0a286bf1f9e1b22610cfa71d0e1b0436388db0d9642b40a781450d7e1b247e7c31d1f9d354e03482091cd60bbc8394e6b8412237446d818f1cd6354c6104ff9a25606447fc8ebca0bb1b041528e439f4e3f043604d638d9644ac0c88d631ff33f5c35c4df58a5237e46fa513d832244f2731cfb31cc544f609d913d1ff142ee105809d2176390a8e1c6b50d8610dc8e1905d1ead32ee2168cba996b1b0c21b8d1f1c093d763638f5d0d7d485635a86b9086e48546ac8cb4a42b1ad435c84371ab24852842c6271b2538fe1c18e3ea00f1b2c346900721092e6e1ba8ef299231ad421b8c911bbd2e9635a8437174a2e6c7ac83ff1c9e32467d28c9097e72fcc64486b7206230c4743806904162d4c6cc86c8a06340c47d34d99986236642c285291fae300c9138fc10d862c5c6588cd90d6a0a7c21b900f1732158475e86c5199a1b1a618cd990b0a3f5c7128c031862489c8858cd91cee32aa818c6c9206234f484a902a9a7b322435b9031215638bc69e86b5042a0b8c6d386c319b217842f18c1d17c22fac9198d9f1a8e07340e58fc6969b423c7a850319c5e34f435a8215206242545a686c6a0633d547eb86c3042a322435b858517e60a8c14f8f13216240c471f86c69a7b02449164b4d8d8610dc03482e319121adc2c2852917e63f5c8a68b99053e33646018ca71e4a3cb45a68d3d16963bbc8504e2f9c5e1b2474c8f5107061b1a717cc890d6e38bc74a82a105c6161478a8b9305aa30bc3614e959c5e0a841718c890d6e16145f98fd71d2a38bc64486b717e63cdc3644e958d8a3a547a68f150d861ad484a8cb3086e453279bc2a105c616142948fd71e9a0c5c78a86c30d6a3cdc84a8437229619dc8a64e2f85c6322435b85850a523f5c364911b0d861ad421b8e2f09be15d4793917122c2118485582cf23c633643628e0320461b1c1c1831306963ab45a84e2f99121b243618b170d6e38bc36182e322361ad421b8fd717ce356466c8da7215631c48338f390d8938be8f186c51e7234ea756cead1c5d478e7eb90671d2a32ca677d08f19dd3f7e7ef8fa6a29b0b548a68cd9173132263638fa7162e1b247ad911da11e2ee2777c1eb23f93f5e35086c29bf31a84361502f9d0e066c8174c5798ae37e2874c19b21d13c663648fa70d8e3d546538f1898cb31947588db712023e627f4ce53118d391606f802f042a39147f48fd71fd548369068eef223a322432691e29fc7185430b8ed29a771b1469d8fe29fbf3a1c7ef86ba9cef1b0c35986b508aa39da8b9c9df20753116622917322ad35ae36486bf1ad6352c3658e870d761b1c1c186bd1fbe1adc1ba8f511fde0c8418f8b6f1e262c647928b2f0d6a477c6684d4b9ad6352c35f5083918e1adc7809035210620b26a5c6bd0d92352c1ba803305ce0aa41538f251c2e39e413b8ecc9a971b241948d4a9ad71b2436386bd05ce1afc1ba8d6b194e0b32872ce870d763f7c46388b5108247746cd86b71282245c87251719d0e1aec7ef86b709be15d48b082cca30f1b048c39170a1630b8c5d590b100522e8c16786b5204a336421b8ddf1f4a2f448698ee69d0f1afc3638d090d861b1c35f8e87013a1b1467f812d0d9133fe67f8f2d0d963a6428c8cb10d4232328c3c62118a13f4e3658e0121563d52743ce870d8e3d7435f4e878d921afc35c809d0d8e0e0c107812d1ea20c7c7438fd3230d3a1e3638ff10d7e1b246aa86c50d7a1b2c74392011f0239a436483831ea23a643658693025a30546aa86c522863cfc9008ce30a3e33f42b08557063e3fc435e9219013a0b8c9138c9517561b0c15c910521163f2a734c3831ea23a640968fef0d26147c67e8c152286338c79f85610aae39a436186cb0d26441429a90089d0f1b2435f86c7070648647c08e87013a1adc36082e30d86489c35a8589041e04b45958bab00522e8c8128f3d1a4e01a48ff4f818d721b2404e8f289f1b3dd48b84c91a1a632427bfc6091bc536766ce8f231efd34c66988a8f1f1938de362836f020638dc7c050e5a29e4392926c8431b36231c35b8ed9249a3f248be514fa29e3dd48be4cef99de1b2273ed12b0aba3a3a677c38319dd45c67c491711da53a1e3648e87208a1ae2743ce870d8239f436585190d863a2474c8f2b0d7d3a1e3648e87208a1ae2743c6c30d7e027473e902b1d0e3cac3628e992261453e4208c53229e1ad2898c6cb0d42419a8aec209025a457461051479b9a3c4c8a34dd19d8a34c46e88f8ca2ff41fc726d1251d893aa660c8ea89c97392c7544d139fee392a728ce511a2639348bf4c699ec6)))) (q (q (ReplayFast.packedGroup 6 0x336c3655179a2f21b2a64bcc970d953a3674686ca9a1f343c3654cb399661b2a65eccbd0d95373e34d86ca99f7178436550858ce21b2a619cc330d952d162f186ca9ab714c436551ab8c761b2a8e7c68f0d95437635286caa3031a9c3655183a30646043614bd397a64372736d095015a1aea8c0ca271b6a4602864c6b50d7243243614bad8d6a1ae42158bad1cd9398e91990c29f7b04c47de4e7ba3ba319c45a8d2d10592e8e098809b1745351610a81251a8a39ea8ffc2e3013600a410a806923fe2eda5a3c6c1168e182c6de8e629f8f3f1c5ef50e78d6a210c7dc8d7e9da7175c3614fd38d863e3c35b8fd31da6439c35e91cf0d82167c7d3919900c63d74365809d1eea3e241058e870bae320c8d5819b01fa06f40e28d5b168a421467d51aba3563e3c35b8f89239e1b047ba8c831eba1b2c2eb8fd31da6439c35e859f1b9e1b240968fa72332018c74390b31d1a33ec3628d5b205a3f141b7819d18da2f7a8d5d1cf0d823d743658fa71f1e1adc7e9919900c63b4c04e8f751f123a1c46d82cf19b246ac7f286b920f21ad46a786bea3571b042eb8103235642a436251cf9f1e1adc364812d1f4e3f4c8cc80631eba1b2c04e91cf11ba236c0c78f7504163a1c1718bff0d861afc815922721fe2f3435a86d51dfe0ea4823902f0d7237e48584fd38d923f4c7ae86cb1f4e02747c786b711ba236c285818f0a1e44dc0968f5518463a8c35286a71cfa435411386b51c6e0ea41d691a717f231447a086c319821a6c21690ab1f4e02747028cd918053d067e98e37075244dc7c786b7025a3d5446e88db031e39f47d3809d1d46089c1d691a705c601a486a8c230ac2082c7a08cd916d61b0c66790709c6f3e3c35b8e7d21aa44dc7ae86cb025a3e9c7aa8c230d4e1a942b085571c6e1b147e98d5b013a237446d850b0a1e439c35e86c11b92402436085d70d8540267469009226a2ec273ed137025a3e9c04e8e7d1c6e1b147e98d5b21ce1af46528f8f0d6e04b47d38f5518463d7436586b91eea366435f4ca58d8216946524f559eba1b2c7d3809d03223d540c891371f4e027473e812d1c6e1b147e98d5b21ce1af436085a519493d567aa90ab21a138de364812d06de3fbc3634fd397e23f4c36486c51f1e1adc6e78fa704163a1c0968fc51c6e0c646e68f7b20953f4e36490e70d7a3f4c36085a5204e3d743658fa7013a3e3c35b88dd11b6142c2879137025a39f465290d51e52155c2b086a50d4e37248878cd9176248048044ca59eba1b2c7d3809d1f1e1adc10586b91bf232945d490290d853f4e81386c9025a3f4c5ff812d1f4e0b8c034809d11ba236c0c7820b1d0e064478490cd044e3ea40a691a701862dac6014fd38d723f4c74c86c71e5a1afa7e9cf8f0d6e3f4c7ae86cb1eea366435f4fd3a26e3e9c04e8e7d1eba3f4c36550d19f1e1adc0968fa70416027489b86b9194a3d743658df91cfa434466c8bba9fa73ca435c8df91fa5409e5f890271eba1b2c7d3809d04161a3489d86c1205e0b8c7248c710d8600a40618bb702563e9c04e820b21a22e8c66c902501921ad477f8cba9fc73f8c903861918a141e63618437190641e2873c6c30d92439c0968fa700660dd47e186c51f1e1adc7c48ef311ba236c674820b22523d7404e86cb21563df47d39137013a3b3466c82e71f1e1adc019812d041637748128fa7226e02747668cd922523d7436590ab21ce04b41ba80331f861b147138e7d05ce3e3c35b820b194a37e4700913b23ee41cc0648fa49bbb1ae486a8f291e121ad42b08ddd1c8242ec03191989efb3df463886c11906450c5e28de2a1cf3e9c89b90e71b9e3e4c35b813b227a1ae485e9129013a0b9c7668cd916ba43cc7708cd3204a15845b24b5d833e1b2c8558df903363dec6388b5d0d82320c65a90c099a73e9c46d80991dc2059c6694cab87121afa85ecdcf0d6e44f435c8f9321ce04ec7d3820b226e44a47ae809d214e42f43658ecd0aae15841158df921563364655513d9f4e082c89e50a98d821a3485451379f4e44dc3644e418942124c72051378d7e04b489b8b9b033e1b2c9008ff90d8a39c43634b9b9eba2e6c5949137239e237446d818f1c0e1b2c0968e870412027485390ff22ba37d435c822722de1b143468c3919c545be081916f19e537d636582090a5237d475e8d5b16821b1a5cdd1371eba48043654b2996523d743654b299f1e1adc6e7812d1d0e44dc1048b291c0e3f5c35c81911736356c3468b3f0d8a2c947e2904b22712e6e7eb86b903223a1c5cd86bd1f1e1adc09691370412237446d850b0a1e3dd47c49201195202746ec86c3190636ec84e8fa905de39aa6ddccfb1b76167c3628e911d91376646e88db1f1e1adc287850b226e2e6c35e8ca924023f5c35c8191025a3a1c1048f751f121b0c64186c722ba37646758fd1171e1b1468f85a51b7617cc7d48b2b1aa62ec45929198a273373471b4ca98c4a188465486c297373e3c35b8dcf025a3a1c89b82091f122ca4703837500662e6c89c8c470d8a1b1c64c83830d96345434692011fae358c35c8b6722ea3bdc7908db31a5e3c8c7648b3f00c6399415d913f17ba3ecc6f18fcb012a34dc8478b56a2eb44dc9008f8f0d6e373c096820922721b1434683751a2a00cc6238e871652381c8ba8b671f1e1adc6e7812d041244e436291370d1a) (q (ReplayFast.packedGroup 6 0x45f436086bf0d761ae47ef86b70b0a40ac73686c3080248cc6594e2f9f4e1aec35c86bf1c5e39bc5258fd70d86289c8e386c718263bac1c18f031cbd45f635d86b9240246d68da86bf193e3f5c7008e991ea20e0c3634db79f4e1aec35c8fdf0d6e16146db8e6f187622d44168c5d193e25047eb891521f645f48a782151f123ee4048924d1e8e466406e8c7d00c6364c67386c2987730ec3608d010d8a422435d86b9193e3f5c3648c331c021b1c74c8f5107061afa680c6bf1a121b1a61dcc3b1f4e1ad435f82e322352c6e7d38b15163636b261dc6c71f4e30ec6808091245a1afa680c6bf1f4e340485786b718761b2458b911ca15f3e9c42086b90d76327c7eb86c3224e42bc5138e63142e30ec17189151a0220b47528c650d92250491986bf13be2fcc1c18d59162e46bc6bf91b11bda467c81e90811cf140f67d386bb17e646bc8e38a8f05c620b43648a4b12823f5c35e89c918b640f475d8c13222a476c7b1907f187e46a48c28f9521862e0474991cf1dd9430e7d386bb0b0e250486191111f0a13d46334b819f4e2c5c416894118ce44765db911c9cc71b0c7d386bb18760b8c3648e630d721aec64f8fd717022dfc5bd90070d7e34243624e638d7e3e9c83a86b9086e327c7eb9127215e161c88d8e530d6e131c7318d592386453459a902c98771b0435d86b91fae327c61d86c90d7e480436383832112380474c8f50995f118422f900698771afc3628d090d8d340635d86b90d92161c64f84551a021adc61d86b90d76161c65784e3196d30ee3608e530d7d32de7d384550d72161c64f8fd70d8610dc65b86bf187643b46014ed1a076449654086c5144e31a483f9041224a46147688ec49a870e0c1898d43021a0d2c69a4c45988a1afa8a3c9df207546467d38211030e03b48c84d439f4e35346a1805f228e2f7a81ad0351849398e81a8e62a3bb40d48ee4e6fa06a39ba769d0351da52fce81a8bf29cf740d473d86caa00f40d48034e2fa06a38ba7ebd0351fad2cb681a8b2c9ddb40d47765067a06a419a65bd035196d491e81a92469eef40d47bb4de7a06a379a8fed03523f948ce81a923299cf40d46735015a06a40528add03522b5400e81a90029a5b40d46964e31a06a38c2857d035215d3cc681a8f30996340d46584e29a06a38a27c5d0351f15397e81a8e5ea3cb40d48f24c3da06a30f25b0d03516c137fe81a8dfe99c740d46715091a06a4242900d035240132be81a8cae99b740d466d5179a06a45e2875d03521d5310e81a8c429d7340d475c4c97a06a325a746d0351d19343e81a8d0e996740d46594cbda06a32f26e7d0351b9d33ee81a8cfaa10b40d484251b5a06a46d2619d03518652d1681a8b44993f40d464f4d5ba06a356a83ad03520e946ae81a91aaa11340d484451cfa06a473a700d0351c01437681a90dca30340d48c04c0ba06a302a712c029005a38927e9c6c1142a3c1c8e25183a3061b02634ca2718d13b0e7618fd2a37f240435c89171a0e46fa908d2110d653c066cd8f011082483c4154b3998ba2ce47804c558d6a3ee44218c551db23fa445a4c6998d235247b151a9a3523b446e88dc49df33be46a24c539b362ce46295041a08247546988dc49a0702346815035a06a1b228e2d1c50d85435e48b90d69dd71b1c3628a831dd641b44e48dfb198940d636386bf07060c747a84e6d9cda1c0c7c24d77922a1ae446386b71bda2f0c6bb903497eb2fd47b24bcba06a2f2c7f18c4e9c1f450c7898c151c1d38d671a86c6a38b36d48e250939e0e424a627cfb310593e167c28c4f21db2cd46d34d598d6a10dc2c28461080235646278b3522c5338667090ed2125460e50a91829df7317477d882c984b3a1c4a08c5b184a2722888cfdf0d6e3a1c35d858921864442762cdc51f223b1286bce8712823f7c86b4f759fbe1adc7ba91869d2741fc7494e6f9d0e1aec6058fdf0d6e1ae47eb8e6e9d273a4c66251878d823f7c35b8d6b230e18947c651dd9d0e1aec60586c11fbe231c35b8d6b23ba30d4421882d1de243dc2cd8cdc9b17362c76d86b8998b2a0c36286c7151e33147674fd3942e289c67050518d72245c82851bf9c1646fa8c2d03d238e46128dfd0fb237e25047e9918aa323077c8c8517fa0da45fa767cecf1c9945fe767917e9c9b39346e2517fa2fe3712722c6b3012239127c6cf8d0d8137166e28f5d1ab9470e8e186b8a34f06448d352479ad6491c3654d679ace35aa677ccef0d91453e62e914ea02b3f5c80a4e3f9c7e1b22673cce71ad533767438cdca2233a1c88850e5a1ca3e9a596cd6b165a1b2a634cc690d85419e7eb90669b0f3d746c350f79ad643dc365516ba2d635aa823ce87208d444e8898d6a9e673ccc6b54c259f4e30943654c6598ca45426b0d1b91d5635827a7c5931e9e3bfa59acb3516be1b1c3648f5107061afa59ac6bf1f4e1b1c3648f25166a3c4c71f4c67918e1adc6338f3a9b8b3714631502d99b20b3a853c6bb201e429a611c6bb025a308a743ce871f4d35ae6b58fa69b8b3d746e24e639cc61b2a769ced30d952fce5f986ca9c5f38bc3654fd79fae1b2a65bccb70d9547f68fe86caa46748cc3654ce799ce1b2a80ad0150d95456e8ad86ca9a5b34b43654d879b0e1b2a718ce310d9542be85786ca9e633cc43654cb199621b2a900d2010d9532be65786ca99b7) (ReplayFast.packedGroup 6 0x38549074d9b98ae3e9c3648d9b0d8e0c7c3618b5f105a439c4218f0f2362484448091b91a0e340c54086c51d323ac435a80911806315484490751eee46fc7188a8f122e382c8978eb321363ee47d38c570d6a0c146728a9b233a0cdc0f180dd00e2387c7168d4c9f732f8c9168a1498073e9c35a83050122300c360521198ae3e9c3648d9b0d8e0c7c19086b51b862a3c5af8fdf118e484435b8d030d8a473c4218f0f105a439c8d88eb1206a35ac5408e99060a02447dc86c3245a0b2c88d8d6719621b0450a90b305d63e347189067241e463486b9193166e426c5f18091223643fc6de8d6d0c12432c81b4d038d92366c18986c69b371b2436383831ea1350e84d8d4296bf1b245af86c51a121b1a5afc6c318ae3e9c35a8b5f0df60c140488ce51b36467436380631ef203746818215219e36c4360908920ea450c5a34d9b9f4e1ad4048830518063e9c62b86b516be08944a08843045e366c4638d1301220c1492389012372467c75586b7171e1b0450a90750d8e2a3c802915b1b9631e42748a811bce41444ef8fad22fd385670a8c56a2ff40ec67050059f4e1ad458c86bc9b973e9c23784671979385686786c696bf3e9c62b86b501221b245af8e1500e6372c05a911a9c2b3e9c3638383218a1c6c8478e1496bf315c7d386b50d8e024436483050596446c71f8f2d16be02d48028073241d2f8e8b98ce09a873c1c6704e9198ae1b1c7488d4317c533865258ce1238a45fa62bc6c91f4e315c91386b5013a1ae41058f4f20563f5c36184371ce22c4458a8ed3178247f465c8ba50d723f5c35f86c71a3e315c0a18ccc9a3f336c3624ba58d820b8c5d28d1f0d6e38f486451fd9f4e315c91386b5013a1ae41058f4f1fae1b0c21b8e7116222c547698bc123fa40ac6518cb51f4e39c45888b15214e315c7438ca312861ae47698a4b244e1ad404e820b1e9e3f5c36184371782050c48088411e1e3e6448a8b8717de35dc7d38b8718ae39c435c8b11162a3b4c36192270d6a02741058f4f1fae10dc5e08cf70d820b8c68f8c91204a3efa6bbc6b71b3635dc1ff8e0b1d56467c3638ba50d8236d487d902b0d723f5c8448e011d323cb435f50fb8d8a43ec84d8c9705ce27247e94c979f4e1ae436192270d6a315c04e820b1e9e3b4c64b86c706261b046078fd7086e2f0416782cd1a3e2dd461e90bf1f4a377c158902321a6310466190711d06018c5bb8d3916c2301a65accb505c61b048b18f5719061afc682838917b5458e7d386b90d86489c35a8c57013a082c7a78b11162a3b4c64b86c7181e3f5c21b8bc120561b047ab8c830d7e458c68f8d05070630f4746902305621b1471a8c4119862dcc5ca8b6099733e9c62b92270d6a027435c820b1e9e3f5c361843716222c547698bc123fa050c8158cb505c61b0464186bf1d1a1b1466686c6996b489c35a86b90d8610dc8158fd7196a347c65c4ba59f4e2e1c62b92270d6a027435c820b1e9e0b8c68f8ba499ef1ae45888b151da6315c0a18cf70d8a315c0a18cab19e133de81586b91fae42243638cf71c0139c63638e710d7e0e0c7bd831f1ea13dee7d38c571ef6308a738c6c71f4e1b0c62b809d0d7204b435f8fa71ce238fc7968dad0d8a3a6484a52278d92489c62b8d87025a40ac35c8fd71aaa422470086c71d323cb435f4d5598ae1b143638d550d7d3f4e5138fd2a1f743ec4959001036645027e9ca151fa6304c7494ed39f4e44ac64f90a6a44f1b0462b92270d7d40ae8158ed30d8140ae62b8fa7013a40aa62bcfa70d723f5c35d86bf18ae1adc5dc8c4324021b04171911919b21b0c5a28cfb24292ee635c86bf0d762ee43648fd7166a3e9c35c86bb193e3f5c62b86b70b0a1afc61d82e31ec2336488d90c8966b336c3604c579f4e1aec35c8bb90d921afc61d8c9f1fae315c35a858708aa40b436082e3166a1ae45dc8c43205a3c643604b3599b24322816c6bb193e3f5c8448ba12402380266cccd9205a2cd416a4b1d9f4e2c745908ef897731b1435f8d090d8d30ee61d86bea12b3ddc3604c3b98761b244639095118e1aec35c8fd71f4e3d6c5dc8ba11b4e1b04844920119c5369e7d38b17211e1b1a62bcfa70d763f5c048922d18ad42567a986c498af336c3604c3b9f4e30ec35c86bb18ae024435a8587166a42543648c9f1fae369c3618cd921922d1467d92150d6e04947f786c698773e9c35d8c570122210435a86b9166a42544a08c3b116a407c4168c5d236237b48cf891518ca3acc61a917d23e6426c36489011496327c7eb836f06ea2a0435e89c92066391c058815310ae236c7d0912318b23114761906d0d7e2edc3618a2718d21b0450b912720fe2fcc8c290409c8f3e9c35d8c5701222cd43819095042a391c35d90c70d7d391e7238069176e1b02863cfa70d721ad42c38c9f1fae2edc6d386c30d82336421b90c7224e2fcc5d68de917ea2f925dbcfa70d721ad42c38c9f1fae48046d38cd92191315e3648c570d822edc7d386c70d7e2eac0948e3e98af1ae47eb86bb0d92315c36286bf19b7422466d8ce30d8e3a641c18f5098af1afc68486c6a2473e9c8918c571b1547ce4808c3b116a31744a091f31f1e39428bec6c91f4e1afc8be86c11b6e02449164db7a2fa1b0450b8941187622d480f882d18ba46c46f6919f122a31947598c351b6e426c7178fa70d6a))) (q (ReplayFast.packedGroup 6 0x2c7e62b8fa70d862c5c36086c7167621043648ff1163e2c847b38ce51ada231c6588e7a962f3e9c58b86c71f7b3ef4364838316993ef67d386c91fe2026c7de4cb19f4e1b241c1900f0d8a1b04844809d1962082c7f88bef005e04b48a18c151bc6320c6fe8f3e9fe73fcc5f14ff19fe23c9460c8ea90d82403c5f38b2d116a407c4a086c51ad616946b688c721121b2460592010d6e1aec8c090dd179646d48e0900d233e426c50a8a81151e46747d38c571496403c5408ff11e4a30646cd8ea90d822f9c59688b5203e25043628d6b0b4a35b446390890d92302c90086b70d76460486e8bcb236a4704806919f21361b1c1c18f51194e289c50a86c31b6a304c836916b19c6373c7ba8b3b1082423c54789171e6620b45918ff51db645cc8928c5919ea27228ced19d17c5302e35d8c0b201e1b148448dff0d852f9e3648e990d8e0e0c7a84ea98d923aa474c86c707063d42754d00f0d821aec3628b2d24022cec7998ea89b373e9c792900f18321b247f886bb1b362f9c8628b110d861b04362907522263bc48da882d1d722cb48724b119f4e315c5258c191ada231c7f886c916222c4c58a8f011c9640d4792900f218a21045f386c10d8a35ac35d8c0b211228546cd894115021b0c83a8db522d6444c77886c7151e46d44168e291d720e0c48b900d21ba460466d9039165a383c8cf8dcf139222d484d8f75241a424c78f8edb20da277c5918c591da13aa68da882d21c93c066b68f00983335b4463890118323c9436086c91fe21aec6cd86b70b12250480786c513be3aa487e919d22ee2a3c5f8905b1fea0ffc3618c531676210473d91b91ca2467c6b08a4b144e1b0483a86c5211228545408c1320da47147eb8c9f200643ac8d58f91195e3cf2754cd6d118e24047548ff11282306479286c1142a41fc608919f1d663eb44ef900f0d922a045478c5320a240ec6704c538d76314c59d8840a0ff403c36290890d921aec36190030d8e3a641c18f50a38b292c4808a150d822a04362903b238a338483f90fd22ee41047308b832312460a7c8ca4b15021b046da8a27142a304c836907512021b14844903b238a338483f8f9121fa418482090db21ba460c84891ca9e4b1b1c7d382e30d923c9458b8b1b1e26446c6b686c31fe21aec6cd86b70b1238fc5ef8e25174611548a94f259f4e1b2458b8b1b1e263c9471f86c697473e9c5d191ff24792c6e36386c9063e0e0c7a84ff19fe21b243608fa718ae027458d8fc121fe0b8c5e680690416411c5ff8c8b234d3fc662b8fa7201e1b148448ff10b4a3a1c04e8191041635b435b86c921fe4804747812d22ba322c86a8d9b0b12089c36186c707063cb47f78c151d320dcc79f8ce3220643840e2805f220e33bc8828be708be15842ad8f8a9fe31af47f886c6a01f1b24363831307063d427e0cfa71f820a8c8074d6d8d92315c7d38d6d142a1b047ef8deb1eb6341c48090451ca63d4c4a088b5205a407c48b8f9922a22f0c8cf8eb3219e2cec4208c5320a23a4462b8fa7208a25047ef8d07120237ac6b686c11ca622d480f8f991ea640b448b8bc3233e45447598b3b1082314c828909b0d8e300454790cf024a285410a8b1f164200f40178f1b163a2a041b98be31c564642748d19d1d222a045a34f1f8d822a3c8ce8a1515022f8a867cc571f4e41146b686c11bd63d4c81690891eb61b0c83a86c7219e3c7c84b8ba119c53c7e62b86c702263c7c7e34f539ea61b126b6c6c91f4e0e247ad8b171ea2423c363519198ae46748c88d6c96772cec62b8fa71a122a0490786c90d86366c91691cf1202343c45a90d52232407c4a086c1142a3e6483a908922863ac48f286c7151e30441c1919f1d6633247d38c571a1e22d480f86c3241e48b48e789011f323ac436491190d8241d48f28c1121aa25048cf8eb3151e450c8448a151a122a047228c571f4e356c89586c10d8e0e0c8a1908920ea22d480f90d51b3616241828b391df620b422a8fb3197a18245b78f1721063bb4022822f1cae342c80a4e45a0a2426c7228c571f4e426c36186c1151e1b248a1908920ea28547d986090c163de481b8be29c8b39147468be2999337fc6648e9908be3cc46d18dd51812415477d8f7f139241446a14b3b98ae2cec3634e8d9f4e3dfc031919c968f426c5478be29eff315c7d386c1211241d410a80911efe3e9c360908920ea0854048860b168e3a347d98da523393dfe7bc919d206e00bc7bf4d0f98ae3e9c361920f245a473c4808d9b1a122a04364809121aa08544a08d0f105a3a947cc91190d82285483a908922862ce48f28e45151e46e47559051233e426c8a38ce1233a018c5a38f78999333247c551199f4e4464151829f1c2948b67d38d09241e024436190dd230248b488d8cb10d823a347f186c722f23e9c62b8b190d7a19943648dc30706024491686c10b4a422488d90b31fd60bac6cd90c521aa085466d8f511a5a3f5c842831f1c8a2cb48818d4d20d62f4c0e251799f4e315c36180911962483c58c86bd0d821b2488d90b322f23a343058f79206e1b1c1c18a8f2112272450a8d09150222d486290d519b63d4480f8941212e3f5c18f908f22a2316c6a68073240a420c615919f203a338478390512032477448051cf8d92473c6058dff1d321b1c1c18f509a133424363520f8d8a34243634e159f4e) (q (ReplayFast.packedGroup 1 0x1b0c80786c5162e1b043638cb11282467c7258eb30d920e0c7a88e991eee406484d8fbd012e450c0178a8f20ea422450a8bef150208546f186091fe5) (ReplayFast.packedGroup 0 0x1afc62b8fa70d9242dc7d38d6d118e2cec4208d131fe2381c7fb8b1f231a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x44004004000000000000000000004000000084004000020200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x44004004000000000000000000004000000084004000020200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleBLeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x44004004000000000000000000004000000084004000020200000000000 := TripleBLeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 74, 86, 91, 122, 206, 218, 230, 234] 0x44004004000000000000000000004000000084004000020200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 37 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 36) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 36 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j4.mp hpred)
  · change Q7.OrbitH7.ext p d 43 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 42) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 42 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j0.mp hpred)
  · change Q7.OrbitH7.ext p d 45 ≠ false
    have hv : Q7.OrbitH7.ext p d 45 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 61 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 60) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 60 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 103 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 38) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 38 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j2.mp hpred)
  · change Q7.OrbitH7.ext p d 109 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 44) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 44 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j3.mp hpred)
  · change Q7.OrbitH7.ext p d 115 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 50) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 50 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j9.mp hpred)
  · change Q7.OrbitH7.ext p d 117 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 52) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 52 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
