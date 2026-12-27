import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x1f23646a8c9)) (.fork (leaf 0xe21b434851) (leaf 0xf4de2258))) (.fork (.fork (leaf 0x7e0dc19827) (leaf 0x1322540c815)) (.fork (leaf 0x3a05c0b015229852088) (leaf 0x14d86a)))) (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x1fa3d4728d5)) (.fork (leaf 0x1a62cc4a893) (leaf 0x120e3a272))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xca58d240)) (leaf 0x1822fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0x2402803004004406008) (leaf 0x1ce38c638a7)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x10a60d418))) (.fork (.fork (leaf 0xca15422805) (leaf 0xb255d2b8)) (leaf 0x1722dc53897))) (.fork (.fork (.fork (leaf 0x2a0340380600a412008) (leaf 0x1fe3ec7b8ef)) (.fork (leaf 0x1822844e899) (leaf 0x137e6827e))) (.fork (.fork (leaf 0xde1a433863) (leaf 0xdedb624c)) (leaf 0x1da3346588d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404807) (leaf 0x1fe3846f8db)) (.fork (leaf 0x1f21e43b869) (leaf 0xfddf425e))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0x13a25446885)) (.fork (leaf 0x1822c4578a9) (leaf 0x181efc5f6)))) (.fork (.fork (.fork (leaf 0x5e0a413823) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1b22844c819) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xd5da4246)) (leaf 0x1ca33462885)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0f817) (leaf 0x1e23b4668ad)) (.fork (leaf 0x13222442809) (leaf 0x114e2226a))) (.fork (.fork (leaf 0xc21442784d) (leaf 0xbd5732e4)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x620bc16829) (leaf 0x43)) (.fork (leaf 0x15229c51827) (leaf 0x14685c))) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0xe9dcc252)) (leaf 0x1b635469853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(up h 108 [106, 100, 124] (by decide))⟩,⟨(up h 56 [54, 52, 40] (by decide)),(inc h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 19] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 116] (by decide)),(pinD h 52 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(up h 122 [126, 114, 106] (by decide))⟩,⟨(up h 73 [74, 89, 105] (by decide)),(inc h 32 2 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 7 4 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 8 [6, 4, 16, 24, 40, 72] (by decide)),(up h 115 [113, 99, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [42, 50, 2] (by decide)),(prev h 0 5 (by decide))⟩,(up h 91 [92, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [18, 24, 28, 4, 52, 84] (by decide)),(up h 127 [125, 123, 119] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(inc h 13 3 (by decide))⟩,(up h 102 [101, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [3, 12, 36] (by decide)),(up h 111 [112, 109, 127] (by decide))⟩,⟨(up h 60 [59, 52, 124] (by decide)),(inc h 22 2 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 88 [87, 84, 96] (by decide)),(prev h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 23] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [80, 108, 12] (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 10 6 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [15, 27, 43] (by decide)),(up h 118 [120, 102, 86] (by decide))⟩,⟨(up h 68 [66, 76, 4] (by decide)),(inc h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 38, 48] (by decide)),(prev h 3 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 20] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 83 [84, 81, 19] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(inc h 16 4 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x1f636c6989b)) (.fork (leaf 0x2e83d03e0780ea1c832054) (leaf 0xf8dea3d2))) (.fork (.fork (leaf 0x1d81f03806e0c813016) (leaf 0xfa1d41e835)) (.fork (leaf 0x1622b45288d) (leaf 0x173ee05be)))) (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1f23dc7a8b9)) (.fork (leaf 0x1aa2d44e895) (leaf 0x13b846))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xd159b244)) (leaf 0x1822c450841)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40c815) (leaf 0x1de3b4758e3)) (.fork (leaf 0x3105209411021441004) (leaf 0x134838))) (.fork (.fork (leaf 0x1961ac2684b) (leaf 0xb7d68236)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x2023fc788c1)) (.fork (leaf 0x15229451885) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x1d21e438869) (leaf 0xe45c124e)) (leaf 0x19e32c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1d639c71863)) (.fork (leaf 0x104a07) (leaf 0x104e02262))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x2023e4608b9)) (.fork (leaf 0x1762d459833) (leaf 0x2b7)))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x2023f47d8f5)) (.fork (leaf 0x1ba2744d895) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x12581a)) (leaf 0x3a06c0d019231044048)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b008) (leaf 0x1fe3bc5786f)) (.fork (leaf 0x15a27446885) (leaf 0x11b62f26e))) (.fork (.fork (leaf 0xba15429845) (leaf 0xc357f2fc)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0x1660ec1b833) (leaf 0x3205404805)) (.fork (leaf 0x1622a453829) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0xf05d9256)) (leaf 0x1ee3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 109 [105, 125, 77] (by decide))⟩,⟨(low h 58 [57, 60, 62, 50, 42, 122] (by decide)),(prev h 20 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 59] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(up h 86 [88, 82, 70] (by decide)),(prev h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(up h 124 [123, 122, 92] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(pinD h 34 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 9 4 (by decide))⟩,(up h 96 [88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 26, 42] (by decide)),(up h 117 [118, 119, 113] (by decide))⟩,⟨(low h 66 [65, 68, 74, 82, 98, 2] (by decide)),(pinD h 27 0 (by decide))⟩⟩,⟨⟨(up h 37 [38, 53, 101] (by decide)),(inc h 2 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 82 [81, 84, 66] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(inc h 14 7 (by decide))⟩,(up h 103 [101, 99, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 113 [115, 117, 49] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 24 2 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 89 [90, 93, 25] (by decide)),(start h 3 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(up h 126 [125, 128, 122] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(pinD h 12 0 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 16, 4, 28, 44, 76] (by decide)),(up h 119 [127, 87, 55] (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(inc h 30 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 34] (by decide)),(prev h 5 4 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 89] (by decide)),(cycle h [2, 4, 10, 12] (by decide))⟩,⟨(up h 84 [83, 88, 20] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 18 3 (by decide))⟩,(up h 107 [108, 105, 123] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x1f236464859)) (.fork (leaf 0x2003886e0d81a028030) (leaf 0xf6de625a))) (.fork (.fork (leaf 0x16e1dc1b833) (leaf 0x1c628c31823)) (.fork (leaf 0x1762ac5182b) (leaf 0x14f86e)))) (.fork (.fork (.fork (leaf 0xc20840c811) (leaf 0x1f23dc738b7)) (.fork (leaf 0x13a25449885) (leaf 0x124641274))) (.fork (.fork (leaf 0xf61742d853) (leaf 0xcdd94242)) (leaf 0x118a2f)))) (.fork (.fork (.fork (.fork (leaf 0x3205409805) (leaf 0x1f23a4728a9)) (.fork (leaf 0x12621441803) (leaf 0x10ce12266))) (.fork (.fork (leaf 0x19214424809) (leaf 0xb4d622c2)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x1c62ac538a3) (leaf 0x13be704de))) (.fork (.fork (leaf 0xf21a433829) (leaf 0xe0dba372)) (leaf 0x3b06e0d019a3104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1120a40c809) (leaf 0x1c237c68861)) (.fork (leaf 0x3e0400790ec1d034038) (leaf 0x1015fb260))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0x1fa3745e89d)) (.fork (leaf 0x1822c454831) (leaf 0x15787e)))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1fe3f47d87b)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xc217428821) (leaf 0xd85a9248)) (leaf 0x1ae32463887)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b809) (leaf 0x10f1ed)) (.fork (leaf 0x15623c4688b) (leaf 0x117e2826c))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xc057923a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0x2702e03c04005006)) (.fork (leaf 0x16e29c51827) (leaf 0x153ea028e))) (.fork (.fork (leaf 0xda1942682d) (leaf 0xecdd23a2)) (leaf 0x1ba354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(up h 108 [100, 124, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 20 2 (by decide))⟩⟩,⟨⟨(up h 27 [25, 59, 91] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 85 [81, 93, 21] (by decide)),(pinD h 54 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 8, 48] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 74 [73, 78, 66] (by decide)),(inc h 33 2 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 61] (by decide)),(inc h 8 4 (by decide))⟩,(conC h 11 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 2] (by decide)),(up h 116 [114, 124, 84] (by decide))⟩,⟨(up h 65 [66, 73, 1] (by decide)),(inc h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [40, 4, 100] (by decide)),(prev h 1 3 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 81 [83, 85, 113] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 60, 20] (by decide)),(prev h 13 7 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 68] (by decide)),(up h 112 [111, 104, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 28, 124] (by decide)),(inc h 23 2 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(cycle h [78, 94, 110, 126] (by decide))⟩,⟨(up h 88 [84, 96, 24] (by decide)),(pinD h 62 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(up h 125 [126, 127, 61] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 11 4 (by decide))⟩,(up h 99 [100, 107, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 76] (by decide)),(bitC h 53 1 1 (by decide))⟩,⟨(up h 69 [70, 71, 85] (by decide)),(inc h 29 5 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(inc h 4 5 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [81, 91, 19] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 54 [50, 38, 22] (by decide)),(prev h 17 3 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c03803) (leaf 0x1c23746689d)) (.fork (leaf 0x1ee1e43b837) (leaf 0xfbdf025c))) (.fork (.fork (leaf 0x820f41d82d) (leaf 0x1aa34c2a853)) (.fork (leaf 0x1622bc5588f) (leaf 0x153876)))) (.fork (.fork (.fork (leaf 0x6a0a412805) (leaf 0x1f23d474879)) (.fork (leaf 0x16e25c43817) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0x123896)) (leaf 0x1aa334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x12e07c0c817) (leaf 0x1fa3c4768eb)) (.fork (leaf 0x18e25c47887) (leaf 0x1358ba))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x11c888)) (leaf 0x1f23045c8b5))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0x2023e4788c1)) (.fork (leaf 0x1ca2a452885) (leaf 0x148e8a288))) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0xe75c7250)) (leaf 0x1a233464891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x1ca38c628a5)) (.fork (leaf 0x1fe1fc3d877) (leaf 0x108609264))) (.fork (.fork (leaf 0x9a12422805) (leaf 0x2023f47c8f5)) (leaf 0x1ea2d459835))) (.fork (.fork (.fork (leaf 0x620a413809) (leaf 0x1fa3d4768dd)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x13466127c))) (.fork (.fork (leaf 0xda1a432863) (leaf 0xdc5b1360)) (leaf 0x19e3346584b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1e23b458871)) (.fork (leaf 0x1622444788d) (leaf 0x11e635468))) (.fork (.fork (leaf 0xee15c29817) (leaf 0xc6d8630a)) (leaf 0x1fa3045e8ad))) (.fork (.fork (.fork (leaf 0x7a0d412815) (leaf 0xd212414809)) (.fork (leaf 0x1622a444829) (leaf 0x14b866))) (.fork (.fork (leaf 0x10a16f) (leaf 0xf25dd3b8)) (leaf 0x3d86f0d81ae3184b056))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 11] (by decide)),(up h 110 [112, 102, 78] (by decide))⟩,⟨(up h 59 [60, 27, 123] (by decide)),(inc h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 22] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 87 [88, 85, 71] (by decide)),(pinD h 58 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 2] (by decide)),(up h 124 [122, 116, 60] (by decide))⟩,⟨(up h 75 [67, 91, 11] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 75] (by decide)),(up h 118 [117, 120, 126] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(pinD h 28 1 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 92 [90, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 82 [84, 66, 114] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(inc h 15 6 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(up h 114 [113, 98, 82] (by decide))⟩,⟨(up h 63 [61, 59, 127] (by decide)),(inc h 25 2 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(cycle h [122, 124, 126, 128] (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 4] (by decide)),(up h 126 [122, 118, 110] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(prev h 12 5 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(up h 120 [118, 88, 56] (by decide))⟩,⟨(up h 72 [71, 70, 88] (by decide)),(prev h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 59, 11] (by decide)),(prev h 6 4 (by decide))⟩,(up h 94 [96, 86, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 10] (by decide)),(cycle h [4, 20, 36, 52] (by decide))⟩,⟨(up h 84 [88, 68, 20] (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(bitC h 54 0 4 (by decide)),(prev h 18 7 (by decide))⟩,(low h 107 [108, 111, 99, 123, 75, 43] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1c236464899)) (.fork (leaf 0x3c0400710dc1b028030) (leaf 0xf5de4258))) (.fork (.fork (leaf 0xee0dc19827) (leaf 0xc216410819)) (.fork (leaf 0x1d62ec568ab) (leaf 0x14e86c)))) (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1a62cc4d893) (leaf 0x122e3e272))) (.fork (.fork (leaf 0xf216424819) (leaf 0x121812)) (leaf 0x1fe2fc5d8b7)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0b813) (leaf 0x1f23a4738a9)) (.fork (leaf 0x12622c42883) (leaf 0x1338b6))) (.fork (.fork (leaf 0x107145) (leaf 0x11a884)) (leaf 0x1ee2fc5b8a7))) (.fork (.fork (.fork (leaf 0x2a01c03005209812008) (leaf 0x1fe3ec5f87f)) (.fork (leaf 0x1c629c528a3) (leaf 0x13a66d280))) (.fork (.fork (leaf 0xee19c31827) (leaf 0xdfdb836e)) (leaf 0x1da3346288d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1fe37c6785f)) (.fork (leaf 0x1f21e43a859) (leaf 0xffdf825e))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0x1822e450899)) (.fork (leaf 0x1e2304588ad) (leaf 0x1857032aa)))) (.fork (.fork (.fork (leaf 0x6e0bc14827) (leaf 0x4007c8f61e83a06c0b8)) (.fork (leaf 0x1762744d893) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0x1c21842f851) (leaf 0x124898)) (leaf 0x1ae33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x1320640b815) (leaf 0x1fa3b4668ad)) (.fork (leaf 0x1922a448889) (leaf 0x1368bc))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xbe57523a)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x1620c416829) (leaf 0x73)) (.fork (leaf 0x1ce2dc548a7) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x12a824)) (leaf 0x1b634c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 108 [112, 100, 76] (by decide))⟩,⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(inc h 19 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 59] (by decide)),(cycle h [12, 16, 44, 48] (by decide))⟩,⟨(up h 85 [86, 93, 117] (by decide)),(pinD h 53 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 32 6 (by decide))⟩⟩,⟨⟨(up h 44 [36, 60, 12] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 25, 41] (by decide)),(up h 116 [115, 124, 84] (by decide))⟩,⟨(up h 65 [66, 69, 73] (by decide)),(pinD h 26 1 (by decide))⟩⟩,⟨⟨(bitC h 33 0 3 (by decide)),(pinD h 1 1 (by decide))⟩,(up h 91 [95, 83, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 84] (by decide)),(up h 127 [125, 95, 63] (by decide))⟩,⟨(up h 81 [82, 83, 113] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 51 [49, 59, 19] (by decide)),(prev h 13 5 (by decide))⟩,(up h 102 [98, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 111 [103, 127, 47] (by decide))⟩,⟨(up h 60 [58, 44, 124] (by decide)),(inc h 22 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 88 [86, 96, 120] (by decide)),(inc h 60 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 27] (by decide)),(low h 124 [123, 122, 128, 116, 108, 92] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 112] (by decide)),(pinD h 11 1 (by decide))⟩,(up h 99 [100, 103, 107] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 76] (by decide)),(up h 118 [126, 102, 86] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(pinD h 29 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 4 1 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 88] (by decide)),(forced h 56 0 (by decide))⟩,⟨(up h 83 [84, 91, 115] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1e02403803) (leaf 0x1fa3746d89d)) (.fork (leaf 0xfe1e43b837) (leaf 0xfadee25c))) (.fork (.fork (leaf 0xf60f41d81b) (leaf 0xe21a428849)) (.fork (leaf 0x1da2c45682d) (leaf 0x152874)))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x1f23dc6c8b9)) (.fork (leaf 0x1ae2644b887) (leaf 0x128e4a276))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xd259d338)) (leaf 0x400608be1782e050040)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x1de3ac718cb)) (.fork (leaf 0x3105209411822042882) (leaf 0x110e1a268))) (.fork (.fork (leaf 0x19a1742684b) (leaf 0xb956b2d4)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x15a0f41682b) (leaf 0x2023f4788e1)) (.fork (leaf 0x15a2a452885) (leaf 0x145e84286))) (.fork (.fork (leaf 0xde1b435863) (leaf 0xe5dc4250)) (leaf 0x1c2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40880d) (leaf 0x1ea3b4728e3)) (.fork (leaf 0x1fa1f43a83d) (leaf 0x106605262))) (.fork (.fork (leaf 0x18210418821) (leaf 0x1a2334648c5)) (.fork (leaf 0x16e2cc49833) (leaf 0x2bf)))) (.fork (.fork (.fork (leaf 0x107127) (leaf 0x1fa3ec7a87d)) (.fork (leaf 0x1ba2844e88d) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x1c619431823) (leaf 0xdb5af35c)) (leaf 0x360680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x1601c0200320580a008) (leaf 0x1e23bc58871)) (.fork (leaf 0x19a2b44e88d) (leaf 0x11d633270))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xc4581300)) (leaf 0x1fa2f45d89d))) (.fork (.fork (.fork (leaf 0x7a0d419815) (leaf 0x9a11406805)) (.fork (leaf 0x1622a452829) (leaf 0x14a864))) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0xf15db256)) (leaf 0x1be35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 1, 7] (by decide)),(up h 110 [109, 126, 78] (by decide))⟩,⟨(up h 59 [60, 63, 27] (by decide)),(inc h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 13, 61] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 86 [88, 118, 22] (by decide)),(pinD h 57 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(up h 124 [123, 108, 92] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(inc h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(prev h 9 6 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(up h 117 [119, 113, 101] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 98] (by decide)),(inc h 27 5 (by decide))⟩⟩,⟨⟨(up h 38 [37, 46, 102] (by decide)),(prev h 2 5 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 86] (by decide)),(up h 128 [126, 120, 112] (by decide))⟩,⟨(up h 82 [84, 86, 66] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(up h 53 [54, 55, 49] (by decide)),(inc h 15 3 (by decide))⟩,(up h 104 [103, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 22, 38] (by decide)),(up h 114 [113, 118, 122] (by decide))⟩,⟨(up h 62 [58, 30, 126] (by decide)),(inc h 24 5 (by decide))⟩⟩,⟨⟨(up h 32 [24, 16, 96] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 89 [91, 73, 25] (by decide)),(start h 7 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 3 (by decide)),(up h 126 [125, 122, 62] (by decide))⟩,⟨(up h 78 [80, 70, 110] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [50, 17, 113] (by decide)),(prev h 12 3 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 44] (by decide)),(up h 120 [119, 88, 56] (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(inc h 31 2 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 5 6 (by decide))⟩,(up h 94 [93, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 10] (by decide)),(cycle h [2, 6, 34, 38] (by decide))⟩,⟨(up h 84 [82, 88, 20] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 18 5 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a02402803) (leaf 0x1f637c6d8d3)) (.fork (leaf 0x1ea1e43a835) (leaf 0xf7de83ce))) (.fork (.fork (leaf 0x2d83b03806e0c813016) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1622b4558a5) (leaf 0x1706d95b0)))) (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x1aa2744c895) (leaf 0x125e44274))) (.fork (.fork (leaf 0xf616c2984b) (leaf 0x122814)) (leaf 0x2023045f8b1)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740c815) (leaf 0x1e23a4648a9)) (.fork (leaf 0x14a25442883) (leaf 0x10de14266))) (.fork (.fork (leaf 0xd613c2684b) (leaf 0xb6d662ca)) (leaf 0x3d85f0b816e2c853096))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023fc7e8c1)) (.fork (leaf 0x1c62ac51883) (leaf 0x142854))) (.fork (.fork (leaf 0xf21a432829) (leaf 0xe25bd24e)) (leaf 0x370680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1e03405803) (leaf 0x400708de1b8360680a0)) (.fork (leaf 0xfe1f43d83b) (leaf 0x1035ff260))) (.fork (.fork (leaf 0x27c2f82003f0740d81701e) (leaf 0x1e23a4588a9)) (.fork (leaf 0x1762dc5a8b3) (leaf 0x158880)))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1fe3ec6d8bb)) (.fork (leaf 0x1422744d895) (leaf 0x13065927a))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0xd95ab248)) (leaf 0x19231c43847)))) (.fork (.fork (.fork (.fork (leaf 0x1320640a809) (leaf 0x1fe3c4778e7)) (.fork (leaf 0x13a23445885) (leaf 0x1378be))) (.fork (.fork (leaf 0x1a616c2b853) (leaf 0x11e88c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x1722a4538a5) (leaf 0x1488e0))) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0xeedd63aa)) (leaf 0x1ea35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 4, 34] (by decide)),(up h 109 [111, 105, 125] (by decide))⟩,⟨(up h 58 [60, 26, 122] (by decide)),(prev h 20 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 19, 11, 59, 91] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 82] (by decide)),(prev h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(inc h 33 5 (by decide))⟩⟩,⟨⟨(up h 45 [41, 37, 61] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 74] (by decide)),(up h 116 [120, 100, 84] (by decide))⟩,⟨(up h 66 [65, 74, 82] (by decide)),(inc h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 53] (by decide)),(prev h 1 7 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 123] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(up h 128 [127, 126, 96] (by decide))⟩,⟨(up h 81 [85, 65, 113] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 52 [50, 60, 20] (by decide)),(inc h 14 3 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 1] (by decide)),(low h 112 [111, 110, 108, 104, 128, 80] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(inc h 23 6 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 27, 23, 15, 95] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(up h 89 [90, 91, 93] (by decide)),(pinD h 63 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(up h 125 [127, 109, 93] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(inc h 11 6 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 76] (by decide)),(up h 119 [120, 115, 127] (by decide))⟩,⟨(up h 70 [69, 66, 78] (by decide)),(pinD h 30 1 (by decide))⟩⟩,⟨⟨(up h 41 [43, 45, 105] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [83, 82, 92] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(prev h 17 7 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e09c07807) (leaf 0x1fa3746a89d)) (.fork (leaf 0xf21dc3a869) (leaf 0xfcdf225c))) (.fork (.fork (leaf 0xfa0f41d835) (leaf 0x1ce38c33863)) (.fork (leaf 0x15e2ac5388f) (leaf 0x154878)))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x2023e46c879)) (.fork (leaf 0x1b22644b819) (leaf 0x13c848))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xd4da2246)) (leaf 0x1aa32462885)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x1fa3c4768e5)) (.fork (leaf 0x1922a444887) (leaf 0x113e2026a))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xbbd702de)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0x15a1b41e82d) (leaf 0x54028)) (.fork (leaf 0x3483905a0ac14a28842024) (leaf 0x1458da))) (.fork (.fork (leaf 0x3a83d06e0d81ac2502a) (leaf 0x129822)) (leaf 0x1e234464891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c07807) (leaf 0x1de39c718c7)) (.fork (leaf 0x3f83f87a0ec1b82f03e) (leaf 0x10960b414))) (.fork (.fork (leaf 0xca15426845) (leaf 0xb0559232)) (leaf 0x1ea2d452835))) (.fork (.fork (.fork (leaf 0x1521a414827) (leaf 0x4007e8fa1e83705e07c)) (.fork (leaf 0x17e27c4d88f) (leaf 0x13f84e))) (.fork (.fork (leaf 0xea1b432863) (leaf 0xdd5b3364)) (leaf 0x1d63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x1fa3e47a8d5)) (.fork (leaf 0x340580a012223044010) (leaf 0x11f63746c))) (.fork (.fork (leaf 0xf21642b819) (leaf 0x120810)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x16a0f41a815) (leaf 0x15e23c1780f)) (.fork (leaf 0x3a05c0b015229844028) (leaf 0x14c868))) (.fork (.fork (leaf 0xe21bc34831) (leaf 0xf3de0258)) (leaf 0x1b235c64899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 19, 35] (by decide)),(up h 110 [106, 126, 78] (by decide))⟩,⟨(up h 60 [59, 58, 52] (by decide)),(inc h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 62] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 87 [85, 83, 71] (by decide)),(pinD h 59 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(up h 124 [128, 108, 60] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 10 4 (by decide))⟩,(up h 98 [100, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(up h 118 [120, 114, 126] (by decide))⟩,⟨(up h 68 [67, 84, 100] (by decide)),(inc h 28 4 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(prev h 3 3 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 54, 86] (by decide)),(filled h 19 (by decide))⟩,⟨(low h 82 [81, 86, 90, 66, 114, 18] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(low h 53 [54, 55, 61, 37, 21, 117] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 104 [100, 120, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 15, 71] (by decide)),(up h 115 [113, 119, 99] (by decide))⟩,⟨(low h 63 [61, 59, 55, 47, 31, 127] (by decide)),(prev h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 50] (by decide)),(inc h 0 1 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 52, 84] (by decide)),(low h 126 [125, 128, 122, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 95] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 58] (by decide)),(prev h 12 7 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(up h 122 [124, 126, 106] (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(prev h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 60, 12] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 90] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(low h 84 [83, 88, 92, 68, 116, 20] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 24] (by decide)),(inc h 19 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1f23646a899)) (.fork (leaf 0x3c0400710d81a028030) (leaf 0xf55e3258))) (.fork (.fork (leaf 0x16e0fc1b833) (leaf 0x13225c0c817)) (.fork (leaf 0x1762b4558a3) (leaf 0x168eca29a)))) (.fork (.fork (.fork (leaf 0x7e07c0b80f) (leaf 0x1fa3d46a8b5)) (.fork (leaf 0x1a62cc4b893) (leaf 0x121e3c272))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xcb58f240)) (leaf 0x1822fc5b83f)))) (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x1f23c4748e7)) (.fork (leaf 0x12621c42883) (leaf 0x10ae0e41a))) (.fork (.fork (leaf 0x2883103204c09011421004) (leaf 0xb355f2bc)) (leaf 0x1ee2dc59837))) (.fork (.fork (.fork (leaf 0x2a03403805209812008) (leaf 0x1fe3ec7b87f)) (.fork (leaf 0x1c23045089d) (leaf 0x140850))) (.fork (.fork (leaf 0xee1bc33863) (leaf 0xdf5b724c)) (leaf 0x1da3446688d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404805) (leaf 0x1fe37c6d85f)) (.fork (leaf 0xf21d434859) (leaf 0xfedf625e))) (.fork (.fork (leaf 0x17a0f41a82d) (leaf 0x1ba3344e88d)) (.fork (leaf 0x1822c4568a9) (leaf 0x1558fa)))) (.fork (.fork (.fork (leaf 0x5209c11807) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x17627c4e89b) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x1c21842f859) (leaf 0xd65a5246)) (leaf 0x3883906a0cc18a30842044)))) (.fork (.fork (.fork (.fork (leaf 0x3205c0a809) (leaf 0x1fa3b4728ad)) (.fork (leaf 0x15222442809) (leaf 0x11562326a))) (.fork (.fork (leaf 0xc214426849) (leaf 0x11d80a)) (leaf 0x17e2ec5583b))) (.fork (.fork (.fork (leaf 0x620b414811) (leaf 0x64048)) (.fork (leaf 0x1ce2bc548a7) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe21b43284d) (leaf 0xeadce252)) (leaf 0x1b635c69853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 108 [106, 124, 76] (by decide))⟩,⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(inc h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 91] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 85 [86, 81, 93] (by decide)),(inc h 52 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 31] (by decide)),(up h 122 [126, 106, 90] (by decide))⟩,⟨(up h 73 [75, 89, 105] (by decide)),(inc h 32 4 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(inc h 7 6 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(up h 116 [115, 120, 124] (by decide))⟩,⟨(up h 65 [66, 67, 73] (by decide)),(prev h 25 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 50, 2, 98] (by decide)),(prev h 0 7 (by decide))⟩,(up h 91 [89, 123, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 28, 4, 52, 84] (by decide)),(up h 127 [125, 123, 63] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(inc h 13 4 (by decide))⟩,(up h 102 [104, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 20] (by decide)),(up h 111 [109, 127, 47] (by decide))⟩,⟨(up h 60 [58, 52, 44] (by decide)),(inc h 22 4 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 94] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 88 [86, 84, 96] (by decide)),(pinD h 60 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 3] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 112] (by decide)),(inc h 10 7 (by decide))⟩,(low h 98 [97, 102, 106, 114, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 4] (by decide)),(up h 118 [114, 126, 86] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(inc h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 4 0 (by decide))⟩,(up h 93 [95, 85, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 8] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 83 [84, 87, 115] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(inc h 16 6 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1fa3746d8cd)) (.fork (leaf 0xfe1e43b867) (leaf 0x12e8ac))) (.fork (.fork (leaf 0x7e0f41d81b) (leaf 0xa213424845)) (.fork (leaf 0x1622b45282d) (leaf 0x176ee62a2)))) (.fork (.fork (.fork (leaf 0x6a0a412823) (leaf 0x2023e47b8d9)) (.fork (leaf 0x16e2644b893) (leaf 0x128649276))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xd1d9c336)) (leaf 0x400608be1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3e0640b813) (leaf 0x1da3ac718cb)) (.fork (leaf 0x3104a08c11021441004) (leaf 0x10fe18268))) (.fork (.fork (leaf 0x1961ac2d84b) (leaf 0xb85692d0)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0x7a0b41580d) (leaf 0x2023f47c8e1)) (.fork (leaf 0x16a29451885) (leaf 0x1438d6))) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x1288a0)) (leaf 0x1de37c6788f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1d638c51863)) (.fork (leaf 0x1fa1f43a86d) (leaf 0x105603404))) (.fork (.fork (leaf 0x1821041e831) (leaf 0x1fe3ec5f8bb)) (.fork (leaf 0x1762dc59893) (leaf 0x2bb)))) (.fork (.fork (.fork (leaf 0x24c1981b02e05009c11006) (leaf 0x1fa3ec7a8ed)) (.fork (leaf 0x1422744a88d) (leaf 0x13e84c))) (.fork (.fork (leaf 0x1c619c32863) (leaf 0xdadae24a)) (leaf 0x3a06c0c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640b014) (leaf 0x1e23bc768b1)) (.fork (leaf 0x13a2344280d) (leaf 0x11c63126e))) (.fork (.fork (leaf 0xba15429815) (leaf 0xc3d802fe)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x2642c83903a06c0cc11012) (leaf 0x9211404805)) (.fork (leaf 0x1d22a453829) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0xf0dda256)) (leaf 0x1be35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 110 [109, 102, 126] (by decide))⟩,⟨(up h 59 [60, 63, 51] (by decide)),(pinD h 21 1 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 13] (by decide)),(cycle h [34, 36, 38, 40] (by decide))⟩,⟨(up h 86 [88, 82, 22] (by decide)),(inc h 56 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 26] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 9 5 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 15] (by decide)),(up h 117 [118, 113, 101] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 98, 2] (by decide)),(inc h 27 3 (by decide))⟩⟩,⟨⟨(up h 37 [45, 53, 101] (by decide)),(prev h 2 3 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 6] (by decide)),(up h 128 [126, 124, 112] (by decide))⟩,⟨(up h 82 [81, 90, 66] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 103 [111, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 113 [117, 81, 49] (by decide))⟩,⟨(up h 62 [58, 54, 126] (by decide)),(prev h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [30, 24, 96] (by decide)),(cycle h [93, 95, 125, 127] (by decide))⟩,⟨(up h 89 [91, 93, 73] (by decide)),(start h 5 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [20, 17, 23, 27, 3, 51] (by decide)),(up h 126 [125, 122, 118] (by decide))⟩,⟨(up h 78 [80, 74, 70] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(up h 49 [50, 51, 113] (by decide)),(inc h 12 2 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 28, 44, 76] (by decide)),(up h 120 [119, 118, 88] (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 30 7 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(prev h 5 5 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 25 [27, 29, 17, 9, 57, 89] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 84 [83, 116, 20] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 18 4 (by decide))⟩,(up h 107 [105, 111, 99] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1ba36c6989b)) (.fork (leaf 0xf21d432835) (leaf 0xf75e73cc))) (.fork (.fork (leaf 0x16e0fc1b817) (leaf 0x15229c14827)) (.fork (leaf 0x1762ac4582b) (leaf 0x16fed829e)))) (.fork (.fork (.fork (leaf 0x14210410819) (leaf 0x1f23dc5b877)) (.fork (leaf 0x13a2644a885) (leaf 0x124e42482))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0xced96242)) (leaf 0x1822fc5c8a1)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x1f23c4748c9)) (.fork (leaf 0x14624c41803) (leaf 0x10d613266))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xb5d642c6)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x1c629c51883) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0xe21a432849) (leaf 0x12789e)) (leaf 0x3b06e0d019a3284604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002403004) (leaf 0x1c237450861)) (.fork (leaf 0xfe1f43d86b) (leaf 0x1025fd260))) (.fork (.fork (leaf 0xfe0fc1b81f) (leaf 0x1622b4548a5)) (.fork (leaf 0x3603c0588ae1582a048030) (leaf 0x18c7112ae)))) (.fork (.fork (.fork (leaf 0x14e0a413807) (leaf 0x1fa3ec6d8bb)) (.fork (leaf 0x1b62744d81b) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x1c21842c851) (leaf 0xd8daa248)) (leaf 0x1ce32463887)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c815) (leaf 0x1161ed)) (.fork (leaf 0x15626c4788b) (leaf 0x118e2a26c))) (.fork (.fork (leaf 0x1a616c2a853) (leaf 0xc157b2f4)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x1ce2dc53827) (leaf 0x1546a128e))) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0xeddd4254)) (leaf 0x1ba35469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(up h 109 [110, 105, 77] (by decide))⟩,⟨(up h 58 [60, 50, 26] (by decide)),(prev h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 11, 91] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 85 [93, 69, 21] (by decide)),(inc h 54 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 80] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(prev h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(inc h 8 6 (by decide))⟩,(up h 96 [95, 92, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(up h 116 [120, 124, 100] (by decide))⟩,⟨(up h 65 [73, 81, 1] (by decide)),(inc h 26 5 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(prev h 1 5 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 81 [83, 65, 113] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(pinD h 14 1 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 2, 8, 20, 36, 68] (by decide)),(up h 112 [110, 80, 48] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(inc h 23 4 (by decide))⟩⟩,⟨⟨(up h 31 [27, 15, 63] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(low h 88 [87, 86, 84, 72, 120, 24] (by decide)),(inc h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 83] (by decide)),(up h 125 [126, 109, 93] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [44, 40, 112] (by decide)),(inc h 11 5 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 76] (by decide)),(bitC h 53 1 4 (by decide))⟩,⟨(up h 69 [71, 77, 85] (by decide)),(inc h 29 7 (by decide))⟩⟩,⟨⟨(up h 41 [42, 45, 105] (by decide)),(prev h 4 7 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 83 [91, 115, 19] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 17 5 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e05c07807) (leaf 0x1fa3746a8cd)) (.fork (leaf 0xfe1dc2b837) (leaf 0xfc5f125c))) (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x1b634c2d853)) (.fork (leaf 0x17e2c45788f) (leaf 0x17def42a6)))) (.fork (.fork (.fork (leaf 0xca0a412805) (leaf 0x1f23d46c879)) (.fork (leaf 0x13225c4a819) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xd45a1246)) (leaf 0x19a32462885)))) (.fork (.fork (.fork (.fork (leaf 0xae0640b807) (leaf 0x1fa3b4758ad)) (.fork (leaf 0x3185309611021c41006) (leaf 0x11361f26a))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0xbb56f238)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0xda0f41680d) (leaf 0x42004)) (.fork (leaf 0x1ca2d4568a5) (leaf 0x149e8c288))) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0xe7dc8250)) (leaf 0x1e2384688c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e04407807) (leaf 0x1ee3a4738e3)) (.fork (leaf 0xfe1dc3783f) (leaf 0x108e0a412))) (.fork (.fork (leaf 0xca12422805) (leaf 0x119802)) (leaf 0x1ea2e45a835))) (.fork (.fork (.fork (leaf 0xd20a413809) (leaf 0x3f47d0f41d83705e07c)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x134e6227c))) (.fork (.fork (leaf 0xd219431845) (leaf 0xdcdb2362)) (leaf 0x1b63346584b)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x400788ee1d83a0680b0)) (.fork (leaf 0x1622844888f) (leaf 0x11ee3646a))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xc7d8830e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x16a0f41a825) (leaf 0x12223c0880f)) (.fork (leaf 0x1d22a444829) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x12c8a8)) (leaf 0x1f23846c8d7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 19] (by decide)),(up h 110 [106, 102, 126] (by decide))⟩,⟨(up h 59 [63, 43, 27] (by decide)),(inc h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 22] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 87 [88, 95, 71] (by decide)),(inc h 58 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 2, 50] (by decide)),(up h 124 [122, 108, 60] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 10 3 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 43] (by decide)),(up h 118 [117, 126, 86] (by decide))⟩,⟨(low h 67 [68, 65, 75, 83, 99, 3] (by decide)),(inc h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(inc h 3 2 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 54] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 82 [86, 90, 114] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(inc h 15 7 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [8, 3, 71] (by decide)),(up h 115 [116, 113, 123] (by decide))⟩,⟨(up h 63 [59, 55, 31] (by decide)),(prev h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(pinD h 0 0 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 52] (by decide)),(low h 126 [125, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 34] (by decide)),(prev h 12 6 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(low h 120 [119, 118, 116, 128, 104, 88] (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(prev h 31 5 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(prev h 6 6 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 90] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 84 [68, 116, 20] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(pinD h 19 1 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1f23846c859)) (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x12d82a))) (.fork (.fork (leaf 0xee0dc19817) (leaf 0x13a26c0e81b)) (.fork (leaf 0x1762bc5582b) (leaf 0x16c6d129c)))) (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0x1fe3e47b877)) (.fork (leaf 0x2c84d09612824c41012) (leaf 0x13a844))) (.fork (.fork (leaf 0xbe1742d853) (leaf 0xccd92242)) (leaf 0x37c3f85f8ba16c2b84f03e)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0x1e23a4728c9)) (.fork (leaf 0x11621441803) (leaf 0x10c611266))) (.fork (.fork (leaf 0x10c145) (leaf 0xb4561234)) (leaf 0x1ee2fc5b837))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x1c62cc528a3) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xe21a433849) (leaf 0xe05b9370)) (leaf 0x19a3144684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206408809) (leaf 0x1141df)) (.fork (leaf 0x3e0400790ec1a02c038) (leaf 0x130830))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x1822c454891) (leaf 0x1887092ac)))) (.fork (.fork (.fork (leaf 0x6e0a413807) (leaf 0x1fe3f47d8db)) (.fork (leaf 0x1762744d88b) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xc21742c851) (leaf 0xd7da8248)) (leaf 0x19e32463847)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c817) (leaf 0x1fa3b45686d)) (.fork (leaf 0x15226444809) (leaf 0x116e2626c))) (.fork (.fork (leaf 0xe218428849) (leaf 0xbf57723a)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0x7c078)) (.fork (leaf 0x1ce2a453887) (leaf 0x1478de))) (.fork (.fork (leaf 0xe21b42682d) (leaf 0xec5d1254)) (leaf 0x1ea3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 108 [112, 124, 44] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 20 0 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 59] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(up h 85 [87, 93, 21] (by decide)),(inc h 53 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(low h 73 [74, 75, 77, 65, 89, 9] (by decide)),(pinD h 33 0 (by decide))⟩⟩,⟨⟨(up h 45 [46, 47, 41] (by decide)),(inc h 8 2 (by decide))⟩,(low h 95 [93, 91, 87, 79, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(up h 116 [114, 120, 100] (by decide))⟩,⟨(up h 65 [66, 69, 1] (by decide)),(inc h 26 3 (by decide))⟩⟩,⟨⟨(bitC h 33 0 5 (by decide)),(inc h 1 2 (by decide))⟩,(up h 91 [95, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 89, 113] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 13 6 (by decide))⟩,(up h 102 [98, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 36] (by decide)),(bitC h 46 1 3 (by decide))⟩,⟨(low h 60 [59, 64, 52, 44, 28, 124] (by decide)),(pinD h 23 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 88 [84, 96, 72] (by decide)),(inc h 61 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 3] (by decide)),(up h 125 [126, 127, 109] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 40] (by decide)),(inc h 11 3 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 76] (by decide)),(up h 118 [126, 86, 54] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 29 3 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(inc h 4 3 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 83 [84, 67, 115] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(inc h 17 2 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c04807) (leaf 0x1c23746a89d)) (.fork (leaf 0xf21dc33837) (leaf 0xfb5ef25c))) (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xc21742884d)) (.fork (leaf 0x1da2b44682d) (leaf 0x17a6ed2a4)))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1f23dc5c879)) (.fork (leaf 0x16e25c49817) (leaf 0x12964b276))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xd2d9e33a)) (leaf 0x3045f0bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0c817) (leaf 0x1f63ac718cb)) (.fork (leaf 0x14e23c43883) (leaf 0x111e1c268))) (.fork (.fork (leaf 0x19a17426845) (leaf 0xba56d2d8)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x7a0c41680d) (leaf 0x2023f4708c1)) (.fork (leaf 0x16a2a452885) (leaf 0x144858))) (.fork (.fork (leaf 0xf61bc35863) (leaf 0xe65c5250)) (leaf 0x1c2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x1da394718a5)) (.fork (leaf 0x1fa1f42e83d) (leaf 0x107607262))) (.fork (.fork (leaf 0xaa13424845) (leaf 0x1fa3b46e8cd)) (leaf 0x1ea2d459895))) (.fork (.fork (.fork (leaf 0x5209c12809) (leaf 0x1fa3ec6e87d)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0xdbdb035e)) (leaf 0x1b633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x1e23b4688b1)) (.fork (leaf 0x11518d) (leaf 0x11de34466))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xc5d84306)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x16a0f41a833) (leaf 0xb21240c809)) (.fork (leaf 0x1722c454829) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0xf1ddc256)) (leaf 0x1ae34c63897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 19] (by decide)),(up h 110 [112, 106, 78] (by decide))⟩,⟨(up h 59 [60, 51, 27] (by decide)),(inc h 21 4 (by decide))⟩⟩,⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(cycle h [38, 40, 46, 48] (by decide))⟩,⟨(up h 86 [70, 118, 22] (by decide)),(inc h 57 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(up h 124 [123, 92, 60] (by decide))⟩,⟨(up h 75 [73, 91, 11] (by decide)),(inc h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 9 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 27] (by decide)),(up h 117 [113, 125, 101] (by decide))⟩,⟨(up h 67 [65, 71, 83] (by decide)),(inc h 27 7 (by decide))⟩⟩,⟨⟨(up h 38 [34, 46, 102] (by decide)),(prev h 2 7 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 6] (by decide)),(up h 128 [126, 112, 96] (by decide))⟩,⟨(up h 82 [84, 90, 66] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 15 4 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(up h 114 [113, 118, 82] (by decide))⟩,⟨(up h 62 [46, 30, 126] (by decide)),(inc h 24 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 42] (by decide)),(cycle h [102, 110, 118, 126] (by decide))⟩,(up h 90 [89, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 4] (by decide)),(up h 126 [125, 110, 62] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(prev h 12 4 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(up h 120 [118, 104, 88] (by decide))⟩,⟨(bitC h 5 1 4 (by decide)),(prev h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 6 2 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 90] (by decide)),(cycle h [4, 12, 36, 44] (by decide))⟩,⟨(up h 84 [88, 92, 20] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(inc h 18 6 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03404805) (leaf 0x1f636c698cb)) (.fork (leaf 0xfa1d42a835) (leaf 0xf85e93d0))) (.fork (.fork (leaf 0x2d83b03e0700dc19026) (leaf 0x7a0ec1a833)) (.fork (leaf 0x1da2c4568ab) (leaf 0x1736df2a0)))) (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0x1aa2744a885) (leaf 0x126e46274))) (.fork (.fork (leaf 0x3683d05e0b816c2501a) (leaf 0xd0599244)) (leaf 0x1822e4588a1)))) (.fork (.fork (.fork (.fork (leaf 0xaa0640a805) (leaf 0x1f23a464869)) (.fork (leaf 0x3105209411822042804) (leaf 0x10e615266))) (.fork (.fork (leaf 0xb61342580b) (leaf 0x11b886)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xd60b41580b) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x15a2a4528a3) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xf21c434849) (leaf 0xe35bf24e)) (leaf 0x3b06e0d019a3286208c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9603c0680b) (leaf 0x1d639471863)) (.fork (leaf 0xfe1ec2d83b) (leaf 0x131832))) (.fork (.fork (leaf 0x10ca17) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x16e2d459833) (leaf 0x2b3)))) (.fork (.fork (.fork (leaf 0x14e0dc17827) (leaf 0x10f1fb)) (.fork (leaf 0x1ba2844e89b) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0xd9dac248)) (leaf 0x1a232463889)))) (.fork (.fork (.fork (.fork (leaf 0x1321640c809) (leaf 0x1fe3bc7386f)) (.fork (leaf 0x13a24446885) (leaf 0x11a62d26e))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xc257d23c)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0x1201c02803)) (.fork (leaf 0x1622a453889) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x12b8a6)) (leaf 0x1be3646b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 34] (by decide)),(up h 109 [105, 101, 125] (by decide))⟩,⟨(up h 58 [62, 42, 26] (by decide)),(prev h 20 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 59, 91] (by decide)),(cycle h [25, 26, 29, 30] (by decide))⟩,⟨(up h 86 [85, 88, 118] (by decide)),(inc h 55 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 74 [78, 66, 106] (by decide)),(inc h 33 7 (by decide))⟩⟩,⟨⟨(low h 45 [46, 47, 37, 61, 13, 109] (by decide)),(inc h 9 2 (by decide))⟩,(up h 96 [92, 88, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 42] (by decide)),(up h 116 [124, 100, 52] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 5] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 53] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 82 [81, 84, 86] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(inc h 14 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 70] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 37] (by decide)),(up h 113 [114, 117, 49] (by decide))⟩,⟨(up h 61 [63, 45, 29] (by decide)),(pinD h 24 0 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(up h 89 [90, 91, 25] (by decide)),(start h 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [23, 27, 83] (by decide)),(bitC h 60 1 1 (by decide))⟩,⟨(up h 78 [77, 80, 110] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 11 7 (by decide))⟩,(up h 100 [99, 104, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 44, 76] (by decide)),(up h 119 [115, 127, 55] (by decide))⟩,⟨(up h 70 [72, 66, 78] (by decide)),(inc h 30 3 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 5 2 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 84 [83, 88, 68] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 18 1 (by decide))⟩,(up h 107 [108, 105, 111] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x3202403805) (leaf 0x1fa3746685d)) (.fork (leaf 0x1f21e43b875) (leaf 0x12f82e))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0x15229444885)) (.fork (leaf 0x3b85f0b015e2a85302e) (leaf 0x1816fb2a8)))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1b22644a819) (leaf 0x12be50278))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xd55a3246)) (leaf 0x19231442845)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c0c817) (leaf 0x1fa3c4768ad)) (.fork (leaf 0x15226444885) (leaf 0x11462126a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xbc5712e0)) (leaf 0x17e2ec598ab))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0x5d03a)) (.fork (leaf 0x15e2a4538a3) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xe21b43584d) (leaf 0xe8dca252)) (leaf 0x1151d1))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e13c07807) (leaf 0x1ee39c718c7)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x109e0c416))) (.fork (.fork (leaf 0xca13422805) (leaf 0xb155b2b4)) (leaf 0x3d05e0b816a2c852094))) (.fork (.fork (.fork (leaf 0x1520c414809) (leaf 0x4007e8fa1e83b06e07c)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xea19431845) (leaf 0x12689c)) (leaf 0x1da344668cb)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0x1fa3e47a875)) (.fork (leaf 0x1a626c4a893) (leaf 0x11fe3846e))) (.fork (.fork (leaf 0xc21642a819) (leaf 0xc958b240)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x16a0d412815) (leaf 0x3205c0a813)) (.fork (leaf 0x3a05c0b015229852028) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xe21bc28831) (leaf 0xf45e1258)) (leaf 0x1c23646a8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 12] (by decide)),(up h 110 [102, 126, 46] (by decide))⟩,⟨(up h 60 [59, 58, 124] (by decide)),(pinD h 22 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(low h 87 [88, 85, 83, 95, 119, 23] (by decide)),(inc h 59 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(inc h 10 5 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 43, 75] (by decide)),(up h 118 [120, 126, 86] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(prev h 3 4 (by decide))⟩,(up h 93 [95, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 83 [84, 81, 87] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 16 2 (by decide))⟩,(bitC h 39 1 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 39, 71] (by decide)),(up h 115 [113, 123, 99] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(prev h 0 3 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩⟩,⟨⟨⟨(up h 20 [24, 4, 84] (by decide)),(low h 126 [125, 128, 122, 118, 110, 62] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(pinD h 13 1 (by decide))⟩,(up h 102 [101, 104, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(up h 122 [124, 126, 58] (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(prev h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 12] (by decide)),(inc h 7 2 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 10, 90] (by decide)),(cycle h [9, 10, 11, 12] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 116, 20] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 19 4 (by decide))⟩,(up h 108 [106, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x1b235464899)) (.fork (leaf 0xe21a428831) (leaf 0xf4de23c2))) (.fork (.fork (leaf 0x7e0dc19817) (leaf 0x13a2540e815)) (.fork (leaf 0x1762bc568ab) (leaf 0x14d8ea)))) (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0x1fa3d4728b5)) (.fork (leaf 0x1a626c4b893) (leaf 0x12163b272))) (.fork (.fork (leaf 0xc216424819) (leaf 0xcad8e240)) (leaf 0x1fe3045f8b7)))) (.fork (.fork (.fork (.fork (leaf 0xa605c0a813) (leaf 0x3d8770e81ce31853066)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x10ae0e264))) (.fork (.fork (leaf 0x2883103205409011421004) (leaf 0xb2d5e2ba)) (leaf 0x1ee2fc5b8b3))) (.fork (.fork (.fork (leaf 0x2a0340380600a413008) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x1822844e891) (leaf 0x13866927e))) (.fork (.fork (leaf 0xd219c31827) (leaf 0xdedb636a)) (leaf 0x1da344668c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3204404805) (leaf 0x1fe3846f8d7)) (.fork (leaf 0x1f21e43b859) (leaf 0xfe5f525e))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0x1d232454889)) (.fork (leaf 0x1e2304588af) (leaf 0x15587a)))) (.fork (.fork (.fork (leaf 0x6e0a413823) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x12ce52278))) (.fork (.fork (leaf 0xc217c2c851) (leaf 0xd5da4346)) (leaf 0x19a31442845)))) (.fork (.fork (.fork (.fork (leaf 0x420640b815) (leaf 0x1fa3b4728cd)) (.fork (leaf 0x1922a444885) (leaf 0x114e22442))) (.fork (.fork (leaf 0xe21842884f) (leaf 0xbdd742e6)) (leaf 0x1f62fc5d8ab))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xc3)) (.fork (leaf 0x16e2bc548a7) (leaf 0x1468dc))) (.fork (.fork (leaf 0xfa1c436865) (leaf 0xea5cd252)) (leaf 0x1aa34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(up h 108 [106, 100, 76] (by decide))⟩,⟨(up h 56 [52, 40, 24] (by decide)),(prev h 19 5 (by decide))⟩⟩,⟨⟨(up h 27 [25, 31, 11] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 85 [86, 87, 93] (by decide)),(pinD h 52 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(up h 122 [126, 114, 90] (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(inc h 32 3 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(inc h 7 5 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [10, 11, 41] (by decide)),(low h 115 [116, 119, 123, 99, 83, 51] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 25 7 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 42, 50, 2, 98] (by decide)),(prev h 0 6 (by decide))⟩,(up h 91 [89, 95, 123] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 24, 28, 4, 52, 84] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 80 [78, 72, 96] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(prev h 13 3 (by decide))⟩,(up h 102 [104, 98, 118] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 8, 12] (by decide)),(up h 111 [112, 107, 127] (by decide))⟩,⟨(up h 60 [59, 44, 124] (by decide)),(inc h 22 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(cycle h [68, 84, 100, 116] (by decide))⟩,⟨(up h 88 [87, 96, 120] (by decide)),(pinD h 60 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 27] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 40] (by decide)),(prev h 10 6 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 16] (by decide)),(up h 118 [114, 126, 102] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 28 6 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(prev h 3 7 (by decide))⟩,(up h 93 [95, 85, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 83 [84, 87, 91] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 16 5 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x1c23746d89d)) (.fork (leaf 0x108175) (leaf 0xf95eb3d4))) (.fork (.fork (leaf 0x7e0f41d82b) (leaf 0xfe1dc1f837)) (.fork (leaf 0x1da2c4568a5) (leaf 0x151872)))) (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1f23dc7a879)) (.fork (leaf 0x13225c49887) (leaf 0x13b8c6))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xd1d9c244)) (leaf 0x400608bc1702c050040)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x1f63b4758e3)) (.fork (leaf 0x3105208c11021441004) (leaf 0x10f617268))) (.fork (.fork (leaf 0x1961342580b) (leaf 0xb8569236)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0x7a0c41682b) (leaf 0x2023f47c8f1)) (.fork (leaf 0x15a29451885) (leaf 0x143856))) (.fork (.fork (leaf 0xe21a424829) (leaf 0x128820)) (leaf 0x1de33c6388f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2282502a03403005802) (leaf 0x1ce38c51863)) (.fork (leaf 0x1fa1f43d875) (leaf 0x105603262))) (.fork (.fork (leaf 0x1821041f821) (leaf 0x1fa3ec5e8bb)) (.fork (leaf 0x1762dc598a3) (leaf 0x2b9)))) (.fork (.fork (.fork (leaf 0x24c2983303605c09c11006) (leaf 0x2023f47d8dd)) (.fork (leaf 0x1ba2744d88d) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x12589a)) (leaf 0x3a06c0d019231844048)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380320580a008) (leaf 0x114a27)) (.fork (leaf 0x19a27446885) (leaf 0x11be3026e))) (.fork (.fork (leaf 0xea1742a853) (leaf 0xc3d8023c)) (leaf 0x1fa2f45d8b5))) (.fork (.fork (.fork (leaf 0x6e0cc11813) (leaf 0x5209404805)) (.fork (leaf 0x1d22a453889) (leaf 0x157ea854e))) (.fork (.fork (leaf 0x1de1c437867) (leaf 0xf05d93b0)) (leaf 0x1b235c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 110 [109, 112, 78] (by decide))⟩,⟨(bitC h 57 0 3 (by decide)),(prev h 20 7 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 21] (by decide)),(cycle h [27, 31, 59, 63] (by decide))⟩,⟨(up h 86 [88, 82, 118] (by decide)),(pinD h 56 0 (by decide))⟩⟩⟩,⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(up h 124 [123, 122, 60] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(pinD h 34 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 9 5 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(up h 117 [118, 113, 125] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 27 2 (by decide))⟩⟩,⟨⟨(up h 37 [38, 5, 101] (by decide)),(inc h 2 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 30] (by decide)),(up h 128 [126, 124, 120] (by decide))⟩,⟨(up h 82 [81, 86, 66] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 103 [99, 119, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 5 [6, 1, 13, 21, 37, 69] (by decide)),(up h 113 [115, 81, 49] (by decide))⟩,⟨(up h 62 [61, 58, 126] (by decide)),(inc h 24 3 (by decide))⟩⟩,⟨⟨(up h 32 [31, 16, 96] (by decide)),(cycle h [93, 94, 125, 126] (by decide))⟩,⟨(up h 89 [91, 93, 81] (by decide)),(start h 4 (by decide))⟩⟩⟩,⟨⟨⟨(low h 19 [17, 23, 27, 3, 51, 83] (by decide)),(up h 126 [125, 128, 110] (by decide))⟩,⟨(up h 78 [77, 70, 110] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(pinD h 12 1 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 4, 28, 44, 76] (by decide)),(conC h 9 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 30 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 58] (by decide)),(inc h 5 5 (by decide))⟩,(up h 94 [93, 90, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 17, 9] (by decide)),(cycle h [2, 4, 18, 20] (by decide))⟩,⟨(up h 84 [83, 68, 116] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(prev h 18 3 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1f63746d8d3)) (.fork (leaf 0xfa1e43a835) (leaf 0xf75e725a))) (.fork (.fork (leaf 0x7e0dc13817) (leaf 0x7a0d416825)) (.fork (leaf 0x1d62ec5588b) (leaf 0x14f8ee)))) (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0x16a2744a893) (leaf 0x124e42274))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0xce595242)) (leaf 0x1822fc5c8b1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a813) (leaf 0x1d2394648a9)) (.fork (leaf 0x14621441803) (leaf 0x10ce12422))) (.fork (.fork (leaf 0x1921a424809) (leaf 0xb55632c4)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x1c62cc538a3) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xf21c434865) (leaf 0x12781e)) (leaf 0x3b06e0cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x1121240c809) (leaf 0x1c237468861)) (.fork (leaf 0x2003c8760e81a02c038) (leaf 0x101dfc260))) (.fork (.fork (leaf 0xfe0fc1b82f) (leaf 0x202384608a1)) (.fork (leaf 0x1e230458891) (leaf 0x1578fe)))) (.fork (.fork (.fork (leaf 0xce0a413807) (leaf 0x1fa3ec758bb)) (.fork (leaf 0x1762744d81b) (leaf 0x12f65727a))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0xd85a9350)) (leaf 0x1ae32463847)))) (.fork (.fork (.fork (.fork (leaf 0x420640a809) (leaf 0x1131ed)) (.fork (leaf 0x19623c45883) (leaf 0x11862926c))) (.fork (.fork (leaf 0x1a615c2a853) (leaf 0xc0d7a2f2)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0x670ae13c24045086)) (.fork (leaf 0x16e29c43827) (leaf 0x153ea053e))) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0xed5d3254)) (leaf 0x1ea3746a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(up h 109 [110, 105, 125] (by decide))⟩,⟨(up h 58 [60, 62, 26] (by decide)),(inc h 20 3 (by decide))⟩⟩,⟨⟨(up h 27 [31, 19, 11] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 85 [93, 69, 117] (by decide)),(pinD h 54 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 33 3 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(inc h 8 5 (by decide))⟩,(up h 96 [95, 92, 88] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 12, 26] (by decide)),(up h 116 [114, 100, 84] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(prev h 26 4 (by decide))⟩⟩,⟨⟨(up h 36 [52, 4, 100] (by decide)),(prev h 1 4 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 81 [83, 89, 113] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(pinD h 14 0 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 36, 68] (by decide)),(up h 112 [110, 104, 48] (by decide))⟩,⟨(low h 60 [59, 58, 64, 52, 44, 28] (by decide)),(inc h 23 3 (by decide))⟩⟩,⟨⟨(up h 31 [27, 23, 63] (by decide)),(cycle h [80, 96, 112, 128] (by decide))⟩,⟨(up h 88 [96, 72, 120] (by decide)),(pinD h 62 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 3, 51] (by decide)),(up h 125 [126, 117, 93] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(prev h 11 4 (by decide))⟩,(up h 99 [100, 107, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 16, 4] (by decide)),(bitC h 53 1 3 (by decide))⟩,⟨(up h 69 [71, 65, 101] (by decide)),(inc h 29 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 43, 105] (by decide)),(prev h 4 6 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 83 [91, 67, 19] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 17 4 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4e03c03803) (leaf 0x1fa3846e89d)) (.fork (leaf 0xfe1dc33837) (leaf 0xfbdf03de))) (.fork (.fork (leaf 0xfa1041e83b) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1622bc5388f) (leaf 0x1538f6)))) (.fork (.fork (.fork (leaf 0xca0d414825) (leaf 0x1f23d46c8b9)) (.fork (leaf 0x1ae2dc4b817) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xd3da0246)) (leaf 0x1ca334648c5)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b807) (leaf 0x1fa3b4758cd)) (.fork (leaf 0x18e29c47887) (leaf 0x112e1e26a))) (.fork (.fork (leaf 0x3303605c09a1282200c) (leaf 0xbad6e238)) (leaf 0x1f22e45a8a9))) (.fork (.fork (.fork (leaf 0x15a0f416825) (leaf 0x2023e4708c1)) (.fork (leaf 0x16a2b452885) (leaf 0x14968b288))) (.fork (.fork (leaf 0xf61ac3184b) (leaf 0xe75c738c)) (leaf 0x1a233464851))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x3d0760e81ca31052064)) (.fork (leaf 0xfe1dc3785f) (leaf 0x108e0a264))) (.fork (.fork (leaf 0x18a13424845) (leaf 0x2023fc7c8f7)) (leaf 0x1722d452835))) (.fork (.fork (.fork (leaf 0xd20c414827) (leaf 0x4007e8f41d83705e07c)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1346614c0))) (.fork (.fork (leaf 0xea1a432863) (leaf 0xdcdb224a)) (leaf 0x1b63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d80b) (leaf 0x1e234458871)) (.fork (leaf 0x14224447889) (leaf 0x11ee36270))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xc758730c)) (leaf 0x1fa3045e89d))) (.fork (.fork (.fork (leaf 0xea0f41a825) (leaf 0x11e22c0780b)) (.fork (leaf 0x1d22c454829) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xe21bc36869) (leaf 0x12c828)) (leaf 0x1c23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [1, 7, 19] (by decide)),(up h 110 [112, 126, 78] (by decide))⟩,⟨(up h 59 [63, 51, 27] (by decide)),(prev h 21 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 62] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 87 [88, 83, 71] (by decide)),(pinD h 58 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 26, 50] (by decide)),(up h 124 [122, 108, 92] (by decide))⟩,⟨(up h 75 [91, 107, 11] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 10 2 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 27] (by decide)),(up h 118 [117, 126, 102] (by decide))⟩,⟨(up h 67 [71, 83, 99] (by decide)),(inc h 28 2 (by decide))⟩⟩,⟨⟨(low h 38 [37, 34, 46, 54, 6, 102] (by decide)),(inc h 3 1 (by decide))⟩,(up h 92 [90, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [18, 30, 86] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(up h 82 [86, 90, 66] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(up h 53 [49, 61, 37] (by decide)),(prev h 15 6 (by decide))⟩,(up h 104 [102, 100, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩,⟨(up h 63 [59, 55, 47] (by decide)),(inc h 25 3 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,(up h 90 [92, 82, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 24, 52] (by decide)),(low h 126 [128, 122, 118, 110, 94, 62] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 12 6 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [5, 29, 77] (by decide)),(up h 120 [104, 88, 56] (by decide))⟩,⟨(up h 72 [71, 68, 80] (by decide)),(inc h 31 5 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(prev h 6 5 (by decide))⟩,(up h 94 [96, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 18, 58] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 84 [88, 116, 20] (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 54, 52] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 108 [107, 112, 100] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1f23846c899)) (.fork (leaf 0x3c03886e0d81a028030) (leaf 0xf5de43c6))) (.fork (.fork (leaf 0x16e0dc19827) (leaf 0x14226410819)) (.fork (leaf 0x1762b45582b) (leaf 0x14e8ec)))) (.fork (.fork (.fork (leaf 0xc20840f819) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0x1a62cc49883) (leaf 0x12363f272))) (.fork (.fork (leaf 0x1b216424819) (leaf 0x121892)) (leaf 0x1fe2fc5d83f)))) (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x1d239c648a9)) (.fork (leaf 0x14622c42883) (leaf 0x10be10266))) (.fork (.fork (leaf 0x109145) (leaf 0xb3d60234)) (leaf 0x17e2dc53837))) (.fork (.fork (.fork (leaf 0x1a01c03005209812008) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x1c62ac528a3) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xf21c434867) (leaf 0xe05b924c)) (leaf 0x1da3346284d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5206408809) (leaf 0x3bc3806f8da1ac3384f05e)) (.fork (leaf 0x3e0400790e81a02c038) (leaf 0x1005f925e))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0x1f23645c899)) (.fork (leaf 0x1822c456831) (leaf 0x15687c)))) (.fork (.fork (.fork (leaf 0xce0bc14827) (leaf 0x1fe3f47d8eb)) (.fork (leaf 0x13a26c4981b) (leaf 0x12de54278))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0xd75a7248)) (leaf 0x1ce33c648c7)))) (.fork (.fork (.fork (.fork (leaf 0x420640b809) (leaf 0x1fa3b46686d)) (.fork (leaf 0x1922a44c889) (leaf 0x11662526c))) (.fork (.fork (leaf 0xc214426811) (leaf 0xbed7623a)) (leaf 0x1f62ec5589b))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xf3)) (.fork (leaf 0x16e2a453827) (leaf 0x14785e))) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x12a8a4)) (leaf 0x1ba3646a8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 108 [112, 124, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 40, 24, 120] (by decide)),(prev h 19 7 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 91] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(up h 85 [86, 93, 21] (by decide)),(pinD h 53 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [15, 12, 48] (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 73 [65, 89, 105] (by decide)),(inc h 32 7 (by decide))⟩⟩,⟨⟨(up h 44 [36, 12, 108] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(up h 116 [115, 100, 84] (by decide))⟩,⟨(up h 65 [66, 69, 81] (by decide)),(inc h 26 2 (by decide))⟩⟩,⟨⟨(bitC h 33 0 4 (by decide)),(inc h 1 1 (by decide))⟩,(up h 91 [95, 83, 27] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 4, 52] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(up h 81 [82, 85, 113] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 13 6 (by decide))⟩,(up h 102 [98, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [8, 12, 20] (by decide)),(low h 111 [112, 109, 107, 103, 79, 47] (by decide))⟩,⟨(low h 60 [58, 64, 52, 44, 28, 124] (by decide)),(inc h 22 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 88 [86, 96, 24] (by decide)),(pinD h 61 0 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 23, 51] (by decide)),(up h 125 [126, 127, 117] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(inc h 11 2 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 16, 4] (by decide)),(up h 118 [126, 102, 54] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(inc h 29 2 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 8] (by decide)),(inc h 4 2 (by decide))⟩,(up h 93 [85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 83 [84, 91, 19] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x1fa3846e8d5)) (.fork (leaf 0x1ee1fc3c877) (leaf 0xfadee3da))) (.fork (.fork (leaf 0x1761ec1e83b) (leaf 0x19a32c2684b)) (.fork (leaf 0x1da2b45282d) (leaf 0x1528f4)))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x1f23dc6c879)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x128e4a492))) (.fork (.fork (leaf 0x1ba1842e84d) (leaf 0xd2d9e244)) (leaf 0x400608be1782e058040)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b813) (leaf 0x1de3ac718ab)) (.fork (leaf 0x12e23c44887) (leaf 0x11161b268))) (.fork (.fork (leaf 0xa21342280d) (leaf 0xb9d6c2d6)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x7a0c416825) (leaf 0x2023f4788c1)) (.fork (leaf 0x1ca2b4548a5) (leaf 0x146685286))) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0xe5dc4386)) (leaf 0x1e2344678c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x1da394718c5)) (.fork (leaf 0x1fa1f43685d) (leaf 0x106e06262))) (.fork (.fork (leaf 0x3004004107c0e018020) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1762cc51893) (leaf 0x63e)))) (.fork (.fork (.fork (leaf 0x10b127) (leaf 0x1fa3ec768dd)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0xdbdb024a)) (leaf 0x3a06c0d019231862048)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x1e23b4748b1)) (.fork (leaf 0x3183305609011a2284200c) (leaf 0x11de34270))) (.fork (.fork (leaf 0xee1642b853) (leaf 0xc4d82302)) (leaf 0x1fa2f45d83d))) (.fork (.fork (.fork (leaf 0xea0f41a833) (leaf 0x11e21c07807)) (.fork (leaf 0x15229444829) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xfe1bc3584f) (leaf 0xf15db3b4)) (leaf 0x1ee35c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(up h 110 [112, 106, 126] (by decide))⟩,⟨(up h 59 [60, 63, 123] (by decide)),(prev h 21 3 (by decide))⟩⟩,⟨⟨(up h 29 [30, 61, 93] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 86 [82, 118, 22] (by decide)),(pinD h 57 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(up h 124 [123, 108, 60] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(prev h 34 4 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 110] (by decide)),(inc h 9 7 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 75] (by decide)),(up h 117 [119, 113, 85] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(inc h 27 6 (by decide))⟩⟩,⟨⟨(up h 38 [40, 34, 6] (by decide)),(prev h 2 6 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 30] (by decide)),(up h 128 [126, 120, 96] (by decide))⟩,⟨(up h 82 [84, 86, 114] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(prev h 15 3 (by decide))⟩,(up h 104 [103, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(up h 114 [113, 118, 98] (by decide))⟩,⟨(up h 62 [54, 46, 126] (by decide)),(inc h 24 6 (by decide))⟩⟩,⟨⟨(low h 32 [31, 28, 24, 16, 64, 96] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 89 [93, 81, 73] (by decide)),(finish h)⟩⟩⟩,⟨⟨⟨(bitC h 18 0 5 (by decide)),(up h 126 [125, 118, 110] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(inc h 12 4 (by decide))⟩,(low h 100 [99, 98, 104, 108, 116, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(up h 120 [118, 116, 88] (by decide))⟩,⟨(low h 70 [69, 72, 66, 86, 102, 6] (by decide)),(inc h 31 3 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 59] (by decide)),(prev h 5 7 (by decide))⟩,(up h 94 [93, 126, 30] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 30, 58] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 84 [82, 68, 20] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 55 [53, 63, 39] (by decide)),(prev h 18 5 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1be36c6989b)) (.fork (leaf 0xfa1d432835) (leaf 0xf85e925a))) (.fork (.fork (leaf 0x2d83b03e0700dc19016) (leaf 0xe21b41882d)) (.fork (leaf 0x1622b45588d) (leaf 0x1508f0)))) (.fork (.fork (.fork (leaf 0xc60cc13823) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x16a2744a885) (leaf 0x126645274))) (.fork (.fork (leaf 0xf616c2981b) (leaf 0x122894)) (leaf 0x1822fc50841)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x1f23a4648a9)) (.fork (leaf 0x18a2944a885) (leaf 0x10de14426))) (.fork (.fork (leaf 0x19613c2684b) (leaf 0x11b806)) (leaf 0x1822e45b8b5))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x2c8550a614828c41022) (leaf 0x1428d4))) (.fork (.fork (leaf 0xd219424829) (leaf 0xe2dbe24e)) (leaf 0x3b06e0d019a3286204c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x1ce39471863)) (.fork (leaf 0xfe1ec3585b) (leaf 0x103e00260))) (.fork (.fork (leaf 0x10813f) (leaf 0x1fa3b45e8ad)) (.fork (leaf 0x16e2d4598a3) (leaf 0x18ff182b0)))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x3f43f87d8f21d43685d07a)) (.fork (leaf 0x1422744d88d) (leaf 0x1306594b0))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0xd95ab354)) (leaf 0x1ce35c63847)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x1fe3bc7586f)) (.fork (leaf 0x19a2744688b) (leaf 0x119e2c26e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0xc1d7c23c)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x1d22a4538a5) (leaf 0x156ea6290))) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x12b826)) (leaf 0x3d06e0d81aa3104a054))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 109 [111, 105, 77] (by decide))⟩,⟨(up h 58 [62, 50, 26] (by decide)),(inc h 20 5 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 11, 59, 91] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 86 [85, 88, 70] (by decide)),(pinD h 55 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [19, 25, 49] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 33 6 (by decide))⟩⟩,⟨⟨(up h 45 [41, 61, 13] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 96 [95, 80, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(up h 116 [124, 100, 84] (by decide))⟩,⟨(up h 66 [74, 82, 98] (by decide)),(prev h 26 6 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 101] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 92 [91, 90, 96] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(low h 81 [82, 83, 85, 89, 65, 17] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 52 [50, 36, 20] (by decide)),(inc h 14 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 113 [114, 115, 49] (by decide))⟩,⟨(up h 61 [63, 53, 45] (by decide)),(inc h 23 7 (by decide))⟩⟩,⟨⟨(bitC h 30 0 3 (by decide)),(cycle h [86, 94, 118, 126] (by decide))⟩,⟨(up h 89 [90, 91, 81] (by decide)),(inc h 63 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(low h 125 [127, 121, 117, 109, 93, 61] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(prev h 11 6 (by decide))⟩,(up h 99 [107, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(up h 119 [117, 127, 55] (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 30 2 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(inc h 5 1 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 84 [83, 82, 116] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x1fa3746689d)) (.fork (leaf 0xf21dc3a859) (leaf 0xfcdf23e2))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0x1d638c35863)) (.fork (leaf 0x1de2bc5588f) (leaf 0x1548f8)))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1f23645c879)) (.fork (leaf 0x13225444819) (leaf 0x13c8c8))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xd4da2342)) (leaf 0x1ca32462885)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0c817) (leaf 0x1fa3c4768cd)) (.fork (leaf 0x19224444885) (leaf 0x113e2043e))) (.fork (.fork (leaf 0xde1442780f) (leaf 0xbc571238)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0x5b036)) (.fork (leaf 0x1161a5) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x1298a2)) (leaf 0x3a03c0700d119c33048050))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e0bc07807) (leaf 0x1de39c718a7)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x109e0c264))) (.fork (.fork (leaf 0xaa13422805) (leaf 0xb0d5a2b2)) (leaf 0x1ea2d44a835))) (.fork (.fork (.fork (leaf 0xd20a412809) (leaf 0x4007e8fa1e83b05e07c)) (.fork (leaf 0x1be27c4d88f) (leaf 0x13f8ce))) (.fork (.fork (leaf 0xda19431825) (leaf 0x12681c)) (leaf 0x19a32c4584b)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x1fa3e47a8b5)) (.fork (leaf 0x1a625c4a893) (leaf 0x11fe38270))) (.fork (.fork (leaf 0xf21842c855) (leaf 0x120890)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x16a1d41e835) (leaf 0x19e23c2780f)) (.fork (leaf 0x3a05c0a914c29044028) (leaf 0x14c8e8))) (.fork (.fork (leaf 0x1e21c437869) (leaf 0xf3de03be)) (leaf 0x1f23646b899))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(up h 110 [102, 126, 78] (by decide))⟩,⟨(up h 60 [59, 58, 44] (by decide)),(prev h 21 7 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 87 [85, 71, 119] (by decide)),(pinD h 59 1 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(up h 124 [108, 92, 60] (by decide))⟩,⟨(up h 76 [74, 68, 12] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(prev h 10 4 (by decide))⟩,(up h 98 [100, 114, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 75] (by decide)),(up h 118 [120, 126, 102] (by decide))⟩,⟨(up h 68 [66, 72, 100] (by decide)),(prev h 28 4 (by decide))⟩⟩,⟨⟨(up h 39 [40, 55, 7] (by decide)),(inc h 3 4 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(filled h 26 (by decide))⟩,⟨(bitC h 17 1 4 (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(pinD h 16 1 (by decide))⟩,(low h 104 [103, 102, 112, 120, 72, 40] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [3, 23, 71] (by decide)),(up h 115 [113, 119, 83] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 25 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(prev h 0 2 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [18, 4, 52] (by decide)),(low h 126 [125, 128, 122, 118, 94, 62] (by decide))⟩,⟨(up h 79 [77, 71, 111] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(up h 50 [49, 54, 18] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(up h 122 [124, 126, 90] (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 31 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 58, 90] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(low h 84 [83, 82, 92, 68, 116, 20] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 120] (by decide)),(prev h 19 3 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1f23846c8c9)) (.fork (leaf 0x3c0400710dc1a028030) (leaf 0xf55e33c4))) (.fork (.fork (leaf 0x6e0cc13817) (leaf 0x16e25c1b817)) (.fork (leaf 0x1762b45588b) (leaf 0x1696cb29a)))) (.fork (.fork (.fork (leaf 0xbe07c0b80f) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0x1a626c49883) (leaf 0x12263d272))) (.fork (.fork (leaf 0x1b21842c819) (leaf 0xcbd90240)) (leaf 0x1fe3045f89f)))) (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x1f23a4738c9)) (.fork (leaf 0x14621c42883) (leaf 0x133836))) (.fork (.fork (leaf 0x2883102a04c09011421004) (leaf 0x11a804)) (leaf 0x17e2dc53897))) (.fork (.fork (.fork (leaf 0x2a0340380600a413024) (leaf 0x1fe3ec6f8bf)) (.fork (leaf 0x1822844e821) (leaf 0x1408d0))) (.fork (.fork (leaf 0xde19c31827) (leaf 0xdfdb824c)) (leaf 0x1da3446684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9206404805) (leaf 0x1fe37c6b85f)) (.fork (leaf 0x1f21e43a869) (leaf 0xff5f725e))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0x1422744c895)) (.fork (leaf 0x1822c456891) (leaf 0x184f022aa)))) (.fork (.fork (.fork (leaf 0x14e0a413823) (leaf 0x4007c8f61e83a06c078)) (.fork (leaf 0x1b627c4e89b) (leaf 0x12d653278))) (.fork (.fork (leaf 0xc217c28821) (leaf 0xd65a5348)) (leaf 0x1181c5)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b815) (leaf 0x1da394668ad)) (.fork (leaf 0x19222442809) (leaf 0x115623444))) (.fork (.fork (leaf 0xe214426849) (leaf 0x11d88a)) (leaf 0x1f62fc5d89b))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0x6604c)) (.fork (leaf 0x16e2a453887) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe21b43282d) (leaf 0xeb5cf252)) (leaf 0x1ae34c49853))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 108 [112, 100, 124] (by decide))⟩,⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(prev h 19 6 (by decide))⟩⟩,⟨⟨(up h 27 [25, 19, 11] (by decide)),(cycle h [11, 27, 75, 91] (by decide))⟩,⟨(up h 85 [86, 93, 69] (by decide)),(inc h 52 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 15 [11, 7, 47] (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 32 5 (by decide))⟩⟩,⟨⟨(up h 44 [48, 12, 108] (by decide)),(inc h 7 7 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(up h 116 [115, 124, 100] (by decide))⟩,⟨(up h 65 [66, 67, 81] (by decide)),(pinD h 26 0 (by decide))⟩⟩,⟨⟨(low h 34 [33, 36, 38, 42, 2, 98] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩⟩,⟨⟨⟨(low h 20 [19, 18, 24, 28, 52, 84] (by decide)),(up h 127 [125, 111, 95] (by decide))⟩,⟨(up h 80 [78, 96, 16] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(inc h 13 5 (by decide))⟩,(up h 102 [104, 118, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 36] (by decide)),(up h 111 [107, 127, 47] (by decide))⟩,⟨(up h 60 [58, 52, 124] (by decide)),(inc h 22 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 88 [86, 96, 72] (by decide)),(inc h 60 6 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 17, 83] (by decide)),(low h 124 [123, 122, 128, 116, 108, 60] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(prev h 10 7 (by decide))⟩,(bitC h 33 1 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 10, 44] (by decide)),(up h 118 [114, 102, 86] (by decide))⟩,⟨(up h 68 [66, 100, 4] (by decide)),(prev h 28 7 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(pinD h 4 1 (by decide))⟩,(up h 93 [95, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 83 [84, 91, 67] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 16 7 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x1101201401802002802) (leaf 0x1ba36c6689d)) (.fork (leaf 0xfe1e43b857) (leaf 0xfa5ed25c))) (.fork (.fork (leaf 0x1760fc1e83b) (leaf 0x19231c24847)) (.fork (leaf 0x1da2c45688d) (leaf 0x1776e72a2)))) (.fork (.fork (.fork (leaf 0x5209411805) (leaf 0x1f23dc74879)) (.fork (leaf 0x13225c49817) (leaf 0x128649490))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xd259d244)) (leaf 0x400608be1782c050040)))) (.fork (.fork (.fork (.fork (leaf 0x3205c09807) (leaf 0x1da3ac718ab)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x110619268))) (.fork (.fork (leaf 0xa21342580d) (leaf 0xb8d6a2d2)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0xda0f41682b) (leaf 0x2023f47c8c1)) (.fork (leaf 0x16a2b4548a5) (leaf 0x145683286))) (.fork (.fork (leaf 0xf21a424829) (leaf 0xe55c3250)) (leaf 0x1a233c668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40680b) (leaf 0x1d2394718a5)) (.fork (leaf 0x1fa1f43a85d) (leaf 0x105e04262))) (.fork (.fork (leaf 0x1821041e821) (leaf 0x2023fc608bf)) (.fork (leaf 0x1762dc59833) (leaf 0x2bd)))) (.fork (.fork (.fork (leaf 0x104127) (leaf 0x1fa3ec7a8dd)) (.fork (leaf 0x1ba2844e895) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0xdb5af24a)) (leaf 0x3a0680c918c31044048)))) (.fork (.fork (.fork (.fork (leaf 0x2601c0200320580a008) (leaf 0x1e23bc76871)) (.fork (leaf 0x19a2b446885) (leaf 0x138840))) (.fork (.fork (leaf 0xea15429845) (leaf 0xc458123c)) (leaf 0x1fa2f45d8ad))) (.fork (.fork (.fork (leaf 0x103133) (leaf 0x11221404805)) (.fork (leaf 0x1d22c4548a5) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0xf0dda3b2)) (leaf 0x1ee37c6b8d3))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 34] (by decide)),(up h 110 [109, 102, 78] (by decide))⟩,⟨(up h 59 [60, 63, 43] (by decide)),(inc h 21 2 (by decide))⟩⟩,⟨⟨(up h 29 [30, 31, 93] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(up h 86 [88, 70, 118] (by decide)),(inc h 56 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [17, 20, 2] (by decide)),(up h 124 [123, 116, 60] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 34 3 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(inc h 9 6 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 3] (by decide)),(up h 117 [118, 113, 85] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 27 4 (by decide))⟩⟩,⟨⟨(up h 38 [37, 40, 6] (by decide)),(prev h 2 4 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 30, 54] (by decide)),(up h 128 [126, 124, 96] (by decide))⟩,⟨(up h 82 [84, 86, 90] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(up h 52 [60, 36, 20] (by decide)),(inc h 15 2 (by decide))⟩,(up h 104 [103, 102, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 22, 38] (by decide)),(up h 114 [113, 116, 82] (by decide))⟩,⟨(up h 62 [58, 46, 126] (by decide)),(inc h 24 4 (by decide))⟩⟩,⟨⟨(up h 32 [30, 16, 96] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 89 [91, 93, 25] (by decide)),(start h 6 (by decide))⟩⟩⟩,⟨⟨⟨(bitC h 18 0 1 (by decide)),(up h 126 [125, 122, 110] (by decide))⟩,⟨(up h 78 [80, 74, 110] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 12 3 (by decide))⟩,(low h 100 [99, 98, 104, 116, 68, 36] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [11, 10, 16, 4, 28, 76] (by decide)),(up h 120 [119, 118, 56] (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(pinD h 31 0 (by decide))⟩⟩,⟨⟨(up h 42 [41, 34, 58] (by decide)),(inc h 5 6 (by decide))⟩,(up h 94 [93, 86, 126] (by decide))⟩⟩,⟨⟨⟨(bitC h 24 0 1 (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 84 [82, 88, 116] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(prev h 18 4 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x1be36c698cb)) (.fork (leaf 0xf21d42a835) (leaf 0xf7de825a))) (.fork (.fork (leaf 0x2d83b03e0700dc13016) (leaf 0xe21a418829)) (.fork (leaf 0x1d62ec5582b) (leaf 0x1706d929e)))) (.fork (.fork (.fork (leaf 0xc609c12823) (leaf 0x1fe3dc738d7)) (.fork (leaf 0x16a2744c895) (leaf 0x125643274))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xcf597242)) (leaf 0x1822fc588a1)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0x1f23c4748a9)) (.fork (leaf 0x14a22442883) (leaf 0x10d613424))) (.fork (.fork (leaf 0xb613c2684b) (leaf 0xb65652c8)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x4007f8fa1ec3b86f0be)) (.fork (leaf 0x1c62cc558a3) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xe21a432829) (leaf 0xe1dbc24e)) (leaf 0x3b0680cd1943104604c))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x2023846c861)) (.fork (leaf 0xfe1f43d85b) (leaf 0x102dfe260))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0x1822e4588a9)) (.fork (leaf 0x1101b1) (leaf 0x18c711620)))) (.fork (.fork (.fork (leaf 0x14e19c14827) (leaf 0x1fa3ec5d87b)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0x1c218428821) (leaf 0xd8daa352)) (leaf 0x1ce32463847)))) (.fork (.fork (.fork (.fork (leaf 0xb20640a809) (leaf 0x1fe3c4778eb)) (.fork (leaf 0x19626c4788b) (leaf 0x13783e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x11e80c)) (leaf 0x3e85f0bc1762c85509a))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x790da1ac35061092)) (.fork (leaf 0x1622a4538a5) (leaf 0x1546a1540))) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0xee5d5254)) (leaf 0x1ea354698c5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(up h 109 [111, 105, 101] (by decide))⟩,⟨(up h 58 [60, 42, 26] (by decide)),(inc h 20 4 (by decide))⟩⟩,⟨⟨(low h 27 [28, 31, 19, 11, 59, 91] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 85 [93, 117, 21] (by decide)),(inc h 54 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [18, 19, 49] (by decide)),(up h 123 [127, 115, 107] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 33 4 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 8 7 (by decide))⟩,(up h 96 [95, 88, 80] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(up h 116 [120, 124, 84] (by decide))⟩,⟨(up h 66 [65, 68, 82] (by decide)),(prev h 26 5 (by decide))⟩⟩,⟨⟨(up h 37 [38, 39, 45] (by decide)),(prev h 1 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(low h 127 [128, 125, 123, 119, 111, 95] (by decide))⟩,⟨(up h 81 [85, 89, 113] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 52 [50, 56, 20] (by decide)),(inc h 14 2 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(up h 112 [108, 128, 48] (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 23 5 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(bitC h 23 1 1 (by decide)),(prev h 62 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 51, 83] (by decide)),(up h 125 [126, 93, 61] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(prev h 11 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [10, 4, 44] (by decide)),(up h 119 [120, 117, 127] (by decide))⟩,⟨(up h 69 [71, 77, 101] (by decide)),(pinD h 30 0 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 5 0 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 84 [83, 82, 88] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 17 6 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x1ba3546689d)) (.fork (leaf 0x1ee1fc3b837) (leaf 0xfc5f13e0))) (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x1ca38c32863)) (.fork (leaf 0x1de2c45788f) (leaf 0x17e6f52a6)))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x1f23d45c879)) (.fork (leaf 0x1422644b819) (leaf 0x12a64d498))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xd45a1340)) (leaf 0x19a32462845)))) (.fork (.fork (.fork (.fork (leaf 0x12e0640b807) (leaf 0x1da3ac668ad)) (.fork (leaf 0x19222443885) (leaf 0x11361f43c))) (.fork (.fork (leaf 0x3303605009a1282200c) (leaf 0xbbd70238)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x15a0f41680d) (leaf 0x4e01c)) (.fork (leaf 0x1ca2b452885) (leaf 0x14585a))) (.fork (.fork (leaf 0xd618c2582b) (leaf 0xe7dc838e)) (leaf 0x1c234464891))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e03c05807) (leaf 0x1ee3bc738e3)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x10960b264))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x119882)) (leaf 0x1ea2f45a835))) (.fork (.fork (.fork (leaf 0x1520a413809) (leaf 0x4007e8fa1d83705e07c)) (.fork (leaf 0x13e26c4b88f) (leaf 0x134e624c2))) (.fork (.fork (leaf 0xd219431825) (leaf 0xdd5b324a)) (leaf 0x1d63346588b)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1fa3e47a8e5)) (.fork (leaf 0x1a22c44888f) (leaf 0x11f637270))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xc8589310)) (leaf 0x1fa2f45689d))) (.fork (.fork (.fork (leaf 0xea0f41a815) (leaf 0x13e23c0f80f)) (.fork (leaf 0x3a05c0b015229044028) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xe21bc34851) (leaf 0xf35df258)) (leaf 0x1f23646b8c9))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(up h 110 [106, 102, 78] (by decide))⟩,⟨(up h 59 [63, 27, 123] (by decide)),(prev h 21 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 26, 14] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 87 [88, 71, 119] (by decide)),(inc h 58 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(up h 124 [122, 92, 60] (by decide))⟩,⟨(up h 76 [75, 80, 12] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 10 3 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 3, 75] (by decide)),(up h 118 [117, 102, 86] (by decide))⟩,⟨(up h 68 [67, 66, 100] (by decide)),(prev h 28 3 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 54, 6, 102] (by decide)),(inc h 3 3 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [30, 6, 86] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 82 [86, 66, 114] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 53 [49, 37, 21] (by decide)),(prev h 15 7 (by decide))⟩,(up h 104 [100, 112, 72] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 3, 71] (by decide)),(up h 115 [113, 119, 123] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 25 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 4, 84] (by decide)),(low h 126 [125, 128, 118, 110, 94, 62] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 12 7 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(up h 122 [124, 126, 114] (by decide))⟩,⟨(up h 72 [71, 88, 104] (by decide)),(inc h 31 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 6 7 (by decide))⟩,(up h 94 [86, 78, 126] (by decide))⟩⟩,⟨⟨⟨(up h 26 [30, 10, 58] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(low h 84 [82, 88, 92, 68, 116, 20] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 52, 40] (by decide)),(inc h 19 2 (by decide))⟩,(up h 108 [107, 100, 124] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4602c02803) (leaf 0x1f236464899)) (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x12d8aa))) (.fork (.fork (leaf 0x16e0dc19817) (leaf 0x1422741081d)) (.fork (leaf 0x1762ac5188b) (leaf 0x16ced229c)))) (.fork (.fork (.fork (leaf 0x1420840e819) (leaf 0x1f23dc738d7)) (.fork (leaf 0x13a2644a893) (leaf 0x13a8c4))) (.fork (.fork (leaf 0xba16c2984b) (leaf 0xcd593242)) (leaf 0x1101bf)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x1f23a4728c9)) (.fork (leaf 0x14624c42883) (leaf 0x10c611420))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0xb45612c0)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x1c629451883) (leaf 0x13be70280))) (.fork (.fork (leaf 0xe21a433829) (leaf 0xe0dba24c)) (leaf 0x1da3344684d))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x920a40c809) (leaf 0x116a2b)) (.fork (leaf 0x3e0400790ec1d02c038) (leaf 0x1308b0))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x1822f45089d)) (.fork (leaf 0x1e2304588a9) (leaf 0x188f0a2ac)))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x1fe3f47d8bb)) (.fork (leaf 0x1b62744d88b) (leaf 0x13d84a))) (.fork (.fork (leaf 0x1c21842e859) (leaf 0xd7da834e)) (leaf 0x1ce35c648c7)))) (.fork (.fork (.fork (.fork (leaf 0xb20640b809) (leaf 0x3d83c0768ea1c83305606c)) (.fork (leaf 0x1922a444809) (leaf 0x11762726c))) (.fork (.fork (leaf 0xe218428811) (leaf 0xbfd7823a)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0x7f07e)) (.fork (leaf 0x1ce2a453827) (leaf 0x15369f28e))) (.fork (.fork (leaf 0x1da1c43684d) (leaf 0xecdd2254)) (leaf 0x1b235469895))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 17] (by decide)),(up h 108 [100, 124, 76] (by decide))⟩,⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(pinD h 20 1 (by decide))⟩⟩,⟨⟨(up h 27 [25, 11, 91] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 85 [81, 93, 69] (by decide)),(inc h 53 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 16 [14, 12, 80] (by decide)),(up h 123 [124, 115, 107] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 33 1 (by decide))⟩⟩,⟨⟨(up h 45 [46, 41, 37] (by decide)),(inc h 8 3 (by decide))⟩,(bitC h 30 1 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(up h 116 [114, 124, 100] (by decide))⟩,⟨(up h 65 [66, 73, 81] (by decide)),(prev h 26 3 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(prev h 1 2 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 81 [82, 65, 113] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 13 7 (by decide))⟩,(up h 102 [118, 70, 38] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [12, 20, 36] (by decide)),(conC h 10 (by decide))⟩,⟨(low h 60 [59, 58, 64, 44, 28, 124] (by decide)),(pinD h 23 1 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(up h 88 [84, 96, 120] (by decide)),(inc h 61 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(up h 125 [126, 127, 93] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 112] (by decide)),(prev h 11 3 (by decide))⟩,(up h 99 [100, 107, 115] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [11, 4, 44] (by decide)),(low h 118 [117, 120, 114, 102, 86, 54] (by decide))⟩,⟨(up h 68 [84, 100, 4] (by decide)),(inc h 29 4 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 4 4 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 83 [84, 115, 19] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 54 [56, 38, 118] (by decide)),(inc h 17 3 (by decide))⟩,(up h 106 [105, 108, 74] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x1fa3846e8cd)) (.fork (leaf 0xf21dc2b837) (leaf 0xfb5ef3dc))) (.fork (.fork (leaf 0x820f41d835) (leaf 0xe21b42884d)) (.fork (leaf 0x3b05e0b015a2a85208c) (leaf 0x17aeee2a4)))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1f23d4748b9)) (.fork (leaf 0x16e27c4b817) (leaf 0x12964b494))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0x123816)) (leaf 0x400608be1782e0580a0)))) (.fork (.fork (.fork (.fork (leaf 0xae07c0c817) (leaf 0x1f63ac718ab)) (.fork (leaf 0x18e23c43883) (leaf 0x13583a))) (.fork (.fork (leaf 0x19a1742680d) (leaf 0x11c808)) (leaf 0x1822e45a899))) (.fork (.fork (.fork (leaf 0xda0f41882d) (leaf 0x2023e4788e1)) (.fork (leaf 0x1ca2d4548a5) (leaf 0x1448d8))) (.fork (.fork (leaf 0xde1ac3184b) (leaf 0xe6dc6250)) (leaf 0x1e2344668c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x1ea394718a5)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x1328b4))) (.fork (.fork (leaf 0xca13424845) (leaf 0x2023f4788ed)) (leaf 0x16a2cc4a835))) (.fork (.fork (.fork (leaf 0xd20a413825) (leaf 0x2023f47a8dd)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0xdc5b124a)) (leaf 0x1d633c668cb)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x1e23b468871)) (.fork (leaf 0x11718d) (leaf 0x11e635270))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xc6585308)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x6a0cc12815) (leaf 0x1322240c809)) (.fork (leaf 0x1d22c454889) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x108a0f) (leaf 0xf1ddc3b6)) (leaf 0x1ee35c69897))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(up h 110 [112, 102, 126] (by decide))⟩,⟨(up h 59 [60, 43, 27] (by decide)),(prev h 21 4 (by decide))⟩⟩,⟨⟨(up h 30 [29, 32, 26] (by decide)),(cycle h [38, 40, 54, 56] (by decide))⟩,⟨(low h 86 [85, 88, 82, 94, 70, 118] (by decide)),(inc h 57 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(up h 124 [122, 116, 92] (by decide))⟩,⟨(up h 75 [79, 91, 11] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(pinD h 10 0 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 15, 43] (by decide)),(up h 117 [113, 125, 85] (by decide))⟩,⟨(up h 67 [65, 71, 99] (by decide)),(pinD h 28 0 (by decide))⟩⟩,⟨⟨(up h 38 [46, 6, 102] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 92 [90, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 54] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 82 [84, 90, 114] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 53 [55, 49, 37] (by decide)),(inc h 15 5 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(up h 114 [113, 122, 82] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(pinD h 25 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(cycle h [118, 120, 126, 128] (by decide))⟩,(up h 90 [89, 74, 26] (by decide))⟩⟩,⟨⟨⟨(up h 20 [19, 18, 52] (by decide)),(up h 126 [128, 122, 110] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 12 5 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(up h 120 [118, 104, 56] (by decide))⟩,⟨(bitC h 5 1 5 (by decide)),(inc h 31 4 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 6 3 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 18, 10] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 84 [88, 68, 116] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(conC h 3 (by decide)),(prev h 18 6 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x1b634c6589b)) (.fork (leaf 0xea1942a835) (leaf 0xf8dea25a))) (.fork (.fork (leaf 0x2d81f03806e0c813016) (leaf 0x7e0ec1b833)) (.fork (leaf 0x1da2b45582d) (leaf 0x173ee02a0)))) (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0x13a25442815) (leaf 0x126e4648a))) (.fork (.fork (leaf 0xc21742d84d) (leaf 0xd0d9a244)) (leaf 0x202304588a1)))) (.fork (.fork (.fork (.fork (leaf 0x12a0640a805) (leaf 0x1f23a454869)) (.fork (leaf 0x3105209411821441004) (leaf 0x10e615428))) (.fork (.fork (leaf 0x19616c2684b) (leaf 0xb7567236)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x16a2a4528a3) (leaf 0x14267d284))) (.fork (.fork (leaf 0xf21c434829) (leaf 0xe3dc024e)) (leaf 0x1a233c6588f))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x1ca38c51863)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x1318b2))) (.fork (.fork (leaf 0x1821041f83d) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x1762d459893) (leaf 0x2b5)))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x110a1f)) (.fork (leaf 0x13a26c4a88d) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0xd9dac356)) (leaf 0x1d234464889)))) (.fork (.fork (.fork (.fork (leaf 0x2602c0380400640a008) (leaf 0x1fe3bc6786f)) (.fork (leaf 0x19a2744888d) (leaf 0x11ae2e26e))) (.fork (.fork (leaf 0xb215429815) (leaf 0xc2d7e23c)) (leaf 0x1fa3045e8bb))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0x10a20c02803)) (.fork (leaf 0x1d22c4548a7) (leaf 0x1576a754c))) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0xefdd8256)) (leaf 0x1b235c698c7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 109 [105, 101, 77] (by decide))⟩,⟨(up h 58 [50, 42, 26] (by decide)),(inc h 20 6 (by decide))⟩⟩,⟨⟨(low h 27 [28, 25, 31, 19, 11, 91] (by decide)),(cycle h [25, 27, 29, 31] (by decide))⟩,⟨(up h 86 [85, 118, 22] (by decide)),(inc h 55 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 74 [78, 66, 10] (by decide)),(prev h 33 7 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 38] (by decide)),(inc h 9 3 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 74] (by decide)),(up h 116 [124, 84, 52] (by decide))⟩,⟨(low h 66 [65, 70, 74, 82, 98, 2] (by decide)),(prev h 26 7 (by decide))⟩⟩,⟨⟨(up h 37 [38, 45, 101] (by decide)),(inc h 2 1 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 82 [81, 84, 90] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 14 6 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 113 [114, 81, 49] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(pinD h 24 1 (by decide))⟩⟩,⟨⟨(up h 32 [31, 30, 96] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(up h 89 [90, 93, 73] (by decide)),(start h 2 (by decide))⟩⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(conC h 7 (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(prev h 11 7 (by decide))⟩,(up h 100 [104, 116, 68] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 12 [10, 16, 4, 28, 44, 76] (by decide)),(up h 119 [127, 103, 55] (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(inc h 30 4 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(inc h 5 3 (by decide))⟩,(up h 94 [93, 96, 126] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 84 [83, 88, 116] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 18 2 (by decide))⟩,(up h 107 [108, 105, 99] (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x5206404807) (leaf 0x1fa3744e85d)) (.fork (leaf 0xf21dc34859) (leaf 0x12f8ae))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0x19231444885)) (.fork (leaf 0x1822c4578ad) (leaf 0x181efc2a8)))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0x14226444819) (leaf 0x12c651278))) (.fork (.fork (leaf 0x10aa13) (leaf 0xd55a3344)) (leaf 0x1aa33462885)))) (.fork (.fork (.fork (.fork (leaf 0x6e07c0b813) (leaf 0x1fa3c47686d)) (.fork (leaf 0x19226444885) (leaf 0x114621440))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xbcd722e2)) (leaf 0x1f62fc5d8b3))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0x60040)) (.fork (leaf 0x16e2a4538a3) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe21b43582d) (leaf 0xe95cb252)) (leaf 0x1ae35469853))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x1ee39c718a7)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x10a60d264))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xb1d5c2b6)) (leaf 0x1722dc598a7))) (.fork (.fork (.fork (leaf 0x1521a414809) (leaf 0x4007e8fa1e83b06e0bc)) (.fork (leaf 0x1822844f89d) (leaf 0x13766727e))) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0xde5b524c)) (leaf 0x1da334658c5)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x1f23d4728b5)) (.fork (leaf 0x1a625449883) (leaf 0x139842))) (.fork (.fork (leaf 0xf21642a819) (leaf 0xc9d8c240)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0x2d03a03806a0c812014) (leaf 0x1a624c29813)) (.fork (leaf 0x2e0580a914c29044028) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1e21c437831) (leaf 0xf45e13c0)) (leaf 0x1f23846c8d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 12, 20] (by decide)),(up h 110 [126, 78, 46] (by decide))⟩,⟨(up h 60 [59, 52, 44] (by decide)),(pinD h 22 1 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(cycle h [66, 68, 98, 100] (by decide))⟩,⟨(up h 88 [87, 86, 96] (by decide)),(inc h 59 7 (by decide))⟩⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 76 [80, 68, 12] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(prev h 10 5 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 15, 27] (by decide)),(up h 118 [120, 126, 54] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 28 5 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(prev h 3 5 (by decide))⟩,(up h 93 [95, 89, 125] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 83 [84, 81, 91] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(inc h 16 3 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(up h 115 [113, 123, 83] (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 25 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(prev h 0 4 (by decide))⟩,(up h 91 [92, 89, 83] (by decide))⟩⟩,⟨⟨⟨(up h 20 [4, 52, 84] (by decide)),(low h 126 [125, 128, 122, 118, 110, 94] (by decide))⟩,⟨(up h 80 [79, 78, 96] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 13 2 (by decide))⟩,(up h 102 [101, 98, 118] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(up h 122 [124, 114, 90] (by decide))⟩,⟨(up h 73 [74, 65, 105] (by decide)),(pinD h 32 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 60, 12] (by decide)),(inc h 7 3 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 28, 18, 10, 58, 90] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(low h 84 [83, 82, 88, 92, 68, 20] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 56 [55, 24, 120] (by decide)),(prev h 19 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a145bc8e7b16b22ddc5b18b6115c22bcc5818b1316522d0c5918b2516322c6c5888b0115e22b7c56b8ad901f6157c4db4e7ba06e40ac816902f20663a148148f251cf640c45938ab716822b345ad8ae1167a2bcc5918b03162540de81b9029162940de81b8e85160940de819903715e940ce817903315c940be817902d159d40be815902f157940ae81a902b154540d654d8ffb153940c68188b48a07340e48148e85206e40cc816902f16ba2d7c5a48f25168239ec5938b15160a2bd45728acf157640c655789ef156139ee5a48b1914022c6a792cb49165e28145985039a07240cc81b90291d0a40b48158b45168e2cbc5988f25159e2b9457a8b05162a2c9c5948b1916262c0c5798ae1159a39ec5518ab7018a2aba73dca9b1cf62a72792d02f20562aec55e8ab115463c9454e5039a07240a47429037206640b4817902b204e2cac5968b19162a2c1457a8ae315ca2b5c5678abb157a2abc552801b150e2a32819d02d20662b42816cac51ffa2b1a81cd02920722c5a814cb09200e2c2a81cce8520722c1a742caf91ffe2bea81cd03720722bda81bd03720662b9c5748ad715a22b147428ac6a07340e481b8aeaa07340e48148ad4a07340e48168ac2a07340e48188aaca07340e481a8a98a07339a47338a84a06f40a48198ad2a05340b48148ac0a05b40c48168aaaa06340d48188a96a06b399c7328a82a06740a48178abea05340b48148aa8a05b40c48168a94a06339947318a80a05f40a48158aa6a05340b48148a92a05b398c7308a7ea05740a48138a90a053398472f8a7ca04f397c72e8a7aa047408c71350259c4a408e4e48e22a02f405c6855021a02e342280fd0171a0d407680b8d04a037405c68150199a02405e4e08cfea02b002451d800aa027002451c800aa023002451b800aa01f001451a8006a01b00145198006a01700145188006a0130024508800aa00f00144ff8006a00b00044fd8002a00700044fc8002a00300044fb80029fff00044fa80029ffb00044f980029ff700044f580029ff3272c4e189da9fef27244e089d89feb270c4e589d69fe727044e489d49fe322bc0054fef915a002a7f6c8ab00153fae454800a9fd3229c0054fe7914a002a7f2c8a300153f8e450800a9fc322040054fdf90fe002a7eec87d00153f6e43d800a9fb321e40054fd790ee002a7eac87500153f4e438800a9fa321bc0054fcf90da002a7e6c86b00153f2e434800a9f93219c0054fc7801621940044fc58016218c0044fc3801621840044fc18016217c0044fbf801621740044fbd8016216c0044fbb9042001a7dcc81f000d3ede40e80069f6b206c0034fb39032001a7d8c817000d3ebe40a80069f5b204c0034fab8fde001a7d4c7ed000d3e9e3f580069f4b1fa40034fa38fce001a7d0c7e5000d3e7e3f180069f3b1f840034f9b8fbe001a7ccc7dd000d3e5e3ec80069f2b1f5c0034f938faa001a7c8c7d3000d3e3e3e880069f1b1f3c0034f8b8f9a001a7c4c7cb000d3e1e00387c900093e1600387c700093e0e00387c500093e0600387c300093dfe00387c100093df600387bf00093dee3d280029ef31e8c0014f778f42000a7bac79f00053dce31d80029ee318e40014f6f8c6e000a7b6c63500053dae31980029ed318c40014f678b32002a7b2c59700153d8e2ca800a9ec3164c0054f5f8b22002a7aec58f00153d6e2c6800a9eb3162c0054f578b12002a7aac57b00053d4e2bc80029ea315dc0014f4f8a16001a7a6c509000d3d2e28380069e9314140034f478a06001a7a2c501000d3d0e27f80069e8313f40034f3f89f6001a79ec4f700053cee27a80029e7313cc0014f3789e2000a79ac4d700053cce26a80029e63134c0014f2f89a2000a796c4b300053cae25880029e5312bc0014f27895a000a792c4ab00053c8e1db80089e430ed40044f1f8766002278ec3b100113c6e1d780089e330eb40044f178756002278ac3a900113c4e1c480089e230e1c0044f0f870a0022786c38300113c2e1c080089e130df40044f0786f60022782c37900113c0e1bb80089e030dd40044eff86e6002277ec37100113bee004836f00153be6004836d00153bde004836b00153bd6004836900153bce004836700153bc6004836500153bbe18d80049ddb0c640024eeb862e0012774c31500093b9e18980049dcb0c440024ee3861e0012770c30d00093b7e17880049dbb0bbc0024edb85da001276cc2eb00093b5e17380049dab0b940024ed385c60012768c2e100093b3e16f80049d9b001416e80069d97001416d80069d93001416c80069d8f001416b80069d8b001416a80069d87001416980069d830afc0004ebf857a000275ec2bb00013aee0df80009d7306f40004eb78242002275ac11f00113ace08e80089d63046c0044eaf82320022756c11700113aae08480009d53041c0004ea7820a0002752c10300013a8e08080009d4303fc0004e9f811a001274ec08b00093a6e04480049d33021c0024e97810a001274ac08300093a4e03f80009d23000403e80029d1f000403d80029d1b000403c80029d17000403b80029d13000403a80029d0f01840004e8580be0002741c05d00013a0602d80009cff01640004e7d8072000273dc037000139e601a80009cef00cc0004e7580620002739c02f000139c601680009cdf00ac0004e6d8052) (ReplayFast.packedGroup 6 0xfa48d589cea0d72734359906aa36f273c4a786ff1332264a8dac295138946ce4db8571148a15d28d8c8d911ae3fe28d7c219137546b61e483cf20a546ae46d88dd1ff13cbe4de89b70a9a15bc79786cca35315142a689d2a1db16fc87651a78c7e191c4e951a5936a138c39a849ca3470b1c20251a1830626e28cfd15908194676093813522b1430e4dd90c30d29466e4dc81831e0646661c78ff6a32f204418589c4a32b085c4dd505f939a267482f5193936a27a48c8c0231369463e4e287350986226c3d68760a31b1bd447d918b9076447a8c4c9b7106216142b5517da2fa369a8bdd17b1be9461e8be8da8a30b45f46d55183a2f637da8c0c9b7104645fe2a8856ea2fb368c8068da4a2f737c48098df2a2f326ec1258216a2ef45dc4dc51118c1244428bbd069142e06128bac33106420d7a896d12d1b7545ce8968dbca2e344b46df516f868e11dc204516d9b960cf46e6516b9c220fa47095169a232193c8345167880a102477f9158a2cb26dc2b5856f1f2e3d047fa5163a1be242c8a189cea2c340347f9515f881e45648aed01106fd456e0d681b5081945661ee83d51fed455e37f872aa2ab1b444de51538a2614847fa5151843e26ea8a1d00d2285453e4e7847b22520f747fb514d913622748a5c185137145262a980f51379451e4df85810e454516322864b20d1450e19a82f2a283103c50b8408a27f0b241ae513d937e16144d98722a277231c7fc51398db61be439551378606271289ac2fd05ee3fca899c9bf133e1c0c3955061939a269c830507f937a26ec333907ea263172c0ad89baa25f16043798722a25b36dc8078db8a25716842ff50c78c22431a894c47b1e3211fa893c1d5137944964a189cca24726d404d8137003d4486417911f919225ca88ec827106e3fd288dc9b9024e050c8345119839219444dc5117939e264c4c88f73222b3dec4e951139322273a888c6051ff13b564a08a7312793a5674a91031daa0d62887c9cf131a3ecc4c94ead937206040c18ead221b3c447fb510b89c61e42884c8010fee3fd2883c32b064e25ca882c049098a26d2881c35b06b23b747708ff2a20326e487fc3a721fb013c0c050ef873a43ba87dc8cb079e271a87cc35f145a0d6a87bc40d145e101a87acf3f1fe943ce7d28ff4a1e321047fa50ef859a101a861d0c321db17247fc50eb8a5a1a4a874c88911223fe2873c24704a241e2872c3cb21c7071c20250e1894a26d286fc915121a26ec21b89cea1bb0e7c1d089b9099617da86dc32d064e26dc27489c6a1b323ec4bd50d7808a435604d80dea1a7104c20c897aa1a316ac2ce8ff8a19f064c0cc8ff6a19b273c4a5899913263f8c4bd50cb901a202c40380df009e2712864c481139d431e30b81971ff2404c7fb50c588fe273a861c9bb0b7e196c34a50c18e4626fa85fce5b1cd540168028d82a17b40146c050bba00a35fa85cd0051af939ee73d8c4aa16f39ec62450b59cf6311a859ce7b188942c673d8c42a15f39ec6205039a0722f6281fd03f178942b681f8bc2a15740fc5e050a9a07e2efa853d03f177940ee81d8b9ea14b40ec5ce50a3a0762e6a850d03b1731427e81d8b96a06f40dc5c6509da06e2e2a819d03316e1426e8198b6ea05f40bc59d5099a05e2ce2826d04d163d425e8268b1ca05340a45875095a0522c32742ce8515fd424e7428afca05740ac5775047a08e2b72848d04715b540b68168acaa11f40b45645035a06a2a82846d035153d409e8138a8ea117409c54650899cba29e2843c9cb12b542164e08286a1072704142508193820a0a83fc9c903c941f64da801f13ba008283dc3f508e60d8283cc72b137d41de25e84cd20eb00944da5073885226ea838c6590cc241be10e89baa0db2734358906b91f62512834c1891371419e2de85c51ff141964e489cd11fa1082831c9cd0d6a418647d893ca0bf242c49f505d937a15444aa86cca0b7270c4da89c704fe1d1282cc5c10b9e3fe282bc2710529415641986f712e5414e3749051929e25da827c3db07c63fda802cd79200a35ea73dcc3d200630fa81bd03316ea40dc73d5049817602f44dd8ff30a66402c7fa5033a05e40cc8245037a06640dc5a1502fa09a40bc5905033a05e40cc592504d96322c6c825c099136e147c04f89b4a0932cfc5aa8b571e4a2ce2817d02f20522c42817d02f1d0a2c02817d02b205e2bc2815d04720562b7a823cad715b2410603989b709ca01bc4da5039a07e40e45e3503f977240245dd5039a07240dc8198bb51746411481f8b5916822d0c5978b2301862c6281fd03b207240ac8178e85206640a45da9045176e2e7c8218b8b16e640fc56f8af120822c045888b24a08b2e945d18a0b1691410e5d28ba316f6283c5be5041a05640bc7429029174a2e8c5b98b7516c22d8c5aa8b3f207e2b7c5788b0116222c8458c8b1b01ee15644db503f96c62d845d28ba315ae2b6407c855b136d40e681d9039174140ee5c99001172940e681c9033206e2e3c5c88b7b16fa40ec5918b431cf62dcc81ecb61141a2d8a73dce7b16b140ee5be8b7b1632280c58d5037a06640dc5945033a06640a45895033a0663a145815033a05e40cc5795039a05640e2817d02b205e2b82815d02b205a2b32815d02b206a409c55b8ab9155e2ac45508a8d150e279c5445039a07240bc81990372052)) (q (ReplayFast.packedGroup 6 0x4ce6449888b1ff14cde05480b91fe54cd680587daa0af271418482c7008e415a999cee11dce488a998c8e111be274a997c9cd256f10a496752af9fb64aba931c9b90d3a43b42fe50dfa1be498a7c4c56b23da3e247d792b6a65b26e41cf8180a65723f44d29054a6530c9c993c2c906b14c9632c91d6a06b40d455a52a7a54e3142991d2a718a54c869538c54a63f3284652531d9942329a98dcca119454a969528ccca6334a946675317a54a332a951d2a319b94c569518cdea6274a8c66d52a1a542367294fd29f1b894a7694e8deca5374a6c6fe5299a5323812949d2931c59497692e8e34a52b4a547235311a54e315a987d2a718b14c366508ca8a61732846555309994232b2983d2a519a14c169528cd2a6074a9466a5301a546338297fd2a319c54bf69508d9ea5f74a846d052f9a53e371a97bd29f1b914bd694e8deea5e74a6c6ff52f1a532381a977d2a718b54bb69518ce4a5d74a54724503fa07e2f5a974d2931c5d4b9e92e8e36a07340e45f852e58c92192c20252e3a4720cf44cb52e1824a04cc7fb52df85920d8a76ccedf1db2039286fc42b21be2732895c04700a644ac4da52dd8916121c4e952db809e01443b052d79372032c96b52d99372039c96bc20703114b56825851b01be4b4e02289b4a5a3273c7cc8f9d13214b3e22789cca59b26e42fc8f570bed4b2e4dc88972593193c2fb52c7826226d2962d041257a47b441492b6a58720a491852c1a08201ac2b78a470ad94afe8768ff90b4217ea95ed04100e215aa95dcfdb1ff14ae60508ff2a56f3d347fa52b5937206040998eaca567225c44f8404a56317dc2ff8889255f3d7c7fc52ad82260d62955c55122a94aa67f68ff8a13b273c22c89bca3b7476c2388994a06f3d148aa508b9e8e3d248aa50278a9215447fa50458d4e145c2d786590cf940ee25089b4a05b0a5c14e89d0a08f03b47f95043a1da1a52818d03116a140e681c903fa07e410c817904d20523a148159047205a40d455a8aaf20762ec45d1909901962cba821d043206640ec5d8904516a1410e81d8bb3214a2ec48218b86a06340c4792909916a540c68189035156a40b4823902b1d0a40a48268f25166940d681a9027211229dc53a908b150e277c544503ba07640dc84d8b6316c242745bd8a0d16f94a9e6269119189d4a9695289bd0dd63322952c23b19914a8e95189bd254a26fc66c824919ad4a8e95189cf19b21c2c66b52a599b2484c66b52a399b2484466b52a19b32402c6cd529fa53e26dc6e1832f1b814a7e6e1883f1b814a766f490111bd54a6e6fd92491bf14a6670090151c054a567218e45252a4a5e4ab89bca52b39148f48e42a52738a494989cd083238aa949ce2911fa38aa92ece311c664974931d1db139d497692e926313994a464dc889b24514a3e7fb9159071e101a946c93f1f4e1d92945d15921914a260a9814b13a14a1e68687371a1d4a166908d230eb21d344e9528391f6250a940c189030249fe1cb9218a4fb01140c0527b815a02cc4e852798b4e17da93bd277048226da93bd277048a3fa47f8824312ed49de164883b138d49d64e689c51fea442449f8fa70ec549ce90c91a0a4e31ae44dc50dda3924372937c693137549b64e3879b0ad21e5a92fc9bd0df2497a935c9c709c61cd43cb5269a01e3fd2933cfa91fe9499632e81e11375498e718842b1c6549867298e54a4bf19648aa525d9c62437c719525ba4aa26e292cc83b12ed486e32c921aa4af05140a089d0a4ab48640c35253828e055c7fb5241a482273a928d0071fe9493e2048f0b0809493605182e8a4972f6c2e58bdca4930e841d289cd113a2712923c9c70f2a29a43c952458606013c06f5243893a26d2920c90b247148fe4e791db247148f68169046a4772734182844ea473264c4e7523786020d6291acd0d0e86343a919c735136948c6292852b1fe948be4ca89cea233073488c89bea45b1e544e3522b931e273a907c72b149e1c92909d213241d48a64dc85a9098617da913c409080a3c647858ff6a44b10642098978a447271c15a89e90571488637f8703137a07544dd521f8146025490ec331066a3fca906d20d226a47ae8f580b901c143761ce90dd1389486e4dd86f90d361a5290cc14f02863fda8f5d1d101be27f48f552178852113290ac76f0eee274a909c2510e0226f2908c24d04ae26fc907c70513754836054809101cd482e4e6899b1212251a904c9cd1346251a903c7490ea246a2902c7f910063fd2901c9ab117a25ca900c03f014e038a832c31f06620d828a4c0f122923fca840c9c5136a1cf476b908120ca0a241f78422a3ff271c1588e83057147f60a4814d13a147ee36c91f98dfe1ca28fbc9b5094e28fc24f51f5808a024407151dba3b6246c4dd51f39376078410e51f18562271a8f7c1611fed47b62ba89b6a3d702747f951e992a2117c4e751e792964796458897aa3c716141af51e18566271a8efd1db085247764a289cca3b7437c21889cca3b316144db51d79376473c33081e1137947564e688112375474e49e89cca3a303844f080e4a39f086c4dd51cd8e061bfc4dd89bd03c2086a8e5c44d139947262d389b8a38f12f42fb51c5939e267c48587031325470e13882b0a383271c1598a2d056d46fe3fe87f31fe946f64db8571148215ba8ddc9cd112a24f28dccfc51f7a) (q (ReplayFast.packedGroup 6 0x4c028c3d035230d45c681a9170a53f40d494f52f9a06a4be294dd03525354bce81a92f2a53340d494c52f1a06a4bc2854d03521514a4e81a9292a5d340d4974523da06a48f292ed03524b940c681a9030a7eb1c443a353f3909e1ef29f8c84f09d94fbe47188d2a7db257c4ae53eb92be23429f4c25d05194f9e19f828aa7cb0fbc0b4503388c2079a817d02f20654f8e8178b6aa13342649f1523da47a2d9a92ed25d16cd40ae8158b66a7c740ac5b65031a05640c2975d2eb1c9d40a68148e4ea047386481150979c32425a848ce17212d4bd697a8e0ea09b413470752fba5f64242857d0af21214f8697d8dd4a7bf42bc6ea50059ac64012991cd6326454f766b09322a7b734dc6a553d99a6a352a9ebcd371a99405e80b8d1ea607405c68e5317a62e3472984d309260546168c29302a5ff4c2497f53d5a30a4bfa94bcc6d190542866368c849cf7308c73d52f798464bda81cd0391815429681c8c08a137426c8525033a066428291ed23d169940ae8158b4ca4bb40ac92e50899ca23952846ca872119423e544908ca5cf2a1c973509595124b9a94ed29d1c194bf697e9094a1234bf46eb4e85a5fa3742950d2a11b9d42569508dd2a05740ac59a502fa05640ba91ed02b24794bae72092eaa05338fc97552959c7a4a52811ce212045425e70f9022a04b387481252f59bc64bd2826cde125e94bee6c892faa15f363c97d50059aee4012991cd75200942f66b990bca64335c485e50bb9ade42ea988cd6d217542e66b590b8a61f35a485c52efa5de349a849d0931a294bbe8498d10a02f33f480b531799f6405a810ccf920414a8e67b9020a03f33d480f531599e6407a80eccf12039406e677901ca6034c0480d501999d6406a849d09320314c068498ceca607331c98152ff998a4c0a982ccc326094bb66609304a60f32fc983517d997a4c1a98cccbb26314a9665c9318a30f461c9525313996a4a92849d0932625461e8498cb6a613327c9845185993a4c22985cc9b261544b664c930aa61b325c9865173992a4c3298ecc9326394c7e648931ca2e345c498f531b991a4c7a849d093263545c66479093a12631c294fcc752127424c63052f9a126319273dcc391cf54bde61d8e7aa16f30dc85b517b986a42da85acc332169460e61890b4a16730bc85950b1985a42ca94dd29b21614a9e61490b0a127424c953529b9856424e8498c10a5e73054849d09317ed4a665fd9093a1262f7a978cbe32127424c5e650a9a1262f42856cbaf215942ae5d690aaa5274a4c85450a7975242a2849d093214d4a4e8498baaa14b2e2485250a1970e4292851cb8521454ba697490a0a13f2e048505093a126427a974cb832127424c5b25031a1262da2817d02f2061426684c9030a127424c5a5525d969e424e8498b32a47b424c59b5035a06a48f285fce59217d423653a908ca5cf29dc8465023a0464b9a812d02524b9408e81192e8a04b409494952f5a5ea4bc294ed29d25314bd697a92f2a53b4a7494d52f5a5ea460a94ed29d22f54bd66f392f4a53b379494e52fba5f64bda97ed2fd25f14a86950929ea5f74bec8b852fda5fa45ca950d2a122594bee97d8db4a5fb4bf46d952a1a54236c297dd2fb23094bf697e9186a5434a848be52fb9b2e4bea97ecd9525f94a866c992a0a03333a480c5303a6064bb2982d30525fd4c1e9839300a6334c6498a52a5a54a4a8a989d31319664c5a98dcc8b263539ee73d92eea16f42dc98750b5a16a4c42859d0b3264142c68589322a54f4a9c61390aea14f2e9c853509f96fe427a815d02b2099424e8499096a05740ac8145093a1264252815d02b1d09424e8498aed21222acc847508da11a422454551e9a3d24a5a9e9ce571cb242fa9e8c23b0dd626f2962c07125894ac695889b8a257013c89550458dc241128cdd19b20d14936805924ca5ab145c96a51fba3f626fa901c6f12405473690991cca27344e44df53cfa08213aa9e6c44b1399476e4a891daa1033c24840520fa41e26fa8c9d19320e944a689489cea797403c18e53c9a00e023a9e3cffb00754f167fe8062a78740541dc53c1a012048a9dfc22d13794ef623d89cea7771b544de53b98e5226fa801d0030c794ede39689bea76b1c9c4df5001a00215f29d9c6cd13794ec636789bca75f0adc4e353ad889627329d5c98d139d4ea62b889b6a74f00844da53a5830e26e29d1c18113714e8634789baa73f24fc4e6539d928e27329cdc6d313794e6634b89baa72f1a544dd53958d2226ea9c9c56d136d4e463cc89c6a71f1e4c4e3538da012166a9c5d0070a1941260559048a027404c4415389a01a1fc29c3c76513894e167fd84b4a70711f44e7538188f2273a9bfc483139d4df63cb89c6a6f71dac4e25379a02221ca9bbc49f13694dd67ff8080a6e709ac4df53718bfa26e29b7c45113993b5676a89cca6db17e44dc536b8bfe26e29b4c5f713714d9e2fd89b8a6cb15bc4db53638ad626da9b0c573136d4d7e25389b4a6bb128c4da535b856a271a9acd00b05d14d5e15c89c6a6ab007c4da53539ffe13e29a8c76913894d3e3b189c4a69b1d9c4e2534b8ec22712957cfed255d4d262c28570a18f0684863534783b6199c4dd5345937a3d7c7b086d2a68726fc4d989bf0dda161439453418592101299fc0ab0126039299ec791138d4cee04d804701bd) (ReplayFast.packedGroup 6 0xe748d1554b936e138caa55555860a0b24a9b5553a04e4552aa8ce13289e3842aa7c0a71fe555366c382d11b09552ea5e93629d2b3a540705057938a0e7482b544fa89e413aa81c3232a0554e641d9539138d55266918a271a41551e686827f1a1d5516516835eaa87409c9c95473a20a130ca3980deaa83540c1b1553f96c6154c5b0553d97ba53fc5ed553b981e431c6065539858a54dea80883306b154d659780bb166154ce63b931eaa63010405a80e0aa5f35445158d4ea9eb4e84a3f94f4aa5b16b49b3552ba5ce124484654b1938e139ca5855299a1a1cf46875527911a549639d9378aa4735446a782a305362742a90c3911fed4aee02792ba9faf48ac7eb9112aa3f2f7482c8bdaaa3b1a744dd526393721a7493190ed14864daa828c6e720a1546e9528d8b20364c4468b8d5b2a3334a469f5517a5ce124c8464f0b9e16545678e8ff6aa27130c88289c525770c2406f5345a68a4aeaa88c5af0b3e3fe2a43c04d290d417e403905eaa1f35441508d4eaa1b4cdc072550b965e14b459854a9936e1ba4a5491bca2f34cdc8bc54fd98ee53f2a84c9bb266e473c21a8ff2a9f31554a7c550792e6298c4be5505929e1b8c4bc5503863e3fcaa58c9c70f5a52c2a80c83f107a26dc19489c6a92f525c4dd505f9136417aa7fd059202a47baa7ed31f254a406a9f0d01d1a8a357c990931d1a82356c9f054fb8b6626d2a7cd1490a9640347fa54f7896e274aa7ac5331fe953ce48891dca9e3474c52f939ca9df0e8c8d154ed826249f2a75c739266953a6033806913a1539e373894f12f5539605e8ff2a9c70ef47fb54e1a2b24e0aa6fc9b72096026c9b184e11369537688894bb1ff1536e88886632735536681393b0a9af465c18194c9273d53568789112a9a709bc8f854d18592271aa67c8b5118a3fe2a66d0ed12224e5aa65c9072739532644d89c4a4d314cc9348ff2a9671754a5954b5a7c6428c8558bd32969531e01f80e11cf241a27aec9b50e6a3d748d254c5a4924e92a61c9b90d5243b4a4254c19aa20a7c6a754bfa08201c49c954bd8a2214747fa54bb937a409c7fa866b277552e624791f6a83f273c8aa93b11eca507a86ac9b9290a4db44da910521a95286a508ff8a1e73ed487954b79b96373419983371fe552d65f290a717ba427c3408b31206952ce2e88ff8a9631cd499e54af9076271aa56d08126ad52ae374894f12f152a63fa87ff204d529e0ed81d5276552960ed81d522a9528e26e9352a05b02cc056902d266d52869d88f6522a9527e4148839293552764e789cd12124b44892549b936e3fd4813851123d95246072949123aa2712a4cc82f138d525e33490eaa92b1d0c8da549387be0f5c7fb549181ca27b4073548fa04e46f2a46d3370441522e06191cea91315542a58ff4a90f01044e8548593724dc451e936ca90726d4023827100da448aa40c3cd138d51fe9d08f49272d51f68489028a8f7151c2a789d2a8f334341398d0ea8ef303c0cd8c0ca8eb226ca105473813626d2a38c9bb12263e949d0546f8b86171c8d451f3a73e3f744e2943514d24e1a838d07123e626f2a36c9bb24623fd43329398a8d7456482791c4a8d309bc8ae54678c2e18447fc51c3938e0b1c8e15465936e1384a31c51526c547364e792112779475e8eb91cd28c348444e7545f93160fa44e751db9e1e476ca278ff6a4e7278c09a9272a4ff192c322914524fe4e8aa2ec2692181516e4db86dd204e47b2a2cc9b70dba409c8d950e587460b348725457955e014455854559c26413c70854539aa2353ca24877113a551465ee815117b543c642190f0a3df44c48f7544fa01246aaa26c89b28424aca8e1c9c700da470aa25cb6301d62d82a24cd510ef6353aa23cf971fea3d0c7a2938ca387470c4e34f5b9eb63d649cd54459eb63d5c9cb4f5d9eba4382879cf4721e5510e90c9194a883242c937543f9d624432a1ec735269550ee8e9939f11f250e64898ff4a86f221c4478ff8a86b27144e68887273e3f749a7543391fe223ca18c73326f15066a0c89cca85f1e9c4e9542d87160e4c7fb542b9b96505c6e654299c2646ac70854278e6a271aa0fcff92362507aa12c825119225faa11c9cd101e46eaa10c2cd1389507e4839238a82f211ca0b541d84fa45729f3c3ed210a4f9c1f8541b84ea4572944d25725123fdaa0cc907110e4e7aa0bc8451fe950564de90c72735504e2918ff4a82335443ba8d4ea81734cc69793dd2815503e48391dca81b0b341d18404a807431ca01540b9a8e350c6ae8d5926424f869888d8d1b164f847428ddd209950267c88ff4a13b1be4381909ca80f06347fb54058dfe26f2a01c659273548de1669236a80344644dc916913e24e929ffcf4f1fe94ff621792cea7f726e402783a327453cc67948f31234d4fe69c88fe726794fde26f89d2a05734f46ab52e99a7a354a98ecd131a4940766898d2aa6274c4c80e5019a626406294fd29f26394a4e639931ca63731cc98d529ba536318a953d2a718c54a6694c8c12a1532fe460952f9a53230628c3cbf91831424e5e78be0a14f2f3c5f3509fa13e429a977d2ef21264c06980918722e345c494fd29f25f24a6e94d92f3a5e64a6694c92f1a5e242a4949903125d140d681a902aa13340d484c502fa06a40ba9f1d03527c54bbe81a92eea12740d48495301a06a)))) (q (q (ReplayFast.packedGroup 6 0x531c4dc5685859a0c0c1ac55c1ab8227327eccfd91fba48e2b41cbfd17fe2fcca289092a1ff1fd487f89cc9eaf3f447ab8ff8ad034e5c7d59398acff20cc4bb541fa83e266c4e74f139e263c4486452fb936e161437992faacfb0b441ac567b9332539ab3cd10501c159de20c88fb26dd59d68a78ee9251559ce41989b6a5f720cc9b153dda7ba35749908d8d1ab24c446c592fb1aaa4c3c6c492fd25ea59c66ef916d2541493620b82fb064609ec926566f8aa64f228a4cb6316c254fc8a489bcacdb3fdc1c5842526dd59ae81296699bb6599e94e8e14accb26d484780132129598e59780ab1661598685595f0aabb0e2caae55b787261054adb54dba9b626f2b2fd337239d5976658822b195d56de13e95b6acb709fc4da55c1873a5702b2ccc0f0c163032b1ecd8d25f63a14b1e5649ac92348ab2bcec113a1595628c8ff4ab2b56548ac5653a1da578ab28c47706b5587eb239645226a587ab27d10509862714181964d9d2a037ab25d36d14aa4d9aa6dd4db1ff159263ab8d20ab131fd43ff8ff4a21b04940998f1d221a5622b21c9bb07aa590ab23c31f06620d72b22cff3226a0c8c1ac5643a2b2590690c963f83ae41baa3cd06f02de07faaa1c9b7297a550a941c9cd0d3e4a0aaa3d54728f226d2b1ecddd209958ee5ee94b317b549f64888948a33b467493e5639a72645548259614ac6f11a420c8978a9f70114a7d56359372014425f92c72659532e44394caa9e353c44e65633a4464d6c9ab904124861cf44da52a99fae4aa491556319bba425c6ed929cac5f386c8b59090ac5b224c4819378ac57348c3a98d20ac5347bc5ed56279192271ab12c5cb2781588e8ac8406ac430bd4b0fc33506b5587690e835aac37076490e914eac3343b49b35617abce104c4b95615a68e07fa997c6f90dfe4cbab09c85306b14cbe4e7932f1375584637c86ff1376583e21489ceac1b0f141c98404ac1714544db5609880e10141e29158ac0f4d8caf691ecac0b43ec2025603a23a4d929b0ceaf221946068c089b7297a526c4169360ac030f249a055ffa20a4d3aafed249088e474aafdc04723d557e64df86b9218157de908824b277157d632295f3873e26e2856c9bf27a208e4a0293b89cf726fc36e93b8a96b273c48488472a53253c88953e1917a268c8d888f729cd570e198835e9f1f3e3cae193e0a8173e3cae1940aa8af515ca9494b4a5fb570c97e52efa8ae54a49775301a8ae54a49805171a8ae54a48b852f3aa52515c97952f1a8ae54a497850a5a14a39ea97bd0a525ed40d6a949034a13354a484c523daa5248f292ed52924b940c6a949030a5f354a4a2b92f8a14f515c853502fa05e42b29f1d52927c542beae190aea53f515ca94929ea5f7570c97d52f59f1e4bd2849d457212541367c7904ca53b3e3c94e53dfab864f7a742d5c31d094a86ae192a0a53354a4a2b9298a53754a4a2b929aabe3515c5e955efa8ae2f5281fd03f17dd463e403918eabdb3d1c7d78ff4abd7106486f89232475559eab38404abd3130c263932cabcf23f420c89cca1ff26e43f990ff1389441688280511371439e90889cf0e061bfc4dd90e71379579610680e4a1d743ac4dd5581938a1cd4ac055e3a20a01149b653738e161bfc9b955e1936e409c9d451fb937e1ab48fd55df8f5e1ecc20255dd938e0b248f855db939a22144879208a07b0b2481e549f936e1ba4a4f55d98c0e180c4e9550591f65412aebd0df12164322aeac7730eda274a886cf1d2219574e28d85ad0cf94d864db9361149a4d8aae8c9bd276229749d955cf87ba0e3c20655cd84ee1cdc4e25407831e501aae5cd510ef2353aae4d3a720fa571e74389d0a8370e54a0d55c58e624cd284dd30f21724ba6a9792e8a07b0e7c2025039905225544bb51c3a902470a9a3c1dd268e26f2852d03f214a2fd45f9903917b628545ee502faa5240bc5be8b7b207a426aa97cd652a5e359aae1cdad060e36ba7c7ce0b21f6382281fd03f28af2f2409d8bcaaa532ac4a9489c528ae26e42678aaeaa532ac40298aaea0732fb481c509ba7c6426aa3cd4792a522712a6ed4dd13793e4e7c98f8f2485570618491caab7f4e944f89068aa7751dca9d89bcab7b130c92155af83b256baaddc5a1136956e668682771a1d56de09f915cab6b3c6c7fb55b3a1da53fc83755b194b625e2ad7c0a9239d56b622491d2a5174a2c4e755aba5ce12348465469873651a2ad4ce97239d4dc682c9370a3c34784512935aab4f1e043bf935caa2b493ca8a8408ab4b0e74ad1c2cd080956862048a290819567e46c9238ab3b4444acdd3b11e9a4e6aacccf4b1e9e4552acbc9112b2b40247fc5593a0124562ac8c9bd22224e6aac7d4b3272d56368ee8a6b2249562e099944eab134b84ac3cf0f20dd561687695838cc64e5aac0c4c32695530e9b48fcf298555fe095957d83ae07faabdc9cd0d5255e6488939eaaef465c403835aaa430e64a9055759e964382a71c40708120e2ca715573881255c609c812922b155be1df8ff6aadb273c20a9159219210e4207556ba6c63d049b25569936e13848de93631f6a52f2ab3d24f08120e4ca8a5565936e138428d9362aac73eec4bc55619f163e7c81350c38e824de2a8ed51d2185557e34e86592185557621291caaab7404c7fc555993761aa44919396aaaf0b1c1e68404a347) (ReplayFast.packedGroup 6 0x23ecaf3968703f2476c47d89cd0cf619e433886750cee579c9248243046a09044de89b7120a240c41d8581247657ac18280df220a5be44dc936726d21c5c38f97192c1e25dc9cd915511664abc81395f1247d583e4a9894f2c1e5472b8fd249073e0e744dc9369138a0c14a39571d929e1bfc8aa571ba2321914afa94eca7fb273417a93fcae330e7c1ce89b92dda2712b8bc9b9097e13044e283a727455c2e273970aae2b1d0c4da57139db20be4967570b809e5c2c4e2571192225472a20c9cf1376510448590f322255c26b8489baae1f5c340508093266e44d4070570d81be039c0549134ae174414022923324855c26299926ea59726e426192caa5b7011491992daae0f26f48889027277629949d954c9808a011cb8294c913715c16022910526d1408e4db883f2bc155be8ac84072b420e34ab7529da53a408a84bd29d212d40fe81f8c06abdf40fc602502fa05e57ba8edc10f136e161c08a89bea51b1fdc946564f897a593aa71d60d29c549ce93989b89e333c648ed54018c9e50027c4cf89136d56f639895bcadf30114b7c56dfadbe26da784cf09136d5a8632496a0ac6f4f44b1b50ad847e42b2a39c4cb28e5537e04b94deaa2712f4a894f319eee3cc2b16c5af2c5943d605090f4ab6f0f14adb55fd91fa57f2adfd5bf137156c6ad8897caa2f545c4da55bd9efe3df44da84e3297a56f2b81c9b509c6490ab80c8bb12e55bfe4a79154ad6f34fc6a096b71a753b5618283071da95bf61908325266d5bee4df864f1362483ab7cd105009e46944e256f7939a0c1495b56f59176546e3d7910aad0710a4b3d55f1acf6474421489bb21da14cc9d050aba7c6428c85595f113763224a9a9173206a45f484f9315214e5a0c68c8c171a5a42c46a18c671abe31dc990931f2a3658f2b79cf9d23b952b69a68f9b2695557eaaf89baacf723ecaf392cea3f726fc4cc91faaddb26d428d96f18986469277fd38314464dfa782c8c326f15b96b7289beac5b230c399962cadc334b46948d431a7e357caa656e58c9e1ab486056df8a365ba62719362a50f551c94389c69e13160428b9362a31b269c8c656d5a7b2502a87ec9b9025a43f2a4cd4992daa3c24b7486492232579cb6f83552dca5b9cb0296e108ca26f482a8f04adcb3c2418296d52dd20c0c32491192dca579cb6f8307069e0d549248eff2de24e7486f8f0508d2448482a88cd2dda1022782c237136d5b8632289b90c924464af396e7080e5814b7084651e0a3c54417967b2432271c4e796bb27495bc64de83052daa0c0c78496e90c924464b7295e72dbe0c1c1a7835524923bfc9ce90df2de2233446484092ddb11a40f581f32dda3c6ca5656ed8c8a5bb44dc56f1860e5b7caf3830524924e7486f96d51e12192432289b91dfe5ba4b72835508d207ac0f991212cf6271c4e796b92ddb4864b76927eaddf412c04b92faaa0f53a40dd4f099e1208d44de8303138a0c14b6a91192dca5ba4af396df060e0d54a4c96dd137204b4af38469048207ac4db883329565b84a8389cf249243ec9ce916721be050c8bb96ed819e46ba784c235137a0c0c4e283052daa5ba4af396df060e0d141a7835529325b7478489b8a93308f44df4f09abce27148dd85ed139a22549ce90df0f6a446438e812d08d209044db883329562164a8389791f4622fc45d91e9138e4dfc784904100da46044da4f09837647c478e8f09210248640229068adcb579cb6f96d5060e0d54b729119060a0c0c4e694f1138a2254b6b9498adcf101497296e6add7579c23191e912f55ba6af396df2daa0c1c1aa89bb2dca0c1418189cd29e2271444d889513720744b6b9498adcf074c4df56e5a4921114a785499880a579c23283cd293225cab71c9bf0df24ee2b70c40508ca43eca8356df934a0c144e656d5adaa269418289ccadbb273444d86b923a55b6e8d796d9a1be4e72b6ac305139a23f4234823d137e5b5435c96d9038e26e2a56d22329595b66b6c8833048226dab6cc23d137e0c144e688fd08d20c0c4e28307068a0d544b989792dae4e74b6893b50b0a09044db56d7a4922254b0256d1a1be5b42b6ac9cd060e0d1489290c120f25b0442a96d112f15b4e8f48978ada347a44c196cf939e484486256cd8e064ee2a58c9c7105e52c2b65c30113895b2603681baa9db53b44dc56c798ba4d1c62f56c58266107c13c915cacbf26ec0ea965ea1eb0bfc20b9358a887510c4dd5681ad0243d49cc56c3860e0c148e950d9a1b23eb44b9564bac9626e2b60d0df08864492b5fd43712915af692495f523a5582677a83972c115ae61ea96b8ad7704cc0929159251e5ae61de9140ad6f34e4aa4931caa9b356c85e969b2a995ad64e7833b04aa4312b59c33913a15ac61f389d0ab534e1c534934e9d3f3a7cad45635899658d2b57c9c709ce491ab56c39722b95aae876964aaa9b58bcaa68d8b2c795aa646496a7904a25dab52c3bd207940de7a09036ad474924afa939ead43446432294ef13715a7e1ea92b4ad3b42f4b1e8d8b2d374c4485d952f1aa95a662c08241136d5a5e2148452ad2b07640ff5693859a0d6ab48d23127415a3e19b968ea88351044dd568f8666505c8038ff2a34f122424291a6ad1b26f44a7939aad17533c7fc894b12f55a261e690e2a8cb26dc2c09464ad0f273418293aca217271c39a910aa98f)) (q (ReplayFast.packedGroup 6 0x42aa9eed7a127b93e3e94397a11f1d515eadc9456a5df5b1cadc928725dd4c06b6395b9260145c6b6395b922e14bceadc92f2a5e356e497852f9ab724be284fd5b9213d4c0e9439302a63b4a1c98e50afaf4242ba80ed28720394a7eb6395b9253d4f7ebd093dea53356e494c5317a50e4c5a94dd5b92d8e4a6a953d6c7254d4bde97b96c7252d4286b6392f721415fa6b638c66afcf4a1c68b57e5af42362281fd03f183d40be8178beaafc740fc61057e1ad8e31a2befd6c718d55f769438d18afb74a1c68d57d9af42362abebd7a11b195f568178be8af73348c3ad8d20a14b357c85257b3824e04d47fb5519ac565462a25cb6328965eca7d9cfb32f713b067608ea513a15f4e09793a2afa3584486789bca4bf26f436c925ea4f349e44dc5783936a09d409a9354a573024c95c544193761a94a20540b8b6e168c7fc518b8dee462ab1ed7a11a6634bc6a48d5d26424014b1e940b1b165ca4bc157cf85925ae2be6c42920dd465e8ed9196a7e74fcc46a52c9a59226e2be5c80727395f265978a07166156ae97b902f207e4a1cadc96c7183e45ec6358c7f27c6428cb308beb1802306c8c18c6918f64c2c97692a31a362f945fe8c172162319c63b930d22fa4c5468c9549252e4bfc98193db136a40d484f909321524a9c94992a52036345c6978d431abe4014b4e8d3f1a52407494290192b5645c2b14d62917b957be69490a59a7e5a76bd0969ca46b0c04183934eac270b44a809612a13740ac84d569d9ab65a7281cc6e92071411e45e89a90dee59fa821d04313753a768189035211a2d8c5b091491d3a411c4db55d9a2221d54aec52f7a07e4bdc91a89bd214a59646125235a07e51dc97b503fa05e40fc5f49235137657bca288bf2a46b40bc81f8be92bde551e9258bf4a50f4a1c4e29547246a271a97bcc1f25ed5f1e49a8307259d47e64df86df23f15f162f8805127455f0e16082cb13a15afe40796bea05f40bcadccba523b62e8a91ad2352b7226d2be0d00d204d555e92488972aad5efe6a18d291abe34fc802954caf7b58bc81454d190765344a9b56ff937a1c24b7f57bb916a5edabdccfa31fe95ede4a989769fd73fbc7f59238a45b0b4416489c709d248b2b76c9b50b5a5bb2bdad08f002a4252bd9c55713795ec64dc93392c315ebe9b397ada86243b2aa4cd331a8e352469c95491a594fd663d9172aef34814bbc8ff4acd33a149508ddd2cd1416e3c693cf20b64fd427757ab9e4206eabd4d35b1e4606eab2dc73d2cb55e9e1dd83c31fed5d064db883b2e815e9677d8ef3211240a4a2a9090af4720e44808972af43361c1688d84ac830e644dd96412a415e7e4df84292c2226ecbcec6a3276d5e6e18f9336af33437c9cf5797863e0cc41b1579587264a2abc9d4e926b55e4686f890b247554a64e787092a515a464dd89131f063df43559690a8e351c4a3f8ff4af1f437c924892726dd5d664e686a52eb15e3602791052b515dae4db93632ed646cabc5c9731fca25e2bc4c97914da25eabc3c895112e271402789b8af0b132c9a557839a524c446a28d58a6e34dc44dc5781a49224c49d6577f838e0f54206577d935a25cabbdc9b710625d02b88c9bb1f865c42bb1c9bd22225d8cac85779a23a5712bbbd105008a5d544da85b323495dd64dd9151144646babaec2f72eb95dce12593b6a387516481191c2aee3273c77d845525155dbe7f893baaedb0c0c99d576b906e409aa19c8c728655da683a89e5274d5d9e8ed81132181465e2a09196aecb11cc207558dab1a2732bb1cfbb27755d864e6888929e551768ed911928b95d7e4dc92192b7d5d7619a835eaeb726e40e393faaeb32734485899f2249472602291c929915d5e02280dea9f70cb419389b7138e5d54a7d96f8ae675ccc92950e784c244648739078a8c3098488c90c1276e299ca3057558a3601144da5753a3b6098c9dc5587a6c2561ab05d04100e2582c9b15017991240bc5f4903f180230848bd8c6b18fe44b497690a5252e4f5495190171a364f8c851966117ca2ff460e918318d231ec8b9917d262a346469993d7206a427c84991872162319c63b931f254a406c68b8d2f1a924c8c85557518d4a244c9cf55a9ab522712b4bc3052d2d5ac61f296b0ae9f48741af574d841226eaba5c6a522715d2617e9358ae8f0d741ac82fd243950be4e295430e9e1fdc79c514ba296081c0734f39938a1cd49c3937b1e7212dca175197a32e0392ba2c6450d7241e2ba1ca1d03fd5d062749362ae7f013c071573d8de222f44bd51e1938e3c5c79191e0a7ef136c9fb573b801a003c4e85739adf2271ab9bd207269d5cd641495e0ae674054a59572d91f65cb2b98d1192bea4e8ab95d0412e555cbe37c89baae5b0c14b96558fab1e26eab96c9b92bce0e7c9d6572b907e03f49b157299a76552469c572791ca5c968db8fa324555c8e8f48976ae3b5c744de5719ae3209044db5721937a273c8db968d11ba44427cacf951fe954763d5934eae335c648ed88fb139a19e433a95e72e3e5a1ab8cc1f92e32271c8ed88fb139a547411e89bf0b02161418282c906b2039419180a922055476a8e823d137d4aae4de8955255554760fc9719138e476c47d89cd0ce219d42c085850e2e57ac18282c924de03941ac80ab0646440aaf8c55d20a55c66b8c823d137d583e11a89bcae33) (q (ReplayFast.packedGroup 6 0x1bc4b9052bfa57e26e2a07d40f13994a3694689ccb077013cc1d588bb11626fa84dd09b137d5d2eba589bea87b50f44df50b1a3b642c286ec6af21b95fcebf989ccaf8f579cbe355879de2561aba8d75113995c467de9710ae8b5d144df57318c8a5cc2b8bc4bd2e2d626609d85b8b12f0b443dd5895a2321952c49d0fb119d61e6c3c89beb09b61344dd586f878e61bac35d86b137d5f1688c97c49dff3bfc4e75781abce5e02ba9d2132ea55576aae89ccb12344d4a86570190765c02c47cc0f03423032c46cd333039622e37c86df20f162269188542a03731dc5fe901ab10f372cb478dccacd70f647fb509b8b0239eabf4cd472a9234ea859d0b32fd15a6eb4d909b20525f64bf293d31d0a4a84b358e4caf6f1b7cbdb5885937a1b7c4a99414aa5f04ec0969366a8db5a3c1af56a7929a5a9aac8c9bd0dce5642b48d69128d94c8699097d6a5474a8cbed4fad9f5a444ac0bcd3f302d54aea9589b4a4bb543cb1e5669ad36426cb344f25b06e42a291ed23d1e4a4972802c9591fe949064e7870924814c563fe9314a6474c8c802952f1ab9618e4e38d6730c5620e4b39112b103253c8db9441255e1b5aa8cd42b2a3161fe82091f0a12750a4af79090a97352e44da550baa163fd459785331661406e60b97f8a61f4074b5b8d451ab63554b4d930f2cd35f64bf29668a997532c4e64fe59fc63f948e254138a52504a858c30126754c5641594eaacc34f6c94b581d937a32bcc0092a5303960ae4df86df30555ffe4df86b70de25ffa851d03f22f65f7c63f92f7225a4c2498b97d527c6428cb308be51806306c8c197e118f645cc8be93152fba34cc9eb8bfd182e42c4bf48c77263e4a9480d97e71a5e58f46a4981920324c6c95390a92126427c81a8b2f166214bc2989452b05340fc8bd97df18fe4bdc8969309262e492cbea8c031836460cbf08c7b22e645f498a97dd1a664f5c5f9936b17fa171c2e18c1728a642c4c14963cb0fb386c848587b9166230c7fc5879a76a295c9dc58778dbe5fd2a07cff921d2503ac3acf65255161ce4df86b90c9e60aac38d2dd26b961be09e941ab0db40fc8bd97df2faa4f8c851966117ca300c60d91832fc232045a4923d213e424c5ff8c1721625fa463e930b25da4a8cbed90a9254e31e4986917d262a5f74b1e97e720364a9498f929f2a6a321ac1fd09f307d56bead789bab0d741e452493b4b0d33d0c84a5867938e359ca91963cae672f74b998bdaa51335446a7950f05460a6c9445865a1465982abcc9cd110e55e29bdd37b147e4d3ac31d4c12c7954964479524b0c33c3c9705849939a1a94c24585fa68e4884b46585da3b64ed27a0cf411e8a4eeaa58c9c7119252c2a6ac9cf206e5352ac8c9bd129e23dcac8585ba01e52f2b35d66b25295e1ebc389b4a87b1a94b715787809e4414bc3943d13895fdebfb9092b0b3305cbfc8c76b0af3e9c9bd5855937e1ac48605287a50e3f4aa8cd69d2a323fd2934cb2f166202f493457d393720114be9585387a20f0490c5851938a4d3cc28937ab01b60346ed5851947e596c9aa584fa18e06ea9f6cfa7132d421e386908727da1c3ac26d195143e46ba8d0c9b9007e05348d0584b85564d629f5d3eb0cad6126485958ca33726e4022919aaff743dc20689c721f65fea934cb2f1662542cb319268aee33bccbb8583b8be60114c1d5847a3de4d9ac22c1d92ee96106c2089b8b0874a249d25287a50e4062c20d21922ed60fe8499287a50e4c6ac1ed53f206960eeac089b4a6234c44bec5839873e5fcac1bd09f212560d64e6839f2d0d47964a991e4afff5ffc4df4e9f929a25e2775ceeb1d3e3fcac19d33926d960c690e8360b05760ac4df582f981e065c606582d938e0f4413e91f0af53271c1e097a8b05726648ab527384fa4d52c0ed0a920364a9cbf3931b1a5e4064c0e519b9372446c93f919b02de49cac14d7e929fb53f4bf35827a63e5fc2c12ce4d27a558c674292a12c61608e80d97e7304334bcc0c581fafce406c952931f18ee5fa48599477215160766a49818a86716d4a19581b88664a2ac0cd01d1a8a5adcc0bcd5f302d5ed6bda89b4b0232714aa48e1b22d64244697963d2f7e6042c0bd0052d39605653393b6b02750a4848566b9bba59aac08d4111fe9603e8088ff6b01b4a846aa980ba61e5f92c04c94d2d515ef6bde9260b00f0f349a05805a62a5f72c01c2c92d1160066079467181957be4e28d39250a57bab3bc8fb139a10a4b3b57bf938a34e4b1597beafff1914b4c55ef9a8657bab59c33b2d655a664df89a72d324302bfec3fd2705429698d90191f1f3e3c80e97291a8a4292bfdc82f2ef95836164960caff342c4bf457eba62a406cbee97eaa80726f437c9402afef40d484f57f59332253cbc453b3a7764ecc8f496ce9ddf3bac77796ceafe710a48e557f1a54a5fbe80d97e6a1bb0e7cafa90dcafdb0f941618406afd75f9cb1e544ba8962d8294bd18721625fa463b931f260e4c54bee963d2fce406c80bd2a5263232bc98d9477250f42a49535769aed226d2adcc955104a25d2acfc9cf2b22245cacf56c78f5e27127e9d01d1a8a5adc6ac969b1aaa5f649878e852fca37749508ddb25393f267e48fd329594a7694e916b2ccd5e86bd096c72b724a1c80b56b7a50e5adab30d5b92cc15b56bd096d4a1575b1cadc92872f42) (ReplayFast.packedGroup 6 0x42344dc8bf322fa2ffc8c3929b22e2659c98098052ff231e4949931926265ef4bf498209d273a4c75e89d0b2f309044db89ad2fbd3af64e783391d7a4ef2cbbc9cf0676029405790c506be3b947f95975945a5f0c19d835eb2c75404419883b06be658c4e3597386b60ceccb255419d423aa405f9540afd334ccbf45971937a1bfc4de8241136e1bcc4cc94ab129e4ed4cb7c55d276162ae4d398aaaf3b09044db86f30b025e72cb6c9ab21815f36be689bab2d7446432295f5274965a64dc864f1356622acb3c64f1356622e11e8235311626f2cb2d7c313a20ce41ad584b860a5514b0f84170646612ab05c06d136a1604b05596386765f0aaa2c305243a5514b0f5961939e26ac1218235137a1bfc4a798d9245657ac472897aae7f26fc2bf87072769644ec89973f25ae07facafca19277d546ea8d89c6b2bb579cc8855b5a49e56d42045661a62e5982cadd41721e20d7acacc65f2715655e71c97bcb2ab57d4229595385a21ed42025139a2721be452993b6a3df47bc83858c7860e0c1418198c6b28f26ec05489bb1fee4864ca3595193725dc4ca7c39730816536882853f01bd652e88492dab2935c6433e594783c65dd2c0ad81521815dce9099772afef5fdc8545945982e60dc5ff57d1885a5f42939c9b5026a49caca1d4b327496506a1b92daa967494c80894b2a33b46744dc4ead833a0654a1656b1880a103474996b09e0f10142038f071d5959de47d89cd073e59da92ad255137164feb0890c8af570e4ca16928b077e5eaac9ed31f25263224953924b1e495c2e6ec89cf2f7a45b4aa4532d937253b4c9b932d2e1626d2c73d8e72c3d64ee183830520c15d96bb2835aa83b04d41e2941cb07f40fc63f912d25da429c60d918318f645cc8be902125ee4f5498198051a664f5c84f8bfd182e5fe463b931f254a5fbc697963d1a926064ae590192c7660fac9cd339269a3f849b65937937204ec2d992d3265964d671d97bcb267577c9a85931ad1e513c9d5592f88e6101ac96c5ad325757240dd59238c82648ac94cf212701649e4c389ceb24b3e849bd59238df641e2c90c17b01bd647e0b99521033a06ea9efd3df1ab237749888e84b23b47a492c591ba20a5c3a9ffc9171fe93e4e9af8f9327fd646610380e2a437486c4dd53adabce23ec9d659178b0a21629bdd37b1389640e4dc86ad0b5a130cc815915a4ca26f2c89c04f01bd6446a80846712e5643e0e389b8b21b3e9c7fa50d3929e1ba4869579d8df25e72c85d877138d64264dc936d26d216aca7f51c793721adc8e35907938e64161649604b20726e444c92c8b0630b2413c9830b203273c8ac8ff725164dfc1df916eb1ff1cdc8ae58fd877e50b2c7dd7a51fed63e687b96a530c163de45988c32f6155264e29549264634e4697963d1a8651246af95eeb1eb0efc204588b8d42622ab65c8992d965f6a9cdc9532735610ea909842b1e763644e75083938a26d44dc84c3138e1cd406f950d26b2039484180b327d2015c02a58f18cca26f2c24c99f309163be8ac914107764a3a8abc6db22ad430e2db90c2b1db26fc36d943caef33fd428c9778b1d71bbc8a35661a5465982c6dc9b9059a51d4168958131b563a64e789a711f22484b4798d8ab3b26f4b1596492b3a3fd2c73d7cf1d9a26ecc22970f243205c4b04511f91f220d488f58e5a1be58449cf58e393766114b87816d2d2942fe39b9748af7b5ef485f57a5af4a42fa930d261217d422684490beb1c347a477f569f87ee0ff4b4f58df82e205d4b0258d3880e634c20258b5a05642ec7428ddd316a4a72c6ec6df3145636e16489c6b19b633497258d9929e1bfc88958d7881e286c20358d58df2426ac69c3c722b15edebdb89bcb1a322ccbdb58cf938e20ec88558cd880e0f1c8ac58cb9fbe61eac64d0df13064a2ac07d80f28cd631eb6e89c4ad3326fc35d86f12d31631660d97e2b1872f94817566dacda2732c60c95312e95ebe4dc86a709965eba826d02b209953364dd8fc3299962fe4df8a5723f162f67d09350ae275c4c4e658bb88ae4dfac5cd43d137556164dd95851ff153965978b312cc65392c5bc9bf0b0a39ea76fcedd1dbe5b3ac5acddb25d24a82c59cff12471452e96c8a1722955e1e0229786b08b26ec0549844b1631914afc56b7a03a5adac57c1252af962b632795f8b1571a94c4558a58df66292c54c9bb07aa45641ee92e1314f4864c2081d701965dd2aecd5d90e964442c52c6032005628e35196e2b143050cb1f57bdaf7a273ac4fd7ef195e4a92c4ed4551fee4974848589b86020e749d6555991ee43b4aac57e19aa20a946a757df8b0a1bcc9da57dd82720e548ae57dba492225c9d657d9a2b21042756cf151d5942e601f80deaaf72734444957aa09b42ec8268ddd25fa4ba6c0592e921715f5e4e6889111ee53c28bdd453261f4c3c812566b939a25cc8e990fb289942de8ac90b71fed555e44d95571389524ea4989d107c259aa85bc38d080d5f961ea8efea5eb579c924893126dd42be85792f4a09b42bc82653dfa7be413285cd0b92fc95f8ebf190b6a07f40fc8bd57e7afc645ea817d02f1805429e8178c00afab5f54600509fa13e429a989d3132fcd42f685e97d6a17742ecbec5021a0425f6a80fd01f2fb942de85b97dea2f745ecbef50b5a16a5f828c1d1832fc1620636f9880ae43))))) (q (q (q (ReplayFast.packedGroup 6 0x41d426191bd0aa215342a48545250a34b46a18d5f2bde5fbc952931f327a3224643923d042a423407180271e821454902965b266a6222cb3cce7195e303c5bd89b7137a54fc9f198653186306c8c18c7b17ca2ff460b97f918ee4c348be980522da376481f8c7f26164bb4951910532ce3d04164840908ee036c1ad4f41938a26f44db89c71e8215442a492052ef2481cad44f419aca271c65792f7181e40fc63f92ff262e34e49ed89b7137a54fc5bd91b3237a3d0428c97b5302248f4bf7993d2549659e69c89c522da3af46ec8b4932ce271c6b297c9237a26d401e804313a23a8c75380e4af9340fc63f8b7b136e54fc9f198653186306c8c18c7b26164bb495192f725fe4c5c69c93db17ca2ff460b97f918ee4c348be98052fd24c8c4e2854d0a8a4a14aa490ab2fde428c9528c87327a5f2481a5967969245b475e8dd9136e54fc5bd82c90812419423b94e506b63a8c08889d1007a26d4ad5854523795ac61cf89b8b2df26f4af3841323ca27144a790d329564ec445c88e511da20e47fc9027122e1d3c4cb8f99269d5cde4de8413048226dc37995e7139e2664c3b9971129e434ca5589c7276220e42ae902730f24b444dc90692b7e40f402889c50c86194c4769736abe7484c4de823d03e6104c12089b70de6579c9d295f332de273aaf9c1f3274a484c11e81eb03ee09044db86f32be626ecbba842904aa5ac4c3c89a7060a472ab58d1db0b020c1490b80b301be1ae4b7d96b0abe7104c12089b7047a07dcaf395f323b61604182996701be03944e38e6f1d4e56f4b5855f38d42484c12089b70de64edc9dc864f134e103423a830523955f362098241136e3be420a90cf137a54fc0cb8c0f035230946578195280e06940d381a3047a3abc5ed8eb7201207ac0f981fb03ee1bcc20b95e72f9a1be4af99249274a1a84ae89977276e17cc2f78a590bce101416682c9138a271c99c98f710766302cbbc9cf0d42339c6378241136e579c8ed85850b061604cbb8dd91692437c21d843d085245b4cb380df01ca38ec96957cd937a09044db86f32bce26ec83797cd2fa210e44e793a532df2664cb8894f295665bcc5f55f3882609044db89bd2a7e303c11e8ce7195e2f6c0fd8c6f03e607dcaf386f92be6437c21d843d087238ec9d286a12ba2273c214907723b616142c1858101be03946ec8b4922da659c969c9c725a656f4ad189c4b2cf659c9a052d39cde321c4e786a1207e31fc1208b7b27c66194c618c1b230631ec98592ed254626dc72589c71aca20ecaef95bd2f7a5ac405893a10b861724851987b17e6442c96955bd848226dc37989ab2e0141de64389cf274a1a8437c8ce7207e31fc5ed824116f626dca9f93e330ca630c60d918318f64c2c97692a30de6392c9db93b90c9e193432089ad080a5ef46ec82d1059a0b248b689c5138e359441d90771692428c5f9818b0bc217a402292db274226d4ade8f9f291d41de4db883b138a41dc94f93a10bc2175cc7b98c12f5d4a7e29a85390a565714af054fdaff253f4aa455f3937a1be42098241136e08f40f981f70de6105caf395f3274a1a84ae899772772269c18291cab2ef273c8ed85850b020c148e580df01ca5bec73799772d6157464de8241136e1bcc4cc894f23f252ac2ae95d0abe726f437c823d17b607cc0fd81f7082609044db86f3082e579c22284471c7657cc94f899930ee253cb4690d32956271cae888390aba409c8fc9879123219fc4dc95bf207a27148f286430ca622e447292072ab54a7eaf38413082e07dc0fd81f317b608f422284471c7657cc4de86f919ce32bc6378c0f04822dec4db953f03d61bcc72589cf253e628c74985810d46426c4d58ebd2cae0cec90e966f13a2029c07493c9007a154c4da95d112c646f2b2bc35b07ee4ef2b37c9b7059e4dd4021953706b603444da921d2cde46f2c51c4450df209044db86f3106616144d6963730f2628c8f489b920d2531c07290c52192012c7549656a53f111c22289bd0df209044db86f323b64a7c41989ad2c6e61e48f489b920d24314864804b007e3b0294fce4b1c76498481489cf137a1be46738caf181e09044db953f0de637648b6929f0d46426c4d595a51d7a0e7c4e28d3913722fcc3268641278e044408589d0a78f32bc607903f18fe2f6c5bd89b7137a54fc9f198653186306c8c18c7b26164bb495192f725fe4c5c9ed8be517fa305cbfc8c77261a45f4c0297e926463fec8ed8caf137a26dc06680db044241d49e38c870a2a4c7c95297ef1a5e350c6af954d1a7e34a4691874d23524ea44b195d0a53f273c8b68dd91c7640fc63f8bdb04822dec9f198653186306c8c18c7b26164bb495192f725fe4c5c5f28e4b16920444085839f13722fcc3278bfd2f7a569460b8d392ff24f6c63b930d22fa6014bf48ebd13a24a7c07180b5014e48747f990c51dca4ef41fb8360a53f2f6c9f1986517ca2ff460b97f918ee032c739803d165e0884690908d190e34b48b89301253e4c6498998189d7b0b0c1f28408abe726f437c8241136e54fc6078ce7195e1bcc5bd8e4b32e25e74cbc8e9323b64edc35095f29d27273c8b68dd9169231bc81f8c7f27c66194c618c1b230631ec98592ed25464bdc97f931717ca037c0728e6f32ee3a4c1ad9103067202a4b31948713a2321c81a8d390086012c8b9983727b6) (ReplayFast.packedGroup 6 0x11140f5985d139e26ec21491cf082e434c4d69065266d434ec2e89cf137610a40f591cf048226dc20b933720ca20ccb1b91e906624312c2ed85d21a608d44de585dabce104cc2e89c72b36555437f823513793e7612089b723b60c14a9b559babce104cc2e89c721f6566c4cc8241136e446411a823d137a52ac1649341207a11144dc953723b662fac2ec241136e1bccbfa960ea55b20cca8083052a6e4ab4c2e55558826266412089b70de6579c11a823d137a4ed4a5591db2aa9566e2098999048226dc37984172bce566c7ce86ff129e52ac8699501107220cc45c8235047a0c14b9e9971276a476c2ae835f22aa5a3cc3a573d882609044db89992bce3e74a55883303e65cdcade89c72b36434c4a7973d060a43ec41c95010dfe1bcc20b911911ca65840dd96c92e4a5a3c82089b506be476ca4f4f9d846a26f2acdd59b046a26f2acdd5e7082656f44e389992e6e07cc0fb8241136e1bcc20b86ff129e52ac86991e52e7a540441c8833105222e411a823d2b363e749da91db0aba455418295451eca0d7c8038ff923624ffc9714f9d848226dc41990fb105220e44a786ff1332446432788eb11ca23b40dd96c9208226d475b8f9d293e3fd48ed900730953e767ce937b1f424fb275bceb71371566eaf384131332253cb9e823d046a09044db94ab21a643ec41c86ff2b7a271cb9b81f30de665c4acd93b12232193c329864311d6239447695672d9226e44da8f9d2f563ade1d390fcaf572714903937aae6f07cc2098241136e1bcc20a95e72e6e08d411e81a3137a5eac75b899930ee1bfc4a794ab138e20e4c0388b9218e5054cb8959b2762193c329864311d6239447695670aba26e49d191f900a25c9487e89c532de481c3319235269e26ec49d97f29d6f105475b97370346069c4e7919f135608f40f581f3048226dc75c93611e3a4e947fb864f31161094ac39213241e0c1435c91ca9d7310542098eb72e6e068c0d389cf233e579cade8eb9138d64fe909993e9d730b2420857ab846a26f40d381a32e6e3adc20a97ab21a6467c4e750d3848226dc4cc90d2af5708d44de81a5034606a4b9b8eb703e6104c12089b70de6579c4d595bd20725bac4b9995d21a65eac3278305274a4e8c738841526c23ae44dc8241136e273c41c86f3082e658c7fb925524a6109478989bb23964dfc90986a52d224874ba99007267e3fd448993a0b2c7273c4e3819d2f52658cbe183471d464e0abd5c413048226dcaf386f3135625cc4198235137a434c4e795bd138e65740d281a3035208f4b9b8eb703e61054182912f2f56472c90b84252c2226ec7fb9407276a622c0ce97a923b6531ccba57ab848226dc4e386f331560b244dd97a92a6e49548ed95f8a25f09044db86f30b0244bcbcf86bb23955cde75b81f303ee09044db86f3082e1054924844508723c2cb9b92132f56273ccb289ad13560e7c1ce942d071626e4790937f243a401c790937f1d563c5c4e289cf04463aec0d181a503420674c80840928e6594416882c9138e642ca569567219e200c9a550cf814e0392c85c7350e6e41f2ab3c9bd204e3fd44aa93b0b2cb5cdc12f921332ca09044db86f330f20e7c4dc57abae6e097c9099965048226dc379899930f20e7c4dc4f9d9f323e744cb5737882a3adc7858439088a07ac20995e72e6e4324a1697ab1d72559c8e78e791e463c5c4cc8241136e08d40d2819d137a61dca5589c72a0220cc9ad97c31d523a841af5567882a09044db86f31d6e10e4cb28f0b2e6e43244cc87032ace0e7c4dc57ab882a3adc785843903d66594b9b90c9133209044db86f320de1c0cab3839f1371559e11e9878ae6f3c84a1653e5863e488acb2c439088a3adc0fb8413048226dc20a95e723b6160406f80e51cde65949b081751e1a3fdc79093e5219208d44cc8241136e1bcc4de894f0dfe52ac2ae81a127614f9675c921304be084c1118ea704b205949f2825ab2cb104c12089b70b0211140fb91db01ca037c737858508723adc0f581f32bce08d411e81a90346069c0d289bd32ca41bcb9b95672f560b24c855737abce104c4de8ead0df2111492495bd32d2271ca90804b0342063cb9b997532e565964de8e6f1d763a9c7568445082609044db95e732ca273c4cc98772956271cbe19536b2cb111420984172bce659275bc1f303ee104c12089b7082e1054af38ef91d5e3adc867823d0352068c0d381a5280e065c0ca8c252f9a484caf99249088a5cdcb5891db0b0a160406f80e51cde3a9ccb2d6512b7a271caa29965308a012ccb456519d7a2744167965108115ac60f9823d242657cc9249737088e38ec2228bdb03f631bc0f581f7082609044db86f31c96105caf396b130f226644d689ab24c2569475e97bd20520e7c4e28bf3266a62244e3935332ce4edc3208f40b2cf1a844dd9775308a49ec90e82cf02220d6a9a9c64d09921ec426f9352b1133af49098bdb05921024832847707d20d6c751988932ce3ffc32689d1276e1a844dd80b32ee9622632090030b8626ec99b9774b2cf3af49098f4132ce1adc35080e31376044493d5335aa0220ec4e382c92a6e45bc1b04f4199ce32bc607903f18fe2dec4db89bd2a7e4f8cc3298c31836460c63d930b25da4a8c97b92ff262e34e49ed8be517fa305cbfc8c77261a45f4c0297e9264627148b68dd932ce)) (q (ReplayFast.packedGroup 6 0x5fbc98d93db2fd234bc80c8d433032357c9908fd31aa2353ca8792892a460a8c14d93c10382610aad5c305169209045bd93e330ca339c6068c25207e31fc97b92ff262e273c8b68dd9136e1bccbde82c920ca539481a909f205e306c8c18c7b26164bb495195ab038e06b40e781c313722fcc350924b17fa4edcc1b8c1723b642a4bfc835906b60394b0f92a718ee0cec74c8e97014e4a4c9869973260e4a949e298052fde0aa469993d730cd56ae1e68ce7184a303412089b70de62decc0397332d92569492489b917e626d44e28d390d42492ca4293b70b8615fc2c195aa9d6f08f46738235195e26f4612963721a6617493089cf2e6e30340fd8c6f03e607dc2098241136e392c20b91191d6e193c32686412496601cb9982c9079a1114223839d17e641948b3840903765b2475e8e3b07ce019c03490292f7a5f7c8ed858132e658848678ff2afbf40fc63f824116f626dca9f93e330ca630c60d918318f64c2c97692a317ca2ff460b97f918ee4c348be98052fd234e497b92ff262e4f6c4da806900ce41044e282c920ca45b46ec86f32fbe5404a4f83612c560cec90e8d2d13a25efc00b97ef211a4a9491e993cafbf26d44db953f16f646f4b05854516925394ad54eb7a23226e4b9989ab2bce104cb1b911913725cccade8d67047a339c11a8caf03f631bcb9b8c0d184a40fc63f824116f626dc4de953f27c661945fa90a71836460c63d930b25da4a8c97b92ff262e434cc2e89cf22da37640fb86f31c96105c75b89c51a724f6cbef91db0b021c745a483052a8a0394bab90071d96598c0548e991d3a321c846909f22e64bc45fe917d230e42a4c0297f9254e5fa463b929326364a9480c97ef2d6e40746978d453032357c6ad932126223a146ee995d11e225cacaed261139e20e44148ff52c564c74815980b2542376c94e90291c76442444a891312915f7e209985d139e08d44de90d32c6e08f488c8eb713725ccc5fa8241136e54fc6738caf184a4984b9b8c0d03f631bc0f581f303ee1bcc5bd8e4b082e1054af396e331ba50f45a48e3b28ae40a45fe97df182e585c81c995d2ff231dcb4e5733879a40f2b4ec241136e20e4a8591190de6194c32183cd136e54fc5a49035181a309481f8c7f16f64f8cc328bf5214e306c8c18c7b26164bb495192f725fe4c5c69c93db261a45f4c0297e9264627144dc81bb2d9241044da949f201a58ac6968d431abe5a7495390a9306e4bc45ee8bdb2e664b9c2e995270932125c7e491ed0f5646a2b4ec83b1ace4c84034830522da376494992a52fde34a469f8d5b2d3a4c447428ddd253a376c950980b1aaa40ac6a88d4f29824c74153829b1fe64064a9b836124024c6c75294e9190e4a24129842929195f7e4dc911921f623c481e5637a1a65cdc0f98413048226dc37995e7106626b4b1b977d046a08f44de86f912aa5f7a869d85d139e5cdc0f98413048226dc37995e71376434c909825f049e26f47758833135a58dcbbe89552fbf09044db85850de626b4c3c89b921f65f7c88c8833207a22f4329864311d623b40dd96c91d6e41044da89c52ad64d948c091bf2f553bae209824116f626dcc2e89cf1376434c12789bd2a7e4f8cc328caf04be339c12a8253242610a46449737181a07ec63781eb03e607dc3798e4b082a579c6ec916d1dd62cbc8d7986b16920c1481a80e501c6427c8ed81111ce240bc60d98c518fe44b497692a327864ccc9db93b514c226ac71d92172ada0e2c16489b917e658a44649900ac53339c657824116f626dc4de953f27c6619484f902f18362ff460b90b518f645cc8be9805318a31fc89692ed25464bdc9ea931713560e7469c93db2f7a273cc3397ef254a06c40dc931f22ce31dc77d90b32c523c92c80c2c923b6273c4db883b09d225d49b291e90d9618bc0d881b9036e16a4c80916f1d660d8415693a6a7870c144e7916d1bb2339c97b93d5262e303412089b70de62decaf38c25230631ec8b9917d300a34ccbf493d727864edc9da8a61135638ec90b956d2f7a49241ce89b917e627145fe8c172ff231dc98f92a52fde34bcc33981920324c6c95390a9306e2f74a9e85d90e663c129e1d11927860f3475e9506a78744644d5864f13724864c29950706720b0414c83eb06c24f0ca8091e92c6d61aec2e89cf137610a40f58eeb235e434c12f92132e6e07cc20a986b2666446412089b70de60b241e681bb2c164cd432789b902860e7cbec5335b00e111499a586b848226dc2c086f330d64edc4d586b71dbd3bae4dd985d139e105c18282c920ca4cda869d85d139e26ec214973703d607cc20b8415239e41bc73c90d322324ccc775864f137248640a49853225206ec754959b867253a2775ce79300e0b241e6844522ce3af40ac95072a830304aa053338c92191476fd56d1371434e11e82c903d661744e789bb0852473c2098241136e1bcc20b95e721a626acade8edf10661614bef96372c2e47a487d8235218a26f436391bd136a4ccc99b4edf83d661744e789bb0852473c20b830520ca4cda869c1eb30ba273c4dd8429239e105c869830520ca4cdaab6d7cf2431434e86981eb30ba273c4dd842920de473cb9b81f303ee09044db86f3082e20cc2c289ad2fbe58dcb0b90c123d243ecab690c51dbe3acc0a18eeb13724efc35c86c7239646f40679192a1a7) (q (ReplayFast.packedGroup 6 0x62940dd9009208261ecb248d291a7e55346ec8585135a4d94c3c86c72f115b3e5f989b92c76339c5a48241136e1bcc5bd89bb0d4243b437c90d320f637644d698b6a1a74edc8ed90d4a55b579c2098eb7138e56f4c9790fb21c626e411a89bd047a0c14c2e89cf048226dc379840522324ab44dd86a10df262accbc90d323954ab6c2e89cf2bce104c75b89c72b7a1054c9790fb081e456480484052232438c4dc823d11660c14b9b81eb03e607dc12089b70de6105c2149217134e1ae48749767227a4ab2871c39f21c558eeb1d951f137651444dc592f860a579c2098eb7138e56f412089b7107661744e781f70de6105c20a961712ea269c8f4955d047a339cc978bdd17b644c47fb9159202a5b3c4dc924b2a3e26ec21492171dfe5704945924906622714909950d0e66476c9bc85d70bb24edab67c3bf228144c60a39131137162967fb83bf22cd64beaf384131d6e271cade992f073e2fcc4dc839d087208f4725985d048226dc379883b2c2e269c71d97bd24c240a44ba91e92efa376420b9969139e5cdc60681fb18de07dcc5283f926fe06c46128235137a32bc4aa94e4b14b579c2098eb7138e56f4c97839d138a0e7c5f989b908724924725985d048226dc379883b2c2e269c71d97bd24c240a44ba91e92efa37641828b49082e65a44e7916d1aca5cdc60681fb18de07cc0fb98a5184a08d44de8caf12aa254ca72835b2d9e4dfc8ed83e907e64d4c0dd904126ca1b2cbe4864120064edc83385d9286153965bd93e330ca630cc628c7f18362f945fe8c17216a31ec98592ed25465fe463b930d22fa6014bf48d3925ee4c2498b93db060a2d248b68331243a539481a9839306e64f4b3290a9254a4a9cbf78d2f30325efc80c954b2636476ca868c86b14b579c2098eb7138e56f4c97839d073e10e49248e4b30ba09044db86f31076585c4d38e3b12ea5df4182841732d23594b9b95f5136e13a40fd8c6f181a2dec9f198653186631463f92f718362f945f98bfd182e42d463d930b26124c5c69c89c513722d244e781eb03e607dc11a81b9137a32bc8b3840925da0fa495193db255a476c9a993650d961514363862f276e16a435085d92f6a26ec64498a52a6a45cc94c917d2166601463b98272e154ab64dc835b01ca487423b8e992b5e4f0435085cb21a964be2098241136e1bcc75b89c71076585c4d395e72efa0c14ade985d139e472cc978ce7255a58dc612592f84ce0994c97835aa55b0c142098241136e1bcc75b89c71076585c4d3985d139e485c4dd91cb1c96579cade8e3b2f7a5df46ec8b49082e65a48b69737181a07ec6378b7b255a26e45f986a120f6434e11a823d137a1be49db91db06b65d9423981af080d41ee9f198653186631463f8c87225a306c8c18c7b22e64c1495189bb1aca271c3268641214608d465752ad860a104c12089b70de63adc4e3883b2c2e269c8e590df30ba273c90b89bb2bce56f4aae89752efa07cc0fb8415255a2fd4350907b21a6446438f87190bc210149cb81b5046a26f436491bd136a01140c58eb320e9434e35089cf048226dc3798235047a071c4de84070df211cc9db91db06b558de0d881b9080941ee4e78ff722b20efc20752ad882609044db985d060a1bcc75b89c71076585c4d389cf2bce56f4aae8415255a3fdc8ac83bf081d4ab60fd8c6f2e6e3034209824116f6105c4db985d32d24f8cc3298c3318a31fc18286f31d6e271c41d9617134e273c90b8c87225a306c8c18c7b22e64c1495192f726124c0c5f28bfd182e5fe463b931f260e601469993d71376472c72595e72b7a38ecbde977d169245b46b281f3255a5fa46ec8235047a071c4de8caf080a101c37c92a520f611ccbf7835b1a5e6064b1e91db2032353c9db931b1dc61a8495394e5274a53b49798eb321194ab60fd8c6f2e6e3034209824116f6105c4db985d32d24f8cc3298c3318a31fc18286f31d6e271c41d9617134e273c90b8c87225a306c8c18c7b22e64c1495192f726124c0c5f28bfd182e5fe463b931f260e601469993d72fd2472c72595e72b7a38ecbde977d1bb22d248b68d6522321014203907b046a32bc95297ef1a5e6064b1e90191a9e4c6c77192a729ca5fda75bceb7255a58dc88c95f5300d4b0e41c92c2b0434064c105839a7c66194c6198c518fe306c5f29035306e2ffc60b90b518f64c2c97692a325ee4c2498b97f918ee4c348be98051a664f5cbf49299254e4a4c95297ef1a5e606480c931b22e2321cc1c8bf2ac6f08f4b1b830521a656ac35092ad05923adcc2e89cf2e6e07ac0f98241136e1bcc20b8235036206e44de98072e66459cad286f92f3a49244e293b72452476c4da954521aa0044b125969939e2d84a9f9149137a0cd4213822504524312ad5d2ad13720e7cc0152ad9d6e192420995e7240626ac8698241136e1bcc11a89bd0df20b249564eb7b0ba273cb1b916d1bb2434c9309737181a07ec63792f703d607cc0fb8413048226dc3798b7b1c96105c20a95e7184a08d411e903f137a32bc6738c7f2a7e1be497f93e3262e619475b98ab2f3a38ec5a49029060a56ac4d595bd32d2622c9da90791ace2fd48ed9457214e2ff495d80e52172037caa297571836305c69c80a91d3202940259663211a460cbfc8c8725e231ec63b912d22e64c7c85492ed22fa4a9495392a3300a) (ReplayFast.packedGroup 6 0x191499c864d0c8208d411e89bd31ba1be44d392172b825ebeadc855121f64d9482081baa42f26dc7c08f850a1e5782ae0c9b729ca26e488c92052ef24004ad4839d059a570490b90df274258142eb97aea00326dc3a48751240e3e849b2900127ed539629294e4a8cb519411a89bca8cb579c2098eb7138e56f41cf86a3048226dc2c0985d139e5cdc0f986f30df2519411e98dd134e5fcc8e590df325d519612089b710761bcca329731008a26d2c97c9b710765dfcc9790fb2b72650c9d0947f29cb14acbbc5943a2321784ca1592fa23226dc202840d037641049b193650a2a14642a889b5246201149d085e12d3d5dfe1df977eb2d3105c2098241136e6174cb489cf22da579c75b89c72b7a20ec6b29737181a07ec63781f303ee1bcc5bd8e4b082a2d24182992f05a20b3416182cf138a539493890df084a10f42148e3b1376321cbde923d245a309411a823d22b626f46578ce72c2260a47fb90093182511488c840d2ff643ec6ec910b136a5ed4a76924b20f660e45f98b2f2eae011475090750316003c92b5445848226dc4e3883b0de62deccbc94451bb2434ac60c8b3318151160e3840d21f6442c4da975729da476c35093b6a1a7339c81f8c7f225a4bb49518b491aca271c4dc8bf30d42492c99c93b721a6160c2e190a2b053339c643903f18fe44b497692a3137609045bd93e330ca26dc3799015077e1034bbf911913722fcccbc86a1249637649db8be523b615fc2c1994d3052428ca2285c3306548b6c2e89cf2bce104c20a841703ee07ccb9b8eb7138e0c14c9794e524e210a44dd95bd059a27141688241136e20ec37988c909d225d4916933d22163fbc3998737136a5c6cb679009036206e48cf56cf936a5b3c02289b90d424ce4b2956cf836e4d5291ec4131c966174af38eb7138e56f420a841703ee07ccb9b8305325e5394938843d1c765ef44e78429190e26ec16689c5059e0b0c1688241136e65a48b6883b181a07ec63786f307ce4564804923d0d425b3c46484e90c8a25d4916933d22163fbc3998737136a4ce487695e301c6037c8c88ea12e755b3ec2e89cf2bce104c20a841703ee07ccb9b8eb7138e0c14c9794e524e210a44dd81fb18de3034ade916d048226dccb482cd190e392c21e8e3b2f7a48f492583fd22b20fd44e282d1169220ec3798b7b184a06ec11a823d208226f46578ce72d9e5df499e910b2b72376439897b52a1660e2b67d5e70826105420b81f703e65cdcc2e8eb7138e0c14c9794e524e208d44de9611195e56f41fe83f50376410411e8c25139e10a44dd81fb18de30348b68241136e65a41668c871c9610f471d97bd247a492c3509159201211d4239846f07d2109c86f89c5059e0b0c41d81eb0de6230c459987b21da4ce49d090132d9e1d3c3a587551d0205dc02293c1136a39fccbb9353276e4d94aa5864128f53a060c580e301be3a84055835124ae3fcc7418e81279548f68ac900907fa2714168824116f64f8cc328d65138e26dc3798bf52d3e4e948ce91051d6626d484698cf09c61cd491e88c9118661ec6128235047a26f46578ce7307e37642c2918121fe1d3c9a85271ab7a0b344e282cf05860b4412089b71076273c37991cb134e462c4b997892f1643ec8f48235047a26f44aa927107ce45641fe9009037661eca1b90411d4e26e4b4f919d25b626d493ec8010fee550a753c9c5139e1ae475390c5243a401cad7910924f93a9e35c9923208227144db92132ea661e406f80e50afe39bc75389d11ffa01944da9581100250ba938c40d2192071c93890e6a9cb64bcc2e841708720fdca72954d2f91539611a89bcaf9364bc1fb843930ba5f24115822721915f260fd8c6f2e6e3034209824116f6105c4db985d32d24f8cc3295e71d6e271cade839f17e6429cc628c7f1836392c2238e3b2f7a26e4c9783f708720b3469c89c51692273c8b6883b1aca4bdc0fb86f3195e4bfcbe489bb191254d4896903525da427c9818bfd182e42d463d917322fa40849ed94e5277a4dfc12f91e919ce48944ba9805135a232446188b31a665fa46ec8c252a3e4c8c85597f9306e592463b993d303953961828331068e5432be4c23d2bce104c75b89c72b7a0e7c4dc924b0d42392cc2e84471c765ef4930902917e664bc1fb8401080610e492482cd138a0b441828417048226dccb489cf22da20ecb9b8c0d03f631bc0fb86f319ce5f248f4895512a64dfc1a3834928e63764a728c25119213a4b25933d0e6643b2be4cce71372492c3508bf31692104c12089b7138e20ec6b29737181a07ec63781f30de6579c9128975135a232446188b31bb230940dd90ed2082434c32686410e3e5f249b2592f860a2d24209824116f6105c4db985d32d24f8cc3289cf22da579c75b89c72b7a20ec6b292612e6e30340fd8c6f25ee07cc0fb86f31c961054c9790fb1192230c4598c25046a08f481f89bd195e339c63f92ff262e58ecc618be51836460c63d930b25da4a8c87189b917e62ff460b97f918ee4c348be98051a665fa49eb9323255a49242238439073a0e2c71d89c51a7240a4bde96cf2a6a40d4c1b993d21524a9495397ef1a5e350c6af98a522320fe4aa699791bb26064b1e901928224c6ca728c8906b64ef435091db28c155364e792130df24734ad7921cb14b232487d95e72b7a09044db883b0de6)))) (q (q (ReplayFast.packedGroup 6 0x26f437f894f32b160f684c986517ca2ff460b918728ee60dcc1e89bcb0b345f49838caf263e51dcc2c58179a6234a46a39816afd75f5484c986517ca2ff460e97e318fe44b485a8c7b22e64c1495197f918ee4c7c9838f992fd5592e0258111038a01a41659374af27271c1e68f1b07b25e4abf9c9992fe6273aa8fc9c706460b1413691f0ad070c14b4157f3939a0e7cbf95225943206eabe4cd451a865ca46945737ae6e27328f1d1db23c5621e8b69887139d50be4dc80452f6661028fac0a923e93ff637f89a127693a9e86689cca10f3d4c7dd86c7210d55f6094957ca1ff44044e251818c925b9ac1fd747296a0d72cbbc9cd0ac247dc7a58f671fea50dc7d1939c9d0361147f9573b937a6564af0919190523fd2cacc9bd2b32422c8139958ace70904b3956cf808a04bc0c5594b809e271402289b50e6a4fe49c894371f72652ab29d6532d9e44140229755136a138c02789c50e6a4384b7c86790b4a19cc376824110764e4c7a58243009e27144b997892f1661ec7dd943722125e347ee8948aca72734cb49834ad9f269c4e6996930694f7e8488d5127bd60ce1cf9696b1c73b3404998e2a1a70c941909890b1cf0b24c7352578d76451a750c4e9267960e611e89bea0f7476c08993b6af6b271469c96492dc15fde9f19865214e306c8c18be517fa305cbfc8c7d22e64c346438c79254e54d4bfb57fb859a0c0c74a56f1a096026cb7889b4a88b476c049992eb0533ee49c8515b86c228241ae522d9f023dfc93853dda7ba5ef2c58d54d316148f612086f3136d49c64e6889b28fd3d367a68f871f024e64b408f4727253d367a28f4d272551fe4e69109287553f66078c0d2cb2183461294fca9af535c4e656d3abce118cb6956bf8592587ac11d0192632608ac97d1352c39637611a89bd134e6372ad9c6ff213559562879654aee70f541dd840cacd727348e9966b2aae52bab01d603136d57064e691d32ef351d49595615a68e19640ff525f937a15444aa92ab24be5852b9acf7f2e69502681c897b281225dab01d0272c054816c3783c722ba2714aef8737101e4d2ab55c5ab2d55538687d83cb24b1457e76889cf22be45741a094e0b2db193ccb656cb93725b2c96450cd94264332adcd1db022661e2800d5b52445553637797af848226da781cf03026626e435c9686abe307fc9a38a1d24425c744de95f127695cde1cf9686ae4f273c12089b70de626f4b8e894f0dfe52ac4bd88390aba409cb9393b49f334a9480b8cb1307a60dab6acc77304e5b52b74c9b710765ba2866c243048226dc379830532d208f411a89bd219a26e435b86a10d5a295c35c89bb24765a1c9fe96f721be584492489cf32f22664c6c987923b6579404d92b9136a403c19990f906be0d6c4e3950105a25fd4271839d08062714ac095e90e6a3e647c5985cabcb57940ff50cd846a08f41219969073e4332aaec31f0646467e95c8ff303be07fab1ace9b03fd43364de8241136e1bcc182968708a624dc53086a5125a58444dd8429139e43348db894f295661dc4bd89c72ed222e4472941f0aba4ed2bb4c39f30055bd64e3883b2de955d6aba91ecb1c352acc708978a39757d4b7353c180224f02aafd62d2abd45fe4db882922fd4c5628e9314ac2f271c4da883b28c55df67dd9364afdb5404419883b264e271a791c9c7077a3c8c911512f85921042acdc33b2b353ade90c93611e424322c82d1192f1225ec4e388f13209519687d911911e2459ab0dc1d72c3561764da89b7297a3fd4aba9392a36b09044db883b1f3a271a74ad245009e3a529afc9c526ee4d7c139910523693e761648f9cb2d30c14cb4985d139e51944e2839d1d6e08d411e912f13793adeaf384131d6e271cade9465138a0b341ce8241136e1bcc41d99690b02518c4da985d139e07cc0fb8415223243bcad197ed2c0a0f9c8ac977d2c2e269c8e5847306b606d4bb4800f001a5e7e088810b13a1518e4db84e328c55196209985d139e3adc4e395e72b7a65a4a32979f223210548049159048226dc41d86f3046a26f4b1a919f21f60efcb0b8ff7134e5572b1ac413048226dc3798eb7138e20eccb485812bce56f488c90ef2c6a6174b9b81f3082e492421c839f2bea26e4bd7864d0c825534800579f846a08f44de912f24920e7c4dc86b709964b32a32d96928ca5e7c11a89bcaf3f579c2098241136e1bcc75b8581138e20ecc2e89cf242e5e7c4ba95b9240a5de4ae0823d225d570612089b70b0220ec3799249073e0e744dc86b7099656a43a48751047a4edc37e86fb0d8e4fdc9b2579fabce104c12089b70de63adc99c8581138e61744e781eb082a230cc3d823d2f3a5e7c4dd95c1225e0e7c4dc86b709965dccad9936ca25f09044db86f30b025e7c8e589a7225d5706924888723955196af38413048226dc3798eb7267265a42c089c7107661744e7973703e64464b1a9465137610a4ae08235137a485cbd79779325e472c4d386bb2d7e25cc487987ab25f09044db86f31076160490b9779240a49241cf839d1372193432090012b521c643a7987b12e55ebe4db883b2f5d400690b89b7240a5de4ad48fa9200157062098241136e579c8c595f5134e472a99cc9c71076630411a89bca8cb65a435195e708263adc4e395bd223258d412089b70b0220ecc2e89cf2e6e07cc37994651372) (ReplayFast.packedGroup 6 0x540489f8477079a44ba905d83f2e7e56f44e382c91d4e0c0c4e28895060e43349048a09247a09044db8a612416464474f91e71072532c7fa51e79d4e09044db8a61295608d44de4e9f90523a7aa65cea7219a0c0c4e28a61060e532c91e91e71ff208d47538a61047a26f43359726a3232614b0f8979200e20e48c8573fb07e392c75386bb060634e411e8ce70d6231bc35c8bf513721a944dd94512faa09045bd8b492a6a4264c328be517fa3074bf18c7f25ee32248969309262e26dc17b82fd229240d4c1b9187216a31ec8b9930525464f6c4e28a09060e48f46ec90cd1c72298470d973f139e4224a659029046a26f465794ab2fea253c37f980122fa20e441489c71ace25ec8549805310e42cc63b931f2b3a4244a149097184a187c3149970ab3b32bc95297ef1a5e5f24699981d302e567461258639372071c096970f22ee4e8cc31814f02860e5cc7d5097a8a25f545a49535213261945f28bfd183a5f8c63f912d206a60dc8c390b518f645cc98292a3215242cc63b931f260e6014bf492a52fde34bcbe48d5f26424bdc984931727b64a9c98d901930325adc6ad93111d0a377484b8ddb2542602c6aa902b29824bbcb8780452a2d5cfe1818d3918de2fd44dc89bb28a25f541208b7b169254d484c986517ca2ff460e97e318fe4bdc644912d26124c5c4db82f705fa452481a9837230e42d463d9173260a4a8c9ed8a091bb245b4c7389c7231620ec61297f930b231dcc02931f1a665fa47cc97ef046a4c8c72589bd29564984bde90291ffb5ed4c0e583f9c963a9c35d83031a7208f467386b118de1ae45fa89b90d4a26eca2897d504822dec5a49535213261945f28bfd183a5f8c63f92f7191244b49849317136e0bdc17e9149206a60dc8c390b518f645cc98292a327b627145048307247a37648668e3914c2579c49788f9310e60fc612812d046a5fe4c2c89bd18ee601498f97e91f325fbc69797c91abe452c0e389b51ffa386cb9f98e322d6564489a89c71aca403c41d84e32642550cb1597bf302e34a481497bd1a7e4f4c8298d5b1c9a4c4494a8e85204a3774b338ddb2542602c6aa8d512fc21df496d994f27455cfe7fe8e1b1d4e1ac435c86bb0d4a26ec50495e71bb2248449788f705fa23e4c43983f184a452c4da823d19ce32246378bf513725144bea824116f62d24a9a909930ca2f945fe8c1d2fc631fc89689b705ee452481a9837230e42d463d9173260a4a8cc2c98052ff231dc98f8f992fde0c0c11a89bd025a392c183923d219a38e453089cf211246dcc6c98e920525cfc38e8f3d2a0220ec4e382c906b93cf67b78f7b138a26dc82991bd1fc6409c2a2854d1f4253dc9bd95a91e7a624c9f99896ae7f3dec4de86ff129e5fa469797c91abe34e411e8ce71d4e1ac463786b917ea26e435289bb28a25f541208b7b0d762d24a9a909930ca2f945fe8c1d2fc631fc97b8c89225a4c2498b93db264623e447b95e7138a48f44db8a612e7e4ed42c195f120a63f8c9a28f73204e15242a8854d21e63e84a8c90911c2250a4470933125ba53dc9c24f73937a1bfc4a7923d1d4e1ac412089b72e3a4ec4b1c8f651ee6136484955f19d4e298411e89bd0dfe48f49da894f11ee579c3588241136e20ec4b8855d2be25c749d892b91eca618cc094ffd9d4e1ac435c86bb0d4a26ec50495e7124223dc8a589b5137208d44de8303138a48f412089b714c208f4b7a9591139e46dc4a786ff11ce23a446b90531ffa1574a0f582d80da60b2c1fcea70d760bf447c98872bce392c11e8ce70d4a32243588c6f0d722fd44dc89bb28a25f541208b7b169254d484c986517ca2ff460e97e318fe44b44db82f7229240d4c1b9187216a31ec8b9930525460c0c69c89c5141248f46ec90cd1c724bdc9849317229626d4270983f1076232482889cf24c2638cb5f9029226a3594a8d910b2c5e403c16897471dc6353c11a89bd195e5964aa1917d215258acc0290b32da941467538241136e20ec53088c920a208d44de583f9d4e1aec17e88f9310e579c72586b913721a944dd94510d6209045bd8b492a6a26dc17b9149206a60dc1818d39138a28246ec90cd1c72271cc1f80d72e425646c7196beae43579c75386b10d7226e484490292e4204b40ff583f9d4e1aec18189c5138e0b246b386b1048226dc35c86a513762824af3914b136a138417e88f9310e23dc4908e4b1a7208f46738c6f17ea26e4a2897d516f62d24a9a909930ca2f945fe8c1d2fc631fc97b8c89225a4c2498b82f7229240d4c1b9187216a31ec8b9930525464f6c6ec90cd1c725c3c8078ecd29820c7cb5f89cf211240a4c1f8ff5297a54ac97990b318ee4c7c98398052b2259648db929b26364c64bf7963d2b3e4f84a14987cab3f26d42d194b8ab2308d44de583f938e3b34b5f983f046a26f2c1fcea7139e298437f983eae43273c75388f911ee248411e8ce70d6231bc35c8bf513721a944dd94512faa09045bd86bb169254d484c986517ca2ff460e97e318fe4bdc644912d26124c5c8c390b518f645cc98292a327b648f44db8a61268e48840ea89bd195e5c84b8e9591129e5964813917d1c225924acf90a9300a34b470d90b31a86424463b9827302d452e4dc809b008a04c48a581feb24f37348b69926a55b3b14c439862a1c709ec04e9354a9ef12eca7b59599f0a)) (q (ReplayFast.packedGroup 6 0x52764da84e1139e5634a4e929d120e3fd4c98d59f299d441e4a7823513794e3e4db89b509c215fcaa69393271e26d44e7871d0e3e1c5c31f86470c92446487d8623118a102c8fb8f4b25ba441c4a689652b1a2424a758ff4a20f273caa6897929b248e296ed1ab11be4b729c7c9cf0e3e414c11a89bca00b46844e7871f0e2e476c32491192a9a40149c790f721f20b24b73960506b2441c47b88f9078e0c8ca6c9930a71f19144dc91db048226dc2c097fb2232271c9c796f9274607c406f538fa2321914a7689b526be271c39a8241136e1384aa69393137246842bf89cf0276168c31193a322164e3c88287a71f72438479c91a71e622424884978d1fea2474a755005848226dc8ed950106b20b2441d89c6ae73468412089b70b0215fc9af871f0e2e476c32289b90c924464bfd973929da65a44da845309c2437cb5289c70e6a401489f813b0b46188caf490e11e72584c9be8feb1e6250dc9a64f39938e1cd44db84e10afe1c7c38b863f2a9a4e4c9c78f351f723d2c7f58f31221250dc79c5005a2321914b9c94ed136a4d7c32489b923b665a4b5289c70e6a114c86f8241136e13842c097fb2342273c38e871f0e2e5534825851d0a2215642b3920b329a4014099960d1e1e413c970910f27563c54a5e91091f4264cab06c407081a0b4487d910aa00b039486f81ff2e8657949a389bd2c725c2480256a588a643dcc7c96a52c1a43e49938f0f1fee3b6caae513f8c8a26e44e396f92e6207c406f532d9192633ab9cc6490c8a26e412089b70b021c7c8ed91192a9a64dc96a99692e5a114cb9c932d138e524e81e932721f6441ab9cd2d503fa63e4b9c80dea34319144dc89cd073e65a4b43535f8c8a26e44e283a3223243f2886c2c90ab2156c32289b922323fd47a5910d138a0c0c1d1935f02764fea886c62523ed3c0e4e699692e6d3dd64da89c70e6a23249c7933d1e6a3ee47ba94f730b942b64a698091f6a271cb5f9112a9b323dc47c8909120e08d412089b72a9a26f437f9111129e5362865c9cf21965534a6f824110862104ab49165136a186c7fe813130be07fa865d54d29be446432486452196273c4cf90ad12421c4cc6c93ab137a413c7819742a197201c86589c506ae013c1d18f0727f542b63249119048226dcaa694df139e645c168823d277247e490992210e0626f485681ff221a3ff409989b5209e46f48d0967f245e581486f9478a3431c0c4dd89bd24261914324911923d2260c9df96a301de03cc78391a10096524a905c12503fe3ac4cb54ffda9be04c4ba15515995e4a94bf78d2f3032406498d92a72152303499184052a2a40441ca8ffca55b1ac4753581f93725ea490c9068a07746f4c31c6c727713a0647d95bca7031fd43ff9542b01b45947dd91bca53b25ec528897ca4bb271c6b3925cacbf2d24a9a92f2b0434c6cc10588db00a62328c8cb6329122d828a4c8f9107225caa60c9b922825824c5458e991f220e44bc5209ae7e48241918358a413090cb9f8ea7048226dc35d86a51376298490490f906b20c7ca8680932c3e63a2904d73f2a020d62c74c9cf31d252aaa75c80129d55eae88497aaae7f090c91e50c3919223dc44790c2b07f28840ff523d9d4e1aec504923d048226dc35c89b90d4a2984c1f973f29ce271c90489cf298222e4c7354c19d4e1a9435886b913721aec17e82f72e7e40445308241136e48f4c1f94e7138e48244e794c11c96433471c9261205245b46b3830706062714447939d21be34e411e8ce718de2fd44dd94512faa2dec5a49535213261945f28bfd183a5f8c63f92f7191244b49849317229240d4c1b9187216a31ec8b9930525464f6c5048dd912e625ecbd1882923d24644b2f89bd195e59648be90a9300a42ccbf48c771aba4c7c99092a52fde34bcbe4963d1ab24c447428ddd253a603484c986517ca2ff481a9837230e42a48598c77263e4a94bf789c71a7e34a4b158ff5200e5afab2fc9cf1d4e0bf435289bb0d7226e40ea824f2cbe41bc198814322b24e028c8c2fd05ee271ca60916d1ace0c0c69c8c6f13765144bea8c1d2fc631fc97b8c89225a4c2498b9187216a31ec8b9930525464f6c4e28dd9184a5fe4c2c8c77300a4c7cbf490172fde34bcbe48d5f26424a5c6ac93111d0a377494e8ddb2542602c6aa8d3f1a5258ac8c854c19376543ca6092191d0146464e38a091fea401cb5f54e79076230c4b95209847a339c75386a5191229843588c6f0d722fd435d8241136e433471c8dd9247a26e44dd945116f62d24a9a82f705fa452481a9837213261945f28bfd230e5f5460e90b518f645ccbf18c7f225a4c1495183031a724bdc984931727b660fcb9f8307138a223c9ce89092412386ca738c252ff231dc98f90172fde6164c028e9f1c9628244e382c9046a46444de94ab129e1bfc41c897b310e3fd47e78fcd30c6566481b8051008a40eaa73ce9f1c96462c46294e712f65e8c4de8cb1130226147fa917d1c2642248039805205244d4848981f25594826c1f973f1d4e298491e88b912f6253c11a89bcae7f60fcb9f95bd138e3a9c35d8303138a225418390cd2412437c504923d048226dc35289bb0d7226e453082c92416273cb0f9647200e6114ad7970f323605d40b8824f008a26f44da913f10721474a75513fa41244fc4b9897911de2554c86934ea27f) (q (ReplayFast.packedGroup 6 0x5d7412089b70b025fec4e291a10e3a1c7c92496a32bfa0fdc96d90df1216451475881ff0142024c95c921d31753bc6a92864923b64014bb989bb2276430c16482d10c8a26e412089b70b025fec4e2857f23421c7438f87170c7e191c88c954d1de24564a5995f5071e5af4abc8ff7202a23dc4b4823929b552ce324911907961032798d3511e624382778c9c5137226ec7788ef308360e5c09983c329da4e94206915d274626d41f3873d007e52cc0b1816b02ce4fa481990851d8e0284872974320fd52ce4e394b30ba622dc90a926aa1875d743248645137244641ac974705fa3b34861513ba00a192432289b922320c84192913b05ee0d3489a90c3a186077cc77969f872e0f0c97250c3a5724394c7781251442467a872c41b026607faac9c3972b2544eea928327138e436ca8086451372476c3248241136e160480297fb138a15fc88c90d7136a1cd489d90e505a2442c9c890fb0c46430c028994d2d3e412c20691f724923cc49bd50c38c4627144da873526a23cc4ad350e5864a0c842c091db325e5114c7780e5083604ccb1a513baa4a0c9c4e386451372476c12089b70b024014bfd89c521ae26d439a83250642436ca8091a12012049489d994105a20d6c19a8a21233d65064e393f9328144ee4e386451372476ca928241136e1604bfd89c50e6a1c7438f964d2e620b44abc910b27f244eabb9c6450c9226e4bb990e513895dce12089b7200a192438e871f0c8a26e488c97192d7a5dcca769601136a271cb2992b510765832a92c585048226da802d0050b0a09044db50058c4a401276ac9090fee4e7a9afcfb51f76444a802d0052bea49248d08241136e16049af89cf0e3a1c7c38b91db0c8a26e4aa68ed52bce5c64a9290c329b223e49cf87f7215a6484aa9d74303fe26f49a3894f2aa542b68ed8717265209044db86451372160486b89b509c2273c38f954d2096024c85693932a02441c1af91a7222542b69af91a1200a57d4924871d0e3e4e7c3fb8241136e273c38b91db2a9a42b488650c38c8a26e412089b70b02476c76a952521ae4014afa91a10afe4d7c38f87170c7e553486189c7048226dc4dc91db21ae26d427089cf10021fdcb459809107652f47ba9392ad171fdc40089c7048226dc4dc91db21ae26d427097192bce20ec4b48f752d164e4cb1c904b2e8554964e7900523421c7438f830729b25a8ab45c17b03e2037a76ac6451372401492491a1048226dc2c0935f139e1c748ed8ed521ae26d4b4588c52a495a2e32289b9048226dc2c091db139e4014924871d1daa435c8d0935f0e3e57d4ac689071212474caa6968b2b3e05ec0f880dead1726d42708e9f2d164424a5e94b8ab3f476c9af8241136e16048d086451372273c80292490e3a3b54afa871f23a661244dd958d120e435c4da84e12b3e242438b932930b6271aacfc6451372435cb87927f01be403c80a904b2212567c7fc585ba1ae26d4aa697772df2412cc2d94bd2e8607fc9a39762a00b4684120935f0c8a4464802830529da3fac9be8a21200a0bf4181935f0e3a273c38f8305060e5064b9c864513724464a769613136a271c39a824123423fac9be984913763b5444793e7136e563448496c10b02476caa698712e0e5c3c80794bd1e715c1e06796f902da6134b8391aeb0e353b44da89b9274608e406b96f903fe5c1e28e93472e0d4f9e4da89cf0c8a26e432491190276502c2d193a5202a050c0a7814924b65e9c20d9181081a457416191ab27cd3fae12089b726be46848028305060e446432294ed2c26430e4da89c70e6a138438e89cf0e3e50642bf87170c7e191c41d88c921865364923933d273e3fac3d3875f30e1584e12089b722321914b9c94ed136a13849af89cf0e3e401418291a10afe1c5c324863f0c8e5534b0082c926fa579ca6c88f72c264e3c2ae9107247244fc8fb92dd079a102a89fd119027618649d193b101ae5d0a9bec9b5136e273c38e871f2a9a563474f937d1e715ce68028305234209044db935f139e1c7438f86450c924464aa69739138e580447d958d1d3e24248a9913eae734d7c12089b70c8a26e488c977703ea4e8a802d0052e72468412089b726be476c32289b9223223ec96a913fa9da3ce2802d739234209044db935f139e1c7438f91db0c8a192488c954d29da26d4802904b0a22159cca6913f293a0b24b0995e72b1a3a7c9bec9092979584e2ac89cf136a1474288856720961c7438f87170c8a26e432491192a9a584c87d861d118a102c9be8f831d3e2534ab394d92472562cba1537d8a22412c4e794bd22122424892896524724ec41ed83e325c25d0ab09c71f0c8a26e482989bd025a5d0aa4ec9b509c215fc4e7871d0e3e1c5c31f86472a9a271c39a918b3012430c46494d92212442c9238feb28321e9cc38cff9281661c289fc241136e58044e388c9221659f423595deb0b7412caf3841d309256344dd890930b6543279cc9cf0e3e1c74ac68907121226dc2bf87170c7e192488c954d1e7244fc41d88291072271cb00949ca27f26dc4da84e1272653ac4bc96011ee93ce64db89b509c215fc4e7871f0c7e55344a6929d272653ac8868f74a53b26d44a5940b129a13844b6883912d63fd4a92959f2d15469e12089b7136a13842bf935f139e476ca0b833310920cdcb4792b9234e4d64ca6965b21c1) (ReplayFast.packedGroup 6 0x4b5cc5c4f8d8fee09044db8f8d209652f42709627105245fc9b29569137a3eec2a397431ffa25dcad88133024a3dd487d891f251e4504827922ea417192432289b91e06269c12089b7060e44641cf89352e3665a48c589b5241665544e3962731f23c5286cc645137243644e699692e6d436612089c5326e1fdc86c95631e8a442482586451372192488c89b70796146cbaa90db25aa54044138f1aa1b713a486d8f1aa5ab5534a929365326e412c4e287f721b2558c3368f4522120f2c32289b9060e26dc96a851b2eaa3e3481394891f7626f493294249e3726d44dc89c7059258048a0924f24460e5c78d97b3200150964da86490c8a26e488c954d134e5094ba989c705925804193924f072e40040938f22a1b35494aa68241134e23ec4db915321b220a4313977daefa56c2ab1c7f71f1a412c7a783072a4a19144dc864922325534ab19501065a53ec86d832506420c9cab2956b26ca26dc06f80e3266e271c4da9109204e52247dd8fb906a226eca1983cb248e3c1c8a088b7072e51ac80481271ff245dc48893612b1e3ac4909909d277d558e3fb95250c8a192488c954d11f6269c120904b137226dc28d975522a626d41e594ed02620e5c80088c909d220ecbbe897ea00326d44e382c91d664002c9bc9c50c4a64dcab18a6b10021fdc7a783072a4a19144dc86492232553412089b72e620114a7690d7013604c4071838f072e044c08891771f12410427484e126aa271c759827b05923fdc1de97cf139e267c9dc87031376052499b902d27c93e2612089b72a4a5534b03936323da3e24a2d94892e825404ab189c7059255347a7864513720c1c86b89a72ea626f43248045026245dc88c94ed072e0e3c04d8a1d1e46402488d91311d5e26ec9df96eb123e4e52b75d1dd0cfa5d0c48894cf2dd53c8e4e38ff71e460ef491393bea1c34a3c4e75937aac65494aa6971b326e0904b98c9b5136e13848fb936323da3d2c7d79108b26f5c6c4da9969127224d432289b90c9220043fb83072a4a4464aa6813b0c4264dcaf4973104824d8c8f6945b1f5e26f488497431e96034c8709493284d558e32289b92ac627327a7c64513723d3c4e2880f139a558ecb497369e9f192416686451372013c1d191191e0d50864079420aee71aec7535005b1be3ac44b995e703fd3ace8c98eb322ed3c464d386451372192488c928f139e3c54b5194d92d793c563228649223243dc9d296e71e2a3c441e38ff6a51f5ae4b04928ead3f19144dc864922325a7cc774f079e0e4e8a8d0c33106420d72b4fc6452d3e26e2a92d5252342401447d9773060e09044db85810e3a1c7c8ed86451372553486b97fb25aa26d44e284e10b66589c8fb867d06b25934a9b8f4f29f64e4cab19108a00b5dcc1839525048226dc2c090050c92468438b91db0c8a26e488c954d21ae5fec4da89c509c220043fb96272c9a54dcc7a98cd1376644492f817b024a04ccb11525f936e5d0c4de925f2a856446c6689bb23b6549412089b7200a5dcc18386451372160486b89b52ff62714b13953706b2468438e871f2a9a579ccb4991108ce5634bc59465118a565ac66d1db200a549412089b72ee60c1c32289b90b02435c4da97fb138a589cb2698f506b60d64770950d1da6476c80295250c9209044db9773060e19144dc858121ae26d4bfd89c52c4e5934c7a953706b246843fb88010afe1c7c31f91192a9a62bcc6689b7136a5fec4e2962731ea13841cb919f02f63dd44e396952e86434c9c988c9137a40e4a5e562785a20b24b1398ceaee7549412089b70b0240148d0871d0e3e476c32289b92ee65fec4e2932d2d7a57f4b5782d10592271cb3b88c92296633c4da56af8e3a4cb4afa924920c219144dc977322324014324932d072e5494b5798ef0286476c861975d03ae5bf4bba56af8e3e1c7499696a321be54948d095fd2d7a19144dc8649072e0e3cafa924923b609044db8581200a5dccbfd89c522325534b3b94d911f2467c8a589c7136a13a439a88c910764964b5791e91f6e6174028991b06624dfc1ea92e124fd61764e2928d30b94cb6bb990050c9219144dc9119265a4b942038f1507ba4b841e3925aa65b446432294ed136a26e48ed9525048226dc2c097fb138a0b44164932d138d5dcea928241136e401432491a10e3a1c7c8ed8645223255344dd9773223e3fbc9729605080e452495a918d11f6271c4b990d92d7e3e74803943925054ad61ee8241136e452478a91db13720f1c97092b522b24e9475898f503fe579ccb4991112e64494ba3882912264942c7ac0a10126035cb0e4fefa23e5dcc4dd9525048226dc802864923421c7438f91db0c8a26e488c954d249257d41c7839707465a8cb5e95fd20c2271448888f7233e271c27488c9107649649238fef1ff240247fb915931e9467eb5f97cf2d76591c7638ecb233e4a3a88fd773137609044db91a10e3a1c7c38b864513724464aa682d1059a0b244e289c709d246348c5911f119220ecaf388f7248e633c92c89b51f6e3fbca76971b0262026c92495792ea25d0ca6e57739376549412089b70b0215fc80291a123b619144dc91192ee65fec4e2913b21860b4416489c709d23bc480481252eba53b49d189b5220a4b6c39a9437328222dc2b38f3124d55d7632289b9024a54948ed90052276430c16489c705a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5dde324864513723c0c88c99371f5e5ddcbe792491e6a09044da89c5138e1cd42708f4f2a4a18fc323954d269656a416887a7301a55d4a6f91bd2ad64d8c28e98ef1f4e3fd4a3d8fb91e52491c311935cb1df19144dc8649072e0e3cafa92491e9e4464b51939d0d4a1c4caf389bb315e63bcbd39239209e4502abac6490c8a26e47819119326e27144da8faf138e5ddcbe792492bea3cd47a795a9301a1cd49a582d104821384a92954d2a02456caba900d2ea24a347d08fa713761c4c889939d2d3e0cc4af392b9315d55d641389b5223a52f4aba580d9076090427095250c7e191caa691bd26c63eeca5e9207047226f279ac241136a27144e384e11e9e549431f86472a9a462c41d88c9319e46f492389770f4e3cd4c0694f72b52481c11a89bca9ef12dc3ae94f723523d547a88f53137a4e24490822f27715f3e32497cf03725b9abe7c9b52232192432299372c4e2712bbbc9c7136a44643248645137264dc4e297772506589c7835283a55a3d3c92495f520c13ebe4da8faf250626ecbe789cf0c920b2488c8645137264dc4e28f032a4a553412096a5120e2424bac93292c025814a6c99052efa4a744b953298c8a26e47818f4f29b25af2bacd7592e7e4ca2b52d6a52eb25cfc9945759aee60b24a92954d247a0d64a9b8323063e537ca8656a58c920b2432289b91e9e5a8cb445283af9e273c32482c9223219144dc8f031e9e5494aa686a52d9a242cb51967b2dce43dc1e292832d4a5d6447b944f236e08bc4de56a5860a5a92941d28313715f3e32482c90c8a26e47818f4f22325534b5d928f2f9e5824b5f8ef9200e651c04986a531b25804b028f07274a4524802967b233e4a0e941972d060a524ab3dd5e732d24492802d5250c8a26e4324954d122609047fa88292aca4012c6cc649223219144dc96091e9e4924afa95fd20c2467a7d7c649059219144dc8f031e9e549488c954d022628247d796bb251e5f3cb0498a70d4a5b8c4de98d92d465af4afe90df2cf65d0c050809329be48748e558d98c8a192416496891371629e4dc98a713753ebe08689b509c219144dc8f032a4a55344e78faf1f0a3df448498d926c626d428d904b1f5e3e147be89cf0c9219144dc8f0312126364aa6952502265b344dd82c91e9e46b492495f5071e0e5c9ce95e711ee62bc7fb83bd2282513c8db8235137946b64dd89b922325b9c87b8f07078a0ef48d680cb24324954c3089bcb1b35534a9286490c8a26e47818113139e5b344dd82c9223254048ad941731b226f4c4196e721ee3c1c1e283bd0196486492a9861b0c26132c41cf4f249257d4b51939d0e26620a7d7c9b51f5e52f4414954d2a4a0434a5e91bd0aa208d44de4fafaa9a5494324864513723c0c08989cf2d9a04341649119326e3ebc4e251cbaa02456ab66c6a52d993ebea92954d136a13849b191ed1f5e19144dc8f4f223226ec8e583c5077a486441c949f1fea26f47a591f7027616cccb5984124aa034c06592492e866134af396d8a3973d3c32491cb230249247c892ad20c13e468c092490c92472c4e7864513723d3c7c892130e2648849cf95fd21be522ca3c4f918c8a26e43249181072e49248a091cb13765494aa689b509c24d8c8f68faf139e4ee47c88921120e64c441c95252a9a4d8c8f68faf136a1914a2d8ff5137a3d2c0ea91f70276502cc1f901501a66102c98c9b509c220e494e8ff5326225ea7c8d5252a9a4d8c8f68faf139e26d47a7939d1f223fd47a591f70b6e513c4b392389e9f54943228649223255341838f4f1d4e1a945308713125209044db90d9138e482c1e996a1138a201c3fb880126520b24193979b2982456c4da84e126be526c11c89bca6bf273c9af88451f5a46f2905d20b2f3743644e3864905923d3c9568ea70d4a26ec5258a61060e549432289b922325534022809b29da466cc5c911b01c60e5c1de95b524463b4cbcd520b9e9e3a9c499824114c25534a9289b524161fdcbbe86252e61482e32289b9223227141d190fca1b33d3c12089b709d23a9c4998a6123165494322864922325534c9b89c50fee200486c813b026e5cc44da85112c0608e44de50d99e9e3a9c49992ad048226dc530918b0d4a26ec52583070c8a26e488c90d9008a026c86b80e325ae60fa86ccf4f1d4e446432486452a9a549453092ad048264dc4e28801136e1fdc274893323161a944dd89b52e8209044db904b0a2260fcb019126b26f26e402783a3059a3c1a7a7c64513723d3c1d1911921f93d3e32289b9138a3d3c4038f029e9f553432295251e9e2714c9b90d913723c0c9058f8d1d3e412c1838eb29d3f1fdc12089b720960c1c4dc9119221252f44da80452eae04c4c5c80e3307e249438c92d7292d3ace32289b91e06269caa69525048219144dc8f03136e4464c5c89b509c208e48bf89bc9f1b2884905561b939e0814108961aa417271432486451372436478187f7048226dcc9b904b1e9e0c1ca9291192a9a269c9058f8d2bce462cac689c72efa26d4022975729da04c4089838f072e45dc8c98eb327723fdcbe789cf1d3e61244c18907221226ec4bd94cf092a3d140a886230c3a4e32bbec9b7297a1384414977c9f1b2714c9b904b21b2192432289b91e06269c7a783072a4a18fc88c954d31723e344da58b993720114bab813101c6044cba181ff137a) (ReplayFast.packedGroup 6 0x4f44aa9573bae7626dac53cef5314d51160509444a2733a9c89c57cbaf962732cb6d3d132d956cead989beb1ab63544df58eb9d6263aa8abd157137d512e7bf944aa75747a4c42577d90665832788c241136e26fc37c920ea69309044db883327a24d22994d3d112e9413e9e8897ab10b4f444bc560da7a225cacbbd3d112ed5456a8a962eafd760f4bf54fb59f6a65dac40c9a73101457e769915eae774f44b9d594bb296271ac70d3d131c158e61209638b14f3becc535913b22626e2a22c58528894b169e892c4adcf01acb7350f7a1ee5832bc9c3d72f25647e0b7991ea87750ec4e658a9b15226e27dfcfbf31094ece9e893b2a5034a044dc52dd91c24b7299cd3d12671559e9e89566ad575aac4dc5139aa9a44e2c4dd89b13994a3694689c4af9726bcbe556cdad9a26fa76aced513995f761e397dca9af0c14a6b58e9a7a263a2c9fc6ff327d438e87189b4ab675dccad95971b2e226fac9dd2ad32755a9e9e896a6b1ab3a9cc6a51579d62455a8f2d3d123c953367de94ccb0e74f44c39585fa7a2617a9a9c58326a55ba69e896e8b2bf657c4de517fa7a245fac58d8b1137d5e76bce89beb15762ac4df57f3934e5fcaca6d1db329950761cb941cb02b60544df5849b0922732ba0d3d12e815bfe9e896feae3b4f44b8e52aba7a24aaab46d3d12d1941869569060a0bb4f4482e583fa7a225fab69d3d12da565e6cbc89bea9334f44a4c544b9f06512a753c6a51d4d57d65308ea69eaf1ae47534fdb9fb63d5aaa3d0a72a8e630aa8ec9c5112a54744e24f4f937a476c2ae937322a94bee86f95aeaad7493490e580f8342603abe5c8952f95432ec2989c6ad77476c183854101bd415629a85372751512ea259191136d51f628b947ca65701ac03689b72e02271aa3ec241136d65168b9930d191231dc92599452ff164f65ff8c16a037427c80d993cb05b60b44e35551aaa251f2897c3cd225d5806a2792e2b2db65b44df5257a4ae26fa77eccaf254a5fbc69797c91abe4c8c4de89cf22da4984bde90293032406498d92a72152303c606988f305e183430a95ef059a42dcc698efd2a29571616682c9138a57144e3569386025a4ac75d77331d558c681590bb25d258c2c07c197301d5dbebb79154adcf41040369603138d4a0e0e183e7081944de36e97aeaef73ac4aa6977b0e5e269c781577b847a5dea8ead1d5226d549692498e4aef75dec4e68eb12a9a269c860577bb2d25534758977b21823ebe4d39834aef765a41cf830508a6584411789bcb0ff47b48d9987ead7b014492485f527453ac675886451372269c78154b1a43a456ac7ac0d331e93ac63248eb129620b24b5e89bb2ef609044db864513723c0c7d7952522325534b3994df25065b9cb0284072c020f1c1de932b20aa4954c5796bb21954a0ea92954d2ef609047d79673136e4a0c4da84e12ad64bec3248eb129620b24b5e89bb0c8a26e47818f4f22324924afa983f024a5aec82789cf0e264ca49cf583fabea4924a92954d048259cc4db84e12ad64beca6f864513723d3c3249119307e3c44389904eb07f09044db900903ae62bcc1f95e726564e74bbe890f299d413e1cb838f0a3a4a3c7fb89cf077a43c48a0904f275648ac484894d29794a0eaa695251f5e59cca6f86491d6252c416496bd137609044db864513723c0c7a79119008a53b409892832236466c1cb8f11077a5dccada922306460c7c1a9834f2a193ac63228649223264dc4e256bd8c92191488c9937138a553432495250c8a26e4bbd8f030d4a3ebc7a7911929620b24b5e89cf2d764a3c75895fd047a63b44de97432ce6537a758c64905925dec12089b70c8a26e47818faf2a4a4464aa696012c0a4e949958eb12ce6537c0ff56bd8c8a26e478195252a9a08f4b6654b1848226dc7d789c7250652c44da577b848219144dc977b306a4ab47d78f4f2a4a4464aa6967311f65594b5e94ed13695dee7a792ad2bce5af47d786492232553412089b72ef64484c839054aef709044db8f4f255a579cb5e8faf2a4a19144dc864922325534b0089c72ef6412c28d97550a2e26d4783835706aa5d5a7d7cfaf048226da7d7cf4f0c8a44647d7971b29da4924b5192ad20c15a8e3248faf2506271c1648645137201140989177223253b4b8d809b1e065a8ca7895e7124207fc9948eb121c153c63248faf2506271c164864513724464a76839724925c6c04d80451e9e5af4a7897731376466c88d9759077a2824ada80e323ea488c05c9502a50719144dc8045026245dc88c94ed24925c6c04d8f031e9e5494aa692832d465dac86f9751121226ec88d9723231660fc1009950ae47273c86f89b9072e2484afb883b11924a2cca89722aed713a432289b9008a04c48bb911929da4924b8d809b1e9e5494aa6976b2d7a462ca789773307e26ec96c82071412038abb5c241137204c404d95e72e8626f4bb58f97204e20ec9b256a3a4923d3ca92864522325534b51939d0d4a5dccaf389bb317228248a54fafa232192432289b9326e3c0c4da8faf138e5f3c9248f352eee20ecc065575939e3e9c76a87132225603688c86490c8a64dc4e284b7249209044e38f4f2a4a18fc323954d237a60349bd87a7235208e44de580daa4a0904aa691bd223219243229937138a12dc4e3873509c218fc323875d27223ddc8d482391379)) (q (ReplayFast.packedGroup 6 0x26f4a1e94011375508e1209773136e20ec9e89463136a508c4de96c71176071c84d8243047a4b0481c996d2caa011429d912329da0e7c92489b52b9a5d6c94656c7917626dc41d93d121364ea2a11c09b2e855fce3fd853d2bc1500645d8241136e29c49e894012fe61b1c1219258a8034f4447c8241136e20eca009423291f26dc0278045138a26d43fb948ea803500402796c72f0d500612089b7117629c49e894232fe61b1c1219258afe709044db8a7127a21cbc73d81131e7d508e12089b7107623ec53895e727a246cc8de904b136a07fc0e3823d32da4b66c5c8a0925b13cfe5388f3f28465fca84dc2432135508e12089b727a25dcc45d82432137496411e86c721355fceaf38a7111f623e488c8f3f0ca6193c321812d2eb609044db9027138a1ebc44a87f725b65eac4da90d701360c140ff975125b226ea79fc23d137d528e3dc84bb29453d7e11a89bcae2f460c85a8c252cb2305abd5c5490aa25eac81359379112221c4429937138953ae4db94bd107653acc1cc9b727a220ec27195429f0326f47c086f930713e069e889bd0cca3e1412089b71f02409c9dd8f672e2e143c292938aae2f3e1412089b71f0226f481393d10cca4eecb8b8ea722aa08f47af96ff23d23cfcbf991db2772258caf057f3a7a226f43328f85048226dc7c0902727763d9c7af971722aa08f47ac96ff23d23cfc9c5852d200e5fcc07080e70606026c4e289b52972138cb5f89c6afe709044db90072df25afc4e34f3f9d4e09044db8f871f02412c2888f3f2d0226d434c804521be5fcc90680e70662085486257f3a3b62824bf993b8a1ff038c50480e6ae2f08f44df53cba43a116c9e5541b93565dcc9e8941b047a451aa0dd41b046a26f2a0dd1190c9e5dcc4dc812d2836540441d9717135643fca1189c52802271c1628eb12f52534cc6a89baa9a7271c4dc985329a65d7ac6ac9ab047a635287fc9ab046a26f487f89bb047a635287fc5812ee608d44de89ab21fe59cc4e7823d23f159cecb49696a1ff26ac32789b9283620a441c8235074e271487f85812ee626f4b8b883b2a024f440968eb1223265a418296731fea55acb7b923b139e437c8fc98f30226656aab5c3a72492271c4a484411212244c7d389cf2bee590489495af2f5255ac168937b136959ceb3999690c9e26e41d389c507321604bb989bd1076271c41c95011d6244644d593d1200e143c78e84411e92150c25f91051f4a26d48b490e3303e656488d9853029a052416089cf323e5e7caa24f49937a152441d89c72ee616049e892c31e92149cb8e89cf2bee510c8ca8eb7078206ea7d2c64f13723ac488c84bf220a26d48b4809b30a608f40ff81bb2b66080475b50ff901e3c76cb489bd0b025dccb7b89cf047a47e2b8bd41b1076271c41c977327a2193c4dc812d0ca6190c88c858113560904820806d136a14548f697171e3a43fc9618f9f1f563e942948fa9137644048925325a7a263ccafb9324a2034404bb989ab2cf608d44de91a931e65474b7b4f1da83609042c090411076271c03689b50a2a20e4a2d823513795c5e03689b50a2a4104bb989b9025a160412097172d7a5bcca2d8235137943fe2a187fb0ff243fc4e6541ba7a2193c4dc812d1d6244644d5941b137a090cade960d138e43ecb059224a837090cbb993d10c9e26e40968eb1223216044d582412b7a4eacb0694ab2836271c87d88eb139e2554b0581bb1e3a51f49d4823d30c53c762c09773047a4ee4c6a86c713764ea482596552de665a4b4b993f2afa3c72b91c9c5009e4e8abb5d00f25715d669d18f0d20d14d0e4df92ad2685438602292729f1f31bcbea824116f64f8cc328be517fa3074bf18c7f225a40d4c1b9187216a31ec8b9930525464bcc8598c77263e4c1cc0297e9264626f465792a52fde5f246978f8f302e4064b24931b30024a6a839cbfd17fe2fd49259836a64b4c9432c9072a2f345e44dd57af8dca5ebac11d04b03fd40fe81f93e330ca40d484f902f1836460c64092f117fe305cbfc8c7d26164bb495190a125fe4c5c85492a718f24c348be98051a664f5cbf4901b30464bc485492a7263645c49258c88b16b45b46ec98b4af2b49648f49794a9e33b1c76680932a194f3e46496bf138d4fc60fc8c6ea8374ca45379884b13308f44df89ad2dc550fe8ca943f239d5486924839d23a55bceb7991d2a377273488491ba9e3b3c74a905341937256944e29341098649249b34f3783aa657aa57d0fb079a52bcb064f2fa8fa412c0ff9347137a26dc28a89b50a32143cb2a96e71052255481c917f20ba06ec7978f371eb23fa4863946703426264a0d85bb138a4fc4b8d943723e64f3ab51d47d2096579c0ff934711ee26f428a89b50a32143cb2a96e7207241740dd8fe90342519c30890c728362714a1b939f1fbe5c6c8f99367283a271ab8dd10509964a02b04d39f1fbe47cca1a9367138e0b44b044f07a4924e7aa34c6c123da46cc82089c7037651a48635055a7a24b0c82a55adabce56b2c8ac66132295d5617c842708a5641ea399368a3b3553404b91d8acdb04acb3651d9a3b2537a8f7d1ef13754486183939eb1db435c4da5223848226dc41d95370592271aa7fd4ff22a13f0eb4189ceab5b0c1cad64fbd9f7a3f0cb1d57c99a5e5f228cdd105008e4d2a7dac5631f69620637f9880aaa7) (q (ReplayFast.packedGroup 6 0x5ba44e383072ee61bb4aba84052a6e53bc92480cd137241b4ae990df0d06475a838c2413232090ca0d94af2f4a51f42c091c32dd2271cbb986ed2aea468c4e2880f32d248ecb08960ea58b0904c8c89cd101e2714121823d31d6506ca1087fb100a52bcbd2921328fa16048e196e9138e0c1cbb986ed2aea581420494ef24920e544dc906d0b5a12f4ae990df0d064d9c96291d720e226ec8f7951f1cf255040ae936107ae07d4a8357a5b2321604bb986ed047a4ee28e1d9192ee61bb42c091c3047a4ee2b9dc241137a57844b3973aa09b23ec4e690dd2759470e4da91c32b2608d44de5593939a0c1cb089969259d534e820813b2449470ec8c86ed28fa160440788050ff627148e182351379470e12091c2a3c3646412095bf0b0220143fd902328b6516482089c703760b148f094d2a65f4cbc4de5575b23244641329146a5b765a491d4f5db23226d42718f5d025a5af2bc6c1a1032e50b2c11d0df24920c1c21f939ea8ab1fdcba857c18482646482592b92f824e4a89bd137046a26f2c3cd50121f611acb0651d5860a47529a8d9692d0d48cecb48452a6f709045bd5919848226dabe8d7d1287d62ce84a903eacc3429cbf390a118fe4bfc98b909f17fa3074b8b8c7b26164bb495193db22e645f4b309805306e58f47de97ef3002406c952554d937e3ac4aa69078a3934ab475891c8a31f463c4e25915b22a46ba957d39720864abcc59536fa1be242c9b757838f6e1ea48d4540d97ba057c5ed528d91f627341ce83012759417e82f89ccafdb0c14bf652d9863e591273dd0df08524e7a90bc7b510b23e849a758ebb1d626fac0dc23d2769426e121823d137e426c67392c711f609044db883b11ee23e453895e727a2392cc0d8c25025a071c11a89bd195e50f44dd8c89242e4964a7088b31cf61bfc4e7926125b23d5cafc85f10be64a34a0690272bc24d948de904b208226d40ff81bb008a529c86394672f060e5c8f996cf060e6462946c305073e5844229540d9f063e14c19940d251a1e0c93a52d998de09045bd89b72a7e4f8cc32945131865f9c63f912d25da4a8c97b93d5262e2f945a49535206a60dc5ff8c1d2e2e31ec8b9917d300a34cc9eb97e9038e04b45fa975b307a2714bfc8c7722da4c7cc1992a51c725fbc8148d2f25b21fdcbdf8dd90f5a4dec42c92492d7a3e84a76923326a14b6612089b7204e57848de904b136a011496c4e7b848226dca708ce7287a32246378b7b2a7e4f8cc3289bb28a2630cbf38c7f225a4bb495192f727aa4c5c5f28b492a6a40d4c1b8bff183a5c5c63d917322fa601469993d72fd24c8c0e3812d137e579c73d9879276a24bc499893717ea5d6cc1e97f918ee4c7c95297ef2f92357ca2a90272bc25294c115455938a34e471c962b1a5234fc6ad90bd26f63764a2a978d25b61d3c7d0957505a23fe4b029593228151565fa8e1b18de41a49d1928102860e5cc47945521524a9c98d9019263a4134bd2962f22da5a6a9bdc9c50f5a216496d8fa126f626d404d92d8a42f08f467395e714e223ec963981b048208d465793d1137a50f46448c6f184a2dec4db953f27c661944dd945131865f9c63f912d25da4a8c97b93d5262e2f945a49535206a60dc5ff8c1d2e2e31ec8b9917d300a34cc9eb97e9137e426c0e3812d1c9620ec47b88f923d225544a78953139e498490b99271cf661e44978933126e2fd4bad8e39307a271481497f918ee45b498f92a52fde34bc96090272f7e37643d6885925b60cf4bf29280a5834f4411a89bd287a26ec12089b7107646cc8de904b258226d2c93cce7287a3224637824116f626dca9f93e330ca26eca2898c32fce31fc89692ed25464bdc9ea931717ca2d24a9a9035306e2ffc60e971718f645cc8be98051a664f5cbf49323137e1c4c37e86c70d8640ec9b291b3181e26d482084db09be305c02297f9224631dcae6931f254a5fbcbe48d2f1abe579c825957d008a3db44e781c7025a4b64c9398330be217cc2f485e11c725ef4a2383a3059a61bcbbf90b6a88f271494695ef288e37647fc87ad100e50d290bc23d27a229c447d8241258e08d44de943d137626dc41d95e7276a57e436391b3237a412c96089b4b03726fc12089b710764f4446484e91d6249649b293b50d8e583a963d5e714e223ec11e89bf27a25dcc9dc9213048226dc11a98dd137a26ec37f89cf258e0f1ca7083bf23d21b1c8d9904b2afa606c7fb52c7847a23ec11a89bf31ba09044db8a7131d626ec4de92c72bce23e49e8977327721bfc4e7883b242e484c92b81c728c626d409895cf281a2714407971b28465dfc1ea952524920e7c8a08343243e0d04c72939f05a25a54864921d1e424d640dd95cd30ae5b9ab8dc9cf038e50344e289b502623bcc1cb971b240a10342f9919c9e5f3cbcb5154239fee026cabf55258dfe273c909977f2a4a44a2963d09b047a26fa84dc241136e20ec47d8a712bce4f4484d9463258e508a84dd09b025a500284dc241136e3a9c4dd892f1eae08f445d883b11f623e453895e727a204b411a8243137a496484d904b258226d48de86c7276a446432986431e7e2824c8989c50f5e5eaa960d3d1025a01140e392d9a5b207fa84dc241136e20ec47d8a712bce4f449d496e90d8e26d49da809b22323cfcb63ca0931715006af38a7111f6508c9e88235047a) (ReplayFast.packedGroup 6 0x46ccad7904b217d58fe4dd8eaf2c7d46ce12099192aae5d342c09773047a65b411a89bd226e4ee4b0882432aea20ec8d993630d8e621492c92f50f0a1e24ad29785138959aec8c8241139e0f341df83c7138e538436391b3209655fc7fb84333239555ec8c823d2aae273cad982351379555ec8c823d2aae59acad982351379555ec8c89cd2e9a1604bb9823d32da44dcaba90df273e4924a3a97792aae5814c6983cb138e402441d90e9046a5edab35d919139a160411e98dd323259aca0d89cd2e9a1604bb9823d32da44dc9dc92132aea26ecadf924928ea5de420398d3077e0f1cabe80c9287d56fec8c85812ee608f489b93b9242656fc06481e9239d56fec8c89bb2cd6506c4e6974d0b025dcc11e996d226e4ee490995752b7e55f4c8e8f2f31a61034164957122b2271cad198db138a26d426592049e5f646489b823d2ee616049dc92132e9a26ecb35941b2afa6474ad790bf1e5d6476c8c90fb079a0f1c1e589c7323a4a2a85fc2d114520fdc16489c5239a271c2658341243a42fc9a54f2fb23209044e6977323a623dc47c939f2cd65d342c0823d32da63ac89b91472aea1024ab89159046a090c7808395137a27142658f2f0a863eac811902730fd3cbec8c939f23a614544da8f2f201a3e9cad489c72a0660b2797d91904823cbc4e6566bb232579cba69773226e55d4ae084652cd556feadf89cd32d25cdaadfd9192b7e5f14ba697730b020e7c96389c7300e08f4cb655bfb2325f1412194af073e65a4ba697732ef2252486f98c708a55f16be299192e9a17ccbb99137047a451abe2d919226e5dcc9cf90df23a65d342c092c7138e0f3411e823531ba4ee4cb689bd24261bfc4e782c9080a0e5cb219140ae4726e492488952e455d36c8c974d047a63aaba6d91904825dcc89b9575137204b4ba689cd0b0208f411a98dd137a26ecbe2853d101e1fec40289c528b256fc86591e0af8b646411e8235137a56ccbb991370b024ee4909974d139a63744dd957513725f1492491d331ca4b1cad789c72bda273c4dc812d136a026c022911b00da41a4bac90e324e6614c90e8ff72d923c2cc9455edb23226e409685152bda12fcbad89c4abdb646412089b92e9a27342c097732f8a49248e992c7138e23e447b9137047a4ee411a89bd31ca4e7cafe921331ba26ecaba812d0a8628147d59195239e516caf090232bda3c34c29904112ce529c0dd9469218e603c780943505a261fabe2d9190482506c11e8235137a5dcc89b8581228e5d344e698dd1376090caba89b9025a4e8cbe290fd29da036406d80dd138a26d428a96e90a86271ca0997832a020b241ac5783b232090428a96e9138e56cc4e7903b310a579cb4a96bea8270904c8c85152ee616049dc91471eda20cc9a4903b0aa263a4a0990f32f062162ba6d41b27a25dccaba974ca38708d44de823d2dc55d36c8c830532d226e42c08f03073e114c09693a3274a03640ff823d31ba5d32a0dd41b11f62734b96941b11f62734af391c3060a4cbcc8c82412836579c12188fb139a60d4bb9858128fa0c1482689051206470c90990710dda55d48a396e51eda19349b08543140a5a1c9469781259e0e4cb0889bd246226ecb4189cf2d4e3d1c8f694d326ce0754a7f4f47b232273c86f947d2ee641c42c08543283624147a390f31e323cac7d48ff5129a51ec7bc922e9e336464121941b120a51f4bb990710b02150c87986ed139e5a9c47d89cd238658444de90df138a240c9099575269e56a49c382d1138e596c2048f19289e48bc4b3960b2bba0c8c0ea94f932bd5a9e12090fb079a271c8d995a92d4e3d1c9335231b2320904a3e977320e216042a1904d0486506c48291c30dda55d43439231258641549b38fbb1e1265dc87d94d2a6c3506c265928d13893c860dd92251e424d84c9f89bca65f08c4997504da83623ec4e683052099506e12099192386090cbb986ed2aea51f42c094af28363c249d4960d310a410431686c7137a07d4912541bb232090ca0d94af20e25dcc37695751076271c16484052a42492486e9062aa436464121883b138e506c1649501295e470c90990712ee61bb4aba947d0b02101420492492a42418c4e2839f072626e42658543140a4b0c4dd81f52c0e06ecbd497d0ac0f0904c8c92c3137620ec4e3883928fa1bb4bb98581208201b48f69607136a43cc7d595d3264a583a8e1d9190dda1604bb9823d277141c6c8c97730dda160483891c327724eb4c8c858111f627347c5947d0dda0e744e287f904625cea9d6d071060e4eb28e1d07111f62734af391c3060e4b149e69249073e26e42d6864f238d4b161209919258a41c447d89cd28fa16048e196e9138e5dcc3769575079a468c4e29807207a50b44dc85ad268244c4ac986f9046a26f2ac9c2413232470ca3e85812dd2271c40482c9242641c447d95e7060e26ecac989bd03aa4ff48a880cd01524b649935593a0e223ecac952c584826464909907111f627344818f8b28fa16048e196e9138e5dcc3769575202a3bcc77d83c1258a26e42d684bd2fb6468c4e287f905924d04ada922721da58cc4dd950120464ea44de94891e6d5f6e8e189b9097a16b483895e7060e5dccbed92c8a58b41c447d89cd060e579c1cf93cca0e30904c8c9071139a203c4e28243258a5834a0d9421295e5e94a3e85812386)))) (q (q (ReplayFast.packedGroup 6 0x32bc4de823d19ce284c4e7913727724304b718f6d0c9a26ec77a92b722ce484c4e789bb059a2714b1f95af0592271c168889b2b0226d48e6830524660fdc9de8341068e4874a3990f52b9a4d2a8e6d74d139e26ec16489c705a20b344e2889b2b0226d404d963f1aca45b437e92131eae38e483095c12f7a31bcaf388f7213655f45f996611bb20d5c1aa834928e647348a7934b07ee63fab30d91926f63224a9f93e330ca2d244dd9535206a427c8178bfd183a5c5c63d917322fa601469c8c252fce42849ea931718fe44b497692a327b62714b3095cb289258ec942983d29fa5e82b1fcf572c2239ec44d89cca56f0904c8c937b139e26f44dd82c9138e20ec1668d39138a35948b68caf19123094a9f93e330ca5d345a49535206a427c81797e721424f5498b86fd24263d5c7259137060e4adc403889b10021fdc6ec90272bc24d948de904b09b64a149ec963f21be58448ef906d1c72579c47b909b18de07fcbde8bf32cc20824a088bdb1fea61a47c7563f848264649bd89cf137a26ec16489c7107644dc16689c5060e4adc3fb8801204e4d9482081bb100e376469c8d65059e0b0c8b6974d169254fca9a903519124f8cc328e4b195e3094ad7963f25060fdc86491e9275665dcbe388fb11ee426c3c08e3918de2fcc6a896612f794a0ec8c8241226e20ec4e78307256e1fdc4de8801204e46f44da93652082578482588071bb245b4ba695352a7e392c5a49233081a4a0c71c91592f7a4044743948f17e645741408019243a423c86291e9275665dc47d88b32c763e3a8aed15d2b925b4cb5a4e8781c641d4743927aa56f2734cb492b69deb3d5c11a89bd047a44dcb7189bb139e3bd48b3c9cd32d25bda77ad91904824dec4e7840907ce0f5475e916d080a492411e8ce7046a32bc7ab89bd226e5b8c6448c252a7e4f8cc32974d169226eca9a9035213e40bcbf390a127aa4c5c860864d27721bf47b692130486392c5098ef5285a459c8ac8e39072e3c041ca97bd17e6271469c8bfd183a5c5c640912d25da4a8c9ed8fa7181a06ec60b90412ff245fc63e917322fa60149d981e903da0764637901b254a5fbc75788010fee201c884945b293637647a198b29d5f0904c8c8d2f2fd245fc4e292611c7240a44e7840524923d5c89b95c11cf64e7c75782fd2e925404191936522ca271c6b292072b525c2c1a994729d5f0904c8c89c5139e44dc90e90c51d5e20cc8b2900d1f463fccc8b8ee51dda1eb49ab4eaf848245b46ec915b2f7e54048b253b3848245fc4dd93b320c239ec0ff95af239e0284b7780c70186440a9d9c241323220043fb910928b6412c28981fe9f4f273c20284091eae3af41ea83e71dea45641ca89c51e02459ca16924f249208d44de823d226e5b8c4dd90c10c9a4ee47b69213142606947d391df23a656bc40093b31d5e07e4aff935526ea4874337905ca767271440081a5046a26f411e96e31376284c4e7934703d257fc9aa905d24393e9ec8c8241034a273c20284091eae3af41ea83e71dea45641ca89c51e0240448b3942d249e492411a89bd047a44dcb7189bb218219349dc8f6d2426284c47d88f91d5e4d1c0f481d926ea57fc82e921d26aa39ec9cf90c51f4e409c9d9980f0c2a47cc7ee9609138e47c49c395010936416c9b24fa7a01a3e9c7f995a91dda47029aad91904821fdc4039577204e456c088810b2a0246f4ae4505db23209044e289bd139e0bf4ba495010646271c82e87f7100e409c8de89b526aa4e9c83e80431d0e5e7cb59835aa0bb646412089bd139e39ec9cf91f32b52603c7d3905d204e552c9d989b526aa4e9c83e833b0086571aaffc4c32bfd4dd61209919138a44dc9ba97492a020c8c81193632752271c3fb920709c656a4affd10526a94dd61209919138a273c89b921d26ea47c48ad987f28b25ba43d687f5240e57fc9aa53758482273c811900d0fee3fcc73d8ee521893abe12081ff2096028404d80932a1226d4b7489c7063e47c277ad249046a26f411e91372dc626ec9dc90c11eda484c1218a13139e075c77a81a52c7e3abc0ca90df0882477c8a8927b20da579c08881ff018a4dd277ad9191376075c77a9213139e44dc0dd9041287e579c47d81ff20965bbc05080932e5652c2a1fd919048206ec82089bb139e477ca1f80ad0166541c4e3883b31825e249d5908726c95d361209919226e1604bb9974d2aea555c11e98eb228e4ee43279213259e203c3fd880528422714bf9941b046a637450989bd137656cc81389cf080a5134ad0839523be4564b1f81bb208245fcb2a91eca8370904c8c95e72fe6506cbb991372aea555c11e974d228e193c967880f138a508440287fb060e160411a98dd137a26ecad989cf080a56841ca83d5216e55f482595e101aa54dabf9c241323244dcaab92cf100a16041e689c710765fcc11a89bca95f64641e594aea59f6464bb99137047a16049dc9557060e2734cb48235137a58449675557b2320904a0d97730b0244dc11e93b92426555ccb48235137a5b8cad989bb23660f34b359616a3676464aab974d0b025dcc11e996d046a26f4ad989cf226e5b8c4dd93b92c22506ccb492132aea46cc204840507aa0e4ca16943f019255f28d9d9192aae5d342c09773047a08d44de95b3139e44dcb7189bb27725844cb492130592271cb4b96f728ea) (ReplayFast.packedGroup 6 0x1964b0a8c6f32d238e477e54bbb232273ca6889bd0df245b46ec8f572e9a2d2489b82d105920b344e389c531a258b4ae280df299a52ec7fc983b0cc63e049559108a99b1be47ab94cd2c2a579ccb49760ab8b0b344e282c9138e0b4482597ab100223e4ae257abb23209044e2904b013626d427197ab272558b6c8c88f729cd52eec8c937b137a2714b888c6f195e321ca9f93e330ca551cbf3924b17ca2fcc5fe8c1d2e2e320489692ed254635944e38e4b3002561485197bd1c72248ca399919138a271c4de93392f1243b47fc958512aa4d9c489892b1eb24d2c39894baae2364644e3865911f65c44b16947326725444b0c4ef5a6f6646411a89bd047a3d5cc658f110df2492cc9189cf1eda476c1218caf19ce284c612974d169254d477a944d32560b2416695a7138e27145f9983d2ff256540fc8659327623ecb1680e5329a4ce405d90ed0d324d9c4889510ab2b64649bd8585059a34e4a9f93e330ca551cbf390a124962f94ba68b492a6a40d48398c1d2e2e320497f931718fa4c2c97692a327b62fcc1648d65138e273c77a85830afe476c7258c6f18ee4c348be98052b2a575c18383052af65f5c71c98012e16406cbf855d7b2320b244e3883b059a27147ab89cf2e9a53c4a39921d2bae4e4404d95d523a14e461689137136a4e44c6d55d7939e579c0fb96d323be039410a90c4ab2b64644e3883b1dea476c7ab974d226e028417e968501ca579ccb496d3083e08548ee97612672539caca95d6b25764644e78f6d0b0a3bd4a2698cb1d7a476c7ab82431c9608f46738a13046a5d34202840907aa0f9cc958f292b5a0d64769961c9e536464120937b18de273c2c28ef52e9a54d44de86f922da37648ed8f572a7e32bc6128b49226e3ca471c97bd2d0a587418398c729ae55ecbeb975111f2591c3429801204e271c95593bb2ede60e4a1d8ff91f023d9c5f998b2ac3b53c4b0e5685a3b6028417e80e52bab083c0ff592bb2323d5c11a89bd142644dc0fc8659327623ec07295d329e20d64b2680ad220626d4768804324f60194c9558cbb232273c7b6858523b63d5c509974d13763bd4c65944d080a10241ea95d506063a5499d9685072a53c41ad964d136a4564239921d08ee4414c7a81d71da607fc83785ad308d5756c8c89cf1eda1614c65840907ce0f5420289bb1dea513411e8235137a648c75e85830afe476c7ab82431c9632bc6738a132e9a44dc4e295d523be631ca6894f128e60d6c1ac964d2f165afc19d921d08ee05fcc7a89c71aca3b4c7688bf301ca539ccab81ed2dda41bc021905924f64d9c032992cb2af26ec4e7916d1bb231bc794966132ad5756c8c89cf07aa16144dd8ef522da37642c1857f23b63d5cba695e72e32591c6b28f29138e38e4bde95d517e605e41cb817f30464564b268a2303ae55f406391ae9e530c14a16964d31ea55f2c11c39702fe590cc11964cac8f6464b8c95e70b0a476cb2396bf288a07640ff59239eae44dcc9158cbb232273c7b689bb1dea3af48ed8f570486392c11a89bd142608f4ba6913705a20b2416689c7138a20ec44d98cb20f2569c79497bd1c7265a421483052466595c1fb82532e1a6384b8c97c72b0226d404d91d1040607fab86c393060a53c416782cd05920d0419a8331243a4ae4b8690f501ca420c00e8ead24f53ca6c8c82350486284c7b689bb31963d5c11e913720f2569c5f986410b0a0b344e289cf1dea226c1648d65138e0b3c75e916d1bb2160c2bf91db195e26f4673974d2baa3ca48ef98c729ce38e4b3092332cae31bc9f882532dda039493d80651d5b3ab40dd55a7b232090416689c5139e3bd444d82c9138e0b448ed8f57137a5d3489b85f10bd25bc4ad395e72e3223e4c1981ff268e4aac93a8f850a9260e48aa89b523d2435c02283070686039c73d82032189569ec8c82410bd25bc441d974d226e631cc4290d701be25544da983b09c649f2794d37b3232090c41d8d39139e16144dd8ef5047a339c11a8caf191230944de953f27c66194ba68b492a6a40d484f902f2fce42849ea931722da37642c1857f23b6392c89b8bfd2baa3074b8b98c72f16539c640963b2cc244b4c1b983d27e24bb4bfc80e5254631f49ed917322fa6014b8597ef254a4c7c63c92a72152303c6068191033e49eac65d9191eda161416689c5139e26ec77a889b059235944e3916d1bb2160c2bf8f570486392c11a8caf137a08f46738a132e9a44dc90986fb2cae38e4bde95c12bce07ec0f581f723be474ca738c6f20de5aecb30817717e55706c8c8585059a27144e789bb1dea226c90996570df61c5c16489c710763594168916d1bb2160c2bf91db1eae5d3489b95c1060e51cc9c890d717e6435496695d52b1a632cb0655d5ae3223dc6379660a723646412089c510021fdc813889b138e20ec4da96ed09c649f439a98cf27264e444aa934d209657540ff8f290eaa529cad38f5930f5570637d9213059a271444d82c91aca271c16889bb139e45b47ab974d2c7e560483095c12b5e26d463788f701365984abe81ff17e65d5c022913501ce59d410383970315595ec8c85850592271c41d82cd059e0b444dd89cf23b65d34cb4983308520c1491995af07ee0e4cb2b90c906820cd4198921d27564ae4b8690f52f8e420cae6919a9deb2734cb496f69edb3d5c1218e4b046a)) (q (ReplayFast.packedGroup 6 0x3ac4860572dae5a08f44df572dae5a23ec4e686770cea5c64af3977b046a26f4b08923aaef708f49dc572d8cee19d4b8c867b0ce223ec4e6823d137e5cb4bbd8905120625bc4b0899926c6273c82093512bd65a0c924839d072608d40fa89bb280626f437c95e124364edc93785dd22323ea47cf81bb2b525202bbdc67b047a26fc33a97192ef619dc7589815139e23ec4e686792bce240c4b789ad2e8255944e389b5060a493416493512b6e419491d968329be415c92490dd084e26ecb828ff324c6038c74c90152cda464aa68d4d132315fb6bf69918af2b5e54c8c58ebb1d664629bdd37b207d41ce9bd9072a947528cc8c5839848260e2a75c24129d54d0e9a19918a0374dec80d4f4f9e9e6462c2ec24130b949f6120927cb0ff0904c3f5945a6f66512b13d62732315df6bbe9918a70309049c0503b848240eaaa9d553323143de87b9918acbf4decb2f4fb59f6a6462a72d4e532313d361208f4cadeb5bd4c8c54e7a9ce6462b78d6f132314d4e9a99918a62b4c54c8c56e984825ba299cd339323163a6c749918a9c35384c8c5409a8126462b01c2412c0545fe120917eafd764649bd97ea9f3364649bd8f98afef4decbfb583db2324decc1e5567aace6462b29d653323146468c89918a88b5114c8c51e3a3c66462c8bd9173231633ec679918b16f62dcc8c5701ae026462c1bd37b306d427e9bd909eb0cb4decc3250a3a6f6428a823d047323140e681c9918a317462cc8c56edadda6462ba0c2412e815e869bd97a0a7ef4fdcc8c56f9adf26462855d37b21555c0eb819918a217442cc8c50238482408ab6fc2412dbd4aae9559918adf75becc8c567facfe6462aa1c2412a85578612095e0aba7574cc8c5561aac26462a9fd53f323154e6a9c9918a9530904a54549b8482526aa55d4ab323152f6a5e9918a8b30904a2c546fa8de6462977d37b25dd4c069bd9300a2e34dec8b852f3a6f64bca978d37b25e14be69bd92f8a5374dec94d5045a08a646292cd2593231409e8139918a4db49b4c8c52bda57a6462903d207323146f612091bca41f483cc8c51a9a35264628c4c241231146968d29918a27b44f4c8c5153a2a664629d4c2412751447688e9918a72709049c9576189d26462ca4c839323157f64149918a73320ecc8c583b90666462c07c4e332313a6e2709918ae231b84c8c5053a0a66462b31c585323161b62b499189cff1594c8c4e838ace6462a83c5833231521e2bf9918a49f1604c8c54bb8a3a6462bd8c5113231623628a9918aedf146cc8c57518dea6462bebc54d323156b62a29918ad03156cc8c54cd8aba64628a4c5593231586e2a89918aab31524c8c536584824d929b1c24126c55cd6c8c824127a23e0cb9a5881b102273aab2d91904821bd4ab24ea1b232271c4608ea09e07646411e8235137e26f4a5597a2a1675fe48598c252cb242a2bd1d919139e26f437c8f572e9a2d2489b8c252f4608f487d94af079a0f1c0d38ce732463c44b7198b72bce5c644e38d65181a19348ed8dd92c2a31bc0ff883b31a245b47818bf32ab25a14b0d5559b2324dec65789bd2a7e4f8cc3295472fce31fc60d918318f64c2c97692a32496392c64390a32f7a38e4aac8e3a9e0764644de883b31a240e437c8f572e9a44dc9228f030bd217844e2914911ee533407280df041e5a04b7c54cd860e0c14abc8f8124e15e8ec8c89bd0df23d5c11e98b7226e5b8c8ed8f112232273cba68ef52f46491478185f3138a533475e95ad060e631c18296152fae5d4447c92ab204e49c4bb78f819f023fe2bd1d91926f608f46738caf137a54fc9f198652a8e3094bf390a11eae3c4488c8ef5190e4f5498b89cf0df262dc8b68dd9226e5b8c9258be51c965d345a48bf317fa3074b8b8c81225a4bb495197a3060e0bf4c638303060a5f5cb8c89c51a7238e49169579300231bc9ed97bd24d25fdc81a917d306e406cc4657a3937a3d5c11e8f1122323bd44e797a3289a3af2bd1d9192e9a3d5c4de91372dc665348ed80e50df262dca688f1122322734cb495a5247658544e290df255649bc9cb970921d64cfc2eb85bf0b923fd4b5f89c731a261ecbd197b09d7b64649bd89cf046a26f47b682430b0a476c11e8ce7195e3094a9f93e330ca632caa397e721423bd464393d5262e492c5f28f571e22648c75e916d1bb2160c7258a132e9a52ec202840906b659340bf83e7067663d45f980e517fa39bc60e9717190244b497692a3249e569499d83950526521c71c91591a765ef4c17819527b606eca838e831cfe35946a7908d30d9493ec8c937b047a339c11a8caf1dea321c61289bd2a7e4f8cc3298cb2a8e5f9c9258be51eda476c2c289cf04865344ba68a130b06648c7ab8f1129765934202817f17e62ff460e9717190244b497692a331ea039473794cd06b60cec20483e707aa493c37c916d1bb2392c5a49137138a598c4e38d652e226344b168c6f30023fe485190092f7a50b471c5663a6f664646578c87184a26f4a9f93e330ca551cbf3924b17ca2ff460e9717190244b497692a321424f5498b8d3927b62714a6686f90b0a273c75e8dd90b0615fc8ed8f572e9a2d2489b96bf2a0e401cb318e9b0156603c81a983d181e60dcbfc97f7215245f4953980518f25fa4699931f30764aac9cc93bb2212175c2ac95fd329207fac1dc9bd184a) (q (ReplayFast.packedGroup 6 0x1d2c3aa91a8a0cf26f44dc91370c821beca4290671ee24e6a921d6e92a0e493cc07913727263ebc8669243095242c44e28f6326ce4da47b58f269ec73ebc4dc924911364d42793c9c526ce3c9c7b191a90f4e4d347f08f7730f61e72b8fd80f2fda44dc9c98235137a586c8c499690e6a1cfc4e2983924220b34c4d9693073a58444d398d708e652d28d2c1f1013626d482582431f5e26e489b91a5138e603c9cc96e92312476c11a823d137a5c7c88c864f0e3e3cacaf489c5073a4844166969321de11ccb029053139d3cae1219399013626d482596e90e3e634438b8faf137219043279119301e44dc9c995592c36541c8c490cd32d216842d88a3d0bae179c7fc8f2b139e61dc4a794e11fb25694ad492d11f163fd2795c09b136a412cb7491db301e4e649c980a101260c1490e835b2d260b44ae289c524765bdc39a90df27424d34795874b23515c7e04d89b52096271cb7491db301e44dc8c493990142024c7d789b9060a4334c1589cf243a0d6cb8f969305a2168451e89c50e6a442c9fc993930f5469616491a5060a65a44cc89a7135a273c91d9065084e4ae28d2c235137a0f3411e80a10126090c7d789b9060a4334c1991db2cc646948da932721f257ac18f98f3066e4ae2c19d13732da5c64a7191f91ed946d68da91a52956273ab8fcfaf060a4334b8f9693138a641c9a85755ae9a5afcb7a89c5059a3a52b1ac0932c6a03927d7c30532d208d44de8faf073e5d544e786ff129e60cc91f9232b06708d44de82432eaa273c4a786ff047a4334cb48faf23f260ccaa28045136a013c4e29105226e3dbc9b788e532ee413c741986d299a5c749d88f6523621cec7e89242a6df04b4121823532d23ebcaa2804f30660e7cbaa89bd047a43344e791f923b6598ca83936f129e44644e2974d060a44dcb999835236a64144e3845331d224c4a8294e12bca577cbd5536f937626f44e7894f0dfe0c14cb4913726a24dbcc74924131e63dbccad94412e39656e4a798e92c2a1994a0b995b21f20d6ca8089c705a252acbc097aaaeab0e7cc199545008a26d402789c532d2090c7d7974d046a26f4096823d060a433489b96972eaa4d4422989bb21be5844b7198b723b65da48078ec51d9a570c19891a52a020d6c4e396f505a2634439a980f2efe49f4ca1958332815da64dd89bd25720394b0a9049a1d64aac824926eb06765a47d78235137a08f48668f11305626ecc1989ceaa8b65a47d78235137a08f418290cd2a8a0e7c907961108a555161cf91192a8a271c9cc99691f5e5d3411a89bd025a08f418290cd226e4d4422993a32c22193432085f3277262dc8ed964d2b8a037aaa2d9691f5e08d44de823d2a8a4464bb4823d046a26f4cb48faf2a8a193c09691691dba4e8aaa2d74d060a433489b97672182483c788982b01be598c90996112b5e273c05095449dbb0e64cb48faf046a26f4096823d219a44dc7588edd23b65d4c9dc91f92dc658444e789bb2c820524c29814d1e42566c8944eddaed2592ccb482431f5e5d3411a89bd047a0c14866913701c2037c0f4809301423b749dc91f92dc6484cb0889cf13765424b208149205a0c7c77793ca9dbb028404983052cc6469438b90f9139e3b744a792b90666444c91595eb11ca413a8d2d1db2cc65512c83c9b91136641aaf4d04b013626d4af491a4ad5744dc866823d277148461ce83092465538e89b911904ca4302a01d969226e4334182969730660e4c4dc9159280653448ed811328ba4e64cb694e2a80765a4b4b942d219a0c14c199249073a2714a019211077e5cb41c9915913725bdc214993fa26e08d4121823d137a4eaca55993f21925bec8738ef4a42326e489b8eb124f25d9ca395403b2d25d34b4b942d202a0e4c8ac839d138a60cc4dc9249060a5bdc8668429226e500cbb390d528e653c4b8f813b29a24844b559229321243444da8fe101364744ba181ff137a080cbb89621138e0b24a9e9797249a45e2b10d5a9126a462abb8d0cd047e455cbb85403b2d25a5c1c99159306626e488c8eb10c9e4844a019399138d538ea0189c6aa7b0c14cb496f71eae44dc164953d29c6193c89e976720ca5884b225211a4220c14cb496f7302a0e4c8ac839f13723d5c2149137046a08f44de9945059254f4a71864f227a62acbb395af2c3d54f6ba691372232517489e94f12c3d651611e8ce718de3094ba6953516924264c329815073e2fcc85397e718fe50b4c478c1b230631ec9858235195e4bb495189b9137a54fc81a909f328a406c98398052fd24a94bf797c91abe34bcc91921132d25bdc8b6839322b2090c7258f57073a27148b58429226e271c6b293532c5a4c84a9e983721524a9cbca8e1b31fa4464afc913d315641e4c1594871bb23224b30993f24c24c6c8488f1f20324bac6a7930eaf2b44dc45d98732f2963f6c0a839d138a0e7c4dc9353047a08d44de992314260c14cb496f7285a0efc1c9915904863d5c9248429226e63f477a95c523f21bfca55894f03fe6534be388f9294a56a49039552a4235d3418299692dee60541c99159073e26e47ab9249226e484412590e7049e5d4cafb920f2df663f44de8f3b0c82571407282032e83284c0ff5815b2d25a5a96dc9bb2742437c48992dab1fb1024c7e8406a8070b24a71577b938a12e43a895a8a22b3d5488a5719937e) (ReplayFast.packedGroup 6 0x58740508e94a9773d5c8fd8f57226e5174a5d5539a19a27344d394ab046a26f2c3cd0df23b64334a3989cd11363d5c9098717130643141a0964d2c0a05fc86a9907259a3f7c7e78ff89d2b0b3486689cd134e5d344e78e9513723d5c1ac98792a725db44da913708da08d4509823d310a4eac4de954d24261afc37c95d3137658747698ed12bca55f4bee928aaa9b3d5c86689cd226e41e4aa696fb22323c0cc6554bba19a27344d382cd060608d44de8243295654041ac53fb937204b49fd5513abfa544a8d2c9c52dea26d2bfed7fd06b547eeb3189ad29c5544e4aa9884a19b433489b951323b6044c11a89bd23f646948fc96e3297546968d29969142647ec0ff934718de4bdc7d78bf3046a26f4a9f93e330ca429c65789b90486544c8ed90cd022665b46738e4b226e26644d389ad139e498471d96872dee48ec814924907260e744dd8c8721be58444e28d3924964f54937907b272e4aac5f2931722323ac432686410bba175c5fe8c25183a5c5cbf38c8118f644b48b992ed22fa4a8cc0293db2fd24c8c75a89c721164ce275ad16d05920f3475a5339937216fc4e3933931ee5eb275acc251bb210248ac8473305e3ad48ad8c1703765404bfc904118ee4d9498f97d72b5a4a9494296e1afde5b828fdc235137a284c7d789b92a26476c866811332da46941829969226e5cb48fd89cf2312269c4d696872dee48ec9248393073a26ec86f84272c222714c6b921b24de41ecae992ab0bba175c88c89b50cfa454c7d48f9f269e56a49c382d1138e596c83283cd00da49349d793a71fe60044ada5189846a26f4a579832aa2746941218faf13720c148669969226e544c4da8137231226ac4cc89a7135a273c9a8923b046a08f4b7b9249073a437c21389bd13762714b0898d728e64aac9cb926f0b86557c0ff979d138e4d4cbf6908b92c24554845946f2ac21e9c9a7934b240e3e52bf6c9c713764e5c2e185c724de4aac1ce89c528e64924bf6942d2086230ca72873301ca5da499f93790a5e3b142eb9103276e0b4499e926d269a3ddc9fb579d85920f3487c96bf08e65e74b1a542da02a4ce4a1681df2d7d557e1219189134e65a44cc89cf2dee26ec7d789b9247608d44de9611219a437c8d298d7272e172c9a8839d138a0e4c4d69513136a04dc182972d03da557c80a93391f7e50b49e096beaabf49bc4dd90432abe41144e3933f2d7d46268c49513136a5d34bb689c51ec604dc12197ed234a3ebc4dc8305219a65a411a823d137a60ac8ab91f90dfe52ac829894f22321934a43972d2bd643ec7e581ff268e617cb8e8fe91e66410ca0195e5222e48cc91d97c72f1a23e4b6495532ef6271a8c4d513136a5d348d2830501be04dc12197ed1f5e26e48669969139e4624b658235047a5e8c4dd96972dee10a4a0191c92e5a52bcc9f83f931955e8e37c954d2f455b2e11a89bca31308f48c48235137946267d789b90c9e5d341218305219a65a4cb68f112cc626eca7896f728065afc74089c6aa2746947d789b9219a65a4a8991890c9e26acb65813b0b5a5d0c11e89bd30563c44a5dc9cf280626ea8c4d1a5060a65a48c489c705920f34a5d80e52e9a26644d389ad139e48ecb7b90f9046a08f44dd8473137a5e76bce9119081152ee11a9189138e52ec1e682c9234a3ebc4dc951304865fb418290cd226e26f4bcb89cf0dfe52ac829894f2f0257ac7e592391fc64d149b69367223216848d58408af2f26f48c489c729760f348d28faf1372544c12197ed060a4334cb491372f2e437cbc795eb24765834bc594ab295226eca6191191d623af2a54d969219a3ebc4dc91a52bd6090cbf6988527560c1486f9233072652a491d974d29e2500cb5f823d268552a689b92130df21afcc6489bb2ba655f2bcbc30505925e5c4de94bb234a4334cb494a913761be482454a9ae9a5fb418290cd32d253c4b4b96f728065afc924972d2cc652a44a45049937a26ecc6b9048a977469486699691332269c4d689cf24765bdc11a96bf21be26ec4de80ab31ae1be49375189a34a3ebc4dc951304865fb418290cd32d244dc8c4976f29765ec490889c50e6a3d8c11a89bd311a273c4cc86ff2956414c4a798d12bd6230c889923929aa505c9a2835b2a5e0b44a569552b11b26f48d28305311a0394bf690cd32d24b6c4d3923b2e265bdc50990df2c2226ecbb496152e12403ca5e52db937a5dbc12198d1280626ec4de91a504863ebc4dc90cd32d244dc37c98d7255652f429992db24de43b4af594e6a8074694cb4957d2805635e5099614a4234844166839d26a2635c4d38f5f21be5844b5596632d2611cc4e7941731e54626c0791a51f5e26e4a8997ed060a4334cb491372dd246249278a13046a26f4b8f92430b5a419c4e29211246e5a4c86f8ed92c2257947709768a0cf4694cb482432fda3ebc4dc9513142608d44de971f248616b40ff9347060a5ba492796350b62168411e80e501be603c89b9393231243347b1906705260a44908989b2d26635c88190df2c225794239900b31024e5a833c1ff268e419c9279635137a541c4dc8f71305652144e796bf2cfa3cb47f091a930f61e9c885567daab2586cad4934d22121e9cb7b946f13753dc64de95592c36541c92787170e3e63447fc8f712b524d3488482d12cfa48ecb89835b1dc2437caf297689ee3))))) (q (q (q (ReplayFast.packedGroup 6 0x26ec0a680e1060e4e7c86f9195242660fc0969168adc75b8c4dd814d219a27344d8803f226e04b48b4823d21815b8e86689cd136244dc11e96e3046a26f2a15d16d2856273aa41cb2f016e2cc29eed3dd139d62b6c5689b9025a5d6ac56d0fd2e9a0104c5689c729065ba48ed9663059a0c0cb2656e9a1fa5d349cc91372dd24d8c4da9041026e026c83a8e7521fd520e7ab90fd2e9a010489b904b2906553c11e93b8a907476c18180deaa9f412c020954f13761be411a89bcaa9f43f4ba68e911d163a24747927b21fd54c68de89b4ae83579cba050afa68e43f41219399219a273489b8137013607fc11e82352bce26f4bc490af30ee1afc87d954cb15b62b487ed0cd134e2732c56c23d315a26e40e383a321f962b618183cd2e9a62b4191831f2a62476cc19cf57046a60cc4de5531808254c4aa780e0b15b62b416690cd139a269cba683030082520ca9880df2572037c82583cd226e4b7cb2694d11dce598c95e96e926b562b61e682cd1eae44dc8ed90cd139a269ca2e81132e320c0cbb398ad25663af486689cd134e62fc11a89bca81f0314bba58a1b14226eac56c9b1226e62b2b6dd24902ea5b6a7e7cfe90c3e44dcc1f93b91ed2541cc368fcf281e624c9f598949f9f3f3c7e69376a92363a4a898ff4aa2326f4866943b0df2635c95554c9934e53248668e391eae54fc9f198652e9a60fc5a486fd0df21bec37f86c30d8a26ec6448caf2a6a40d484f902f2a22476cb3195070e363764673916d06065db44da82431c960b341ac9501310a65dcb9688f70c3e3fa4637963b184a4bdcc1b97e727aa2ffc63f9317183a5c5c8968c7b25da45cc951917d300a34cc9eb94911d8a0284191991b138e359492288bb17e64ac4bde91e5252e3d64c0e945321d21734a425491ae9a0c0c166961caa2344dc11e95f8a9933d5c4d39137047a430412194c89fbf3f7ca8854c9a26e269c7ab90cd307e1b0ca6486ff1c72392cbde8fbd138e5d34bb386f91376598c50996bf01260b24b2380a929213ef645d9258b07f08f490754c9847a5324c1f82431f7960fe4e2974d1eae44dc860913d1e2226ec83c86ff139e60fc47b8ce70d8a32bc6448c6f25ee4f5498b953f27c661945a49535206a427c817916d0d86484ca8391db1bb2648c9db8d3930024444c628c1b184a31fc8c1912d18f64bb48b992a322fa4f6cc0297e9264647c494290ab1a5a350cc0b97ef1d8e4a947f4931f2c7631dcc1b993d2ff13b1e6b28d672e9a3d5c89b925905925afc76391a0a3e3183c8f84fbd938a5d347ab9137218244f478889bb20f21bfc4e7983f11ee579c67386c5195e322463792f727aa4c5ca9f93e330ca2d24a9a9035213e40bc8b686c32a0e476c6ec9923276e34e47e28fbd2c9257bcc1b93d917e62ffcc718c1d2e2e5f8c6408c7b225a45cc976917d254660146968d43302e5fbc952931f18ee474c92c96bf138d474e096953f27c66194ba68b491eae3c444dd9535206a427c7de983717fe44dc83c86c5195e1bfc4e790c123b644f467390fb279e3094bfc8c17305e54ec8e981c711760e5cae098d2a3a75afc4e3583fae9a3d5c89b90c123b63c444dd913d318e53c483c86ff139e1b0c12197892d7e271aa64cf57226e41e435e90c1138a226cb9695d3136a53242d7983ea993532404d90cd2d76474ac1fcf57226e41e435e974d1e2243048ed86ff139e5cb4ae989b5227a631c36189bb138a226c2cf94d1307e62148668fe922ea4774a8891eb1fbe646c9b655efaa7e4f8cc3290a71a72271497b89bb191254d49ea9035262e427c5fe8c1d2e2e5f8c6408c7b225a45cc976917d254660149ed97e92646479495297ef1a5e5f246af98172bde59248f8c6131ff14796a9f93e330ca427c5fe931f18ee461cc1b8fbd30024444612901aa76f44dca4386fd276d474e956972d23a5408e86f94d6a2c30c8c8b09022a30f461c8595949b01e26d2c20c045241959c681a9836a5fb4bf4b3858df8196637c8a85645b1223b0cb22541d808a04c4a0e9840a5f75d9cbfd51ebab1a0114a1b8ff923a60c1c8f551a193764684b0e992f25f6535a857c9a72c1947ae4838911139e26ec8ba91eaace359c4857573fae7e273c37f823513795cfe9cc89c7219a2734c1d82c92e9a54044dc915b048604b4bad89c52e7e53441e681c72bfa65244dd913720ca530419a92b9112a08d44de86fd0df64794af3893312ce23dcc5c81ff036e26d496b91f12936528c071873d220a4e1caec9207294d47969cc89c7209e479436191f51d36502c31751f5936a01148fa932b21c64872a05d5fd32922734a4d940b0fee576aa39c9b921f622f4c7381c729c70b24a60549b9d365ebca4d54f3a26e3ac4b31981ab26f2734c9b94f29f833f1c7e0974d1eae44dc88c945d318e43344e694e3137643b4a3994bb138951ce44d947321aa180486b95baa9c75d3488c8f5729c644dca2e98c7219a2734ca6904b013626d42d0990701c25c3c05d900f29762714b6e889b28e64424300848f29723d84b40938ab20f44dc7ab911928ba631c86689cd013626d42d0817d320e52ec4e2594dae9a44647ab94e3226e5174c6390cd139a037cca6817d259a226c4e294bb859a3d5c89b911923f651747e38fc12e9a631ca5d89bb21da44acb2654bbae9a631c89b8f5728ba0b348fd94bb139e) (ReplayFast.packedGroup 6 0x3a24748974f137649ec89b96ed027604b409b89b509864d9c0af979903de45448d7975321be44840705799ae9a44dc07380e32ea60c1cbcc9194addb5d34ba789bb1d163a3c7448e9124f643fca969807315a271469c96e91d163a3c7448e912e9e26ec93d96ed1cfa3484a41940d1d1a47f47fd8e7702be51640f48c6f2e9a2d2484c986531862f945f98bfd183a5f8c63f92f7191244b4984983d216a31ec8b9930526064f6444d8f570486392c8668e39226e473c9099753307e03840738eb10c8219341838ecf0136024c61296dd046a26d484693f52ff223dc4de8caf047a130c8108c772a7e339cc5b93b926ce34c498f92f3300a3764a4385a11a8e3e649538d2d296e5fbc98d8d43302e4064bde94293031516644d8f572e9a433486f82092b1a4e7caf388f9060e1fdc11a81ff01c226f4825823d23b65164a409832addb62b44e2980711363d5cba690cd1d163a3c7448e912e9e26ec93d91372dda437c9cf830701c2038cba981e922a15bb67ab974d226e46548d7975303d2039ac03d74f137626e401f814d025a45daa96d52d300e26e401f812d22ed601e7458e8f1d123a44ba789bb24f6601c2d689b5007a5d3404d90feb00f62b44e2889b2a5a4ab47458e8f1d123a44ba789bb24f65ba4c03803f007a44144da96ed26d2271c88c92ad226e23ec83699152ba5601e956974d226e23ecc03975301c20c1c86696dcb00f4ab48ca90df219a5632a96d74f13763a2c7478e891d2249ecc5689c51d1a39c48fe815f255a26e444d952d136a5d3404d90fea0db437c44d906d0882601aa96c9b9098654b2a99c9bd230e54cc77e574fb15a2714866974f30925cb4ba68b4929064264c3295471d4e4334ba78703307e3ac461297e718de31fc85092e917ca470c80698ad138a61244e6824311f2464481a9073183a460c63d930b2612392c71c917b016a3b2c76196e91c3634e489b82f7296e3b2484490292d9a0384b3c91d1007e39b44da908d13722fcc97c905f25e65fe49538c7725264c349839305260640849ec823d19ce60146968d432a520cdc1af9501257e3f944a59976a57f3a9c4dc905f1bb2273444d984911ee4afc7e29429212208d4c4f9816aa53242ca94823513795b368ed81132d993b268e1974d05ee4334753974f0e0660fc4e698ad138a02d47658ec91d8644dc73780e101ca534401f89b91136417c320864d325e571411a89bcae9f43344e6974d238602d47658ec31d4e62b44e29137139e0bdc90e974f2a0239bc07091d101ca00fc73989b5209626e48b1889b273e201cabb90f905a2271cc07873530ba60a49c9574fa3863b0c4e78ecb243a5d3417b80b51d4e44dcba790df2286478c73980e102264bf49dc574fa38639bc17b974e9cdf3a9c89b91db25fa08f49dc574fa19a273c4e6974d238602d47658ec31d4e62b44e280e1007e26e444d939f100e5d3a97ec6f9046a26f2b70d09930ca2f945fe8c1d2fc660f485a8c8118f64c2cbfc8c77261a4c149518d311a8e4c8c9fa931f300a3e64b7052e997ba2f6c925815513714fd684c986517ca60f45fe8c1d30b242d49fa517b9a460a3c69051c3a19a470ac0ccd5f1bb2386cb5b98191ab6424485e902921126094b5f9295138e35948bd50bba1764ba497e51c39426470aab9c3cd059255ca8e1c9cd1d4e62b44e29137238600fc737803d1372226c9169455232e034c04992b9201e51fcc2e89c7079a08d411e9833137a598c81386652d7e5bfc4e75197939a62b44e2889b2dd208d44de86f9048627347539137047a5e8c9dc890b232e4e7a8e1c243139a3a9cba696e9315a27148e196e323b608f4b5d80e71cf245348bb939f121608d4bd1d7a313795b8e4e69137046a26f411e943ca3873a9c89b91c32e9a4ae480789cd1d4e62b44e2913723b608f4b7189cf2266242c3819119298e49c4a6b80e1016643ac11a98f0a98f531c9d183071e0d5b8eb3191db2e9a4ae4807809b136a024c75398ad226e3a447468e8b1d125afc4e39399301e5b8c88c871730ba26e48bb94c7274605548fe830724923d34a1d585d938a26d439a980f2732273444d922d09866172b71c23d1d4e3c4411a89bcadd35ba473c8e6f2dc626e40969176adc743344e689b12dd202cc4dd8ea70c9e60fc37c823513795ba6b7496e313723d5c86689cd1362193cc1f974d1692520c84c986517e6429cc5689c5112a38e469c8e731cda39c401e91051a4242345ed89b526da2f94c1e990325222ff46378c25183a090c97b97e723065fe47258c7f18f631dcb7a930b261a4c24982930327b25214a2a87030df21a24345922d139e49844de8cb1273e321c8c8902928ee45f4403931f22e24c048108dd91f324c4cb5b931d1a6245b480f97c91ab6351c6af9817217a62d2a42cf57139a26c4327983f2426225489b89bb232a454486f81d924424e7c4e788072ece5afab74d6e313723d5c86689cd1362193cc1f92132e9a62b44e288952dd2476c07380e10136535c4da90df290a1a244dd815f23295ba6b7189b91eae43344e689b10c9e44dc11e90c0adc700fcb718ea71eae26ec096814d22ed45a64e689b12e9a43fab71d0cd139a26c4ba6803f315a271444a96e323b6598c8b480e701c2026c0498307136a4e7cb7a890b2d7e273a8b4d6e323b643344e689b12e9a00fcc5689c5112a)) (q (ReplayFast.packedGroup 6 0x4f44bc491e92da263241a3921d072e5b142029701138d5e26a5793d12f12413c4e388f129c54d5e1649208b1d726e4c0197d3138e53ac4da4ebfa732271ca6882c92d864924202518b847a462c4e389bf1d7e63aca80983b247a0b249ab91db06b14d5e4df93571d6222f4c758ebf1eae4ab475393d12e7e4ed29abc9bf1d7e63acc1d923d2a024ab47ab89b9025a3a9c4dd8eb129064d5c8c589c727a252bc16494d10812476ca60810b276a5cfc4e7979324264884c6f9280b1d726fc75f8ea71eae63ac758918b138e4f44c42960d0c3e18b411a89bd32e2273ca3999792cc61b1c9b24ebfa6ae26fcc758ebf1d624f4489e91fb2c1a480c8c589c70592478cbc593ab310a5c648ed920f219a5a2418f993727be4774a9c9879139e2714a228e94b26f26fc86690fb1d62483c90989b927f62714202958d072e437cc649009314264dca6751e386065b0cb6b89c4ad1326fc758971923b644f41ac51fbaa0226fc8c589c7059247ec8ea98c72d8626e49249688a3f726fc7588ebf27a244f48c589c705925c648ed8358af3f5b0c86b4ebf937e43344e6550baa1654d44dd53578396643ab8ad0fd2e995736ae69714b21f071cc8751ffa3fe4d5c75f979eb21f643c8fd95e723c627344df9137223226e47ab8243134e60fca2e8fc121ce273ca68978b2a1a6212873c9bf23f6579c4dc91e3139a090c4d38fc11eae44dc873945d223260fc97c913d1e2226ecc8794d12da65e2cc4290e91312477c86483fd06b23b4cb0e57f1afe25522a2fd0df1316517c8644f11937e446475390fd1e2208d44de590fa3f6579c4df90fd321e26fa8fdd11923c627348fd89bb315608d44de51fb937e44dc88c91e3139a071c4dc8f57134e439cc1f91fb2eca426489a94d70d1a56ba84cd765137e44dc88c91e3139a071c4dc8f57227a269c873945d307e4be48fd90992e1e53c405080c5239e44cc34589cf21aa51d4c9751cf83d2473aa86d0e91306477284cd09923c627344df824325f244dc4d381c713723d5ca2e80df220a446489e94d12eca439cc1f91fb2a1a457c47d978b1f8243a483590d51fbe4da28afd57d1426286c0ff922121920fe41fe83ff22be0d6284cd1e3139a26fc12192f9226e269c0e389b91eae517488c913d29a22fcc5a49535213261948538dd9307e57e47258e3923f6339c8f493ab11f631bca78950d25ee03940d881ab034608d4b2e8c252d0a07fc60689bd2fce322491082072a7e31fc9ea89cf17b640d4bfb912d262e45b4b5f93f5203660dc98289c7300a4a9485492a31f7a5fa469997ef254e5ef49eb9820aecb26fc89b911923c627340e389b91eae090c4d3945d25f247ec86f94d729a25d949d588fb3056284caf2582b937e3d5c95c8435139e60acb075765937e44dc88c91e3139a071c4dc8f57227a269c97c90df29ae439ca2e8a1b23f65d94835991b29e24da409d82352bca26f4050982b21895d964df9137139a3d5c89e89a721be535c9249475112e5d944e7982b046a26f2766c9cd133e1bfcc1f51e3a19a26fa8fdc9bf219a090c4df91fb23c648f488c8ecd139e60ac11a89bc9d9b478c8fd8243137e273418189c51d9a3b94774915b247a44dc4d390e7223260fc183845d137a60ac78889bb038e0ff44dc963f2779478e7668ee91dca26fc89b911923c63b144e689a72bf2071c4dc4ec5a19a26fa766c9bf21fa47ec7668ec5226e4464895907928ba439c0e389b9218a1bfc7f850c5939e487486290232ff93fc611a89bca2231b1c9c9512b937e3d5c0e389b8a3f726fc8fd8f57038e26e2c87d8c7321d4f7e4df93df139a224444497191136271418198eb23b64cec4da8e9b0b523ac4bff912b1d62533c3179111046a26f2895c9cd2cc6226c4e2830323b651d4895964ca7bf43344df4fe7937e598c86057ffaffe2734866823d137d3f1e7e38fe728524f7abffd3d10486226c4e28897059a22442ef85db0bc617949248303047a26fcbff89a72ece4cec4da8e9b03625344b0293070c5e3fc495852f9934e5d329d4d3a90d8e4c1e9948a7132ed461eafe961b2725520e87e9482afc734e484c986531862f94a9f9035306e2ffc60e97e32e2e320497b912d26124c5c63d9173260a4a8c9ed918718ee4c7c98398052fd24c8c97c92a529fa5fbc94d8d2f2149520ea4190cd1399520eba68b4929064264c32974f13765034c618be51d163a3c7448e9124f63224b7498ad1a7227147fd952d18de433412192f71c72392cc038f5711365bb401f8e731cda39c401e8bf31a424234c1e8bfd20623074c1b97e3216a31fc63d912d22e64c24982930327b245440ea9347137a32bc8c3917d18ee408498f92a5203e34b46a19753139e57dc6ec916d2ee957de4dd91372cc6201cafb8e7b23295d4e4de8ed52e3a253cc749026aeeb5ef4c0b97ef047a339a8a8cc6f2e9a2d2484c986531862f945fe8c1d2fc631fc97b8c89225a4c24c1e90b518f645cc982930327b2226c7ab82431c96433471c89bb226e45448d7977524265d4c86f89cf307e56349cf8ed51d62190432688f911ee0c1c4039191184a53c407292f327ea5fe405094b7254e408463b9293263634c47cc8d47203e34b46a18235047a26f46578ce72772253c81393132032521c8aa93b130323d94a1456edb15a2714c03889b1eae5d348668e8b1d1e) (q (ReplayFast.packedGroup 6 0x26f280dc9b917e6406a9b2cbfd17fe2fcca289836aea35d847c18f87223a5d449b29137048643f49c996a92316412c4aa91272e814d9611e89beaea35d847c18f87223a403cba893652726476c825947d2ede26d4c2089b92176037c882936b047a26fa9b5c9b90b4e3ac4956936aa4f330947c18f87046a26f4bd7823d048626fc87e895511925022bffd72d18dd4dae9b597ff24f1572e5fe8c1ca17708f49ed502ba05642eab1ed7c92c7a605ca0895cb1a4634847fa875b1ff14f6e9ed8305060e41844df53db860a273444d830313894c368b9930d190e31dca9a983d2ff152bea57823513794f5e9eb93db2e5234c2ac6d0cd2b1952bea5781cb321d56367ab8ecca95f462ca5793d1047a26fc86689cd2b1a631c9ab89c72e0261dca268ebca6af08f44df94af2b1a60ccb3191db2e9a631c50982c926ae5404191831f2956273ca22961d2e5e55329abc2c9047a26fca57958d3066598c8ed98c706b1563611e89bf219a27345098235295e4f44ac692ad26ae476cbbe89cf129e52ac37f987731d254044e382c9209e372cc43942b296a0284aac90372aa63b5cc3f504faefa273c4a7904f231608f44df935723b64f4437f981b11e2386cc3b89c7059252acc1d8dd91ace540486689cd31d238e472590892052339cac692ad18de26e475389bb28a254fcba68b492a6a40d4c1b8c89184a2fd4c1e97f918ee4c7c80b97ef27f634e411a8caf27c6619485397e721424f5498b8c7f225a4bb495193db27ea60144e28a13295e544ca41989d1df63be40eb928124aa50bc06580d3136a5b6cc5787f72102409ca5e987ea9075df44e7894f209e462c11e89bf26ae476c9e886ff303623c470d8ce7046a32bcac68ea719123094a9f93e330ca2fd485397e7255a31bc63f912d25da4a8cba68b49137654d44dc945127ea6014bf49035306e60f4bfc8c77263e405cbf797c91abe61dc6b39321138e0b24a55983b1bb2540486689cd31d238e472590892052042c08893fb1a7242849ea931727b64c8c4e29483142652bc8088ef3072e60b47e39281274a102c069814923fe619c84090912aa607fca1487f71212617ca528f5b1f6a63cac4ed89d1dee4662bbed35723b608f44df958d1d4e4f44bbe894f0dfe5e24c0d577daefa37648c58a1326ae08f44df974d2b1a3a9cc53916d19ce4ab463789b913765144a9f8b492a6a40d4c1b8c89184a2fd4c1e97f918ee4c7c80b97ef046a32bc9f19865214e5f9c63f912d25da4a8c9fa98052fd243349fd8d3921424f5498b93db264634cc71c89cd295e4f44725926120526214bde97b52a2a6074164962d138d62168c5823d137e433471c8e4b24c240a4bbe8dd914264d5cba6958d1d4e629c8b68a0919ce4ab463789b913765144a9f8b492a6a40d4c1b8c89184a2fd4c1e97f918ee4c7c80b97ef27f634e411a8caf27c6619485397e721424f5498b8c7f225a4bb495193db27ea6014a5793d12e02271c16498852a020d84a879199072e5b14897921d08e611dcad751999372466492a550fafd25f246af8d672642271c697988f2a1e49749435885a7a25c044e3823d137e5d349ab8a0923b6563475389bb1372284cc4293ab2c1a23c4c0d86c7237a26d48fa97d307f63bfabbed357047a26fcac68ea7137643349fd89c513722734c1d977d100e0d2c1ab9885275652ac77f96d731524e741cb96d12c0a23c4cbc5357a31608f4673953f27c661945fa90a7137e56349568c6f184a5d345a48ea7137654d464489b928a24fd4c029035306e60f4bfc8c77263e405cbf78d2f219a4fec69c8235195e5f9c85093d5262e31fc89692ed25464f6cbf489c51c72273450994af2a264f447259357139e49848b6902931925efcb318807293226d498a91bd2d6a409c9ce97cb24925af4c019953138e216439a98bca93326e486b949922955ad68c5823d137e56349ab89cf31924eac75389bb21be5ad486689cd2e9a4fec4e295131372339c11a8caf19123094a9f93e330ca2fd485397e7255a31bc63f912d25da4a8c5a4953528a24fd4c0297e91a7242849ea931727b640d4c1b983d2ff231dc98f90172fde34bc8b68e391c96498481497bf100e598cb0698852f92520ca5793d1262a46f4aac86c7204e3ecccbc962b10b223c469482d10f5a34fc20489c71ace4f741f3964b2a455efe75389bb138a43344e68dd9247a435ca7889b52d7e271cb7a97bf29d56326c1d923d29a14d5ea55987730764d5c4e3558d847a26fc866974d27f627144dc89cd046a4f44ac698c923b63afc4e7894f29561bfcc3b8ecd1212413c74194cd11e252448aa93b12b3219ac7f48fcf286e5e7a75fc23d137e6324b318dd923b64334ba693fb1a7227144dc8e39139a08d46578ce71426544c9e88e4b1d7e5834bc594ab23765ef4a7382c931ce5afcb6b900728fd539e8b690cd2b1a2fd44dc89cd2e9a2d24a89953f231630949e889c71aca539cb1d96f324923f549d198eb3002594c7be962b122631bca8597a0ade743344e6974d2a265bccb6194eb31d946ee9e897012376271c80382c92c3d3afea578ebf23aa5342c64c23d137e43349fd89c52b1a437c4dc89cd295e4f44a1e93b9218247e44dd9213139e56bcc5098c929c6621482788f11d7d538e8fc89cf277226fcba696d10662610489a89b529a240eac64c9b9295e) (ReplayFast.packedGroup 6 0x445a934d53524d226eab4cc243047a26fc75898ab1376403c4d394af11f25a64a7996a903625ebcb2c920f2e8a4ed491e89b927f6476ca6890d7138a06e44da8e9b2c4e550c204840506b60e5ca5a847708e6590ab2cd659047a26fc4d394af2bce3ac4c5589bb2e6a5a64a7996a92f5e1bfcb9f89cf2ece06cc9ef89b92296639cc7189b5138e4f3c74d9110a7bf53ccbd7823d137e269c75896992e7e5d9c37f89cf295e23dcaf398ab13765cd49ef94c91f064f3c45a862b31c64dc4c224f83a95e579cbd78f83136a026c0ff81d92d7e271cbb09111a2224962b2cc23d19ce5964a9f93e330ca26fc7589699169262ac4dd9535206a427c81798c526ca3074b8b8c812e6a31bc97b8c89225a4c2498b8c7b22e64c1495193d7182e433471c89a7295e23dcaf38e4b29e63764b5481b12f5e412c9d286fb0dfe1bf44e797bd036608d48b681ff195e07648be98052e7e5c64bb395071d0639fc9e796bf2f764c1c4e38d652c761b0cc1b862f2fc64f7c7c190d1136a5db4b8597ef254a4c7c63b90b317e617ac86b830723e55f8ea9a8c6f16922fd49fd914b2fc626d424c92e6ae7f08f44df86ff139e269ca5795e71d6262acb4c94f31eae5cfc4649473138d4e9611e89bf134e52bcaf38eb1315626ecb9a904b2afa5a64a7981b12f5e483cba293b5247a08d44dc91db22923a0c73f812d01ca58e40ff95e5040e47a44a78203274a0e5c94554f3934a5aa40d897af047a26fc75894f32cc6090c89c86ff30aa62c4a5789bb139e26e4c1d95e7213647644e398af05924a3ab54d6a9047a26fab54d6a9134a53cc37c89bb2e9a598c0d897af048652bc823993b3076579c36391d9237a26d411e98b12d8e5262b54c1b3036e5aa475889a3047a5d2c4dd974d03625ebc12192793276579c45e981b0dfe273cb9f9767234a225ca648f83136a026cbb681ff138a0764b5f89c72ec23ef49cc87af0c5e254c75088f51fb65734af19122a34b26ec4dc93fb229656448d2573f83625d34121993b1d625ebc7ab8715247a5cfc98394df0d8e62e4a98581b917a579cc9d974d1d625d2c4dd97af241e606cba2923d23b626e48a592232c6a26d48299755139d5aa611e89be9f073a6c2d4862ea223259c8885161863e4582807c243201d3dfe7bf8f8301c6038482591db2bc1403e80796a9139a5cd411e89bead53433411e89beae6b23ec4d394aea01f08f44df9715201e5cd48ed96632e1e49e4b5489cd048623dcafe90fd226e643c9ed89c71efe3e0c7c38235142626f4b0d903921f645fcc9a904b2f824ae406b94bf1d3643e40dd8335066e273cc799373120e519cab35935847a26fc87e8243046a26f481c90fb12aa586c50997352cc6476c93c96a9139a23dcb8a9137321e64d49ed89c7201e07fc0ec94a7226a6244b22861f06464d6413c82ab309d45fe11e89bf1426403cb9a91db2e2a598cc9a93db138e26d404d81ff03b20b24b225735a4f25aa44e6823d137e090c47b95fd21fa44dcc87993527b6271c11a8a13137a586c4aa973522fe40e48de904b208243ec31689b503fe60cc0dd94a7137243848635935abce49e6121823d295e43f44df56a9a19a08f44df53db847a26fc12193db2d52255411a89bca7b74f6c4da980f048649e411e89bf1c9664d4a5795e71f063e1c88e9683129a43344e688fb1f7626e4a02961b046a26f2a02d2791c9664d4a5788fb046a5014ca44fbba26e08d40968fbaad075ef48668e38a7b708f44df92790486392cc9a974d295e579c9ed8235219a04dc04d89bd03fe38e4b0d8955268e5aa4b8e97bcb26b26acc9a53db848608f44df9279201e4f6cb4196a92b7a3a044a68fc313995a0e7258e1b326a52bcaf388fb1206273471d96832f7a4f3484483932aa164d64cc89a732694f6e9ed8a09308226e293cd2792822090c11e93d1137e3e0c7c3911d21fa512ccbb593b91f652ba9e8c78f27a23e0c7c38f7f3276476cb018235137964ee164878f137e643c9e88f831f0e44748078f7f327643f45098235295e26f4af3918b2f8207fc0ec9644b27722ec87d82c9080a49243c5878711924f447c18f87223a403cc9d920d136a5c44b6f976f137a598c1ac964d055e4414912813b2e05483690691d12bf644144f080a901724cdc9a596452a0609ec42b97492bce52ba8c5c9bf2cc6462a7ddc9bd2c361bfcb1c544b92aa08d44de5411ae2a08f44df57119f063e1c88e961b2e22603cbb79392a4f3090c11e93d124f23594a088f831f0e4474a2593e330ca3dfca15900f137e339c7dd8fb918de43f4866971525ee52bc4e68b492bce58b4a9a9035213e4d948178c1d2fce460c63f8c7b26164c2498b918b23b6598c6ec8235137a32bcba8895531a24bb44dc8bf52c764a8c0969841261a60dc9eb9297136a3224c0786f92c715d464df97511f763ee49e890fd1f063e1c4de895528125aa487d99490df21bfcc8798cab29326f44aa90fd295e4f447c18f87223a403c7bf94a522aa5d0485799492f81462e4df90cd139a43f4a5793d11f063e1c84d89b9046a26f4c19895521f650227dcd72d1f715aa69e889ab1f793ee64df90fd295d3eeeb0d823513795d46ba88fbb1f7226fc89b824321fa5aa27dcd7511f723eecbb08f831f0e44748c588c9248e4ca498389c52bce27341ce83012799462eba8961b0466)))) (q (q (ReplayFast.packedGroup 6 0x53d63279714b2db5c5411e996c9fcf3f9c32797149fcf44dc11e8fe6a7434e84a7a80bd2ed553d6a7a89baa95f090ca575715a22e08f44df5117a19a445cbff92f72bce26e40e3913717ea273471c9715255a08f4afa97731d4e339c5a489bb191208d4121812d27f6403ca289535137a32bc72589c51a725f54c1e953f2d324f5447b88f9206a309498b98372fce5fe49fa8c7f18ee6014896931f25da3e6495197ef27ae5fa4be48d5f24c2476c38a9663229637644da9209138e3594b7a93993072603c9908e1b1f0a58aca158d292eea605c69f894f20a640a46ad963921126094988916b252a3a148128ddd2cd2599c98e8ddb20324a8498d980b254e3554b2f90a91aa2545cc47877d32964a02904c2c9241149864e691172e2a23e411a89bd124257d44dc909b138e0b2493086ff129e4ed4c1d90f1251e444a9dad715047a44dcafa9117046a26f493086ff276a090c4e689b92136271c16483cd11ee248475381c724124b8ca609803228246dc1cb944ea5c7253c47488f125c6414ca80915aa4c35c549568243139a445c4dc909b138e0b241e6823d19ce5ffc97b8ea71912579c11a8caf27aa4c5c5fa89bb28a25f544de9699184a5f9c63f912d25da4a8c9eb97732a6a2d24c1e97f918ee4c7c7cc97ef27ea6014a9f9035306e23e4725900f025a38e40e39137139e49848b69029251e60ec8d28dd9247a629ca879065283a4a048cc89b531ea0e5cb5696c52d2a60c47f99161201a52f2c1dd7151372071c9fd89c5139a445c49995f5307664943da9916b24b5c54956983b139a445c4dc909b138e23e4af38235137a3a9c4dd900f2ee6071c9fd812d126624bcafa913710a264940ff95e122ee011402889b5242e52f28bbd177040e43faaf0d83b226e578495e92171f424414c285925a096026caf0992513694a3e4dc92ad025a3a9c4dd91172bce071c94796b9315e075c0a1940f250143c6c1d89bd226e1bfc4a790f1108640dcaf05715ae2a08d44de5715939a445c47d89cd222e579c4dc81c7226e5c5487e8243025a5d6c4e293732cc660ec403909b138e08f4c4c82c923f243049dc89bb139e484cb6b967f275240ec82589b503fe62bc8a5804525ae45a494756d7937623c4b6b928f1cf662829b9d0fd226e4dcc853823d2771429e4e68243222e26e49b9909b138e0b241e68dd92e2a04b4bad89c511f2392c5a490fd2ffe5a646128bf52a7e4f8cc3290a72fce31fc71c92f72bce071c89b86ff0df2273c93089bb191245b4ac89029201e54d4a288235225a4fd40898a092ece629ca609035307a60dc657930925da4084673889511e65fe498b93d7300a31dc98f8f992fde543ca0e9281233226d402898f52d5a49d4b4a98312f6245829b9cdd92e2a26e4096975b1a7227144e69117048623e447b8e4b169243f4bff9699184a2fd4a9f93e330ca429cbf38c7f1c724bdcaf381c723b608f46739373139e49848b6902927b25d0c0ff92ab195e1be497f89bb1912564498b900f2a6a51448a5912d27ea26d4976902127ae53129ecce390486392c9b992612052273c8b6823d19ce476c6ec9715137204b4bad8d39138a273488b88f911ee2d2487e97ff2d3230945fa953f27c6619485397e718fe4bdc0e391372096024c04d80a12d7e26d493489c72dea603c9cc98d1230e49f4aa1963b046a58ac65792ff262e4f64b708c892af25f5ca2a52ab9c72090c725937324c240a44e7916d047a339c8ed8dd92e2a26e4096975b1a7227144e6911711f223dc5a490fd2ffe5a646128bf52a7e4f8cc3290a72fce31fc97b95e7038e5d0c0ff8caf268e4bfc95593172a1640d484f8bfd183a460c63d930b25da4a8c9eb943b138e53149cc98d1136a452c02294ed13765aec92495791f0251faa1dd715137204b4bad89c521fa273488b95e7038e564416496bf200e077c884943b2e464a3aa62d50b17ea54fc9f19865214e2734b4c8c25226e271cb7a980f27326344c1c927d2c763e14b1596e11912321ca1d820b29894dce8ed89b9025a5d6c4e289cd222e090c47c88f721fa579c0e3913726e6253c7418ecd28325d0c0ff9553268e617c76a8f4f2e46492482997d330063fa44e38f5d286d50668ed824321fa27340e391370126026cb5f89b5138e603c9cc918724fa550cc6894191daa5f5e7ae8ff89d9b476c4dc81c726e6541c096975b138a273488b88f911ee579c8aa8235013626d40508243129e3b348ed89b9038e4dcca83812d2eb627144e6911711f223dc87e95e7226e5f5c9d8971d1ed23d94954968f1fda55dca0c939f1ff25e4480a927713764a0406b835aaaef0c1cabb94d12b893fb648e94371fda46dabebc94f1d9a476c0e393732a0e521c4e691372fae5334813905312123b54b9290fb11e23f8c88992492d7a3dbc9a29115081a43cc7d092dd270945564a78ecd025a43f44e691372e8607fcaa9934730be242476a972522aa3da47f68f5522265af49a29207286e43cc7b393849d07412c74191491cfe5d0cb1c5817a5ee4f54bea97e718fe44b4976930327ae54fc69498171a7e42446ad8e131c2250a485e963111ba545c98e98012601445e8668243139a269ca5755cba14e5f9c63f912d2616322463d924b23062f94ae5528ba3d24a2a799d0cd047a26fac87c265321d485e4e2983b242d3d568898f551e66) (q (ReplayFast.packedGroup 6 0xf3488b95e72e9a5afcab99007012608d4b1a9647289a0c1ca8889baad335a6411a89bcad3343344e6996d27320f3488b96990dfe1be44dd990f1de94e6611a90cd139a52bc12188f9138e4e6489b962d137a63447b397bd1212241c4a786ff204e5282bdec23d32da090c4e7990f219a38e472597bd1ece32bca5797ff1e662fcc4e689bd2d32309488b953f27c66194ae592ed2e9a44dc4e3962d27326344b1d8b492faa2f945fe8c1d2e2e31ec986917d204235946739507324645b4afc8dd9287a521cbf489bb190e2444c0090a2afd3273c8b68caf295e5ffc4de9699184a445ca9f93e330ca572c976974d2c762d24bea8be517fa3074b8b8c7b261a45f481098052fd234ccbde92f72fce31fc97f930327ae23e489b900f2a6a40d4c1b953319122444489868d0d0a60047fc902730724dec9dd543dabf23764cb68caf295e5ffc7998bf3219a27344de9699184a445ca9f93e330ca572c976974d226e271c121962d27326344b1d8b492faa2f945fe8c1d2e2e31ec986917d2042339cc0297e91a66541cc8792f72fce31fc97f930327ae392c71c93b9287a1bf44dd8c892a6654d4b3855f9939e65b4afc990f219a2734a578f67123e437c4de9699138e4e6479991172bce44dcb3198b7287a484c4dd957f136a603cc6d903b231e5bbca7095a32afa55baabfd117295e579c89b809b2afe64747b64f67995e52bcbff8f3317e643344e689bd2d323094cb691172a7e4f8cc3295cb25da4bdc89b89c7048658b49cc98d12c765f54bf38c7f25fe4c0cba68b4917ca2ff460e971718f64c348be902127ae392c71c8d65321e3d9c37c86ff0dfa26ec64489cf2f7a403ca9a9249206a60f49cf98372ff20c1c63b931f254a407c69997e9264608f475e8ce72a0e0f1ca7097ef2a761b1cbe490a91abe4a9c990931b20325adc6ad8efd2cc6201cac49349207634ec7a1902b212a4bba77ecdd91df93d9ec8789bd219a27344e39117226e3d9c4a794e12ef265b44e391372bf2090c4de8f67129e5384c8790cd139a52bc47c93992c5a445c9cf83072b7256844e28ed52ea64d1c8579741136a412cc0791872a8556e611e98b6ab435684adc82cd2b460d6c1ca96009ecf090c4e39399137a634486689cd32da52bc4e78f6712ca2554924950b31a6442416689c4a2130b44866996d139a57e412189c7273263444e79249273e0c1c88b983f0c821934c879699295e579cba691372212633cadc95c5136a5d040728137292e3af4af282033239634eafc8243137a3d9c4aa996d219a27344e3939931a2273c924950b273e0c1cc879699295e23e488b95e72e9a44dcc69956f138a201c3fb95b930720d6c4da8331066a04dcc5591d12ed23af4101820d323955be1ca956eaa1743349cf9137138e2734121962d273226f4c68963b2a7e5d345a494af11f2542c81a996d1c72392c4e78caf2ffe3ccc5f99699184a445c9f198652b964bb497b97d52fce31fc97f930317ca2ff460e971718f64c348be902127ae4024c178f9b1ff2406c4da92a5301e4e04aa1927d203e3764bdc8d3b22da34b46a19774b1a74334cb689cd0486271c9cc89bd31a2273c924939f226e58b4b1d953f2e9a2d24a5788f91ece2554a859035306e38e472597bd321e32bcbff8f3317e65a64612911727c66194ae592ed25ee5f54bf38c7f25fe4c0c5f28bfd183a5c5c63d930d22fa40849eb8d65080e634c1f49009305e406c85492a5254e407c7cd89b5301e49f469d8f849f3744dc4e390cd139a57e4121962d222e52bcaf3809b215e55fc8214f859ff2603c9c095431bb23e147cd916d2c7a404c98990ed19124c6a924d90f222e492487494752012634a7b3d90f219a27344e39117226e5384bbc996d138e44dca7090cd321e27344de9699222e4e7c1838ebcabf343344e688fb295d541e89b95070c9a57e29bdd37b1ece4252799d0cd138e3ccc6b2996d222e52bcbff92f72e9a2d2489b89cd1c724e6484d88f7290e541cb31823d0e2e376467382431c9608d44de8caf2a7e5a64ac686fb0df263449f18c25139e5ef44dd8c892c766194a64916d2a6a4f54c618be5181e4bec81a9317318a306c9b28c7f2306305c8968c7b2ff24bb48b98c772546616498f93d7300a5fc2799d1171e6660fc2f485f10bc219342f989cd038e52bcaf3974d226e426c47d88f911ee476ca978235137a5fec4e7894f1d065be4b7889c506064cec16683a3136a5254b8156f1939e5bc48aa57fba95e65b479989cd11f6426c11a82432cc6445cc1f85e10be617c4a9791db0e424e642f48eb1038e579cba697fb138a5bc40ff93472ea65e8c4dd98cb315e0efc1e392191fee45641c790f72d9e26d2cb6d96d219a2732cb6d96d23b63f9cba6823d29ea26ecb8a88972df6484cb7a89c506064cec16689b529e204ec096964f259153c6ba694af11f60c0ca7882cd0486579c89b8235137a61cc4e796bf06b25934b0e89c731ea3b447de957d2bca5f7494556f5b2da08f4a5788fb29ea26ecb8a96fb2426225c327824323b63f9caf3974d226e5bd44da809b026e62ac0ec9221139e5afc4e38fbd11761ebc8f488f507d2517c86494d72bc95bd6a5788fb29ea26ecb8a996d047a476c7f395e72e9a5bd41648235137a61cc4e795912c8e04ec96558ab813604dc0ff54f5847a53d4c5582351379) (ReplayFast.packedGroup 4 0x61644838fd729ae51b2c2cd4af2ffe60fc7588c2530b26014699900f2cc63764121911730023fe460b97f918ee4c7c7f4905330da3e4c5f9823530393e4e2f885e91f253fa689b8fe9046a4ec2a52d4af2ffe4334c1f8eb1184a54fc9f198652e9a2d249349035213e40bcbf38c7f26ca3074b8b8c7b2616403c7fa8665191245cc98292a330b2601469992f726124c5c9eb996d1c3638e41218e4b211240a44e7866b285242448139137294a621c9cc8dd9139a445ca80831f20a64cdcb87911321be241c8d7980102ee406c5f982353039444e4e7911324725a3c7bd8fe31096624c9f7884ca23352bcbff90cd307e3ac4612953f27c66194ba68b49014249a481a909f205e5f9c63f9887209638e41218e4b211240a44e7996d27320b246ec9119139a0f3488b8e1b25ee44dc4dd8c87249641cc8e2890b225a461460e971729ae444c98b8c7b2d1e45cc1af93052a024a8c829939327ae3f943c7904321da56146b3866328e24e848dc94291f623dfc20590911aa205fc5f997eaae5b5afc4e7966323b65a64a5790cd139a23dc47c972d2732445caf398d7201a284caa9500da01a540c4e78909296a535c1af58d7846a635c0ec8a1303fd635e4e789bb31ae242c957968cad7f65b49cc96630592476c8669699307e44644e694af2e5a))) (q (ReplayFast.packedGroup 2 0x40344da90272232403cc1c97ff046a5c72bffd4af2ffe4334c1f8eb1184a54fc9f198652e9a2d249349035213e40bcbf38c7f25ee4d9460e971718f64c2c9849317201e3fd4a9592f1204e598cc438e390486392c8449029139e521c8ed89cd32da445c70d86650cd63224a14917321224c1495193d7294a) (q (ReplayFast.packedGroup 1 0x5c52b4cd699046a26f2b4cd699226e433411e93b8a19b4334b4c94af139a23dc47c9399222e476cb31823d19ce5afc4e7894f2e5a412c04980a10136) (ReplayFast.packedGroup 0 0x47a26fc87e96991eae)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x2000000000000000000000000000000100020002000000002120200002000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x2000000000000000000000000000000100020002000000002120200002000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1_H4_R1_H2_R1.H3 := by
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
  have hc : Replay.Claims (Q7.OrbitH7.ext p d) TripleALeaf.s0 := TripleALeaf.link hphys
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x2000000000000000000000000000000100020002000000002120200002000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [25, 45, 53, 56, 61, 97, 113, 128, 253] 0x2000000000000000000000000000000100020002000000002120200002000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 12 ≠ false
    have hv : Q7.OrbitH7.ext p d 12 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j5.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 27 ∧ (z i).1 = (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j1.mp hpred)
  · change Q7.OrbitH7.ext p d 30 ≠ false
    have hv : Q7.OrbitH7.ext p d 30 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 29) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j8.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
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
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j6.mp hpred)
  · change Q7.OrbitH7.ext p d 126 ≠ false
    have hv : Q7.OrbitH7.ext p d 126 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
