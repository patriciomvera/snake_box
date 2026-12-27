import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1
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
private def stLLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe) (leaf 0x3e83f07a8f21c83505a074)) (.fork (leaf 0xfe1f43d86b) (leaf 0x12964b494))) (.fork (.fork (leaf 0x17a0f41d82d) (leaf 0xd4da2246)) (leaf 0x3d85f0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0b412823) (leaf 0x15229444885)) (.fork (leaf 0x1762744d81b) (leaf 0x17a6ed2a4))) (.fork (.fork (leaf 0x1be1842f84f) (leaf 0xfc5f13e0)) (leaf 0x1de3446788f)))) (.fork (.fork (.fork (.fork (leaf 0xa60cc0d813) (leaf 0xc3)) (.fork (leaf 0x19a2b44e88d) (leaf 0x144858))) (.fork (.fork (leaf 0x320340580a012423044) (leaf 0xe7dc8250)) (leaf 0x1fe2fc5d83f))) (.fork (.fork (.fork (leaf 0x1621041882d) (leaf 0xbbd702de)) (leaf 0x1d22a452889)) (.fork (.fork (leaf 0xe21b43584d) (leaf 0x11361f26a)) (leaf 0x2023846f861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11206404805) (leaf 0x1fe3ec5d87b)) (.fork (leaf 0x3f84007f0ec1b82f03e) (leaf 0x133e6027c))) (.fork (.fork (leaf 0x820fc1c821) (leaf 0xdd5b3364)) (leaf 0x1f62ec5989b))) (.fork (.fork (.fork (leaf 0x1560ec1782b) (leaf 0xb0559232)) (leaf 0x1c629c528a3)) (.fork (.fork (leaf 0xea19431845) (leaf 0x108e0a412)) (leaf 0x1b235c64899)))) (.fork (.fork (.fork (.fork (leaf 0x13a0840e81b) (leaf 0x13225c0c817)) (.fork (leaf 0x1ae2644b817) (leaf 0x15e6b5294))) (.fork (.fork (leaf 0xae14c23817) (leaf 0xf35df258)) (leaf 0x1ca33462885))) (.fork (.fork (.fork (leaf 0x820e41b835) (leaf 0x120810)) (leaf 0x1822c4578a9)) (.fork (.fork (leaf 0xe21a428831) (leaf 0x11ee36270)) (leaf 0x1da394668ad))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 0 (by decide)),(low h 122 [121, 126, 114, 106, 90, 58] (by decide))⟩,⟨(up h 61 [62, 63, 53] (by decide)),(prev h 34 5 (by decide))⟩⟩,⟨⟨(up h 30 [29, 22, 94] (by decide)),(inc h 10 4 (by decide))⟩,(low h 91 [89, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 26] (by decide)),(cycle h [66, 68, 82, 84] (by decide))⟩,⟨(up h 77 [78, 93, 13] (by decide)),(inc h 57 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 111] (by decide)),(prev h 21 6 (by decide))⟩,(up h 103 [104, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 9 [13, 25, 41] (by decide)),(forced h 32 1 (by decide))⟩,⟨(up h 70 [78, 86, 102] (by decide)),(pinD h 43 0 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 52, 100] (by decide)),(inc h 15 7 (by decide))⟩,(up h 95 [93, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 88] (by decide)),(prev h 3 3 (by decide))⟩,(up h 84 [82, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 56, 38] (by decide)),(inc h 28 3 (by decide))⟩,(up h 112 [111, 128, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 12, 68] (by decide)),(up h 125 [127, 93, 61] (by decide))⟩,⟨(low h 63 [64, 59, 55, 47, 31, 127] (by decide)),(inc h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 16] (by decide)),(prev h 12 7 (by decide))⟩,(up h 93 [89, 77, 125] (by decide))⟩⟩,⟨⟨⟨(up h 21 [23, 29, 85] (by decide)),(inc h 0 1 (by decide))⟩,(up h 81 [82, 83, 113] (by decide))⟩,⟨⟨(up h 50 [49, 58, 34] (by decide)),(prev h 25 3 (by decide))⟩,(up h 108 [107, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 78] (by decide)),(cycle h [11, 12, 75, 76] (by decide))⟩,⟨(up h 75 [76, 107, 11] (by decide)),(inc h 49 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 11] (by decide)),(inc h 19 2 (by decide))⟩,(up h 98 [102, 114, 66] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 32] (by decide)),(pinD h 7 0 (by decide))⟩,(up h 88 [87, 84, 96] (by decide))⟩,⟨⟨(up h 56 [52, 40, 24] (by decide)),(inc h 31 5 (by decide))⟩,(up h 118 [114, 102, 86] (by decide))⟩⟩⟩⟩⟩
private def stLLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03402803) (leaf 0x1f23dc7a8d9)) (.fork (leaf 0xfa1ec3a85d) (leaf 0x12de544a6))) (.fork (.fork (leaf 0xfe1041f837) (leaf 0xd95ab248)) (leaf 0x1722d454899))) (.fork (.fork (.fork (leaf 0xce0dc17827) (leaf 0x1e23a4588a9)) (.fork (leaf 0x3705e0a013a2684601c) (leaf 0x188f0a2ac))) (.fork (.fork (leaf 0x1c21842e821) (leaf 0x102dfe260)) (leaf 0x1b634c49853)))) (.fork (.fork (.fork (.fork (leaf 0x1320840c809) (leaf 0x10a20c02803)) (.fork (leaf 0x13a2644a815) (leaf 0x1478de))) (.fork (.fork (leaf 0x1a21c428849) (leaf 0xeddd4254)) (leaf 0x202304588a1))) (.fork (.fork (.fork (leaf 0x16a0e41a833) (leaf 0x11e88c)) (leaf 0x1d62ec5588b)) (.fork (.fork (leaf 0xe21bc3584f) (leaf 0x11862926c)) (leaf 0x1f23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b406805) (leaf 0x4007f8fa1ec3b85f07e)) (.fork (leaf 0x15226444887) (leaf 0x13b66f280))) (.fork (.fork (leaf 0xca13422805) (leaf 0xe1dbc24e)) (leaf 0x1822f45a8ad))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41200c) (leaf 0xb6d662ca)) (leaf 0x16e2a453887)) (.fork (.fork (leaf 0xf21c434865) (leaf 0x10d613266)) (leaf 0x1b634c6589b)))) (.fork (.fork (.fork (.fork (leaf 0xc20840f81d) (leaf 0x820f41c835)) (.fork (leaf 0x3605c0a013225044018) (leaf 0x16c6d129c))) (.fork (.fork (leaf 0xc21742a84d) (leaf 0xf7de825a)) (leaf 0x19e3346584b))) (.fork (.fork (.fork (leaf 0xf60ec1982b) (leaf 0x122814)) (leaf 0x1ea2d459835)) (.fork (.fork (leaf 0xea1942a835) (leaf 0x124e42482)) (leaf 0x2023c4778ed))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 10] (by decide)),(up h 124 [123, 122, 108] (by decide))⟩,⟨(up h 62 [61, 58, 46] (by decide)),(prev h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 63] (by decide)),(inc h 11 6 (by decide))⟩,(up h 92 [90, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [23, 27, 51] (by decide)),(cycle h [84, 88, 116, 120] (by decide))⟩,⟨(low h 78 [77, 80, 70, 94, 110, 14] (by decide)),(inc h 61 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 16, 112] (by decide)),(inc h 23 5 (by decide))⟩,(up h 105 [109, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 4, 76] (by decide)),(cycle h [1, 2, 65, 66] (by decide))⟩,⟨(up h 74 [76, 78, 10] (by decide)),(pinD h 46 1 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 104] (by decide)),(inc h 17 5 (by decide))⟩,(up h 96 [88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 90] (by decide)),(pinD h 5 1 (by decide))⟩,(up h 85 [93, 69, 117] (by decide))⟩,⟨⟨(up h 55 [56, 53, 39] (by decide)),(inc h 29 6 (by decide))⟩,(up h 116 [114, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 70] (by decide)),(low h 127 [128, 125, 123, 119, 95, 63] (by decide))⟩,⟨(up h 68 [67, 76, 84] (by decide)),(inc h 39 6 (by decide))⟩⟩,⟨⟨(up h 34 [38, 50, 2] (by decide)),(inc h 14 2 (by decide))⟩,(up h 94 [96, 90, 86] (by decide))⟩⟩,⟨⟨⟨(low h 22 [24, 18, 30, 6, 54, 86] (by decide)),(prev h 1 7 (by decide))⟩,(up h 83 [84, 91, 67] (by decide))⟩,⟨⟨(up h 52 [50, 56, 60] (by decide)),(inc h 26 5 (by decide))⟩,(up h 109 [105, 101, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 14, 48] (by decide)),(cycle h [26, 28, 30, 32] (by decide))⟩,⟨(low h 76 [74, 80, 68, 92, 108, 12] (by decide)),(inc h 53 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 38] (by decide)),(inc h 20 4 (by decide))⟩,(up h 101 [102, 103, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 61] (by decide)),(pinD h 9 0 (by decide))⟩,(up h 90 [89, 122, 26] (by decide))⟩,⟨⟨(up h 58 [50, 42, 26] (by decide)),(prev h 33 3 (by decide))⟩,(up h 120 [119, 118, 128] (by decide))⟩⟩⟩⟩⟩
private def stLLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10601c02803) (leaf 0x1f23dc5b877)) (.fork (leaf 0x1f61fc3d83b) (leaf 0x12be5049e))) (.fork (.fork (leaf 0xfa0f41a81d) (leaf 0x124818)) (leaf 0x1f22e45b8b5))) (.fork (.fork (.fork (leaf 0xca0b412805) (leaf 0x1722dc4c897)) (.fork (leaf 0x1ba2744d895) (leaf 0x1816fb2a8))) (.fork (.fork (leaf 0xc217c2e821) (leaf 0xff5f725e)) (leaf 0x1e234466891)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40e815) (leaf 0x2702e03c04005006)) (.fork (leaf 0x1a626c49883) (leaf 0x14ce9228a))) (.fork (.fork (leaf 0xde17c2780f) (leaf 0xeadce252)) (leaf 0x2023045f8a1))) (.fork (.fork (.fork (leaf 0x1660dc1a833) (leaf 0xbe57523a)) (leaf 0x2e0580a914c29044028)) (.fork (.fork (leaf 0xfa1c43682d) (leaf 0x11562326a)) (leaf 0x1ca38c628a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c05803) (leaf 0x1fe3ec7b8bf)) (.fork (leaf 0x18a25442805) (leaf 0x136e6627e))) (.fork (.fork (leaf 0xca13424845) (leaf 0xdfdb824c)) (leaf 0x1822f45d8b5))) (.fork (.fork (.fork (leaf 0x15a0b41580d) (leaf 0x11a884)) (leaf 0x15a2a452885)) (.fork (.fork (leaf 0xde19c31827) (leaf 0x10ae0e41a)) (leaf 0x1f23644c859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d014) (leaf 0x7a0d416825)) (.fork (leaf 0x1422644b889) (leaf 0x1656c3298))) (.fork (.fork (leaf 0xc216424819) (leaf 0xf55e33c4)) (leaf 0x1d2364688c9))) (.fork (.fork (.fork (leaf 0x1721041c835) (leaf 0x121812)) (leaf 0x1e22c454891)) (.fork (.fork (leaf 0xfa1e43a865) (leaf 0x121e3c272)) (leaf 0x1fe3c4778af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 65] (by decide)),(up h 123 [124, 91, 59] (by decide))⟩,⟨(up h 61 [63, 29, 125] (by decide)),(prev h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 14, 62] (by decide)),(pinD h 11 0 (by decide))⟩,(up h 92 [91, 90, 124] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 50] (by decide)),(cycle h [75, 76, 91, 92] (by decide))⟩,⟨(up h 78 [77, 74, 110] (by decide)),(inc h 59 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 16] (by decide)),(inc h 22 5 (by decide))⟩,(up h 104 [102, 120, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 26, 42] (by decide)),(row h 6 0 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 73 [77, 65, 105] (by decide)),(inc h 44 6 (by decide))⟩⟩,⟨⟨(up h 39 [47, 55, 7] (by decide)),(inc h 16 6 (by decide))⟩,(up h 96 [95, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 89] (by decide)),(inc h 4 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 68, 20] (by decide))⟩,⟨⟨(up h 54 [56, 62, 22] (by decide)),(inc h 28 7 (by decide))⟩,(up h 114 [113, 98, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 1, 21] (by decide)),(up h 127 [125, 123, 95] (by decide))⟩,⟨(up h 66 [74, 98, 2] (by decide)),(inc h 38 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 50] (by decide)),(inc h 13 5 (by decide))⟩,(up h 94 [93, 96, 90] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 6, 86] (by decide)),(pinD h 1 1 (by decide))⟩,(up h 82 [84, 86, 66] (by decide))⟩,⟨⟨(up h 51 [49, 55, 19] (by decide)),(prev h 25 7 (by decide))⟩,(up h 108 [124, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 30, 46, 78] (by decide)),(cycle h [18, 22, 26, 30] (by decide))⟩,⟨(up h 76 [75, 80, 68] (by decide)),(inc h 51 6 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 12] (by decide)),(prev h 19 6 (by decide))⟩,(up h 100 [104, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 92] (by decide)),(pinD h 8 0 (by decide))⟩,(up h 88 [84, 72, 120] (by decide))⟩,⟨⟨(up h 58 [60, 62, 50] (by decide)),(inc h 32 4 (by decide))⟩,(up h 119 [120, 127, 87] (by decide))⟩⟩⟩⟩⟩
private def stLLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402802002802) (leaf 0x2023e474879)) (.fork (leaf 0xfe1ec3b85f) (leaf 0x130e5a27a))) (.fork (.fork (leaf 0xfe0fc1d81f) (leaf 0xdb5af35c)) (leaf 0x17e2f45d8ab))) (.fork (.fork (.fork (leaf 0x760b415823) (leaf 0x1a2334648c5)) (.fork (leaf 0x1422744c891) (leaf 0x2b5))) (.fork (.fork (leaf 0x2003085e0b816028020) (leaf 0x105e04262)) (leaf 0x3d06e0d81aa3104a054)))) (.fork (.fork (.fork (.fork (leaf 0xb60ec0e81b) (leaf 0x13e23c0f80f)) (.fork (leaf 0x16e2644b893) (leaf 0x1576a7290))) (.fork (.fork (leaf 0xba15429815) (leaf 0xf0dda256)) (leaf 0x400608be1782e0580a0))) (.fork (.fork (.fork (leaf 0x16a1d41a825) (leaf 0xc4581300)) (leaf 0x17a2b45282d)) (.fork (.fork (leaf 0xfe1c43782f) (leaf 0x11be3026e)) (leaf 0x1da3ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa20440780d) (leaf 0x2023e4788c1)) (.fork (leaf 0x15226444809) (leaf 0x141e7c284))) (.fork (.fork (leaf 0xce12423807) (leaf 0xe55c3250)) (leaf 0x1822fc5d83f))) (.fork (.fork (.fork (leaf 0x5e0ac1380f) (leaf 0xb956b2d4)) (leaf 0x1622a4538a5)) (.fork (.fork (leaf 0x2d03a03c0690cc19024028) (leaf 0x10fe18268)) (leaf 0x1ba3344e85d)))) (.fork (.fork (.fork (.fork (leaf 0xc210410811) (leaf 0xe21a428849)) (.fork (leaf 0x17627c4e89b) (leaf 0x1736df2a0))) (.fork (.fork (leaf 0x1ba1f42e84d) (leaf 0xfa5ed25c)) (leaf 0x3b06e0d019a3104604c))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1902a) (leaf 0xd259d338)) (leaf 0x16e2cc53897)) (.fork (.fork (leaf 0x2ec3d83f0770e41982b036) (leaf 0x13b846)) (leaf 0x2023c4688b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 10, 18, 34, 66] (by decide)),(up h 124 [128, 116, 60] (by decide))⟩,⟨(up h 63 [61, 59, 47] (by decide)),(inc h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [29, 15, 63] (by decide)),(prev h 12 3 (by decide))⟩,(up h 93 [94, 95, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 29] (by decide)),(cycle h [98, 100, 102, 104] (by decide))⟩,⟨(up h 80 [78, 76, 72] (by decide)),(start h 2 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 16] (by decide)),(inc h 24 4 (by decide))⟩,(low h 106 [108, 110, 98, 122, 74, 42] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 45] (by decide)),(cycle h [7, 15, 71, 79] (by decide))⟩,⟨(up h 75 [76, 73, 91] (by decide)),(inc h 47 6 (by decide))⟩⟩,⟨⟨(up h 42 [41, 46, 10] (by decide)),(inc h 18 4 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 26 [18, 58, 90] (by decide)),(prev h 5 6 (by decide))⟩,(up h 86 [82, 94, 22] (by decide))⟩,⟨⟨(up h 55 [56, 63, 23] (by decide)),(inc h 30 6 (by decide))⟩,(up h 117 [118, 113, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 40] (by decide)),(up h 128 [124, 120, 96] (by decide))⟩,⟨(up h 68 [76, 84, 4] (by decide)),(inc h 41 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 3] (by decide)),(inc h 15 2 (by decide))⟩,(up h 95 [96, 93, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 19, 7] (by decide)),(prev h 2 5 (by decide))⟩,(up h 84 [83, 82, 88] (by decide))⟩,⟨⟨(low h 52 [51, 50, 60, 36, 20, 116] (by decide)),(inc h 27 3 (by decide))⟩,(up h 110 [102, 78, 46] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [8, 32, 48] (by decide)),(cycle h [36, 40, 52, 56] (by decide))⟩,⟨(up h 77 [78, 79, 93] (by decide)),(inc h 55 6 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 110] (by decide)),(inc h 21 2 (by decide))⟩,(low h 102 [104, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 61, 93] (by decide)),(prev h 9 6 (by decide))⟩,(up h 91 [89, 83, 75] (by decide))⟩,⟨⟨(low h 59 [57, 63, 51, 43, 27, 123] (by decide)),(pinD h 34 0 (by decide))⟩,(up h 120 [128, 104, 88] (by decide))⟩⟩⟩⟩⟩
private def stLLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x62) (leaf 0x1fe3e47b8b7)) (.fork (leaf 0xfa1ec3583b) (leaf 0x12a64d498))) (.fork (.fork (leaf 0xfa1041e82d) (leaf 0xd5da4246)) (leaf 0x3d85f0b816e2c853036))) (.fork (.fork (.fork (leaf 0x5a0a412805) (leaf 0x1b23244c889)) (.fork (leaf 0x1422744d895) (leaf 0x17def42a6))) (.fork (.fork (leaf 0x10915f) (leaf 0x12f8ae)) (leaf 0x1c2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740c815) (leaf 0xf3)) (.fork (leaf 0x1a625c4a893) (leaf 0x149e8c288))) (.fork (.fork (leaf 0x3303605c0a013425044) (leaf 0xe8dca252)) (leaf 0x1822fc5e8b1))) (.fork (.fork (.fork (leaf 0x1621c420831) (leaf 0xbd5732e4)) (leaf 0x3a05c0b015229844028)) (.fork (.fork (leaf 0xfa1c436865) (leaf 0x11462126a)) (leaf 0x1d2394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10b109) (leaf 0x2023fc778df)) (.fork (leaf 0x3f84007f0f41d83705e) (leaf 0x134e6227c))) (.fork (.fork (leaf 0x820e418821) (leaf 0xdedb624c)) (leaf 0x3e85f0bc1762a84d03a))) (.fork (.fork (.fork (leaf 0x620b415825) (leaf 0xb255d2b8)) (leaf 0x16a2a4528a3)) (.fork (.fork (leaf 0xd219c31847) (leaf 0x109e0c416)) (leaf 0x1f23646a899)))) (.fork (.fork (.fork (.fork (leaf 0x13a1740e80d) (leaf 0xc21741081d)) (.fork (leaf 0x1422644b895) (leaf 0x161ebc296))) (.fork (.fork (leaf 0xc21642b819) (leaf 0xf45e13c0)) (leaf 0x1ce32463887))) (.fork (.fork (.fork (leaf 0x820e41b819) (leaf 0xca58d240)) (leaf 0x1e22c4568a9)) (.fork (.fork (leaf 0x3c0400710dc1b028030) (leaf 0x11fe3846e)) (leaf 0x1e23bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 0 (by decide)),(up h 123 [124, 127, 91] (by decide))⟩,⟨(up h 61 [62, 53, 29] (by decide)),(prev h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 22, 62] (by decide)),(inc h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 2] (by decide)),(cycle h [68, 76, 100, 108] (by decide))⟩,⟨(up h 78 [77, 80, 74] (by decide)),(inc h 58 6 (by decide))⟩⟩,⟨⟨(bitC h 46 0 4 (by decide)),(pinD h 22 1 (by decide))⟩,(up h 104 [102, 100, 112] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 14, 26] (by decide)),(forced h 56 1 (by decide))⟩,⟨(up h 73 [74, 75, 105] (by decide)),(inc h 43 7 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 34, 46, 54, 102] (by decide)),(inc h 16 2 (by decide))⟩,(up h 96 [95, 94, 88] (by decide))⟩⟩,⟨⟨⟨(up h 24 [32, 56, 88] (by decide)),(prev h 3 6 (by decide))⟩,(low h 84 [83, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [56, 50, 62] (by decide)),(inc h 28 5 (by decide))⟩,(up h 114 [113, 116, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 5 (by decide)),(up h 127 [128, 119, 111] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 127] (by decide)),(inc h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 16] (by decide)),(inc h 13 3 (by decide))⟩,(low h 93 [94, 95, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 18] (by decide)),(prev h 0 5 (by decide))⟩,(up h 82 [81, 84, 90] (by decide))⟩,⟨⟨(up h 51 [52, 49, 35] (by decide)),(prev h 25 5 (by decide))⟩,(up h 108 [106, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [6, 46, 78] (by decide)),(cycle h [14, 16, 46, 48] (by decide))⟩,⟨(up h 76 [75, 74, 80] (by decide)),(inc h 50 6 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 12] (by decide)),(prev h 19 4 (by decide))⟩,(up h 99 [100, 115, 67] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 32, 12] (by decide)),(inc h 7 4 (by decide))⟩,(up h 88 [86, 84, 120] (by decide))⟩,⟨⟨(low h 56 [55, 54, 64, 40, 24, 120] (by decide)),(prev h 31 7 (by decide))⟩,(up h 119 [120, 117, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a05406805) (leaf 0x2023e47a8e9)) (.fork (leaf 0x3f04007d0f41d03603c) (leaf 0x12fe5827a))) (.fork (.fork (leaf 0x17e1fc2083f) (leaf 0x12581a)) (leaf 0x1f23045c899))) (.fork (.fork (.fork (leaf 0x5e0b415823) (leaf 0x1fe3dc5f8b7)) (.fork (leaf 0x13e26c4b88f) (leaf 0x18c711620))) (.fork (.fork (leaf 0x380400610bc16028020) (leaf 0x1318b2)) (leaf 0x1ea3746a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0980b) (leaf 0x11e21c07807)) (.fork (leaf 0x16a2744a885) (leaf 0x1546a128e))) (.fork (.fork (leaf 0x1a615c29813) (leaf 0x12b8a6)) (leaf 0x400608be1782c050040))) (.fork (.fork (.fork (leaf 0x16a0e41a825) (leaf 0xc357f2fc)) (leaf 0x15a2ac4682d)) (.fork (.fork (leaf 0xe21bc3384f) (leaf 0x119e2c26e)) (leaf 0x1f23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x10710d) (leaf 0x2023fc7c8c1)) (.fork (leaf 0x15222442809) (leaf 0x13ee764ea))) (.fork (.fork (leaf 0x18e13c24847) (leaf 0xe3dc024e)) (leaf 0x1822fc5d8b7))) (.fork (.fork (.fork (leaf 0x2b03603c0600b415024) (leaf 0xb7d68236)) (leaf 0x16e29c51827)) (.fork (.fork (leaf 0xf21c434829) (leaf 0x10e615266)) (leaf 0x1ba36c6689d)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081d) (leaf 0xf21dc1c837)) (.fork (leaf 0x3605009912c25044018) (leaf 0x16fed829e))) (.fork (.fork (leaf 0xc21742681d) (leaf 0xf8dea25a)) (leaf 0x1d63346588b))) (.fork (.fork (.fork (leaf 0x2e83d03e0760c81501a) (leaf 0xd159b244)) (leaf 0x16a2944a835)) (.fork (.fork (leaf 0x1ee1e43b837) (leaf 0x126645274)) (leaf 0x2023c476871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 34] (by decide)),(up h 124 [122, 128, 116] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 30, 126] (by decide)),(inc h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [32, 63, 95] (by decide)),(pinD h 12 0 (by decide))⟩,(up h 92 [96, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 17] (by decide)),(cycle h [91, 95, 123, 127] (by decide))⟩,⟨(up h 79 [77, 75, 71] (by decide)),(prev h 62 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 44, 40, 64, 16, 112] (by decide)),(pinD h 24 1 (by decide))⟩,(up h 106 [105, 110, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 5] (by decide)),(cycle h [3, 7, 67, 71] (by decide))⟩,⟨(up h 74 [78, 66, 90] (by decide)),(inc h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [43, 9, 105] (by decide)),(pinD h 18 1 (by decide))⟩,(low h 96 [95, 94, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 90] (by decide)),(prev h 5 4 (by decide))⟩,(up h 86 [85, 70, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 39] (by decide)),(inc h 30 2 (by decide))⟩,(up h 116 [124, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 5 0 3 (by decide)),(up h 128 [127, 124, 96] (by decide))⟩,⟨(up h 68 [66, 84, 4] (by decide)),(prev h 40 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 99] (by decide)),(inc h 14 6 (by decide))⟩,(up h 95 [96, 93, 91] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 54, 86] (by decide)),(inc h 2 2 (by decide))⟩,(up h 83 [81, 91, 19] (by decide))⟩,⟨⟨(up h 52 [56, 60, 20] (by decide)),(inc h 26 7 (by decide))⟩,(up h 110 [109, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 48] (by decide)),(cycle h [27, 28, 59, 60] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 108, 12] (by decide)),(inc h 54 6 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 14] (by decide)),(inc h 20 6 (by decide))⟩,(up h 101 [102, 117, 69] (by decide))⟩⟩,⟨⟨⟨(low h 29 [31, 25, 21, 13, 61, 93] (by decide)),(inc h 9 4 (by decide))⟩,(up h 90 [82, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 27, 123] (by decide)),(inc h 33 6 (by decide))⟩,(up h 120 [118, 128, 56] (by decide))⟩⟩⟩⟩⟩
private def stLLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10604c02803) (leaf 0x1141f7)) (.fork (leaf 0x10817b) (leaf 0x12ce524a2))) (.fork (.fork (leaf 0x820fc1d82f) (leaf 0xd85a9248)) (leaf 0x1722dc54899))) (.fork (.fork (.fork (leaf 0x14e0dc14827) (leaf 0x1822f45089d)) (.fork (leaf 0x1ba2f44e895) (leaf 0x184f022aa))) (.fork (.fork (leaf 0x1c21842f821) (leaf 0x1308b0)) (leaf 0x1b635469853)))) (.fork (.fork (.fork (.fork (leaf 0x6e05c09807) (leaf 0x3906a0cc19021022)) (.fork (leaf 0x16a2744a893) (leaf 0x14fe9828c))) (.fork (.fork (leaf 0xe214426849) (leaf 0xec5d1254)) (leaf 0x1822f458841))) (.fork (.fork (.fork (leaf 0x6a0cc11813) (leaf 0xc057923a)) (leaf 0x1762b45582b)) (.fork (.fork (leaf 0xfa1b43284d) (leaf 0x11662526c)) (leaf 0x1e23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a04406805) (leaf 0x3fc7d0f61dc3785f07e)) (.fork (leaf 0x12e23c44887) (leaf 0x140850))) (.fork (.fork (leaf 0xaa12422805) (leaf 0xe0dba24c)) (leaf 0x17a2ec5a8ad))) (.fork (.fork (.fork (leaf 0x15a0f41882d) (leaf 0xb4d622c2)) (leaf 0x1ca2a452885)) (.fork (.fork (leaf 0xf21c434867) (leaf 0x10c611266)) (leaf 0x1be36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x7e0840f80f) (leaf 0x15a2ac1682b)) (.fork (leaf 0x1722844c895) (leaf 0x168eca29a))) (.fork (.fork (leaf 0xf617c2d853) (leaf 0x12d8aa)) (leaf 0x3a06c0c918c31044048))) (.fork (.fork (.fork (leaf 0xf60fc1d833) (leaf 0xcdd94242)) (leaf 0x1762d4598a3)) (.fork (.fork (leaf 0xfa1d432855) (leaf 0x13a844)) (leaf 0x1fe3bc7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 65] (by decide)),(bitC h 58 1 3 (by decide))⟩,⟨(bitC h 60 0 3 (by decide)),(prev h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 23] (by decide)),(inc h 11 4 (by decide))⟩,(up h 92 [91, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 83] (by decide)),(cycle h [78, 80, 94, 96] (by decide))⟩,⟨(up h 78 [74, 94, 110] (by decide)),(inc h 60 6 (by decide))⟩⟩,⟨⟨(up h 48 [47, 16, 112] (by decide)),(pinD h 23 1 (by decide))⟩,(up h 105 [106, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 3, 27] (by decide)),(row h 48 0 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 74 [73, 78, 90] (by decide)),(inc h 45 5 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 56] (by decide)),(inc h 17 2 (by decide))⟩,(up h 96 [94, 88, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 17, 9] (by decide)),(inc h 4 5 (by decide))⟩,(up h 85 [86, 93, 21] (by decide))⟩,⟨⟨(up h 54 [50, 62, 38] (by decide)),(inc h 29 2 (by decide))⟩,(up h 116 [115, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 2, 22] (by decide)),(low h 127 [125, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 67 [68, 71, 75] (by decide)),(pinD h 39 0 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 2] (by decide)),(inc h 13 7 (by decide))⟩,(up h 94 [93, 90, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 30, 86] (by decide)),(prev h 1 3 (by decide))⟩,(up h 82 [84, 66, 114] (by decide))⟩,⟨⟨(up h 52 [51, 56, 60] (by decide)),(inc h 26 3 (by decide))⟩,(up h 109 [111, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 31] (by decide)),(cycle h [21, 22, 85, 86] (by decide))⟩,⟨(up h 76 [74, 80, 92] (by decide)),(inc h 52 6 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 61] (by decide)),(pinD h 20 1 (by decide))⟩,(low h 100 [99, 98, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 25, 61] (by decide)),(inc h 8 4 (by decide))⟩,(up h 89 [90, 93, 81] (by decide))⟩,⟨⟨(up h 58 [62, 50, 42] (by decide)),(pinD h 33 0 (by decide))⟩,(up h 119 [115, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stLLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e03c04807) (leaf 0x4007c8f61d03605c078)) (.fork (leaf 0xfe1ec2f83f) (leaf 0x13e84c))) (.fork (.fork (leaf 0x10413f) (leaf 0xdc5b1360)) (leaf 0x17a2ec4d83b))) (.fork (.fork (.fork (leaf 0xd60ec1682b) (leaf 0x2023fc788ef)) (.fork (leaf 0x1c23045089d) (leaf 0x2bd))) (.fork (.fork (leaf 0x1c61ac31823) (leaf 0x107607262)) (leaf 0x1ee35c698c7)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0d813) (leaf 0x1a624c29813)) (.fork (leaf 0x16e2644b887) (leaf 0x15aeae55a))) (.fork (.fork (leaf 0xbe15c29847) (leaf 0xf1ddc256)) (leaf 0x19a32462845))) (.fork (.fork (.fork (leaf 0xee0e41b817) (leaf 0xc6d8630a)) (leaf 0x3b05e0b015a2a85208c)) (.fork (.fork (leaf 0x10716f) (leaf 0x11d633270)) (leaf 0x3e8770ec1d63285506a))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605409803) (leaf 0x5b036)) (.fork (leaf 0x15a27446885) (leaf 0x1438d6))) (.fork (.fork (leaf 0x320340580a012422008) (leaf 0xe6dc6250)) (leaf 0x1fe3045f89f))) (.fork (.fork (.fork (leaf 0xde0fc1780f) (leaf 0x11c888)) (leaf 0x1d22c4548a7)) (.fork (.fork (leaf 0xf61bc35863) (leaf 0x111e1c268)) (leaf 0x1fe37c6d8cf)))) (.fork (.fork (.fork (.fork (leaf 0xc609c11803) (leaf 0x1b634c2d853)) (.fork (leaf 0x13a26c4981b) (leaf 0x176ee62a2))) (.fork (.fork (leaf 0xc217c2b84f) (leaf 0xfb5ef3dc)) (leaf 0x370680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7a0ec1a81d) (leaf 0x123896)) (leaf 0x17e2dc53897)) (.fork (.fork (leaf 0x1f21e43a839) (leaf 0x128649490)) (leaf 0x1f23d4728d5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 35] (by decide)),(low h 124 [123, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 63 [61, 47, 31] (by decide)),(pinD h 37 0 (by decide))⟩⟩,⟨⟨(bitC h 30 0 1 (by decide)),(prev h 12 5 (by decide))⟩,(up h 93 [94, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 53] (by decide)),(cycle h [119, 120, 127, 128] (by decide))⟩,⟨(up h 80 [78, 96, 112] (by decide)),(start h 6 (by decide))⟩⟩,⟨⟨(up h 49 [53, 17, 113] (by decide)),(inc h 24 7 (by decide))⟩,(up h 107 [105, 99, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [9, 29, 77] (by decide)),(cycle h [9, 41, 73, 105] (by decide))⟩,⟨(up h 75 [76, 67, 91] (by decide)),(prev h 48 6 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 35] (by decide)),(inc h 18 6 (by decide))⟩,(up h 98 [100, 102, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 59] (by decide)),(prev h 6 4 (by decide))⟩,(low h 86 [85, 88, 82, 94, 70, 118] (by decide))⟩,⟨⟨(bitC h 54 0 3 (by decide)),(inc h 31 2 (by decide))⟩,(low h 117 [118, 119, 125, 101, 85, 53] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 1, 41] (by decide)),(filled h 26 (by decide))⟩,⟨(up h 70 [66, 78, 86] (by decide)),(pinD h 42 1 (by decide))⟩⟩,⟨⟨(low h 36 [34, 40, 44, 52, 4, 100] (by decide)),(inc h 15 5 (by decide))⟩,(up h 95 [96, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [31, 7, 55] (by decide)),(pinD h 3 1 (by decide))⟩,(up h 84 [83, 88, 116] (by decide))⟩,⟨⟨(up h 53 [55, 49, 61] (by decide)),(inc h 27 7 (by decide))⟩,(up h 111 [109, 103, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 1, 49] (by decide)),(cycle h [41, 45, 105, 109] (by decide))⟩,⟨(up h 77 [78, 73, 13] (by decide)),(inc h 56 6 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 39] (by decide)),(prev h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 110, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 14] (by decide)),(pinD h 10 1 (by decide))⟩,(up h 91 [95, 83, 75] (by decide))⟩,⟨⟨(up h 60 [58, 28, 124] (by decide)),(prev h 34 3 (by decide))⟩,(up h 122 [124, 114, 106] (by decide))⟩⟩⟩⟩⟩
private def stLRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x52) (leaf 0x1fe3e47b8e7)) (.fork (leaf 0xfe1f43d83b) (leaf 0x129e4c496))) (.fork (.fork (leaf 0x820f41a82d) (leaf 0xd55a3246)) (leaf 0x3d85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a09411805) (leaf 0x19a31446885)) (.fork (leaf 0x17626c4981b) (leaf 0x153876))) (.fork (.fork (leaf 0x1be1fc3085f) (leaf 0xfcdf23e2)) (leaf 0x1de33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a813) (leaf 0x6604c)) (.fork (leaf 0x1622844888f) (leaf 0x148e8a288))) (.fork (.fork (leaf 0x3303605c0a01342200c) (leaf 0x129822)) (leaf 0x1fe2fc5b89f))) (.fork (.fork (.fork (leaf 0xe210418829) (leaf 0xbc5712e0)) (leaf 0x1d22c454829)) (.fork (.fork (leaf 0xfa1b43582d) (leaf 0x113e2026a)) (leaf 0x1ce39471863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004004806) (leaf 0x110a1f)) (.fork (leaf 0x3f84007f0f41d82f03e) (leaf 0x13466127c))) (.fork (.fork (leaf 0x1821041f831) (leaf 0x12689c)) (leaf 0x3e85f0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x2542a83503a05c0ac1100a) (leaf 0xb155b2b4)) (leaf 0x1c629c51883)) (.fork (.fork (leaf 0xde1a433863) (leaf 0x10960b414)) (leaf 0x1f23846c8d5)))) (.fork (.fork (.fork (.fork (leaf 0x420740a80d) (leaf 0x14226410819)) (.fork (leaf 0x110197) (leaf 0x14b866))) (.fork (.fork (leaf 0xc21642b849) (leaf 0xf3de03be)) (leaf 0x1ce33c648c7))) (.fork (.fork (.fork (leaf 0x720dc1a819) (leaf 0xc958b240)) (leaf 0x1822c4568a9)) (.fork (.fork (leaf 0x3c0400710d81a028030) (leaf 0x11f63746c)) (leaf 0x1e23bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 0 (by decide)),(up h 123 [124, 127, 115] (by decide))⟩,⟨(up h 61 [62, 63, 29] (by decide)),(prev h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 22] (by decide)),(inc h 10 5 (by decide))⟩,(low h 91 [92, 89, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 26, 2] (by decide)),(cycle h [66, 70, 98, 102] (by decide))⟩,⟨(up h 77 [73, 93, 13] (by decide)),(pinD h 58 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 111] (by decide)),(prev h 21 7 (by decide))⟩,(up h 103 [101, 119, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 14, 26] (by decide)),(filled h 37 (by decide))⟩,⟨(up h 72 [71, 80, 88] (by decide)),(inc h 43 5 (by decide))⟩⟩,⟨⟨(low h 38 [40, 34, 46, 54, 6, 102] (by decide)),(pinD h 16 0 (by decide))⟩,(up h 95 [91, 79, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 32, 56] (by decide)),(prev h 3 4 (by decide))⟩,(up h 84 [88, 116, 20] (by decide))⟩,⟨⟨(up h 54 [53, 62, 22] (by decide)),(inc h 28 4 (by decide))⟩,(up h 113 [114, 115, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 4 [3, 8, 12, 20, 36, 68] (by decide)),(conC h 7 (by decide))⟩,⟨(low h 63 [64, 61, 59, 47, 31, 127] (by decide)),(inc h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [31, 24, 96] (by decide)),(pinD h 13 1 (by decide))⟩,(low h 93 [95, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(low h 21 [23, 17, 29, 5, 53, 85] (by decide)),(prev h 0 3 (by decide))⟩,(up h 81 [83, 65, 113] (by decide))⟩,⟨⟨(up h 51 [52, 49, 55] (by decide)),(prev h 25 4 (by decide))⟩,(up h 108 [106, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 10, 6] (by decide)),(cycle h [12, 16, 76, 80] (by decide))⟩,⟨(bitC h 10 1 1 (by decide)),(pinD h 50 0 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 36] (by decide)),(prev h 19 3 (by decide))⟩,(up h 99 [100, 103, 115] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 12] (by decide)),(inc h 7 2 (by decide))⟩,(up h 88 [86, 84, 96] (by decide))⟩,⟨⟨(low h 56 [54, 52, 64, 40, 24, 120] (by decide)),(prev h 31 6 (by decide))⟩,(up h 119 [120, 117, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8a03402803) (leaf 0x2023e47b8d9)) (.fork (leaf 0x3f04007d0f41b02e03c) (leaf 0x13d8ca))) (.fork (.fork (leaf 0xfe1041f82f) (leaf 0xd9dac248)) (leaf 0x1822e454899))) (.fork (.fork (.fork (leaf 0x14e19c1b827) (leaf 0x17e2ec5b8b3)) (.fork (leaf 0x3705009d1342504601c) (leaf 0x1578fe))) (.fork (.fork (leaf 0x1c218428821) (leaf 0x103e00260)) (leaf 0x1ea3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1320e40c809) (leaf 0x11221404805)) (.fork (leaf 0x1aa2644a885) (leaf 0x153ea028e))) (.fork (.fork (leaf 0x1a21c430851) (leaf 0xeedd63aa)) (leaf 0x400608bc1702c050040))) (.fork (.fork (.fork (leaf 0x720d412815) (leaf 0xc257d23c)) (leaf 0x1d62ec5582b)) (.fork (.fork (leaf 0x1de1c43786b) (leaf 0x13783e)) (leaf 0x1f23c4748a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11a0b40e80d) (leaf 0x2023fc7c8f1)) (.fork (leaf 0x19226444885) (leaf 0x13be704de))) (.fork (.fork (leaf 0xae13c24847) (leaf 0xe2dbe24e)) (leaf 0x1822f45689d))) (.fork (.fork (.fork (leaf 0x2b03603c0600b41500c) (leaf 0x11b886)) (leaf 0x16e2a453827)) (.fork (.fork (leaf 0xf21a432849) (leaf 0x10de14266)) (leaf 0x3e86f0dc1b63284d05a)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e819) (leaf 0xfa1d41e835)) (.fork (leaf 0x3605c09912c25044018) (leaf 0x14f86e))) (.fork (.fork (leaf 0xc21742a81d) (leaf 0xf85e925a)) (leaf 0x1b63346588b))) (.fork (.fork (.fork (leaf 0xf60ec1981b) (leaf 0xd0599244)) (leaf 0x17a2d44a835)) (.fork (.fork (leaf 0xfe1e43b857) (leaf 0x125643484)) (leaf 0x1e23bc58871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 34] (by decide)),(up h 124 [123, 128, 108] (by decide))⟩,⟨(low h 62 [61, 64, 54, 46, 30, 126] (by decide)),(pinD h 36 1 (by decide))⟩⟩,⟨⟨(up h 31 [32, 23, 63] (by decide)),(inc h 11 7 (by decide))⟩,(up h 92 [96, 84, 76] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 51, 83] (by decide)),(cycle h [89, 91, 93, 95] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 110, 14] (by decide)),(pinD h 62 1 (by decide))⟩⟩,⟨⟨(up h 48 [40, 16, 112] (by decide)),(inc h 23 7 (by decide))⟩,(up h 106 [105, 108, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [4, 28, 76] (by decide)),(cycle h [2, 4, 66, 68] (by decide))⟩,⟨(up h 74 [76, 66, 106] (by decide)),(inc h 46 6 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 104] (by decide)),(prev h 17 7 (by decide))⟩,(low h 96 [94, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 10] (by decide)),(inc h 5 2 (by decide))⟩,(up h 85 [93, 117, 21] (by decide))⟩,⟨⟨(up h 55 [56, 53, 119] (by decide)),(pinD h 30 0 (by decide))⟩,(up h 116 [120, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 70] (by decide)),(up h 128 [127, 124, 120] (by decide))⟩,⟨(up h 68 [66, 76, 100] (by decide)),(prev h 39 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 43] (by decide)),(inc h 14 4 (by decide))⟩,(up h 94 [96, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 30, 6, 54, 86] (by decide)),(pinD h 2 1 (by decide))⟩,(up h 83 [84, 91, 19] (by decide))⟩,⟨⟨(up h 52 [50, 60, 36] (by decide)),(inc h 26 6 (by decide))⟩,(low h 109 [110, 111, 101, 125, 77, 45] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 12, 48] (by decide)),(cycle h [26, 30, 58, 62] (by decide))⟩,⟨(low h 76 [75, 74, 68, 92, 108, 12] (by decide)),(pinD h 54 0 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 14] (by decide)),(inc h 20 5 (by decide))⟩,(up h 101 [102, 109, 69] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 13, 61] (by decide)),(inc h 9 2 (by decide))⟩,(up h 90 [94, 74, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 43] (by decide)),(prev h 33 4 (by decide))⟩,(up h 120 [119, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10602c02803) (leaf 0x1fe3dc5b877)) (.fork (leaf 0x10317b) (leaf 0x12c6514a0))) (.fork (.fork (leaf 0x17a1f41e82d) (leaf 0xd7da8248)) (leaf 0x1822e45b899))) (.fork (.fork (.fork (leaf 0xca0d412805) (leaf 0x1f23645c899)) (.fork (leaf 0x17a2844e88d) (leaf 0x15587a))) (.fork (.fork (leaf 0xc217c2c821) (leaf 0x1005f925e)) (leaf 0x1c234464851)))) (.fork (.fork (.fork (.fork (leaf 0x6e0640b813) (leaf 0x3905a0ac15021012)) (.fork (leaf 0x13a2644a893) (leaf 0x14685c))) (.fork (.fork (leaf 0xe21842884f) (leaf 0x12a824)) (leaf 0x1822f4588a1))) (.fork (.fork (.fork (leaf 0x760d419813) (leaf 0xbf57723a)) (leaf 0x1762b45588b)) (.fork (.fork (leaf 0xe21b42682d) (leaf 0x13683c)) (leaf 0x1ee3a4738e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a03405805) (leaf 0x1fe3dc6f8bf)) (.fork (leaf 0x3105208c11021441004) (leaf 0x137e6827e))) (.fork (.fork (leaf 0x18a13424845) (leaf 0xe05b924c)) (leaf 0x1822f45d89d))) (.fork (.fork (.fork (leaf 0xda0c416825) (leaf 0xb4561234)) (leaf 0x16a2a452885)) (.fork (.fork (leaf 0xce18c23827) (leaf 0x1338b6)) (leaf 0x1f63746d8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1701e02003a0680a00c) (leaf 0xe21a418829)) (.fork (leaf 0x1b22644b889) (leaf 0x14d86a))) (.fork (.fork (leaf 0xf21842c819) (leaf 0xf5de43c6)) (leaf 0x3a06c0d019231044048))) (.fork (.fork (.fork (leaf 0xf20e41a829) (leaf 0xccd92242)) (leaf 0x16e2d4598a3)) (.fork (.fork (leaf 0xf21d432835) (leaf 0x122e3e272)) (leaf 0x1fe3bc758cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 65] (by decide)),(up h 123 [127, 91, 59] (by decide))⟩,⟨(bitC h 60 0 1 (by decide)),(prev h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 62, 94] (by decide)),(inc h 11 3 (by decide))⟩,(up h 92 [91, 96, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [26, 2, 50] (by decide)),(cycle h [76, 92, 108, 124] (by decide))⟩,⟨(up h 78 [80, 70, 94] (by decide)),(pinD h 60 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 44, 16] (by decide)),(inc h 22 7 (by decide))⟩,(up h 104 [100, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 9, 27] (by decide)),(row h 40 0 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 74 [73, 76, 78] (by decide)),(pinD h 45 0 (by decide))⟩⟩,⟨⟨(up h 40 [39, 48, 56] (by decide)),(pinD h 17 0 (by decide))⟩,(up h 96 [94, 88, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 9] (by decide)),(inc h 4 3 (by decide))⟩,(up h 85 [86, 93, 69] (by decide))⟩,⟨⟨(up h 54 [56, 38, 22] (by decide)),(pinD h 29 0 (by decide))⟩,(up h 115 [116, 113, 123] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 2, 22] (by decide)),(up h 127 [123, 111, 95] (by decide))⟩,⟨(low h 66 [65, 68, 70, 82, 98, 2] (by decide)),(inc h 38 6 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 98] (by decide)),(inc h 13 6 (by decide))⟩,(up h 94 [93, 96, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 54] (by decide)),(inc h 1 2 (by decide))⟩,(up h 82 [84, 90, 66] (by decide))⟩,⟨⟨(up h 51 [49, 35, 19] (by decide)),(pinD h 26 1 (by decide))⟩,(up h 109 [110, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 46] (by decide)),(cycle h [20, 24, 52, 56] (by decide))⟩,⟨(up h 76 [75, 68, 108] (by decide)),(pinD h 52 0 (by decide))⟩⟩,⟨⟨(up h 44 [48, 60, 12] (by decide)),(prev h 19 7 (by decide))⟩,(low h 100 [98, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 60] (by decide)),(inc h 8 2 (by decide))⟩,(up h 89 [90, 91, 81] (by decide))⟩,⟨⟨(up h 58 [60, 50, 26] (by decide)),(inc h 32 6 (by decide))⟩,(up h 119 [117, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stLRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2101201401802002802) (leaf 0x1f23a46c879)) (.fork (leaf 0xfe1ec3783f) (leaf 0x13165b27a))) (.fork (.fork (leaf 0x27c2f83f03f0740d81701e) (leaf 0xdbdb035e)) (leaf 0x17a2ec598ab))) (.fork (.fork (.fork (leaf 0x1560b415823) (leaf 0x2023e4708d9)) (.fork (leaf 0x1c22844e899) (leaf 0x2b9))) (.fork (.fork (leaf 0x1c61ac33863) (leaf 0x106605408)) (leaf 0x1ee37c6b8d3)))) (.fork (.fork (.fork (.fork (leaf 0x13616c0e81b) (leaf 0x19e23c2780f)) (.fork (leaf 0x16e27c4c897) (leaf 0x157ea8290))) (.fork (.fork (leaf 0xbe1642b853) (leaf 0xf15db256)) (leaf 0x1ca334648c5))) (.fork (.fork (.fork (leaf 0x2d03a03c06a0c812014) (leaf 0xc5d84306)) (leaf 0x17a2b44682d)) (.fork (.fork (leaf 0x1de1c43784f) (leaf 0x138840)) (leaf 0x1f63ac718ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa204407809) (leaf 0x42004)) (.fork (leaf 0x19a2744688b) (leaf 0x142e7e284))) (.fork (.fork (leaf 0x18e12423807) (leaf 0xe5dc4386)) (leaf 0x1822fc5b83f))) (.fork (.fork (.fork (leaf 0xde0bc1580f) (leaf 0xba56d2d8)) (leaf 0x1d22a4538a5)) (.fork (.fork (leaf 0xf61b435863) (leaf 0x110e1a268)) (leaf 0x1fe3846f8d7)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac12823) (leaf 0x1aa34c2a853)) (.fork (leaf 0x13a26c4988b) (leaf 0x173ee05be))) (.fork (.fork (leaf 0xfe1842f85b) (leaf 0xfadee3da)) (leaf 0x3b06e0d019a3284604c))) (.fork (.fork (.fork (leaf 0xfa1041e83b) (leaf 0xd2d9e33a)) (leaf 0x16e2cc53837)) (.fork (.fork (leaf 0x1f21e43a869) (leaf 0x127e48276)) (leaf 0x2023c458871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 10, 18, 66] (by decide)),(up h 124 [116, 108, 60] (by decide))⟩,⟨(up h 63 [61, 55, 31] (by decide)),(inc h 36 7 (by decide))⟩⟩,⟨⟨(low h 31 [29, 27, 23, 15, 63, 95] (by decide)),(prev h 12 4 (by decide))⟩,(up h 93 [94, 89, 85] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 85] (by decide)),(cycle h [108, 112, 124, 128] (by decide))⟩,⟨(up h 80 [78, 76, 112] (by decide)),(start h 4 (by decide))⟩⟩,⟨⟨(up h 49 [51, 53, 113] (by decide)),(prev h 24 5 (by decide))⟩,(up h 107 [105, 111, 123] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 45, 77] (by decide)),(cycle h [7, 39, 71, 103] (by decide))⟩,⟨(up h 75 [76, 79, 91] (by decide)),(inc h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 47] (by decide)),(inc h 18 5 (by decide))⟩,(up h 98 [100, 102, 114] (by decide))⟩⟩,⟨⟨⟨(low h 26 [25, 30, 18, 10, 58, 90] (by decide)),(prev h 6 2 (by decide))⟩,(up h 86 [94, 70, 22] (by decide))⟩,⟨⟨(up h 55 [56, 39, 119] (by decide)),(pinD h 31 0 (by decide))⟩,(up h 117 [113, 125, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 40] (by decide)),(filled h 1 (by decide))⟩,⟨(up h 70 [69, 78, 102] (by decide)),(inc h 41 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 3, 99] (by decide)),(prev h 15 3 (by decide))⟩,(up h 95 [96, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 7, 55] (by decide)),(prev h 2 7 (by decide))⟩,(up h 84 [83, 82, 116] (by decide))⟩,⟨⟨(up h 53 [54, 49, 61] (by decide)),(inc h 27 5 (by decide))⟩,(up h 111 [112, 107, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [18, 21, 49] (by decide)),(cycle h [41, 42, 105, 106] (by decide))⟩,⟨(up h 77 [78, 73, 69] (by decide)),(prev h 55 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 63] (by decide)),(prev h 21 3 (by decide))⟩,(low h 102 [101, 104, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 32, 62] (by decide)),(prev h 9 7 (by decide))⟩,(up h 91 [89, 83, 27] (by decide))⟩,⟨⟨(up h 60 [58, 52, 124] (by decide)),(inc h 34 2 (by decide))⟩,(up h 120 [128, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2601c02803) (leaf 0x1f23dc738b7)) (.fork (leaf 0x1f61f43d83b) (leaf 0x13c8c8))) (.fork (.fork (leaf 0x7a0d41681d) (leaf 0xd65a5246)) (leaf 0x1722dc5a8a9))) (.fork (.fork (.fork (leaf 0xca0d416825) (leaf 0x1ba3344e88d)) (.fork (leaf 0x13a26c4a88d) (leaf 0x154878))) (.fork (.fork (leaf 0xc217c2e859) (leaf 0xfe5f525e)) (leaf 0x1a233464891)))) (.fork (.fork (.fork (.fork (leaf 0x6a0740a805) (leaf 0x7e07c)) (.fork (leaf 0x1a626c4b893) (leaf 0x1458da))) (.fork (.fork (leaf 0xbe13c2380f) (leaf 0xe9dcc252)) (leaf 0x2023045f8bd))) (.fork (.fork (.fork (leaf 0x6e0d419823) (leaf 0x11d80a)) (leaf 0x3a0580a914c29044028)) (.fork (.fork (leaf 0xe21b43282d) (leaf 0x114e2226a)) (leaf 0x1ea394718c5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5603c0680b) (leaf 0x2023fc6f87f)) (.fork (leaf 0x14621441803) (leaf 0x13f84e))) (.fork (.fork (leaf 0x1821041c821) (leaf 0xdf5b724c)) (leaf 0x3e85f0bc1762c85503a))) (.fork (.fork (.fork (leaf 0xda0c41682b) (leaf 0xb355f2bc)) (leaf 0x16a29451885)) (.fork (.fork (leaf 0xee1bc33863) (leaf 0x10a60d418)) (leaf 0x1f236464899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c03a0680a00c) (leaf 0x1c628c31823)) (.fork (leaf 0x1b22644b895) (leaf 0x14c868))) (.fork (.fork (leaf 0xf21842c855) (leaf 0xf4de23c2)) (leaf 0x19231c43847))) (.fork (.fork (.fork (leaf 0x820e41a819) (leaf 0xcb58f240)) (leaf 0x1e2304588a9)) (.fork (.fork (leaf 0x3c0400710dc1b034050) (leaf 0x120e3a272)) (leaf 0x1e23bc7386f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 9] (by decide)),(up h 123 [124, 115, 91] (by decide))⟩,⟨(up h 61 [62, 29, 125] (by decide)),(pinD h 35 1 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 14] (by decide)),(inc h 10 7 (by decide))⟩,(up h 92 [91, 90, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 50] (by decide)),(cycle h [70, 78, 102, 110] (by decide))⟩,⟨(up h 78 [77, 74, 70] (by decide)),(pinD h 59 0 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 44] (by decide)),(inc h 22 3 (by decide))⟩,(up h 104 [102, 100, 72] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 26] (by decide)),(filled h 61 (by decide))⟩,⟨(up h 73 [75, 77, 105] (by decide)),(pinD h 44 1 (by decide))⟩⟩,⟨⟨(up h 39 [35, 47, 7] (by decide)),(inc h 16 4 (by decide))⟩,(up h 96 [95, 94, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 17] (by decide)),(pinD h 4 0 (by decide))⟩,(low h 84 [83, 82, 88, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [56, 50, 22] (by decide)),(inc h 28 6 (by decide))⟩,(up h 114 [113, 122, 98] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 21] (by decide)),(up h 127 [128, 111, 63] (by decide))⟩,⟨(up h 65 [66, 81, 1] (by decide)),(pinD h 38 0 (by decide))⟩⟩,⟨⟨(up h 32 [28, 16, 96] (by decide)),(inc h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 54] (by decide)),(prev h 0 7 (by decide))⟩,(up h 82 [81, 90, 66] (by decide))⟩,⟨⟨(up h 51 [49, 55, 59] (by decide)),(prev h 25 6 (by decide))⟩,(up h 108 [100, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 10, 6, 30, 46, 78] (by decide)),(cycle h [17, 49, 81, 113] (by decide))⟩,⟨(up h 76 [75, 74, 108] (by decide)),(pinD h 51 0 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 60] (by decide)),(prev h 19 5 (by decide))⟩,(up h 99 [100, 67, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 12] (by decide)),(inc h 7 6 (by decide))⟩,(up h 88 [84, 96, 120] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 120] (by decide)),(inc h 32 2 (by decide))⟩,(up h 119 [120, 115, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803004005) (leaf 0x2023e47a879)) (.fork (leaf 0x2003e87a0e81b02e03c) (leaf 0x13065927a))) (.fork (.fork (leaf 0x17e0fc1d837) (leaf 0xdadae24a)) (leaf 0x1722a44c839))) (.fork (.fork (.fork (leaf 0xd60bc1682b) (leaf 0x1822fc5e8bb)) (.fork (leaf 0x3785f0a013e2684b01e) (leaf 0x18ff182b0))) (.fork (.fork (leaf 0x380400610bc1702c020) (leaf 0x105603262)) (leaf 0x1ea354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x1360740d813) (leaf 0x11e22c0780b)) (.fork (leaf 0x13e2644b893) (leaf 0x1488e0))) (.fork (.fork (leaf 0xea1642a853) (leaf 0xf05d9256)) (leaf 0x400608be1782e058040))) (.fork (.fork (.fork (leaf 0x16a0e41a815) (leaf 0xc3d802fe)) (leaf 0x1622b44682d)) (.fork (.fork (leaf 0x1de1c437867) (leaf 0x11ae2e26e)) (leaf 0x1f23a454869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x420440780d) (leaf 0x2023fc708c1)) (.fork (leaf 0x1922a448889) (leaf 0x142854))) (.fork (.fork (leaf 0xae12423807) (leaf 0x128820)) (leaf 0x1822fc5d89f))) (.fork (.fork (.fork (leaf 0x1b01e03005a0a81200c) (leaf 0xb85692d0)) (leaf 0x34c3985b0ae14e28843026)) (.fork (.fork (leaf 0xe21a424829) (leaf 0x1348b8)) (leaf 0x1c23746689d)))) (.fork (.fork (.fork (.fork (leaf 0x1421841081d) (leaf 0x19231c24847)) (.fork (leaf 0x3605c0a01322584a088) (leaf 0x1706d95b0))) (.fork (.fork (leaf 0x1ba1842e81d) (leaf 0xf95eb3d4)) (leaf 0x19a32c4584b))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1501a) (leaf 0xd1d9c336)) (leaf 0x1ea2d44a835)) (.fork (.fork (leaf 0x1ee1fc3b867) (leaf 0x126e46274)) (leaf 0x2023c474871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [4, 6, 10, 18, 34, 66] (by decide)),(up h 124 [122, 128, 60] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 30] (by decide)),(inc h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 95] (by decide)),(inc h 12 2 (by decide))⟩,(up h 92 [84, 76, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 53] (by decide)),(cycle h [93, 94, 95, 96] (by decide))⟩,⟨(low h 79 [80, 77, 75, 95, 111, 15] (by decide)),(inc h 63 7 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 64, 16, 112] (by decide)),(inc h 24 3 (by decide))⟩,(up h 106 [105, 98, 122] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 77] (by decide)),(cycle h [5, 7, 69, 71] (by decide))⟩,⟨(up h 75 [76, 73, 79] (by decide)),(pinD h 47 1 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 58] (by decide)),(inc h 18 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 90] (by decide)),(prev h 5 5 (by decide))⟩,(up h 86 [88, 70, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 119] (by decide)),(inc h 30 4 (by decide))⟩,(up h 116 [124, 84, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 16] (by decide)),(up h 128 [127, 112, 96] (by decide))⟩,⟨(up h 68 [72, 84, 100] (by decide)),(pinD h 41 0 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 3] (by decide)),(pinD h 15 0 (by decide))⟩,(up h 95 [96, 93, 79] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 54] (by decide)),(prev h 2 3 (by decide))⟩,(low h 83 [81, 87, 91, 67, 115, 19] (by decide))⟩,⟨⟨(up h 52 [56, 36, 20] (by decide)),(pinD h 27 1 (by decide))⟩,(up h 110 [112, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 48, 80] (by decide)),(cycle h [35, 36, 99, 100] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 108] (by decide)),(prev h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 14, 110] (by decide)),(prev h 20 7 (by decide))⟩,(up h 101 [102, 69, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 21, 13, 61, 93] (by decide)),(prev h 9 5 (by decide))⟩,(up h 90 [74, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 51, 123] (by decide)),(inc h 33 7 (by decide))⟩,(up h 120 [116, 128, 56] (by decide))⟩⟩⟩⟩⟩
private def stLRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c03803) (leaf 0x2023e47b8f5)) (.fork (leaf 0x10c17b) (leaf 0x12d6534a4))) (.fork (.fork (leaf 0xfe1041f83b) (leaf 0xd8daa248)) (leaf 0x1f22e45b899))) (.fork (.fork (.fork (leaf 0x6e09c11807) (leaf 0x1722dc548a7)) (.fork (leaf 0x3705e0a013a2504601c) (leaf 0x1568fc))) (.fork (.fork (leaf 0xc217428821) (leaf 0x101dfc260)) (leaf 0x1b635c69853)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0b807) (leaf 0x1201c02803)) (.fork (leaf 0x16a2744c895) (leaf 0x150e9a28c))) (.fork (.fork (leaf 0xe218428849) (leaf 0xecdd23a2)) (leaf 0x1822f450841))) (.fork (.fork (.fork (leaf 0x720d419825) (leaf 0xc157b2f4)) (leaf 0x1762bc5582b)) (.fork (.fork (leaf 0xfa1b42682d) (leaf 0x11762726c)) (leaf 0x1f23c4748e5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a07406805) (leaf 0x4007f8fa1dc3785f07e)) (.fork (leaf 0x18e25c47887) (leaf 0x13a66d280))) (.fork (.fork (leaf 0x18a12422805) (leaf 0x12781e)) (leaf 0x17a2ec5689d))) (.fork (.fork (.fork (leaf 0x15a0c41680d) (leaf 0xb5d642c6)) (leaf 0x15229c51827)) (.fork (.fork (leaf 0xe21a433829) (leaf 0x10ce12266)) (leaf 0x1be36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xbe07c0d80f) (leaf 0xfa1b41e82d)) (.fork (leaf 0x1b22644a819) (leaf 0x14e86c))) (.fork (.fork (leaf 0xfa1842e85b) (leaf 0xf75e725a)) (leaf 0x1b633c668cb))) (.fork (.fork (.fork (leaf 0xf60fc1d81b) (leaf 0xced96242)) (leaf 0x1762dc59893)) (.fork (.fork (leaf 0xfa1d42a835) (leaf 0x124641274)) (leaf 0x1fe3bc5786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [3, 9, 17] (by decide)),(up h 124 [123, 122, 128] (by decide))⟩,⟨(bitC h 60 0 5 (by decide)),(prev h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 63] (by decide)),(inc h 11 5 (by decide))⟩,(up h 92 [91, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 3] (by decide)),(cycle h [83, 84, 91, 92] (by decide))⟩,⟨(low h 78 [80, 74, 70, 94, 110, 14] (by decide)),(pinD h 61 1 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 16] (by decide)),(inc h 23 3 (by decide))⟩,(up h 105 [107, 109, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [3, 27, 43] (by decide)),(cycle h [1, 2, 3, 4] (by decide))⟩,⟨(up h 74 [76, 78, 90] (by decide)),(inc h 45 7 (by decide))⟩⟩,⟨⟨(up h 40 [36, 48, 56] (by decide)),(prev h 17 3 (by decide))⟩,(up h 96 [94, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 18] (by decide)),(prev h 4 7 (by decide))⟩,(up h 85 [87, 93, 21] (by decide))⟩,⟨⟨(up h 54 [62, 38, 22] (by decide)),(inc h 29 4 (by decide))⟩,(up h 116 [114, 120, 124] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 14, 22] (by decide)),(low h 127 [128, 125, 119, 111, 95, 63] (by decide))⟩,⟨(up h 67 [71, 75, 99] (by decide)),(inc h 39 4 (by decide))⟩⟩,⟨⟨(up h 34 [36, 2, 98] (by decide)),(pinD h 14 0 (by decide))⟩,(up h 94 [93, 86, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 86] (by decide)),(prev h 1 5 (by decide))⟩,(up h 83 [84, 81, 19] (by decide))⟩,⟨⟨(up h 52 [51, 56, 20] (by decide)),(inc h 26 4 (by decide))⟩,(up h 109 [111, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [13, 7, 47] (by decide)),(cycle h [22, 30, 54, 62] (by decide))⟩,⟨(up h 76 [74, 108, 12] (by decide)),(pinD h 53 0 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 62] (by decide)),(inc h 20 3 (by decide))⟩,(up h 101 [102, 103, 109] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 13, 61] (by decide)),(inc h 8 6 (by decide))⟩,(up h 89 [91, 93, 73] (by decide))⟩,⟨⟨(up h 58 [62, 42, 26] (by decide)),(inc h 33 2 (by decide))⟩,(up h 119 [127, 87, 55] (by decide))⟩⟩⟩⟩⟩
private def stLRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302602c02003802) (leaf 0x4007c8f61e83605c078)) (.fork (leaf 0xfe1bc2f83f) (leaf 0x13365f27c))) (.fork (.fork (leaf 0x10ca17) (leaf 0xdcdb2362)) (leaf 0x17e2ec4d83b))) (.fork (.fork (.fork (leaf 0x1560b41580b) (leaf 0x119802)) (.fork (leaf 0x1c230450899) (leaf 0x63e))) (.fork (.fork (leaf 0xea1a432863) (leaf 0x108609264)) (leaf 0x1ee35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x420740d815) (leaf 0x1322540c815)) (.fork (leaf 0x1ae2dc4c897) (leaf 0x14a864))) (.fork (.fork (leaf 0xbe15c29817) (leaf 0xf25dd3b8)) (leaf 0x1ca354668c5))) (.fork (.fork (.fork (leaf 0x16e1dc1c837) (leaf 0xc7d8830e)) (leaf 0x1de2fc5788f)) (.fork (.fork (leaf 0xe21bc36851) (leaf 0x11de34466)) (leaf 0x1da3ac668ad))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa605c09803) (leaf 0x60040)) (.fork (leaf 0x13a2344280d) (leaf 0x145e84286))) (.fork (.fork (leaf 0x3203405809211822008) (leaf 0xe75c7250)) (leaf 0x1fe2fc5d8b7))) (.fork (.fork (.fork (leaf 0xe20c416829) (leaf 0xbb56f238)) (leaf 0x1622a452889)) (.fork (.fork (leaf 0xf61ac3182b) (leaf 0x1358ba)) (leaf 0x1fe37c6b85f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac11803) (leaf 0x1ce38c33863)) (.fork (leaf 0x1b62744d88b) (leaf 0x152874))) (.fork (.fork (leaf 0x1be1842f857) (leaf 0xfbdf03de)) (leaf 0x1a233c6588f))) (.fork (.fork (.fork (leaf 0x7a0ec1681d) (leaf 0xd45a1246)) (leaf 0x1ee2dc53897)) (.fork (.fork (leaf 0x1f21e42c839) (leaf 0x128e4a492)) (leaf 0x1f23d46a8b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bLRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stLRRRR :=
  ⟨⟨⟨⟨⟨⟨(low h 3 [4, 1, 11, 19, 35, 67] (by decide)),(low h 124 [123, 122, 128, 108, 92, 60] (by decide))⟩,⟨(up h 63 [55, 47, 31] (by decide)),(inc h 37 4 (by decide))⟩⟩,⟨⟨(conC h 5 (by decide)),(prev h 12 6 (by decide))⟩,(up h 93 [95, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 5, 85] (by decide)),(pinD h 0 0 (by decide))⟩,⟨(up h 80 [76, 96, 112] (by decide)),(finish h)⟩⟩,⟨⟨(up h 50 [49, 52, 58] (by decide)),(inc h 25 2 (by decide))⟩,(up h 107 [105, 123, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 10] (by decide)),(cycle h [10, 12, 74, 76] (by decide))⟩,⟨(up h 75 [76, 91, 107] (by decide)),(pinD h 49 0 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 11] (by decide)),(prev h 18 7 (by decide))⟩,(up h 98 [102, 106, 114] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 59, 91] (by decide)),(prev h 6 6 (by decide))⟩,(up h 87 [95, 71, 119] (by decide))⟩,⟨⟨(up h 56 [55, 54, 40] (by decide)),(prev h 31 3 (by decide))⟩,(up h 118 [117, 102, 86] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 1, 41] (by decide)),(filled h 31 (by decide))⟩,⟨(up h 70 [66, 78, 6] (by decide)),(inc h 42 6 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 44, 52, 4, 100] (by decide)),(inc h 15 6 (by decide))⟩,(up h 95 [93, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 20, 56] (by decide)),(inc h 3 2 (by decide))⟩,(up h 84 [82, 88, 68] (by decide))⟩,⟨⟨(up h 53 [49, 61, 21] (by decide)),(pinD h 28 1 (by decide))⟩,(up h 111 [107, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 1, 49] (by decide)),(cycle h [49, 51, 113, 115] (by decide))⟩,⟨(up h 77 [78, 69, 109] (by decide)),(pinD h 57 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 111] (by decide)),(prev h 21 5 (by decide))⟩,(up h 103 [104, 101, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 14] (by decide)),(inc h 10 3 (by decide))⟩,(up h 91 [83, 75, 123] (by decide))⟩,⟨⟨(up h 60 [44, 28, 124] (by decide)),(prev h 34 4 (by decide))⟩,(up h 122 [124, 106, 90] (by decide))⟩⟩⟩⟩⟩
private def stRLLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x8e) (leaf 0x10f1f5)) (.fork (leaf 0xfe1f43d85b) (leaf 0x129e4c276))) (.fork (.fork (leaf 0xfa0f41d81d) (leaf 0xd4da2342)) (leaf 0x3d85f0b816e2984b036))) (.fork (.fork (.fork (leaf 0x5a09411805) (leaf 0x13a25446885)) (.fork (leaf 0x1b62744d81b) (leaf 0x17aeee2a4))) (.fork (.fork (leaf 0xfe1842f81f) (leaf 0xfcdf225c)) (leaf 0x1be33c6588f)))) (.fork (.fork (.fork (.fork (leaf 0x2481901a02c05009802) (leaf 0x64048)) (.fork (leaf 0x15e27c4780f) (leaf 0x1448d8))) (.fork (.fork (leaf 0xba1442680d) (leaf 0xe7dc838e)) (leaf 0x1fe2fc5b8af))) (.fork (.fork (.fork (leaf 0xe20c416811) (leaf 0xbc571238)) (leaf 0x1d22c454889)) (.fork (.fork (leaf 0xe21b43582d) (leaf 0x11361f43c)) (leaf 0x20238468861))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11212404805) (leaf 0x1f63ac6d8bb)) (.fork (leaf 0x3f84007f0f41b82f03e) (leaf 0x133e604be))) (.fork (.fork (leaf 0x1821041f839) (leaf 0x12681c)) (leaf 0x1762cc4d83b))) (.fork (.fork (.fork (leaf 0x1560ec1580b) (leaf 0xb0d5a2b2)) (leaf 0x1c62cc528a3)) (.fork (.fork (leaf 0x3903a06c0d019422024) (leaf 0x10960b264)) (leaf 0x1f23646b899)))) (.fork (.fork (.fork (.fork (leaf 0x3a06c0a80d) (leaf 0x820e410819)) (.fork (leaf 0x32c3585b09e12e24843016) (leaf 0x15eeb6294))) (.fork (.fork (leaf 0x3583b05e0b015c23016) (leaf 0xf3de0258)) (leaf 0x19a31442845))) (.fork (.fork (.fork (leaf 0x720dc1a829) (leaf 0x120890)) (leaf 0x1e22c4578a9)) (.fork (.fork (leaf 0x1e21c434831) (leaf 0x11f637270)) (leaf 0x1fe3c4778eb))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 6 1 (by decide)),(bitC h 57 1 1 (by decide))⟩,⟨(up h 61 [62, 63, 45] (by decide)),(inc h 34 6 (by decide))⟩⟩,⟨⟨(up h 30 [29, 14, 62] (by decide)),(prev h 10 4 (by decide))⟩,(low h 91 [92, 95, 83, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [17, 22, 2] (by decide)),(cycle h [66, 70, 74, 78] (by decide))⟩,⟨(up h 77 [78, 109, 13] (by decide)),(inc h 57 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 63, 15] (by decide)),(inc h 21 7 (by decide))⟩,(up h 103 [101, 111, 71] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 9 [10, 11, 13, 1, 25, 73] (by decide)),(filled h 35 (by decide))⟩,⟨(up h 71 [79, 87, 7] (by decide)),(pinD h 43 1 (by decide))⟩⟩,⟨⟨(up h 38 [40, 46, 6] (by decide)),(prev h 15 7 (by decide))⟩,(up h 95 [91, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 8, 56] (by decide)),(inc h 3 4 (by decide))⟩,(up h 84 [88, 68, 116] (by decide))⟩,⟨⟨(up h 54 [53, 56, 22] (by decide)),(prev h 28 3 (by decide))⟩,(up h 112 [104, 128, 48] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 4 [2, 36, 68] (by decide)),(up h 125 [117, 109, 93] (by decide))⟩,⟨(low h 63 [64, 61, 55, 47, 31, 127] (by decide)),(prev h 37 5 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 96] (by decide)),(pinD h 13 0 (by decide))⟩,(up h 93 [89, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [29, 5, 85] (by decide)),(prev h 0 2 (by decide))⟩,(up h 81 [82, 89, 113] (by decide))⟩,⟨⟨(low h 50 [52, 54, 58, 34, 18, 114] (by decide)),(inc h 25 4 (by decide))⟩,(up h 108 [107, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 10, 6] (by decide)),(cycle h [12, 16, 28, 32] (by decide))⟩,⟨(low h 75 [73, 79, 67, 91, 107, 11] (by decide)),(inc h 49 7 (by decide))⟩⟩,⟨⟨(low h 43 [44, 47, 35, 59, 11, 107] (by decide)),(inc h 19 3 (by decide))⟩,(up h 98 [102, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 20] (by decide)),(pinD h 7 1 (by decide))⟩,(up h 88 [87, 84, 120] (by decide))⟩,⟨⟨(up h 56 [52, 24, 120] (by decide)),(inc h 31 6 (by decide))⟩,(up h 119 [120, 117, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4a03402803) (leaf 0x2023e47b8e9)) (.fork (leaf 0x3f04007d0e81b02e03c) (leaf 0x13d84a))) (.fork (.fork (leaf 0x17e1041f837) (leaf 0xd95ab354)) (leaf 0x1f22e45a899))) (.fork (.fork (.fork (leaf 0x14e0dc13807) (leaf 0x1822f4588ad)) (.fork (leaf 0x3705e0a013a2684a01c) (leaf 0x15787e))) (.fork (.fork (leaf 0x1c21842c821) (leaf 0x1035ff260)) (leaf 0x1ba3646a8d3)))) (.fork (.fork (.fork (.fork (leaf 0x1320e410819) (leaf 0x9211404805)) (.fork (leaf 0x16a2644a885) (leaf 0x15369f28e))) (.fork (.fork (leaf 0xe218428811) (leaf 0xee5d5254)) (leaf 0x20230458841))) (.fork (.fork (.fork (leaf 0xea0f41c835) (leaf 0xc1d7c23c)) (leaf 0x1762ac4582b)) (.fork (.fork (leaf 0xe21bc3582f) (leaf 0x118e2a26c)) (leaf 0x1f23c4748c9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b40e80d) (leaf 0x4007f8fa1ec3b86f07e)) (.fork (leaf 0x15226444885) (leaf 0x13be70280))) (.fork (.fork (leaf 0x18a13422805) (leaf 0xe25bd24e)) (leaf 0x1822f45a89d))) (.fork (.fork (.fork (leaf 0x2b03603c05a0a81200c) (leaf 0x11b806)) (leaf 0x1ce2dc548a7)) (.fork (.fork (leaf 0xe21a432849) (leaf 0x10d613424)) (leaf 0x1f636c6989b)))) (.fork (.fork (.fork (.fork (leaf 0xc21041081f) (leaf 0xf21d41c835)) (.fork (leaf 0x3605c0a013225844018) (leaf 0x16ced229c))) (.fork (.fork (leaf 0xfa1842e855) (leaf 0xf7de83ce)) (leaf 0x1d636c668cb))) (.fork (.fork (.fork (leaf 0x1760ec1982b) (leaf 0x122894)) (leaf 0x1ea2e45a835)) (.fork (.fork (leaf 0xfe1e43b867) (leaf 0x125643274)) (leaf 0x2023c4778d1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [1, 6, 18] (by decide)),(up h 124 [123, 128, 116] (by decide))⟩,⟨(low h 62 [64, 58, 54, 46, 30, 126] (by decide)),(pinD h 36 0 (by decide))⟩⟩,⟨⟨(up h 31 [32, 27, 95] (by decide)),(prev h 11 6 (by decide))⟩,(up h 92 [90, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [27, 3, 83] (by decide)),(cycle h [86, 88, 94, 96] (by decide))⟩,⟨(low h 78 [77, 80, 74, 94, 110, 14] (by decide)),(pinD h 62 0 (by decide))⟩⟩,⟨⟨(up h 48 [44, 16, 112] (by decide)),(inc h 23 6 (by decide))⟩,(up h 106 [105, 108, 110] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [16, 28, 76] (by decide)),(cycle h [2, 4, 34, 36] (by decide))⟩,⟨(up h 74 [76, 66, 90] (by decide)),(inc h 46 5 (by decide))⟩⟩,⟨⟨(up h 40 [48, 56, 8] (by decide)),(inc h 17 6 (by decide))⟩,(up h 96 [88, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 30, 58] (by decide)),(inc h 5 1 (by decide))⟩,(up h 85 [93, 69, 21] (by decide))⟩,⟨⟨(up h 55 [56, 53, 23] (by decide)),(inc h 29 7 (by decide))⟩,(up h 116 [120, 124, 100] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [14, 22, 38] (by decide)),(low h 127 [128, 125, 123, 119, 111, 63] (by decide))⟩,⟨(up h 68 [66, 76, 84] (by decide)),(inc h 39 7 (by decide))⟩⟩,⟨⟨(up h 34 [38, 2, 98] (by decide)),(inc h 14 3 (by decide))⟩,(up h 94 [96, 90, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 18, 30, 6, 54, 86] (by decide)),(pinD h 2 0 (by decide))⟩,(up h 83 [84, 91, 115] (by decide))⟩,⟨⟨(up h 52 [50, 56, 36] (by decide)),(prev h 26 5 (by decide))⟩,(up h 109 [105, 125, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [15, 32, 48] (by decide)),(cycle h [26, 28, 58, 60] (by decide))⟩,⟨(low h 76 [75, 80, 68, 92, 108, 12] (by decide)),(inc h 53 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 42, 62] (by decide)),(prev h 20 4 (by decide))⟩,(up h 101 [102, 109, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [25, 21, 93] (by decide)),(pinD h 9 1 (by decide))⟩,(up h 90 [92, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 51] (by decide)),(inc h 33 4 (by decide))⟩,(up h 120 [119, 128, 104] (by decide))⟩⟩⟩⟩⟩
private def stRLLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2602c02803) (leaf 0x1fe3dc6b8b7)) (.fork (leaf 0x2f43e83f07b0e41a82d03a) (leaf 0x12c651278))) (.fork (.fork (leaf 0xfa0f41681d) (leaf 0xd75a7248)) (leaf 0x1822e45b8a9))) (.fork (.fork (.fork (leaf 0x14a0b412805) (leaf 0x1822e450899)) (.fork (leaf 0x17a2844e895) (leaf 0x181efc2a8))) (.fork (.fork (leaf 0x1c21842f85d) (leaf 0xffdf825e)) (leaf 0x1e2384688c9)))) (.fork (.fork (.fork (.fork (leaf 0xaa0d40a805) (leaf 0x670ae13c24045086)) (.fork (leaf 0x1a62cc4d893) (leaf 0x14d69328a))) (.fork (.fork (leaf 0xe214427849) (leaf 0xeb5cf252)) (leaf 0x2023045f841))) (.fork (.fork (.fork (leaf 0x760d419823) (leaf 0xbed7623a)) (leaf 0x15a2ac5182b)) (.fork (.fork (leaf 0x1da1f43886d) (leaf 0x115623444)) (leaf 0x3d0760e81ca31052064))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5606c0780b) (leaf 0x1fe3dc778bf)) (.fork (leaf 0x3105209411822042804) (leaf 0x13766727e))) (.fork (.fork (leaf 0x9a12422805) (leaf 0xdfdb836e)) (leaf 0x1822f45d8ad))) (.fork (.fork (.fork (leaf 0x15a1b41682b) (leaf 0xb3d60234)) (leaf 0x1ca2b4548a5)) (.fork (.fork (leaf 0xee19c31847) (leaf 0x133836)) (leaf 0x1ba36c698cb)))) (.fork (.fork (.fork (.fork (leaf 0x2701e02003a0680a00c) (leaf 0x15229c14827)) (.fork (leaf 0x1b22844c897) (leaf 0x165ec4298))) (.fork (.fork (leaf 0x1b21842c849) (leaf 0xf5de4258)) (leaf 0x1d236464849))) (.fork (.fork (.fork (leaf 0x720d414819) (leaf 0x121892)) (leaf 0x1762dc5a8b3)) (.fork (.fork (leaf 0xfa1e43a835) (leaf 0x12263d272)) (leaf 0x1fe3c47786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 5, 9] (by decide)),(up h 123 [127, 107, 91] (by decide))⟩,⟨(low h 61 [63, 57, 53, 45, 29, 125] (by decide)),(inc h 35 4 (by decide))⟩⟩,⟨⟨(up h 30 [22, 14, 62] (by decide)),(inc h 11 2 (by decide))⟩,(up h 92 [91, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 2, 82] (by decide)),(cycle h [76, 80, 92, 96] (by decide))⟩,⟨(up h 78 [80, 74, 94] (by decide)),(inc h 59 7 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 112] (by decide)),(inc h 22 6 (by decide))⟩,(up h 104 [100, 112, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [2, 26, 42] (by decide)),(row h 6 1 [7, 4, 2, 14, 22, 38] (by decide))⟩,⟨(up h 73 [77, 89, 105] (by decide)),(inc h 44 7 (by decide))⟩⟩,⟨⟨(up h 40 [39, 36, 56] (by decide)),(inc h 16 7 (by decide))⟩,(up h 96 [95, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 17] (by decide)),(inc h 4 2 (by decide))⟩,(up h 85 [86, 81, 21] (by decide))⟩,⟨⟨(up h 54 [56, 62, 118] (by decide)),(prev h 28 7 (by decide))⟩,(low h 114 [116, 118, 122, 98, 82, 50] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [7, 13, 21] (by decide)),(up h 127 [123, 119, 95] (by decide))⟩,⟨(low h 66 [68, 70, 74, 82, 98, 2] (by decide)),(inc h 38 5 (by decide))⟩⟩,⟨⟨(up h 34 [36, 38, 2] (by decide)),(prev h 13 5 (by decide))⟩,(up h 94 [93, 96, 86] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 54, 86] (by decide)),(inc h 1 1 (by decide))⟩,(up h 82 [84, 86, 114] (by decide))⟩,⟨⟨(up h 51 [49, 59, 35] (by decide)),(pinD h 26 0 (by decide))⟩,(up h 109 [110, 105, 101] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 10, 6, 30, 78] (by decide)),(cycle h [19, 20, 83, 84] (by decide))⟩,⟨(up h 76 [75, 80, 108] (by decide)),(inc h 51 7 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 108] (by decide)),(inc h 19 7 (by decide))⟩,(up h 100 [108, 116, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 20, 12] (by decide)),(pinD h 8 1 (by decide))⟩,(up h 89 [90, 91, 93] (by decide))⟩,⟨⟨(up h 58 [60, 62, 26] (by decide)),(inc h 32 5 (by decide))⟩,(up h 119 [120, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202401802002802) (leaf 0x1f23a46c8b9)) (.fork (leaf 0xfe1ec3785f) (leaf 0x130e5a4b2))) (.fork (.fork (leaf 0x17e1fc1f837) (leaf 0xdbdb024a)) (leaf 0x17e2f45d83b))) (.fork (.fork (.fork (leaf 0x5a0ac1180b) (leaf 0x1f23a46c8c9)) (.fork (leaf 0x1822844e899) (leaf 0x2b7))) (.fork (.fork (leaf 0x1c61ac32863) (leaf 0x106605262)) (leaf 0x1b235c69897)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0e81b) (leaf 0x15e23c1780f)) (.fork (leaf 0x13225c49817) (leaf 0x1576a754c))) (.fork (.fork (leaf 0x3503a05c0b015422014) (leaf 0xf0dda3b2)) (leaf 0x1aa334648c5))) (.fork (.fork (.fork (leaf 0x16a1d41a815) (leaf 0xc4d82302)) (leaf 0x15a2944682d)) (.fork (.fork (leaf 0x1de1fc3886f) (leaf 0x11c63126e)) (leaf 0x1f63bc758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x4204407809) (leaf 0x2023e4708c1)) (.fork (leaf 0x3285509a11822c4100a) (leaf 0x14267d284))) (.fork (.fork (leaf 0x18e19c24847) (leaf 0xe5dc4250)) (leaf 0x1fe3045f8b7))) (.fork (.fork (.fork (leaf 0x7e0bc1580f) (leaf 0xb9d6c2d6)) (leaf 0x15229c52889)) (.fork (.fork (leaf 0x10c169) (leaf 0x110619268)) (leaf 0x1fe3846f8db)))) (.fork (.fork (.fork (.fork (leaf 0x14218420821) (leaf 0x19a32c2684b)) (.fork (leaf 0x1b627c4e89b) (leaf 0x173ee02a0))) (.fork (.fork (leaf 0x1ba1f42e81d) (leaf 0xfadee25c)) (leaf 0x3b06e0cd1943104604c))) (.fork (.fork (.fork (leaf 0x2e81f03c0760c81501a) (leaf 0xd2d9e244)) (leaf 0x1ee2dc598a7)) (.fork (.fork (leaf 0x108177) (leaf 0x13b8c6)) (leaf 0x2023c468871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLLRR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 4, 6, 18, 34, 66] (by decide)),(up h 124 [116, 108, 92] (by decide))⟩,⟨(up h 63 [61, 55, 47] (by decide)),(prev h 36 6 (by decide))⟩⟩,⟨⟨(up h 31 [27, 63, 95] (by decide)),(inc h 12 4 (by decide))⟩,(up h 93 [94, 95, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 17, 5] (by decide)),(cycle h [100, 108, 116, 124] (by decide))⟩,⟨(up h 80 [78, 76, 96] (by decide)),(start h 3 (by decide))⟩⟩,⟨⟨(up h 49 [50, 53, 113] (by decide)),(inc h 24 5 (by decide))⟩,(up h 107 [108, 105, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 29, 77] (by decide)),(cycle h [7, 23, 71, 87] (by decide))⟩,⟨(up h 75 [76, 73, 11] (by decide)),(prev h 47 6 (by decide))⟩⟩,⟨⟨(low h 42 [44, 46, 34, 58, 10, 106] (by decide)),(prev h 18 4 (by decide))⟩,(up h 98 [100, 102, 106] (by decide))⟩⟩,⟨⟨⟨(up h 26 [10, 58, 90] (by decide)),(prev h 5 7 (by decide))⟩,(up h 86 [82, 70, 22] (by decide))⟩,⟨⟨(up h 55 [56, 63, 119] (by decide)),(inc h 30 7 (by decide))⟩,(up h 117 [119, 113, 125] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 4, 16] (by decide)),(up h 128 [124, 112, 96] (by decide))⟩,⟨(low h 69 [70, 65, 77, 85, 101, 5] (by decide)),(inc h 41 6 (by decide))⟩⟩,⟨⟨(up h 35 [36, 51, 99] (by decide)),(inc h 15 3 (by decide))⟩,(up h 95 [96, 91, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [21, 31, 7] (by decide)),(prev h 2 6 (by decide))⟩,(up h 84 [83, 82, 68] (by decide))⟩,⟨⟨(bitC h 51 0 5 (by decide)),(inc h 27 4 (by decide))⟩,(up h 111 [112, 109, 127] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [32, 48, 80] (by decide)),(cycle h [37, 38, 101, 102] (by decide))⟩,⟨(up h 77 [78, 79, 109] (by decide)),(inc h 55 7 (by decide))⟩⟩,⟨⟨(up h 46 [62, 14, 110] (by decide)),(inc h 21 3 (by decide))⟩,(low h 102 [101, 98, 110, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 21, 13, 93] (by decide)),(inc h 9 7 (by decide))⟩,(up h 91 [89, 83, 123] (by decide))⟩,⟨⟨(bitC h 58 0 3 (by decide)),(pinD h 34 1 (by decide))⟩,(up h 120 [128, 104, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xe2) (leaf 0x1fe3e47b877)) (.fork (leaf 0xfa1ec2d83b) (leaf 0x13c848))) (.fork (.fork (leaf 0xfa1041e81d) (leaf 0xd5da4346)) (leaf 0x2f85c0b71642984b036))) (.fork (.fork (.fork (leaf 0x6a0b412805) (leaf 0x17a2b44e88d)) (.fork (leaf 0x1422744d88d) (leaf 0x17e6f52a6))) (.fork (.fork (leaf 0x10aa13) (leaf 0xfddf425e)) (leaf 0x1e2344668c9)))) (.fork (.fork (.fork (.fork (leaf 0x6a0640a805) (leaf 0x7c078)) (.fork (leaf 0x1a626c4a893) (leaf 0x14585a))) (.fork (.fork (leaf 0xde13c2580f) (leaf 0xe95cb252)) (leaf 0x1822fc5e8a1))) (.fork (.fork (.fork (leaf 0x760dc1a833) (leaf 0xbdd742e6)) (leaf 0x3a05c0a914c29044028)) (.fork (.fork (leaf 0xe21b43284d) (leaf 0x114621440)) (leaf 0x1da394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x3603c0680b) (leaf 0x2023fc778bf)) (.fork (leaf 0x2003f87a0ec1b82f03e) (leaf 0x134e624c2))) (.fork (.fork (leaf 0x1821041c831) (leaf 0xdedb636a)) (leaf 0x3e85f0bc1762c84d03a))) (.fork (.fork (.fork (leaf 0x620b41580d) (leaf 0xb2d5e2ba)) (leaf 0x15229451885)) (.fork (.fork (leaf 0xd219c31827) (leaf 0x10a60d264)) (leaf 0x1f23846c899)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740a00c) (leaf 0x1422741081d)) (.fork (leaf 0x13225c4a889) (leaf 0x1626bd296))) (.fork (.fork (leaf 0xc21642a849) (leaf 0xf4de2258)) (leaf 0x1ce32463847))) (.fork (.fork (.fork (leaf 0x820e41a829) (leaf 0xcad8e240)) (leaf 0x1822c454891)) (.fork (.fork (leaf 0x3c0400710dc1b034030) (leaf 0x139842)) (leaf 0x1fe3c4778e7))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 48 1 (by decide)),(up h 123 [124, 127, 59] (by decide))⟩,⟨(up h 61 [62, 45, 29] (by decide)),(pinD h 35 0 (by decide))⟩⟩,⟨⟨(up h 30 [32, 14, 62] (by decide)),(prev h 10 6 (by decide))⟩,(low h 91 [92, 89, 95, 83, 75, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 2] (by decide)),(cycle h [70, 78, 86, 94] (by decide))⟩,⟨(up h 78 [77, 80, 70] (by decide)),(inc h 58 7 (by decide))⟩⟩,⟨⟨(conC h 4 (by decide)),(inc h 22 2 (by decide))⟩,(up h 104 [102, 100, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [12, 2, 26] (by decide)),(filled h 59 (by decide))⟩,⟨(up h 73 [74, 77, 105] (by decide)),(pinD h 44 0 (by decide))⟩⟩,⟨⟨(up h 39 [37, 55, 7] (by decide)),(inc h 16 3 (by decide))⟩,(up h 96 [95, 94, 80] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 29] (by decide)),(prev h 3 7 (by decide))⟩,(low h 84 [83, 82, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [56, 50, 38] (by decide)),(prev h 28 5 (by decide))⟩,(up h 114 [113, 118, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 13] (by decide)),(up h 127 [128, 119, 95] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 47, 31] (by decide)),(prev h 37 7 (by decide))⟩⟩,⟨⟨(up h 32 [28, 24, 96] (by decide)),(prev h 13 3 (by decide))⟩,(low h 93 [94, 95, 89, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 24, 6] (by decide)),(prev h 0 6 (by decide))⟩,(up h 82 [81, 84, 66] (by decide))⟩,⟨⟨(up h 51 [52, 49, 19] (by decide)),(inc h 25 6 (by decide))⟩,(up h 108 [112, 124, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [16, 10, 6, 30, 46, 78] (by decide)),(cycle h [14, 16, 78, 80] (by decide))⟩,⟨(up h 76 [75, 74, 68] (by decide)),(inc h 50 7 (by decide))⟩⟩,⟨⟨(up h 44 [42, 48, 36] (by decide)),(inc h 19 5 (by decide))⟩,(up h 99 [100, 115, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 20] (by decide)),(inc h 7 5 (by decide))⟩,(up h 88 [84, 96, 72] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 24, 120] (by decide)),(pinD h 32 0 (by decide))⟩,(up h 119 [120, 115, 127] (by decide))⟩⟩⟩⟩⟩
private def stRLRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10a05406805) (leaf 0x2023e47a8d9)) (.fork (leaf 0x3f04007d0f41d03605c) (leaf 0x12fe584ae))) (.fork (.fork (leaf 0xfe0fc1d837) (leaf 0x12589a)) (leaf 0x1f22e454899))) (.fork (.fork (.fork (leaf 0x760bc1682b) (leaf 0x2023e4608b9)) (.fork (leaf 0x17e27c4b88f) (leaf 0x158880))) (.fork (.fork (leaf 0x380400610bc17028020) (leaf 0x104e02262)) (leaf 0x1ba35469895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d813) (leaf 0x1322240c809)) (.fork (leaf 0x1aa2d44e895) (leaf 0x1546a1540))) (.fork (.fork (leaf 0x1a616c29813) (leaf 0xefdd8256)) (leaf 0x400608be1782e050040))) (.fork (.fork (.fork (leaf 0xea0e41a815) (leaf 0xc3d8023c)) (leaf 0x17a2c45682d)) (.fork (.fork (leaf 0xe21bc3382f) (leaf 0x11a62d26e)) (leaf 0x1f23a464869))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11e07c0780b) (leaf 0x2023fc788c1)) (.fork (leaf 0x15226448889) (leaf 0x13f6774ec))) (.fork (.fork (leaf 0xce15c24847) (leaf 0xe45c124e)) (leaf 0x1822fc5d8af))) (.fork (.fork (.fork (leaf 0x2b01e03005a0a81200c) (leaf 0xb8569236)) (leaf 0x1ce2dc53827)) (.fork (.fork (leaf 0x1d21e438869) (leaf 0x10e615428)) (leaf 0x1c23746a89d)))) (.fork (.fork (.fork (.fork (leaf 0x1421041081d) (leaf 0xfe1ec1f83b)) (.fork (leaf 0x2e05009912c25044018) (leaf 0x1706d929e))) (.fork (.fork (leaf 0xfa1842e81d) (leaf 0xf8dea3d2)) (leaf 0x1d63346584b))) (.fork (.fork (.fork (leaf 0x2e83d03c0760c81501a) (leaf 0xd1d9c244)) (leaf 0x1ea2d452835)) (.fork (.fork (leaf 0xfe1dc33837) (leaf 0x126645488)) (leaf 0x1e23b458871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [6, 10, 66] (by decide)),(up h 124 [122, 128, 108] (by decide))⟩,⟨(low h 62 [61, 64, 58, 54, 46, 126] (by decide)),(prev h 36 4 (by decide))⟩⟩,⟨⟨(up h 31 [29, 27, 63] (by decide)),(pinD h 12 1 (by decide))⟩,(up h 92 [84, 76, 124] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 29] (by decide)),(cycle h [92, 96, 124, 128] (by decide))⟩,⟨(up h 79 [75, 71, 95] (by decide)),(pinD h 63 0 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 40, 64, 16, 112] (by decide)),(inc h 24 2 (by decide))⟩,(up h 106 [105, 110, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 9, 29] (by decide)),(cycle h [4, 12, 68, 76] (by decide))⟩,⟨(up h 74 [78, 90, 106] (by decide)),(prev h 46 7 (by decide))⟩⟩,⟨⟨(up h 41 [45, 9, 105] (by decide)),(inc h 18 2 (by decide))⟩,(low h 96 [95, 94, 92, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 10, 58] (by decide)),(inc h 5 5 (by decide))⟩,(up h 86 [88, 94, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 23] (by decide)),(inc h 30 3 (by decide))⟩,(up h 116 [124, 100, 52] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 7 [5, 15, 71] (by decide)),(up h 128 [127, 120, 96] (by decide))⟩,⟨(up h 68 [72, 76, 84] (by decide)),(prev h 40 7 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 51] (by decide)),(inc h 14 7 (by decide))⟩,(up h 95 [96, 93, 87] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 30, 6, 86] (by decide)),(inc h 2 3 (by decide))⟩,(up h 83 [91, 115, 19] (by decide))⟩,⟨⟨(up h 52 [56, 60, 116] (by decide)),(prev h 26 7 (by decide))⟩,(up h 110 [112, 106, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 32, 80] (by decide)),(cycle h [29, 31, 61, 63] (by decide))⟩,⟨(low h 76 [75, 74, 80, 68, 92, 12] (by decide)),(inc h 54 7 (by decide))⟩⟩,⟨⟨(up h 46 [48, 62, 14] (by decide)),(prev h 20 6 (by decide))⟩,(up h 101 [102, 117, 37] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 25, 21, 13, 61, 93] (by decide)),(inc h 9 5 (by decide))⟩,(up h 90 [82, 122, 26] (by decide))⟩,⟨⟨(up h 59 [63, 51, 27] (by decide)),(prev h 33 6 (by decide))⟩,(up h 120 [118, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRLRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10608c02803) (leaf 0x1161f7)) (.fork (leaf 0x10a17b) (leaf 0x12d653278))) (.fork (.fork (leaf 0x820fc1d81f) (leaf 0xd85a9350)) (leaf 0x1f22e45b8a9))) (.fork (.fork (.fork (leaf 0x6e0bc13823) (leaf 0x1622b4548a5)) (.fork (leaf 0x17a2744a81d) (leaf 0x1857032aa))) (.fork (.fork (leaf 0xc21742c821) (leaf 0x1015fb260)) (leaf 0x1aa34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x12e0dc0b813) (leaf 0x790ea1cc390610a2)) (.fork (leaf 0x13a2644a885) (leaf 0x15069928c))) (.fork (.fork (leaf 0xe21842884d) (leaf 0xecdd2254)) (leaf 0x2023045e8a1))) (.fork (.fork (.fork (leaf 0x760dc19823) (leaf 0xc0d7a2f2)) (leaf 0x1d62b45582b)) (.fork (.fork (leaf 0xfa1b43282d) (leaf 0x116e2626c)) (leaf 0x1f23a4738a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740880d) (leaf 0x4007f8f61dc3785f07e)) (.fork (leaf 0x14e25c47887) (leaf 0x1408d0))) (.fork (.fork (leaf 0xca12422805) (leaf 0xe0dba372)) (leaf 0x17a2ec5a89d))) (.fork (.fork (.fork (leaf 0xda0c41680d) (leaf 0xb55632c4)) (leaf 0x16e2a4538a3)) (.fork (.fork (leaf 0xe21a433849) (leaf 0x10c611420)) (leaf 0x1f637c6d8d3)))) (.fork (.fork (.fork (.fork (leaf 0xbe0840f80f) (leaf 0xe21b41882d)) (.fork (leaf 0x1b22644a889) (leaf 0x1696cb29a))) (.fork (.fork (leaf 0xbe16c2981b) (leaf 0xf6de625a)) (leaf 0x360680c918c31044048))) (.fork (.fork (.fork (leaf 0xf60fc1d82b) (leaf 0xce595242)) (leaf 0x1762dc598a3)) (.fork (.fork (leaf 0xfa1d432835) (leaf 0x13a8c4)) (leaf 0x1fe3bc6786f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 17, 65] (by decide)),(bitC h 58 1 4 (by decide))⟩,⟨(bitC h 60 0 4 (by decide)),(inc h 35 6 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 15] (by decide)),(prev h 11 4 (by decide))⟩,(up h 92 [91, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 23, 27] (by decide)),(cycle h [82, 84, 86, 88] (by decide))⟩,⟨(up h 78 [74, 94, 14] (by decide)),(inc h 60 7 (by decide))⟩⟩,⟨⟨(up h 48 [46, 44, 16] (by decide)),(inc h 23 2 (by decide))⟩,(up h 105 [106, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [9, 27, 75] (by decide)),(row h 48 1 [49, 50, 52, 56, 32, 16] (by decide))⟩,⟨(up h 74 [76, 78, 66] (by decide)),(inc h 45 6 (by decide))⟩⟩,⟨⟨(up h 40 [38, 48, 56] (by decide)),(inc h 17 3 (by decide))⟩,(up h 96 [94, 80, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [27, 29, 17] (by decide)),(prev h 4 6 (by decide))⟩,(up h 85 [86, 117, 21] (by decide))⟩,⟨⟨(up h 54 [50, 62, 22] (by decide)),(inc h 29 3 (by decide))⟩,(up h 116 [115, 124, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [8, 14, 22] (by decide)),(low h 127 [128, 123, 119, 111, 95, 63] (by decide))⟩,⟨(up h 67 [71, 75, 83] (by decide)),(pinD h 39 1 (by decide))⟩⟩,⟨⟨(up h 34 [36, 50, 2] (by decide)),(prev h 13 7 (by decide))⟩,(up h 94 [93, 90, 78] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 6, 54] (by decide)),(prev h 1 4 (by decide))⟩,(up h 83 [84, 81, 91] (by decide))⟩,⟨⟨(up h 52 [51, 56, 36] (by decide)),(prev h 26 3 (by decide))⟩,(up h 109 [111, 105, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 7, 47] (by decide)),(cycle h [22, 24, 54, 56] (by decide))⟩,⟨(up h 76 [74, 68, 108] (by decide)),(inc h 52 7 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 13] (by decide)),(inc h 20 2 (by decide))⟩,(low h 100 [99, 98, 104, 108, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 21, 61] (by decide)),(inc h 8 5 (by decide))⟩,(up h 89 [91, 93, 81] (by decide))⟩,⟨⟨(up h 58 [62, 50, 26] (by decide)),(pinD h 33 1 (by decide))⟩,(up h 119 [127, 103, 55] (by decide))⟩⟩⟩⟩⟩
private def stRLRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x10e05c07807) (leaf 0x3e47b0f41d03605c078)) (.fork (leaf 0x1fe1fc3d83f) (leaf 0x13e8cc))) (.fork (.fork (leaf 0x10b13f) (leaf 0xdcdb224a)) (leaf 0x17e2ec5589b))) (.fork (.fork (.fork (leaf 0x1560ec1682b) (leaf 0x2023fc7c8f7)) (.fork (leaf 0x1c22844e821) (leaf 0x2bf))) (.fork (.fork (leaf 0xda1a432863) (leaf 0x1328b4)) (leaf 0x1ae34c63897)))) (.fork (.fork (.fork (.fork (leaf 0x13616c1d81b) (leaf 0x720d40c815)) (.fork (leaf 0x1ae2644b887) (leaf 0x15b6af55c))) (.fork (.fork (leaf 0xee17c2b853) (leaf 0xf1ddc3b6)) (leaf 0x19231442845))) (.fork (.fork (.fork (leaf 0x16e0e41b817) (leaf 0xc758730c)) (leaf 0x1622bc5588f)) (.fork (.fork (leaf 0x108a0f) (leaf 0x11de34270)) (leaf 0x1e23b4758cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0b813) (leaf 0x5d03a)) (.fork (leaf 0x19a27446885) (leaf 0x145683286))) (.fork (.fork (leaf 0x320340580a012423008) (leaf 0xe6dc638a)) (leaf 0x17e2ec5b89f))) (.fork (.fork (.fork (leaf 0xe20c41782d) (leaf 0xbad6e238)) (leaf 0x1d22a453889)) (.fork (.fork (leaf 0xde1ac3182b) (leaf 0x13583a)) (leaf 0x1fe37c6d85f)))) (.fork (.fork (.fork (.fork (leaf 0xc60cc15823) (leaf 0x1ca38c32863)) (.fork (leaf 0x1762744d88b) (leaf 0x1776e72a2))) (.fork (.fork (leaf 0xfe1842f857) (leaf 0xfbdf025c)) (leaf 0x3b06e0d019a3286204c))) (.fork (.fork (.fork (leaf 0xfa0f41d835) (leaf 0xd3da0246)) (leaf 0x1ee2fc5b897)) (.fork (.fork (leaf 0x1f21e434839) (leaf 0x128e4a276)) (leaf 0x1f23d4728b5))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRLRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRLRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [7, 11, 67] (by decide)),(low h 124 [123, 122, 116, 108, 92, 60] (by decide))⟩,⟨(up h 63 [61, 31, 127] (by decide)),(pinD h 37 1 (by decide))⟩⟩,⟨⟨(bitC h 30 0 5 (by decide)),(inc h 12 6 (by decide))⟩,(up h 93 [95, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 85] (by decide)),(cycle h [123, 124, 127, 128] (by decide))⟩,⟨(up h 80 [78, 112, 16] (by decide)),(start h 7 (by decide))⟩⟩,⟨⟨(up h 50 [49, 52, 54] (by decide)),(pinD h 25 1 (by decide))⟩,(up h 107 [105, 99, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [29, 45, 77] (by decide)),(cycle h [10, 12, 26, 28] (by decide))⟩,⟨(up h 75 [76, 67, 107] (by decide)),(prev h 48 7 (by decide))⟩⟩,⟨⟨(up h 43 [41, 47, 59] (by decide)),(prev h 18 6 (by decide))⟩,(up h 98 [100, 66, 34] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 11, 91] (by decide)),(prev h 6 5 (by decide))⟩,(up h 87 [88, 85, 71] (by decide))⟩,⟨⟨(conC h 3 (by decide)),(inc h 31 3 (by decide))⟩,(up h 118 [117, 120, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [11, 13, 41] (by decide)),(filled h 28 (by decide))⟩,⟨(up h 70 [66, 78, 102] (by decide)),(inc h 42 5 (by decide))⟩⟩,⟨⟨(low h 36 [35, 40, 44, 52, 4, 100] (by decide)),(prev h 15 5 (by decide))⟩,(up h 95 [93, 91, 79] (by decide))⟩⟩,⟨⟨⟨(up h 24 [23, 22, 56] (by decide)),(inc h 3 1 (by decide))⟩,(up h 84 [83, 68, 116] (by decide))⟩,⟨⟨(up h 53 [55, 49, 21] (by decide)),(pinD h 28 0 (by decide))⟩,(up h 111 [109, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [21, 25, 49] (by decide)),(cycle h [49, 50, 113, 114] (by decide))⟩,⟨(up h 77 [78, 69, 93] (by decide)),(inc h 56 7 (by decide))⟩⟩,⟨⟨(up h 47 [48, 43, 63] (by decide)),(inc h 21 5 (by decide))⟩,(low h 102 [101, 104, 98, 110, 118, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 62] (by decide)),(inc h 10 2 (by decide))⟩,(up h 91 [95, 75, 123] (by decide))⟩,⟨⟨(up h 60 [52, 28, 124] (by decide)),(inc h 34 4 (by decide))⟩,(up h 122 [124, 114, 90] (by decide))⟩⟩⟩⟩⟩
private def stRRLLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0xd2) (leaf 0x1fe3e47b8d7)) (.fork (leaf 0x1f61fc3e87b) (leaf 0x12a64d276))) (.fork (.fork (leaf 0xfa1041e835) (leaf 0xd55a3344)) (leaf 0x3d85f0b816e2c84b036))) (.fork (.fork (.fork (leaf 0x6a0b414825) (leaf 0x1722a44c889)) (.fork (leaf 0x1b62ec4d81b) (leaf 0x1538f6))) (.fork (.fork (leaf 0x2bc3783f05f0b41582701e) (leaf 0x12f82e)) (leaf 0x1e2344678cd)))) (.fork (.fork (.fork (.fork (leaf 0x6a05409805) (leaf 0x73)) (.fork (leaf 0x340580a012223044010) (leaf 0x14968b288))) (.fork (.fork (leaf 0x3303605c0a01342500c) (leaf 0x1298a2)) (leaf 0x1fe2fc5b83f))) (.fork (.fork (.fork (leaf 0x1621c418829) (leaf 0xbcd722e2)) (leaf 0x3a05c0b015229044028)) (.fork (.fork (leaf 0xda1ac2682d) (leaf 0x113e2043e)) (leaf 0x1d639c71863))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x104109) (leaf 0x2023fc7d87f)) (.fork (leaf 0x3f84007f0f41d83703e) (leaf 0x1346614c0))) (.fork (.fork (leaf 0x820f41c821) (leaf 0xde5b524c)) (leaf 0x3e85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0x10312b) (leaf 0xb1d5c2b6)) (leaf 0x15a2a4528a3)) (.fork (.fork (leaf 0xee1a433863) (leaf 0x109e0c264)) (leaf 0x1b235464899)))) (.fork (.fork (.fork (.fork (leaf 0xba0840e80d) (leaf 0x13a26c0e81b)) (.fork (leaf 0x115197) (leaf 0x14b8e6))) (.fork (.fork (leaf 0xf21842c857) (leaf 0xf45e1258)) (leaf 0x19e32463847))) (.fork (.fork (.fork (leaf 0xf20e41b835) (leaf 0xc9d8c240)) (leaf 0x1622b454891)) (.fork (.fork (leaf 0x3c0400710dc1a028030) (leaf 0x11fe38270)) (leaf 0x1e23bc758af))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLL :=
  ⟨⟨⟨⟨⟨⟨(pinC h 40 1 (by decide)),(up h 123 [124, 127, 107] (by decide))⟩,⟨(up h 61 [62, 63, 125] (by decide)),(inc h 34 7 (by decide))⟩⟩,⟨⟨(up h 30 [32, 26, 62] (by decide)),(prev h 10 5 (by decide))⟩,(low h 91 [92, 89, 95, 75, 123, 27] (by decide))⟩⟩,⟨⟨⟨(up h 18 [20, 22, 26] (by decide)),(cycle h [68, 76, 84, 92] (by decide))⟩,⟨(up h 77 [93, 109, 13] (by decide)),(pinD h 58 1 (by decide))⟩⟩,⟨⟨(low h 47 [45, 43, 39, 63, 15, 111] (by decide)),(pinD h 22 0 (by decide))⟩,(up h 104 [103, 102, 120] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [9, 2, 26] (by decide)),(forced h 56 0 (by decide))⟩,⟨(low h 72 [70, 68, 80, 88, 104, 8] (by decide)),(inc h 43 6 (by decide))⟩⟩,⟨⟨(low h 38 [37, 40, 46, 54, 6, 102] (by decide)),(pinD h 16 1 (by decide))⟩,(up h 95 [91, 127, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [20, 56, 88] (by decide)),(prev h 3 5 (by decide))⟩,(low h 84 [82, 88, 92, 68, 116, 20] (by decide))⟩,⟨⟨(up h 54 [53, 38, 22] (by decide)),(prev h 28 4 (by decide))⟩,(up h 113 [115, 117, 49] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(bitC h 3 0 1 (by decide)),(up h 127 [128, 125, 63] (by decide))⟩,⟨(low h 63 [64, 61, 59, 55, 31, 127] (by decide)),(prev h 37 6 (by decide))⟩⟩,⟨⟨(up h 32 [30, 28, 16] (by decide)),(inc h 13 2 (by decide))⟩,(low h 93 [94, 89, 85, 77, 125, 29] (by decide))⟩⟩,⟨⟨⟨(bitC h 20 0 1 (by decide)),(prev h 0 4 (by decide))⟩,(up h 82 [81, 84, 86] (by decide))⟩,⟨⟨(up h 51 [52, 49, 59] (by decide)),(inc h 25 5 (by decide))⟩,(up h 108 [106, 100, 76] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [16, 6, 46] (by decide)),(cycle h [13, 14, 77, 78] (by decide))⟩,⟨(bitC h 10 1 4 (by decide)),(pinD h 50 1 (by decide))⟩⟩,⟨⟨(up h 44 [43, 48, 60] (by decide)),(inc h 19 4 (by decide))⟩,(up h 99 [100, 103, 35] (by decide))⟩⟩,⟨⟨⟨(up h 28 [27, 26, 60] (by decide)),(inc h 7 3 (by decide))⟩,(up h 88 [86, 84, 72] (by decide))⟩,⟨⟨(low h 56 [55, 52, 64, 40, 24, 120] (by decide)),(inc h 31 7 (by decide))⟩,(up h 119 [120, 117, 87] (by decide))⟩⟩⟩⟩⟩
private def stRRLLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2a03404805) (leaf 0x1f23dc748d9)) (.fork (leaf 0x3f04007d0f41d02e03c) (leaf 0x12f65727a))) (.fork (.fork (leaf 0xfe1041f81f) (leaf 0xd9dac356)) (leaf 0x1f23045c8a9))) (.fork (.fork (.fork (leaf 0xd20e414809) (leaf 0x1f23dc5c8b7)) (.fork (leaf 0x2f05009d1342504601c) (leaf 0x18c7112ae))) (.fork (.fork (leaf 0x380400610b816028020) (leaf 0x131832)) (leaf 0x1ba354698c5)))) (.fork (.fork (.fork (.fork (leaf 0x1321641c819) (leaf 0x5a09406805)) (.fork (leaf 0x13225442815) (leaf 0x153ea053e))) (.fork (.fork (leaf 0x1a615429813) (leaf 0x12b826)) (leaf 0x400608be1702c050040))) (.fork (.fork (.fork (leaf 0xea0e41a825) (leaf 0xc2d7e23c)) (leaf 0x1622b45582d)) (.fork (.fork (leaf 0xfe1c437867) (leaf 0x1378be)) (leaf 0x1e23a4648a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x2182302601c02003405004) (leaf 0x2023fc7c8e1)) (.fork (leaf 0x1922a444885) (leaf 0x13e6754e8))) (.fork (.fork (leaf 0xce13c24847) (leaf 0xe35bf24e)) (leaf 0x17a2d45689d))) (.fork (.fork (.fork (leaf 0x2b03603005a0a81200c) (leaf 0xb7567236)) (leaf 0x1ce2a453827)) (.fork (.fork (leaf 0xf21c434849) (leaf 0x10de14426)) (leaf 0x1c23746d89d)))) (.fork (.fork (.fork (.fork (leaf 0xc20840e811) (leaf 0x820fc1c837)) (.fork (leaf 0x3605c0a01322584a018) (leaf 0x14f8ee))) (.fork (.fork (leaf 0xfa1842e84d) (leaf 0xf85e93d0)) (leaf 0x1b63346584b))) (.fork (.fork (.fork (leaf 0x1761ec1d82b) (leaf 0xd0d9a244)) (leaf 0x1ea2f45a835)) (.fork (.fork (leaf 0x1ee1fc3c877) (leaf 0x125e44274)) (leaf 0x2023c4768b1))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLLR :=
  ⟨⟨⟨⟨⟨⟨(up h 2 [4, 6, 10] (by decide)),(up h 124 [123, 116, 108] (by decide))⟩,⟨(low h 62 [61, 64, 58, 46, 30, 126] (by decide)),(inc h 36 3 (by decide))⟩⟩,⟨⟨(up h 31 [32, 15, 63] (by decide)),(prev h 11 7 (by decide))⟩,(up h 92 [96, 84, 124] (by decide))⟩⟩,⟨⟨⟨(up h 20 [28, 4, 52] (by decide)),(cycle h [91, 92, 123, 124] (by decide))⟩,⟨(low h 78 [77, 80, 74, 70, 94, 14] (by decide)),(inc h 62 7 (by decide))⟩⟩,⟨⟨(low h 48 [46, 44, 40, 64, 16, 112] (by decide)),(pinD h 24 0 (by decide))⟩,(up h 106 [105, 110, 98] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 12 [28, 44, 76] (by decide)),(cycle h [2, 6, 18, 22] (by decide))⟩,⟨(up h 74 [76, 66, 10] (by decide)),(prev h 46 6 (by decide))⟩⟩,⟨⟨(up h 41 [42, 9, 105] (by decide)),(pinD h 18 0 (by decide))⟩,(low h 96 [95, 92, 88, 80, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 18, 58] (by decide)),(inc h 5 3 (by decide))⟩,(up h 86 [85, 88, 22] (by decide))⟩,⟨⟨(up h 55 [56, 51, 63] (by decide)),(pinD h 30 1 (by decide))⟩,(up h 116 [120, 100, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(low h 6 [5, 8, 2, 14, 38, 70] (by decide)),(up h 128 [127, 124, 112] (by decide))⟩,⟨(up h 68 [66, 84, 100] (by decide)),(prev h 40 5 (by decide))⟩⟩,⟨⟨(up h 35 [36, 39, 51] (by decide)),(inc h 14 5 (by decide))⟩,(up h 94 [90, 86, 78] (by decide))⟩⟩,⟨⟨⟨(low h 22 [21, 24, 18, 6, 54, 86] (by decide)),(inc h 2 1 (by decide))⟩,(up h 83 [84, 115, 19] (by decide))⟩,⟨⟨(up h 52 [56, 60, 36] (by decide)),(prev h 26 6 (by decide))⟩,(up h 110 [109, 112, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [14, 8, 48] (by decide)),(cycle h [27, 28, 31, 32] (by decide))⟩,⟨(low h 76 [75, 74, 80, 92, 108, 12] (by decide)),(pinD h 54 1 (by decide))⟩⟩,⟨⟨(up h 46 [48, 38, 62] (by decide)),(prev h 20 5 (by decide))⟩,(up h 101 [102, 109, 37] (by decide))⟩⟩,⟨⟨⟨(up h 29 [21, 61, 93] (by decide)),(inc h 9 3 (by decide))⟩,(up h 90 [94, 122, 26] (by decide))⟩,⟨⟨(up h 59 [60, 63, 123] (by decide)),(inc h 33 5 (by decide))⟩,(up h 120 [118, 128, 88] (by decide))⟩⟩⟩⟩⟩
private def stRRLRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c02803) (leaf 0x3ec3f87b8f21cc3585b076)) (.fork (leaf 0x104a07) (leaf 0x12ce52278))) (.fork (.fork (leaf 0x820fc1d837) (leaf 0xd7da834e)) (leaf 0x1f23045c8b7))) (.fork (.fork (.fork (leaf 0xce0dc14827) (leaf 0x17a2ec4e89b)) (.fork (leaf 0x17a2844e81d) (leaf 0x1558fa))) (.fork (.fork (leaf 0xc217c28821) (leaf 0x130830)) (leaf 0x1ae35469853)))) (.fork (.fork (.fork (.fork (leaf 0xae0dc0c817) (leaf 0x790da1ac35061092)) (.fork (leaf 0x13225449885) (leaf 0x1468dc))) (.fork (.fork (leaf 0xc214426849) (leaf 0x12a8a4)) (leaf 0x2023045e8b1))) (.fork (.fork (.fork (leaf 0x1660ec1a833) (leaf 0xbfd7823a)) (leaf 0x1d62ec568ab)) (.fork (.fork (leaf 0x1da1c43682d) (leaf 0x1368bc)) (leaf 0x1ee39c718a7))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x5a0740680b) (leaf 0x1fe3dc5f87f)) (.fork (leaf 0x2904a08c11021441004) (leaf 0x13866927e))) (.fork (.fork (leaf 0xca15424845) (leaf 0xe05b9370)) (leaf 0x1822f45d83d))) (.fork (.fork (.fork (leaf 0x15a0c416825) (leaf 0xb45612c0)) (leaf 0x1ca2d4548a5)) (.fork (.fork (leaf 0x3983b06e0d019c23026) (leaf 0x10be10266)) (leaf 0x1ba36c6989b)))) (.fork (.fork (.fork (.fork (leaf 0x4207c0b80f) (leaf 0x7a0ec1682b)) (.fork (leaf 0x1b22644b819) (leaf 0x14d8ea))) (.fork (.fork (leaf 0xbe16c2984b) (leaf 0x12d82a)) (leaf 0x3a06c0d019231844048))) (.fork (.fork (.fork (leaf 0xf20e41a819) (leaf 0xcd593242)) (leaf 0x16e2d459893)) (.fork (.fork (leaf 0xf21d42a835) (leaf 0x12363f272)) (leaf 0x1fe3bc7586f))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 9, 17] (by decide)),(low h 123 [121, 127, 115, 107, 91, 59] (by decide))⟩,⟨(conC h 1 (by decide)),(inc h 35 5 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 27] (by decide)),(prev h 11 3 (by decide))⟩,(up h 92 [91, 96, 124] (by decide))⟩⟩,⟨⟨⟨(up h 19 [20, 27, 51] (by decide)),(cycle h [77, 78, 93, 94] (by decide))⟩,⟨(up h 78 [80, 94, 14] (by decide)),(pinD h 60 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 40, 16] (by decide)),(pinD h 23 0 (by decide))⟩,(up h 105 [106, 107, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [12, 27, 43] (by decide)),(row h 40 1 [41, 42, 44, 32, 56, 8] (by decide))⟩,⟨(up h 74 [73, 76, 66] (by decide)),(pinD h 45 1 (by decide))⟩⟩,⟨⟨(up h 40 [38, 36, 48] (by decide)),(pinD h 17 1 (by decide))⟩,(up h 96 [94, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 29, 89] (by decide)),(inc h 4 4 (by decide))⟩,(up h 85 [86, 93, 117] (by decide))⟩,⟨⟨(up h 54 [56, 22, 118] (by decide)),(pinD h 29 1 (by decide))⟩,(up h 115 [113, 123, 83] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [5, 14, 22] (by decide)),(up h 127 [123, 95, 63] (by decide))⟩,⟨(low h 66 [65, 68, 70, 74, 82, 2] (by decide)),(inc h 38 7 (by decide))⟩⟩,⟨⟨(up h 34 [36, 42, 50] (by decide)),(prev h 13 6 (by decide))⟩,(up h 94 [93, 96, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [24, 18, 86] (by decide)),(prev h 1 2 (by decide))⟩,(up h 82 [84, 90, 114] (by decide))⟩,⟨⟨(low h 51 [52, 55, 59, 35, 19, 115] (by decide)),(inc h 26 2 (by decide))⟩,(up h 109 [110, 105, 77] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [16, 11, 7] (by decide)),(cycle h [21, 22, 29, 30] (by decide))⟩,⟨(up h 76 [75, 108, 12] (by decide)),(pinD h 52 1 (by decide))⟩⟩,⟨⟨(up h 45 [47, 41, 37] (by decide)),(pinD h 20 0 (by decide))⟩,(low h 100 [99, 104, 108, 116, 68, 36] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 12, 60] (by decide)),(inc h 8 3 (by decide))⟩,(up h 89 [90, 91, 73] (by decide))⟩,⟨⟨(up h 58 [60, 42, 26] (by decide)),(inc h 32 7 (by decide))⟩,(up h 119 [117, 127, 55] (by decide))⟩⟩⟩⟩⟩
private def stRRLRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2e03c04807) (leaf 0x4007c8f41d03605c078)) (.fork (leaf 0x1fe1fc3d86f) (leaf 0x13165b4b4))) (.fork (.fork (leaf 0x27c2f83f04007e0e81701e) (leaf 0xdc5b124a)) (leaf 0x17a2ec5983b))) (.fork (.fork (.fork (leaf 0x760b41580b) (leaf 0x2023e4788e9)) (.fork (leaf 0x1422744c821) (leaf 0x2bb))) (.fork (.fork (leaf 0x1c619c31823) (leaf 0x106e06262)) (leaf 0x1be35c69897)))) (.fork (.fork (.fork (.fork (leaf 0x1360ec0f81b) (leaf 0x3a06c0a813)) (.fork (leaf 0x1ae27c4c897) (leaf 0x157ea854e))) (.fork (.fork (leaf 0xb215c29847) (leaf 0xf15db3b4)) (leaf 0x19a32462885))) (.fork (.fork (.fork (leaf 0x720dc13817) (leaf 0xc6585308)) (leaf 0x1da2f45682d)) (.fork (.fork (leaf 0x2dc3b83f06f0d41982702e) (leaf 0x1388c0)) (leaf 0x1d638c658ab))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c0a813) (leaf 0x4e01c)) (.fork (leaf 0x19a2744888d) (leaf 0x143856))) (.fork (.fork (leaf 0x18e15c23807) (leaf 0xe65c5250)) (leaf 0x1fe3045f8af))) (.fork (.fork (.fork (leaf 0xde0bc1380f) (leaf 0x11c808)) (leaf 0x1622a453889)) (.fork (.fork (leaf 0xda1ac3182b) (leaf 0x11161b268)) (leaf 0x1fe3846f85f)))) (.fork (.fork (.fork (.fork (leaf 0xc60ac13823) (leaf 0x1ae34c2b853)) (.fork (leaf 0x1762744d893) (leaf 0x151872))) (.fork (.fork (leaf 0x1be1842f85b) (leaf 0xfb5ef25c)) (leaf 0x3b0680cd1943104604c))) (.fork (.fork (.fork (leaf 0x7a0ec1a82d) (leaf 0x123816)) (leaf 0x1ee2dc59897)) (.fork (.fork (leaf 0x1f21e43a859) (leaf 0x128649276)) (leaf 0x1e234458871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRLRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRLRR :=
  ⟨⟨⟨⟨⟨⟨(up h 3 [4, 7, 11] (by decide)),(low h 124 [122, 128, 116, 108, 92, 60] (by decide))⟩,⟨(up h 63 [61, 55, 127] (by decide)),(prev h 36 7 (by decide))⟩⟩,⟨⟨(low h 31 [32, 29, 23, 15, 63, 95] (by decide)),(inc h 12 5 (by decide))⟩,(up h 93 [94, 89, 29] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 29, 5] (by decide)),(cycle h [116, 120, 124, 128] (by decide))⟩,⟨(up h 80 [78, 76, 16] (by decide)),(start h 5 (by decide))⟩⟩,⟨⟨(up h 49 [51, 17, 113] (by decide)),(inc h 24 6 (by decide))⟩,(up h 107 [105, 111, 75] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [15, 29, 77] (by decide)),(cycle h [9, 10, 13, 14] (by decide))⟩,⟨(up h 75 [76, 79, 107] (by decide)),(prev h 47 7 (by decide))⟩⟩,⟨⟨(up h 43 [44, 41, 35] (by decide)),(prev h 18 5 (by decide))⟩,(up h 98 [100, 102, 66] (by decide))⟩⟩,⟨⟨⟨(up h 27 [28, 19, 11] (by decide)),(prev h 6 3 (by decide))⟩,(up h 86 [94, 118, 22] (by decide))⟩,⟨⟨(low h 55 [53, 51, 63, 39, 23, 119] (by decide)),(pinD h 31 1 (by decide))⟩,(up h 117 [113, 101, 85] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [10, 13, 41] (by decide)),(filled h 13 (by decide))⟩,⟨(up h 70 [72, 78, 102] (by decide)),(pinD h 42 0 (by decide))⟩⟩,⟨⟨(up h 35 [43, 3, 99] (by decide)),(inc h 15 4 (by decide))⟩,(up h 95 [96, 87, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [19, 7, 55] (by decide)),(pinD h 3 0 (by decide))⟩,(up h 84 [83, 88, 68] (by decide))⟩,⟨⟨(up h 53 [54, 49, 21] (by decide)),(inc h 27 6 (by decide))⟩,(up h 111 [112, 127, 47] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 17 [19, 21, 49] (by decide)),(cycle h [41, 43, 105, 107] (by decide))⟩,⟨(up h 77 [78, 73, 93] (by decide)),(pinD h 56 0 (by decide))⟩⟩,⟨⟨(up h 47 [48, 45, 111] (by decide)),(inc h 21 4 (by decide))⟩,(low h 102 [101, 104, 98, 118, 70, 38] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 26, 22] (by decide)),(pinD h 10 0 (by decide))⟩,(up h 91 [89, 75, 123] (by decide))⟩,⟨⟨(up h 60 [58, 44, 124] (by decide)),(inc h 34 3 (by decide))⟩,(up h 120 [104, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRRLL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4601c02803) (leaf 0x1f23dc6b8b7)) (.fork (leaf 0xfe1ec3583b) (leaf 0x12be50278))) (.fork (.fork (leaf 0xfa0f41a82d) (leaf 0xd65a5348)) (leaf 0x1722dc5a899))) (.fork (.fork (.fork (leaf 0x14a0d416825) (leaf 0x1422744c895)) (.fork (leaf 0x17a2744d895) (leaf 0x1548f8))) (.fork (.fork (leaf 0xc217c2e851) (leaf 0xfedf625e)) (leaf 0x1c234466851)))) (.fork (.fork (.fork (.fork (leaf 0x12a0740a805) (leaf 0x7f07e)) (.fork (leaf 0x1a625c49883) (leaf 0x14c69128a))) (.fork (.fork (leaf 0xde13c2380f) (leaf 0xea5cd252)) (leaf 0x2023045f8b1))) (.fork (.fork (.fork (leaf 0x6e0d419813) (leaf 0x11d88a)) (leaf 0x3a05c0b015229852028)) (.fork (.fork (leaf 0xfa1c43684d) (leaf 0x114e22442)) (leaf 0x1ea394718a5))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x11603c0680b) (leaf 0x2023fc5f87f)) (.fork (leaf 0x18a29442883) (leaf 0x13f8ce))) (.fork (.fork (leaf 0x3004004107c0f018020) (leaf 0xdf5b736c)) (leaf 0x2f85e0bb1642a84d03a))) (.fork (.fork (.fork (leaf 0xda0b415825) (leaf 0x11a804)) (leaf 0x16a2b4548a5)) (.fork (.fork (leaf 0xde19c31847) (leaf 0x10ae0e264)) (leaf 0x1b23244c859)))) (.fork (.fork (.fork (.fork (leaf 0x2702e03c0400740d00c) (leaf 0x720d414825)) (.fork (leaf 0x13225c4a819) (leaf 0x14c8e8))) (.fork (.fork (leaf 0xf21842c849) (leaf 0xf55e3258)) (leaf 0x1d2364648c5))) (.fork (.fork (.fork (leaf 0xf21041c835) (leaf 0xcbd90240)) (leaf 0x1822c454831)) (.fork (.fork (leaf 0x2003886e0d81a028030) (leaf 0x12163b272)) (leaf 0x1fe3c4778cf))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [2, 3, 17] (by decide)),(up h 123 [124, 107, 91] (by decide))⟩,⟨(up h 61 [63, 53, 29] (by decide)),(inc h 35 3 (by decide))⟩⟩,⟨⟨(up h 30 [26, 22, 62] (by decide)),(prev h 10 7 (by decide))⟩,(up h 92 [91, 90, 76] (by decide))⟩⟩,⟨⟨⟨(up h 18 [22, 26, 82] (by decide)),(cycle h [74, 76, 78, 80] (by decide))⟩,⟨(up h 78 [77, 74, 94] (by decide)),(pinD h 59 1 (by decide))⟩⟩,⟨⟨(up h 48 [47, 46, 40] (by decide)),(inc h 22 4 (by decide))⟩,(up h 104 [102, 112, 40] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 10 [14, 2, 74] (by decide)),(filled h 62 (by decide))⟩,⟨(up h 73 [75, 65, 105] (by decide)),(inc h 44 5 (by decide))⟩⟩,⟨⟨(up h 39 [35, 55, 7] (by decide)),(inc h 16 5 (by decide))⟩,(up h 96 [95, 88, 128] (by decide))⟩⟩,⟨⟨⟨(up h 25 [26, 27, 9] (by decide)),(pinD h 4 1 (by decide))⟩,(low h 84 [83, 82, 88, 92, 116, 20] (by decide))⟩,⟨⟨(up h 54 [56, 62, 38] (by decide)),(prev h 28 6 (by decide))⟩,(up h 114 [113, 122, 82] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 5 [6, 7, 69] (by decide)),(up h 127 [128, 95, 63] (by decide))⟩,⟨(up h 66 [65, 82, 98] (by decide)),(pinD h 38 1 (by decide))⟩⟩,⟨⟨(low h 32 [31, 30, 24, 16, 64, 96] (by decide)),(prev h 13 4 (by decide))⟩,(low h 93 [94, 95, 89, 85, 77, 29] (by decide))⟩⟩,⟨⟨⟨(up h 22 [21, 18, 54] (by decide)),(pinD h 1 0 (by decide))⟩,(up h 82 [84, 86, 90] (by decide))⟩,⟨⟨(up h 51 [49, 55, 35] (by decide)),(inc h 25 7 (by decide))⟩,(up h 108 [100, 76, 44] (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 14 [13, 16, 6, 30, 46, 78] (by decide)),(cycle h [18, 20, 26, 28] (by decide))⟩,⟨(up h 76 [75, 74, 12] (by decide)),(pinD h 51 1 (by decide))⟩⟩,⟨⟨(up h 44 [48, 36, 60] (by decide)),(inc h 19 6 (by decide))⟩,(up h 100 [98, 108, 116] (by decide))⟩⟩,⟨⟨⟨(up h 28 [26, 32, 60] (by decide)),(inc h 7 7 (by decide))⟩,(up h 88 [84, 96, 24] (by decide))⟩,⟨⟨(low h 56 [55, 54, 52, 64, 40, 24] (by decide)),(inc h 32 3 (by decide))⟩,(up h 119 [120, 127, 103] (by decide))⟩⟩⟩⟩⟩
private def stRRRLR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x2102202402803002802) (leaf 0x2023e4748d9)) (.fork (leaf 0xfe1ec3b86f) (leaf 0x1306594b0))) (.fork (.fork (leaf 0xfe0fc1d82f) (leaf 0xdb5af24a)) (leaf 0x1f22e44c839))) (.fork (.fork (.fork (leaf 0x1560bc1682b) (leaf 0x2023fc608bf)) (.fork (leaf 0x14227c4e899) (leaf 0x2b3))) (.fork (.fork (leaf 0x380400610bc1702c050) (leaf 0x105603404)) (leaf 0x1ea35469895)))) (.fork (.fork (.fork (.fork (leaf 0x760740d80b) (leaf 0x12223c0880f)) (.fork (leaf 0x13225c49887) (leaf 0x156ea6290))) (.fork (.fork (leaf 0xb215429815) (leaf 0xf05d93b0)) (leaf 0x3045f0bc1702c050040))) (.fork (.fork (.fork (leaf 0x16a1d41c835) (leaf 0xc458123c)) (leaf 0x1da2c45682d)) (.fork (.fork (leaf 0xfe1c43784f) (leaf 0x11b62f26e)) (leaf 0x1de3b4758e3))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x620440780d) (leaf 0x2023e4788e1)) (.fork (leaf 0x1922a44c889) (leaf 0x1428d4))) (.fork (.fork (leaf 0x18e15c24847) (leaf 0x1288a0)) (leaf 0x1fe3045f8bb))) (.fork (.fork (.fork (leaf 0xde0c41780f) (leaf 0xb8d6a2d2)) (leaf 0x1131a7)) (.fork (.fork (leaf 0x1d21c434849) (leaf 0x10f617268)) (leaf 0x1ba3546689d)))) (.fork (.fork (.fork (.fork (leaf 0xc210410819) (leaf 0xc216428849)) (.fork (leaf 0x13e2744d893) (leaf 0x1508f0))) (.fork (.fork (leaf 0xfa1742681d) (leaf 0x12e8ac)) (leaf 0x1ba344668cb))) (.fork (.fork (.fork (leaf 0x2e83d03e0780ec1901a) (leaf 0xd259d244)) (leaf 0x3d05e0b816a2c852094)) (.fork (.fork (leaf 0x1ee1fc3b837) (leaf 0x126e4648a)) (leaf 0x1e23a458871))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRLR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRLR :=
  ⟨⟨⟨⟨⟨⟨(low h 2 [1, 6, 10, 18, 34, 66] (by decide)),(up h 124 [128, 116, 108] (by decide))⟩,⟨(up h 63 [61, 59, 55] (by decide)),(prev h 36 5 (by decide))⟩⟩,⟨⟨(up h 31 [29, 23, 63] (by decide)),(inc h 12 3 (by decide))⟩,(up h 92 [76, 124, 28] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 23, 85] (by decide)),(cycle h [95, 96, 127, 128] (by decide))⟩,⟨(up h 80 [79, 78, 76] (by decide)),(start h 1 (by decide))⟩⟩,⟨⟨(low h 48 [47, 46, 44, 40, 64, 112] (by decide)),(prev h 24 3 (by decide))⟩,(up h 106 [105, 122, 74] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 13 [14, 5, 29] (by decide)),(cycle h [7, 8, 71, 72] (by decide))⟩,⟨(up h 75 [76, 73, 67] (by decide)),(inc h 47 5 (by decide))⟩⟩,⟨⟨(up h 42 [41, 44, 10] (by decide)),(prev h 18 3 (by decide))⟩,(low h 96 [95, 94, 92, 88, 80, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [28, 58, 90] (by decide)),(inc h 5 6 (by decide))⟩,(up h 86 [88, 118, 22] (by decide))⟩,⟨⟨(up h 55 [56, 63, 39] (by decide)),(inc h 30 5 (by decide))⟩,(up h 117 [118, 119, 113] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 8 [7, 6, 24] (by decide)),(up h 128 [124, 120, 112] (by decide))⟩,⟨(up h 68 [76, 84, 100] (by decide)),(pinD h 41 1 (by decide))⟩⟩,⟨⟨(up h 35 [36, 43, 99] (by decide)),(pinD h 15 1 (by decide))⟩,(up h 95 [96, 93, 127] (by decide))⟩⟩,⟨⟨⟨(up h 23 [24, 7, 55] (by decide)),(prev h 2 4 (by decide))⟩,(bitC h 18 1 3 (by decide))⟩,⟨⟨(up h 52 [56, 36, 116] (by decide)),(inc h 27 2 (by decide))⟩,(up h 110 [106, 102, 78] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 16 [12, 32, 48] (by decide)),(cycle h [36, 40, 44, 48] (by decide))⟩,⟨(up h 77 [78, 79, 73] (by decide)),(pinD h 55 1 (by decide))⟩⟩,⟨⟨(up h 46 [38, 62, 14] (by decide)),(pinD h 21 1 (by decide))⟩,(up h 102 [101, 104, 110] (by decide))⟩⟩,⟨⟨⟨(low h 29 [30, 31, 25, 13, 61, 93] (by decide)),(inc h 9 6 (by decide))⟩,(low h 90 [89, 92, 94, 82, 74, 122] (by decide))⟩,⟨⟨(up h 59 [63, 27, 123] (by decide)),(prev h 33 7 (by decide))⟩,(up h 120 [116, 88, 56] (by decide))⟩⟩⟩⟩⟩
private def stRRRRL : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x4604c05803) (leaf 0x1f23dc7a8e9)) (.fork (leaf 0xfa1ec3a86d) (leaf 0x12de54278))) (.fork (.fork (leaf 0x17e1041f83b) (leaf 0xd8daa352)) (leaf 0x1822e45a8a9))) (.fork (.fork (.fork (leaf 0x14e0dc13823) (leaf 0x1822e4588a9)) (.fork (leaf 0x3705e09d1342504601c) (leaf 0x1887092ac))) (.fork (.fork (leaf 0x1c21842e851) (leaf 0x1025fd260)) (leaf 0x1ae34c49853)))) (.fork (.fork (.fork (.fork (leaf 0x12e15c1b817) (leaf 0x2a04c02803)) (.fork (leaf 0x1aa2744c895) (leaf 0x14785e))) (.fork (.fork (leaf 0xe214424811) (leaf 0xed5d3254)) (leaf 0x2023045e841))) (.fork (.fork (.fork (leaf 0xea0e41a833) (leaf 0x11e80c)) (leaf 0x1762ac5182b)) (.fork (.fork (leaf 0xfe1c43786b) (leaf 0x117e2826c)) (leaf 0x1e23a4728a9))))) (.fork (.fork (.fork (.fork (.fork (leaf 0x9a0b406805) (leaf 0x4007f8fa1ec3785f07e)) (.fork (leaf 0x15222443885) (leaf 0x13ae6e280))) (.fork (.fork (leaf 0xaa13422805) (leaf 0x12789e)) (leaf 0x17a2ec4e83d))) (.fork (.fork (.fork (leaf 0x15a1b41680d) (leaf 0xb65652c8)) (leaf 0x16e2bc548a7)) (.fork (.fork (leaf 0xf21a433849) (leaf 0x10ce12422)) (leaf 0x1f636c698cb)))) (.fork (.fork (.fork (.fork (leaf 0xbe0fc0f80f) (leaf 0x720dc1a833)) (.fork (leaf 0x1b22844c889) (leaf 0x14e8ec))) (.fork (.fork (leaf 0xc21742d81d) (leaf 0xf75e73cc)) (leaf 0x1d633c668cb))) (.fork (.fork (.fork (leaf 0x1761ec1f83b) (leaf 0xcf597242)) (leaf 0x1762dc59833)) (.fork (.fork (leaf 0x1ea1f43a835) (leaf 0x124e42274)) (leaf 0x114a27))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRL {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRL :=
  ⟨⟨⟨⟨⟨⟨(up h 1 [5, 9, 17] (by decide)),(up h 124 [123, 122, 116] (by decide))⟩,⟨(up h 62 [61, 58, 54] (by decide)),(inc h 35 7 (by decide))⟩⟩,⟨⟨(up h 31 [32, 29, 95] (by decide)),(prev h 11 5 (by decide))⟩,(up h 92 [90, 96, 84] (by decide))⟩⟩,⟨⟨⟨(up h 19 [17, 27, 83] (by decide)),(cycle h [84, 88, 92, 96] (by decide))⟩,⟨(low h 78 [77, 74, 70, 94, 110, 14] (by decide)),(inc h 61 6 (by decide))⟩⟩,⟨⟨(up h 48 [46, 40, 112] (by decide)),(inc h 23 4 (by decide))⟩,(up h 105 [107, 73, 41] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 11 [27, 43, 75] (by decide)),(cycle h [1, 2, 9, 10] (by decide))⟩,⟨(up h 74 [76, 78, 106] (by decide)),(pinD h 46 0 (by decide))⟩⟩,⟨⟨(up h 40 [36, 56, 8] (by decide)),(inc h 17 4 (by decide))⟩,(up h 96 [94, 128, 32] (by decide))⟩⟩,⟨⟨⟨(up h 26 [25, 28, 58] (by decide)),(pinD h 5 0 (by decide))⟩,(up h 85 [81, 93, 21] (by decide))⟩,⟨⟨(up h 55 [56, 53, 63] (by decide)),(inc h 29 5 (by decide))⟩,(up h 116 [114, 120, 84] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 6 [2, 22, 38] (by decide)),(low h 127 [128, 125, 123, 111, 95, 63] (by decide))⟩,⟨(up h 68 [67, 66, 84] (by decide)),(inc h 39 5 (by decide))⟩⟩,⟨⟨(up h 34 [38, 42, 2] (by decide)),(pinD h 14 1 (by decide))⟩,(up h 94 [93, 78, 30] (by decide))⟩⟩,⟨⟨⟨(up h 22 [6, 54, 86] (by decide)),(prev h 1 6 (by decide))⟩,(up h 83 [84, 87, 91] (by decide))⟩,⟨⟨(up h 52 [51, 60, 36] (by decide)),(prev h 26 4 (by decide))⟩,(up h 109 [105, 101, 125] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 15 [7, 31, 47] (by decide)),(cycle h [25, 26, 27, 28] (by decide))⟩,⟨(up h 76 [80, 68, 108] (by decide)),(pinD h 53 1 (by decide))⟩⟩,⟨⟨(up h 46 [45, 48, 14] (by decide)),(prev h 20 3 (by decide))⟩,(up h 101 [102, 103, 117] (by decide))⟩⟩,⟨⟨⟨(up h 29 [31, 61, 93] (by decide)),(inc h 8 7 (by decide))⟩,(up h 89 [91, 93, 25] (by decide))⟩,⟨⟨(up h 58 [62, 26, 122] (by decide)),(inc h 33 3 (by decide))⟩,(conC h 9 (by decide))⟩⟩⟩⟩⟩
private def stRRRRR : Replay.Store := (.fork (.fork (.fork (.fork (.fork (.fork (leaf 0x9202403805) (leaf 0x4007c8f61e83a05c078)) (.fork (leaf 0x1fe1fc3785f) (leaf 0x13365f4bc))) (.fork (.fork (leaf 0x820fc1c831) (leaf 0xdd5b324a)) (leaf 0x1762cc5589b))) (.fork (.fork (.fork (leaf 0x1561ac1682b) (leaf 0x119882)) (leaf 0x1822844c821)) (.fork (.fork (leaf 0xd219431825) (leaf 0x108e0a264)) (leaf 0x1f23846c8d7)))) (.fork (.fork (.fork (.fork (leaf 0x420740d80d) (leaf 0x13a2540e815)) (.fork (leaf 0x16e2644b817) (leaf 0x14a8e4))) (.fork (.fork (leaf 0xee15c29847) (leaf 0x12c828)) (leaf 0x1aa33462885))) (.fork (.fork (.fork (leaf 0x2d83b03e06e0c813016) (leaf 0xc8589310)) (leaf 0x1622bc568a9)) (.fork (.fork (leaf 0xe21bc28831) (leaf 0x11e635270)) (leaf 0x1e23b4728cd))))) (.fork (.fork (.fork (.fork (.fork (leaf 0xa606c09803) (leaf 0x43)) (.fork (leaf 0x19a2b446885) (leaf 0x146685286))) (.fork (.fork (leaf 0x3202c05009211822008) (leaf 0xe75c738c)) (leaf 0x17e2ec5b83f))) (.fork (.fork (.fork (leaf 0xe21041882d) (leaf 0xbbd70238)) (leaf 0x1d22c4548a5)) (.fork (.fork (leaf 0xfa1c43686b) (leaf 0x112e1e26a)) (leaf 0x116a2b)))) (.fork (.fork (.fork (.fork (leaf 0x2881902a04c09011802) (leaf 0x1d638c35863)) (.fork (leaf 0x1b62ec4e89b) (leaf 0x1528f4))) (.fork (.fork (leaf 0xfe1842f84f) (leaf 0xfc5f125c)) (leaf 0x1be3446788f))) (.fork (.fork (.fork (leaf 0xfa0f41d82d) (leaf 0xd45a1340)) (leaf 0x1ee2dc53837)) (.fork (.fork (leaf 0x3e0400790ec1d034058) (leaf 0x12964b276)) (leaf 0x1f23d45a875))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
private theorem bRRRRR {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) stRRRRR :=
  ⟨⟨⟨⟨⟨⟨(up h 4 [3, 2, 36] (by decide)),(low h 124 [123, 122, 128, 116, 92, 60] (by decide))⟩,⟨(up h 63 [55, 47, 127] (by decide)),(prev h 37 4 (by decide))⟩⟩,⟨⟨(up h 32 [31, 28, 24] (by decide)),(inc h 12 7 (by decide))⟩,(up h 93 [89, 85, 77] (by decide))⟩⟩,⟨⟨⟨(up h 21 [22, 53, 85] (by decide)),(pinD h 0 1 (by decide))⟩,(up h 80 [76, 96, 16] (by decide))⟩,⟨⟨(up h 50 [49, 52, 18] (by decide)),(inc h 25 3 (by decide))⟩,(up h 108 [107, 112, 124] (by decide))⟩⟩⟩,⟨⟨⟨⟨(up h 14 [13, 16, 6] (by decide)),(cycle h [10, 14, 74, 78] (by decide))⟩,⟨(up h 75 [76, 91, 11] (by decide)),(pinD h 49 1 (by decide))⟩⟩,⟨⟨(up h 43 [41, 35, 59] (by decide)),(pinD h 19 0 (by decide))⟩,(up h 98 [102, 106, 66] (by decide))⟩⟩,⟨⟨⟨(low h 27 [25, 31, 19, 11, 59, 91] (by decide)),(prev h 6 7 (by decide))⟩,(up h 88 [87, 86, 84] (by decide))⟩,⟨⟨(up h 56 [55, 40, 24] (by decide)),(inc h 31 4 (by decide))⟩,(up h 118 [120, 114, 102] (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(up h 9 [13, 1, 41] (by decide)),(forced h 32 0 (by decide))⟩,⟨(up h 70 [66, 86, 102] (by decide)),(inc h 42 7 (by decide))⟩⟩,⟨⟨(low h 36 [35, 34, 40, 44, 4, 100] (by decide)),(prev h 15 6 (by decide))⟩,(up h 95 [93, 91, 31] (by decide))⟩⟩,⟨⟨⟨(up h 24 [22, 32, 56] (by decide)),(inc h 3 3 (by decide))⟩,(up h 84 [82, 88, 116] (by decide))⟩,⟨⟨(up h 54 [53, 56, 62] (by decide)),(inc h 28 2 (by decide))⟩,(conC h 10 (by decide))⟩⟩⟩,⟨⟨⟨⟨(low h 17 [18, 19, 21, 25, 1, 81] (by decide)),(cycle h [49, 53, 113, 117] (by decide))⟩,⟨(up h 77 [78, 93, 109] (by decide)),(pinD h 57 1 (by decide))⟩⟩,⟨⟨(up h 47 [48, 39, 63] (by decide)),(inc h 21 6 (by decide))⟩,(up h 103 [104, 111, 71] (by decide))⟩⟩,⟨⟨⟨(up h 30 [29, 22, 62] (by decide)),(prev h 10 3 (by decide))⟩,(up h 91 [83, 123, 27] (by decide))⟩,⟨⟨(low h 60 [59, 58, 64, 52, 44, 124] (by decide)),(inc h 34 5 (by decide))⟩,(up h 122 [124, 90, 58] (by decide))⟩⟩⟩⟩⟩
def s0 : Store := (.fork (.fork (.fork (.fork (.fork stLLLLL stLLLLR) (.fork stLLLRL stLLLRR)) (.fork (.fork stLLRLL stLLRLR) (.fork stLLRRL stLLRRR))) (.fork (.fork (.fork stLRLLL stLRLLR) (.fork stLRLRL stLRLRR)) (.fork (.fork stLRRLL stLRRLR) (.fork stLRRRL stLRRRR)))) (.fork (.fork (.fork (.fork stRLLLL stRLLLR) (.fork stRLLRL stRLLRR)) (.fork (.fork stRLRLL stRLRLR) (.fork stRLRRL stRLRRR))) (.fork (.fork (.fork stRRLLL stRRLLR) (.fork stRRLRL stRRLRR)) (.fork (.fork stRRRLL stRRRLR) (.fork stRRRRL stRRRRR)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 90000000 in
theorem link {p : Wedge.Path} {d t} (h : Q7.OrbitH7.Physical d t p) : Replay.Claims (Q7.OrbitH7.ext p d) s0 :=
  ⟨⟨⟨⟨⟨(bLLLLL h),(bLLLLR h)⟩,⟨(bLLLRL h),(bLLLRR h)⟩⟩,⟨⟨(bLLRLL h),(bLLRLR h)⟩,⟨(bLLRRL h),(bLLRRR h)⟩⟩⟩,⟨⟨⟨(bLRLLL h),(bLRLLR h)⟩,⟨(bLRLRL h),(bLRLRR h)⟩⟩,⟨⟨(bLRRLL h),(bLRRLR h)⟩,⟨(bLRRRL h),(bLRRRR h)⟩⟩⟩⟩,⟨⟨⟨⟨(bRLLLL h),(bRLLLR h)⟩,⟨(bRLLRL h),(bRLLRR h)⟩⟩,⟨⟨(bRLRLL h),(bRLRLR h)⟩,⟨(bRLRRL h),(bRLRRR h)⟩⟩⟩,⟨⟨⟨(bRRLLL h),(bRRLLR h)⟩,⟨(bRRLRL h),(bRRLRR h)⟩⟩,⟨⟨(bRRRLL h),(bRRRLR h)⟩,⟨(bRRRRL h),(bRRRRR h)⟩⟩⟩⟩⟩
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 65536 in
private def s0_4 : ReplayFast.Store4 := ReplayFast.fromStore2 s0
set_option maxRecDepth 65536 in
private def pr : ReplayFast.Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x3a8c5494ea9950a39cc5434ea39d463a8474e8a8114de3abc7548a211412282c4fc89eb0992278a754cea51d463a5474c8d491d3a3a4c5408eaf150629a47568a5514763aa44d389b91d5627244ec89ec9d5f29bc53688c514213ab65378a6d1486232c5224eab9d2a3a646a48e9314de29b451d8a3d145228ac50e8a071d52269c4dc89c913b227a44f089e3017a142443b4ea9945628a45378a6d133e268405f850b10ed3a8e7528ea314d53a9652e8e6b14bd3a8e7518e9d1d42296452d8a43148a3a944f58a0b1a8628ec753ca29118e28aa6a1cd4314413a965228a4313c222fc4f14ea19d3a3a844f84e9d9d3a3a4c4ed4e9d9d3a35244e54e9d9d323a744dd4ea39d2a3a8a74cce951d3226a274ace951d2e265274ace951d3e3a444bf898112ee25e44b48955129e22944a84ea39d463a6474e8ea11d2635245208d43144228fc5158a29135226ec4e589db13e2282c4f589ed13c2278c4ec89c91372269c4cf89a10186143443b4d439d423a5474b8e991d3a35247498ddb1a863a6c4f7897f1412265451189a9140a26ec4f589cb13b53a867508e9313b93a867508d4913993a8674e8ea113793a7674c8e9d13593a6674c8e97132d3a6674a8e9913093a5674f8e9512d53a7e4b18e6512c93a6e74d8a109d473a8c7498d491d423a7474b8e99144a289c5088ddb1412350c4f789dd139a26f44d6899713063a6e4bb88ab12f1350e50889e1117a278a6edca1113ee23044fc4ea39d463a747508e931a923a5c74a8a0d141e27dc4fc8ddb132e26b44de89cd13ba27bc4f889e313b6272c4dd89a9132a350c4b5897f099625e26a1c9631a8625926edce991d2a260c4c2897912d6376c4b24ea39d463a4c6a48ea11d3a3a5c74c8e951d2227cc4fa89e113ba27344de89ab135a267c4cb8983130a25dc4b68027129e255274ece971d3a266274bc98d1cce263a751ce931d46277a749c9d11ce2274a751cd491d46273a6a4c9c11cd2270a751cea11d4626fa750cea11d3a26bc4d8899f133226346a4898e9d473a8c75089b29d473a8c749899c9d473a8c74b898a9d473a8c74d89749d473a8c74f89609d4734ec69c894c9d433a4c74e899a9d273a5c74989889d2f3a6c74b89729d373a7c74d895e9d3f34e469b894a9d3b3a4c74c89869d273a5c74989709d2f3a6c74b895c9d3734dc69a89489d333a4c74a896e9d273a5c749895a9d2f34d469989469d2b3a4c74889589d2734cc69889449d2334c469789429d1b3a3467d4e8f99f23a364438cf69d033a045eb4e8b9d022f52744ce8117a53a1e7408bd09d0b3a045e74e83979a3a0643f8bca9cff002447f800a9cfb002447e800a9cf7002447d800a9cf3001447c80069cef001447b80069ceb001447a80069ce70024466800a9ce3001445c80069cdf000445a80029cdb000445980029cd7000445880029cd3000445780029ccf000445680029ccb000445480029cc72224440889a9cc3221c43f88989cbf220444488969cbb21fc44388949cb71edc0054e598f6a002a72bc7b3001539563d8800a9ca71ebc0054e518f2e002a727c795001539363c8800a9c971e3c0054e498f1a002a723c78b001539163c4800a9c87002c3c380089c83002c3c280089c7f1d8c0034e3d8ec2001a71dc75f000d38e63ae80069c6f1d6c0034e358eb2001a719c757000d38c63aa80069c5f1d4c0034e2d8e7a001a715c73b000d38a639c80069c4f1cdc0034e258e6a001a711c733000d388639780069c3f1cb40034e1d8e56001a70dc729000d386639380069c2f1c940034e158e46001a709c0070e420012708c0070e3e0012707c0070e3a0012706c0070e360012705c0070e320012704c0070e2e0012703c7050005381638180029c071c040014e018dfe000a6ffc6fd000537f62de80029bf716ec0014df98a8a002a6fbc543001537d62a0800a9be714ac0014df18a52000a6f7c493000d37b624880069bd7123c0034de9891a001a6f3c48b000d379624480069bc712140014de18006120c0004ddf88ba000a6eec45b0005376e22c80029bb30df40044dd786f600226eac3790011374e1bb80089ba30dd40044dcf86aa00226e6c3530011372e1a880089b930d3c0044dc7869a00226e2c34b0011370e1a480089b830d1c0044dbf868a00226dec341001136ee19f80089b730cf40044db7867600226dac0090672002a6d9c009066e002a6d8c009066a002a6d7c0090666002a6d6c2db000936ae16c80049b530b5c0024da7858200126d2c2bf0009368e15e80049b430aec0024d9f857200126cec2b70009366e15a80049b330ac40024d97855e00126cac2ad0009364e00282ab000d364600282a9000d363e00282a7000d363614880009b170a3c0004d89851a00026c3c28b000136160bc80009b0705dc0004d8182ea00026bfc173000135f60b880009af705bc0004d7981fa00226bbc0fb001135d607c80089ae703dc0044d7181ea00226b7c0df000135b606e80009ad7036c0004d6981b200026b3c0d70001359604080049ac701fc0024d6180fa00126afc07b0009357603c80049ab701dc0024d5980ea00026abc0730001355603880009aa701bc0004d5180da00026a7c00100d6000a6a6c0530001352e02880009a93013c0004d47809a00026a2c04b0001350e01d80009a8300e40004d3f806e) (q (ReplayFast.packedGroup 6 0x223c42e892910c5413637a8884a0973fa40468874a09321dc04280ad01a1411e446842508720caa80dc6ad12321a9a810d0212035411644682dd0845410e75a86270116023480690418a6621da81fc55108ce161a81ec3c9078a375481dcdbf1cc140e64538164a06f1eb43d283caa06b19bc339887b031621e2819c2f505f63972818c8790c122444300502f87be0fd47a9502d88de1ea42c34f3386ce3ccc441502b815602c472e502991161d2c79b883ca04f21ec0f68d6503e14096212888ca0471b7c3748892a04308b4338887aa03f14cc1758fe8a03b08a4119887d203719d443c50198e821d1c72f501781723e0472e5005a00a205443c5015850a2212809c589023e40460928e60a01f149c43b500d88de1d34270500ba0161044447500b90822234206887aa013222c3d28f37107d401e41f888aa00b3cdc1f4888a9ab721d46ad8d63005d400e0698876a003356c6b18ec89fff20dc4454ffd83de21ea7fdc10902c13fe6085810f10ea3fde23185869feb223c43488090ce621827f9c20b05d6108a7f8c885052e3fbe12982849fdb21dc29189030a413fae44587a3106d3fa606588769fcf0e540b04fe58a9a17642f74fe390f2174c33f86089fc309e44414fdf90ee148c48685269fbb0e742124fdb8f961f0c7314fd98fae1f647314fd789e213ec4494f3d8ab63cf27eac7130e2a0f127cbcf9711193f4e446820f07a610a27e8c6b708a53e764398f9c9f9f1f343e48e629f9b23742134fcb926e1ea43d68883072a05fc14c83c49f9321e443d85d31e36165c3264fc782fe0e441e24f1b90f23c6c3044fc5841205fc1c881609f87222c4328ebe9d7b222c4338ebc9f8310ac4464fbf806221d27dec8830d6e119c3d487090da93ece7d98c7a9f633ec46644fbb9f6631f27dccfb318fd3ede7d88cca9f6b21dc3b384ff0a413ece63b8e7718f13ec66628e7d198d3ebe446840b03ea109a7d6c22110f2088410e822910f6174c3034f679ece323a7d5cf6719213ea67b38c929f4f327c1828ca09f4b33941d98ce69f470f141e48db91f193e8617182b29c4321dc28e85211c42379c72f4f9f9f3e0b744464f9f911a21a44478391080610927cec87d10ce223c0bf8f9b843a093a7ccc88d036a07942134f9783fe21b44478391080a10a27cac4f91f023d7473b8e5c9f2739ec1a14f918722108a7c7c8770a061da42904f8d874e0e7c7304f8b83fe0e447bb4f898c9621ea7c3c4990956397a7c2c771111a0bc44424f63911e11047b183a71cc13e0e446838f08493e0628080bb10f53dfe43e85330d493df61e688d507913dee3ff8f79884622327bbc869111a223c7bac40508493dce43e853910e61a927b8c88304fa23c413f4f6f9e2620dc727879d1cc53db6213888c9ed7159408f88789ed304e41c381629ecf322c73c8c8c9ecb118c2a585909bb314f431286a49e43167c7904dd19ba237640b44f63888237542224f61907a222a7afc8750116042c0164f5d8ed21dbc72f4f5b90be223a7acc74b1ea13d5e75a84a3093a032c7aac05d10e93d4e41d893b106d3d463a6875111063d3e14e83269e9b219c3a5883c9e8f39ec3df8f469c6f223c42d8e3710c13d2e6e58e609e93010423488749e8f1b043c94dd39ba6375c1e54f4581d614dc43b4f439bca397a713ce271cbd3d063b98e5e9e7f21e43a487431cbe175c25886069e373c6c79ec5631cc53cee3cd87a11cc53ce61c8817d07893cde408880b10f20fbc4474f35880a109a799c36906d63cc623785869e5f0bac173887709022212796c5530a8e398a795c11302c13ca62038841111d3c9e0b48f25826204e47304f23888e223a790c5a5026a398c73e8e609e3f0b341638e5c9e3b11144474f1b90f2156c2ea86089e3321f429f86a49e2f03a40768f158d4a21f2789c88b107a24dc41d4f118502220a787cd2d1a7939be7378c569e1b39bc62a4f0b9cde314a784ce6f18a139b67368b149e0f39b45894f059cda2c42781ce6d161d3c067368b0c9dff39b45854ea39d462a92754cea915213bf67548a8e9df73aa45464ef99d522a2a77bcea915113a967528a689deb3a945334ef39d4a2992778cea514c53bbe7528a609d433a8452b4eed9d42295274ece9d14713bae74e8a369d333a645014ee99d32280275bceb713cd3b9e75b89e49d273a4c4eb4ee59d2627526a4cd49138d3b8e6a489c49d2b3a544db4eb19d622692770ceb113453a5e74b89929dbf3a5c4c84e9f9d3e25a276ece9f12cd3a4674889569db73a444aa4ed99a5e250276bc889102d3b5644488009da7221c2094ed1910e0fc2767c857074e0fb42234ecd90ea00b444e802e9d971ab443e4ec988c611c4763c03510e93b1614e839102fe0f12761c88f111a109c18884449d833ad404684e108ca21d275fc88b0c3a3af640488389b370c9c6cd832a9d7715742b38e629d73073c0e8888b0e961e9441b4eb39cf60e641ed83429a870e941d68e609cdf31347378c4e9cdb2c1c7368b089d433a7451e8ea11a853a7674c8e9d1d653a8674e8ea114153a6675b8e9913d13a7674c8e9d13d93ade4f089e31d6b3ad425088769d6b023c25388749d67281c50e8a1f1bb6280274cce991d26276274cce991a92272274cce951d3226e274aceb11d2a269a758c99f13423aae032887708fa018443a4ea39d52) (ReplayFast.packedGroup 6 0x475e322887aa3ab191c43d51d38c9221ea8e8c27b1105473e42d888ea39b216444751cb8a4621da8e4c02f10e9471e3018878a38b20e444551c38c9a21ea8e0c60b10f146fe3048878a37b181443c51bb8a3e21da768cf371da1399e7338472a3731be444251b79cf21d928dac6f3110946ce73f87b8a3631b6444151af9cee0b0a8d6c443111d46ae0f5887aa353112444751a78dee22128d2c6fb1109468e73d87929daf3cdc76b51a187fe222a7a9cf531115467e41d888aa33b10a4446519b8a4221da8ccc51d10ed465e2928876a32b115c43a519388aa21d28c8c0d110ed463e1438884a31b0a24442518b819a21da8c4c02d10e939a67348486a30f1b6c44151858dae220a8c1c6d511053c8609f8f20a30305fc1c68160a2ff06442ef8878a2fb08140858160a2f70a6c1e24f298de22212805d00b1e5221ea8bcc095012e39728bbce750e6145d63e787d1112545ce3ee87db112540163068f3d0b1d3cde79b9004a21b14748078e151c6644328b8ce7d06ad45be173829b064d45b62cb87bd0b7145ae1e68f7d21223fda74fce9f12f943b68768b1aa2d343b458e5167a1da2c7a875d0eb16e145968758b72a2c743ac5b750e9a1d22e6a8b0d0e91739457e8748b98a1cf439c5d5515da1ce2eb28add0e7175143968728c70a1c7438c64c50e1a1c2330286fd0df19a1437686e8cd8a16742cc68050b5a16a342285dd0bb1a3145668768b20a2af43b45915155a1d62dd28a9d0eb16ed45468758b78a29f43a45cf514da1d22e828a5d0e9174545268738baea28f439c5d85145a1ca31ca8a1d0e518e945068718c9aa27f438c64e513da1c2330a89dd0df19a544e686e8cdaa26f43b45925135a1ce2eca899d0bb1a353aa67548aa2a26342cc681512fa16a342a751cea3157944b643d88050cde398c2cb86489e631884798512b8b36164c7314f3787ce3cdc4455129826e015c82f5127911a10141c88428a24b222c3a5861d1079448e031839d02c1448681581eea23f0f7c1e98836a23b16246fa8586a2371e942e68586a2332024803504b90ee3aac23f904aa22f118c43a511588d6118444951139012223a888ceab00ba1484487851ea21f3cf4731854b0b1544366f78e5ea2171e943d683c4a213041486c51079d5621ec87b8520a20b085c10f888f10f2440e404885ea20303bc1934f4f81d23d3a87fcf3d0b2143f6447840510f543ee43c85dd0962186430350f9810a397287bc4f709fe397a7a3c5591e8d43d630c849d0aae174c2f750f3821621d27f8ceab08f212047f88874a1e3088c3438878a1df03ac29d88769ddb100c2224ea190ea00b444f80329db713942718eb51e8a243c7f44eaf8a6a186427084e31d4b127c8304e9789c213ac3a187491bd2397a758c0b51cb93a46819888e9d373a6c50c4ea39d463aa67548e911d323adc7498d491d2a3ac474b8e9f12fa25e423889769d233a4474e8ea514fa3abc50c4e919d4a29fc77a8a7d1d5a294274dce9b1bb63ba450d4e9b9d363a7c4be8e971d623a546a48e931d6e376c4fe4e9f9d3e3a4476c893f127a3b6c4a788a112a13a967528ea11dd628ac5148eed1486231c52250ed962e415458c50eb8c5a2db2874c88d172a08545cb50e7a1ce21ec874887d174e087c5d250e7a1ce223c5d38681174943a65d390211749439e5d3901d174943966368e7518dd438e8718877192e0bb464a50e3992e3e1464a50e1997a39ec65f50df999e424466650dd99aa39fc66b50bba17621ec4468d171e52345285dcd1720163452859d0b3111942d66828d07216a4016802888ea16b42d485d888aa1b7233c0da50d9832606d286bc4971cbd3c8e7c68f22a1ab0ff4193503b87be108a6ddc3c502d20f246dd81012075365e43b80cf019622dc193832b1b36365c6d68e5ca1a73cdc4048f1ca1a32f6435c8bdaa19f2fc45f986cd0d8e224a866c00d1121364e43b8d931b22363c0fc9070a197042c0b150c990f2368c6d081bea18f21f4079824ea18b07fc7c850c391d20ffa860c60710f142fe127887ca173414485c50bd9cf2397a85dcd0507ce341a85cc391207142de6928d26a16b341479b8d06a16733f41ef8cfea163223c7fa907b10fa1a1c12750af83e221ea856c8791d6a13240da86070bbe065c43d50ab84e22242854c39b1cc1429e83c82d31ffd42960be810702d1428e43c882109a6181a850c17f213f0e440b4507ba0f6223a84ec10b00ba05aa84dc9f7097e27e284cc3c91b7e0f1284bc0930565425655385651551424e2b08892a07340e40b4509186d60dbc44587ab1105423e0e7888aa11b221437a89310de5422e16f82e51cb942262298874a0f7202483d5087911e401483d5085839e1e94445508384f6228c788508184ca09b4448507f9d2e3ac283ec1950369417643b805d20b941ee430888ea0f30b3c193507788c6114a83acbd90d862f6a839cbf117e609a413a8890a0e321dc8159070a0b721dc165905b20e3397404280d0a0df41ac16e82e320663974836c2c5065141ae1958327059640ca829d053209941a643d8195015607ca833c29d20b60c9a832c88d05d60e442125063810a02448195061896212f472f505f82c6236c0b5505d811a3fa282dc2c5059640aa82cc863111d415e4038f60a0ab06042e7887ca0a7221448286faa0a3169409d887aa09f))) (q (q (ReplayFast.packedGroup 6 0x305c6188c2d22d2482e8b38c6118be482c6a48cb11dcd48f61ef8f78a1fb19a433990fca47704a4730523982b6365a91bc401081248d6447866f10f548ce1e48433065548c614d8d96a45f16cc0b0522d9ae639841ae8dcb079541e614e9078a4571c2c8c14fd59faa0a8444152298c3211bc2715157a2ae30aa913cc0f185548966078c26a2c72f7c5fb4ee39dc62ff2741cbdf17f944d689a8e82a2b7456c7415165967e45927d5cfab22c5488e59f91629f633ec459650eda1da2cb286fd0df15b944e65618adca263437c57150dd95862b8a7d4ca9b15593bde54d8ab29ddf3bbc77b5157a2ae44de89b8ee39dc6439e8739135a26a3d9e7b38fab9f563ea47d8cfb11f6f3edc86fd0df227744ec86e913122713d463a58f50a2633a6c8984e95838221f274fce9f1d293ba674f8ee89d333a7c74c520f9d3e483a8abce9f22ad44de74f91369dc73a7c77150e79d3e439a89ace9f22693d9e74f8f669f573a7c7d54fa99d3e3ea27d8ce9f1f613ede74f8fb6a1bf3a7c86f513b9d3e44ea86ece9f21b944e674f9138a2633a7c898507f9d3e41fa85ace9f21693a6e74f8e9aa4431dfc263521f8fbe15ba90ec8451005486e11e841ca43308f41b9521786160c2290ac3bb00d1484e1dd83b8a423105c20a4e9d882e051a74cce991d39483e74c8a329dd33ba4907507fa0fe28ba85ad0b5145d3a5674a8a2ea41f3a5451a4e9b9d2a3a6a899d1331a413a366768e8ca41b33ac7464e9399da3a4a770cceb1d2544f689e8ce29dcf3b9c6715143a2863b8275bceb71dc1482e8a18ca8a4133adc6544e6f986e39ba77fcc371dfd481e61a8efea40b302460f5203980e307a900cc091841457e8af8bee9d033a045f6514ba2be2fb28a8d15122953ece7d9914aa2bb45448ae51ff9f6645728fecb39169d42ce59c8b509cdb2bb473650e395da438a751cea315a93bd67518ad29dd73bac77a4e9d9d3a42ca83fd07f14293a5674a8a14a16b3a5485a4ed99a46349a76ec94f1db93b7e4a88edca25f253c8974ee592a244ba870d0e119c145168a28ee49dc345146554d49a28a3292872d0e519453b968728ca69d2b3a544fe4e999d2a3a6283fce9520fd44ce6899132a177344485d4e8d99ea3a32749ccf31d193a3e6788e8ea27b32dc89e4ee7996a44f28a1cc6522853ade63191429cdf312c7374eff989239ba786cc471e1945a66228f0c9e17310c785516798823c2a784cc3f1e11456661e8f08a2af455c6085137a26e2fe28abd13717e93b8e7718be0a26f3b8c5ee4e8197923a028afcbc71d013a2e5e28e8a9d0b2f0c7454e8997823a22743cbbf1d0d439e8738e849d072eec7424ee39dc63a0a873cee31779452e5c9914aa2bb2e448a5514d971e45328a4cb8d2299453e5c5914ea28f2e248a75161970e4582874cb8522c144d689a90e8a2b72e048744ee39dc6456a89acee3170545465b591509f672da48a8515396ce454a7ddcb6522a545565b191549f732d848aa516596be4592875cb5d22c93d9e7b390eaa2c72d648754ee39dc6458a7b3cb5b1dc73b8c59e4fab96823b8e7718b2a9f533b8c5974e6d960639b2871cb051cd93c1e5808f06a2832bfc7834f0595fa3c1289fcafb1e093c0e57c8f029e032bdc7814fb19f623c02876caf31e013b8e77190ec9f632bd4771cee315b53ede56f8ee39dc62b0286fcac51dc73b8c555513b955e3b8e7718a98a1bb3b8c54e4efd94f63bf277cca791df93bee53b8efaa27344e477c4ef794e63be2771cee31ded44e67718a749deb294c77a50b394a23bd2779ca4f1de53bc65268ef2a26344c47784eef94923bc2771cee31ddd44c65258ee39dc628b274dcee314613a6674c8e9a9dd33ba474d4ee39dc6284a85aca171dc73b8c4fd507f9dc627fa74fce9f20fd3c3e6958f0e9dbb24f476e512f927e3b72746ce8d225d3a3e74790b49d1b3a348984e8f9d1e42ca89ed13d2271438687090dca27b44f489d50e1a1c2437a89ed13d1f6d43868708fb0a27b32ec89e50e1997243828a1d143227d45168a29140a1cb43948715143a2863ea28a2d1451f5543968728f66a287450c6445145a28a321a872d0e51909450e8a18fb8a28b45147dd50e5a1ca3eca8a1cc6b228545166349144a1cb319c8724e8397723a0a8a5d14b226945368a69146a29f453c8a45161a2c24572874d0e921cd456e8ad8b7f22bd458e5ab91629cdb39b489b4f079e0e455a782cf0522b13c0e78191669e033c048b450eda1da2bc477f4ef794e23bda777ca471ddd3a5674a8eb69dc73b8c7734e959d2a3a4a771cee31dc93a5674a8d489dc73b8c4da8ee112f63b7a76ecedd1db2254a8fdc2d30e9e220a8fcc3df111947de6948d2b1e1d47d6100887b111a197c43b8657041621f2856c4d92159416e162905aa1eb196c87a50a3922a428a80fc53f203d3dbe7b7888a9e7f245479f4ec181123b0284bce75212d412e240904aa18b43144465105843a44127f9cff311193fe60838ff8a05f42448174dd99bb221f27d0ce751f413b3e80e8ece9e9b3d3444551f3a1220dc28f8ceab00cd430e861888aa037406c43e51ef9ce2020a732ce65007947b60f9887aa3d707b443d51e99ce603fa8f3c1e910f547960df8878a3c7110444751e18c9e21ea8efc6ab10f94776357887ca3b71aa443e51d98d4e21f2735ce6b0a59) (ReplayFast.packedGroup 6 0x6d27edce4b1fb537de6fb8df5237d389e6f48e26a4bf497c769516b8f463f0a6b1c53f0a7a14cc43b82eb1ac6244c8b5888b10e20f7c7f58883053a0c9c3d290a69ac714cc43b82eb07223de286ac809218141e679e8588a2d714cc8b5887705d6222c1e983911ef145ae29e853f0a6621dc175916b20f2220c7ac87a920f2417443a90d51c8b0a9414d927b110945ae1c8916aa4e3418440790c0a2d745ac14d8885054a14cc29f92711c8a220c43b82eb1eb2417443a87a924f548be755922ea2d749c429e853310ee0bac29f832b1efa10cc447886922d6235479c4e45853a0db479c52718a7e14cc43b82eb1eb249c44898e450d4215fc88f8d629c8b14fc299887705d63d64722888308de1ea480f82a50536460c44286b720ba21d280fc9131c8a220c3d4846f0b1214f429f853310ee0bac6cb832b1b56366c4898f5911061ea480f900b00b6015c6b183df07ba447c8cf8f531cba41c43488f37111e02148248f892466411c18182ff232217cc0bd889124ee496a6b1c53310ee0bac7bc501f8d36447c7bc4e459c8a14f429f853310ee0bac935901f010a46446b18d651b2621ec14e924d24d23d649388913021e41740da887507b6118c93c909106b640bc2c4888f080248cc730814b1ed647a293cc29d079a3b1493c4e458a7a14fc299887705d649a49358085232235b46c98dab053a3d64938891320161a6c34e868b1ef20f7c88f905d1ec2393c8488e450aea442c43a8f3724ba0f347b28d7b1b1a10cc731888f1da61f5c40484192422484c11c83b7046e372c92d5271872249c26a9c6b71d9549c6299887705d649c444583d31ef149c61c89270a4f7220c23286b7230549c6299887705d649c41e98f78a4e314fc299887705d649c482e8874a4fb203c72f5271872249c2935d269053a36ac1938d9b24d549c629f853d0a6621dc1758f5924e249f4350818722d60a9414d829d110a220c35b84650f52460a765ceb5011a42228b5cf59078a48cc848888f1d7e070c43c527da4fa0a7429f853310ee0bac7ac82a51106119414d88850d6e1ea48c1527da4e249f429f853d0a6621dc1758f59122645ac193832b086636ac44788691d96220c7bc87a9223d3b2e1b6905b078a21ec0c28ecaa4e349f429f853310ee0bac7ac891308c649c435085cf24f60a9414d829d110a220c35b87a9230549ee43b82eb2216447c7bc527188c614f4299887705d6244c29f902d0b0e220c84892691b5649c493d887aa4fb14fc299887705d649f482e8874a4fb0e4493e86950d3614fc299887705d63d644898d53054a0a6c14e88851106119435b91871ef20f7c7b08e2924863fa475591a71e5238bc93a84a521ad490e35b84651d6a0234844847f2485354e6a986950a7e14f4299887705d63d64489916b065610cc4478f39205e3de26a9c68b0d3a1a5434d853f0a7a14cc43b82eb1eb2244c81684631106161c14e9091064e0b2c6a9923d1ec149f634d853f0a6621dc1758f5912260e4c7bc83df1ec249f482e8874a4fb244c29f853d0a6621dc1758f590d360e4c7bc911f21220f7434e868b0d2a354c79c829d0f52220a6a9cf3710ee0bac805902d08c6220c2c89269249a0a746d5916b1b360f1492e92711b1a35ec2198e5d1aa63b4c4478085242220248c8823910f235b46a282371122048c92d501f8722407a7b7c35906c239827abd0fd10f13f963dd8e62a25b327c9288ca0a4db339c7ec8ce4a03f14cc43b82eb203e0f4c7bc52759d56018c02e9274a4ef048c43c4fd19fa221d280fd01f0b9a244c299887705d6222c7bd901f0d4214fc7ac8fff212241541e2829d0f52220a80fc53310ee407c93b887b0a7a14cc43b82eb11163dec93686511226128c8968fe50a7e21c47ab8feb1106222c43b82eb1eb249347b78eab00c645b4442512d8a6621dc175853f225a417443a4e4f9ffe393c7b0512d8a7e14f4299887705d6222c7ac8f571ef649dc43d865124da244c80584a31fca44b44418f7903663fa47558465094621dc82e806324eb422435b8884a25b222c934829d1b5645ac1938d9b08660b2c4478e5d10d23d4c8248f610f4244b27abc53310ee0bac4458f7b24ee21ec328926d122614fc7ab905d0bde21d42e9887924ea070c88d527590ea244c445853d0a6621dc175853f1eb2490c4419269053a49ec8b5909108663d4c447524390ea40b4232810702fa490c93a8160a4f714f4299887705d6244c29f9269053a3b148b592799d9610cc44752778a7a14cc43b82eb11163dec7bb89130a7e102c445887705d63d649388fff0f52220a93aceab2111407e43a805d203d3fae445874d1fd5407e046901ea4e70a744415271853a416c1934fd188ca3f42928c77d24a1446e231911aa4df339c3e98ce4a4db155443a853310ee14fc175905ca4d70b2c72e5269865a23bc19552678e92397a932c25b1f25498e217843523c9498690983b69d9719bc4348ecaa4bf484411c525d86fe37541e6522b91061d3444186b70f461194915525b9aca357c8f252598d921b144495257901a467a92ac4330791494e12c8e5ca4a31dec72f524f801e2242926c87705d60a746cb524b90f63c848e15249895e397a923cc250dce308a91fcc051802481c91f5245900a401a921c17d02c2448c02e888510ea1adc4419241853a0db41e2523f9836)) (q (ReplayFast.packedGroup 6 0x4d568e18fc921714d5e9ab887310fa05fc433888f10de22341c89321110640dc1e593550c5a49ec0878209126a3ef42339323110a47e41fa806305de4d3c8f98edaa6af21cc43e817f111a082407490bea6ab4d4443c5353911e478c8d68dc10802398293dc87310ce223c93d887d111a08240749065086a4a8a9a8c873038221f29a7c58b269b17f48cf534b87b649927ced1c91d9a352c44851f3839a21f2932c36324c94cf60218ec9231235e412d8f8ca63b4cdc8e1527b90e621f40bf8867111e21bc44683912642220c81b83cb041224d4237862b24f621d498e88852246018c177933d265e47cc7c191f907ea10147ce919ea4f721cc43e817f10de22341c89321126a40dc31583cb041249ec99791f907ea467c441887310fa05fc4468391041201740b091f310ce223c1778f83080a4cf4315846f1f3b21cc43e817f111a0e44104816102da236449a8f9ca3e718ac90cc5ab0b6240b27cec87d0382073443c8edb0bee17ec8e1527b90e621f40bf888d0722082402e816102da2364433888f10de4c8449a888307920a9481b846f23060f2c442927b0d7203a47ce92a307f60894046888308de47248c48ecd1af2352c6ac80a5008a012402392191d3a05146d78db123e53bae79b919e9d4f1acc8bb4ea3a2b23c246c5d2ef244935066a08d8b11214a568059024a55f4abc94a4ead832e45fc43d4efd9d323bf477c8ead1de13bd67548ef5157e3a8c55388d315513a669768e99148a290c7538eeaa5df30e49778c3aa69332048fd8c82a68f337c99a8cdc9d533aa470cca95021e2a5a976c97908e225da751cab91d453bae9078eeaa5534aa497688829c3b387470c9088a68b118c2a88586a6870f4c7bc52f5a54e4bd443d52f3911618ac88e858925e6401a9a0c80723894cfe4049124a67b223480582ef20494cee4fb918713f14ce679091d6a64b05fc9925337911a402c8ce533587262232999cbd904ba2f6a8c9c1151f254486890887a9bf321d42318f651bf2464a998c099013a3972997c88d05de3de2791cf23111d43ce031846321e611bc441846310ea0234996c47108c621d41299188a657070443c4ff385d63d42992c1cf26494b7e84c92df07914c969928397111618bc4468ff32466447a992c1cf26494ca61b39327853a0f12992c88b1eb20bac4465323911a3de48ce82ef086a22147de9321879223c41e5531f94561414514531d91061c2493d531ba0c2139298ccc5b0e1e316298bce731cc54c5680389331ec14c4e2a88874a1e34074878531188ce460a987c65510f53af630d8ebc9c8f161c72392bea61b3aac8c4530b821a4c260808f8c9bcf46646f3919aa60f42641e4836125bd4c1602f917c9e370f141e3838d070649da972d2e51e354ac643d819b25614c0e673927919c9350e62d82a518b149e693c8d42a60304e485752ff97e623b45f852fd97b2098c5ed52fb964e45fc59452f99456140451452f795524b3455352f595b23c8456b4f6982c63da40988e60a5e7394473152f1968643aa977cc2511e6308a7a3c79f1e8d4bb65ec86bb17b54bae3cc879f1cc53aee5548ebb154d4ba696e8f88a5cf2fcc1378bf0a5cb183443c50ff8c1a43fa897d12f089a3b72971c58d123a161a970cdbf25bf375c73052dd9fd2231c06a52db875e46a296cc5910b0e1e7c79e52d78b2224842c552d196864b4296ac5570a92398a969c67d101246fa968d0eb21d14b2e28192caa59f202430d9006a59b3aec73f9010a4173a0c60c8c3322d2458c60a8c2f24154b2e80b84f91cee397a964cc9f0eee3282963c3811cc14b1643b8eb50116466423c8874a587405c7fe52c19e7a20348df50f1a1e2223a95dc56b25754afe30d8f3d2569389e71c8e26a57b327c65082f705fa397295dc5691cc54ae61d483a11cc14ade28184f91cbd4a8e951887ca56b163c4808588a56721ec0c992b1826242ba957c39511094ab67709132a55713cc27e8892a5532f6412a8bdaa54f2b6409d8ad6a54b230c85f52a382fe42fa950c25300be462294fc7a924e5424e2af90929fab42447ea910aa53b21dc8159190a53721e48308e5f0bba47027facf8d1a863fd294cc5a50b3e398a94bc46308de21d494a8882a107420c4414fdb8b0e44747ed5295910a0a647f751178112445a949c87708f24a4624d91989eab3aac0638f5510ee3e148cc528f90ee11d48cb84f509fa397a946c0a108e21382945d01d111d44ae56c912b15ad4a2643b865521ee403a943c36d053a3ce27aac49d09463d5443b528587224a02941cc25184648f437384ad096e397a940c29d213149fe6738d4319c948f66128c23203e1b8444950d795520464553527590f604c40cd91ec9c5f0f6412b8f92a157099c85551a780ae22427a0c7751e81490e43c80a323ca38a62739187813e026c72e521387be3de2808cf6b20214846864925b1cb9373e01380291fc137160928dc51b9e162423891d09b07363443c80af205643246c1811d112135ee43c8891060e047486452799ce63f62926c137026222447308d659b9637248f28d3f23a149de6e38e609c8b0a7472252338f5249cc8855049a316052c8f64fef910a017c7f751179d6a023488b84e0a0e328ac0598a28a03f30943768c22a14f2fcc1398bf09fdf3fbc4424d638a6621dc1758d6307a60e447bc4feb91be) (ReplayFast.packedGroup 6 0x21dc29a8fb51cbe1dac8cd935f0c823ad40e6933ca1cf21cc43e817f10ce223c446820924f621dc29a90ef26ba088443c821d10f643c49ac862d072224d4873887522fa042c0b688d923c2470c8059337204a3f4c8fc8f8525f6208c40790f71e92127c9af4f4990ea12042d6850d0b6622142c3858f22ee17f413184e71e923d7a97dd1f922fa4bec8cf84812371439e439887d24f621dc29a862d126a07349ad4f2b9f1a4c82757d0ef10e621f4433888f26ba088443c821d10f643c4316927b10ee22341c8820902fe196c2e98eaf1e5621d487383df103a1fec99b92e51f92470c82881649e5721ec43c85d3111a3cac2f783df103a1fec99b93549d5f219c447887310fa4d7410e887b044221e42e9927b10ee196c87790f10c5a22341c8820902fe24d443784a910ea3abc8fc8535036248bc97d8fb5101e3e1a795c54f1e554bee8fc917d07a64bec8cf91b99f962212757cf79233a10d418f83c8a1cf12a42aa85eea1df43bc87391f910e621f4433888f26ba088410e887b21e218b493d8877111a24d41e98535039a3aba97dc879237e467c2bc855b0aea45b479d4eaf9d563ed443c887726b63abc43a805f110a1db49af919b093e132c87b880f233e15ec8e350ef90e621f493d88770c5a24d429a90ef10ea07349ad50ef90e621f40bf8867111e2234104927b10ee4d7410e887b0a6a21bc87383d307b6197448b91f91d56088443c8225044e18b41c8893500be01544538059207222143b690ef252a465c75a92fb11064c841d78f8d112235e401f81cd26b6127c24a8fbf04ba1e0c91991b9233e38ec93e52fb90ee14d48fc87a9233e2034442870910ee1db4447919725f648a424f9061108638ec8dc831f0d6a4c5c7d152fb839a21f2877d27b10ee017c442876d187221cc43e817f10ce223c9ae821d10f619744468209072240e402c88a700aa439c1e983db122e47e4755822110f243c4316893510de43bc28992fb204a10d499083c9206e1c3c8cf81cd110621ec914846f0bee460c8eb86b51e414bee77a8ea925da38649a4934710e62edc433888f10fa4d7410e8b7b04422d4c93d887710f6196c59d92fb26b22afc43c909515722b3c97c920f1dfa2a8455a8acb15d619745779141166e2d2c7dd91491d0a290c778851314de3bec54f8ab1158e2b9c89f8b33168e3ee48a38e8917d63ad43b6931902fe223410483912072438c8fe91ff22be21bc6778fa51a3a3c3c85b83d31a1a44cc770891723f2089411390f10c5a24d47d3831f0f0248cc7d1919f1af204d440781cd15b2475c508935b15c217dc2f9909b093e3b7c780922909c64a6c5988883181a010c8db8b4320e648147df86e721d6300c12e8c2321d2306c5ed920718623a1c5f3916917c62ffc6308bfb182e48246098c2d22ae459c8ac8c5f18ba4d82873c87310fa219c447935d111a0e44104817f10de3de48ce8435063e0f22877c87310fa219c447821d10f621dc29a935ea6ab4d54972535f90ee465c48b9198a6bb21cc43e817f111a082485f935d07220c847bc535b89364d6a9aec87310fa2234104817f07224d749af81a702c14d7e9ae888d10ce223c9af840510f6402c439887d041205fc1fc91f9217e230c87793590c5a49ec43b8391126a439c27084e3093621d49a883db260a40e443c88851d5e13fc6a888830f521c248cf934f230617dc2fd8e4d267135464468867111e4d7c202887b24f621dc49a887310fa08240bf90bf1186439c877862d09c24d4443c8eaf09fe4d741c8849b10ea40e41ed84e320160fe48fc886f26423e3409a8d51181a1ea48cf85f70bf6475a6a8c87310fa05fc44683910412219c44790bf118649ec43b90ef126a18b487384e1093621d49ae9305187221bc990888526320ebc1d88055034e354486f803f01c62242873c88d26be10841c88471252e118c237931910ea220c606805f114e30e486fcef51d323aa49768e1926924d1c433888f26be21cc43e817f10de22341c893210866327c9ae820910ea40e49ac8abf217e43bc5378ef915422aec567927b148621dc202887b25f2483c7788efb153e2adc5658aeb15de45048718b7b19de3e9468e8f0f216e0fe468691331dc2230c5088bb726a206bc0d583db25f621e45a98b3b1f1a47f459b9095213635e409a91ff16962ac47df8edf15b23eec563825d21be44c48738ae522922f6c7818f051d0a452c5f49137166a2cc49028b4716863ee4875914721d23a247438be717ca30146008ee31836305c6098eff186630bc913916922ce45646308c5f18ba48249b0cd4921ca32cc89e535d911a219c447935f080a21ec210900b10e621f4104817f07f247e485f88c321de18b493d8877072224d4437865d26a2069c0d583db10f24cf47558fb51d5e4a5c237876d110646646f39321093e3e3472f8e73101e4d7299ec87b0cba05b446c91d509fe3abc231846f11064c8499e8874a3ab21ec8e9892523a94d7e439887d111a08240bf90bf07220c84812535da33e3cec2c1858122d94d6e23184e0a6b321cc0e5887ca45f3aac91781610bde16a428691e0a3e73aac2408160a6470e9c1ae83caa4f721cc43e81cb24f53eb68308e5f101e3eb29abc25d0d72220a91dc12d247549ee433888f24f64d5c991810d1f194c8e080927aa6af49ec9ab810b10e93ef661286eb1845)))) (q (q (ReplayFast.packedGroup 6 0x4b9479e90f126c2431c0c484d121fd4ef6746888d040e1fec2f685eb0bc2178c2f391f9277a22140e581cf039a070443c817f218e43c4851904b277e4f0426893b2a78313942bb91c0a097223410390c721e2072c825902d11064ebc7fb90051d7e21d4447821d278242e48e153c1911a0e4499b504b9e8a081c8259381039e3d14103904b039606840e08879205a220c9d792e3200a137c8b68ebf2762223a9dfc81f0af246fa9dec88d040e0e749dc4e8d911a081c8fc8e8ca7770e744424e8d911a358c74653b9911a0b9c7bd4e8d911a14cc43b82eb1ed9360e3a184bd09cd49366c0924ca4873d149214d6d9ada360a870d0e11d193a4e8708e929d533aa456852c59d522b3a74cce9925894ede179888c9e8b14fc7a2887c9b8b045c6e24d659b7e35926c7ce711b1d35be21c8d6ea42336b4908510da21a21da9d1d3a310ed4e869d08876a7074e0c44553b5839a21f29a5c38926954b4e9698878a23718a488d51938716464a89bd1f9226d4a568fa9294a42747d4909512fa25e21d29d9d1c50bfa162a844c87509364222795c17f07223caa9d6c885093e043c08593aca3471af48d153b190f6087420290aea75b21d423d93aca113118c8445389a2ce4e22844c87508f642229d7d0910f4a3b127f2c7bf1fc94eb635f9076a723304c60a939118194eae43e85cd10e2406a9d4c4f11cd54e9e5ff8bfb182e304c6198d42a74b187c78a53a3895211ec8cc50d1a5fa434444253a18a6612748cc529da53a21da9cfc8770a6a46629cec88b0f52189c7ff539b90fa14f43148f14a73318543585397911e407478e539590fa185433991dea5534aa4270533fa67e222a9c9cb271d5a2ca27a1d3771e8647026a9c08d1aa54e4660592ff22c5350e6178f0d270a350a94ec1f925394e3e17f8890a71b4acc73051b1a36224c48c2523190ee018c9184d5390ea11946a9538b9e7a3b8a6a1d27d1a864e2662f91429aa7023443a847f1aa53ac60568eb0a70f3c348a18c5f270b459c78592ef1851417643b820d20b94e0e40387431ec14e0646c85b8a6ff41848e3525185fa494286ad0d510f1494617b92511ce2397285ec4d32181363e6c78199003e02a48f784bf217a21e29bec533093613829bdc8770a664a4a6afcd5f1cb94de614e82d1064d37d67258df51cc54dde8df8e2d23814dd631584e0a6e721944475371911e21d481b8edf1dca40cc00d8f629f03483c7748f8126754dbe1eb82cd05c2097c84b5017945628a497c901710f53e065158f8114514db6657936ba1c233a281bc8751dbe00647724efb9df640da8c9c36107aa09848c9536996fa190c5bd5367823639829a8cad90b322b5a8a1cc61228635249a850dfa1be2fca9b2c49f1cbd4d8e7288f2c9dc7162448d858aa1bf1b2c5f853398e7e1d1472f52a9922213a297ed2fd255221d26a8c0871cb94d466588ee6a5772aa495d8aa69bcb13846f284e2a6c321e48e089292379455e271890f09c9457e1ce8f78a633005c43a4efd99623c867498caf21c14c5e2af856120463cf293eccef1f4a3b82700ce0123993e1e8088aa6a45f040c098816ca6ab127429a84e0a0a312cc85e4fc989fe21ea8dcc18f20663d8a7a4d33d0791412e797904aa5f7223487b8e5f10f6140c202821d233a067c7fe533d886640927dac2e7073a4d0a85ec4c1217a461a6e9c88b0f521d347ff50a9870a42a27e5d1991faa403a983cfe702ca35c49834ef99eba466a9aecd7326b93e861ee8fa09cdb0e3c8bd5137a1220fd47ff52ed90fa189c78a4ff78c563fda7e6c88d1f9a3f02905c88d0cd243f443d81ff1ed94d2643e865523bd4d1e9a39349241548fe9a39349247d45169a491449c33386497691369ecf38649768f669f6f4bb470c8fb6a2773864976913a9deb3bd473650e39dea438a74fd2ed1d3d3ba69768ee8a0ff4bb483f50b5a5da42d274dd2ed1d3544c69768e1922613bde70c8ef69d333a6477c520fa5da483a75bd3491d6d450e9a49142a27b4d1c89e4fa99c323ea2773d3471dcd43869a390e0a4134d249044d49a6923522872d34921c93eae70c92ed1f5544d69768e1922693ec69768e191f6140de70c8a9ea58b38645504ea99d522aea7eacde91c66397a983d30707894d6630c935aa2ff22341bf923723394c4644186b726213f8e8788fe323823e2471690f6a4bf21dc87b91caa6874d0c4464d6f9ade36ac92f82349d5f1b9436e8892a1cf17ec27150ef8c564d6a8e7c88f1012473a9aecdd71e9549ee4398867126a21f4447888d02fe0e4493d88770c5a4d7410e887b21de14d4873865d22fa21d40e6935aa1cf21cc43e893524f621dc316853521ce21d40e6935aa1cf219c447887310fa4d7410e887b044221e487385db1d5e45fc0bf888d041249ec43b853521de18b41c8893510de45f40859359039e3f548cf83df1ef246740da8f85086a3ad49629321201a220a7eac88d072243bc439887d041205fc085816d22fa219c447927b10ee14d49ae821d10f60894113886f21221ea48858fd5206e3f2c79d8dd311060a7c14983a7110a1ef49a58e610eda47cc794813326be114412e88911d6a3b329acc88d072221cc43e817f21de45f48738867111e4d741108879043a4d64316927b041224d44378823101e17cc7da85ad0b66163a7dac87d02fe45f4085887b0bba) (q (ReplayFast.packedGroup 6 0x515656c8ad702865152a31cf01288d51868a390e9289f3a24743943b289d517e74f8eeea8bb49841f95451a8a20f32a2dce87288938ae72f90191c5551669ae91e4a8af0efc219832ea35323ac8d4545582822242a29c2a51e51514618b91e2a007400c464918aa89f51148a1544da83228a2a25d0dd1e02511c5a190eb229e3a24a1d9143288a3a1ca24d0e922c22dec91192a723fb44e48764ec79d8e21d28d8c05d02c138ae44184e31c5646c270cce83183243446169385185250dc8ac8d49288632c48728caf268f43847d2936a9df7397c830881321814e4644587a527e543468689390a84f509c77d540ba1a2502c9a35393a726509c8688e189ecf4e4ca138f669f6f509c7db513ba84e44ea898d42722613bbea138eee9d0343447405163a1a2458a75bd40b1d6d3a0e8688e82a413502c9044faba84e4e4c7d55135a726509c89a514ba1a2452a7d8d42727263ec2876d39321d9438e871939323f942ce9c990e32165511e9c98b30a88b43445f15443a8163172754cea915d13a6674c8ab6a8833aa4575543fa7262ccaa1ed393166d50ee8688be6a87343445f45437a816317aa1ad40b18c150ce74c8ab4a863305c5fd8ef598663bd2a0cca2b20e25062a17c3e306be4682a16c3d106ca096c1cd81111f254ff600b8ec6a47f27dc74f5143a81630146008c1d186245a47379143247e317c7f193fca0eb3dd444650d7a04247627b2c6251ec93e1e7c38aa8a58b2fec77acc13270f502c9c34ea3a44e3a8a9c3cc2f270d41ae43d8195211721ec0558ffca0db41b4845906aa0db0bec83652fda1364cec43c50e39d52438c97e887b1dea4d4457752fd9d524a9c8714ea99d323aa455a92fd10f24b1486b8abea5fb3a64754909515694346868888325fa41d444250e395d2438aa15cf75111950a60b081651ae24b7a74cce99284f29bc7a28a6ca6673ba47788ef3148641c474f5253808640049299188a0eb41d49998874a5434a8443a53b380be4eca9c4c2a52305370e17580d49cfb502c73e8dc31cc62fc47de8bff1862305c8b48c2d2711509675a81b4a84749f48994d439a8644caa10d0f10cd242fa98dce091c1e4c6a983c05f072a0a6c983541f9d5e46daa0eceaf2099506e76f801b1dc95066283887aa82f3c14a0ad2a715c14bfe6028c1b183a302c97f8bfea637406498d4f7b8d263dea9b6cd4921ca32c49b6541387ca3c728afd15f11193cc63d385c90a9e3cc29ecc6611e5e4f6287cc09121f1503ea07888ca6fb11949be541186fe0e24730540f9ba20e148ce540d9b6a36bc76c913324fe3b82a05cc5b054a3162a04c61523b94cf699e83cca7f74fec4465407a64a22129b1c58726c63b8aa02d0332359500e7928dbaa803173430986b09d7b3af444553bb88f64eea9bfc879101e383c704861d26fd4f46445861727a14f8643b919927c23f7a9ffd1991c363f2a9fecbfb22ce306461653fb84124c929fcc40503ea46727cacfdf233202e47ca4fad84423eb443c518d84aa46329eac74b23f61d3444182e727a94fde80584051f114fd61c28409204944664329118a227085c10e911310f14fce445927b27e31d2c7ff53ef9d5612047e253ed89a2162285ec82521794fae43d92cb23554f4e16493d2a7d310041bf9024a7cf47ec197829d0e9a220a9f2c40305ba40929f1c22123b947864478db508023c8a72cce5923c14f863b790f69d8f3b1c45191c8a7bf19a495953dda3e6221298ad3151115427e82a85c5213d36b643b829d05d60cc46d69190a7b71e9480353d99f0a0bac9d04d5f86da0a741c883ce9b470e449904dad9b5a368c6af53d7886a223a9eac297064d4f4e17d832ca7a3222c40488691ec138a6116901d10f21a1c4475179a2f238a29e7c87b111e10149598f22a79b46a481283bd06554f2e122905525173c548ee892f25154e9633193a4a6cf04849b353c9901e47129e3d1b111054f16167846f11054f0e0e5887ca76705fc7f34fb59f6a22329dbc88f1eb624e48e64f859f0a4edc43b53c1a0c2139a9dfcf5d2331412e7bc90a39d56428a6fecdfd1125428e7c280c9233142c67c290ff9e5e0bac8cc4fe3981a4bfc6054e53839e173443e532f911a0e3c99753618ef24732992d32511194bee97d888ca64b0e7497dc2e71ef14b960e7887ca00b1b0c43a53b9a772222c8fc90049aa3024c6a85005839e4ef443e4e5b839621f29dcd1f927724ef443e4e559caa396c8464e8da0aa47cc23d810b10e948d6201840b24694ef6446853310ee0bac1088d631ed9395e72b8f5aa7734ee49de881d10523a3444682071e8a1fec2f585e10382401497281891ef743c485f5005839607048028878a7733a3444682071e8a4ee40bf90bea047221481187e30f8a413423a8892a773223410391f927720e4499b53b9911a081c9dc83911ef54ee60e590f1277a207441487fd0bd617842f181c1035208fc43c91bf218212e426884bd20c212c42af92e31bc6207444682070ffa17b42f3839105d64ee443b88851f0a47cc8dd8e2725f64aac44787d523994ef60e088791e8a4ef499a888d040e47e49928877233a4cdc0e58e8d0ffa1fec2f585e10bc6179c9b0888f080a21ec7298f3d1fc6431c0c490ff200a134440f91bc9ca739548e190f125454d8643c8f4510124d84729817f217e10ec858536190f2) (ReplayFast.packedGroup 6 0x447c8fc83d320524cfc43d888f288a407420283dd10fa41ac8ef892323b141ae4479021272e41ac819501d911e21ec08393cf02fa0e4480e821d1e4e47643f79322a88b14f40e5887ca84f509c446821107220bac7bc542783962234a1d943f0e961874334853d223e16148ec543f838621e2a1eccaf1b1643929f8c7a927e14f468fc83d327a1434674190d0a847508c447533ba41e3ba45158a29016a4ceaa1ccabf15c243747448f87292952d61ca82511ec704341b18f92a0f3220c60692e722c6489a975d2eb20f14fc6445862b27e1435e10b90d6a353223c7c691a91ec534fe69f94b4a86f17f477151418d0a1a0c88a4ee79e163b9c65891451b17519c6c58f08a10321d48409082a6130e9c9848f26a1b3040486c54439f1a510c7304f07a042090c8ec54b5a57222441d594b4a8870d6c1e3513d9e4a417a790d4671e4244ca6dec879031606d482f8dbd24993ade75b913c9dcf3adc7735209a4123b9a784cf0928855106a208f069d533aa48a05435a882450274cce9915993bde74c8acaa86750cc5654eef9dde3bda786cf0d28693c2e78594369d173a2ca1c4f079e0e50f28a0d14128793c16782943ea27f44fca1f4ef39de6509a926cdd72499408e3f09022a4a7494c43a4f3b9e76222aa55d4ab10f54f3e10793ce9f5b188c7d64f959f2a21da6b2cdc71ac9357e0be8d5ea17b245485e5333842641926c7c0851b1d4d269a4887ca637384498d542fa85e222a9f2d3e511194e969d2887ca7eb4fd4446528d9e8a4a327aacf451ea9476e8ed887ca95b0e34a564fab9f5621eaa1dc1cb10f94d2e08a934aa0773e1481d4ed5a3f23b52744cad9027e2b5aa18c883181a4b9ca18515996862b1c8ac4e859d524504a1e8b4b1f76452474294391806306ca198acb15ca44fca1f8b471f72451c744943b17fe305c61990e322ba452c9028eff195a5234a5c9333270e509c6098ab1288a2feaa5dc265112144be3cf85590b0d49269239248a94f301460d8c01182e30cca539435225d52e664f925119413d962ae8f64a96f156c7b254b58746398280ac88505d22214031829720294d262999348a39f1d2c9ba5391911618ac9c8544798364bfc6064f039e06511a85dc88520a64ad27a0cf411cad3a3e9c28e8f2175395e44788091cae473aa59c20d021602347f554b1981a4812a57c87520af042c7f55245a4da398c9228ee09d47221461c8fbd27094bbe2e493449cdf4dfc94d5169a2d250d2941ce85287149269249282a8e7304ca3950b58ce61ac2a0cc7a51fed4c7e514931f2831376ea4a9138a0ff41fc6ed90b4a88b2b1ca22507b911e19f483d523fa47e50e277fceff1cde4bbc6184ec18e9a3b029b6c1c510f145ae445874d22d545665709462a70b3a0c8688c19185e30a49c29159286e510c9b6512190f6080c8108e5d246a4482924c4bb24913c06902944aa683222c3a19340a8f321ec5bd92c521d251e291fd1491d09400e106900320be40ac1f08f249de3483c778942715623bdc5538eef036e48faa22d44515c23c02a50d4a121d149167de9142a1cf439c8e254a38a7a528c6ec549d9d3e52728edd1db123e477a79dce631e764912743d0930b153eae0fe80af026e47b275dc0bf23d944be8a18ee119ce3b84672926d0fae44bc75d8fab226a4584743944518023a0c60b8c131d453ac675891d6a673222c72f933920ad3c868728f20a95b044493254ab9e4a398420790aea363042c8d854a99d5a46f2829d31720a5526e777949aa94f45a478692ef18593c6643e8f451e32528e49691d89f533ea497394a31ddd52967789426a62b222c30b9314a9473bd474f545fa8be3ea2a50d0eb293f2b84a318b42a3c3402c8e1530188124c02a44cc2919624564a448e92a62b202498a549d9dde52726d7cdaf23c147f68fe915aa93b456ca4dcfa923fb47f49115499a84e3bc47798a45292f4be474f5167a2ce50daa4aceef1f51524e8ad8e18a92341542e690bea827223c2029412a91f453c968548d93ee41444fc548b95b204d456b5489995e510c8725487a47a450aa3cd1391d0e43b4a2292231802456ca3c4d759aea3b1aa42ceaf211951567359114a72719ec88a51f79a3e47da751cc2f1852459c8ac943728863bf66a490e51df9505ea198acb28823ba4778942715622b1c5738f07287a2d2c7dd9417287e2d1c7dc914d1d0a50e48988fb71e06511c5a190eb229e3a24a1d8c05183643a474394451802305c6199169286a438c8a8914b240a3bfc876922322b6502c74190d1185e459ca1b8d4919623a4c65790e528863a8c8b1939317e62fc413a9454a9073a1ca228c0128e951fea238f03254e44e2a40c88d29020baca3f81af1ef15206108888ca8ff0e44446547da2863b82a3dce5d20660b141974ffb80ba3feaa3ccc1d28e951de1d7829507993b7e43a8ee51dbe004400a8890a8eb3a0c60c90d128e730cca39541ba83621d2938c87924e2397aa39ce6f270d51c649791dca833506472f4efb9df621e2a37ce7b1cc13fee0be8ffaa8db071c43c546b97f632bc6099469a1ca30a4a33d1592885508ea1190b6a2f70e548bd5465a28e4b46744943aa58b2b6494c8ad6a19f220c60590cf25893c067808e87288e4b42836c29d20d93bd65158eb114514b1660b92c4a71f0c0c9c7540ba8163a0c7f18c191de9))) (q (q (ReplayFast.packedGroup 6 0x494c27185890bfa4c42918c17d0c4e2afc5da9055111a0f4c68683dd07b647e4a5f82eb2982366c1958d1d15de08446568b3b21c6220c60587a9273a3d4c8cf887126663e7c7c5888f1e6e508c8058401083e10e487c8e5d16f63e9c99e82ff0606448c2c48587223a4c4484a85ff21fa17cca198b5324624f0ca1a91ff110a30e402e814b1696452c43a8ad71f76156495f8ae522923ef489f9283168e48147dc9207228e4b4497f8e7d1d820664730531187ba39741ed8879031e40440e2921123ca464404d9156a247119c43a805d20020352760c17b03064154a5f8cad0b12161c88e85650be648c44428c392786015c02e814b112221d42ac8e7d1cc200748f453c390f652fc17582112786365a918c87b297e0bac108923100c64f0e32a92e8a9832234175821129820e447bc54c1853a5302929c46310ea017492980d4a983069c152888d0422530443e80e927864a7c441846f230618ac8fc83d31ea6223c7d4887924ae0bac76090bf276a448c0d58225043a221498886b50d7221d402e91b1213a03548c48ecd23920e146a68d59008a35e4a138e9d008d3b06a60817f10f95306a6082a5111a0bac108892b10d221c49998f8b10f60e44151829505360a747bc9343110a220c8fc83dd1ac63b0494f931108de467c43a91831e6e042c02e91b10d72417c1e083bf02f63e746ad8d6928a1356e43a805d0216223c175821120ba035432a8d5b279640cc8f14f01a5063c02a60c88d05d60844316929f223e0e447bc4dbda5ba47528c7c1e102d13c3e1ed81b4a847508c787540da81a3c3a85bd0b71e1d3b6676c8f0ea69f4d3c8ab52578f36495a7b4d251065146be2fe9156a0930f1c82483c4a49b1d343d48ebea007214c42a8ce71942400c77050f382462242801cc0d16aa2cec8718b7d23fe452c577887b254e3aa45a58fbb22924a0c9029071241e21e446f8fab11063faca5f80e51422039c0708cad148a3bc4a528ac71dee2b845729463227e2d0c5a390eb1f7243a48a3945b25a230046028c1d182e3bfc6199431270e304c5fd90a720e6400c0958ebaa87b489c7858d49196250f49a3501587063c9a86bc3cd11b60f1a840c669269141261c68f8ca677053c0a492dea6db40cc8d45125854a0a7494f93111bb31d344414e9181d23d1478c91d910f640d40ca8e90a237043c083810b223621d2a37d46f2531509ea13887aa49348f4924846109c54fc65729440a0532ac474c54bf911a0e444468211297e0bac7bc52c183ae0734445887310f952fe44694bf07a649ec4454ee7a44e3b9a721c8791c864b0299fc7bd0f823cf2a5fd4bf111622341c883d304223de4175888ca9470e14204842ca97f22341c8888d297e08447bc82eb11195116730835b079952fe44683910e9618ac446911f297e415491954bf911a0e44a5f80e9288a1d2c315888d223e1e841ed83d323f2528c99f8211226e40a43d294bf1e8a445c9f8888307ba21f46ec91d91e324494810936d206a21ec7d5933b287e16c48129235064a038419180e7264e05ec824902b259a118c84052cd90f2138c2c89187259a479299dc88d07a651148fc93f1181a2cec55f874b0c56447c3d083db29464cfc43c92f728664bd457294411696438c5aa8fbb22a22ed48a594bf1e322df48a49283240a0f74108887d1e8a47649b68a11267621ec8389021206a3eac7b091251bb23c3c89b90290f4a445c86b8ed926064b2467788831a1a393c577913f168e3ee48a392d1180a306c77f83250632038419180e7264e0f340bd907317fe305c619901521e630e48b492b9246a48dc68e92fd22663a7c7708ef315622b1c5709463168643ac874945b17f6304c61791671a923adc65990e528ce30a46118fbd1b0e398c4488e731aca398295cc87b256642bc95c924ca1e721ec43c911700c643cc27084e30a364124058902b230e46bc13581a71ed140564418885202a018c8c78d87034e36f286bcf4510ae03a48ec54a3911a0e443a5862b111a447ca5190552465528ea5f80e9297e3d1431591f9111a0f4c81483db10fa476478c9021279d3ea60e0887ca97f52fc43e888d07a647e49f888830e9618ac9d7911ea41350cc572944116963eec8a492831e0a2d1c7dc914725a2301460d8c3122d2438c8ae914b240a481c8a1920928b632c48748d4921d6459c5a18c2d1e06305c89c8fa917fd52fe44683d323f24fc4441874b0c56447c3d29137297e41541c89326a97f22343a594bf27a221e4315911f224a14f488b87a507a647e49f88883205244dc1088391294621ec0e090d71bb24764a6094c3246a48dc6d6943f264e35b60ae8fe89b5b21e443d818b223e0f6c1c887a5226e0f74108829d079a069c99381831b5a43bc28d887522f201748f2935d02c536b614e8879031608448c8905b1b5a0cc48f28d6d1e95530e446839104224092a60c1c510f1528e446874b23f20f4c31593f11106447c9d794a2a97f18ac3a5888d223e52fc82a8391246552fe446853d07a647e49f888830c5640a43a5911f07b64ebc8ec94a320424f3a892c2eb111950fe3328f72a2070e4499b91272206223aa13d299028951160e5887d0a7a5114a13887b287e1874446821107220bac216840521fa223c8ef88092426075489254bd9e3a40766e391aca88b072c4468211287e1874a1383db0e96) (ReplayFast.packedGroup 6 0x8441c8817f217e48cc87893451ff221d40da805d1d5a07649744edb838221f27d4d33310fa22347d490910f4a4a7c7e34fa9911a0f4c8fc8fa9111e18b47a94fa9911a4e7420f83d323f24ccc7658fa910f2186c8cf8211297e21f40748fa910f20bac95193b50872411c9348e45110621d4237805d0b1217f476d539d911a08448325333a6662234175821107223de2999d231111a0bac999865310f63e2c4468391111a0f4c8fc8ecb273a3034a5f913701d22ed491893330ca62df459d8abf0cca291443d9071241e5294313911f0f42393c89593111e8a17148ec8f611e6e41ac9e88b5507b621e497b8ab1158e2b849818cef1a1a347442b8ed922663b8442a8ca10cee19e481a902111060394508911707ba0bac1088cad204a48cc20592fd0b62055c0ae92cd265a11842359297187248f4904506b90f60f74108888f080a41aa999c88d042252fc17591371d9648c42e286271e2e4c44434888f27d23d1407491dd2042039488b83d307ba0f6c8fc839126663e7c7fd8879288a42443d487a1253e48cc1e6888328f6055c0ae842f1f1a063c98c84e3259a461c2a88d7524c54c6623193191d9151164479117297e467c9a28ff91bca21d4237805d11063b2414e947b002e511289bc627226e4a746cb869b222d4a7691891370cca52fc44682eb0ca621ec6c983d307ba47e4313821123224a748338d9b11064a7c9ce8f531eee223c20f9033279944de89b8869111e22349888627297e0bac1088391266640049bc8d63222d4006848929f267a0caa9bcc88d042244dc9998d63297e3e7c1758ecb10d2223c9f483d307ba0f6c8fc92310b8a189c7fc919f268a4de443a8de500ba11bc06a8883200241b289bc88d26220f4c8fc92310c4e0bac1088d97223e44dc9ce88830b8a189c1c893af264e53046b653799d9652fc44682eb26f2220c3d492310b8a189c81f887510d2223c9e9821126663e7c7c5805d0216402c72e887b25ba448c9b181c50b2e475443c4ecb820e3b2c0e5887c9d973b2c91885c5111a084479c862905d621a49de8f6d111e445c7f581cb1ff621e2765cf390c523b2c9de91169b530bdc17e90f89d973ce444682111fd621e40e581b50c5248c4765888f206a36a449193bd27293b2e79c888d04223fac43c81cb0c5248c41758ecb12464ef47b690fd23bd3b2e446821105d648c479c8feb10f2072c3148ffb1ed936a60e593bd23b13ce679c81cb10f9365e75a8089011a21d423184e52462154488b8533111a0f4c8fc94bf05d6084488f8f61273a4a7c71688830656366c6cb90f91d5639e46d48ecb232a37ac72f86bf110a0e3c8c64f39839618b479c8869111e48c42e2888d0422070c43c8ffb26654f3619593cd253e3baa7fdc40521fa358c43d865323b93ce64469137223e4a7c3d28f38a6db21ec0ca819326d936f602e85a71b7953063328f7ea4632234175821124620e447bc5231834e22341e98d0d07ba0f6ca5f923101d221f40728629176a284407380e11e8a530468e8aef05d608446568b3b21c63fec84887a9110630346b98abf0f4a445c3d092f5072241947549233079a402c92e8b4b20aa05eca3b909527a243f484d8ff52866223ca1191dd1dd22b947d393e5080a515c21a842f1ca244fc43d8b7b058a138c2708b47293219548ae8ef51cba454c5588a4522963a7c8a48ac7292a4a0c5709139240a518c8768b4322aa45948a390e925a2516c6028c011836305c77f947518664e1c8ad8c131ece2fec9b89073094a363aa3bcffb1ae61e944468391246605ec82a909129820844832925d079a33bc9188f4501d221f40728629222e2afc3d483d31a1a0f741ed91f9176a039c0708d1d28ee223c76c886922664bb47b08f1923b23cdc8109235206a400c060851b23da4d74921547790f20f34832911727ca51dc7c68e51031a138c8c3926326ba04748d3905e9ae753044468ffb21221e9479c4ffb911a0f4c1ee83db23f248c4074887d01ca18a47a294c105d6084488f8f53233e21c49998f9f1f16223c805841f08023fec88b8e5109c6379482a86970d1e427c81e83c91aee35cc09a91c30bee21e48c392629ca311bc231888310ea017482f8ec91af251167c694449bcb138c6f2911d0b1238b46ee8e510bfa21e476b91872022206440d921f244215b46f084c29ff722341e994bf246203a443e80e50c5247e47a9888f223e4ccc200841f10e208447cf83dd07b6039c0708f4529820bac0be8f39250e42947fd8f7d24aa40f4a148883245a21d41d883af065e35dc6bc8133017e0314232889109c6070c0938879097e47bc7328d9d1cb948c644682eb042248c41c88f78a4635304446923110fa48e484887a51f8d48e64468211246248e4a5f82eb298218b48fc83d3217e3d4c4478391208d48e6918817f10f948c60d394bf29822234175832b2462189c92a83912465495644683d323f2530488f8f5310e24ccc447841f24a948c60bf9230a623189c43887a5223d48c682a94c1297e2234175821102fa189c9189311222e358c299923920494c46a5f94c1111a0bac19382d10c4e366c1958211262242443d2839120ca4cf46d58d63111e494c9ba886925da476428d866f20b621ea988d4bf29822234175832705a2189c1e991f91b360cac108911f1ea6467c9998f9f111e3cdc20084391ac6)) (q (ReplayFast.packedGroup 6 0x8748ee4d639ac647629cccd6321fa4e6295dc88d05d652fc0d7888d0722084c7bc5077a0ee21d26edd0eb22ca2d5487690951bb54bfe656888f28463e9c97f4e818bf24772745cea916963eec8a48ef715ca44fc5a38fb9228e3a2c87191ff1d024b4460292011dde2b1c5709463168643ac874945b1802450c60e94751f7a456c95d949aa7cf438c8ff914b241e3bc4a528e99158e50d45738b4b227e3eec5a391491f724a0c8a392d1180a480483f8ae128c62d0c87590e928b6300460e947522b6488c8769139292a44ec55381b713ed48de8fd93c509c1354e08181111cc141962b991bca61b09749864f4f89ce24242754ff38ac2117c96b539ba0aa05fc9cd4f9182fa4902a5fc20d297d50263349408a3b343f48ec54bfa97e22341758f90a97f52fc44583d31119418e98b908c9e37222c167829d1e36468280ad2ad1db14bfe44192ff1dfe302c6009143182e407c61990ce9b6336c480a53338962125c27554bfa97e2234175933323f6418c49988831fe63d3c43e4ff3a666418c4998883053a424444683911fe641543f783c49fe722341c88ff320ca52fc8319333106620bc499888323f60bac7a7829d064e3d146a990fd10f2402c91b902101ce03849f388272122084478c887b080a062c4478fab0f421e9488583cd02f636344488d65296649e473090591b524362a59c88d07224ccc8318933110652fc14e909120ca20cc41791fb05d63d3c1938f451aa643f443c8ff31e3221ec0e187a5079a1e84202888f031652cc43a900b246a40843a493e7104e08440868e2f1fd6494487c905921923d947ec4ff3911a4194a5f9063266620bc499888305d60a74805874927ce209c10883db07ba107c99ed0910f421e941e6933d111e49e492890589aa742448ec90550fde0e449935065911a08448325063a0c62234175821107223de2831d0631aa61714a5f888d05d64ccc9f38ff3062e1d344418749122a039c07080e92462107c1e983dd07b647e46d5900b20c6354c82a82111e92223c4349251200e202443c85cd207a50a49408da31b6a063408080571e4e36346dd887b1da604a4337841b2436485c11d82371af53d2682a82eb042217347a44ff3911a3fcc9995063a6662234175887d01d23d42918c88d042241926a9d333297e223417582111aa63d1407480e101ce21f448a92310122021404680bd10ea4f9c831888f10d2476478c8e91204219cc43d912123da432443c82f91afa06940e19345256a44a48795231911a0bac108923107223de2918d333297e223417593e72462354c3a68883053a2454074887d04220f6c1ee841f1d763c5c4348871111e10cc2009033267a3df41ad93451cc221d4082801700ba3b1a78bd4bf1aa603a443e888d24624ccc48a8f4523b243f443c91f907a6401c79b8f19246e408417593e707ba3a4478b8ebb07b636ac3a68883053a039c07091fb042216c481581c30b1e40448644ebba97e354c0728a112666223417593e7246236ac1ee92fd1dd234741e98d0d083e0f6c805874d11060a7460687430e9224540748bb510fa039c0708f45042232b459d90e315de3fe475d886910e23e2c4479423250e21ec5bd8fa705fe0bec21c8401086240cc99e8f49157e4c7ca4c835b02f6394474f8ef71cc2161c2c4943503323dac5a58aa722ba2ac48a58ac715ce44fc5a3915322924a0c902933121fa158c8ee8655148a525486e9463168645548a392d1180a417c5a990eb28f2156443a805d27f9417e0dd85f520be02fc02b91ef003a224282fd05f231604d4758533190f247949988d61112204cc8f44ebba66652fc6a989151ff222341e983dd07b647e417593e7246236ac3a68883053a03a443e80e701c23d148fd821123b23c648038e91204243f443d8f3710f240ac8648dc5227a3c9475d502b90f23eac43d88831cba40ac834927502563c941ad8dc5215647948b88d3f23a148c6446821120c93b2e8538e84a62b21a498a4d53a66622341758f50a6672234999887d1aa64a7c3d290911f8d354e6a98ecb0c56023443a8463246215447d485869aa7354c91885ab27393ea691885ab2739354e999887d111a354c84887a5253e3f1a6a9cd53111a3ea47f4905d1d96186c9ce933310fa03a491882eb042207349a2887524d6220c816810f1f32464428d8517201949ae20594bf01d20bac1088f4f24d6416c83381950a36145c6e181b51b7a139a7f4d05d111a4e74999887d01d248c4175821110f619747bc815f1fd141767658d530c3622347d4939d266621f4074923105d647e41e98f53111e101443d865d0b624174971846310e9354e999887d038221e27d4d33310fa22347d490910f4a4a7c7e34fa99f5221e444682eb0422354c7b6861b273a4ccc43e80e924622234175821123f20f741e98f53233e223c10e90d3033e40cc6c9865d2115354e9ce933310fa03a4918888d05d6084443d865d204a057c7f44fa9a666070443e539da97e4ccc43e80e9246222341758211273a3ea4042808d10ea15440d5926b1106354c99788849b7b12fc01191ee9f533ea4446821105d60e447bc4fa9a66621f44468211246252fc0748fa9038221e482a92e50c5a42fc9ce900b05d647e420f92331ea6223c20290471c8a36f443a4fa99d9622349189333273a402c7d48edb10f2186c43e80e905d6) (ReplayFast.packedGroup 6 0x12c425c84bd09c21d1c3699019251e16248b99361212537c695d887724623474446865510f647d4471919d080a3b64a09888f10d2343c8998a43142241149a182e325fa3ba4a52886b19de3e147178f97195a1a7c5da8b7d0cc62cec8718aef254e3aa45a5915d264a30e444285330c5a220c6058f4f03aa2afc0e3846f296637c477b887916a61384515919715ca425425a84b109723eec3a390191d3e11d489f8ab1229252e49239495168e2b1c9054df18c5a4aec43b853311063d3c6f48df1181648c468e888d0caa21ec8fa88e3233a101476c9413111e21a4687913314862844822934305c64bf477494a510d633bc7c28e2f1f2e32b434f8bb516fa198c59d90e315de4a9c7548b4b22ba4c9461c8885038e11bca59887916a613840ea9095263612e47dd874720322afca198ab122924a3ca5c92cb248e2b945638a29227e3a7c5a3949524173ee47808ee119ce45cc6725413a46247d447192bb10ee38bc4469325110a195443d86630a6618b4a09920b278a41542e085cb0b9a1a2489390c507223e1499b8e8d2652220c23790d9036a427c0e38eb5026221e491b9197201a3d3c2708db11bd2468425c90190796421c3ed92aaa1b3043c08590d910e94f1690592bb10ee18b40e388790ce6073c80d520ba57621dc918865510f647d44719127111d504e47192bb10ee48c4717865510f606540c58879282622348fa862d033a073c80d90550722463aa09c88d204219cca09920aa31f463c8ce4ef9a1ee3be2918c62d257621dc29988e324621734446820f264a22149e2886b039e47747da887b0cd2071c43c4fb5a042238c447888d1f6a4aec43b8533080a3db47c2929110ea3644334946ca78b18b491885cd257621dc0e78f7ea46348c49e28d8d1d6a17a44718fab0afa15fc446820f264a3f4c4424fab9f6a223495d88770a66238c1078feb039e3eaa6c6d3c50c5a4aec43b853311c6073c446820f07224c949a188851f0a46647468d8d23b94f1643d81f7246218b495d88770a66238c0e79325224e221444794710afe15f47e9538b8aa64e2a918c88d246211bc44193c520aa394c87c53c5839e071c43c820f2462118c43a846f11064f143168fb5257621dc29988e328e23c548ee9409111e408487e887b285a4acc6c894a31f1650bc7304d9190f621dc7c282e3282636440438195036a4b0c24e91caa8270b8c16e888f2066504c72e4e818722467287cc391265148c60e7862d2462221487c8e8128223f4c0ea85869fa7171482a862d1f6a4aec43b853311c6223484f83911fa63a3499481612686220c7c290a31cfe466c6f3849f03c23f247154db186c236c47b751db836a3ab48605411841e2232740c1d51d02083c4464e81a12243e431692bb10ee14cc91888851f6a238c74090550af250448ed883126ee3f7c928919923e60e44446537790ee3ad424a849d093e3fac0da8ead26ee40c47a18f5d1e6e39e48d08f1f032a21ec87b888d23360e448f954119f6a18b482a85cb0b82221495d88770a66238c8108d8d10f650449598df31d6a12740da9035224e223a6f9d091110a21dc91b84eb09c23f7c6f9883524a237a478d90c32332220c43c91f30da21b3c80c84b9266a3abc8d24d8d8cd2071c43c5411a57621dc471941103c236347468e7f1f0a4d0a73fd2bb10ee14cc8cc93a1284936361c8888ca823427c4464e81a12218b495d88770a663ed447194711e2a47742c8888f10623a0475a849d1fd606d443c86690bf221ec8ab819323f646841f1888d21fa50448ce50f98c5a4aec43b8533246222147b288e30b9a51c478a91dd111a223c4389021041e43e43d38883038e0754167942d285e21e43348d8d21fa39fc9c650f98c5a17340ea8586a46348c42e692bb10ee18b487c81d50b0d48c60ea8fb5257621dc299862d11c648c42e2937b0b0e164479988751d02464c9b78eb5093a0a6c31688e3072a45ec1e693cb02fe0564a3891dd1fd606d4447887923724b1c21793dea46348c4107888ca60f1d0425e9156a4630e547da92bb10ee14cc316923120aa05849838eab1c3948c61ca8fb5257621dc299862d11c6161c2c88f331d0245ec75a849b093a05fc43a81b523ba432c8c9936f1aee4b1a7dad2bb10ee14cc316810f11a2042c43a84631eca3ed44424e1d90ee21d424d91991c3a403a7b2c87710ea126c23d92911c3a3f7a87cc7ed210a3dfa963d021053640d48dc888f1f1a0f8c96383cc9d0348dc27584e1106a430c0e78e8110f1494628884eb24a213829bdd2bb10ee14cc9bd84790936118c9ad900f09d6494670a92509c3b13ac2708e1d24a3388c7ea4e2f8cca198491ad4bf10ed436624d8fd09b5343a4a248b7d292e52526b2c6551aca21ea92fd0550b8a4c241e4536d9d56120489e51b9a06a223c8dc88790cd24db2961d2c310f546e60c691b8a197017c865529190ee11ec9484e1188de4472706c8771c1a384424a925ea967172c236870d08ee39a2a23cc05288d501643d888f1e4a4acc8138f8d28093ebe16e8fae9acb22341c284091fa544be897854b25d536362e6861325b1479e7fe88d723cd3c068a58f00a5634084339866f256221e27d5d40910f13c66231804310e950063349400a937491c70c4d419b92420aa38d4711e294f8e81093e2a8bf517c89c4fe19fc2350478851d9a042))))) (q (q (q (ReplayFast.packedGroup 6 0x21dc29990ef10ea21a444788731f4e3e7c4388d0d1a3a508c4468391195a195482a85c50b82172c347816124662bbc755805f233e518c4428c39168645548a6928329623824712c49f27c152c695d88770a6643bc52193a91c5a203c8ab8b5508de52c471253a9a57621dc32a85332512512e24a8ef89c4b4bf497c8a111cee38b47128e5d206e44eca2593a924913be677c88769eff4aec43b8655176a4d2484094c11efe19bc5aa90550b9a223c57791f91ba6220c95d8a4310ee2844686888b111a34741ed83dd0722508c990839f1f1a4c247c3948b16f649dc3a58749195a52347d3949ca4ef222c7ff929f2215404e0e081a7034647e495d88770c5a222c43d9013275649dc80d8dd329824154441888d07b60e449428f26a4ef21ec434888d111e08ac93b5013838607040d78b3b034e068c0cf862d2042404c33981bd111a0f6c9e75013a0262d548108bb5157e4aec43b85331422222c446930124ee53045778f611e6e47e44459021111a49dc6e9888307b634744fc92bb10ee14cc6868391053a4f3c33b867910a6215442888572706339c6508ed922664c449f9874b2466455c87784e7273611ac23088750a1e146424a849f1fde507c99c531191060a74446839115de0f6c9808f8707ba2d5443d92a716fa2afc95d8a4310ee2844656949d1dc2483467785cd0f4a4c448fd874924b63d6419790251b5635ac8538f271e4a398489e818302f60f0c8f68d452422404408e92b5112221d46c49082a14f2d5477494a51dee4fc45a58fbb22924a0c5728ab1158e2b847828b471f72451c9689447181a518c5a190eb21d2516c6008c171866220c8538dc517f648448648c13145239746178e9f1ce23c34a4a8e5f227243b4911915b22c6489c7858d4919624dac65790e528ce3c2461d92472449496e441829d26020f741ed842105ba4acc7fe8e611b8a0d6c92d921123ca39741948d671b4e45c48e88d5725713d868fc8dd3181a220c44683db1f0e0f7468e887b254e2df45da8d0d11163d8480391fb0e961d2484887a519de4a7c1c883c521ae415478a929508424acc93f8e611f1a429c4478ed91d0a4ab293bc3dd07b649dc43d5013a04221ec95d88770a66222c809888d07b60f74a2c927790d23e2c4478421279e0faca025459911a4c041ee83db23f2222c7b08dd3200e47ec3a58749110642443d2929f0722435c99390551e2a4a542109459256649da94ac88d253e0cbc94a933ca0273cdc8108abf111622341ed930120264f3c4978f37204222341ed93cf26020f745aa8bb523f24aec5218877142234346e98883272232b4a608aef27ea1084a2c92b11cc20d6c14e90d6a0270f741ed87a5262213543a4905123ca17348095301a60221ea9facd1d111a3cdc43d92a716fa33bc1c893cf27ea41d4812885310aa3e1c76c840b19ce328489992fd293a3b82a60d2bb10ee1714a605391976a2df45aa887b254e4aec5218877142222341ee8f81294a3bdc9f88b4b1f76452494190e323fe452c8fc8dd3181a48144418ae507b6347479b90210a663434445939127e61d2c67790910f424a7c8778391279e4bdc43a83c521ae215c96493031562415476c8ac7287e44cc5708aef1dc23c14a318b4716863ee4875914721d24b44a2d944718023bfc60b8c331fde51649fa902508164bf48c391e51b964d7473090cb1ce6506c61c8f3b1d3645a47de9495185a44e48b390ed1a92488c75b915b19664344a34545988420b74857918728b13fbe44282e71fdd504e0eb8d658c5a238c95d88770a6648c48fa8d65264a2214a0986972686043c0858101021a3fe443a8e61212220c424d847b246e41dc8d08fd10d863734441829d1e214d0e95d8877246219545be86631676438c7178aef10f64a9c7548b4b22ba504c34f8bb52296238c34691f5264a30e44428a43142218b49a18eb50a1e125424f81b5038e07545158ead10f22d4c55f920f213642547dd9433294a3a7c558914915ca52545639283227e437489c8b4728c643b47dc8b432446451c875915b25a243a4602944728b648046008e8310d6449c4474e83a1a23a0c60c8c2f22ce30cc8b48f97195a34746779127111e3b64434912d1df6343ca3a8d49248e52248995343911a0e4495d8877246219545be86631676438c7178aef10f64a9c7548b4b22ba504c34f8bb52296238c7cb8cad0d1a1a5c8fa888d264a30e44428d651a3a290c508862d233a41149a19337080a3e14171888f1db24bf4434886b1dd2343c67794a5226637c4167928726520d9c14e90c3157e060c0bd91a121ae21e45a98ef71e6e42547dd8ae51562452489f8ac725062d1c5708fb928c6451c5a192d121d63014874920128b63d3c6068d87109232847688da521063c4443a86c3296e42242ac8fd89da30ed443c90951b8e2d4c55f92fd111e30e459d8aef148621dc7688e5d202e0fcc0ca9215036a021c6ae88751dba52dca0b8fd91a9e39ec8f8913ca93b3ba4a528ef715ca44fc5a38fb9228e4b445588ac715c2518c5a190eb21d2516c6008ea916963eec8a4928321c645748a58c052402511c77f943128ea405ca4e4d879b8e3cdc67391cd1dc2361c64f8da1060251747684d879802511c77f8dc72862450c7688c2307e6361c93054b39c16491ca5c91429e9f223c95d88770a663d3c23794b3096a) (q (ReplayFast.packedGroup 6 0x3e8c9bd888f111621a42e29055257621dc299887911be0704852888ca3bf3c9c792810f0216059443a8eab08c63872852c29d07224a149938363214a477c810866f2602500c43d50a58caa21ec8ce8f27020240f28fac88b26f6223c4348fa3257621dc299862d119e072c0e1887921024e54339887b23ea38bc331901b111a415485288830b9a4a1a852c88d111621a495d88770e9a4df48b58ebf10ea42441c890a502c204c48c793370796436c7fa80291f254dee7d192bb10ee2234107937b0caa449c43d501da03a4e5a9bdd37b111a083c68e8aef1f464aec43b8533148628443168d0d11163d5c82a93cb049651c48ee8f73176a3c5465688711f3e3e9c9929423110a30e40be9127072245fc55f887b16f63de497c94090cd619b47c282e3241e21e45aa929125fa529446f8ef110ea3a7c77b8ac702164c3ca1a8ae708ee42cc89f91ff169a3eec8a49043110652b4a1c8d79248e48f475a84611d2e472a821d2bb10ee14cc8069043093a3faaa1cc87502162afc10794ad1f0e50e46bc949528c606b48218b49167630347dc8f009eaf4dec7d1888b111a083c95d88770a6618b4893839110f646747bc8f5702164c2c88d88751b4637649ad4f57a57621dc2998f851c1a083c31681611d56428c8cd8e7f093e13fc75688df1eae49c29b2c49526c937366e690829e6b22340fd8f34a6f738bc7d192bb10ee18b4445937b10ea2234740887911be379c809930f07223de2987cf85021639fa6f3c20f1119425e12c82cb212d3a06446820f111a171471792bb10ee14cc3168e8123ba07048098de71f0a0e447bc5013911a12047978885071e3de26f3ce2f257621dc299937b10ea379c8cd9199093e404c27f92711d5a042c73f5013a24e21ea740c88d21fa3a0285ac86921693e8e4468fa30b9a404aa4ed4b929393f761738fdca027222c7d1887107b6404c43c81a3033e47e495d88770a6618b478387a520124464447930f1b66500495994aaa8034aec43b85330caa5002987d2bb10ee101498793989b6736cc7914fa387ba0f6c8098879034e068c8fc92bb10ee14cc316888b07223e8c4419315111e4a246f2887b080a4d340be93231e4e501471791d8a69b222c3a687a908de4d342c44de591161d3498a92bb10ee14cc31686550cd25024358824303963e7c6f252899f46220c31692bb10ee222c3a6937d10ea47e48098879262a069c0d1819f0f524154447839107ba0f6c8fc92bb10ee14cc445911f233e1a5c79b928910f6101483a8f8505ce2214746919b2332127c9f58f25026242648d4c30f23514a26407869720aa4aec43b853325120584755805f110a38949d45289901e1a3c34b92bb10ee14cc2d385ad2512127c27390b10bee3ddc8f09024a5134aec43b853321ee4a248cd84951f0a397c7bb8e3123a53e8e1c883dd07b6404c43c81a7034606ac8fc92bb10ee18b44458fa3261a41542e2923324ee4a048038f27101221ec840824d04863fb2986cfa3053a0f741ed901310f2068c8fc92bb10ee14cc316888b1e0e4c3480393af2102406c3398dc6a61b4aec43b85331f4618b478383dd07b6404c43c81a7034606ac8fc888b1e6e202498693ce9f47404c43c9287212a2afc14e83dd07b6426c5a981af1676069c0d181ab23f24aec43b8533148628443168d0d111621a44398d1d111e32b4a118fa71f464c3443d8b7d254e3cac5da8dc723b238bc577949d0f5211bc2c4874d269b222c3d4934d2451371e447887b080a4f3ca028dc71b82435a795c87b080a090c9598f2aa61b4aec43b85330c5a222c32a9409049a090c9d78fed21de4c348cf880f1d8d3fb695d88770caa14cc3a187491ea243dc7638f851fd93e8e44588691a1a3474a118873195a223c95d8a4314223ba4a528ef715622b1c57394411696438c7dd915107220f741ed91f910ee41542e286a324be3e8c5778bb510f62deca45913f229652745708b470e9a52c2809c1af1676069c0d181ab033e4aec43b85330c5a343444581c303822afc8098f7f10d221c44468d1d07b60f741c8942326a61d0c3a68749105e220c14e93e320aa17140b08eab25124ea424d8fef10e94f8e44192bb10ee43dc4398f9f25fa21a44478fa710e222341c88cad0caa2ed455f853314862844a0493e316aa3b1c9bd8ff71fda2bbc2ac8f8525ea4bdc7bb8b7b29393b1e14e8391257621dc43a8d7927523fba9a9cbb52576290c43b92f9241e52945088ef11d322afc5638ae728822d2c871888b10e63e7c97e8e9f28723c145a3915322a2452c434888f1f4e21c46868d1d284622341c88cad0caa47e4299862d21de21d4a5891dd28124f8c336866b16aa3ee48a69283261a37944418c0d053a48147f78d79275239dc72e903726a63b1c02f8c39271e2dec8a392d12492444431d850115b247bc9f381b9036e2bbc6d7815102ba47a4a215249911a28447c293e91f0e3edc7818b4321d643a4a2d9143184a4924377846b1cd14e3e31e90751f0a466a9a9c391111e004c00b800d1f1a3e8c86b9353030605ec9c74d7990ea0e4414e8fef1d5612048f98163030605ec6bc4de591161ea4237919f1bca3cdc6d74d7990ea223c14e8ec71af2352c7c690d726a60bfc18190cd20654c3643b90ef10ea0e44704849f201a4dd4441829d1e323fbc3b793e1261a45daa58c88b2576) (ReplayFast.packedGroup 6 0x3c9a787c10d1e1d47f643d8b7d254e47f28b0d15b22c2520a840c88d07ba0b8c79a537ba6f614cc95d8876a6f74aec9be80a5014e028c0e98abf038a2d4c43c88bb039a18b4686888b26f64204960886910e232b44468d1d111e45bca118391110a30e49d09021221a3cdc4118825101e502443d8f8b224e3e1417183db1ebe0ca48198e71202d502643b865528123a34712944aa02f4254a198a4310ee223c17d9017241e52945588ac715ce5104859830305fe408444683911f4e2ed4316887b16fa4f3ca0192a7224e497c8ff822f07922b840d791dd2296060c7828b3b1c5e2d345a38aef1f763ee4a319149228e2d0c94192d121d63014874920128b6450c92393651cbe45dc35f86bd20fd3d7e434888f111a0a94892829d052a0a8c43a8883021611bc8c186b30d723d7c7df8eab00aa512c43d93cf235208c4117924ea89721dc32a944b27c146a6446886923523e2a810c88d0722223c81090fd0cd24acc812919d05c6067c1ed8dc729560c3c80e510d911618b49be81cd1176071484080a7258221c4051888d22de22149d08869111e4dec43b910d23ba195443d8f8b224e10147c282e3033e069c1ed91db233e135c3a68883053a435c26e8ff526da465a86bc3a721ad476e1c89091253e0f34a0183289feb21e444591c7218237bc7fa919f0af613b27fac87b0e861d343a488831cbe4fac14e8e3f02623c947fa90d786b6435a886c88b0c5a4df40e688bb038a420405392c1014622348b7888527420e449bd887720aa1a5c7469233233e137426b8743221a43029d0c88d072221a4447887926f621dc8fc881d2076449c8ce887b21fa1954a0492911d1a21d48cc93a10216133c8ed5081911a18b49be81c510f2073443b908110f6222c9bd8fa327564084339888f224e47e41ed9009279d3e8e44683910c5a4df40e28879039a21dc840887b11164dec7d190551e0e406c6b192b30ce6223c89391f9033e0f6c6e994ab1f1a220c767835b200e4a7c1e64fa3911a0e44316937d038a21e40e68877210221ec9bd8fa3272a223c89391f924ed4e561c8937d038a21e444592331d7d3e8e1c8887b26fa029c05181c510f218b4445874d0e96220c14e92331eb20f241e2832905c60d8ca0188090ce6401c8fc9102a807223c21e8dc6a0ff3a2c76f907e9fcf042c02f8fe6a6f7083c446537da6fa222c9bd888f28064cac95d88770a6621a43168f071f464e547fc90b52692406c9d2888d0ce640d40da8eb5201a220c8fa90ef238a3ffc27088751e6e3c641c893011fdf221414b8feea60322341c8809311063ad443c930110f63fe443b829d295a40ec82291791aa2479416293671b8a44f49b68f251cc2015402c8029232e47b408e8f71016e52ea8fac88b23ea4aec43b85330c5a4dec447940326564e547fc8fa310d242d49d2901b206a06d475a900d181a2ed459d90e326922df43398b5523fe452c577887b254e3aa45a58fbb22924a0c90288791db2343468e91331e0e223498086790cee4d0455f8a4314221d2c3a48cad07224bec7bc9337208a221461c8f8505c64a3c7c094b9291a529477b8ae5227e2d1c7dc914725a23e1c43a8ff7256a118c23d855909d6420c8cb8ddd20a23bc46f48e97259638f42618ac7248e47b42628ae102764874a318ed516864bcc80390eb10a643a48d9945b0f7633bca534f879d522d2c7dd9149250628447c094a51dee2b9489f8b471f72451c96894470e9252343a594b9195a3ad48068c0d110652b46a88f8725ce4d545588bff158e305c5708c3328c645a45a190eb21d2516c5fd8c13185e459c6a48cb120f2519c8728caf1d264384677926f26d541e68068a11185241e46128c2322b61b84911911521da517c841ca2b1452140c74b50b58c5a222c9bd888f10d2500c9959395257621dc2998fa3049a070443c90b50ce6493475f8655110621ec881c74b111a1d248fd8f5122060a741718f68a65721a495d88770a6618b471794c1216a4caa9cac88b0f4a4244a01937b111e21a495d88770c5a4e5443c86732036223494f8fc6a72b222c9bd888f0f521e947d1939508c621d40859091257621dc29988690c5a500c46f81c126924e9443d81b5253e22341c8810b1106411486b8d51058a420a9aac74b0e9232b4a46949ca72b2bbc8fa888b0f52303444187a519de1e8484892bb10ee14cc9bd888f10d218b4a018f07157e3b647d18a111a1a4e5443c8b5511be07049aa9057176a4d249d291fb0e92209c4468d1d10f62df459d829d07224c0489990d7264a431499b88851f0a0b8c7658feb1d6a420c275887508f6465c713905924f23f647c9854b0d8637e2765d2a70202043493f8e6125ee3b2c7705083910652b48418dcf1b9244f29cac88b10d24aec43b862d0ce64e54125901aa80741549be93952805415e87784e110ea3ad424e9056a6ab1d2c9aa91cf21de3ad4a575395911622341c89232a69319bc9a4537d841e2232a01c88b26f6223c4348fa3257621dc299862d28061d34806937d249a3ad424e887520ae21e2a01d4030c5a3e8c9bd888f1106222c43493410b9a171482a92bb10ee14cc75f93950caa1a6443d888d072242940ce918ea72b1d242e6829d0b8a415443492bb10ee14cc3169395049a3d447c29287264e42641b191df220e50a2943c3911119500e44185cd0c5a))) (q (q (ReplayFast.packedGroup 6 0x3c145a685e716762d1c8a9913503822d4c7dc914d25063034859915122964814a5f8a4310ee4adc74f949528fe2d0c875914f25a24eaca2d8fdd08164c9461c9447281230cc8b48eff1802221468e8ed9226620249378883297241f472e92e728622fec9068c1302fe0e449f78c2f218e40ec8b38d4919624dac65790e528ce30a46128c23203e491c370936520c2397c8cb84eb1bde4504860507da9724a9c55f943327e22b945088f0b15622b1c5708f05169a2cec5a391531f72453494194bf148621dc95b8e9f292a51fc5a190eb229e4b44a239409186645a4600926f03ee39c40ca907d1cbe06d443a924729663574977920d1dba2bbc74d93849fbb22341c8919c9f433e8489353aba1d24eaca244fa1911a3d9c43e8ff303ee3af4202908124be2afc44592d7195a1e946868619226a2edc68e91f9035e51e41ed9119297e42dc8998fa11d2a42fc863819f1fba3c94a5e8311072240927eec74d181a4a9c84a943327e22b94508874321361d247858ab1158e2b847828b4d21662d1c8a991512296290c43b92b71d3e5254a3f8b4322aa4534941920516a643ac8a792d1288e3bfc44684051fba30e44428fa70c324ec491a86370c7218cc577816b1b523aaca2d9409180230cc8b490272066434c86090fb099a3d749af502790ee221473890271eba40dc24d91969f433d9c0bf887c9caf0c4478e52d79fe6222c3d28f67111a21f430c81f71f86223c20292d723f2467c8698e5728560c449514e5787222232813c877110a39c47ae8a43187222342028a11204e48d431c8aef02d63a6c755940b232e526c9b252d791161e947f98fc3224e223a75ec88b0f4a22347b3887d0c3221bc3a58ebd223e223c1c893f89fe721e47b381c110f944d63168f6710fa44d40e7888aa26b44d47b381cf10f94eae577923516f944d689a8877035252fa89ac10b020e3d9c43e888d226a4eac7f98e29042e21e470bc86527b61e9440491c51c2e47ec43a810f034a09049ea924d25ae1d2c44288832092422479e86c31cae0a747d08f689fe74eac89a88650f4a042c43a8107021e3d9c43e81f7034e06a40e681c1297e21e47fc846309364d0496b93db1f8620247f985d12922385c7a2933309d64c9493385f9096a22143b48e37251e45d29d5d3ab034e4eea89ac88f2756069c9ddc88d080a042c43a8f6710fa07dc9fc8f3502aa053c9dd8f85217e03a40ce8f45215e126c9af53ab9c5208749d54f67a6f6075c6b2516195924254a4a4da382fe368a89dc405074e112a91ac6590cba48d274ccea9241e529474f8eef1d322b9489f8b4d22762b2457094631692454c8a49283216645748a5913921da2d148aa914725a23014900944722b2458489d913921da488c7b3909516a950f68b18fa7195a50f274dce9b292a44e487692232269499e6c19266a35335949bd4fbfa04e40ca83ad075111943fe7c290fea0ff0e3c97d4dfd9c0637f2717c3f71ea54b6630794810bdd419683284ea9ed72a9c7b58aa8a8133004a04544d9c165132a27d497289d408e3e39022a783249c9e0544b80ba512a856d481215944be89792d89ec70e347b14e43839e222a776ceed111d3f767ee888ca46f0b5491b5119a232222a92bd25711154936926888a9c8339047214fc19f8222328f3d1e710f55306a60887ca3bb47e499b53e9a7d222329fcd3f9111952667749498a89b383ca265029a12a40a2a15c88d03ea50aa92fc1d526f6072c43e53c1901e4d949e0546f827e51ba77ec5331cb5362e4428c39248e513aa26d44d256e21da785cee9294a3bcc7858a449e0345347805481893a520443b4ddb839e21f296bc61908c64b5a9edc88b10124f6a8acceef22b2376a785d2b71d3d526e4428c3929355216a428884a35f46bc2c453a78b1a241c2c7504990ea15643609088a0fb021c83e54438c3213aa867c1c110f93a261ad83cea677070443e4d71840a05840b2917d1ae2043443a933b24e643ba806c62b201950de315874d0f5211bc8cf943722ad51d65bd90e928b63004a048c331dfe21ec4478fa7216e508c899947522b6488c876913915b22b5c744948b0b3a168c867829d288641246db93a69d4f0a7414d88831d4e22126c1c61d1b0538463d38e10a44f489c7858d8b1df951be09a946ea8075024a3a947322b6488c876913915b22b5c09e812f20e54f3e7a280ef01d24d6c43b4e599cb23e22a25ceab00be3be4442504b911a0e44104904b1f8938967058e0926ca1382746c6550ca248d289ad15b226a4be45be5127a24e22327e0d02511ca3f02939c74d24e5405e8fc919ea77f21dc24093bea6fb07549be5041a5764102893c1ff224d41d60ff90749ebf397c7adce391c7e3d6a9d3cb7b21d2516c600947522b6488c876913915ae3bfc1e292df1cf60d8c9d353db9116186c9ed5479835e2cea95bca2b256e28a29d3d3a728f1525e77494a515622b1c57090dd254e5254a4b887aa93f451c8a78b7b21d64a9ca4f547398062fec60d9472a89f50cc77494a515622b1c573944116963eec7828b471f7245349419463168643ac8a78da9289d3e2e46b8166a813306460b8fe317f544360ff8f26a04318fc2dc54b99f4e52e4447515f911a083c8af53a19f0a402c7b64eed85ea3bb28b7c7fd1d4d4e9e4418c0b21be4e9a960c3631e49520e1e2836306b6) (ReplayFast.packedGroup 6 0x13dc8295063922e414a807d2bb201d466e95d919aa3334aec8cc5197a576465a75fc4ef20a5489e8b49226a8874184a214e15a5764d7c8cc8f6710f53f2e0eb81cd24634dec43e4f03a8c63c0c57793512271395e2108e569d1b4dec74681d724614f7695d90531f0a0b9c9ee91ba9c474aec2758e231f9638548cc542585c60f747bc4de99bde37a486a510b839e4dea94fc7a5253e3f1a746ce8d1ece21ea6aac88d080a46727dfcfbf111d38a695d8a42a0a74aec43b4f47910a158c2ad8fe51e8e414a7a0c88f10ce3d02995c4b5290938be8fd8e2ea35304e481c4f219e423b627dfcfbf1e393fbe442839d1fdd4df643e820925455056a0a8f04a31f21e430d8e409ed721e430e9270a18b44fc7828aef26a22b827c5cf8b02c1449e7b381f7111a449c8628391111e3e148ce8f6b1cf604348c7937d0c5646a49958e95217e4b9443c8e2903b2076c6aa816d22163aaca128ebf10ca0f1495d8363264a21dc44188850a6214bc2378ee3267e418a75fd127111e3afc926910311054cae2e2932aa35346a443e80e9224e223c74a8879101221f47b5810d26fa22341c890c5063a442c7a2862b03ee3d9c8c78e7b266e46747c28877252621d4a5688830e9a4034914846f1c4a3ad4a4081cf1dc63c3c7e1855b0bf207841e48fd902da473471391109ed722340fb8391233a102486291271ece3dac087810b020221d4730862b08c6446ca5f8f4505d63d94a03511b8c56042c43a888d0722446c9de92bb213221dc939935aa97f041c08588750c56223c1c881f710fa3a5485f92e510f238a40d494bf10ee385c84c92731c893dae4468391218a3d9c0fb918f26fa18ac7b5537da6fa50ea8c7d19d1f0a463c0b4816103b63aac83a8e7f217d3dae0fb888d07224674893888f218a3d9c7b5818b03b2078443c92ef063a42fc84f886927314bbe446839103ee46747b581e102da3aac893888f031621e440481d903264cdc8628f851ece442c81e886525de17247988875273252fc85f8ddb10ee3d149ed8ebf268244448518e2109b638e47ed90589ed7449c447888d072243147b381f71aaa442c7b588650b92530479881b50382073c75a887922d6220c9ec8f4521fd3cc6893888f10ca53042e4888d218a3d9ca408f3111064f647a290fea7b307dc4468391233a449c4478f67038221e4404939925ca42fc8e28e29220535568629127111e22341c88f6724e63554a4093d925ca48cc87f93b91ea54f669ec888c9aab4314893888f063a07dc4468391233a35540b681db217e17149954d5583ee06d4a5f8877218a0c7493982a5111a0e448ce840b1f0a3d9c75582831aaa39fc442887d1d2a42fc892887904360864919829d052a21d4441802700aa3544010846f1122455c771918504ee12fc2b28e649ed733bc55f81f7111a0e4499b919d218a3e148938ed9111e34745088f67254e42641e4910b207a3c947b5816d28663aac9f88ae51cfe42cc5db8e9510f22d4c84d88091dd241d497290bf1a1a38a40ee81df226628a45be8e9f23fe3bcc8a58ab1158e2b847828b4d1f7645249419425215a3cfc59d94bf036a2d1c43b8a43273e36647dc9495195a451ca3f932525a22d0c4428c39180a43ac90090e928b647a48e384d11dc547a673985650ac647a40108d5d20924af49224f3f911e21e440493b9233e4aec26f8f3f10ee46ec77184f30a6213f471c856122e64732a12cf85284a520487f5425a97e509283aceab1f0a3d140638f55284b50948cc4f6783ee22347b3887d1fe605fc1c88e9510f218b492f81cf111641d4862919d1e4e42fc18e9219213240f4792810103264e9c85052199ece21f47f9817f111a0e440e681cf111641d486281f71e4e42fc18e83c51e8a497c316810d06c6220c8068eb50bca3c3c90c918e9e4f22347b3887d1fe641d48628f8503ee0e448ce81cf1116497c316817f03b63c9c08690a10b6a16dc2d585b1205a220ca5a94ad06c63d8c4428875078a1b0ca294f2783ee22347f983911ece21f483a919d039e222c92f862d02fe3a5443c8f270216040443a903d24e639169198e449e4f22341c8919d03b60764445817f214216ac2d8902d11060a749d3c5b10b5622341c8816d233a442c81e93a7268a159443a91e900ba008443b8667036941d67b3887d039e222c92f862d1fe605fc4468e9510f20e440fb91f9035e0f6c1ee81a7033e52fc43b9075217e087444788092466467c3a492731ea24f5484c8f85084222147928f2723e648d42d585b127d6161c26f84db232d41d68fc862d111a0e440bf824120ea1084857831d213141d6445888d072205fc83a9025111e102c4048f4d2466467c8fd874d24e6220c84c903d065e3c94793816d0b5616c49d393450b0e159443a8f1923d2005c0128e5d1b3e3dc27f9cf6710fa07347f950af9e4e3c9491a90ae9fe73d9c43e888d1fe6085c10e8879111e18647d091f907a644649ed893711153e867b3887d1fe6085c43c821d111e38a40fb8fa1111645ac3d2886511063f0c12091029f433d9c0e7887c9f5f3ebc4464ff39ece21f40e78ff3111a186444587a51f42223c88c91f91d7a0b8c8624ebd911a07dc7b3887d1fe6343475e8cad11164b5c3a687430e923e843d28619111e44648fc8bb7254e425492f8abf28664fc45728a1121363c2c5588ac715c2)) (q (ReplayFast.packedGroup 6 0x467c96c88790442431c7ed8ff0a5b341048fd86211fc6467ca0394412216222c2e99257101e43dc96c92d51cb243c42fd90c7254a4ee27edcfdb21ed3fce8fd90411fc6188444790531ea53fc686394811fbd3efe82091fb1fc618848298f529b2b51048208fe322161884829887b111a082444591fb1ea6467c4478f372226101478e830d062a50ac7e690bf029a36547df50dd911a07fc6aa54419aca21f27f1cfe31d1a21f27f1d0411116424494f888ca08341040e7887ca5433e148dd4f1988c611bc43a888302163c649505205a8de2b62900d201240a3f8c6014ea582fe3ada716ce8d10fa38b4a408e8d10fa3f2c0e781c110f222347529055176e2d4c97c920f294a40a484a8ab11422426c74f916115ce51048628b4d1f762cec5a38fb9229a4a0c87191512296497c55f9495228e4b44602920121ba23843168ff11fe64fca982c39d26093fce3fa8ff2a7e72bbc7ec88752902042c707888f1d1a21f4686888b176e41d4713912d1676446c9d983911f8a512c68e94231b1632b43a5927b27e6447c909919d063e0c841e4843526f938b60e7888b21224a7c4464ff19d1a21f40e7925f11c23f2c7ec88752236389c83a85ad111a0e447f88ea59d1a21f40e7888b1f96389c83a8e5f1d4a4dec2bb8e2c9fe348d44458e0f220640148cd8fef20763fc27f9c88b0c3a389c83a87ef1fe6397c3a193c89fe717243f5888d07225204746887d2206383c3f287ef0fee222c30e909b040a3f6443a810b20ea389c896911b1d6a2bbc9d990a11f8a221461c8eab28964f6c9238f29209a3fcc9da94251a3a1b8c37286dd1c6a38ec82793930e9a1d2c93984cd110630345db8b5316764be490794a5205250d45a58fbb1fe62dec8a4928310fa22349da8a111d3e3bbc8b08ae7218a2d1c7dc949f25a2511c618916910ea4d2c65687ef1a1a222c102810b212a52547249119201242dc899925f157e3c047818b4321d64eaca2d8c011c32456c91190ed1f6e40dc9b8824120dd35de0da940f1aee39847c68e889c9347e47248821036a3cf4a54539391161874a408e8d10fa08147ec88750216446c75a91c51ffe447c4068e49036a4a6475691d70b864e4c8735005a46a3cc477c4e2d90fa073c0e0888b101e3802706d2351c1951d6447821d28e94dd69ba84e31c5a4d929abd3572009451e8a3914f16fa43ac7818b42a2df428c8b74eb79aca21f291bd33f0b7141063169041246d4bde84a92f6a28b22341c8923302fe359443e5321a0aa17249904dff839e405c0da4e018c3a380449291bc9c0318740e08e6ea553174c82992d8a6f741d430e906126f64d92a21d4430e924aa29bdc74322ad49c6713907524e14c9e0bf917ca583238485f5475880a3c72978c87b1e064bc4a3a4d43911e42dc7d38d429e03438c86e8f05168e454c8a8946316864554780528587224a149609326a90707fc1c89482a25b3e9c896888e9acb35949bd51cd87223de2702cd7725c14bde97b8878a02b33bca11926d087e4052703d09f11094e8e7c282e727462212781d0dd1e0545be722916e9f9b10147e65467a1a2519a7f8d437110538be8fc8e2e9e5f3cc44428f2f071e3fc2759c2611d654a96952887ca46f520491b4e039c0641347038e052399380e7018e00a127424c79e8e491e5237fc8da54679852519c8a28cb11d6e3b848998ed923ee3e9c7474dbf9b7e3502710cf5d23753e2e6a990a91f1535967e58d64a017402c4464fdb901e38b443c81c9277352042735053a0a647e42f693b90bce3f6c2f18e211e293eb6881924d21ee3eb4403888e9e2b21f42e28f149fb7179c9dc85ed23f23a3443e81a92095414e8298fdb1116504c43e4fdba0a6073c44550538bce178c9dc85ed23f220ac4469053040e3f6c8859325110a05fc9da90cf09ce21e425884bd1eba4ffc9d18eab10ea0e448be4fdba0a6179c9dc85ed23f23886446820721fe0e447bc53bf8b724c947988884a0a720b49bd887c9d33463c7964e299c523a628b0ce2922c14c1e9839052a2b338a48ac53c1a782414a8d7d1af20a550dea1b90529dfb3bf48295049a092414a95dd2bb277d362e8298e291b15412e82590529ae335c48295365a6ca414a752cea520a5383695d8e0ca5234aec948549da0a638a4a4e5013a026414a77cd2bb1df1513e8298e29289d387695d8e1ca5874b0c8294da9a0a638a46d45497a0a638a4a4b50d9a1b2414a95bd2b720a53a2e7148e8aa69f4d3c82954959c525252777ce291ddd529671494a4a7df4fbc82953ffa5764ffa9f0d2bb27c14fae9f590529f2b4aec7ca53ada75a414a844d08920a54e8e95d93a2a047408c8295157a2ae414a8f9d1f320a54d669ac9052a1df43bc829535ba6b6414a9afd2bb26bd4be697c90529f6f38a47db51319c5244c27d8ce291f6143d687a9052a22344448294ff19fe2414a87bd0f720a53f7e95d8fde9faf3f5c8294f8fa5763e3a851c76f20a5472e95d91caa68313cc8294f5d9eba414a8ddd2bb23754f6e3b490529e63120482953998eda414a84fc47b20a54bbe29890529cff14bc8295075893e414a722c4ab20a5385e4859052a77b145482954078cb6414a7b2c53520a552fe2999052a237243c8294e27892a414a7ecc49b20a53c3e27d90529c4b13c482954ad8a06414a949c4fd20a5440e27f9052a49b) (ReplayFast.packedGroup 6 0x44b4a27925f157d49f644294811fb221d40858e8d10fa4fbc10290a116f621ec9238c39195a2d4c5db8b3b24fa1fcc3fa87e9209a3ca436e86e51c6a497c55f8e191e0630045a1945b21d64eaa70cc879212a2bbc84d8b5329023a345db8e2720ea44b459d911b157e3c0c5a190eb1b52516c70c915b244643b489c8ad925ea16743188e4d25c6132ca2a52a59f964a9444581cf1aca21f2952c62d254a48d49548f45297e446c43e88e7111a073c6d585c91cda2214798901724be4d4280bc7490e863d4487b92a0a6a34a94a5f887d26a2444c1c891272466405a9a8cb53297e21f47b2905316764be490794a5142221e484d8e9f1dde458455f9095292a3c0c5a190eb176e4d4481493f115ca43145a690b31f7645448a58b471f7245349419201228e4b4448d85bf254a3d142e48e6d187222146868d1d195a4bbc73f8b7b21d2516c8ea943711064ebc7a9934f111e508c2308fa7290d47569528f45297e21f47b285c91cda43c45db92ef1cfe47e48ea8391233947568fc8c3916a64d4497c920f294a21e481493f115ca284484d8e9f1dde45848628b4d1f762d1c7dc914d25062afc84a9495228e4b447818b4321d62dec874945b216645448a59201123616fc4428f311a3a4a9491a900b0b4e16bc1c891d520763c3c701843b086a4c8497f4e03911e20247014e6da7aa39b26d5d2a50c5a4aa4a5f887d11ce21e44468dab1e8a4f5473682e7039e497c848915f1c1a47e48d78f129b574aa4a5f887d254a239c4468f6522363d143169235110a3cc48488dab0e9a1d242698743110643dc8dd8f851eba3e249344dab8c5a446ca5f887d11ce221492f8f6520a62cec7988879111a073c68690f1176e4bbc73f8f451b56428c9a284d10b0e46bc9c58ee30aa6467c3de9237a62e387c8da5345a46a221479890a323764d1461c8d1d10f2426c50884e508de220c91b91c1267e15cc8b693bf23463cf291bcb5326a24be490794a510f240a49f88ae51d3e3bbc8b090c5169a3eec5a38fb9229a4a0c55f9095292a451c96894471e062d0c87590b322a2452c9008cad246a18fc9b490e928b63004a048c3322d248dc2b991c7101a2024796888f216e3ef47d39133228638648ad92231f620a7481b906ea46f3cc491b858e9b5718b44738f31246a21e444690f11c4213946d59103249a39bc7b5933f0ae640826d5c62d11ce497c2378883246a21e47988e21268a21d482990f123763e149ed92691cde3fe47c48f6b1eba3ab42f98e771bfe06ac6a88dab1ed93e2643c90f11ce2177487d90d52226223c7c4903307ba4e82710c4bd09623882954c62d254a48d4954887d0b8a4a2a954d2a524be2234316923511ce43c443c92a9202642447e188851e6240149f085871d6a41d471384db1df2383c4078ff924e23ab46ff4fc3a54a223447388790c5a09049ea8e6d2122073c7e1888f05ce090414d838f208e4bec8fc8eb89cdb0b9c7365013a54a239c120888d0c5a1724809888527aa0b9c736c29b071e39b47bc8f83079240bc9eb501390f248d479893e11c5a41d471385771df2383c9bd52a59d1a21f495281c110f14a96746887d254a42fc7a29013039e222c44681c124be4014442855110ea0e3c97d91f9286e3fbc4415005a46a3cc480293e120ea389c77c8e0f101e4dec2b98e00a123073c4459091253d404e746887d254a42fc7a281cf1116497c91a9013286e220c446862d1e5e3894442838f05ce3de40d58f19910a4abc78c8e1c9c4b222c7a2923527c241d47138ef90e86203c8cf937fa1224a7a706d3fb03563c6275cc1cf111621bc75c5013a0263a34952887d217e3d140e7888b111a07047064e2da7c241d47138e2d1df219f49bf4e0da3f248d48e693fb1f0a43fc4428e0d233641d48028ef9220638944078e0126f615dc23593bea7c3360c9f05013a3f2404a954d2350a9e4aa29dfd235110a45b48fc933f277e16548494f219a9232c467790d128ce30a47d28f20a00b48d425e84b127c241d48024e03a66e48cc70191151d0d390e3a490f6a8832b1c5735053839e222c0e088790c2206bc6b2905302fe4ed48939441111a424494f8e42a88351040e7888a9c6738cc807544190f6442c7e58205111a06bca2091cd072208140bf9481280e3d5496092e50352401c7ff93dd0e923eb27aac39129023d147aa90ff274643d69938874a88321eca03910b02fe08144468391035e52047bc93372882223c43290f510f23efc7a28f5521fe35c287ac20502fe21ec88594070ba64aa487a867d021e153c8e18fc521424a647aa8fbf1c8151061028391035e3de47c2919d24f605fca40910b280e510499d88790ba64aa4087854f1f8a4f748258f55249a440c8638f7b1ed610e485e8ea70651388687b8e209f7f239c85f5441a88205fca208fbf110a06bc9fd4fbf9f7e3fcc6ca9407111a510410491fb20823f8c885888b0c424b647048e750ffa39148b790a322ee3ffc7a9919f11061afc9ab927b1e6e21d478e93ad1dda43c41108879035e174c92b92a925aa153c1c890b926393bb647791fb217e431c776831b251a4f84a3d8eab1d413c76a2081af27f54b6696c8fbf9fe62234a20820923f641047f1910b0c423efc10e8405217e0c5418d8f1d1f9a3cdc80b52d99fe63654a03888d288208248fd90411fc6442c445862120a6)))) (q (q (ReplayFast.packedGroup 6 0x54c86e4e33a4be07fc7988f7b1c663e3c9ed919b1c7238fc9db90bf252221d4a40810b1c7a3ad46dc8b7d24622d4ca248abf142221e484a909b292e513474f949528fe2d0c87590e928b6382c709912d248e50cc9538ae51e0a2d1c7dc946521c647fc9f88b4b1f7648fc9008eb724f632b49bf861b10ca3d7468e8ed922663cd46ff911f03263ab49fd934b237e220c99f908c9e6b21e430d81ff0e9a133444190c1250a3ab48f653b79b724dfc91888790c3607fc87891b7276e223c79a9127223e067c3a68f51110610848d550d59d5a133486a4fe19fc2510287ad0f51bb53a366ed8e8d1f7d442e8858ddaa6774cec7905467a676519aa4fcfe1293d51d6a3a8ddaa60b4c146ed5199a332376a7cdce8d1f35414e8298ddaa227444c6ed5015a67640526a1d33b1a854b066ed8e8d25814bc699d8fe125e14c9e9938dda9bff37fc6ed4faf9f5e376a757c1cb1bb538a67f08e289b47368c6ed53cfa79e376aa01cfe12805362e7f08d8aa85750ac6ed549d9fc252728fecfe123f93a2e7f08e8aa8474ceca11545b9fc2516a9d9d3b31bb5503699d940ca84350846ed53fba7f6376a9f7d3ef1bb54fe69fc8ddaa8773a34a1d4e5b9d1a396a9dace8d276943c68788ddaa5473a349515181a302376a899d33b2265456e7f0915aa2fb45f46ed4e959d1a3a52880d1011bb5431e74690c6a10b42146ed50a1a142376a7e2cfc51bb53f1e7e38dda9cd708946ed51b7843a376aa56c17f1bb53ff61248ddaa27703c46ed4f8d81c6376a884c0ef1bb535561138dda9e6b09046ed50bf9d1a42fa762cec51bb552661048ddaa12f0b8c1ee90969ebb376c0ff925f1fb221d475a8eb710ca48c443c88091ef6186c10e8405109e21344238f5d293247e479a8d5522120c74188838906fe39847c6913b1b820f1aa4cc8790c3652948cf936509b61334a4c90c10ac2157c7568ffd295a46dc73586e31d5e4e2c2e391449ebb3e147ae8f3523f252927bdd11b1ef546ae94291aaa4073f845ff8c1717f6304c61790e323fe480c55f915321da48fc911944728e6456c6199163244d3dee9bf8e171ef5386e70d87f9246d3dee6ed8e8d03fe431c889923110f2186c7bd919f23f2449a7bdce8d1bb63adc7a28f9b111e21940ff92a51ef648c4798874d217a1d247a888831f0a0b8c9428f67224e3ab48dd842127d53ade7468ddb246221e430d8f3103fe4dfc9498eb71e8a3d9488d90c71f3643c488991c523f61d343a488831bd20a747b392a1064d3ade6ed8e8d246221e430d937f25263adc0ff941521fe3cdc8898809217e223c7619492a1ff48c443c861b03fe35948fc8f6721fe4732949c743101e4712a0acfe11bb64cec92f923110f2186c9bf8e1729023d9c7ec887520ea389c8968eb516a651248718eb716fa47fc55f90952866284484d8ee915622b1c5739415168e3ee495393f116963eec8a6920128ca525c79881ff26ca3d7495b92471f1e466c74f8e391c7e38f49499341292a4414a3f8b4321d643a4a2d9081111e3b648278809259e3d7c8038f5b23f21d3426d8cad2212220c7718561267e34749fd9133209a4d2c3888dfca103376c0ff8eb7080a47ac7fe8153033e3552761c88f080a07fc44782fb1d8642040cf9033258639c47ae91caa69733bc83f934b187249fca3e5499a9323b8a88fd1f9233e24ec88f5145a28a161aa52c743101e467a8a5c7a30e9a47126f4cde9111d4dfe9bf8dda9ebf202430e91c49bd337a47af50078e9649ec8e24f75911a07fc7ba4d659aca401a8e2cd6523893ffe6b28ffea33f35948cf508fa11e376aa21c3d111153e2e0ff8f8aa5074a0c4464d6fa01635ba83fd07f11194dee9bd9442a39b47344465425a84a2232711ce2309c146a60ff91a8a2a33f848a8914aa2bb3f848ae914a9f673f847d9914aa3ff3f848ff914a9dd33ba4a52520fa41e52928a6cfe1229948fe7f0923ea91f3f84a4754659fc251928a4c2071bb5526626a91c6a8c33f84a3052cf9aca4b3a99dcd651a1936de7c282e71e513ace6ed82071d660f6c6db92faa927101486954499bb6414c59d4fe19d1a2eda6edce8d10f9528643d8b7d254e5282a20d4971b154a0e0ff816903ce46728a6d14d2505454e77b943516963eec8a98b55168e425489f8ab12881475e83191d6a1df1d2c7b290ee9acb35946ed52db85fe4b6a7cdc87d03ea3e6a6dcceb71aca21f275bceb7040a4a9270bcd6527693ade0bf8eb6a333092412392a49c6738cc8cc51cba396385c8cb52318382071c9184f8ba152220c8d48f8b1cc2015481c825b1b7204ac7f051a9870a46a287aceab213e43d28acd11b23754b461e9888aa93f44e489f8b471f724534a4f928325a2511c618916922b25124876945b24463004a49510b9fb221d4a40930518722214923910b176e21ec08581cf111649ec9da8a11111e4cec43c909b29324be474f8eef22c22bbc59d8b5320522b9c8628b471f72527c9688b7b286a2d347dd91492506511c61891691c1e42dc6868d1d2266389c83a911b07223f14a25887b10f2426ca4c92f91d3e3bbc8b08885248e4f6c8818cad212a513c919949524f9513e7ec887529023a3443e930518722edc59d920f294a21e48148aef286a2d2c8718b531f7645448a590951562426c74f916115ce44fc5a38fb9229a4a0c9008e2720ea) (q (ReplayFast.packedGroup 6 0x52649678db923f218ac919927b294a0f6c7ff919f0bee455c231846f10ea220c7f3829d1f4a41bc7a2911b09cd3e96a4c94ad25a236e41c88e170c5648c443c92cf246647e48cf85f722ae118c43a8fe7187211bc4418fef0be6203468e90b72266223c7d38fa516a651e457792f9241e40a4a1a8b4b1f76438c8a890951562426c5088e9f22c22b9c89f8b471f7245349009465288e3bfc2ed892524f632b481b913128c6497c5a18abf21d63edc87490ed28b6488ca048c0122b630cca059169241a526c7518e6f2146398a967d23116a651e49688db915de4be49078879205250d45a58fbb21c6454484a8ab1213652b41c88e1714223a7c8b08ae7227e2d1c7dc914d2402525468e91f90c5648cc93d83db29324b3c7e08efd278242fc92f81a71f1a44ec55f8fc5214237447818d4703ce2d0c5bd90eb28ca43a4a23945b28123004805888f216e3e9c89993591e1b30cc65694ad23f61d349398883181a0cbca018433079e0d6c91d8e6120e6522c5fd9139182643b461792231e1a456ca1e500b87224b44a5692cf246221e47e08db92932069c85081e7201648cc31591f926f619f488f918f23ae49cc84c946ea7833bf41c892d1295a4b3c91888791c2e3f0480592330c5636e41ed949923f243c40ef918f23ae4f049bd911f24e6426481e946f020205a29e0c3911f82077c315927b111e10e49ac91fb24e60cba9acd4ad0c5636e4a4c83911ffe467c9ac887522fa3f9c75588852782440c9ed910b232d3bf61c892d1295a4b3c91888791c2e3f048058b5328f236e457792f9241e40a4a1a8b4b1f76438c8a890951562426c5088e9f22c22b9c89f8b471f72453490094951a3a47e4315923324f632b4a4c8f451cfe4bbc77e90c728423d6455f81a703be475c88f8fff233e42846e88b7b025e35bca329269288e301497888830fea11bc8d752cf9a3a10847c2923116a651e49688db915de4be49078879205250d45a58fbb21c6454484a8ab1213652b431583db293247e41c892331c2e0b9c93d94a51422221461c8cad1d3e43d4a4a916115ce44fc5a38fb9229a4804967911f1ffe467c44790b71e6e3e9c89992db22364d7c7a28e7f25de3bf486394211f362afc0d38b7b1f8a4284a328d47288e301497887f50fe64fb48d78f470abe15842378875247a220c60680591cd5446e1c8888521ea52b488d8e2720ea4d9477c8f6722154b3e1c892d11b720b9c44290f50c5648c443c91f9295a48cca5284211f0a0f6ca4c92cf238243c4a1090c70622069c9af90d3297a44349b2910b1ac9470668e91f925a248c47c294ad072248cc6dc82e7110a43d496790b72266223c1ee874929721d34606888316a651e457792f9241e21e4814943516963eec8719151212a2ac484d8e1714223a7c8b08ae7227e2d1c7dc914d240218ac93d8cad18725294210949923823f649b284cd10ea46a492390c122fa015402c8b7b1e6e4b6c7358e57254539aea329447186245a47358d5520e63b7c5ff9131182e518c6168b4322ce43ac6a490e928c232c4a2d946b268d470691892d1231e47e4a568391246636e444290f5259e223c1ee874929721d3444192731c8647ec5a9947915de4be49078879205250d45a58fbb21c6454484a8ab12136385c5088e9f22c22b9c89f8b471f72453490094950c5649ec6568c39294a52649af91bb1e8a39fc9778efd218e134c7b3906f06522afc0d391c116f639c421e90a10abe158472f83cf247a3f841ad9205293d4b3e43c862b101219f496790c1217a13349af51d7a3ae470a9fdcf7927f63e14703935e9c871d0c72153eda7da4702770ce8b1dc1421675a8fd9211e4214918887510ca202408591c521aa06d28fec87916a642548fe527b8e9649ec7ff51fda92a47f2851d075214647e435e91770e924b428d4c87511063fbc75291a91f363e3489d91b72932101418d8311063a37046a99483215242826e0cdc11b7e112a6e0cdc11b9942a6098862d236e10148548f2527f247e4a218f8b0f4a46b422588651e6e3592752cea5211d3dee911915a9d4b3a947bd537b8f4a2194967544d9dc244ca7bdce171ef648c443c944d26f611bc441846310ea4dfc75b861b1e6207fc829810b212e4f04a198eb526ca136c73b94a51bfe47e40ca8faf1cb950ce798925f246221e475b8f7b289a4f049bd846f1106118c43a909708c211ac6dc8b7d16a6512455f909528664a9c5728a112136525c7828b471f7251947b390e323fe4fc45a58fbb247e480493d8cad0c3607fc70a8d8325763e547ef8d1d21463f5495b8ebf1bde37b4a5c91bd20ca3a7c8608ee5267e157c2bb949521e23ec491e938128fe479c5a2916523da223c76c90e90326067c432913328b64d2a9e0c825101e4f049b290a31c2951367b38f7b1d6e3cc4a268f8f222624ec8f3888ea89b36e45be925f24622d4ca248abf142221e484a909b292e513474f949528fe2d0c87590e928b64f6ca1992a715ca3c145a38fb928ca438c8ff93f116963eec91f92011d6e49ec6568f7b1e6207fc7c79291233621d471c8e3f02164edc71991e7111e3b64432884b19de3474673839122663b84a1294b318720a6c02f8eb302da48bc96f51e783fe36e420291e723d6067c0a990dc9c6707fc7988f7b1f1e4f6c8cd8e391c7e4edc6dc8e33111e10148f391eb033e) (ReplayFast.packedGroup 6 0x3d0293dd27b211d36068a48d8129320e44a3c8875022a4992877d29923ad51e66c09499072251e408a9264a8f3423ca3c8fcb21dd51e6a4c839128f236046dc8ec5211e4dfc0868fd91cf652641c89181296a3d8c1b1829d295a3aac44283cf1c2a4d5c7118f45218e42248ee8e8d0a9621e48ce8fcf086a4dcc83d4ec586c63b126c0d08f1b023fbc43a8fcb21dd36068a48d81053a33bca248cad1fde21d47ec908f29324be490783911b724dfc7c88da3295a2bbc55f9429276a3aac5088e23207638547a290c71d1a449c8788d8510f22d4c5bd909b1d3e34748ce92fb207a375421a8885187239cca458d6f111e3b648248c9f24da3b848994e23a95a118c3158fd91c463d9c8ce93fb1baa3d148638e8d21e2361421a88791ade223c194880923f6467a711d3b50c56388c7a290c7202e3ffc8cf919d12764f5a6c0d1491fde52641c88db915de51e46c090451cb64bec4424e5b90ea423c9bf8fd929320e449fd8e5b283248c443c541990ea506431592b525de39fc8248463225e157c2b0931725f61eec9778e7f10ea427c96791b50e0e113c7eb88930b42399a822d08f26fe512465688751fb2526497c920f072241549da8a111a3a467497d904527f650944428c3925fa3d1472d90c720923a7c7468abf21e2077c97a92f71dde525443c8b531dee454c5bd8ae5158e4dec44790b71f4e44cc745949f1f7a3cf26c0c3912932423c7f7887526fe51e47ec8d8124264bec9fd88851e8a39fc9778e5b277a4124831905529223a348788f3d0f76413279ec87908c618ac79e910f101a471c26987f52389413643c8885211e18ac3fb87f5209a36dc94986e3262e1afc94d50639fde423c43a8db929320e446c092fb110a41247ec93fb277a396c9778e7f20c618ac9bf947908c64ad47fc94191c8e48c443c94ad0ac244bc85d93170abe05a42d28707236a224c2278e669c8f1eec723923110f136061c89499211e3fbc43a862b26fe51e42318fd924be360417388852092427c8dd8e4327661eec710923110f13886723910f0fce20348e253b3a11e0e44a4c8fef10ea36e4315937f28f23f649d98d8105ce221484f91bb1c8641249778e7f1e8a497c8ee84631f9648c48ce915710f252b471090c728424eb470f8e1b03be05a479492b524961fc42fb91c49b0352641c88f78a7673f64a4c839127f53fbe829914929320e446dc810b1fde368c99393b321423aac4428d811eca4e649af829d1d6a3f1c70281b49b030e446dc90531fde4c9c755810b229242846d18d811bae52b45778b3b29324be465692411d8a425c9da829d250a2afc9708e0514222deca4581b524623ad4043802b10f24af4a0d909b1c5234747bc919d208a508c7c28d510cfa4d7c1628f45218e35bc1944fefa11e4524a4c839124624cdc43c8fef22fa223c43287e520f545f6829810b293236e41c8917d1eca52b47a28d769fdf414c0859499211e36e41c8923122fa3d94a5688791e8a3fbc404888f1aef45246bb90389fdf414c08594992292423c6dc839124be48c47bc8f8522fa3d947f782e7295a503c941919d10f23d14a1090c7207235fc6b791f30f4a18ac87d8e5f238a21944478d77853a35dc043906e9cbf4bbc73f8f651e8a21e43d2862b23f61d0c3a484d309be0ca472f91c7223a0a942af85630ac23f94a0e517d87225264829810b246245247bc8f8522fa3d7c4478db91fde4f5475a94ad21420a746bb53d59b7243d49af4f5fa11e36e443c87a50c564524a4c839110ca3d7c33e8e4327aa42148cb90f5110945f68478db920a648c443c914929320e447bc8f850c56042c7fe903922fa3aac9af8eb5063a4da433e9084a6d335dc44754799f0a3de2967c619110a4bbc73f8875209242eaa4ccdb929320e44a5692cf28f22dec9b48f6722b23f040f381a702d145661c88f8505ce221487a9159233551e69188879259e176c2ee8b5328f24b446dc8aef25f2483c814943516963eec8719151212a2ac484d94ad0722385c5088e9f22c22b9c89f8b471f72453490094951a3a47e4315923324f632b4a5283db07ba5194a238eff1f4a4dec717911f0e9a1d2472188832972397c7c88abf1e062d0c87590e928b650246008c331f1a3e14173888518723f84923911122d230b489c916721da3dec99d4f8d98020e443a688831f222afca569273079242646068cef288e34746568aef29323f047a8832f207a10dc6ea8f8d2276522c76c8dbb280644e48998133247640548399203187630e498290489f4b48c45a9947925a236e457792f9241e21e4814943516963eec84a8ab1213652b41c88e1714223a7c8b08ae7227e2d1c7dc914d28ca511c87191512402525468e91f90c5648cc93d83db2932223c85b8fa722663e948fd874d24e6220c60694611f824fa47a8832f1f1a44ec2198d5f079e2afc1ad81a71e0639847e290a1168604a46a390eb20e643a45ff945b182e3c32a30d2d10c5648c443c91f9295a0e4491994a5259e17747d287491cbe390c70b8d1d216e44cc4478fa716a651e46dc8aef25f2483c814943516963eec8719151212a2ac484d8a111d3e4584573913f168e3ee48a69201292a49ec65683db1f0a0b9c4428c39248e44445709463168643aca30949f1d5e2afa888cad925ea18d4824911122f93e96918887925a252b41c88e17111e))) (q (q (ReplayFast.packedGroup 5 0x511ca048c011dfe30cc8b491132582431c1888e15193e41d49b292b7248e362c74f8c2d23fa459c99d937b111e42dca4d9132a227452443d925f05ce221475294ad1d2a21e484a8b5303fe4ed4508937f254e2bbc1c8942505ba4bf468e8fff195a51243158abf16fa444c8db919f111e1d343a4927326f6220ca4e8cef250a50346dd4fffa6fe452443d874b0c560e447ff919f10ce3cdc447947506263dd28a4d1491b02220c84787a929320e44829927b195a4bbc81690550c56220c3a6846f0f523f2c8ab8a111676438c60592f9241e497c91892a5157e21e45a98aef1dee426c84a84b5292e454c74f8ab11a3a467499b907f28c63ecca4a8ac7110a2d0c57390c5278e43d48758b4721b236a47dc81692506516c8a6948f16f650246009201288e30146198eff2846392c2c585630be217e48eb929928de1ad49c49098a847425482a8a111012223ca1192f11f4e3f846f193749c9715c4918887920fe221468e9055254a2bbc5a9925f157e2cec3d4919f1c9643448ad922321da44e456c92c51bf6168c86f925917f6378c6098e2d1a8618d496950d190f241fc61c9169110a347467790d1185e350c8b3867d25a637dc756926d036a519c75a8fbd201a398c86390df0876458c76c8ee7289940b6847862b1b02220c3a6846f29321ea47e591570722497c918902d0b1221e408791af0ac617c42fc8f79266e41fc8cf8f85110a37d49f78e551b7252b494191d6a5df3604441908f25de50ec7e5846f0c561ea43a6925f246240b443c8e4b235e467a977d2ef1b02220c237908f0c561ea43a6839120aa17243fa85c30ba21fdc3f593b522963ffc8c2935b22ae4dd481d8ddf10ea48c49938fe710f23aac995543b9b02220c237908f0c561ea43a69499072250ec88493cf22ae21d492f923123323ff481c858910f2467499b85630be217e40f390eea8773604441846f211e18ac3d4874d29320e44a1d902d0b12043c6dc90a1295a3a349da92c110f2455c89390f1266e158c2f890eea5df3d14a1d92ef1cfe3604441846f211e18ac3d4874d29320e446dc94ad1d1a4ed443c91571ef24cdc83f84b91f0a221491590f50e1621d48c190390d6a1acc8308e110b861faca424e11910a18ac3a6846f22ae12e43d48e110b1246bc9759317238a1eec81185a5236549ee316927b1eca414c8478d8111061d34a4c839124be3f2c918900d10f211bc9ad8eb5245221d48ee93070216401c0da880d235e17dc2fe85fb20aa162c81c8e4b2532078c8eb53079b02220c2378879260e3d94847900d20ea43dc3a692291c4e52641c89235254a3b8c82a85f10bf246748168e9927ee) (ReplayFast.packedGroup 2 0x36ec0d58ea51e5e4abc9898f18a46348c443c5425a29221ec0ff8391284a34747ff8cad2892438c92f862b157e2df47c282e705ba221461c92fd1d4a2bbc953937f1d522d2c8ae90f5295a4ed474a8a1110f22d4c7749095294a3eec77b8ab1292e48fc5728ac728c63c1490094a116862d1ca2d915528ca)) (q (ReplayFast.packedGroup 1 0x4dfc8fc94ad224d4dfe9bf914910f60e44a12942b111e07fc7bc862b223e40949398fff1c5e44047a88f450e9a220c204923126f607fc7b394ad250a) (ReplayFast.packedGroup 0 0x111a423c7e5914910f6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok : (ReplayFast.runProg 6 (ReplayFast.evenMask 13) (s0_4, ReplayFast.get4 s0_4 0) pr).2 = 0x1000000000000000000002000200000100020002000000000220200000000000 := by rfl
theorem last (f : Nat → Bool) (c : Claims f s0) : Replay.Sat f 0x1000000000000000000002000200000100020002000000000220200000000000 :=
  ReplayFast.finish_target 6 13 (ReplayFast.good4_fromStore2 (Replay.init c)) pr ok
end TripleALeaf

open Wedge CertH7 Q7.OrbitH7 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H4_R1_H4_R1_H2_R1_H3_R1.H1 := by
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
  have hsat : Replay.Sat (Q7.OrbitH7.ext p d) 0x1000000000000000000002000200000100020002000000000220200000000000 := TripleALeaf.last (Q7.OrbitH7.ext p d) hc
  refine peel_all [45, 53, 57, 97, 113, 128, 153, 169, 252] 0x1000000000000000000002000200000100020002000000000220200000000000 hsat ?_ (by rfl)
  intro k hk
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · change Q7.OrbitH7.ext p d 22 ≠ false
    have hv : Q7.OrbitH7.ext p d 22 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 21) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j6.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 26 ≠ false
    have hv : Q7.OrbitH7.ext p d 26 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 25) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j2.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 28 ≠ false
    have hv : Q7.OrbitH7.ext p d 28 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 27) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j1.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 48 ≠ false
    have hv : Q7.OrbitH7.ext p d 48 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 47) (s := 0) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j3.mpr trivial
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
    exact (j5.mp hpred)
  · change Q7.OrbitH7.ext p d 76 ≠ false
    have hv : Q7.OrbitH7.ext p d 76 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 11) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j7.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 84 ≠ false
    have hv : Q7.OrbitH7.ext p d 84 = true := by
      rw [Q7.OrbitH7.before (by decide)]
      have hcell := (Q7.OrbitH7.cell (p := p) (x := 19) (s := 1) (by decide) (by decide)).mpr
      apply hcell
      obtain ⟨i, hi, hs⟩ := j4.mpr trivial
      exact ⟨i, (hcol i).trans hi, by simp [Q7.OrbitH7.layer, p, Wedge.restore27, hs]⟩
    simp [hv]
  · change Q7.OrbitH7.ext p d 126 ≠ true
    intro hv
    rw [Q7.OrbitH7.before (by decide)] at hv
    obtain ⟨i, hi, hs⟩ := (Q7.OrbitH7.cell (p := p) (x := 61) (s := 1) (by decide) (by decide)).mp hv
    have hpred : (∃ i : Fin 52, (z i).2.val = 61 ∧ (z i).1 ≠ (z 0).1) :=
      ⟨i, (hcol i).symm.trans hi, by unfold Q7.OrbitH7.layer at hs; split at hs <;> simp_all [p, Wedge.restore27]⟩
    exact (j8.mp hpred)
